/-
Copyright (c) 2026 MemoryHierarchyApprox contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MemoryHierarchyApprox contributors
-/
module

public import Mathlib.Basic.NNReal.Basic

/-!
# Optional weighted-path proof infrastructure

These lemmas accept arbitrary edges and nonnegative node weights. Papers using
a critical-path objective can import this module and define their own costs.
The base graph semantics and approximation interface do not import it. No task
graph objective, transfer-cost formula, or resource scheduler is specified here.
-/

@[expose] public section

open scoped NNReal

namespace MemoryHierarchyApprox

variable {E : Type}

/-- Nonempty directed paths; the weight includes both endpoints. -/
inductive Path (edge : E → E → Prop) : E → Type
  | single (e : E) : Path edge e
  | snoc {e : E} (initialPath : Path edge e) (f : E) (connected : edge e f) : Path edge f

def Path.weight {edge : E → E → Prop} (duration : E → ℝ≥0) {e : E} :
    Path edge e → ℝ≥0
  | .single e => duration e
  | .snoc initialPath f _ => initialPath.weight duration + duration f

/-- A checkable upper-bound witness. `finish` is a potential, not actual time. -/
structure PathCertificate (edge : E → E → Prop) (duration : E → ℝ≥0) (T : ℝ≥0) where
  finish : E → ℝ≥0
  node_le : ∀ e, duration e ≤ finish e
  edge_le : ∀ e f, edge e f → finish e + duration f ≤ finish f
  finish_le : ∀ e, finish e ≤ T

theorem PathCertificate.path_weight_le {edge : E → E → Prop}
    {duration : E → ℝ≥0} {T : ℝ≥0} (cert : PathCertificate edge duration T)
    {e : E} (path : Path edge e) : path.weight duration ≤ cert.finish e := by
  induction path with
  | single e => exact cert.node_le e
  | snoc initialPath f connected ih =>
    exact (add_le_add ih le_rfl).trans (cert.edge_le _ f connected)

/-- Include zero so that an empty graph has critical path zero. -/
def pathWeights (edge : E → E → Prop) (duration : E → ℝ≥0) : Set ℝ≥0 :=
  {t | t = 0 ∨ ∃ e, ∃ path : Path edge e, path.weight duration = t}

theorem PathCertificate.bddAbove {edge : E → E → Prop}
    {duration : E → ℝ≥0} {T : ℝ≥0} (cert : PathCertificate edge duration T) :
    BddAbove (pathWeights edge duration) := by
  refine ⟨T, ?_⟩
  rintro t (rfl | ⟨e, path, rfl⟩)
  · exact zero_le
  · exact (cert.path_weight_le path).trans (cert.finish_le e)

noncomputable def criticalPath (edge : E → E → Prop) (duration : E → ℝ≥0) : ℝ≥0 :=
  sSup (pathWeights edge duration)

theorem PathCertificate.criticalPath_le {edge : E → E → Prop}
    {duration : E → ℝ≥0} {T : ℝ≥0} (cert : PathCertificate edge duration T) :
    criticalPath edge duration ≤ T := by
  apply csSup_le ⟨0, Or.inl rfl⟩
  rintro t (rfl | ⟨e, path, rfl⟩)
  · exact zero_le
  · exact (cert.path_weight_le path).trans (cert.finish_le e)

section Finite

variable [Fintype E] [DecidableEq E]

noncomputable def prefixEvents (position : E → ℕ) (e : E) : Finset E := by
  classical
  exact Finset.univ.filter fun f => position f ≤ position e

/-- Any finite graph whose edges increase a ranking has paths bounded by the
sum of its node weights. No interpretation of the weights is imposed. -/
noncomputable def serialWorkCertificate (edge : E → E → Prop) (duration : E → ℝ≥0)
    (position : E → ℕ) (forward : ∀ e f, edge e f → position e < position f) :
    PathCertificate edge duration (∑ e, duration e) := by
  classical
  refine
    { finish := fun e => ∑ f ∈ prefixEvents position e, duration f
      node_le := ?_
      edge_le := ?_
      finish_le := ?_ }
  · intro e
    exact Finset.single_le_sum (fun _ _ => zero_le)
      (by simp [prefixEvents])
  · intro e f hef
    have hlt := forward e f hef
    have hnot : f ∉ prefixEvents position e := by
      simp [prefixEvents, Nat.not_le.mpr hlt]
    have hsub : insert f (prefixEvents position e) ⊆ prefixEvents position f := by
      intro g hg
      rcases Finset.mem_insert.mp hg with rfl | hg
      · simp [prefixEvents]
      · simp only [prefixEvents, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
        exact hg.trans (Nat.le_of_lt hlt)
    calc
      (∑ g ∈ prefixEvents position e, duration g) + duration f =
          ∑ g ∈ insert f (prefixEvents position e), duration g := by
            rw [Finset.sum_insert hnot, add_comm]
      _ ≤ ∑ g ∈ prefixEvents position f, duration g :=
        Finset.sum_le_sum_of_subset hsub
  · intro e
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

end Finite

end MemoryHierarchyApprox
