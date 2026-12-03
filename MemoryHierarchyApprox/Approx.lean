/-
Copyright (c) 2026 MemoryHierarchyApprox contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MemoryHierarchyApprox contributors
-/
module

public import MemoryHierarchyApprox.Defs

/-!
# Approximation algorithms for memory refinement

Algorithms are ordinary functions returning task graphs. `IsApproxAlgo` states
correctness, hardware feasibility, and approximation separately from the code.
Each paper supplies its own graph cost; this interface does not impose an
objective or scheduling cost model.
-/

@[expose] public section

open scoped NNReal

namespace MemoryHierarchyApprox

variable {k : ℕ} {P N : Type}

/-- A graph objective works for any finite node type, since refinement inserts
nodes. No invariance under a particular choice of node labels is assumed here. -/
abbrev TaskGraph.Cost (k : ℕ) (P : Type) :=
  ∀ {M : Type} [Fintype M], Hierarchy k → TaskGraph k P M → ℝ≥0

/-- A feasible input admits a finite, coherent, physically fitting refinement.
This is an existence premise, not an oracle for executing the returned graph. -/
def TaskGraph.MemFeasible (hw : Hierarchy k) (original : TaskGraph k P N) : Prop :=
  ∃ m, ∃ refined : TaskGraph k P (Fin m),
    original.IsMemRefinement refined ∧ refined.Fits hw

/-- A plain graph transformation. The dependent pair records only the output
node count and graph. No correctness or feasibility proof is an input or output. -/
abbrev TaskGraph.Algorithm (k : ℕ) (P N : Type) :=
  Hierarchy k → TaskGraph k P N → Σ m, TaskGraph k P (Fin m)

/-- Correctness and approximation of a separately defined algorithm. Guarantees
apply to feasible inputs; the program itself is defined on every input.
Competitors may have any finite node type or node count. This predicate does
not assert a running-time bound: the algorithm's code can be audited separately. -/
def IsApproxAlgo (algorithm : TaskGraph.Algorithm k P N)
    (cost : TaskGraph.Cost k P)
    (factor : Hierarchy k → TaskGraph k P N → ℝ≥0) : Prop :=
  (∀ (hw : Hierarchy k) (original : TaskGraph k P N), 1 ≤ factor hw original) ∧
  (∀ (hw : Hierarchy k) (original : TaskGraph k P N), original.MemFeasible hw →
    original.IsMemRefinement (algorithm hw original).2) ∧
  (∀ (hw : Hierarchy k) (original : TaskGraph k P N), original.MemFeasible hw →
    (algorithm hw original).2.Fits hw) ∧
  (∀ (hw : Hierarchy k) (original : TaskGraph k P N), original.MemFeasible hw →
    ∀ {M : Type} [Fintype M] (opt : TaskGraph k P M),
      original.IsMemRefinement opt → opt.Fits hw →
        cost hw (algorithm hw original).2 ≤ factor hw original * cost hw opt)

variable {algorithm : TaskGraph.Algorithm k P N} {cost : TaskGraph.Cost k P}
  {factor : Hierarchy k → TaskGraph k P N → ℝ≥0}

theorem IsApproxAlgo.n_ge_one (h : IsApproxAlgo algorithm cost factor)
    (hw : Hierarchy k) (original : TaskGraph k P N) : 1 ≤ factor hw original :=
  h.1 hw original

theorem IsApproxAlgo.valid (h : IsApproxAlgo algorithm cost factor)
    (hw : Hierarchy k) (original : TaskGraph k P N) (feasible : original.MemFeasible hw) :
    original.IsMemRefinement (algorithm hw original).2 :=
  h.2.1 hw original feasible

theorem IsApproxAlgo.fits (h : IsApproxAlgo algorithm cost factor)
    (hw : Hierarchy k) (original : TaskGraph k P N) (feasible : original.MemFeasible hw) :
    (algorithm hw original).2.Fits hw :=
  h.2.2.1 hw original feasible

theorem IsApproxAlgo.approx (h : IsApproxAlgo algorithm cost factor)
    (hw : Hierarchy k) (original : TaskGraph k P N) (feasible : original.MemFeasible hw)
    {M : Type} [Fintype M] (opt : TaskGraph k P M)
    (hopt : original.IsMemRefinement opt) (hfits : opt.Fits hw) :
    cost hw (algorithm hw original).2 ≤ factor hw original * cost hw opt :=
  h.2.2.2 hw original feasible opt hopt hfits

end MemoryHierarchyApprox
