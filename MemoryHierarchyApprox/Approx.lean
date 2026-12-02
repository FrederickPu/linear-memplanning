/-
Copyright (c) 2026 MemoryHierarchyApprox contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MemoryHierarchyApprox contributors
-/
module

public import MemoryHierarchyApprox.Defs

/-!
# Approximation algorithms for memory refinement

Algorithms return ordinary task graphs. Correctness, hardware feasibility, and
the approximation inequality are proof obligations on the algorithm, not fields
of a special memory-plan output type. Each paper supplies its own graph cost;
this interface does not impose an objective or scheduling cost model.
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

/-- `solve` returns just a graph, paired with its finite node count to express
the variable output size. `approx` compares with every feasible memory refinement
of the same input, independently of the competitor's node type or node count. -/
structure ApproxAlgo (k : ℕ) (P N : Type) [Fintype N]
    (cost : TaskGraph.Cost k P)
    (factor : Hierarchy k → TaskGraph k P N → ℝ≥0) where
  solve : ∀ (hw : Hierarchy k) (original : TaskGraph k P N),
    original.MemFeasible hw → Σ m, TaskGraph k P (Fin m)
  n_ge_one : ∀ (hw : Hierarchy k) (original : TaskGraph k P N), 1 ≤ factor hw original
  valid : ∀ (hw : Hierarchy k) (original : TaskGraph k P N) (feasible : original.MemFeasible hw),
    original.IsMemRefinement (solve hw original feasible).2
  fits : ∀ (hw : Hierarchy k) (original : TaskGraph k P N) (feasible : original.MemFeasible hw),
    (solve hw original feasible).2.Fits hw
  approx : ∀ (hw : Hierarchy k) (original : TaskGraph k P N) (feasible : original.MemFeasible hw)
    {M : Type} [Fintype M] (opt : TaskGraph k P M),
    original.IsMemRefinement opt → opt.Fits hw →
      cost hw (solve hw original feasible).2 ≤ factor hw original * cost hw opt

end MemoryHierarchyApprox
