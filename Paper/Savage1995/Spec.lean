/-
Copyright (c) 2026 MemoryHierarchyApprox contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MemoryHierarchyApprox contributors
-/
module

public import MemoryHierarchyApprox.Cost.Transfer

/-!
# Savage 1995: proposed graph-refinement contract

Target: `k ≥ 1` memory links, serial transfer cost, factor `4k`. Valid single-link
projection, capacity-safe composition, and the reduction to the cited hierarchy
model remain proof obligations. This is a Comparator target, not an algorithm.
-/

@[expose] public section

open MemoryHierarchyApprox
open scoped NNReal

namespace Paper.Savage1995

def algorithm (k : ℕ) (P V : Type) [Fintype V]
    (hw : Hierarchy k) (original : TaskGraph k P V) : Σ m, TaskGraph k P (Fin m) := by
  sorry

theorem algorithm_correct (k : ℕ) (_hk : 1 ≤ k) (P V : Type) [Fintype V] :
    IsApproxAlgo (algorithm k P V) Cost.Transfer.serial (fun _ _ => 4 * (k : ℝ≥0)) := by
  sorry

end Paper.Savage1995
