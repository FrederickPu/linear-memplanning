/-
Copyright (c) 2026 MemoryHierarchyApprox contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MemoryHierarchyApprox contributors
-/
module

public import MemoryHierarchyApprox.Cost.Transfer

/-! Pending implementation. Keep this import tree independent of `Spec`.
The two pending holes are the algorithm and its separate correctness theorem. -/

@[expose] public section

open MemoryHierarchyApprox
open scoped NNReal

namespace Paper.Bansal2012

def algorithm (P V : Type) [Fintype V] (ε : ℝ≥0)
    (hw : Hierarchy 1) (original : TaskGraph 1 P V) : Σ m, TaskGraph 1 P (Fin m) := by
  sorry

theorem algorithm_correct (P V : Type) [Fintype V] (ε : ℝ≥0) (_hε : 0 < ε) :
    IsApproxAlgo (algorithm P V ε) Cost.Transfer.serial (fun _ _ => 2 + ε) := by
  sorry

end Paper.Bansal2012
