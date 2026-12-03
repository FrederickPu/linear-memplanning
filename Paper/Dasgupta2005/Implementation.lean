/-
Copyright (c) 2026 MemoryHierarchyApprox contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MemoryHierarchyApprox contributors
-/
module

public import MemoryHierarchyApprox.Cost.Transfer
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Pending implementation. Keep this import tree independent of `Spec`.
The two pending holes are the algorithm and its separate correctness theorem. -/

@[expose] public section

open MemoryHierarchyApprox
open scoped NNReal

namespace Paper.Dasgupta2005

def algorithm (k : ℕ) (P V : Type) [Fintype V]
    (hw : Hierarchy k) (original : TaskGraph k P V) : Σ m, TaskGraph k P (Fin m) := by
  sorry

theorem algorithm_correct (k : ℕ) (_hk : 2 ≤ k) (P V : Type) [Fintype V] :
    IsApproxAlgo (algorithm k P V) Cost.Transfer.serial
      (fun _ _ => 8 * Real.nnabs (Real.log (k : ℝ))) := by
  sorry

end Paper.Dasgupta2005
