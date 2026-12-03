/-
Copyright (c) 2026 MemoryHierarchyApprox contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MemoryHierarchyApprox contributors
-/
module

public import MemoryHierarchyApprox.Cost.Transfer

/-! Solver-owned entry point. Do not import `Spec`: Comparator compares the two
independent environments. The two pending holes are the executable algorithm and
its separate correctness theorem; Comparator must reject them until completed. -/

@[expose] public section

open MemoryHierarchyApprox
open scoped NNReal

namespace Paper.BarNoy2001

def algorithm (P V : Type) [Fintype V] (hw : Hierarchy 1) (original : TaskGraph 1 P V) :
    Σ m, TaskGraph 1 P (Fin m) := by
  sorry

theorem algorithm_correct (P V : Type) [Fintype V] :
    IsApproxAlgo (algorithm P V) Cost.Transfer.serial (fun _ _ => 4) := by
  sorry

end Paper.BarNoy2001
