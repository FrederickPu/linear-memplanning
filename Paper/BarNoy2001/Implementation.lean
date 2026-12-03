/-
Copyright (c) 2026 MemoryHierarchyApprox contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MemoryHierarchyApprox contributors
-/
module

public import MemoryHierarchyApprox.Cost.Transfer

/-! Solver-owned entry point. Do not import `Spec`: Comparator compares the two
independent environments. This implementation is pending and must be rejected
until the algorithm and all `ApproxAlgo` proof fields replace the hole. -/

@[expose] public section

open MemoryHierarchyApprox
open scoped NNReal

namespace Paper.BarNoy2001

noncomputable def algorithm (P V : Type) [Fintype V] :
    ApproxAlgo 1 P V Cost.Transfer.serial (fun _ _ => 4) := by
  sorry

end Paper.BarNoy2001
