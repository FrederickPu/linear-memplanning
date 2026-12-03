/-
Copyright (c) 2026 MemoryHierarchyApprox contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MemoryHierarchyApprox contributors
-/
module

public import MemoryHierarchyApprox.Cost.Transfer

/-! Pending implementation. Keep this import tree independent of `Spec`.
Comparator must reject the target until its implementation hole is filled. -/

@[expose] public section

open MemoryHierarchyApprox
open scoped NNReal

namespace Paper.Bansal2012

noncomputable def algorithm (P V : Type) [Fintype V] (ε : ℝ≥0) (_hε : 0 < ε) :
    ApproxAlgo 1 P V Cost.Transfer.serial (fun _ _ => 2 + ε) := by
  sorry

end Paper.Bansal2012
