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

namespace Paper.Savage1995

noncomputable def algorithm (k : ℕ) (_hk : 1 ≤ k) (P V : Type) [Fintype V] :
    ApproxAlgo k P V Cost.Transfer.serial (fun _ _ => 4 * (k : ℝ≥0)) := by
  sorry

end Paper.Savage1995
