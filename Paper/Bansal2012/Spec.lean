/-
Copyright (c) 2026 MemoryHierarchyApprox contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MemoryHierarchyApprox contributors
-/
module

public import MemoryHierarchyApprox.Cost.Transfer

/-!
# Bansal 2012: proposed graph-refinement contract

Target: one memory link, serial transfer cost, factor `2 + ε` for positive `ε`.
The fixed-request caching reduction and the proposed deterministic offline
rounding guarantee remain proof obligations. This is a Comparator target only.
-/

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
