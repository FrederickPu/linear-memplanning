/-
Copyright (c) 2026 MemoryHierarchyApprox contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MemoryHierarchyApprox contributors
-/
module

public import MemoryHierarchyApprox.Cost.Transfer

/-!
# Bar-Noy 2001: proposed graph-refinement contract

Target: one memory link, serial transfer cost, factor four. The reduction from
the paper's resource-allocation/caching setting to this graph model remains a
proof obligation. The two holes specify the program and its correctness theorem;
neither is an implemented or proved result.
-/

@[expose] public section

open MemoryHierarchyApprox
open scoped NNReal

namespace Paper.BarNoy2001

/-- The executable graph transformation, separate from its correctness proof. -/
def algorithm (P V : Type) [Fintype V] (hw : Hierarchy 1) (original : TaskGraph 1 P V) :
    Σ m, TaskGraph 1 P (Fin m) := by
  sorry

/-- Coherence, hardware feasibility, and factor-four approximation. -/
theorem algorithm_correct (P V : Type) [Fintype V] :
    IsApproxAlgo (algorithm P V) Cost.Transfer.serial (fun _ _ => 4) := by
  sorry

end Paper.BarNoy2001
