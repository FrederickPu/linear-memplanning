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
proof obligation. The body is a Comparator definition hole, not a proved result.
-/

@[expose] public section

open MemoryHierarchyApprox
open scoped NNReal

namespace Paper.BarNoy2001

/-- Supply a coherent, hardware-feasible factor-four memory-refinement algorithm
for every feasible input, comparing with every feasible competitor refinement. -/
noncomputable def algorithm (P V : Type) [Fintype V] :
    ApproxAlgo 1 P V Cost.Transfer.serial (fun _ _ => 4) := by
  sorry

end Paper.BarNoy2001
