/-
Copyright (c) 2026 MemoryHierarchyApprox contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MemoryHierarchyApprox contributors
-/
module

public import MemoryHierarchyApprox.Approx

/-!
# Optional graph-level transfer costs

Paper specifications may share this accounting without making it part of the
base semantics. Each copy node contributes its bytes to the adjacent link it
uses, in either direction. Computations, evictions, and local copies contribute
zero. Hardware feasibility separately rules out non-adjacent copies.
-/

@[expose] public section

open scoped NNReal

namespace MemoryHierarchyApprox.Cost.Transfer

variable {k : ℕ} {P N : Type}

def UsesLink (e : Fin k) (src dst : Address k) : Prop :=
  (src.stage.val = e.val ∧ dst.stage.val = e.val + 1) ∨
    (dst.stage.val = e.val ∧ src.stage.val = e.val + 1)

noncomputable def bytesOnLink (e : Fin k) : Operation k P → ℕ := by
  classical
  exact fun op => match op with
    | .memory (.copy src dst bytes) => if UsesLink e src dst then bytes else 0
    | _ => 0

noncomputable def linkBytes (e : Fin k) (graph : TaskGraph k P N) [Fintype N] : ℕ :=
  ∑ n, bytesOnLink e (graph.op n)

/-- Total sequential DMA time: sum of link bytes divided by link bandwidth.
This is a cost of the graph's copy nodes, independent of execution order. -/
noncomputable def serial : TaskGraph.Cost k P :=
  fun hw graph => ∑ e : Fin k, (linkBytes e graph : ℝ≥0) / hw.bw e

end MemoryHierarchyApprox.Cost.Transfer
