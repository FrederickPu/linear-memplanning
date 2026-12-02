/-
Copyright (c) 2026 MemoryHierarchyApprox contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MemoryHierarchyApprox contributors
-/
module

public import MemoryHierarchyApprox.Approx
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Order.Preorder.Finite

/-! A graph-to-graph memory refinement and genuine coherence counterexamples. -/

@[expose] public section

open scoped NNReal

namespace MemoryHierarchyApprox.Examples

def hardware : Hierarchy 1 where
  cap _ := 2
  bw _ := 1
  bw_pos _ := zero_lt_one

def source : Address 1 := ⟨0, 0⟩
def destination : Address 1 := ⟨1, 0⟩

def producer : Operation 1 ℕ := .compute 0
  ⟨[], ⟨source, 1⟩, false, 1⟩

def consumer : Operation 1 ℕ := .compute 1
  ⟨[⟨0, ⟨destination, 1⟩, 0⟩], ⟨⟨1, 1⟩, 1⟩, true, 1⟩

def transfer : Operation 1 ℕ := .memory (.copy source destination 1)

def overwrite : Operation 1 ℕ := .compute 2
  ⟨[], ⟨destination, 1⟩, true, 1⟩

/-- Exactly the same graph type is used on both sides of memory planning. -/
def original : TaskGraph 1 ℕ (Fin 2) where
  op n := if n = 0 then producer else consumer
  edge n m := n < m

def refined : TaskGraph 1 ℕ (Fin 3) where
  op n := if n = 0 then producer else if n = 1 then transfer else consumer
  edge n m := n < m

theorem transfer_trace_coherent : Trace.Coherent [producer, transfer, consumer] emptyHeap := by
  simp [Trace.Coherent, Operation.ReadsCoherently, Input.ReadsProducer, execute,
    writeRegion, Region.Contains, Region.address, emptyHeap,
    producer, consumer, transfer, source, destination, Nat.lt_one_iff]

theorem intervening_write_incoherent :
    ¬Trace.Coherent [producer, transfer, overwrite, consumer] emptyHeap := by
  simp [Trace.Coherent, Operation.ReadsCoherently, Input.ReadsProducer, execute,
    writeRegion, Region.Contains, Region.address, emptyHeap,
    producer, consumer, transfer, overwrite, source, destination, Nat.lt_one_iff]

/-- A copy must propagate the bad source contents, not the intended identity. -/
theorem overwritten_source_copy_incoherent :
    ¬Trace.Coherent [producer, .memory (.evict ⟨source, 1⟩), transfer, consumer] emptyHeap := by
  simp [Trace.Coherent, Operation.ReadsCoherently, Input.ReadsProducer, execute,
    writeRegion, Region.Contains, Region.address, emptyHeap,
    producer, consumer, transfer, source, destination, Nat.lt_one_iff]

theorem refined_coherent : refined.Coherent := by
  intro order
  have hmono : StrictMono (fun i : Fin 3 => (order.position i : Fin 3)) :=
    fun _ _ h => order.respects _ _ h
  have hpos (i : Fin 3) : order.position i = i := hmono.apply_eq
  have hsym (i : Fin 3) : order.position.symm i = i := by
    simpa only [hpos] using order.position.symm_apply_apply i
  change Trace.Coherent (List.ofFn (fun i : Fin 3 => refined.op (order.position.symm i))) emptyHeap
  simp only [hsym]
  simpa [TopologicalOrder.trace, List.ofFn_succ, hsym, refined] using transfer_trace_coherent

theorem memory_refinement : original.IsMemRefinement refined := by
  let keep : Fin 2 ↪ Fin 3 :=
    ⟨fun i => if i = 0 then 0 else 2, by
      intro i j h
      fin_cases i <;> fin_cases j <;> simp_all⟩
  refine ⟨⟨keep, ?_, ?_, ?_⟩, ?_, refined_coherent⟩
  · intro n
    fin_cases n <;> rfl
  · intro n m
    change ((if n = 0 then 0 else 2 : Fin 3) < (if m = 0 then 0 else 2)) ↔ n < m
    fin_cases n <;> fin_cases m <;> decide
  · intro m fresh
    fin_cases m
    · exact (fresh 0 rfl).elim
    · exact ⟨.copy source destination 1, rfl⟩
    · exact (fresh 1 rfl).elim
  · exact ⟨⟨Equiv.refl _, fun _ _ h => h⟩⟩

theorem refined_fits : refined.Fits hardware := by
  intro n
  fin_cases n <;>
    norm_num [refined, producer, consumer, transfer, Operation.Fits, Region.Fits,
      hardware, source, destination, Adjacent]

theorem mem_feasible : original.MemFeasible hardware :=
  ⟨3, refined, memory_refinement, refined_fits⟩

/-- Removing the transfer dependency exposes an incoherent topological order;
it is not excluded by the execution semantics. -/
def underconstrained : TaskGraph 1 ℕ (Fin 3) where
  op := refined.op
  edge _ _ := False

def badOrder : TopologicalOrder underconstrained where
  position := Equiv.swap 1 2
  respects _ _ h := h.elim

theorem underconstrained_not_coherent : ¬underconstrained.Coherent := by
  intro h
  have hc := h badOrder
  have ht : badOrder.trace = [producer, consumer, transfer] := by
    change List.ofFn (fun i : Fin 3 => underconstrained.op ((Equiv.swap 1 2).symm i)) = _
    simp [Equiv.symm_swap, Equiv.swap_apply_def, List.ofFn_succ, underconstrained, refined]
  rw [ht] at hc
  simp [Trace.Coherent, Operation.ReadsCoherently,
    Input.ReadsProducer, execute, writeRegion, Region.Contains, Region.address,
    emptyHeap, producer, consumer, transfer, source, destination, Nat.lt_one_iff] at hc

end MemoryHierarchyApprox.Examples
