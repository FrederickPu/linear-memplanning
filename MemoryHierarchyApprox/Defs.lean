/-
Copyright (c) 2026 MemoryHierarchyApprox contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MemoryHierarchyApprox contributors
-/
module

public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Data.Fintype.EquivFin

/-!
# Unified task graphs and coherent memory refinement

Memory planning transforms a `TaskGraph` into another `TaskGraph`. Computations
and memory operations use the same node/edge representation. `IsMemRefinement`
is a predicate, not a separate kind of plan.

The operational semantics tracks the producer and byte offset of each stored
value. Copies preserve the actual source contents, including stale/uninitialized
contents. Coherence is checked separately and cannot filter out bad schedules.
-/

@[expose] public section

open scoped NNReal

namespace MemoryHierarchyApprox

structure Hierarchy (k : ℕ) where
  cap : Fin (k + 1) → WithTop ℕ
  bw : Fin k → ℝ≥0
  bw_pos : ∀ e, 0 < bw e

structure Address (k : ℕ) where
  stage : Fin (k + 1)
  offset : ℕ
  deriving DecidableEq

structure Region (k : ℕ) where
  base : Address k
  bytes : ℕ
  deriving DecidableEq

def Region.address {k : ℕ} (region : Region k) (i : ℕ) : Address k :=
  ⟨region.base.stage, region.base.offset + i⟩

def Region.Contains {k : ℕ} (region : Region k) (address : Address k) : Prop :=
  address.stage = region.base.stage ∧ region.base.offset ≤ address.offset ∧
    address.offset < region.base.offset + region.bytes

def Region.Fits {k : ℕ} (hw : Hierarchy k) (region : Region k) : Prop :=
  (region.base.offset + region.bytes : WithTop ℕ) ≤ hw.cap region.base.stage

/-- A consumer specifies both which producer it reads and where it reads it.
`sourceOffset` permits a slice of a producer's output. -/
structure Input (k : ℕ) (P : Type) where
  producer : P
  region : Region k
  sourceOffset : ℕ := 0

/-- The payload of an original compute node is preserved in its entirety. -/
structure ComputeOp (k : ℕ) (P : Type) where
  inputs : List (Input k P)
  output : Region k
  unit : Bool
  duration : ℝ≥0

inductive MemOp (k : ℕ) where
  | copy (src dst : Address k) (bytes : ℕ)
  | evict (region : Region k)

inductive Operation (k : ℕ) (P : Type) where
  | compute (producer : P) (task : ComputeOp k P)
  | memory (op : MemOp k)

/-- This is the graph type both before and after memory planning. -/
structure TaskGraph (k : ℕ) (P N : Type) where
  op : N → Operation k P
  edge : N → N → Prop

variable {k : ℕ} {P N M : Type}

/-- Producer identities must identify unique computations, not just equal data. -/
def TaskGraph.UniqueProducers (graph : TaskGraph k P N) : Prop :=
  ∀ n m p task task', graph.op n = .compute p task → graph.op m = .compute p task' → n = m

/-- A byte remembers both its producer and its offset within that output. -/
abbrev Heap (k : ℕ) (P : Type) := Address k → Option (P × ℕ)

def emptyHeap : Heap k P := fun _ => none

noncomputable def writeRegion (heap : Heap k P) (region : Region k)
    (value : ℕ → Option (P × ℕ)) : Heap k P := by
  classical
  exact fun address => if region.Contains address then
    value (address.offset - region.base.offset) else heap address

/-- Copy from the pre-operation heap. In particular, never relabel a copied
value as its intended producer. Overlapping copies have snapshot semantics. -/
noncomputable def execute (heap : Heap k P) : Operation k P → Heap k P
  | .compute producer task => writeRegion heap task.output (fun i => some (producer, i))
  | .memory (.copy src dst bytes) =>
      writeRegion heap ⟨dst, bytes⟩ (fun i => heap ⟨src.stage, src.offset + i⟩)
  | .memory (.evict region) => writeRegion heap region (fun _ => none)

def Input.ReadsProducer (input : Input k P) (heap : Heap k P) : Prop :=
  ∀ i, i < input.region.bytes →
    heap (input.region.address i) = some (input.producer, input.sourceOffset + i)

/-- Only observation is checked here: executing a computation does not first
check this predicate. Thus an overwriting schedule remains a real counterexample. -/
def Operation.ReadsCoherently (op : Operation k P) (heap : Heap k P) : Prop :=
  match op with
  | .compute _ task => ∀ input ∈ task.inputs, input.ReadsProducer heap
  | .memory _ => True

abbrev Trace (k : ℕ) (P : Type) := List (Operation k P)

noncomputable def Trace.run : Trace k P → Heap k P → Heap k P
  | [], heap => heap
  | op :: rest, heap => Trace.run rest (execute heap op)

def Trace.Coherent : Trace k P → Heap k P → Prop
  | [], _ => True
  | op :: rest, heap => op.ReadsCoherently heap ∧ Trace.Coherent rest (execute heap op)

/-- Every complete topological execution is considered, independently of whether
it is coherent. There is no scheduler/coherence restriction hidden in this type. -/
structure TopologicalOrder (graph : TaskGraph k P N) [Fintype N] where
  position : N ≃ Fin (Fintype.card N)
  respects : ∀ n m, graph.edge n m → position n < position m

def TopologicalOrder.trace {graph : TaskGraph k P N} [Fintype N]
    (order : TopologicalOrder graph) : Trace k P :=
  List.ofFn fun i => graph.op (order.position.symm i)

def TaskGraph.IsDAG (graph : TaskGraph k P N) [Fintype N] : Prop :=
  Nonempty (TopologicalOrder graph)

def TaskGraph.Coherent (graph : TaskGraph k P N) [Fintype N] : Prop :=
  ∀ order : TopologicalOrder graph, order.trace.Coherent emptyHeap

/-- Separate physical feasibility from value provenance. Byte addresses make
capacity a physical address bound and permit deliberate buffer reuse. -/
def Adjacent (src dst : Fin (k + 1)) : Prop :=
  src.val + 1 = dst.val ∨ dst.val + 1 = src.val

def Operation.Fits (hw : Hierarchy k) : Operation k P → Prop
  | .compute _ task =>
      let stage : Fin (k + 1) := if task.unit then Fin.last k else 0
      task.output.base.stage = stage ∧ task.output.Fits hw ∧
        ∀ input ∈ task.inputs, input.region.base.stage = stage ∧ input.region.Fits hw
  | .memory (.copy src dst bytes) =>
      (src.stage = dst.stage ∨ Adjacent src.stage dst.stage) ∧
        (Region.mk src bytes).Fits hw ∧ (Region.mk dst bytes).Fits hw
  | .memory (.evict region) => region.Fits hw

def TaskGraph.Fits (hw : Hierarchy k) (graph : TaskGraph k P N) : Prop :=
  ∀ n, (graph.op n).Fits hw

/-- The output is just another graph. All old operations are unchanged, all new
nodes are memory operations, and edges between old nodes are exactly preserved.
New edges may be incident to inserted memory nodes. Coherence and DAG existence
are separate conjuncts so correctness cannot be vacuous or true by construction.
-/
def TaskGraph.IsMemRefinement (original : TaskGraph k P N) (refined : TaskGraph k P M)
    [Fintype M] : Prop :=
  (∃ keep : N ↪ M,
    (∀ n, refined.op (keep n) = original.op n) ∧
    (∀ n m, refined.edge (keep n) (keep m) ↔ original.edge n m) ∧
    (∀ m, (∀ n, keep n ≠ m) → ∃ op, refined.op m = .memory op)) ∧
  refined.IsDAG ∧ refined.Coherent

theorem TaskGraph.IsMemRefinement.coherent {original : TaskGraph k P N}
    {refined : TaskGraph k P M} [Fintype M] (h : original.IsMemRefinement refined) :
    refined.Coherent := h.2.2

theorem TaskGraph.IsMemRefinement.realizable {original : TaskGraph k P N}
    {refined : TaskGraph k P M} [Fintype M] (h : original.IsMemRefinement refined) :
    refined.IsDAG := h.2.1

/-- Every compute node of the output is an unchanged node of the input. -/
theorem TaskGraph.IsMemRefinement.no_new_compute {original : TaskGraph k P N}
    {refined : TaskGraph k P M} [Fintype M] (h : original.IsMemRefinement refined)
    {m : M} {p : P} {task : ComputeOp k P} (hm : refined.op m = .compute p task) :
    ∃ n, original.op n = .compute p task := by
  classical
  obtain ⟨keep, hsame, _, hnew⟩ := h.1
  by_cases hex : ∃ n, keep n = m
  · obtain ⟨n, rfl⟩ := hex
    exact ⟨n, (hsame n).symm.trans hm⟩
  · obtain ⟨op, hop⟩ := hnew m (by simpa using hex)
    rw [hm] at hop
    cases hop

theorem TaskGraph.IsMemRefinement.preserves_uniqueProducers {original : TaskGraph k P N}
    {refined : TaskGraph k P M} [Fintype M] (h : original.IsMemRefinement refined)
    (hu : original.UniqueProducers) : refined.UniqueProducers := by
  classical
  obtain ⟨keep, hsame, _, hnew⟩ := h.1
  intro n m p task task' hn hm
  have old_node : ∀ x p task, refined.op x = .compute p task → ∃ y, keep y = x := by
    intro x p task hx
    by_contra hex
    obtain ⟨op, hop⟩ := hnew x (by simpa using hex)
    rw [hx] at hop
    cases hop
  obtain ⟨n', rfl⟩ := old_node n p task hn
  obtain ⟨m', rfl⟩ := old_node m p task' hm
  exact congrArg keep (hu n' m' p task task'
    ((hsame n').symm.trans hn) ((hsame m').symm.trans hm))

theorem Trace.coherent_append (front back : Trace k P) (heap : Heap k P) :
    (front ++ back).Coherent heap ↔ front.Coherent heap ∧ back.Coherent (front.run heap) := by
  induction front generalizing heap with
  | nil => simp [Trace.Coherent, Trace.run]
  | cons op rest ih => simp only [List.cons_append, Trace.Coherent, Trace.run, ih, and_assoc]

/-- Each individual consumer observes its designated producer, even with other
operations before and after it in the same topological execution. -/
theorem TaskGraph.IsMemRefinement.consumer_reads_producer {original : TaskGraph k P N}
    {refined : TaskGraph k P M} [Fintype M] (h : original.IsMemRefinement refined)
    (order : TopologicalOrder refined) (front back : Trace k P)
    (p : P) (task : ComputeOp k P)
    (hsplit : order.trace = front ++ .compute p task :: back)
    (input : Input k P) (hinput : input ∈ task.inputs) :
    input.ReadsProducer (front.run emptyHeap) := by
  have hc := h.coherent order
  rw [hsplit, Trace.coherent_append] at hc
  exact hc.2.1 input hinput

end MemoryHierarchyApprox
