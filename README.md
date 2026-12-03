# MemoryHierarchyApprox

Lean 4 proofs for **memory-planning approximation algorithms on a linear memory
hierarchy connecting two compute units**.

## The hardware

```text
unitLeft ↔ [stage 0] ↔ [stage 1] ↔ ··· ↔ [stage k] ↔ unitRight
```

The left unit computes using memory at **stage 0**. The right unit computes using
memory at **stage k**. The stages in between hold and relay data.

- Each stage `i` has a capacity `Mᵢ`, finite or infinite.
- Each link from stage `i` to stage `i + 1` has a positive bandwidth `Bᵢ`.
- Data moves in either direction, one adjacent memory link at a time.

For example, a value produced on the left and needed on the right must travel
through the intervening stages. Each destination region must fit in its stage's
memory. Buffers can be reused, but their contents must survive until the
consumers that need them have read them.

`Hierarchy k` describes the `k + 1` memory stages and `k` links. `TaskGraph`
describes the work assigned to the two units and the dependencies between tasks.

## What memory planning does

**A memory planner takes a task graph and returns another task graph.**
Computations and memory operations are nodes of the same graph. The planner
inserts copies, evictions, and edges connecting those memory operations to the
work that needs them.

Suppose task `A` runs on the left and task `B` on the right needs its output.
The planner adds a route such as:

```text
A (unitLeft) → copy 0→1 → ··· → copy (k−1)→k → B (unitRight)
```

`A` and `B` retain their original operations and their existing dependency edge.
Only memory-operation nodes are added; new edges are incident to those nodes.
There is no separate memory-plan object: the result is an ordinary `TaskGraph`.

## What makes the result correct?

**Every consumer must read the bytes its designated producer wrote.**

It is not enough to copy a value once. If another operation overwrites the buffer
before the consumer reads it, that execution is incorrect. The inserted ordering
constraints must guarantee correct reads in **every topological execution of the
resulting graph**.

The formalization expresses this with:

- `original.IsMemRefinement refined`: original nodes, operations, and edges are
  preserved; all added nodes are memory operations; the result has a topological
  execution; and every such execution has coherent reads.
- `refined.Fits hardware`: accessed regions fit their stage capacities,
  computations access their unit's endpoint memory, and copies are local or
  between adjacent stages.

Memory is modeled byte by byte. Each stored byte records its producer and its
offset in that producer's output. A copy carries the actual source contents;
an eviction clears them. This lets the proofs detect missing copies, wrong data,
and intervening overwrites. Operations execute atomically in this model.

`Trace.Coherent` checks one execution. `TaskGraph.Coherent` checks every
topological execution, starting with empty memory.

## What is approximated?

Each paper defines **its own cost on graphs** and proves an approximation factor
for a separately defined algorithm. The predicate `IsApproxAlgo` states:

```text
cost(planned graph) ≤ N × cost(any feasible memory refinement of the same input)
```

The algorithm must produce a coherent refinement that fits the hardware.
Its guarantee applies to inputs for which such a refinement exists
(`TaskGraph.MemFeasible`).

The algorithm is a plain graph-to-graph function. Its correctness is a separate
theorem; for example, a factor-four contract has this shape:

```lean
def algorithm (hw : Hierarchy k) (original : TaskGraph k P V) :
    Σ m, TaskGraph k P (Fin m) := by
  sorry

theorem algorithm_correct :
    IsApproxAlgo algorithm paperCost (fun _ _ => 4) := by
  sorry
```

The shared formalism supplies graph semantics, coherence, hardware feasibility,
and this approximation interface. Each paper supplies its cost, algorithm, and
approximation proof. Feasibility is a premise of the guarantee, not an argument
to the program. Keeping code separate makes its operations and running time
auditable; the predicate itself does not assert an efficiency bound.

## Current implementation

The shared foundations and checked examples are implemented. Each paper now has
a specification and a separate implementation entry point under `Paper/`:

| Paper | Target hierarchy | Target factor |
| --- | --- | --- |
| [Bar-Noy 2001](Paper/BarNoy2001/Spec.lean) | One link | `4` |
| [Bansal 2012](Paper/Bansal2012/Spec.lean) | One link, `ε > 0` | `2 + ε` |
| [Savage 1995](Paper/Savage1995/Spec.lean) | `k ≥ 1` links | `4k` |
| [Dasgupta 2005](Paper/Dasgupta2005/Spec.lean) | `k ≥ 2` links | `8 · abs(ln k)` |

These are **proposed contracts**, with serial transfer cost as their objective.
The individual algorithms and the reductions from the papers remain to be
proved. Each implementation currently has two explicit holes—the algorithm and
its correctness theorem—which Comparator rejects.
See [paper contracts and the Comparator workflow](Paper/README.md).

| File | Contents |
| --- | --- |
| [`Defs.lean`](MemoryHierarchyApprox/Defs.lean) | Hierarchy, unified task graph, memory semantics, coherence, and refinement |
| [`Approx.lean`](MemoryHierarchyApprox/Approx.lean) | Plain algorithm signature, graph costs, feasible inputs, and `IsApproxAlgo` |
| [`Examples.lean`](MemoryHierarchyApprox/Examples.lean) | Correct transfer insertion and counterexamples involving overwrites, eviction, and missing ordering |
| [`Cost/CriticalPath.lean`](MemoryHierarchyApprox/Cost/CriticalPath.lean) | Optional weighted-path lemmas for papers that need them |
| [`Cost/Transfer.lean`](MemoryHierarchyApprox/Cost/Transfer.lean) | Optional transfer accounting selected by the four paper specs |

Each paper directory contains `Spec.lean`, `Implementation.lean`, and
`comparator.json`. The two Lean modules have independent import trees;
**the implementation does not import its spec**. Checks use `lake comparator`
itself, with the standard Lean axioms as the explicit allowlist.

## Build

Pinned to Lean and Mathlib `v4.36.0`.

```sh
lake update
lake exe cache get Mathlib.Basic.NNReal.Basic Mathlib.Data.Fintype.EquivFin Mathlib.Tactic.FinCases Mathlib.Tactic.NormNum Mathlib.Order.Preorder.Finite
lake build
```

To also check the examples and optional path lemmas:

```sh
lake build MemoryHierarchyApprox.Examples MemoryHierarchyApprox.Cost.CriticalPath
```
