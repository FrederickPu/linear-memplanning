# Paper specifications and implementations

Each paper has an independent **specification**, **implementation**, and an
actual **Lake Comparator configuration**:

```text
Paper/
├── BarNoy2001/
│   ├── Spec.lean
│   ├── Implementation.lean
│   └── comparator.json
├── Bansal2012/
│   ├── Spec.lean
│   ├── Implementation.lean
│   └── comparator.json
├── Savage1995/
│   ├── Spec.lean
│   ├── Implementation.lean
│   └── comparator.json
└── Dasgupta2005/
    ├── Spec.lean
    ├── Implementation.lean
    └── comparator.json
```

The shared `MemoryHierarchyApprox` library remains independent of these papers.
`Paper.lean` registers the paper library without importing either side of the
challenges.

## Proposed contracts

These are the targets from the formalization plan, **not established results in
this graph model**. Each implementation still needs the algorithm, its proofs,
and any reduction needed to apply the cited paper to this model.

| Paper | Hierarchy | Graph cost | Approximation factor |
| --- | --- | --- | --- |
| [Bar-Noy 2001](BarNoy2001/Spec.lean) | One link, two memory stages | Serial transfer cost | `4` |
| [Bansal 2012](Bansal2012/Spec.lean) | One link, two memory stages; `ε > 0` | Serial transfer cost | `2 + ε` |
| [Savage 1995](Savage1995/Spec.lean) | `k ≥ 1` links, `k + 1` stages | Serial transfer cost | `4k` |
| [Dasgupta 2005](Dasgupta2005/Spec.lean) | `k ≥ 2` links, `k + 1` stages | Serial transfer cost | `8 · abs(ln k)` |

### Cost

These four specs explicitly select `Cost.Transfer.serial`, defined in the
optional [`Cost/Transfer.lean`](../MemoryHierarchyApprox/Cost/Transfer.lean):

```text
serialCost(graph) = Σ links e, bytesCopiedAcross(e, graph) / bandwidth(e)
```

Both directions count. Each adjacent-link copy node contributes its byte count
to that link. Computations, evictions, and local copies contribute zero. This
is a graph cost, not a critical-path or schedule cost. Sharing this accounting
avoids duplicating the formula in four papers; the base library does not import it.

### What every implementation must provide

Each file has exactly two target declarations:

```lean
def algorithm (P V : Type) [Fintype V]
    (hw : Hierarchy 1) (original : TaskGraph 1 P V) :
    Σ m, TaskGraph 1 P (Fin m) := by
  sorry

theorem algorithm_correct (P V : Type) [Fintype V] :
    IsApproxAlgo (algorithm P V) Cost.Transfer.serial (fun _ _ => 4) := by
  sorry
```

This is the Bar-Noy target; the other papers change the parameters and factor.
`algorithm` is the program, with no correctness proofs in its return value and
no feasibility proof as an argument. `algorithm_correct` asserts
`IsApproxAlgo` for that particular program. For every finite input graph and
hardware instance with a feasible memory refinement, the theorem must establish:

1. Return another finite task graph.
2. Prove `original.IsMemRefinement output`: original work is preserved, only
   memory-operation nodes are added, and every topological execution is coherent.
3. Prove `output.Fits hardware`, including intermediate memory-stage bounds.
4. Prove the factor is at least one.
5. Prove, for **every** coherent, physically feasible competitor refining the
   same original graph:

   ```text
   serialCost(output) ≤ factor × serialCost(competitor)
   ```

Tensor sizes and capacities have no extra bounds beyond the shared model.
Bandwidths are positive. The feasibility premise handles instances for which
no coherent graph fitting the hardware exists.

Algorithm entry points are ordinary `def`s: their solver code must compile.
Mathematical costs and proof lemmas may use noncomputable definitions; selecting
a solution by `Classical.choice` is not an executable algorithm implementation.
Conditions such as `ε > 0` and `k ≥ 1` are arguments to the correctness theorem,
not the program. The plain definition can be inspected for algorithmic choices
and complexity independently of the proof. Efficiency is not implied by
`IsApproxAlgo` and remains an additional audit or complexity-proof obligation.

## Comparator boundary

**`Implementation.lean` must not import `Spec.lean`, or vice versa.** They
deliberately define the same two target names in separate Lean environments:
`Paper.<PaperName>.algorithm` and `Paper.<PaperName>.algorithm_correct`.

- `Spec.lean` fixes the program's type and the required correctness theorem.
  Its two `sorry` bodies are intentional Comparator holes, not implemented or
  proved results.
- `Implementation.lean` supplies the program and proof. It may grow helper modules
  under `Implementation/` as the proofs grow.
- `comparator.json` lists `algorithm` in `definition_names`, `algorithm_correct`
  in `theorem_names`, and the exact permitted axioms: `propext`, `Quot.sound`,
  and `Classical.choice`.

The implementation can use previously proved algorithms from other papers
when needed—for example, a single-link algorithm in a multi-link construction.
Its specification remains independent of those implementations.

Comparator checks the algorithm's type and the theorem's statement against the
spec, rejects unapproved axioms, and kernel-checks the submitted definitions and
proofs. The theorem must establish `IsApproxAlgo` for the submitted algorithm;
a proof about a different function or a weaker guarantee does not satisfy it.
Computability is also checked by the Lean compiler when building the ordinary
`def` entry point; the `noncomputable` modifier is not a property of the type that
Comparator compares, so both entry points must remain ordinary definitions.

## Build and check

From the repository root, typecheck a pair:

```sh
lake build Paper.BarNoy2001.Spec Paper.BarNoy2001.Implementation
```

Run the actual Comparator bundled with Lean/Lake 4.36:

```sh
lake comparator --config Paper/BarNoy2001/comparator.json
```

Replace `BarNoy2001` with the desired paper name. Sandboxed Comparator requires
Linux, a compatible installed `bwrap`, and working user namespaces. On Windows,
use a Linux toolchain inside WSL. Bubblewrap 0.12.0 was used for verification;
the installed 0.4.0 version was too old for Comparator's `--clearenv` option.

Comparator also supports `--challenge-from-export` and `--solution-from-export`
for exports produced with the matching toolchain. This project was checked
locally using Windows-produced exports and sandboxed Comparator in WSL; a normal
Linux source build uses the command above.

**Current status:** all four contract pairs typecheck. Each implementation has
exactly two explicit `sorry` stubs, and actual Comparator rejects all four with
`Illegal axiom detected: 'sorryAx'`. A successful Lean build alone does not mean
that a paper's algorithm or approximation bound has been proved.
