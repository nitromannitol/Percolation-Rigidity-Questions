# The statements with Mathlib only

A check for [leanprover/comparator](https://github.com/leanprover/comparator): the final theorem, stated without the
libraries.

| File | Content |
|---|---|
| `Vocabulary/Percolation.lean` | Bond percolation, the infinite cluster, its Laplacian and the corrected planes. It imports only Mathlib. |
| `Vocabulary/Statements.lean` | The statement of the theorem. It imports only the file above. |
| `Challenge.lean` | The theorem, with one intentional `sorry`. |
| `Solution.lean` | The same theorem, proved by the library. |
| `comparator.json` | The name of the theorem and the permitted axioms. |
| `Axioms.lean` | The axiom report of the theorem. |

The vocabulary has its own namespace, `IntegerRigidityAudit`. So the comparator does not compare these definitions with
those of the libraries. It compares `Challenge.lean` with `Solution.lean`. In `Solution.lean` the theorem of the library
is given as the proof of the statement written with the vocabulary, so the Lean kernel checks that the two statements
are equal by definition.

The comparator checks that both files state the same theorem, that only `propext`, `Classical.choice` and
`Quot.sound` are used, and that the Lean kernel and nanoda, an independent implementation of the kernel, accept the
proof.

From the root of the repository:

```bash
lake build IntegerRigidity IntegerRigidityAudit
bash scripts/run_comparators.sh
```

The build prints one warning, for the `sorry` of `Challenge.lean`.
