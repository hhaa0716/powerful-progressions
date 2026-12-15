# Verifying the spacing theorem in Lean 4

[Paper, Appendix A](../paper.pdf#page=4) · [Main declarations](Sharp.lean) · [Spacing and stability](Sharp/Spacing.lean) · [Audit](Audit.lean) · [Recorded run](evidence/verify.log)

## Reproduce the checks

Use Git, Python 3.10 or later, and Lean with Lake. The [toolchain file](lean-toolchain) pins Lean 4.34.1. An installation managed by elan selects this version automatically. Python uses only the standard library. A short checkout path is advisable on Windows.

From this directory, run

```sh
python verify.py --cache --replay
```

On the first run, Lake retrieves the dependencies in [lake-manifest.json](lake-manifest.json) and the command requests the relevant Mathlib cache. This needs network access and substantial disk space. The first full build also compiles the 506 upstream modules in [OAI](OAI/). Later runs reuse unchanged build products. With the cache populated you can omit `--cache`. Set `LEAN_NUM_THREADS` to a smaller value if memory is tight. The default in the script is four.

The verification script checks the upstream source inventory and hashes, builds the Lean target, imports the proof in fresh processes for the audits, and checks that the reported axioms belong to the standard set. With `--replay` it runs Lean's `leanchecker` and requires the modules listed in its output to match the local proof sources. The recorded run used cached Mathlib and compiled upstream imports. The replay checks the local modules with Lean's own kernel in those imported environments.

Other checks are available independently.

| Command | Scope |
|---|---|
| `python verify.py --conditional --cache` | Build the reduction from the explicit integer abc premise using `Sharp.Patterns` and Mathlib. This target does not import the upstream proof. |
| `python verify.py --sources-only` | Offline comparison with the bundled source manifest and a supplementary local source scan. No Lean proof checking. |
| `lake env lean Audit.lean` | After building, inspect the final types and axiom dependencies. |
| `lake env leanchecker -v Sharp` | Replay the local declarations against their compiled imports. |

## Compare the statement with the paper

Read [`Sharp.elementary`](Sharp.lean) first. Its conclusion expands every problem-specific predicate. The pair has positive coordinates. The condition holds for every offset below the length and for every prime. The bound has **one constant for infinitely many distinct pairs**. For positive exponents these pairs necessarily have unbounded first coordinates.

| Result | Lean declaration | Where to look |
|---|---|---|
| Theorem 1, admissible exponents and infimum | `Sharp.exact_admissible`, `Sharp.elementary` | [Main statements](Sharp.lean), [infinite sets](Sharp/Infinite.lean) |
| Lower bound with any positive loss and upper bound at the endpoint | `Sharp.exact_rates` | [Main statements](Sharp.lean) |
| Proposition 2, joint bound on step and gcd for d ≤ N | `Sharp.exact_pattern_spacing` | [Spacing](Sharp/Spacing.lean) |
| Lemma 3, prime-power argument | `Sharp.shape_rad_bound` | [ShapeRad](Sharp/ShapeRad.lean), including the local divisibility proof for the radical of bF |
| Theorem 4, fixed offsets and liminf | `Sharp.exact_pattern`, `Sharp.shape_upper` | [Main statements](Sharp.lean), [Pell construction](Sharp/ShapePell.lean) |
| Corollary 5, limiting gcd exponent | `Sharp.exact_pattern_near`, `Sharp.exact_near` | [Spacing](Sharp/Spacing.lean), [main statements](Sharp.lean) |
| Four terms | `Sharp.four_terms` | [Main statements](Sharp.lean) |

The finite offset set is fixed. Its elements are nonnegative integers. The sharp exponent theorem assumes that it contains zero and has at least four elements. The spacing and gcd estimates also work without the zero-offset assumption. The formal gcd limit immediately gives the printed statement for the reduced step by subtraction of logarithms.

## Proof and trust boundary

1. [Base](Sharp/Base.lean) defines the classical integer abc inequality. [Bridge](Sharp/Bridge.lean) checks equality with the upstream proposition by `rfl` and applies the actual proof. The final theorems have no abc premise. In contrast, [the conditional audit](AuditConditional.lean) includes implications with an explicit mathematical premise. A short axiom list alone cannot distinguish these two types.
2. [MarkedABC](Sharp/MarkedABC.lean) obtains the required radical estimate from abc using shifted products. [ShapeHeight](Sharp/ShapeHeight.lean) removes missing offsets. The paper cites Granville's binary form theorem for the same step.
3. [ShapeRad](Sharp/ShapeRad.lean) handles a prime occurring exactly once in the reduced product. [Spacing](Sharp/Spacing.lean) keeps the fourth power of the step in the logarithmic inequality. The limit argument may use the weaker consequence in [ShapeLower](Sharp/ShapeLower.lean).
4. [ShapePell](Sharp/ShapePell.lean) constructs the upper bound by an explicit Pell recurrence in place of the paper's invocation of McDaniel. [ShapeLimit](Sharp/ShapeLimit.lean) verifies the lower limit using inhabited tails and positive logarithmic denominators.

The [complete audit](Audit.lean) checks twelve declarations. The reported axioms are `propext`, `Classical.choice` and `Quot.sound`. There is no custom axiom for abc, no proof placeholder, and no native decision procedure in the local proofs. This verification concerns the formal statements. It does not establish bibliographic priority or verify the separate logarithmic improvement attributed to Bajpai, Bennett and Chan.

## Pinned sources

* [Mathlib](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612) and its dependencies are pinned in the Lake manifest.
* [OpenAI mathematics repository](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean), Git revision `0a7d702ba75db81ba09de7600adeefcd637588c1`. The [reduction](OAI/NumberTheory/ABC/Rational/Reduction.lean), [finite obstruction](OAI/NumberTheory/ABC/FiniteObstruction.lean) and their transitive imports are included unchanged. Paths in [upstream-blobs.json](upstream-blobs.json) are relative to the upstream `lean/` directory. Git blob IDs allow comparison to this revision. The bundled manifest by itself is an integrity check, independent of proof verification.
* The upstream files in `OAI/` are reproduced under their [Apache License 2.0](LICENSE-OAI). The original proofs in `Sharp/` and the manuscript are separate from this upstream distribution.
