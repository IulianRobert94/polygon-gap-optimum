# An optimal regular-polygon model for powerful gaps

[Research paper](paper/polygon-model.pdf) · [LaTeX source](paper/polygon-model.tex) · [Prior work](PRIORITY.md)

**Iulian Robert Andrei** · Independent researcher, Bucharest, Romania · [GitHub](https://github.com/IulianRobert94) · [Email](mailto:andreiiulianrobert@gmail.com)

OpenAI Codex assisted with research, formal proofs, computation and writing. [Prior work and limits](PRIORITY.md).

The smallest exponent in the model of [the proof](Proof.md) is $46/\rho=31.7010423472\ldots$, where $\rho=3-\sqrt{40-72\sqrt{3/11}}$. The numerical value and an attaining example were given by [justin, Proposition 9](https://hexagonmath.org/pdf/2612.02830v1). Here we vary the cover as well as the profile. Equality forces a regular dodecagon, all twelve marks above zero, no other simple points over zero or one, degree 48 and two poles. The proof covers arbitrary assignments of the marked vertices to the two finite fibres.

The model theorem is independent of spectral conjectures. It is not a classification of integer solutions to Erdős #366. Its formal and nonformal parts are separated below.

| Part | Verification |
|---|---|
| Uniform gain comparisons at every size, including a proof of the totient estimate | [Polygon.lean](Polygon.lean) |
| The 527 two-rate node comparisons | [TwoRates.lean](TwoRates.lean) |
| Nonexistence of the degree-42 polynomial identity in characteristic zero | [Obstruction.lean](Obstruction.lean), [Degree42.lean](Degree42.lean) |
| Reduction to 223 other marked configurations and three cases with one extra point | Mathematical proof in [§4](Proof.md), exact modular certificates in [extra.py](extra.py) |
| Integration, interpolation error, geometry of the covers | [Proof.md](Proof.md) |
| Deduction of optimality and the equality conditions from the displayed shape and integral bounds | [Optimal.lean](Optimal.lean) |

The independent [Python checker](check.py) also verifies the small uniform cases and recomputes the node products by partitioning the upper envelope directly. No external Python packages are needed.

## Reproduction

Use the pinned Lean and Mathlib versions and a standard Python 3 interpreter with modular inverses.

```sh
lake exe cache get
lake build
lake env lean verification/Audit.lean
python3 -B check.py
```

Verification outputs are recorded in [verification/Lean.txt](verification/Lean.txt) and [verification/Arithmetic.txt](verification/Arithmetic.txt). The pinned project passed a Lake build with warnings treated as errors and a separate Lean audit. The full written argument is not formalized end to end.

[GitHub Actions](https://github.com/IulianRobert94/polygon-gap-optimum/actions) · [Software Heritage origin](https://archive.softwareheritage.org/browse/origin/?origin_url=https://github.com/IulianRobert94/polygon-gap-optimum) · [Bibliographic record](PRIORITY.md)
