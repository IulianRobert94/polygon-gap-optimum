# Scope and prior work

Research note dated 26 December 2026. **Iulian Robert Andrei** · Independent researcher, Bucharest, Romania · [GitHub](https://github.com/IulianRobert94) · [Email](mailto:andreiiulianrobert@gmail.com). OpenAI Codex assisted as a tool.

## What is compared

The value $46/\rho$ and a construction attaining it already appear in [J]. The issue here is whether the same isolated estimates can give a strictly smaller value when the rational cover itself varies. The theorem covers every regular polygon size, every distribution of the marked simple points between the two fibres, extra unmarked simple points, arbitrary nonnegative weights and arbitrary measurable profiles of order at most two with compact support. The charges and the cost per pole are fixed as in [the definition](Proof.md).

This is a deduction in an explicit mathematical model. Its proof does not invoke a spectral inequality. A bound for actual integers, with a cutoff and a gap exponent, needs additional inputs. In particular this note does not settle [Erdős #366](https://www.erdosproblems.com/366).

## Sources

* [J] justin, [*Explicit gaps between cube-full and powerful integers*](https://hexagonmath.org/pdf/2612.02830v1), Hexagon 2612.02830v1, §§3–6. Proposition 9 optimizes the isolated estimates with a fixed degree-48 cover. It supplies the two-band profile and exponent. The last paragraph of §6 specifies the scope of that optimization.
* [F] Minh Khoa Pham, [*Optimal cyclotomic, pentagonal, and hexagonal Kummer covers for the spectral height inequality*](https://hexagonmath.org/pdf/2612.03207v2#page=6), Hexagon 2612.03207v2, §2.2. The table of charges in this note uses the canonical full-root and half-root flag energies there, including prime-power exceptions. That Kummer comparison and the independent-order objective studied here are different optimization problems.
* Minh Khoa Pham, [*Free fibres: dihedral and Platonic covers in the spectral height method*](https://hexagonmath.org/pdf/2612.03212v2), Hexagon 2612.03212v2. This analyzes other orbits and single-interval comparisons. Its conclusions about Platonic groups are separate from the restrictions of the present theorem.
* Zen-U Hotta, [*Beal’s conjecture, Pillai’s equation and the strong Fermat–Catalan conjecture*](https://hexagonmath.org/pdf/2612.02415v1), Hexagon 2612.02415v1, §§8–9. This is the background for the quartic used in [J].
* Santiago Pineda Montoya, [*Spectral gaps and powerful neighbours*](https://hexagonmath.org/pdf/2612.06748v1#page=45), Hexagon 2612.06748v1, §§5 and 9. The question at the end of §9 asks to combine the smaller cutoff and the smaller gap exponent. That is a separate issue. The present note bounds the isolated exponent without addressing the cutoff.

The literature check covered the versioned articles above and searches involving the degree-48 cover, Belyi and Shabat polynomials, cyclotomic models, explicit Hall bounds and the numerical gap exponent. No priority claim is made. Neither the formal proof for degree 42 nor the other polynomial exclusions are attributed to the above sources.

## Verification record

Local [Lean audit](verification/Lean.txt) and [arithmetic checks](verification/Arithmetic.txt) on 26 December 2026.

A further search on 26 December 2026 compared the Hexagon entries for [2612.02830](https://hexagonmath.org/2612.02830v1) and [2612.06748](https://hexagonmath.org/2612.06748v1) and [Pineda Montoya’s public LaTeX source](https://github.com/sapinedamo/weak-campana-sums/blob/d50f65215f30efbd4eb956d07caa806623401999/paper/series/III_Gaps.tex) against searches for optimal regular configurations, the degree-42 obstruction and the independent-orders exponent. No earlier treatment of the same result was identified in the material checked. Search coverage is incomplete.

## Public record

The initial public version is dated 26 December 2026. See the [commit history](https://github.com/IulianRobert94/polygon-gap-optimum/commits/main/) for the timestamp and [GitHub Actions](https://github.com/IulianRobert94/polygon-gap-optimum/actions) for the status of the public verification. A public timestamp establishes availability of this version. Worldwide priority requires separate bibliographic evidence.
