# Erdős Problem 1028

Colour each pair of distinct vertices of a complete graph by +1 or −1. The imbalance of a vertex subset is the absolute value of the sum of the colours of its pairs. Let H(n) be the smallest possible maximum subset imbalance over all colourings of n vertices.

This Lean development proves all four Formal Conjectures statements, including H(n) = Θ(n³ᐟ²). For every n ≥ 2 the proof gives

    n√n / 576 ≤ H(n) ≤ 2n√n.

Consequently H(n) ≥ n/4 for n ≥ 20,736.

## Proof

For the upper bound, average over signs on all ordered vertex pairs. A subset uses just the coordinates corresponding to its increasing pairs. The exponential moment of its signed sum is bounded using the finite sign recursion and the inequality cosh(t) ≤ exp(t²/2). At t = 1/√n, the sum of both exponential tails over all vertex subsets has mean at most exp(2n). Some colouring has total at most this mean, so every subset has imbalance at most 2n√n.

For the lower bound, fix a colouring and divide the vertices into two consecutive intervals. On the first interval of size m, take a uniformly random sign on each vertex. Each signed column sum Z into the second interval satisfies E[Z²] = m and E[Z⁴] = 3m² − 2m. Splitting according to whether |Z| exceeds 2√m gives E[|Z|] ≥ √m/8. A rectangular sum between the intervals is bounded by three times the maximum subset imbalance, by expanding the sum on the union. Splitting rows and columns by sign yields four rectangles and bounds the total absolute column sum by twelve times that maximum.

## Files and verification

[Erdos1028Imbalance.lean](Erdos1028Imbalance.lean) contains the four theorems. [Challenge.lean](Challenge.lean) contains the reference statements and [Solution.lean](Solution.lean) imports the proof. The finite averaging, moment estimates and graph identities are in [Erdos1028Imbalance](Erdos1028Imbalance/).

Build with `lake build` using the pinned Lean and Mathlib v4.35.0-rc2 toolchain. The local verification transcript is written to `.lake/verification.txt`. Given a checkout of Formal Conjectures, run `python3 scripts/check-upstream.py /path/to/formal-conjectures` to repeat the byte comparisons at the pinned revision.

The source attribution and bibliographic references are recorded in [formalization.yaml](formalization.yaml). The proof code was written independently using Mathlib.

## Development & Verification
- **Production:** Under human maintainer direction (`Eonwoo Yoo`), the AI coding agent (`Codex in Orca (gpt-6.2-astra)`) drafted the original Lean 4 proof modules and packaging from the cited mathematical sources and pinned upstream statements.
- **Self-assessment:** The maintainer (`Eonwoo Yoo`) audited statement and definition fidelity, Mathlib-only source originality, `0 sorry` outside `Challenge.lean`, standard axioms (`propext`, `Classical.choice`, `Quot.sound`), and independent verification via `lake build`, `leanchecker`, and Palomar Comparator (Lean, NanoDa, and con-ron). No independent human domain-expert mathematical referee has reviewed the proof.
