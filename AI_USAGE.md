# Use of AI tools

This project was carried out by the author (pen name **Dennis Lee**) in one
extended conversation with **Claude** (Anthropic, model *Claude Opus 5.5*,
in the Claude app) on 15 December 2026. A draft of the paper was then
reviewed with **Gemini** (Google). This file records who did what, so that
readers can judge the work accordingly.

## Workflow

1. **Problem choice.** The author asked whether there are infinitely many
   Keith numbers, and rejected the answer "this is an open problem",
   asking instead for a new approach.
2. **Experiments.** Claude wrote and ran Python code: a meet-in-the-middle
   search (all Keith numbers up to 14 digits, matching OEIS A050235) and a
   search for structured infinite families. The search for Keith numbers
   with few nonzero digits found none beyond 5 digits, which suggested the
   finiteness statement proved here.
3. **Proof.** Claude proposed the exact generating-function formula, the
   main-term estimate and the reduction to linear forms in `log 2` and
   `log 10`, and wrote the proof using Matveev's theorem. The author kept
   asking for completion and checking rather than accepting partial results.
4. **Formalization.** At the author's request, Claude formalized the whole
   argument in Lean 4 + Mathlib, iterating against the compiler. The author
   enabled the network access needed to install Lean and Mathlib. Several
   details changed during formalization: the bound on the index became
   `t < 9d` (was `t ≤ 6d`), the relative error became `810·S0·d²/2^d`, and
   the induction was restructured around cutoff positions.
5. **Review.** The author obtained a review of the draft from Gemini. Its
   points were addressed in the final version:
   * the case `α₃ = 1` in Matveev's theorem (remark added after Theorem 4.5);
   * explicit conditions on the size of `d` (Proposition 4.12, all proved in Lean);
   * integrality of `2^(t-d-P)` in the non-vanishing lemma (now stated);
   * typesetting errors in the draft (the final paper was rewritten in LaTeX);
   * full bibliographic data for Bravo–Guzmán–Luca (Lithuanian Math. J. 53 (2013)).
   The suggested follow-up (a complete determination of Keith numbers with at
   most 2 or 3 nonzero digits by Baker–Davenport reduction) is listed as
   future work and was not done.
6. **Checking the axiom.** At the author's request, Claude compared the
   Lean axiom with the statement of Matveev's theorem as quoted in the
   literature. The first version used the additive form `Σ bⱼ log αⱼ`, while
   the standard statement concerns `∏ αⱼ^bⱼ − 1`. The axiom was restated in
   the standard multiplicative form (with extra hypotheses `αⱼ ≠ 1`, `bⱼ ≠ 0`,
   which only weaken it); the additive form is now derived in Lean, the case
   `X_P/Y_P = 1` is handled by a two-logarithm application, and the constant
   `C3` was doubled. The comparison used secondary sources, not Matveev's
   original paper.
7. **Publication.** The author chose the format (English paper, GitHub,
   Zenodo), the pen name and the licenses.

## What has and has not been checked

* Checked by machine: every step of the proof, by Lean, **conditional on the
  axiom `SparseKeith.matveev`**.
* Not checked by machine: that the axiom states Matveev's theorem correctly;
  that the Lean definitions match the informal definitions; the passage from
  natural numbers to digit lists; the Python computations.
* Not checked by a human expert: the author has not verified every step by
  hand, and the paper has not been peer reviewed. A quick literature search
  found no earlier proof of the theorem, but novelty is not guaranteed.

Corrections and reviews are welcome via GitHub issues.
