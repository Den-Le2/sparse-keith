# Finiteness of Keith numbers with few nonzero digits

[![Lean build](https://github.com/Den-Le2/sparse-keith/actions/workflows/lean.yml/badge.svg)](https://github.com/Den-Le2/sparse-keith/actions/workflows/lean.yml)
[![Paper DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25235108.svg)](https://doi.org/10.5281/zenodo.25235108)
[![Software DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25234953.svg)](https://doi.org/10.5281/zenodo.25234953)

**Author:** Dennis Lee · **Paper:** [`paper/sparse-keith.pdf`](paper/sparse-keith.pdf) · **Licenses:** code MIT, paper CC BY 4.0

## Result

A *Keith number* is a number N with d ≥ 2 decimal digits that appears in the
sequence whose first d terms are its digits and in which every later term is
the sum of the previous d terms (e.g. 197: 1, 9, 7, 17, 33, 57, 107, 197).

> **Theorem.** For every fixed k there are only finitely many Keith numbers
> whose decimal expansion has at most k nonzero digits, and a bound on their
> number of digits is effectively computable.

The proof writes the Keith sequence exactly via the generating function
`(1 - 2x + x^(d+1)) K(x) = P(x)`, extracts the main term `2^(t-d) Y`, and
reduces the Keith condition to linear forms in `log 2`, `log 10` and the
logarithm of a rational number, to which Matveev's theorem is applied along
the positions of the nonzero digits.

## Status of verification

* The full argument is formalized in **Lean 4 + Mathlib** (`lean/`, about
  1,770 lines, no `sorry`). The final theorem is `SparseKeith.main_digits` in
  `lean/Main.lean`.
* `#print axioms SparseKeith.main_digits` reports
  `[propext, Classical.choice, Quot.sound, SparseKeith.matveev]`.
  The first three are Lean's standard axioms. **`matveev` is Matveev's lower
  bound in its standard multiplicative form `log |α₁^b₁ ⋯ αₙ^bₙ − 1| > −1.4·30^(n+3)·n^4.5·(1+log B)·A₁⋯Aₙ`,
  specialised to positive rationals (field ℚ, so D = 1), with the extra
  hypotheses `αⱼ ≠ 1` and `bⱼ ≠ 0` that only weaken it.** It is stated as an
  axiom because it is not in Mathlib. The additive form used in the proof is
  derived from it in Lean (`matveev_add`). The statement was compared with the
  form quoted in the literature (Bugeaud–Mignotte–Siksek 2006, Theorem 9), but
  not with Matveev's original paper; please check `lean/Sec4d.lean`.
* Not formalized: the routine passage from a natural number to its digit list
  via `Nat.digits` (the Lean theorem is stated for digit functions).
* The paper has not been peer reviewed.

## Repository layout

```
paper/            main.tex, sparse-keith.pdf (CC BY 4.0)
lean/             Lean 4 project (Mathlib), see table below
scripts/          Python search and sanity-check scripts
AI_USAGE.md       how AI tools were used
CITATION.cff      citation metadata
.zenodo.json      Zenodo metadata for the software record
```

| Paper | Lean file | Main declarations |
|---|---|---|
| Lemma 2.1, Prop. 2.2 | `CoreKeith`, `Exact` | `keith_rec`, `keith_exact` |
| Lemma 3.1 | `Bounds` | `keith_upper`, `keith_lower`, `m_lt` |
| Lemmas 3.2–3.3, Prop. 3.4 | `CBounds`, `MainTerm`, `Prop33` | `cc_second_order`, `sumA`, `sumB`, `prop33` |
| Lemmas 4.1–4.4 | `Sec4a`, `Sec4b`, `Sec4c` | `tailX`, `tailY`, `lam_diff`, `lam_full`, `lam_ne_zero` |
| Theorem 4.5 (axiom), Cor. 4.6, Lemma 4.7 | `Sec4d`, `Sec4e` | `matveev`, `matveev_add`, `lam_lower` |
| Lemmas 4.8–4.9, Prop. 4.10 | `Sec4f` | `step`, `final`, `no_sparse` |
| Lemma 4.11, Prop. 4.12 | `Sec4g`, `Sec4h` | `cut_le`, `asymptotics` |
| Theorem 1.1 | `Main` | `main_digits` |

## Building the Lean proof

Requires [elan](https://github.com/leanprover/elan). The toolchain is pinned in
`lean/lean-toolchain` and Mathlib in `lean/lake-manifest.json`.

```bash
cd lean
lake exe cache get        # download prebuilt Mathlib
lake build                # builds everything; should finish without errors
lake env lean CheckAxioms.lean
```

## Running the scripts

Python 3 with NumPy.

```bash
cd scripts
python3 check_exact_formula.py     # checks Prop. 2.2 on random inputs
python3 check_main_term.py         # measures the main-term error
python3 keith_search.py 14         # all Keith numbers with up to 14 digits
python3 sparse_search.py 45 3      # Keith numbers with <= 3 nonzero digits, up to 45 digits
```

## Use of AI

This work was produced with substantial assistance from Claude (Anthropic),
and the draft was reviewed with Gemini (Google). See [`AI_USAGE.md`](AI_USAGE.md)
and the section "Use of AI tools" in the paper.

## Citation

Paper (preprint): Dennis Lee, *Finiteness of Keith numbers with few nonzero digits*,
Zenodo, 2026. DOI [10.5281/zenodo.25235108](https://doi.org/10.5281/zenodo.25235108)
(all versions: [10.5281/zenodo.25235107](https://doi.org/10.5281/zenodo.25235107)).

Software (this repository, v1.0.1): DOI
[10.5281/zenodo.25234953](https://doi.org/10.5281/zenodo.25234953).

```bibtex
@misc{lee2026sparsekeith,
  author = {Lee, Dennis},
  title  = {Finiteness of Keith numbers with few nonzero digits},
  year   = {2026},
  publisher = {Zenodo},
  doi    = {10.5281/zenodo.25235108},
  note   = {Preprint}
}
```

See also [`CITATION.cff`](CITATION.cff).
