# Accumulation points and small values of the group-theoretical Gauss function

[![CI](https://github.com/alex-reysa/gauss-group-function-lean/actions/workflows/lean_ci.yml/badge.svg)](https://github.com/alex-reysa/gauss-group-function-lean/actions/workflows/lean_ci.yml)
[![Lean 4](https://img.shields.io/badge/Lean-v4.20.0-blue)](https://lean-lang.org)
[![License: MIT](https://img.shields.io/badge/code-MIT-green)](LICENSE)
[![Paper: CC BY 4.0](https://img.shields.io/badge/paper-CC%20BY%204.0-lightgrey)](https://creativecommons.org/licenses/by/4.0/)
[![arXiv](https://img.shields.io/badge/arXiv-2611.36760-b31b1b)](https://arxiv.org/abs/2611.36760)

**Alejandro Rey Sanchez** (Independent Researcher, Switzerland)

arXiv: [arXiv:2611.36760](https://arxiv.org/abs/2611.36760) [math.GR] · Paper (PDF): [`paper/main.pdf`](paper/main.pdf) · Source: [`paper/main.tex`](paper/main.tex) · arXiv bundle: [`arxiv/arxiv_submission.tar.gz`](arxiv/arxiv_submission.tar.gz)

This repository contains the paper and a complete Lean 4 / Mathlib formalization of its main results,
together with an independent exact Python verifier.

## Abstract

For a finite group $G$, Fasolă and Tărnăuceanu introduced the group-theoretical Gauss function
$f(G)=\frac{1}{|G|}\sum_{H\le G}|\mathrm{Aut}(H)|$. Tărnăuceanu ([arXiv:2611.34371](https://arxiv.org/abs/2611.34371))
solved three open problems about $f$ and asked for the accumulation points of $\mathrm{Im}(f)$, or whether
$\mathrm{Im}(f)$ is closed and discrete in $[1,\infty)$. Using the identity $S(G)=\sum_{[H]}|\mathrm{Inj}(H,G)|$ we obtain
closed forms of $f$ for all rank-2 abelian $p$-groups, for $\mathbb{Z}_{p^k}\times\mathbb{Z}_p^r$, and for the modular
$p$-groups $M_{p^n}$. In particular $f(\mathbb{Z}_{2^k}\times\mathbb{Z}_2)=3-2^{-k}\to 3=f(D_{10})$, so $\mathrm{Im}(f)$ is not
discrete. Coprime multiplicativity gives infinitely many accumulation points, and every finite derived set
$\mathrm{Im}(f)^{(r)}$ is nonempty and contains non-integers, so the Cantor–Bendixson rank of the closure is at least $\omega$.
We classify the finite abelian groups with $f(G)<3$ (so $3$ is the smallest accumulation point on abelian groups),
give an elementary proof of Fasolă–Tărnăuceanu's bound $f\ge 5/2$ for noncyclic abelian groups, and correct four
entries of Table 1 and two inline computations of arXiv:2611.34371, including
$|\mathrm{Aut}(\mathbb{Z}_9\rtimes\mathbb{Z}_{2^k})|=27\cdot 2^k$ and $f(\mathbb{Z}_9\rtimes\mathbb{Z}_{2^k})=5$ for all $k\ge 1$.

## Main results and their Lean declarations

All declarations are in the namespace `GaussGroupF`. Every one of the 65 headline declarations listed in
[`Axioms.lean`](Axioms.lean) depends only on the standard axioms `propext`, `Classical.choice`, `Quot.sound`.

| Paper | Statement | Lean declaration(s) |
|---|---|---|
| Lemma 2.1 | $\sum_{K\cong H}\lvert\mathrm{Aut} K\rvert=\lvert\mathrm{Inj}(H,G)\rvert$ | `sum_card_mulAut_iso_eq_card_inj` |
| Prop. 2.3 | $f$ is multiplicative on coprime direct products | `f_mul_coprime`, `S_mul_coprime` |
| Thm 3.1 | closed form of $f(\mathbb{Z}_{p^a}\times\mathbb{Z}_{p^b})$ | `f_zmod_pow_mul_zmod_pow` |
| Cor. 3.2 | $f(\mathbb{Z}_{p^k}\times\mathbb{Z}_p)=p^2-p+1-\frac{p-1}{p^k}$ | `f_zmod_pow_mul_zmod`, `f_two_pow_mul_two` |
| Thm 3.3 | closed form of $f(\mathbb{Z}_{p^k}\times\mathbb{Z}_p^r)$ | `f_zmod_pow_mul_elem_ab` |
| Thm 3.4 | $\lvert\mathrm{Aut} M_{p^n}\rvert=p^n(p-1)$, $f(M_{p^n})=2p-1-\frac{p-1}{p^{n-1}}$ | `natCard_mulAut_modularPGroup`, `f_modularPGroup` |
| Thm 4.1 | $3\in\mathrm{Im}(f)\cap\mathrm{Im}(f)'$; $\mathrm{Im}(f)$ is not discrete | `not_discrete_ImF`, `three_mem_ImF`, `accPt_three_in_ImF` |
| Thm 4.2 | infinite families of accumulation points | `accPt_prime_in_ImF`, `accPt_rank2_in_ImF`, `accPt_elem_ab_in_ImF`, `accPt_two_mul_prime_sub_one`, `accPt_mul_of_tendsto_pgroup` |
| Thm 4.3 | $\prod_i(p_i^2-p_i+1)\in\mathrm{Im}(f)^{(r)}$; CB rank $\ge\omega$ | `prod_primes_mem_derivedSet`, `derivedSet_nonempty` |
| Cor. 4.5 | every $\mathrm{Im}(f)^{(r)}$ contains a non-integer, e.g. $35/2$ | `derivedSet_contains_nonInteger`, `thirtyFive_div_two_mem_derivedSet` |
| Thm 5.1 | $S(P)\ge\lvert P\rvert+(\lvert P\rvert-1)(\lvert\Omega_1(P)\rvert-p)$; equality case | `S_add_abelian_pgroup_lower_bound`, `f_abelian_pgroup_ge`, `f_abelian_pgroup_eq_five_halves_iff` |
| Thm 5.2 | abelian $G$: $f(G)<3$ iff cyclic or $(\mathbb{Z}_{2^k}\times\mathbb{Z}_2)\times\mathbb{Z}_m$, $m$ odd | `f_abelian_lt_three_iff`, `f_abelian_lt_three_iff_values` |
| Cor. 5.3 | [FT23, Thm 1.4]: noncyclic abelian $\Rightarrow f\ge 5/2$, with equality case | `ft23_theorem_one_four` |
| Cor. 5.4 | $\mathrm{Im}(f\vert_{\mathrm{ab}})\cap[1,3)=\{1\}\cup\{3-2^{-k}\}$; $3$ is the least accumulation point | `ImFAbelian_inter_Ico_one_three`, `isLeast_derivedSet_ImFAbelian` |
| Rem. 5.5 | nonabelian $M_{2^n}$ has $f=3-2^{1-n}$; $f$ is not a lattice invariant | `f_modularPGroup_two`, `accPt_three_in_ImFNonabelian`, `f_modularPGroup_lt_f_abelian` |
| §6, Table 1 | corrected values $f(D_8)=7/2$, $f(D_{12})=9/2$, $f(A_4)=7/2$, $f(Q_8\times\mathbb{Z}_2)=167/8$ | `f_dihedral_four`, `f_dihedral_six`, `f_alternating_four`, `f_quaternion_two_mul_zmod_two` |
| §6, item (5) | $\lvert\mathrm{Aut}(\mathbb{Z}_9\rtimes\mathbb{Z}_{2^k})\rvert=27\cdot2^k$, $f=5$ for all $k\ge1$ | `natCard_mulAut_nineSemidirect`, `f_nineSemidirect` |

## Follow-up: Resolution of Conjecture 7.1 and Problem 7.2

Two open questions from Section 7.4 of the paper have since been formally resolved in Lean 4:

- **Conjecture 7.1** ($\mathrm{Im}(f)\cap[1,7/2)=\{1,2,3\}\cup\{3-2^{-k}:k\ge 1\}$ and $3$ is the least accumulation point of $\mathrm{Im}(f)$): proved in Lean 4 by Doyeon Kim (`@DoyeonKim3604`) in [`lefttosolve2/open-math-agents#374405`](https://github.com/lefttosolve2/open-math-agents/pull/374405).
- **Partial Problem 7.2** (classification of $f(G)<3$ for all finite nilpotent groups, all finite $Z$-groups, and all finite supersolvable groups with abelian odd Sylow subgroups): proved in Lean 4 by Tanaka in [`tomato414941/truth-mines`](https://github.com/tomato414941/truth-mines/tree/1db91fbed0a140df1f072338c0122b0679328a7a/TruthMines/Results/GaussGroupFunction) (preprint [`2612.08587v1`](https://hexagonmath.org/2612.08587v1)).
- **Complete unconditional Problem 7.2** (classification of all finite groups $G$ with $f(G)<3$ into the four families of Section 7.4, with no extra assumptions): machine-verified in Lean 4.35.0 by combining Kim's Sylow-$2$ / `QuietOdd` reduction with Tanaka's $Z$-group and nilpotent classifications in [`alex-reysa/gauss-problem-7-2-lean`](https://github.com/alex-reysa/gauss-problem-7-2-lean) (`GaussProblem72.problem_7_2_classification`, standard axioms only).

## Reproducing the verification

**Lean 4** (requires [elan](https://github.com/leanprover/elan); the toolchain `leanprover/lean4:v4.20.0` is pinned in `lean-toolchain`):

```bash
lake exe cache get        # download prebuilt Mathlib
lake build                # build the library (0 errors, 0 warnings)
lake env lean Axioms.lean # #print axioms for all 65 headline declarations
```

**Python** (standard library only, exact arithmetic, about 5 seconds):

```bash
python3 verify.py
```

`verify.py` builds explicit multiplication tables, enumerates all subgroups by closure, counts automorphisms exactly,
and runs 258 checks: every row of Table 1, $\mathbb{Z}_9\rtimes\mathbb{Z}_{2^k}$ and $\mathbb{Z}_3\rtimes\mathbb{Z}_{2^k}$ for $k\le 4$,
Theorems 3.1/3.3/3.4 on all instances up to order 256/128 and six modular groups, Theorem 5.1 on all 55 abelian
$p$-groups of order at most 64, and Theorem 5.2 on all 117 abelian groups of order at most 64. Its docstring states
exactly what is checked.

## Repository layout

| Path | Contents |
|---|---|
| `GaussGroupF/Core.lean` | definitions of $S$, $f$, $\mathrm{Im}(f)$, derived sets; multiplicativity; $\mathbb{Z}_{p^k}\times\mathbb{Z}_p$; discreteness; CB rank |
| `GaussGroupF/Embedding.lean` | embedding identity; rank-2 and $\mathbb{Z}_{p^k}\times\mathbb{Z}_p^r$ closed forms |
| `GaussGroupF/ModularGroup.lean` | the modular $p$-groups $M_{p^n}$ |
| `GaussGroupF/AbelianClassification.lean` | lower bound and classification of abelian groups with $f<3$ |
| `GaussGroupF/TableOne.lean` | Table 1 of arXiv:2611.34371 |
| `GaussGroupF/NineSemidirect.lean` | $\mathbb{Z}_m\rtimes\mathbb{Z}_{2^k}$, in particular $\mathbb{Z}_9\rtimes\mathbb{Z}_{2^k}$ and $\mathbb{Z}_3\rtimes\mathbb{Z}_{2^k}$ |
| `GaussGroupF/Supplements.lean` | non-integer derived-set points; nonabelian groups with $f<3$ |
| `GaussGroupF/Completions.lean` | full iff forms, equality cases, [FT23, Thm 1.4], general accumulation statement |
| `Axioms.lean` | axiom audit of every headline declaration |
| `verify.py` | independent exact Python verifier |
| `paper/` | LaTeX source and PDF of the paper |
| `arxiv/` | flat TeX bundle for arXiv |

## Use of AI tools

Computer searches, first drafts of parts of the text, and the Lean code were produced with the help of AI assistants
based on large language models, under the author's direction. All main results are machine-checked in Lean 4 and all
numerical claims are recomputed by the independent Python verifier.

## Citation

```bibtex
@misc{ReySanchez2026Gauss,
  author       = {Rey Sanchez, Alejandro},
  title        = {Accumulation points and small values of the group-theoretical {G}auss function},
  year         = {2026},
  eprint       = {2611.36760},
  archivePrefix = {arXiv},
  primaryClass = {math.GR},
  doi          = {10.48550/arXiv.2611.36760},
  note         = {Lean 4 formalization: \url{https://github.com/alex-reysa/gauss-group-function-lean}}
}
```

## License

Code (Lean and Python): MIT, see [LICENSE](LICENSE). Paper (`paper/`, `arxiv/`): CC BY 4.0.
