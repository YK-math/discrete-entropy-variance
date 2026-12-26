# Minimal Shannon entropy of log-concave laws on the integers

A Lean 4 formalization of the sharp entropy-variance inequality for discrete log-concave random variables.
It answers a question asked by H. Aravinda after Theorem 1.4 of *Entropy-variance inequalities for discrete
log-concave random variables via degree of freedom* (Discrete Math. 347 (2024), 113683,
[arXiv:2212.09115](https://arxiv.org/abs/2212.09115)).

## Result

Let `X` be an integer-valued random variable whose probabilities `p_j` are log-concave: the set of `j` with
`p_j > 0` is an interval of integers, finite or infinite, and `p_{j-1} p_{j+1} ≤ p_j²`. Let `V` be its
variance and `H = -Σ p_j log p_j` its Shannon entropy, with the natural logarithm.

**Theorem** (`DiscreteEntropy.minEntropy_le_entropy`, `DiscreteEntropy.entropy_eq_iff`). With
`m = (√(1 + 4V) - 1) / 2`,

    H ≥ (m + 1) log (m + 1) - m log m.

For `V > 0`, equality holds if and only if `X` has a geometric law up to translation and reflection.

**Theorem** (`DiscreteEntropy.isGreatest_constant`, `DiscreteEntropy.one_add_lt_exp_entropy`). The greatest
constant `c` such that `exp(2H) ≥ 1 + cV` for all such `X` is `c = e²`. With this constant the inequality
is strict whenever `V > 0`.

Aravinda proves a bound with constant 1 and asks for the optimal constant.

## Statement in Lean

| Lean | Meaning |
|---|---|
| `IsLogConcavePMF p` | `p : ℤ → ℝ` is a probability mass function, is log-concave, and its support is an interval |
| `mean p`, `variance p`, `entropy p` | the mean, the variance and the Shannon entropy in nats, as sums over `ℤ` |
| `geometricLaw r` | the law `(1 - r) r^j` for `j ≥ 0` |
| `IsGeometric p` | `p` is `geometricLaw r` with `0 < r < 1`, up to translation and reflection |
| `minEntropy v` | `(m + 1) log (m + 1) - m log m` with `m = (√(1 + 4v) - 1) / 2` |

In Lean, a sum that does not converge has the value 0. This does not affect the statements:
`IsLogConcavePMF.finite_moments` proves that the three sums converge for every log-concave law.

## Method

- **Perturbation.** Suppose that a log-concave law minimizes `H - F(V)`, where `F(V)` is the claimed minimum,
  and that `p_k² > p_{k-1} p_{k+1} > 0` for some `k`. Take a combination `h` of `1`, `j` and `(j - k)₊`
  orthogonal to `1` and to `(j - μ)²`, and multiply `p_j` by `max(1 + s h(j), 0)`. For small `s` of one
  sign or the other this decreases `H - F(V)`. So `log p` is affine on the support of a minimizer.
  (`Perturb.lean`)
- **Truncated geometric laws.** For geometric laws restricted to `n ≥ 2` consecutive integers, and for
  uniform laws, the inequality is strict. This reduces to inequalities in one real variable.
  (`Calc.lean`, `Geometric.lean`, `Classify.lean`)
- **Conclusion.** On a finite interval a minimizer exists by compactness. General laws are limits of their
  restrictions to finite intervals. In the case of equality the law itself is a minimizer, and the
  perturbation applies to it directly. (`Compact.lean`, `Main.lean`)
- **The constant.** It is computed from the explicit minimum; geometric laws of large variance show that
  it cannot be improved.

The unpublished note from which this work started has the same overall structure. The formal proof uses a
different perturbation and a different, shorter argument for the truncated geometric laws.

## Relation to earlier work

- The question, and the inequality with constant 1, are due to Aravinda.
- J. Jakimiuk, D. Murawski, P. Nayar and S. Słobodianiuk
  ([arXiv:2205.04069](https://arxiv.org/abs/2205.04069)) prove the sharp bound for the largest atom in terms
  of the variance.
- J. Melbourne, P. Nayar and C. Roberto ([arXiv:2309.01840](https://arxiv.org/abs/2309.01840)) determine the
  minimum entropy at fixed variance for log-concave densities on the real line.

None of these results is formalized here. A limited search in December 2026 found no earlier answer to the
question. Google Scholar, MathSciNet and zbMATH were not searched. Priority is not claimed.

## Files

- `Challenge.lean`: the definitions and statements, for reading.
- `Solution.lean`: the same statements, proved from the development.
- `DiscreteEntropy/`: the development, using only Mathlib.
  - `Defs.lean` contains the definitions of `Challenge.lean`.
  - `LogConcave.lean` proves the exponential decay of log-concave laws and the convergence of the sums.
  - `Calc.lean`, `Geometric.lean`, `Perturb.lean`, `Classify.lean`, `Compact.lean` and `Main.lean` contain
    the steps above.
- `comparator.json`, `formalization.yaml`: verification settings and metadata.

The proofs use only the axioms `propext`, `Quot.sound`, and `Classical.choice`; `native_decide` is
not used.

## How this was produced

Author and maintainer: Yoshitsugu Kojima
([ORCID 0009-0001-7629-4055](https://orcid.org/0009-0001-7629-4055)).

The theorems and an informal proof were generated with the AI system Astra 6.3. Claude Opus 5.6
(Anthropic) reorganized the proof, wrote the Lean statements and proofs, and prepared this repository.
No human expert has reviewed the work, and it has not been peer reviewed.

## Licence

Apache-2.0. See `LICENSE`.
