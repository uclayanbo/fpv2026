# The Consumer's Problem in Lean 4

Disclosure: This README was created with the help of Claude. The final project was completed with minimal assistance from AI tools, aside from syntax checks and complex debugging.

A Lean 4 + Mathlib formalization of the consumer's problem from David M. Kreps, *Microeconomic Foundations I: Choice and Competitive Markets* (Princeton University Press, 2012), **Sections 3.1–3.3**, together with the theory of correspondences and **Berge's theorem** from **Appendix 4** that Section 3.3 relies on.

Everything is in one file, `Consumers_Problem.lean`. The theory of correspondences and Berge's theorem are built from scratch on top of Mathlib's analysis and topology, since Mathlib has no theory of correspondences.

## Main theorem

The capstone is **Kreps's Proposition 3.3**: Berge's theorem applied to the consumer's problem. For a continuous utility function `u`, on the domain of strictly positive prices and nonnegative income:

- **(a)** Marshallian demand and indirect utility are homogeneous of degree zero in prices and income (`demand_homogeneous`, `indirectUtility_homogeneous`).
- **(b)** The Marshallian demand correspondence is upper semi-continuous (and locally bounded). Wherever demand is single-valued, the demand function is continuous (`demandMarshallian_isUpperSemiContinuous`, `demandMarshallian_singleton_isContinuous`).
- **(c)** The indirect utility function is continuous (`indirectUtility_isContinuous`).

For example, part (c) reads:

```lean
theorem indirectUtility_isContinuous {u : Bundle K → ℝ} (hu_cont : Continuous u)
    {θs : ℕ → Prices K × ℝ} {θ : Prices K × ℝ} (hθs : ∀ n, θs n ∈ cpDomain)
    (hθ : θ ∈ cpDomain) (hθs_lim_θ : Tendsto θs atTop (𝓝 θ)) :
    Tendsto (fun n => indirectUtility u (θs n).1 (θs n).2)
      atTop (𝓝 (indirectUtility u θ.1 θ.2))
```

The most substantial single result is **Berge's theorem (Proposition A4.7)**, proved for correspondences between arbitrary metric spaces (the four `berges_…` theorems in Part 3). Proposition 3.3 follows by checking that the budget correspondence satisfies Berge's hypotheses.

## How the file is organized

| Part | Kreps | Contents |
|---|---|---|
| 1 | §3.1 | Goods, bundles, prices, cost, the budget set, the consumer's problem (`SolvesCP`), local insatiability, strict quasi-concavity |
| 2 | §3.2 | Properties of the budget set and Proposition 3.1 (homogeneity, existence, convexity and uniqueness, Walras' law) |
| 3 | Appendix 4 | Correspondences on metric spaces, their basic properties, and Berge's theorem. No economics: everything is stated for a general correspondence `A : α → Set β`. |
| 4 | §3.3 | Marshallian demand and indirect utility, the four properties of the budget correspondence that Berge needs, and Proposition 3.3 |

Parts 1–2 and Part 3 are independent of each other. Part 4 combines them: it checks Berge's hypotheses for the budget correspondence using the Part 2 lemmas, then applies Part 3.
