import LoVe.LoVelib
import Mathlib.Data.ZMod.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Convex.Quasiconvex

namespace FinalProject
open Filter Topology

/-
# FPV Final Project: The Consumer's Problem.

In this final project, I formally verify Dr. David Kreps' proof of the
consumer's problem in his renowned doctoral-level textbook Microeconomic
Foundations I, Sections 3.1 through 3.3, together with the theorems on
correspondence from Appendix 4 that 3.3 relies on. The project roadmap
follows Professor Kreps' trace in his book closely:

Part 1: The consumer's problem setup.
Part 2: Facts about the consumer's problem.
Part 3: Correspondences and Berge's theorem.
Part 4: Marshallian demand and indirect utility.

## Part 1: Define the consumer's problem (CP, Kreps 3.1).

### 1.1 Definitions.

Commodity bundle: an amount of each good `k`.
-/
abbrev Bundle (K : Type) := K → ℝ

-- Price vector: a price for each good `k`.
abbrev Prices (K : Type) := K → ℝ

-- Fix type `K` to represent a space of goods and services.
variable {K : Type} [Fintype K]

-- The cost of bundle `x` at prices `p`.
def cost (p : Prices K) (x : Bundle K) : ℝ :=
  ∑ k, p k * x k

/-
The budget set `B(p, y)`, or feasible set, equals all nonnegative bundles `x`
that are affordable at prices `p` with income `y`.
-/
def budgetSet (p : Prices K) (y : ℝ) : Set (Bundle K) := {
  x | 0 ≤ x ∧ cost p x ≤ y
}

-- Bundle `x` solves the CP at prices `p` and income `y` for utility `u`.
def SolvesCP (u : Bundle K → ℝ) (p : Prices K) (y : ℝ) (x : Bundle K) : Prop :=
  x ∈ budgetSet p y ∧ ∀ x' ∈ budgetSet p y, u x' ≤ u x

/-
### 1.2 Math definitions.

Utility `u` is locally insatiable if for every `x` s.t. `0 ≤ x` and every `ε > 0`,
there is `x'` s.t. `0 ≤ x'`, `dist x' x ≤ ε` and `u x < u x'`.
-/
def LocallyInsatiable (u : Bundle K → ℝ) : Prop :=
  ∀ x : Bundle K, 0 ≤ x →
    ∀ ε : ℝ, 0 < ε →
    ∃ x' : Bundle K, 0 ≤ x' ∧ dist x' x ≤ ε ∧ u x < u x'

/-
Define quasi-concavity because `u` must be strictly quasi-concave on bundle
set `s`. Mathlib has `QuasiconcaveOn` but no strict version.
-/
def StrictlyQuasiconcaveOn (s : Set (Bundle K)) (u : Bundle K → ℝ) : Prop :=
  ∀ x ∈ s, ∀ x' ∈ s, x ≠ x' →
    ∀ a : ℝ, 0 < a →
    a < 1 →
    min (u x) (u x') < u (a • x + (1 - a) • x')

/-
### 1.3 Properties of cost and the budget set.

Cost is additive in bundle.
-/
lemma cost_add_x (p : Prices K) (x x' : Bundle K) :
    cost p (x + x') = cost p x + cost p x' := by
  simp only [cost, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  done

-- Cost is scalar multiplicative in bundle.
lemma cost_smul_x (p : Prices K) (c : ℝ) (x : Bundle K) :
    cost p (c • x) = c * cost p x := by
  simp only [cost, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  grind
  done

-- Cost is scalar multiplicative in prices.
lemma cost_smul_p (p : Prices K) (c : ℝ) (x : Bundle K) :
    cost (c • p) x = c * cost p x := by
  simp only [cost, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  grind
  done

-- The cost for a nonnegative bundle at nonnegative prices is also nonnegative.
lemma cost_nonneg_px {p : Prices K} {x : Bundle K} (hp : 0 ≤ p) (hx : 0 ≤ x) :
    0 ≤ cost p x := by
  simp only [cost]
  apply Finset.sum_nonneg
  intro k hk
  exact mul_nonneg (hp k) (hx k)
  done

-- Cost is jointly continuous in prices and bundle.
theorem continuous_cost_px :
    Continuous (fun c : Prices K × Bundle K => cost c.1 c.2) := by
  simp only [cost]
  apply continuous_finsetSum
  intro k hk
  fun_prop
  done

-- The `0` bundle is affordable with any nonnegative income.
theorem zero_bundle_affordable (p : Prices K) {y : ℝ} (hy : 0 ≤ y) :
    (0 : Bundle K) ∈ budgetSet p y := by
  simp only [budgetSet, Set.mem_ofPred_eq]
  apply And.intro
  . rfl
  . simp only [cost, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
    exact hy
  done


/-
## Part 2: Basic facts about the consumer's problem (Kreps 3.2).

1. The CP has a solution.
2. The solution is unique.
3. The solution involves spending all the consumer's income.

The budget set is closed.
-/
theorem isClosed_budgetSet (p : Prices K) (y : ℝ) : IsClosed (budgetSet p y) := by
  simp only [budgetSet, Set.ofPred_and]
  apply IsClosed.inter
  . exact isClosed_Ici
  . have hx_cont : Continuous fun x : Bundle K => cost p x := by
      simp only [cost]
      fun_prop
    exact isClosed_le hx_cont continuous_const
  done

/-
A helper lemma to prove the compactness of the budget set down below.
If bundle `x` is affordable at prices `p > 0`, `x k ≤ y / p k` for every good `k`.
-/
lemma cost_to_income_budgetSet {p : Prices K} {y : ℝ} (hp : ∀ k, 0 < p k)
    {x : Bundle K} (hx : x ∈ budgetSet p y) (k : K) :
    x k ≤ y / p k := by
  simp only [budgetSet, Set.mem_ofPred_eq] at hx
  have hcost : p k * x k ≤ cost p x := by
    simp only [cost]
    apply Finset.single_le_sum (f := fun k' => p k' * x k')
    . intro k' hk'
      exact mul_nonneg (le_of_lt (hp _)) (hx.left _)
    . grind

  done


-- The budget set is compact for prices `p > 0`.
theorem isCompact_budgetSet {p : Prices K} (hp : ∀ k, 0 < p k) (y : ℝ) :
    IsCompact (budgetSet p y) := by
  simp only [budgetSet]
  apply IsCompact.of_isClosed_subset (isCompact_Icc (a := 0) (b := fun k => y / p k))
  . exact isClosed_budgetSet p y
  . intro x hx
    simp only [Set.mem_ofPred_eq] at hx
    simp only [Set.mem_Icc]
    constructor
    . grind
    . intro k'
      exact cost_to_income_budgetSet hp hx _
  done

-- The budget set is convex.
theorem convex_budgetSet (p : Prices K) (y : ℝ) : Convex ℝ (budgetSet p y) := by
  simp only [budgetSet, Set.ofPred_and]
  apply Convex.inter
  . exact convex_Ici _
  . apply convex_halfSpace_le
    constructor
    . exact cost_add_x _
    . exact cost_smul_x _
  done

/-
**Proposition 3.1.a.** If `x` is a solution of the CP for a given `p` and `y`,
then `x` is also a solution for `(c • p, c * y)` for any strictly positive `c`.
-/
theorem SolvesCP_smul {u : Bundle K → ℝ} {p : Prices K} {y : ℝ} {x : Bundle K}
    (hx : SolvesCP u p y x) {c : ℝ} (hc : 0 < c) :
    SolvesCP u (c • p) (c * y) x := by
  have hequal_budgetSet : budgetSet (c • p) (c * y) = budgetSet p y := by
    simp [budgetSet, cost_smul_p, hc]
  simp only [SolvesCP, hequal_budgetSet]
  exact hx
  done

/-
**Proposition 3.1.b.** The CP for each `p` and `y` has at least one solution.
That is, some `x ∈ B(p, y)` maximizes utility `u(x)` over `B(p, y)`.
-/
theorem exists_solvesCP {u : Bundle K → ℝ} (hu_cont : Continuous u) {p : Prices K}
    (hp : ∀ k, 0 < p k) {y : ℝ} (hy : 0 ≤ y) :
    ∃ x, SolvesCP u p y x := by
  simp only [SolvesCP, budgetSet, cost]
  have hzero : (0 : Bundle K) ∈ budgetSet p y := zero_bundle_affordable p hy
  have hnonempty : (budgetSet p y).Nonempty := Set.nonempty_of_mem hzero
  have hcompact : IsCompact (budgetSet p y) := isCompact_budgetSet hp y
  have hcont : ContinuousOn u (budgetSet p y) := hu_cont.continuousOn
  have hmax : ∃ x ∈ budgetSet p y, IsMaxOn u (budgetSet p y) x :=
    IsCompact.exists_isMaxOn hcompact hnonempty hcont
  cases hmax with
  | intro x hx =>
    apply Exists.intro x
    constructor
    . exact hx.left
    . exact isMaxOn_iff.mp hx.right
  done

/-
**Proposition 3.1.c. (Convexity of solutions)**
If `u` is quasi-concave (preferences are convex), the set of solutions to the CP
for any `p` and `y` is convex.
-/
theorem convex_solvesCP {u : Bundle K → ℝ}
    (hu : QuasiconcaveOn ℝ {x : Bundle K | 0 ≤ x} u) (p : Prices K) (y : ℝ) :
    Convex ℝ {x | SolvesCP u p y x} := by
  simp only [Convex, SolvesCP, budgetSet, cost, StarConvex]
  intro x hx x' hx' a b ha hb hab
  simp [Set.mem_ofPred_eq]
  have hin_budgetSet : a • x + b • x' ∈ budgetSet p y :=
    convex_budgetSet p y hx.left hx'.left ha hb hab
  have hconvex : u x ≤ u (a • x + b • x') := by
    have hquasiconcave :=
      (quasiconcaveOn_iff_min_le.mp hu).right hx.1.1 hx'.1.1 ha hb hab
    have hux_le : u x ≤ u x' := hx'.right _ hx.left
    simp only [min_eq_left hux_le] at hquasiconcave
    grind
  constructor
  . exact hin_budgetSet
  . grind
  done

/-
**Proposition 3.1.c. (Uniqueness)**
If `u` is strictly quasi-concave (if preferences are strictly convex), then the CP
for each `p` and `y` has a unique solution.
-/
theorem unique_SolvesCP {u : Bundle K → ℝ}
    (hu : StrictlyQuasiconcaveOn {x : Bundle K | 0 ≤ x} u) {p : Prices K} {y : ℝ}
    {x x' : Bundle K} (hx : SolvesCP u p y x) (hx' : SolvesCP u p y x') :
    x = x' := by
  by_contra hneg
  have hconvex_comb : (1/2 : ℝ) • x + (1 - 1/2 : ℝ) • x' ∈ budgetSet p y := by
    apply convex_budgetSet p y hx.left hx'.left
    . grind
    . grind
    . grind
  have hless : min (u x) (u x') < u ((1/2 : ℝ) • x + (1 - 1/2 : ℝ) • x') := by
    apply hu x hx.left.left x' hx'.left.left
    apply hneg
    . grind
    . grind
  have hux_le : u x ≤ u x' := hx'.right _ hx.left
  simp only [min_eq_left hux_le] at hless
  have hconvex_comb_le : u ((1/2 : ℝ) • x + (1 - 1/2 : ℝ) • x') ≤ u x :=
    hx.right _ hconvex_comb
  linarith
  done

/-
**Proposition 3.1.d. (Walras' law)**
If preferences are locally insatiable and if `x` is a solution to the CP at `(p, y)`,
then `p * x = y`. That is, a solution clears all of the income.
-/
theorem walras_SolvesCP {u : Bundle K → ℝ} (hLI : LocallyInsatiable u)
    {p : Prices K} {y : ℝ} {x : Bundle K} (hx : SolvesCP u p y x) :
    cost p x = y :=
  sorry



/-
## Part 3: Correspondences and Berge's theorem (Kreps Appendix 4).

A function is a mathematical object that associates to every point in one
set (the domain of the function) a single point in a second set (the range).
A correspondence generalizes the idea of a function, allowing a point in
the domain to be associated with more (or fewer) than one point in the range.
-/
namespace Correspondence

-- Fix type `α β` to represent a metric space type.
variable {α β : Type} [MetricSpace α] [MetricSpace β]

/-
### 3.1 Definitions.

**Definition A4.1.** The local boundedness of correspondence `φ` on domain `X`.
-/
def IsLocallyBoundedOn (φ : α → Set β) (X : Set α) : Prop :=
  ∀ x ∈ X, ∃ ε : ℝ, 0 < ε ∧
    ∃ Y : Set β, Bornology.IsBounded Y ∧
    ∀ x' ∈ X, dist x' x < ε → φ x' ⊆ Y

-- **Definition A4.2.a.** Upper semi-continuity.
def IsUpperSemiContinuousOn (φ : α → Set β) (X : Set α) : Prop :=
  ∀ (xs : ℕ → α) (x : α) (ys : ℕ → β) (y : β),
    (∀ n, xs n ∈ X) → x ∈ X → Tendsto xs atTop (𝓝 x) →
    (∀ n, ys n ∈ φ (xs n)) → Tendsto ys atTop (𝓝 y) →
    y ∈ φ x

-- **Definition A4.2.b.** Lower semi-continuity.
def IsLowerSemiContinuousOn (φ : α → Set β) (X : Set α) : Prop :=
  ∀ (xs : ℕ → α) (x : α),
    (∀ n, xs n ∈ X) → x ∈ X → Tendsto xs atTop (𝓝 x) →
    ∀ y ∈ φ x,
    ∃ ys : ℕ → β, (∀ᶠ n in atTop, ys n ∈ φ (xs n)) ∧ Tendsto ys atTop (𝓝 y)

/-
**Definition A4.2.c.** `φ` is continuous if it is both upper and
lower semi-continuous.
-/
def IsContinuousOn (φ : α → Set β) (X : Set α) : Prop :=
  IsUpperSemiContinuousOn φ X ∧ IsLowerSemiContinuousOn φ X

-- Define the graph of `φ` over domain `X`.
def graphOn (φ : α → Set β) (X : Set α) : Set (α × β) := {
  g | g.1 ∈ X ∧ g.2 ∈ φ g.1
}






/-
**Proposition A4.4 (closed values).** An upper semi-continuous correspondence
has closed values.
-/
theorem isClosed_of_isUpperSemiContinuousOn {φ : α → Set β} {X : Set α}
    (husc : IsUpperSemiContinuousOn φ X) {x : α} (hx : x ∈ X) :
    IsClosed (φ x) := by
  apply IsSeqClosed.isClosed
  intro ys y hys hys_lim_y
  apply husc (fun phi => x) x ys y
  . grind
  . grind
  . exact tendsto_const_nhds
  . grind
  . grind
  done




end Correspondence









/-
## Part 4: Marshallian demand and indirect utility (Kreps 3.3).

### 4.1 Definitions (Def. 3.2)
-/


end FinalProject
