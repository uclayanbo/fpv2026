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

### 1.1 Economics definitions.

Consumption bundle: an amount of each good `k`.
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
If bundle `x` is affordable at prices `p > 0`, then `x k ≤ y / (p k)`
for every good `k`.
-/
lemma cost_to_income_budgetSet {p : Prices K} {y : ℝ} (hp : ∀ k, 0 < p k)
    {x : Bundle K} (hx : x ∈ budgetSet p y) (k : K) :
    x k ≤ y / (p k) := by
  have hcost_k : p k * x k ≤ cost p x := by
    simp only [cost]
    apply Finset.single_le_sum (f := fun k => p k * x k) (a := k)
    . intro k' hk'
      exact mul_nonneg (le_of_lt (hp k')) (hx.left k')
    . grind
  have hless : p k * x k ≤ y := le_trans hcost_k hx.right
  simp only [le_div_iff₀' (hp k)]
  grind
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

-- Helper lemma: Cost is additive in bundle.
lemma cost_add_x (p : Prices K) (x x' : Bundle K) :
    cost p (x + x') = cost p x + cost p x' := by
  simp only [cost, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  done

-- Helper lemma: Cost is scalar multiplicative in bundle.
lemma cost_smul_x (p : Prices K) (c : ℝ) (x : Bundle K) :
    cost p (c • x) = c * cost p x := by
  simp only [cost, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  grind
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

-- Helper lemma: Cost is scalar multiplicative in prices.
lemma cost_smul_p (p : Prices K) (c : ℝ) (x : Bundle K) :
    cost (c • p) x = c * cost p x := by
  simp only [cost, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  grind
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

-- Helper lemma: The `0` bundle is affordable with any nonnegative income.
theorem zero_bundle_affordable (p : Prices K) {y : ℝ} (hy : 0 ≤ y) :
    (0 : Bundle K) ∈ budgetSet p y := by
  simp only [budgetSet, Set.mem_ofPred_eq]
  apply And.intro
  . rfl
  . simp only [cost, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
    exact hy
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
  have hconvex_comb : (1/10 : ℝ) • x + (1 - 1/10 : ℝ) • x' ∈ budgetSet p y := by
    apply convex_budgetSet p y hx.left hx'.left
    . grind
    . grind
    . grind
  have hless : min (u x) (u x') < u ((1/10 : ℝ) • x + (1 - 1/10 : ℝ) • x') := by
    apply hu x hx.left.left x' hx'.left.left
    apply hneg
    . grind
    . grind
  have hux_le : u x ≤ u x' := hx'.right _ hx.left
  simp only [min_eq_left hux_le] at hless
  have hconvex_comb_le : u ((1/10 : ℝ) • x + (1 - 1/10 : ℝ) • x') ≤ u x :=
    hx.right _ hconvex_comb
  linarith
  done

-- Helper lemma: Cost is jointly continuous in prices and bundle.
theorem cost_continuous_px :
    Continuous (fun c : Prices K × Bundle K => cost c.1 c.2) := by
  simp only [cost]
  apply continuous_finsetSum
  intro k hk
  fun_prop
  done

/-
**Proposition 3.1.d. (Walras' law)**
If preferences are locally insatiable and if `x` is a solution to the CP at
`(p, y)`, then `p * x = y`. That is, a solution clears all of the income.
This proof follows Kreps to construct an open ball of strictly positive radius
around `x` such that `cost p x' < y` for every `x'` inside the ball. Local
insatiability ensures that no matter how small the radius of this ball, as long
as it is strictly positive, some (nonnegative) point inside the ball must be
strictly better than `x`, which contradicts the optimality of `x` at the given
prices and income.
-/
theorem walras_SolvesCP {u : Bundle K → ℝ} (hli : LocallyInsatiable u)
    {p : Prices K} {y : ℝ} {x : Bundle K} (hsolve : SolvesCP u p y x) :
    cost p x = y := by
  have hfeasible : cost p x ≤ y := hsolve.left.right
  apply le_antisymm _
  apply not_lt.mp
  intro hless
  have hcost_cont : Continuous (cost p) := by
    exact cost_continuous_px.comp (continuous_const.prodMk continuous_id)
  have hless_open : IsOpen {x : Bundle K | cost p x < y} := by
    apply isOpen_lt
    . grind
    . exact continuous_const
  have hopen_ball := Metric.isOpen_iff.mp hless_open x hless
  cases hopen_ball with
  | intro ε hε =>
    have hbetter := hli x hsolve.left.left (ε / 10) (by linarith)
    cases hbetter with
    | intro x' hx' =>
      have hcloser : dist x' x < ε := by grind
      have hopen_ball' : x' ∈ Metric.ball x ε := Metric.mem_ball.mpr hcloser
      have hfeasible' : x' ∈ budgetSet p y := by
        apply And.intro
        . grind
        . grind
      have hbest : u x' ≤ u x := hsolve.right _ hfeasible'
      grind
  exact hfeasible
  done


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
### 3.1 Math definitions.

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

/-
### 3.2 Basic properties.

**Proposition A4.4. (Closedness)** An upper semi-continuous correspondence
has closed values.
-/
theorem isClosed_of_isUpperSemiContinuous {φ : α → Set β} {X : Set α}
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

/-
**Proposition A4.4. (Compactness)** An upper semi-continuous, locally
bounded correspondence has compact values.
-/
theorem isCompact_of_isUpperSemiContinuous [ProperSpace β] {φ : α → Set β}
    {X : Set α} (husc : IsUpperSemiContinuousOn φ X)
    (hlb : IsLocallyBoundedOn φ X) {x : α} (hx : x ∈ X) :
    IsCompact (φ x) := by
  have hlb2 := hlb x hx
  cases hlb2 with
  | intro ε hε =>
    have hε2 := hε.2
    cases hε2 with
    | intro Y hY =>
      have hb_Y : Bornology.IsBounded Y := hY.1
      have hdist_self : dist x x < ε := by
        simp
        exact hε.1
      have hb_phi : Bornology.IsBounded (φ x) := hb_Y.subset (hY.2 _ hx hdist_self)
      exact Metric.isCompact_of_isClosed_isBounded
        (isClosed_of_isUpperSemiContinuous husc hx) hb_phi
  done

/-
**Proposition A4.5.** A singleton-valued correspondence is lower semi-continuous
if and only if it describes a continuous function, in which case it is also
upper semi-continuous. Here, I use the sequence definition of continuity
for functions.
-/
theorem isLowerSemiContinuous_iff_singleton {φ : α → Set β} {X : Set α} {f : α → β}
    (hφ : ∀ x ∈ X, φ x = {f x}) :
    IsLowerSemiContinuousOn φ X ↔
      ∀ (xs : ℕ → α) (x : α), (∀ n, xs n ∈ X) → x ∈ X →
      Tendsto xs atTop (𝓝 x) → Tendsto (fun n => f (xs n)) atTop (𝓝 (f x)) := by
  constructor
  . intro hlsc xs x hxs hx hxs_lim_x
    have hfx : f x ∈ φ x := by
      simp only [hφ x hx]
      grind
    have hlsc_y := hlsc xs x hxs hx hxs_lim_x (f _) hfx
    cases hlsc_y with
    | intro ys hys =>
      have hconverges : ys =ᶠ[atTop] (fun n => f (xs n)) := by
        apply Filter.Eventually.mono hys.left
        intro n hn
        simp only [hφ (xs n) (hxs n)] at hn
        exact Set.mem_singleton_iff.mp hn
      exact hys.right.congr' hconverges
  . intro hfxs xs x hxs hx hxs_lim_x y hy
    have hyfx : y = f x := by
      simp only [hφ x hx] at hy
      grind
    apply Exists.intro
    constructor
    . apply Filter.Eventually.of_forall
      intro n
      simp only [hφ (xs n) (hxs n)]
      exact Set.mem_singleton _
    . grind
  done

/-
**Proposition A4.6.** A singleton-valued correspondence `φ` that is locally
bounded is upper semi-continuous if and only if it is lower semi-continuous,
which is equivalent to the function it describes being continuous. For Berge's
theorem, it is sufficient to just prove that local boundedness and upper
semi-continuity imply function continuity.
-/
theorem isContinuous_of_isLocallyBoundedUpperSemiContinuous_singleton [ProperSpace β]
    {φ : α → Set β} {X : Set α} {f : α → β} (hφx : ∀ x ∈ X, φ x = {f x})
    (husc : IsUpperSemiContinuousOn φ X) (hlb : IsLocallyBoundedOn φ X)
    {xs : ℕ → α} {x : α} (hxs : ∀ n, xs n ∈ X)
    (hx : x ∈ X) (hxs_lim_x : Tendsto xs atTop (𝓝 x)) :
    Tendsto (fun n => f (xs n)) atTop (𝓝 (f x)) := by
  have hlb2 := hlb x hx
  cases hlb2 with
  | intro ε hε =>
    have hε2 := hε.right
    cases hε2 with
    | intro Y hY =>
      apply Filter.tendsto_of_subseq_tendsto
      intro ns hns
      have hns_lim_x : Tendsto (fun n => xs (ns n)) atTop (𝓝 x) := by
        apply hxs_lim_x.comp
        grind
      have hns_closer : ∀ᶠ n in atTop, dist (xs (ns n)) x < ε := by
        exact Metric.tendsto_nhds.mp hns_lim_x _ hε.left
      have hns_lim_Y : ∀ᶠ n in atTop, f (xs (ns n)) ∈ Y := by
        apply Filter.Eventually.mono hns_closer
        intro n hn
        have hf_in_phi : f (xs (ns n)) ∈ φ (xs (ns n)) := by
          simp only [hφx _ (hxs _)]
          exact Set.mem_singleton _
        exact hY.right _ (hxs _) hn hf_in_phi
      have hsubseq_conv := tendsto_subseq_of_frequently_bounded hY.left hns_lim_Y.frequently
      cases hsubseq_conv with
      | intro y hy =>
        have hmono := hy.right
        cases hmono with
        | intro ms hms =>
          have hxms_lim_x : Tendsto (fun n => xs (ns (ms n))) atTop (𝓝 x) := by
            exact hns_lim_x.comp hms.left.tendsto_atTop
          have hy_in_phi : y ∈ φ x := by
            apply husc
            . intro n
              exact hxs (ns (ms n))
            . grind
            . grind
            . intro n
              simp only [hφx _ (hxs _)]
              exact Set.mem_singleton _
            . exact hms.right
          have hy_eq_fx : y = f x := by
            simp only [hφx x hx] at hy_in_phi
            grind
          apply Exists.intro
          rw [← hy_eq_fx]
          exact hms.right
  done

/-
### 3.3 Berge's theorem, also known as the Theorem of the Maximum.

Define the solution set of the constraint maximization problem:
Maximize `F(z, θ)`, subject to `z ∈ A(θ)`, over parameter `z`.
-/
def solutionSet (A : α → Set β) (F : α → β → ℝ) (θ : α) : Set β := {
  z | z ∈ A θ ∧ ∀ z' ∈ A θ, F θ z' ≤ F θ z
}

/-
Define a function representing the maximum value `F(z, θ)` can achieve
at a fixed `θ`.
-/
noncomputable def maxValue (A : α → Set β) (F : α → β → ℝ) (θ : α) : ℝ :=
  SupSet.sSup (F θ '' A θ)

/-
A helper lemma stating that the solutions achieve the maximum value of the
objective function at each fixed `θ`.
-/
omit [MetricSpace α] [MetricSpace β] in
lemma maxValue_of_solutionSet {A : α → Set β} {F : α → β → ℝ} {θ : α}
    {z : β} (hz : z ∈ solutionSet A F θ) :
    maxValue A F θ = F θ z := by
  have hin_image : F θ z ∈ F θ '' A θ := Set.mem_image_of_mem _ hz.left
  have hupper : F θ z ∈ upperBounds (F θ '' A θ) := by
    intro f hf
    have hf' := (Set.mem_image _ _ _).mp hf
    cases hf' with
    | intro z' hz' =>
      simp only [← hz'.right]
      exact hz.right _ hz'.left
  simp only [maxValue]
  have hsup : IsGreatest _ _ := And.intro hin_image hupper
  exact hsup.csSup_eq
  done

/-
**Proposition A4.7. Berge's theorem (Nonemptyness)** If `F(z, θ)` is a continuous
function in `(z, θ)`, and if the constraint correspondence `A(θ)` is continuous and
locally bounded, then the set of solutions is nonempty for all `θ`. That is, a
solution always exists to the maximization problem for each fixed `θ`.
-/
theorem berges_nonempty [ProperSpace β] {A : α → Set β} {F : α → β → ℝ} {X : Set α}
    (hF_cont : Continuous (Function.uncurry F)) (hne : ∀ θ ∈ X, (A θ).Nonempty)
    (husc : IsUpperSemiContinuousOn A X) (hlb : IsLocallyBoundedOn A X)
    {θ : α} (hθ : θ ∈ X) : (solutionSet A F θ).Nonempty := by
  have hmax : ∃ z ∈ A θ, IsMaxOn _ _ _ :=
    IsCompact.exists_isMaxOn (isCompact_of_isUpperSemiContinuous husc hlb hθ)
      (hne _ hθ) ((hF_cont.uncurry_left θ).continuousOn)
  cases hmax with
  | intro z hz =>
    have hz_max := isMaxOn_iff.mp hz.right
    exact Set.nonempty_of_mem (And.intro hz.left hz_max)
  done

/-
**Proposition A4.7. Berge's theorem (Upper semi-continuity)** Let `Z(θ)` denote the
set of solutions for parameter `θ`; the correspondence `θ ↦ Z(θ)` is upper
semi-continuous.
-/
theorem berges_isUpperSemiContinuous {A : α → Set β} {F : α → β → ℝ} {X : Set α}
    (hF_cont : Continuous (Function.uncurry F))
    (husc : IsUpperSemiContinuousOn A X) (hlsc : IsLowerSemiContinuousOn A X) :
    IsUpperSemiContinuousOn (solutionSet A F) X := by
  intro θs θ zs z hθs hθ hθs_lim_θ hzs hzs_lim_z
  have hzs_feasible : ∀ n, zs n ∈ A (θs n) := by
    intro n
    exact (hzs n).left
  have hz_feasible : z ∈ A θ := by
    apply husc _ _ _ _ hθs hθ hθs_lim_θ hzs_feasible hzs_lim_z
  have hz_max : ∀ z' ∈ A θ, F θ z' ≤ F θ z := by
    intro z' hz'
    have hzs'_feasible := hlsc _ _ hθs hθ hθs_lim_θ z' hz'
    cases hzs'_feasible with
    | intro zs' hzs' =>
      have hzs_max : ∀ᶠ n in atTop, F (θs n) (zs' n) ≤ F (θs n) (zs n) := by
        apply Filter.Eventually.mono hzs'.left
        intro n hn
        exact (hzs n).right _ hn
      have hFzs'_lim_Fz' := (hF_cont.tendsto _).comp (hθs_lim_θ.prodMk_nhds hzs'.right)
      have hFzs_lim_Fz := (hF_cont.tendsto _).comp (hθs_lim_θ.prodMk_nhds hzs_lim_z)
      exact le_of_tendsto_of_tendsto hFzs'_lim_Fz' hFzs_lim_Fz hzs_max
  exact And.intro hz_feasible hz_max
  done

/-
**Proposition A4.7. Berge's theorem (Local boundedness)** The correspondence `θ ↦ Z(θ)`
is also locally bounded.
-/
theorem berges_isLocallyBounded {A : α → Set β} {F : α → β → ℝ} {X : Set α}
    (hlb : IsLocallyBoundedOn A X) : IsLocallyBoundedOn (solutionSet A F) X := by
  intro θ hθ
  have hlbθ := hlb _ hθ
  cases hlbθ with
  | intro ε hε =>
    have hε2 := hε.right
    cases hε2 with
    | intro Y hY =>
      apply Exists.intro ε
      constructor
      . grind
      . apply Exists.intro Y
        constructor
        . grind
        . intro θ' hθ' hθ'close z hz
          exact hY.right _ hθ' hθ'close hz.left
  done

/-
**Proposition A4.7. Berge's theorem (Continuous supremum function)**
The function `θ ↦ sup Z(θ)` is continuous. Again, I use the sequence definition
of continuity for functions for this proof.
-/
theorem berges_maxValue_isContinuous [ProperSpace β] {A : α → Set β} {F : α → β → ℝ}
    {X : Set α} (hF_cont : Continuous (Function.uncurry F))
    (hne : ∀ θ ∈ X, (A θ).Nonempty)
    (husc : IsUpperSemiContinuousOn A X) (hlsc : IsLowerSemiContinuousOn A X)
    (hlb : IsLocallyBoundedOn A X) {θs : ℕ → α} {θ : α} (hθs : ∀ n, θs n ∈ X)
    (hθ : θ ∈ X) (hθs_lim_θ : Tendsto θs atTop (𝓝 θ)) :
    Tendsto (fun n => maxValue A F (θs n)) atTop (𝓝 (maxValue A F θ)) := by
  let zs : ℕ → β := fun n => (berges_nonempty hF_cont hne husc hlb (hθs n)).some
  have hzs_solution : ∀ n, zs n ∈ solutionSet A F (θs n) := by
    intro n
    exact (berges_nonempty hF_cont hne husc hlb (hθs n)).some_mem
  have hmaxValue : (fun n => maxValue A F (θs n)) = (fun n => F (θs n) (zs n)) := by
    funext n
    exact maxValue_of_solutionSet (hzs_solution _)
  simp only [hmaxValue]
  have hlbθ := hlb _ hθ
  cases hlbθ with
  | intro ε hε =>
    have hε2 := hε.right
    cases hε2 with
    | intro Y hY =>
      apply Filter.tendsto_of_subseq_tendsto
      intro ns hns
      have hns_lim_θ : Tendsto (fun n => θs (ns n)) atTop (𝓝 θ) := by
        apply hθs_lim_θ.comp
        grind
      have hns_closer : ∀ᶠ n in atTop, dist (θs (ns n)) θ < ε := by
        exact Metric.tendsto_nhds.mp hns_lim_θ _ hε.left
      have hns_lim_Y : ∀ᶠ n in atTop, zs (ns n) ∈ Y := by
        apply Filter.Eventually.mono hns_closer
        intro n hn
        have hzs_in_A : zs (ns n) ∈ A (θs (ns n)) := (hzs_solution (ns n)).left
        exact hY.right _ (hθs _) hn hzs_in_A
      have hsubseq_conv := tendsto_subseq_of_frequently_bounded hY.left hns_lim_Y.frequently
      cases hsubseq_conv with
      | intro y hy =>
        have hmono := hy.right
        cases hmono with
        | intro ms hms =>
          have hθms_lim_θ : Tendsto (fun n => θs (ns (ms n))) atTop (𝓝 θ) := by
            exact hns_lim_θ.comp hms.left.tendsto_atTop
          have hy_solution : y ∈ solutionSet A F θ := by
            apply berges_isUpperSemiContinuous hF_cont husc hlsc
            . intro n
              exact hθs (ns (ms n))
            . grind
            . grind
            . intro n
              exact hzs_solution _
            . exact hms.right
          have hmaxValue_of_solutionSet := maxValue_of_solutionSet hy_solution
          apply Exists.intro
          simp only [hmaxValue_of_solutionSet]
          exact (hF_cont.tendsto _).comp (hθms_lim_θ.prodMk_nhds hms.right)
  done

end Correspondence


/-
## Part 4: Marshallian demand and indirect utility function (Kreps 3.3).

### 4.1 Economics definitions.

**Definition 3.2.a. (Marshallian demand)** Fixing `u`, the set `D(p, y)` is called
Marshallian demand at prices `p` and income `y`, and the correspondence
`(p, y) ↦ D(p, y)` is called the Marshallian demand correspondence.
-/
def demandMarshallian (u : Bundle K → ℝ) (p : Prices K) (y : ℝ) : Set (Bundle K) := {
  x | SolvesCP u p y x
}

/-
**Definition 3.2.b. (Indirect utility)** The number `ν(p, y)` is called the indirect
utility at `p` and `y`, and the function `(p, y) ↦ ν(p, y)` is called the indirect
utility function.
-/
noncomputable def indirectUtility (u : Bundle K → ℝ) (p : Prices K) (y : ℝ) : ℝ :=
  sSup (u '' budgetSet p y)

/-
The domain of Marshallian demand correspondence and indirect utility function:
`(p, y)` with strictly positive prices and nonnegative income.
-/
def cpDomain : Set (Prices K × ℝ) := {
  θ | (∀ k, 0 < θ.1 k) ∧ 0 ≤ θ.2
}

-- The budget correspondence `θ = (p, y) ↦ B(p, y)`.
def budgetCorrespondence (θ : Prices K × ℝ) : Set (Bundle K) :=
  budgetSet θ.1 θ.2

-- The Marshallian demand correspondence `θ = (p, y) ↦ D(p, y)`.
def demandMarshallianCorrespondence (u : Bundle K → ℝ) (θ : Prices K × ℝ) :
    Set (Bundle K) :=
  demandMarshallian u θ.1 θ.2

/-
### 4.2 Proposition 3.3.a. Homogeneity of Marshallian demand and indirect utility.

For `c > 0`, `D(c • p, c * y) = D(p, y)`, and `ν(c • p, c * y) = ν(p, y)`.
-/
theorem demand_homogeneous (u : Bundle K → ℝ) (p : Prices K)
    (y : ℝ) {c : ℝ} (hc : 0 < c) :
    demandMarshallian u (c • p) (c * y) = demandMarshallian u p y := by
  simp only [demandMarshallian, SolvesCP, budgetSet]
  simp only [cost_smul_p, mul_le_mul_iff_right₀ hc]
  done

theorem indirectUtility_homogeneous (u : Bundle K → ℝ) (p : Prices K)
    (y : ℝ) {c : ℝ} (hc : 0 < c) :
    indirectUtility u (c • p) (c * y) = indirectUtility u p y := by
  simp only [indirectUtility, budgetSet]
  simp only [cost_smul_p, mul_le_mul_iff_right₀ hc]
  done

/-
### 4.3 Properties of the budget correspondence.

The budget correspondence is nonempty, locally bounded,
upper semi-continuous, and lower semi-continuous on `cpDomain`.
-/
theorem budget_nonempty {θ : Prices K × ℝ} (hθ : θ ∈ cpDomain) :
    (budgetCorrespondence θ).Nonempty := by
  exact Set.nonempty_of_mem (zero_bundle_affordable θ.1 hθ.right)
  done

theorem budget_isUpperSemiContinuous : Correspondence.IsUpperSemiContinuousOn
    (budgetCorrespondence (K := K)) cpDomain := by
  intro θs θ xs x hθs hθ hθs_lim_θ hxs hxs_lim_x
  simp only [budgetCorrespondence, budgetSet, Set.mem_ofPred_eq]
  simp only [budgetCorrespondence, budgetSet, Set.mem_ofPred_eq] at hxs
  have hx0 : x ∈ Set.Ici (0 : Bundle K) := by
    apply isClosed_Ici.mem_of_tendsto hxs_lim_x
    apply Filter.Eventually.of_forall
    grind
  have hθsxs_lim_θx := hθs_lim_θ.fst_nhds.prodMk_nhds hxs_lim_x
  have hcost_lim := (cost_continuous_px.tendsto _).comp hθsxs_lim_θx
  have hfeasible : cost θ.1 x ≤ θ.2 := by
    exact le_of_tendsto_of_tendsto' hcost_lim hθs_lim_θ.snd_nhds (fun n => (hxs n).2)
  grind
  done

theorem budget_isLocallyBounded : Correspondence.IsLocallyBoundedOn
    (budgetCorrespondence (K := K)) cpDomain := by
  intro θ hθ
  have hless_p : ∀ᶠ θ' in 𝓝 θ, ∀ k, θ.1 k / 2 < θ'.1 k := by
    apply Filter.eventually_all.mpr
    intro k
    have hcont : Continuous (fun θ' : Prices K × ℝ => θ'.1 k) := by
      exact (continuous_apply _).comp continuous_fst
    exact (hcont.tendsto _).eventually_const_lt (half_lt_self (hθ.1 _))
  have hless_y : ∀ᶠ θ' in 𝓝 θ, θ'.2 < θ.2 + 1 := by
    exact (continuous_snd.tendsto _).eventually_lt_const (lt_add_one _)
  have hopen_ball := Metric.eventually_nhds_iff.mp (hless_p.and hless_y)
  cases hopen_ball with
  | intro ε hε =>
    apply Exists.intro
    constructor
    . exact hε.left
    . have hhalf_p : ∀ k, 0 < θ.1 k / 2 := fun k => half_pos (hθ.1 _)
      apply Exists.intro (budgetSet (fun k => θ.1 k / 2) (θ.2 + 1))
      constructor
      . exact (isCompact_budgetSet hhalf_p (θ.2 + 1)).isBounded
      . intro θ' hθ' hcloser x hx
        simp only [budgetCorrespondence, budgetSet, Set.mem_ofPred_eq] at hx
        simp only [budgetSet, Set.mem_ofPred_eq]
        have hcheaper : cost (fun k => θ.1 k / 2) x ≤ cost θ'.1 x := by
          simp only [cost]
          apply Finset.sum_le_sum
          intro k hk
          exact mul_le_mul_of_nonneg_right (le_of_lt ((hε.right hcloser).1 _)) (hx.left _)
        constructor
        . grind
        . grind
  done

-- Helper: The cost for a nonnegative bundle at nonnegative prices is also nonnegative.
lemma cost_nonneg_px {p : Prices K} {x : Bundle K} (hp : 0 ≤ p) (hx : 0 ≤ x) :
    0 ≤ cost p x := by
  simp only [cost]
  apply Finset.sum_nonneg
  intro k hk
  exact mul_nonneg (hp k) (hx k)
  done

theorem budget_isLowerSemiContinuous : Correspondence.IsLowerSemiContinuousOn
    (budgetCorrespondence (K := K)) cpDomain := by
  intro θs θ hθs hθ hθs_lim_θ x hx
  simp only [budgetCorrespondence, budgetSet, Set.mem_ofPred_eq] at hx
  have hp_nonneg : 0 ≤ θ.1 := by
    intro k
    exact le_of_lt (hθ.1 _)
  by_cases hnocost : cost θ.1 x = 0
  . have hx0 : x = 0 := by
      funext k
      have hk : x k ≤ 0 / θ.1 k := by
        exact cost_to_income_budgetSet hθ.1 (And.intro hx.left (le_of_eq hnocost)) _
      simp only [zero_div] at hk
      exact le_antisymm hk (hx.left _)
    apply Exists.intro
    constructor
    . apply Filter.Eventually.of_forall
      intro n
      simp only [budgetCorrespondence]
      exact zero_bundle_affordable (θs _).1 (hθs _).right
    . rw [hx0]
      exact tendsto_const_nhds
  . have hpositive_cost : 0 < cost θ.1 x := by
      exact lt_of_le_of_ne (cost_nonneg_px hp_nonneg hx.left) (Ne.symm hnocost)

  -- Disclosure: I received help from Gemini for the following part of the proof.

    have hcost_lim : Tendsto (fun n => cost (θs n).1 x) atTop (𝓝 (cost θ.1 x)) :=
      (cost_continuous_px.tendsto (θ.1, x)).comp
      (hθs_lim_θ.fst_nhds.prodMk_nhds tendsto_const_nhds)
    let t : ℕ → ℝ := fun n => min 1 ((θs n).2 / cost (θs n).1 x)
    apply Exists.intro (fun n => t n • x)
    constructor
    · have hev_pos : ∀ᶠ n in atTop, 0 < cost (θs n).1 x :=
        hcost_lim.eventually_const_lt hpositive_cost
      apply Filter.Eventually.mono hev_pos
      intro n hn
      simp only [budgetCorrespondence, budgetSet, Set.mem_ofPred_eq]
      have hy_n : 0 ≤ (θs n).2 := (hθs n).2
      have ht0 : 0 ≤ t n := le_min zero_le_one (div_nonneg hy_n (le_of_lt hn))
      have ht_le : t n ≤ (θs n).2 / cost (θs n).1 x := min_le_right _ _
      have hnonneg : 0 ≤ t n • x := by
        intro k
        exact mul_nonneg ht0 (hx.1 k)
      have h1 : t n * cost (θs n).1 x ≤ (θs n).2 / cost (θs n).1 x * cost (θs n).1 x :=
        mul_le_mul_of_nonneg_right ht_le (le_of_lt hn)
      have h2 : (θs n).2 / cost (θs n).1 x * cost (θs n).1 x = (θs n).2 :=
        div_mul_cancel₀ (θs n).2 (ne_of_gt hn)
      have hcost_n : cost (θs n).1 (t n • x) ≤ (θs n).2 := by
        rw [cost_smul_x]
        exact le_trans h1 (le_of_eq h2)
      exact And.intro hnonneg hcost_n
    · have hratio : Tendsto (fun n => (θs n).2 / cost (θs n).1 x) atTop
          (𝓝 (θ.2 / cost θ.1 x)) :=
        hθs_lim_θ.snd_nhds.div hcost_lim (ne_of_gt hpositive_cost)
      have ht_lim : Tendsto t atTop (𝓝 (min 1 (θ.2 / cost θ.1 x))) :=
        tendsto_const_nhds.min hratio
      have hone : min 1 (θ.2 / cost θ.1 x) = 1 :=
        min_eq_left ((one_le_div hpositive_cost).mpr hx.2)
      rw [hone] at ht_lim
      have hsmul : Tendsto (fun n => t n • x) atTop (𝓝 ((1 : ℝ) • x)) :=
        ht_lim.smul_const x
      rw [one_smul] at hsmul
      exact hsmul
  done

/-
### 4.4 Proposition 3.3.b-c. Continuity.

**Proposition 3.3.b.** The Marshallian demand correspondence is upper
semi-continuous and locally bounded on `cpDomain`. Moreover, if,
for some open set of prices and income, Marshallian demand is
singleton-valued (that is, the CP has a unique solution for all price-income
pairs in that open set), then the solution function is continuous on `cpDomain`.
-/
theorem demandMarshallian_isUpperSemiContinuous {u : Bundle K → ℝ} (hu_cont : Continuous u) :
    Correspondence.IsUpperSemiContinuousOn (demandMarshallianCorrespondence u) cpDomain := by
  exact Correspondence.berges_isUpperSemiContinuous (hu_cont.comp continuous_snd)
    budget_isUpperSemiContinuous budget_isLowerSemiContinuous
  done

theorem demandMarshallian_isLocallyBounded (u : Bundle K → ℝ) :
    Correspondence.IsLocallyBoundedOn (demandMarshallianCorrespondence u) cpDomain := by
  let F := fun (θ : Prices K × ℝ) => u
  exact Correspondence.berges_isLocallyBounded (F := F) budget_isLocallyBounded
  done

theorem demandMarshallian_singleton_isContinuous {u : Bundle K → ℝ} (hu_cont : Continuous u)
    {X' : Set (Prices K × ℝ)} (hX' : X' ⊆ cpDomain)
    {d : Prices K × ℝ → Bundle K} (hd_singleton : ∀ θ ∈ X', demandMarshallian u θ.1 θ.2 = {d θ})
    {θs : ℕ → Prices K × ℝ} {θ : Prices K × ℝ} (hθs : ∀ n, θs n ∈ X') (hθ : θ ∈ X')
    (hθs_lim_θ : Tendsto θs atTop (𝓝 θ)) :
    Tendsto (fun n => d (θs n)) atTop (𝓝 (d θ)) := by
  have husc : Correspondence.IsUpperSemiContinuousOn
      (demandMarshallianCorrespondence u) X' := by
    intro θs' θ' xs x hθs' hθ' hθs'_lim_θ' hxs hxs_lim_x
    exact (demandMarshallian_isUpperSemiContinuous hu_cont) _ _ _ _ (fun n => hX' (hθs' _))
      (hX' hθ') hθs'_lim_θ' hxs hxs_lim_x
  have hlb : Correspondence.IsLocallyBoundedOn (demandMarshallianCorrespondence u) X' := by
    intro θ' hθ'
    have hlb_θ' := (demandMarshallian_isLocallyBounded u) _ (hX' hθ')
    cases hlb_θ' with
    | intro ε hε =>
      have hε2 := hε.right
      cases hε2 with
      | intro Y hY =>
        apply Exists.intro
        constructor
        . exact hε.left
        . apply Exists.intro
          constructor
          . exact hY.left
          . intro θ'' hθ'' hcloser
            grind
  exact Correspondence.isContinuous_of_isLocallyBoundedUpperSemiContinuous_singleton
    hd_singleton husc hlb hθs hθ hθs_lim_θ
  done

-- **Proposition 3.3.c.** The indirect utility function is continuous.
theorem indirectUtility_isContinuous {u : Bundle K → ℝ} (hu_cont : Continuous u)
    {θs : ℕ → Prices K × ℝ} {θ : Prices K × ℝ} (hθs : ∀ n, θs n ∈ cpDomain)
    (hθ : θ ∈ cpDomain) (hθs_lim_θ : Tendsto θs atTop (𝓝 θ)) :
    Tendsto (fun n => indirectUtility u (θs n).1 (θs n).2)
      atTop (𝓝 (indirectUtility u θ.1 θ.2)) := by
  have hθ'_nonempty : ∀ θ' : Prices K × ℝ, θ' ∈ cpDomain →
      (budgetCorrespondence θ').Nonempty := by
    intro θ' hθ'
    exact budget_nonempty hθ'
  have hF_cont : Continuous (Function.uncurry (fun (θ : Prices K × ℝ) => u)) := by
    fun_prop
  exact Correspondence.berges_maxValue_isContinuous hF_cont hθ'_nonempty
    budget_isUpperSemiContinuous budget_isLowerSemiContinuous budget_isLocallyBounded
    hθs hθ hθs_lim_θ
  done


end FinalProject
