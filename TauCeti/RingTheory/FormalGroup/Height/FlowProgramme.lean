/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.ZMod.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finsupp.Indicator
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import TauCeti.Algebra.Order.BigOperators.Sum.Alternating
import TauCeti.Algebra.Order.Ring.Basic
import TauCeti.Geometry.Convex.Cone.Farkas

/-!
# The flow programme of height-two Lubin–Tate letters

Fix a positive cycle length `n` and a natural number `p`, in practice a prime. Write
`γ_LT(p) = p / (p² - 1)` and `ρ_LT(p) = 1 / (p² - 1)` for the Taylor rates of the Lubin–Tate
formal group of height two. For a demand vector `D : ZMod n → ℝ`, a *flow* is a family
`x s i ≥ 0`, indexed by the letters `s : ZMod n` and the odd `i < n`, such that
`∑ᵢ (pⁱ x s i + x (s - i) i) ≤ D s` for every letter `s`; the entry `x s i` counts bi-power
monomials `y_s ^ (pⁱ) y_(s+i)`. The *flow programme* `𝔉_p(D)` is `γ_LT(p) ∑ₛ D s` minus the
supremum of the totals `∑ₛ ∑ᵢ x s i` of the flows.

## Main results

* `TauCeti.flowProgramme`: the flow programme `𝔉_p(D)`.
* `TauCeti.IsFlow`: the flows of a demand `D`; `TauCeti.flowProgramme_eq_sub_sSup` restates
  `𝔉_p(D)` through them.
* `TauCeti.IsFlow.sum_sum_le_sum_mul`: weak duality for a flow: its total is at most
  `∑ₛ D s * σ s` for every `σ ≥ 0` with `1 ≤ pⁱ σ s + σ (s + i)` for all odd `i < n`.
* `TauCeti.IsFlow.sum_sum_le_div`: the total of a flow is at most `∑ₛ D s / (p + 1)`, the case
  `σ s = 1 / (p + 1)`.
* `TauCeti.flowProgramme_le_sub_of_isFlow`, `TauCeti.sub_le_flowProgramme`: bounds on `𝔉_p(D)`
  from one flow, and from a bound on the totals of all flows.
* `TauCeti.flowProgramme_le`: `𝔉_p(D) ≤ γ_LT(p) ∑ₛ D s` for every `p` and `D`.
* `TauCeti.le_flowProgramme`: `ρ_LT(p) ∑ₛ D s ≤ 𝔉_p(D)` for `D ≥ 0` and `p ≠ 1`.
* `TauCeti.flowProgramme_eq_of_max_le_mul_min`: `𝔉_p(D) = ρ_LT(p) ∑ₛ D s` when `p > 1`, `n ≥ 2`
  and `D s ≤ p D t` for all letters `s`, `t`.
* `TauCeti.IsDualRadiusVector`: dual radius vectors `σ : ZMod n → ℝ` with `0 ≤ σ s ≤ 1` and
  `1 ≤ pⁱ σ s + σ (s + i)` for all odd `i < n`.
* `TauCeti.sum_mul_sub_le_flowProgramme`: weak duality for the flow programme: the dual objective
  `∑ₛ D s * (γ_LT(p) - σ s)` is at most `𝔉_p(D)` for `D ≥ 0` and every nonnegative `σ`
  satisfying the odd-shift covering inequalities.
* `TauCeti.exists_isDualRadiusVector_flowProgramme_eq`: for `D ≥ 0` the dual objective takes the
  value `𝔉_p(D)` at some dual radius vector.
* `TauCeti.flowProgramme_duality`: strong LP duality for even `n > 0` and `D ≥ 0`: `𝔉_p(D)` is the
  maximum of the dual objective `∑ₛ D s * (γ_LT(p) - σ s)` over the dual radius vectors `σ`,
  attained at one satisfying `1 ≤ pⁱ σ s + σ (s + i)` for every odd `i : ℕ`.

## References

* L. Alpöge's Lean formalization of the Riemann hypothesis for Dirichlet `L`-functions,
  <https://github.com/leanprover-community/riemann-hypothesis>, is the source of the flow
  programme and of the statements proved here: the bounds are
  `GlobalTheory.FlowProgrammeFacts.main`, and the equality for a nearly constant demand is
  `UpperTheory.fnum_eq_rho_mul_sum_of_demand_ratio_le`. The dual radius vectors are
  `Formalism.IncomingBounds.IsDual` and the duality statement is `Formalism.IncomingBounds.LemmaFa`,
  both in `src/Formalism/IncomingBounds/IncomingBound.lean`. The upstream proof
  `Formalism.IncomingBounds.strongDuality` and its `FlowLoadBounds` lemmas are in
  `src/Formalism/IncomingBounds/FlowDegreeBounds/MaxFlowValueAttained.lean`.
* The strong duality is deduced from Farkas' lemma for a finite linear programme,
  `Matrix.forall_dotProduct_le_iff_exists_vecMul_add_vecMul_eq` in
  `TauCeti.Geometry.Convex.Cone.Farkas`.
-/

public section

open Finset
open scoped Matrix

namespace TauCeti

/-- The *flow programme* `𝔉_p(D)` on the cycle `ZMod n`: `γ_LT(p) ∑ₛ D s`, with
`γ_LT(p) = p / (p² - 1)`, minus the supremum of the totals `∑ₛ ∑ᵢ x s i` of the flows `x ≥ 0`,
indexed by the letters `s` and the odd `i < n`, with `∑ᵢ (pⁱ x s i + x (s - i) i) ≤ D s` for every
`s`. For `D ≥ 0` the zero flow is a flow and the totals are bounded, so the supremum is the largest
total. If some `D s < 0`, there is no flow and the supremum is `sSup ∅ = 0`, so
`𝔉_p(D) = γ_LT(p) ∑ₛ D s`. At `p = 1` the division by `p² - 1 = 0` gives `γ_LT(1) = 0`. -/
noncomputable def flowProgramme (p n : ℕ) [NeZero n] (D : ZMod n → ℝ) : ℝ :=
  (p : ℝ) / ((p : ℝ) ^ 2 - 1) * ∑ s, D s -
    sSup {t : ℝ | ∃ x : ZMod n → ℕ → ℝ, (∀ s i, 0 ≤ x s i) ∧
      (∀ s, ∑ i ∈ (range n).filter Odd, ((p : ℝ) ^ i * x s i + x (s - i) i) ≤ D s) ∧
      t = ∑ s, ∑ i ∈ (range n).filter Odd, x s i}

/-- A *flow* for the demand `D : ZMod n → ℝ` at `p`: a family `x s i ≥ 0` with
`∑ᵢ (pⁱ x s i + x (s - i) i) ≤ D s` for every letter `s`, the sum running over the odd `i < n`. -/
structure IsFlow {n : ℕ} (p : ℕ) (D : ZMod n → ℝ) (x : ZMod n → ℕ → ℝ) : Prop where
  nonneg : ∀ s i, 0 ≤ x s i
  sum_le : ∀ s, ∑ i ∈ (range n).filter Odd, ((p : ℝ) ^ i * x s i + x (s - i) i) ≤ D s

variable {p n : ℕ} {D : ZMod n → ℝ} {x : ZMod n → ℕ → ℝ}

/-- The zero family is a flow for a nonnegative demand. -/
theorem isFlow_zero (hD : ∀ s, 0 ≤ D s) : IsFlow p D 0 :=
  ⟨fun _ _ ↦ le_rfl, fun s ↦ by simpa using hD s⟩

/-- A demand with `D s ≤ p D t` for all letters `s`, `t` and `p > 1` is nonnegative. -/
private theorem nonneg_of_le_mul (hp : 1 < p) (hD : ∀ s t, D s ≤ p * D t) (s : ZMod n) :
    0 ≤ D s := by
  nlinarith [hD s s, show (1 : ℝ) < p by exact_mod_cast hp]

/-- A *dual radius vector* for the flow programme at `p` on `ZMod n`: a vector `σ : ZMod n → ℝ`
with `0 ≤ σ s ≤ 1` for every `s`, and `1 ≤ pⁱ σ s + σ (s + i)` for every `s` and every odd
`i < n`. This is `Formalism.IncomingBounds.IsDual` of the reference. -/
def IsDualRadiusVector (p n : ℕ) (σ : ZMod n → ℝ) : Prop :=
  (∀ s, 0 ≤ σ s ∧ σ s ≤ 1) ∧
    ∀ s, ∀ i ∈ (range n).filter Odd, 1 ≤ (p : ℝ) ^ i * σ s + σ (s + i)

/-- Characterization of dual radius vectors by their defining constraints. -/
@[grind =]
theorem isDualRadiusVector_iff {σ : ZMod n → ℝ} :
    IsDualRadiusVector p n σ ↔ (∀ s, 0 ≤ σ s ∧ σ s ≤ 1) ∧
      ∀ s, ∀ i ∈ (range n).filter Odd, 1 ≤ (p : ℝ) ^ i * σ s + σ (s + i) :=
  Iff.rfl

/-- The coordinates of a dual radius vector are nonnegative. -/
@[grind →]
theorem IsDualRadiusVector.nonneg {σ : ZMod n → ℝ} (hσ : IsDualRadiusVector p n σ) : 0 ≤ σ :=
  fun s ↦ (hσ.1 s).1

/-- The coordinates of a dual radius vector are at most `1`. -/
@[grind →]
theorem IsDualRadiusVector.le_one {σ : ZMod n → ℝ} (hσ : IsDualRadiusVector p n σ) : σ ≤ 1 :=
  fun s ↦ (hσ.1 s).2

/-- A dual radius vector satisfies `1 ≤ pⁱ σ s + σ (s + i)` for every letter `s` and every odd
shift `i < n`. -/
theorem IsDualRadiusVector.one_le {σ : ZMod n → ℝ} (hσ : IsDualRadiusVector p n σ) (s : ZMod n)
    (i : ℕ) (hi : i ∈ (range n).filter Odd) : 1 ≤ (p : ℝ) ^ i * σ s + σ (s + i) :=
  hσ.2 s i hi

grind_pattern IsDualRadiusVector.one_le => IsDualRadiusVector p n σ, s + (i : ZMod n)

/-- Increasing the radii of a dual radius vector preserves feasibility when every radius stays
at most `1`. -/
theorem IsDualRadiusVector.mono {σ τ : ZMod n → ℝ} (hσ : IsDualRadiusVector p n σ)
    (hστ : σ ≤ τ) (hτ : τ ≤ 1) : IsDualRadiusVector p n τ := by
  refine isDualRadiusVector_iff.mpr ⟨fun s ↦ ⟨(hσ.nonneg s).trans (hστ s), hτ s⟩, ?_⟩
  intro s i hi
  exact (hσ.one_le s i hi).trans
    (add_le_add (mul_le_mul_of_nonneg_left (hστ s) (by positivity)) (hστ (s + i)))

/-- The uniform radii `σ s = 1 / (p + 1)` form a dual radius vector for every cycle length. -/
theorem isDualRadiusVector_const_one_div (p n : ℕ) :
    IsDualRadiusVector p n (fun _ ↦ 1 / ((p : ℝ) + 1)) := by
  have hp : (0 : ℝ) < p + 1 := by positivity
  refine isDualRadiusVector_iff.mpr
    ⟨fun _ ↦ ⟨by positivity, (div_le_iff₀ hp).mpr (by simp)⟩, fun _ i hi ↦ ?_⟩
  have hpi : (p : ℝ) ≤ (p : ℝ) ^ i := by
    exact_mod_cast Nat.le_self_pow (mem_filter.mp hi).2.pos.ne' p
  rw [mul_one_div, ← add_div, le_div_iff₀ hp, one_mul]
  exact add_le_add hpi le_rfl

variable [NeZero n]

/-- `𝔉_p(D)` is `γ_LT(p) ∑ₛ D s` minus the supremum of the totals of the flows. -/
theorem flowProgramme_eq_sub_sSup :
    flowProgramme p n D = (p : ℝ) / ((p : ℝ) ^ 2 - 1) * ∑ s, D s -
      sSup {t : ℝ | ∃ x, IsFlow p D x ∧ t = ∑ s, ∑ i ∈ (range n).filter Odd, x s i} := by
  rw [flowProgramme]
  congr 2
  ext t
  exact ⟨fun ⟨x, h0, h1, ht⟩ ↦ ⟨x, ⟨h0, h1⟩, ht⟩, fun ⟨x, ⟨h0, h1⟩, ht⟩ ↦ ⟨x, h0, h1, ht⟩⟩

/-- The column indices of the flow programme LP: a letter and an odd shift `i < n`. -/
private abbrev FlowIndex (n : ℕ) : Type := ZMod n × {i // i ∈ (range n).filter Odd}

omit [NeZero n] in
/-- The flow `x s i` of a vector `v` on the column indices, extended by zero to all shifts `i`. -/
private noncomputable def flowOfVec (v : FlowIndex n → ℝ) (s : ZMod n) (i : ℕ) : ℝ :=
  Finsupp.indicator ((range n).filter Odd) (fun j hj ↦ v (s, ⟨j, hj⟩)) i

omit [NeZero n] in
private theorem flowOfVec_of_mem (v : FlowIndex n → ℝ) (s : ZMod n) {i : ℕ}
    (hi : i ∈ (range n).filter Odd) : flowOfVec v s i = v (s, ⟨i, hi⟩) :=
  Finsupp.indicator_of_mem hi _

/-- The demand block of the flow programme LP. Each column contributes at its source and target. -/
private noncomputable def flowDemandMatrix (p n : ℕ) : Matrix (ZMod n) (FlowIndex n) ℝ :=
  fun s k ↦ ((Pi.single k.1 ((p : ℝ) ^ (k.2 : ℕ)) +
    Pi.single (k.1 + (k.2 : ℕ)) 1 : ZMod n → ℝ) s)

/-- Row evaluation of the demand block. -/
private theorem flowDemandMatrix_mulVec (v : FlowIndex n → ℝ) (s : ZMod n) :
    (flowDemandMatrix p n).mulVec v s = ∑ i ∈ (range n).filter Odd,
      ((p : ℝ) ^ i * flowOfVec v s i + flowOfVec v (s - i) i) := by
  simp only [Matrix.mulVec, dotProduct, flowDemandMatrix, Pi.add_apply, Pi.single_apply]
  rw [← Finset.sum_attach ((range n).filter Odd), Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [flowOfVec_of_mem _ _ i.property, add_mul, ite_mul, zero_mul, one_mul,
    Finset.sum_add_distrib]
  have hshift (t : ZMod n) : s = t + (i : ℕ) ↔ t = s - (i : ℕ) :=
    eq_comm.trans eq_sub_iff_add_eq.symm
  simp only [hshift, Fintype.sum_ite_eq, Fintype.sum_ite_eq']

/-- Column evaluation of the demand block. -/
private theorem vecMul_flowDemandMatrix (y : ZMod n → ℝ) (k : FlowIndex n) :
    Matrix.vecMul y (flowDemandMatrix p n) k = (p : ℝ) ^ (k.2 : ℕ) * y k.1 + y (k.1 + k.2) := by
  rw [Matrix.vecMul_apply]
  have hcol : (flowDemandMatrix p n).col k =
      Pi.single k.1 ((p : ℝ) ^ (k.2 : ℕ)) + Pi.single (k.1 + (k.2 : ℕ)) 1 := by
    funext s
    rw [Matrix.col_apply, flowDemandMatrix]
  rw [hcol, dotProduct_add, dotProduct_single, dotProduct_single_one, mul_comm]

/-- The total of the flow of a vector `v` is the sum of the entries of `v`. -/
private theorem sum_sum_flowOfVec (v : FlowIndex n → ℝ) :
    ∑ s, ∑ i ∈ (range n).filter Odd, flowOfVec v s i = ∑ k, v k := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← Finset.sum_attach ((range n).filter Odd)]
  exact Finset.sum_congr rfl fun i _ ↦ flowOfVec_of_mem v s i.property

/-- **Weak duality** for a flow on a positive cycle. If `σ ≥ 0` satisfies
`1 ≤ pⁱ σ s + σ (s + i)` for every letter `s` and odd `i < n`, then the total of any flow
for `D` is at most `∑ₛ D s * σ s`.
The demand pairing corresponds to Alpöge's
`FlowLoadBounds.pair_eq` and `FlowLoadBounds.weak_core`. -/
theorem IsFlow.sum_sum_le_sum_mul {σ : ZMod n → ℝ} (hx : IsFlow p D x) (h0 : ∀ s, 0 ≤ σ s)
    (hodd : ∀ s, ∀ i ∈ (range n).filter Odd, 1 ≤ (p : ℝ) ^ i * σ s + σ (s + i)) :
    ∑ s, ∑ i ∈ (range n).filter Odd, x s i ≤ ∑ s, D s * σ s := by
  let v : FlowIndex n → ℝ := fun k ↦ x k.1 k.2
  have hv (s : ZMod n) {i : ℕ} (hi : i ∈ (range n).filter Odd) : flowOfVec v s i = x s i :=
    flowOfVec_of_mem v s hi
  have htotal : ∑ s, ∑ i ∈ (range n).filter Odd, x s i = dotProduct 1 v := by
    rw [one_dotProduct, ← sum_sum_flowOfVec]
    exact sum_congr rfl fun s _ ↦ sum_congr rfl fun _ hi ↦ (hv s hi).symm
  have hrow : (flowDemandMatrix p n).mulVec v ≤ D := fun s ↦ by
    rw [flowDemandMatrix_mulVec]
    exact le_of_eq_of_le (sum_congr rfl fun _ hi ↦ by rw [hv _ hi, hv _ hi]) (hx.sum_le s)
  have hcol : 1 ≤ Matrix.vecMul σ (flowDemandMatrix p n) := fun k ↦ by
    rw [Pi.one_apply, vecMul_flowDemandMatrix]
    exact hodd k.1 k.2 k.2.property
  rw [htotal]
  calc dotProduct 1 v ≤ dotProduct (Matrix.vecMul σ (flowDemandMatrix p n)) v :=
      dotProduct_le_dotProduct_of_nonneg_right hcol (fun k ↦ hx.nonneg k.1 k.2)
    _ = dotProduct σ ((flowDemandMatrix p n).mulVec v) := (Matrix.dotProduct_mulVec _ _ _).symm
    _ ≤ dotProduct σ D := dotProduct_le_dotProduct_of_nonneg_left hrow h0
    _ = ∑ s, D s * σ s := dotProduct_comm _ _

/-- On a positive cycle, the total of a flow is at most `∑ₛ D s / (p + 1)` by weak duality
with the uniform radii `σ s = 1 / (p + 1)`. -/
theorem IsFlow.sum_sum_le_div (hx : IsFlow p D x) :
    ∑ s, ∑ i ∈ (range n).filter Odd, x s i ≤ (∑ s, D s) / (p + 1) := by
  have hσ := isDualRadiusVector_const_one_div p n
  exact (hx.sum_sum_le_sum_mul hσ.nonneg hσ.one_le).trans_eq (by rw [← sum_mul, mul_one_div])

/-- The total of a flow is at most the supremum of the totals of all flows. -/
private theorem IsFlow.sum_sum_le_sSup (hx : IsFlow p D x) :
    ∑ s, ∑ i ∈ (range n).filter Odd, x s i ≤
      sSup {t : ℝ | ∃ x, IsFlow p D x ∧ t = ∑ s, ∑ i ∈ (range n).filter Odd, x s i} :=
  le_csSup ⟨(∑ s, D s) / (p + 1), by rintro _ ⟨y, hy, rfl⟩; exact hy.sum_sum_le_div⟩ ⟨x, hx, rfl⟩

/-- A flow `x` bounds the flow programme from above: `𝔉_p(D) ≤ γ_LT(p) ∑ₛ D s - ∑ₛ ∑ᵢ x s i`. -/
theorem flowProgramme_le_sub_of_isFlow (hx : IsFlow p D x) :
    flowProgramme p n D ≤
      (p : ℝ) / ((p : ℝ) ^ 2 - 1) * ∑ s, D s - ∑ s, ∑ i ∈ (range n).filter Odd, x s i := by
  rw [flowProgramme_eq_sub_sSup]
  exact sub_le_sub_left hx.sum_sum_le_sSup _

/-- A bound on every flow total for a nonnegative demand also bounds their supremum. -/
private theorem sSup_flowTotals_le {c : ℝ} (hD : ∀ s, 0 ≤ D s)
    (h : ∀ x, IsFlow p D x → ∑ s, ∑ i ∈ (range n).filter Odd, x s i ≤ c) :
    sSup {t : ℝ | ∃ x, IsFlow p D x ∧ t = ∑ s, ∑ i ∈ (range n).filter Odd, x s i} ≤ c := by
  refine csSup_le ⟨_, 0, isFlow_zero hD, rfl⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  exact h x hx

/-- If every flow of a nonnegative demand `D` has total at most `c`, then
`γ_LT(p) ∑ₛ D s - c ≤ 𝔉_p(D)`. -/
theorem sub_le_flowProgramme {c : ℝ} (hD : ∀ s, 0 ≤ D s)
    (h : ∀ x, IsFlow p D x → ∑ s, ∑ i ∈ (range n).filter Odd, x s i ≤ c) :
    (p : ℝ) / ((p : ℝ) ^ 2 - 1) * ∑ s, D s - c ≤ flowProgramme p n D := by
  rw [flowProgramme_eq_sub_sSup]
  exact sub_le_sub_left (sSup_flowTotals_le hD h) _

/-- `γ_LT(p) - ρ_LT(p) = 1 / (p + 1)` for `p ≠ 1`. -/
private theorem div_sub_one_div_sq_sub_one (hp : p ≠ 1) :
    (p : ℝ) / ((p : ℝ) ^ 2 - 1) - 1 / ((p : ℝ) ^ 2 - 1) = 1 / (p + 1) := by
  have h1 : (p : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp)
  rw [← sub_div, show (p : ℝ) ^ 2 - 1 = (p - 1) * (p + 1) by ring, ← div_div, div_self h1]

/-- `ρ_LT(p) ∑ₛ D s = γ_LT(p) ∑ₛ D s - ∑ₛ D s / (p + 1)` for `p ≠ 1`. -/
private theorem one_div_sq_sub_one_mul_sum (hp : p ≠ 1) :
    1 / ((p : ℝ) ^ 2 - 1) * ∑ s, D s =
      (p : ℝ) / ((p : ℝ) ^ 2 - 1) * ∑ s, D s - (∑ s, D s) / (p + 1) := by
  linear_combination (-∑ s, D s) * div_sub_one_div_sq_sub_one hp

/-- For a positive cycle length, the flow programme satisfies `𝔉_p(D) ≤ γ_LT(p) ∑ₛ D s`
for every `p` and `D`. -/
theorem flowProgramme_le (p n : ℕ) [NeZero n] (D : ZMod n → ℝ) :
    flowProgramme p n D ≤ (p : ℝ) / ((p : ℝ) ^ 2 - 1) * ∑ s, D s := by
  rw [flowProgramme_eq_sub_sSup]
  refine sub_le_self _ (Real.sSup_nonneg ?_)
  rintro _ ⟨x, hx, rfl⟩
  exact sum_nonneg fun s _ ↦ sum_nonneg fun i _ ↦ hx.nonneg s i

/-- The lower bound of the flow programme: `ρ_LT(p) ∑ₛ D s ≤ 𝔉_p(D)` for a nonnegative demand
`D` and `p ≠ 1`, with `ρ_LT(p) = 1 / (p² - 1)`. -/
theorem le_flowProgramme (hp : p ≠ 1) (hD : ∀ s, 0 ≤ D s) :
    1 / ((p : ℝ) ^ 2 - 1) * ∑ s, D s ≤ flowProgramme p n D := by
  rw [one_div_sq_sub_one_mul_sum hp]
  exact sub_le_flowProgramme hD fun x hx ↦ hx.sum_sum_le_div

/-- For `p > 1`, `n ≥ 2` and a demand with `D s ≤ p D t` for all `s`, `t`, the equations
`p y s + y (s - 1) = D s` have a nonnegative solution on `ZMod n`: the alternating sum
`y s = ∑_{k < n} (-1/p)ᵏ D (s - k) / (p (1 - (-1/p)ⁿ))`. -/
private theorem exists_nonneg_shift_solution (hp : 1 < p) (hD : ∀ s t, D s ≤ p * D t) :
    ∃ y : ZMod n → ℝ, (∀ s, 0 ≤ y s) ∧ ∀ s, (p : ℝ) * y s + y (s - 1) = D s := by
  have hq : (1 : ℝ) < p := by exact_mod_cast hp
  set r : ℝ := -1 / p with hr
  have hrn : r ^ n < 1 := by
    refine (le_abs_self _).trans_lt ?_
    rw [abs_pow, hr, abs_div, abs_neg, abs_one, Nat.abs_cast]
    exact pow_lt_one₀ (by positivity) ((div_lt_one (by linarith)).mpr hq) (NeZero.ne n)
  set A : ZMod n → ℝ := fun s ↦ ∑ k ∈ range n, r ^ k * D (s - k)
  have hA0 : ∀ s, 0 ≤ A s := fun s ↦ by
    have hanti : Antitone fun k : ℕ ↦ D (s - k) / (p : ℝ) ^ k := by
      refine antitone_nat_of_succ_le fun k ↦ ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity), pow_succ]
      have h := hD (s - (k + 1 : ℕ)) (s - k)
      have hpk : (0 : ℝ) ≤ (p : ℝ) ^ k := by positivity
      nlinarith
    convert hanti.sum_range_neg_one_pow_mul_nonneg
      (fun k ↦ div_nonneg (nonneg_of_le_mul hp hD _) (by positivity)) n using 2 with k
    rw [hr, div_pow]
    ring
  have key : ∀ s, (p : ℝ) * A s + A (s - 1) = p * (1 - r ^ n) * D s := fun s ↦ by
    set f : ℕ → ℝ := fun k ↦ r ^ k * D (s - k)
    have h1 : A (s - 1) = -p * ∑ k ∈ range n, f (k + 1) := by
      rw [Finset.mul_sum]
      refine sum_congr rfl fun k _ ↦ ?_
      simp only [f, Nat.cast_succ, sub_add_eq_sub_sub_swap, pow_succ, hr]
      field_simp
    calc (p : ℝ) * A s + A (s - 1) = p * ∑ k ∈ range n, (f k - f (k + 1)) := by
          rw [h1, sum_sub_distrib]; ring
      _ = p * (1 - r ^ n) * D s := by
          rw [sum_range_sub']
          simp only [f, pow_zero, one_mul, Nat.cast_zero, sub_zero, ZMod.natCast_self]
          ring
  refine ⟨fun s ↦ A s / (p * (1 - r ^ n)), fun s ↦ div_nonneg (hA0 s)
    (mul_nonneg (by positivity) (by linarith)), fun s ↦ ?_⟩
  dsimp only
  have hc : (p : ℝ) * (1 - r ^ n) ≠ 0 := mul_ne_zero (by positivity) (by linarith)
  rw [mul_div_assoc', ← add_div, div_eq_iff hc]
  linear_combination key s

/-- The flow programme of a nearly constant demand: for `p > 1`, `n ≥ 2` and `D s ≤ p D t` for all
letters `s`, `t`, `𝔉_p(D) = ρ_LT(p) ∑ₛ D s` with `ρ_LT(p) = 1 / (p² - 1)`. -/
theorem flowProgramme_eq_of_max_le_mul_min (hp : 1 < p) (hn : 1 < n)
    (hD : ∀ s t, D s ≤ p * D t) :
    flowProgramme p n D = 1 / ((p : ℝ) ^ 2 - 1) * ∑ s, D s := by
  refine le_antisymm ?_ (le_flowProgramme hp.ne' (nonneg_of_le_mul hp hD))
  obtain ⟨y, hy0, hy⟩ := exists_nonneg_shift_solution hp hD
  have hsum : ∑ s, y s = (∑ s, D s) / (p + 1) := by
    rw [eq_div_iff (by positivity), ← sum_congr rfl fun s _ ↦ hy s, sum_add_distrib,
      ← Finset.mul_sum, Fintype.sum_equiv (Equiv.subRight 1) (fun s ↦ y (s - 1)) y fun _ ↦ rfl]
    ring
  have h1 : 1 ∈ (range n).filter Odd := mem_filter.mpr ⟨mem_range.mpr hn, odd_one⟩
  -- The flow carried by the shift `i = 1` alone, equal to `y` there.
  have hflow : IsFlow p D fun s i ↦ if i = 1 then y s else 0 := by
    refine ⟨fun s i ↦ ?_, fun s ↦ ?_⟩
    · split_ifs
      exacts [hy0 s, le_rfl]
    · rw [sum_eq_single_of_mem 1 h1 fun i _ hi ↦ by simp [hi]]
      simp only [↓reduceIte, pow_one, Nat.cast_one]
      exact (hy s).le
  have htotal : ∑ s, ∑ i ∈ (range n).filter Odd, (if i = 1 then y s else 0) = ∑ s, y s :=
    sum_congr rfl fun s _ ↦ by simp only [sum_ite_eq', h1, ↓reduceIte]
  rw [one_div_sq_sub_one_mul_sum hp.ne', ← hsum, ← htotal]
  exact flowProgramme_le_sub_of_isFlow hflow

/-! ### Linear-programming duality -/

/-- For an even cycle length `n > 0`, the covering inequalities at a letter `s` with `σ s ≥ 0`
extend from odd shifts `i < n` to all odd shifts. This is the local form of Alpöge's
`FlowLoadBounds.dualAll_of_dual`. -/
theorem one_le_pow_mul_add_of_odd {σ : ZMod n → ℝ} (s : ZMod n) (h0 : 0 ≤ σ s)
    (hodd : ∀ i ∈ (range n).filter Odd, 1 ≤ (p : ℝ) ^ i * σ s + σ (s + i))
    (hn : Even n) {i : ℕ} (hi : Odd i) :
    1 ≤ (p : ℝ) ^ i * σ s + σ (s + i) := by
  have hmem : i % n ∈ (range n).filter Odd :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt i (Nat.pos_of_ne_zero (NeZero.ne n))),
      hi.mod_even hn⟩
  have hpow : (p : ℝ) ^ (i % n) ≤ (p : ℝ) ^ i := by
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · rw [Nat.cast_zero, zero_pow (hi.mod_even hn).pos.ne', zero_pow hi.pos.ne']
    · exact pow_le_pow_right₀ (by exact_mod_cast hp) (Nat.mod_le i n)
  calc (1 : ℝ) ≤ (p : ℝ) ^ (i % n) * σ s + σ (s + (i % n : ℕ)) := hodd (i % n) hmem
    _ = (p : ℝ) ^ (i % n) * σ s + σ (s + i) := by rw [ZMod.natCast_mod]
    _ ≤ (p : ℝ) ^ i * σ s + σ (s + i) :=
      add_le_add (mul_le_mul_of_nonneg_right hpow h0) le_rfl

/-- On a positive even cycle, dual radius vectors are characterized by the coordinate bounds
and the covering inequalities for every odd shift. -/
theorem isDualRadiusVector_iff_of_even {σ : ZMod n → ℝ} (hn : Even n) :
    IsDualRadiusVector p n σ ↔ (∀ s, 0 ≤ σ s ∧ σ s ≤ 1) ∧
      ∀ s, ∀ i : ℕ, Odd i → 1 ≤ (p : ℝ) ^ i * σ s + σ (s + i) := by
  constructor
  · intro hσ
    exact ⟨fun s ↦ ⟨hσ.nonneg s, hσ.le_one s⟩, fun s _ hi ↦
      one_le_pow_mul_add_of_odd s (hσ.nonneg s) (hσ.one_le s) hn hi⟩
  · rintro ⟨hbounds, hodd⟩
    exact isDualRadiusVector_iff.mpr ⟨hbounds, fun s i hi ↦ hodd s i (mem_filter.mp hi).2⟩

/-- The gap between the flow programme and the dual objective is the demand-radius pairing
minus the supremum of the flow totals. -/
private theorem flowProgramme_sub_sum_mul_sub (σ : ZMod n → ℝ) :
    flowProgramme p n D - ∑ s, D s * ((p : ℝ) / ((p : ℝ) ^ 2 - 1) - σ s) =
      (∑ s, D s * σ s) -
        sSup {t : ℝ | ∃ x, IsFlow p D x ∧ t = ∑ s, ∑ i ∈ (range n).filter Odd, x s i} := by
  have hobjective : ∑ s, D s * ((p : ℝ) / ((p : ℝ) ^ 2 - 1) - σ s) =
      (p : ℝ) / ((p : ℝ) ^ 2 - 1) * ∑ s, D s - ∑ s, D s * σ s := by
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun s _ ↦ by rw [mul_sub, mul_comm (D s) _]
  rw [flowProgramme_eq_sub_sSup, hobjective, sub_sub_sub_cancel_left]

/-- **Weak duality** for the flow programme on a positive cycle. For a nonnegative demand `D`,
the dual objective `∑ₛ D s * (γ_LT(p) - σ s)` is at most `𝔉_p(D)` whenever `σ ≥ 0` satisfies
`1 ≤ pⁱ σ s + σ (s + i)` at every letter and every odd shift `i < n`. -/
theorem sum_mul_sub_le_flowProgramme {σ : ZMod n → ℝ} (h0 : ∀ s, 0 ≤ σ s)
    (hodd : ∀ s, ∀ i ∈ (range n).filter Odd, 1 ≤ (p : ℝ) ^ i * σ s + σ (s + i))
    (hD : ∀ s, 0 ≤ D s) :
    ∑ s, D s * ((p : ℝ) / ((p : ℝ) ^ 2 - 1) - σ s) ≤ flowProgramme p n D := by
  rw [← sub_nonneg, flowProgramme_sub_sum_mul_sub, sub_nonneg]
  exact sSup_flowTotals_le hD fun _ hx ↦ hx.sum_sum_le_sum_mul h0 hodd

omit [NeZero n] in
/-- Clamping a nonnegative dual certificate to `[0, 1]` gives a dual radius vector, as in
Alpöge's `FlowLoadBounds.clip_dual`. -/
private theorem isDualRadiusVector_min_one {σ : ZMod n → ℝ} (h0 : ∀ s, 0 ≤ σ s)
    (hodd : ∀ s, ∀ i ∈ (range n).filter Odd, 1 ≤ (p : ℝ) ^ i * σ s + σ (s + i)) :
    IsDualRadiusVector p n fun s ↦ min (σ s) 1 := by
  refine isDualRadiusVector_iff.mpr
    ⟨fun s ↦ ⟨le_min (h0 s) zero_le_one, min_le_right _ _⟩, fun s i hi ↦ ?_⟩
  have hpow : (p : ℝ) ^ i = 0 ∨ 1 ≤ (p : ℝ) ^ i := by
    exact_mod_cast (Nat.eq_zero_or_pos (p ^ i) : p ^ i = 0 ∨ 1 ≤ p ^ i)
  exact le_mul_min_add_min zero_le_one (h0 s) (h0 _) hpow (hodd s i hi)

/-- For nonnegative demand `D`, every upper bound `M` on the total of all flows admits a dual
radius vector `σ` with `∑ₛ D s * σ s ≤ M`. -/
private theorem exists_isDualRadiusVector_sum_mul_le {M : ℝ} (hD : ∀ s, 0 ≤ D s)
    (hM : ∀ x, IsFlow p D x → ∑ s, ∑ i ∈ (range n).filter Odd, x s i ≤ M) :
    ∃ σ : ZMod n → ℝ, IsDualRadiusVector p n σ ∧ ∑ s, D s * σ s ≤ M := by
  set A := Matrix.fromRows (flowDemandMatrix p n) (-1 : Matrix (FlowIndex n) (FlowIndex n) ℝ)
    with hA
  have hfeas : ∃ v, A.mulVec v ≤ Sum.elim D 0 ∧ (0 : Matrix (Fin 0) (FlowIndex n) ℝ).mulVec v = 0 :=
    ⟨0, fun r ↦ by rcases r with s | k <;> simp [hD], by simp⟩
  have hvalid : ∀ v, A.mulVec v ≤ Sum.elim D 0 → (0 : Matrix (Fin 0) (FlowIndex n) ℝ).mulVec v = 0 →
      dotProduct 1 v ≤ M := fun v hv _ ↦ by
    rw [hA, Matrix.fromRows_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec] at hv
    have hx : IsFlow p D (flowOfVec v) := by
      refine ⟨fun s i ↦ ?_, fun s ↦ ?_⟩
      · by_cases hi : i ∈ (range n).filter Odd
        · rw [flowOfVec_of_mem v s hi, ← neg_nonpos]
          simpa only [Sum.elim_inr, Pi.neg_apply, Pi.zero_apply]
            using (Pi.le_def.mp hv) (.inr (s, ⟨i, hi⟩))
        · simp [flowOfVec, hi]
      · rw [← flowDemandMatrix_mulVec]
        simpa only [Sum.elim_inl] using (Pi.le_def.mp hv) (.inl s)
    rw [one_dotProduct, ← sum_sum_flowOfVec]
    exact hM _ hx
  obtain ⟨y, hy, _, hyA, hyb⟩ :=
    (Matrix.forall_dotProduct_le_iff_exists_vecMul_add_vecMul_eq A (Sum.elim D 0)
      (0 : Matrix (Fin 0) (FlowIndex n) ℝ) 0 1 M hfeas).mp hvalid
  simp only [A, Matrix.vecMul_fromRows, Matrix.vecMul_neg, Matrix.vecMul_one, Matrix.vecMul_zero,
    add_zero, dotProduct_zero] at hyA hyb
  let σ : ZMod n → ℝ := y ∘ Sum.inl
  have hcover (s : ZMod n) (i : ℕ) (hi : i ∈ (range n).filter Odd) :
      1 ≤ (p : ℝ) ^ i * σ s + σ (s + i) := by
    have h := congrFun hyA (s, ⟨i, hi⟩)
    simp only [Pi.add_apply, Pi.neg_apply, Function.comp_apply, Pi.one_apply,
      vecMul_flowDemandMatrix] at h
    have hslack : 0 ≤ y (.inr (s, ⟨i, hi⟩)) := hy _
    simp only [σ, Function.comp_apply]
    linarith
  refine ⟨_, isDualRadiusVector_min_one (σ := σ) (fun s ↦ hy (.inl s)) hcover, ?_⟩
  conv at hyb =>
    lhs
    rw [← Sum.elim_comp_inl_inr y, sumElim_dotProduct_sumElim, dotProduct_zero, add_zero]
  rw [dotProduct_comm] at hyb
  exact (sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (min_le_left _ _) (hD s)).trans hyb

/-- **Strong duality** for the flow programme on a positive cycle with nonnegative demand `D`.
The dual objective `∑ₛ D s * (γ_LT(p) - σ s)` takes the value `𝔉_p(D)` at some dual radius vector
`σ`. By weak duality (`sum_mul_sub_le_flowProgramme`) this is the maximum of the dual objective. -/
theorem exists_isDualRadiusVector_flowProgramme_eq (p : ℕ) (hD : ∀ s, 0 ≤ D s) :
    ∃ σ : ZMod n → ℝ, IsDualRadiusVector p n σ ∧
      flowProgramme p n D = ∑ s, D s * ((p : ℝ) / ((p : ℝ) ^ 2 - 1) - σ s) := by
  obtain ⟨σ, hσ, hsum⟩ := exists_isDualRadiusVector_sum_mul_le hD fun _ hx ↦ hx.sum_sum_le_sSup
  refine ⟨σ, hσ, le_antisymm ?_ (sum_mul_sub_le_flowProgramme hσ.nonneg hσ.one_le hD)⟩
  rw [← sub_nonpos, flowProgramme_sub_sum_mul_sub, sub_nonpos]
  exact hsum

/-- **Strong LP duality for the flow programme**: for even `n > 0` and a nonnegative demand `D`,
`𝔉_p(D)` is the maximum of the dual objective `∑ₛ D s * (γ_LT(p) - σ s)` over the dual radius
vectors `σ`: the objective is at most `𝔉_p(D)` at every dual radius vector, and equals it at one
that also satisfies `1 ≤ pⁱ σ s + σ (s + i)` for every odd `i : ℕ`, including `i ≥ n`.
This generalizes `Formalism.IncomingBounds.LemmaFa` to all natural `p`. -/
theorem flowProgramme_duality (p : ℕ) (hn : Even n) (hD : ∀ s, 0 ≤ D s) :
    (∀ σ, IsDualRadiusVector p n σ →
        ∑ s, D s * ((p : ℝ) / ((p : ℝ) ^ 2 - 1) - σ s) ≤ flowProgramme p n D) ∧
      ∃ σ : ZMod n → ℝ, IsDualRadiusVector p n σ ∧
        (∀ s, ∀ i : ℕ, Odd i → 1 ≤ (p : ℝ) ^ i * σ s + σ (s + i)) ∧
        flowProgramme p n D = ∑ s, D s * ((p : ℝ) / ((p : ℝ) ^ 2 - 1) - σ s) := by
  refine ⟨fun σ hσ ↦ sum_mul_sub_le_flowProgramme hσ.nonneg hσ.one_le hD, ?_⟩
  obtain ⟨σ, hσ, heq⟩ := exists_isDualRadiusVector_flowProgramme_eq p hD
  exact ⟨σ, hσ, ((isDualRadiusVector_iff_of_even hn).mp hσ).2, heq⟩

end TauCeti
