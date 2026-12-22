/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Ideal.AffineBlowup.Coordinates
public import TauCeti.RingTheory.MarkedIdeal.NormalizedOrder
public import TauCeti.RingTheory.MvPolynomial.LocalOrder
import Mathlib.Basic.ENNReal.Inv
import TauCeti.Algebra.MvPolynomial.Division
import TauCeti.Data.Finsupp.Weight

/-!
# Recovering the normalized order from axis blowups

Let `(f i, d i)` be a family of polynomials on affine space with natural marks, and let `a` be a
point. Bierstone and Milman recover the normalized order `μ = min_i ord_a (f i) / d i` of the
family from the cosupports of its transforms under a particular kind of test sequence, which is
how they prove that `μ` depends only on the test-equivalence class of the family:

1. take the product with a line, with coordinate `t`, and move the point `(a, 0)` to the origin;
2. blow up `β ≥ 1` times a point, each time the point where the strict transform of the line
   `{a} × 𝔸¹` meets the new exceptional hypersurface, that is the origin of the chart of `t`;
3. blow up `α` times the exceptional hypersurface `t = 0` of the chart, which is a Cartier
   centre, so that the blowup is an isomorphism but each step still divides by `t ^ d i`.

Every blowup is controlled: a pulled-back member is divided by `t ^ d i`, and a centre is
admissible only if it lies in the cosupport of the transformed family. The set `S` of pairs
`(β, α)` for which all these steps are admissible and the exceptional hypersurface `t = 0` still
lies in the final cosupport is `TauCeti.axisTestSet`. Containment of the hypersurface `t = 0` in
the cosupport of `(g, d)` is measured at its generic point: it means `t ^ d ∣ g`. This is also
exactly when the Cartier centre `t = 0` may be blown up.

In the chart of `t`, the `β` point blowups pull a polynomial `p` back along the substitution
`Xᵢ ↦ t ^ β Xᵢ` (`TauCeti.axisBlowupSubst`), which is the `β`-th iterate of the chart substitution
`TauCeti.coordinateBlowupSubst` of the pivot `t` (`TauCeti.coordinateBlowupSubst_axisBlowupSubst`).
It sends a monomial `Xᵞ` to `t ^ (β |γ|) Xᵞ`, so `t ^ n` divides the pullback of `p` exactly when
`n ≤ β ord₀(p)` (`TauCeti.X_pow_dvd_axisBlowupSubst_iff`), and the pullback has order
`(β + 1) ord₀(p)` at the origin (`TauCeti.orderAt_axisBlowupSubst`). Consequently
(`TauCeti.mem_axisTestSet_iff`)

  `(β, α) ∈ S ↔ 0 < β ∧ ∀ i, (β + α + 1) d i ≤ β ord_a (f i)`,

which over a field reads `β (μ - 1) - α ≥ 1`, that is `β + α + 1 ≤ β μ`
(`TauCeti.mem_axisTestSet_iff_normalizedOrder`). Hence `S` is empty exactly when `μ ≤ 1`
(`TauCeti.axisTestSet_eq_empty_iff`), and the supremum of `(α + 1) / β` over `S` is `μ - 1`
(`TauCeti.iSup_axisTestSet_eq_normalizedOrder_sub_one`), so that
`μ = 1 + sup_{(β, α) ∈ S} (α + 1) / β` at a point of the cosupport
(`TauCeti.normalizedOrder_eq_one_add_iSup_axisTestSet`). A family of zeros has `μ = ∞`,
and then `S` consists of all pairs with `β ≥ 1`.

No hypothesis on the characteristic or on the coefficient ring is needed for the computation of
`S`; the comparison with the normalized order uses the local order at a rational point of affine
space over a field.

## References

* E. Bierstone and P. D. Milman, *Canonical desingularization in characteristic zero by blowing
  up the maximum strata of a local invariant*, Invent. Math. 128 (1997), Proposition 4.8, p. 243,
  and its proof via Lemma 5.2, pp. 248–250.
-/

public section

open MvPolynomial ENNReal

namespace TauCeti

variable {σ R : Type*} [CommSemiring R]

section Subst

/-- The pullback along `β` point blowups in the chart of `t = X none`: the substitution
`Xᵢ ↦ t ^ β Xᵢ` from polynomials on `𝔸^σ` to polynomials on `𝔸^σ × 𝔸¹`. For `β = 0` it is the
pullback to the product with a line. -/
noncomputable def axisBlowupSubst (β : ℕ) : MvPolynomial σ R →ₐ[R] MvPolynomial (Option σ) R :=
  aeval fun i ↦ X none ^ β * X (some i)

@[simp]
theorem axisBlowupSubst_X (β : ℕ) (i : σ) :
    axisBlowupSubst (R := R) β (X i) = X none ^ β * X (some i) :=
  aeval_X _ _

/-- Without blowups, the substitution is the pullback to the product with a line. -/
theorem axisBlowupSubst_zero : axisBlowupSubst (σ := σ) (R := R) 0 = rename some :=
  algHom_ext fun i ↦ by simp

/-- One more point blowup at the origin of the chart of `t` is the chart substitution
`TauCeti.coordinateBlowupSubst` with centre the origin and pivot `t`. -/
theorem coordinateBlowupSubst_axisBlowupSubst (β : ℕ) (p : MvPolynomial σ R) :
    coordinateBlowupSubst Set.univ none (axisBlowupSubst β p) = axisBlowupSubst (β + 1) p := by
  rw [← AlgHom.comp_apply]
  congr 1
  refine algHom_ext fun i ↦ ?_
  simp only [AlgHom.comp_apply, axisBlowupSubst_X, map_mul, map_pow,
    coordinateBlowupSubst_X_pivot,
    coordinateBlowupSubst_X_of_mem _ _ (Set.mem_univ (some i)) (Option.some_ne_none i)]
  ring

/-- The substitution sends the monomial `c Xᵞ` to `c t ^ (β |γ|) Xᵞ`. -/
theorem axisBlowupSubst_monomial (β : ℕ) (γ : σ →₀ ℕ) (c : R) :
    axisBlowupSubst β (monomial γ c) = monomial (γ.optionElim (β * γ.degree)) c := by
  rw [axisBlowupSubst, aeval_monomial, monomial_eq,
    Finsupp.prod_option_index _ _ (fun _ ↦ pow_zero _) fun _ _ _ ↦ pow_add _ _ _,
    Finsupp.optionElim_apply_none, Finsupp.some_optionElim, algebraMap_eq]
  simp only [mul_pow, Finsupp.prod_mul]
  rw [Finsupp.prod_pow_eq_pow_degree, ← pow_mul]

/-- The coefficient of `Xᵟ` in the pullback is the coefficient of `X ^ δ.some` in `p` when the
exponent of `t` is `β |δ.some|`, and zero otherwise. -/
theorem coeff_axisBlowupSubst (β : ℕ) (p : MvPolynomial σ R) (δ : Option σ →₀ ℕ) :
    (axisBlowupSubst β p).coeff δ = if δ none = β * δ.some.degree then p.coeff δ.some else 0 := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial γ c =>
    rw [axisBlowupSubst_monomial, coeff_monomial, coeff_monomial]
    by_cases h : δ = γ.optionElim (β * γ.degree)
    · subst h
      simp
    · have h' : ¬ (δ none = β * δ.some.degree ∧ δ.some = γ) := fun ⟨h₁, h₂⟩ ↦
        h (by rw [← h₂, ← h₁, Finsupp.optionElim_some])
      rw [ite_eq_right_iff.mpr fun h'' ↦ absurd h'' h]
      split_ifs with h₁ h₂
      exacts [absurd ⟨h₁, h₂⟩ h', rfl, rfl]
  | add p q hp hq =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, add_apply, hp, hq]
    split_ifs <;> simp

/-- The coefficient of `X ^ γ.optionElim (β |γ|)`, the image of `Xᵞ`, in the pullback of `p` is
the coefficient of `Xᵞ` in `p`. -/
@[simp]
theorem coeff_optionElim_axisBlowupSubst (β : ℕ) (p : MvPolynomial σ R) (γ : σ →₀ ℕ) :
    (axisBlowupSubst β p).coeff (γ.optionElim (β * γ.degree)) = p.coeff γ := by
  simp [coeff_axisBlowupSubst]

/-- The exponents in the support of the pullback are the `γ.optionElim (β |γ|)` for `γ` in the
support of `p`. -/
theorem mem_support_axisBlowupSubst_iff {β : ℕ} {p : MvPolynomial σ R} {δ : Option σ →₀ ℕ} :
    δ ∈ (axisBlowupSubst β p).support ↔ δ none = β * δ.some.degree ∧ δ.some ∈ p.support := by
  rw [mem_support_iff, coeff_axisBlowupSubst, mem_support_iff]
  split_ifs with h <;> simp [h]

/-- For a nonzero natural number `c`, every exponent in the support of `p` has degree at least
`n / c` exactly when `n ≤ c ord₀(p)`. -/
private theorem forall_mem_support_le_mul_degree_iff {c n : ℕ} (hc : c ≠ 0)
    (p : MvPolynomial σ R) :
    (∀ γ ∈ p.support, n ≤ c * γ.degree) ↔ (n : ℕ∞) ≤ c * p.orderAt 0 := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp [ENat.mul_top (by exact_mod_cast hc : (c : ℕ∞) ≠ 0)]
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (orderAt_eq_top_iff.not.mpr hp)
  obtain ⟨⟨γ₀, hγ₀, hdeg⟩, hmin⟩ := orderAt_eq_coe_iff.mp hm.symm
  rw [taylor_zero] at hγ₀ hmin
  rw [← hm, ← Nat.cast_mul, Nat.cast_le]
  refine ⟨fun h ↦ hdeg ▸ h γ₀ (mem_support_iff.mpr hγ₀), fun h γ hγ ↦ ?_⟩
  refine h.trans (Nat.mul_le_mul_left c (not_lt.mp fun hlt ↦ ?_))
  exact mem_support_iff.mp hγ (hmin γ hlt)

/-- After `β ≥ 1` point blowups, `t ^ n` divides the pullback of `p` exactly when
`n ≤ β ord₀(p)`: the exceptional hypersurface `t = 0` has multiplicity `β ord₀(p)`. -/
theorem X_pow_dvd_axisBlowupSubst_iff {β : ℕ} (hβ : β ≠ 0) {p : MvPolynomial σ R} {n : ℕ} :
    X none ^ n ∣ axisBlowupSubst β p ↔ (n : ℕ∞) ≤ β * p.orderAt 0 := by
  rw [X_pow_dvd_iff, ← forall_mem_support_le_mul_degree_iff hβ]
  refine ⟨fun h γ hγ ↦ ?_, fun h δ hδ ↦ ?_⟩
  · have hmem : γ.optionElim (β * γ.degree) ∈ (axisBlowupSubst β p).support := by
      simpa [mem_support_axisBlowupSubst_iff] using hγ
    simpa using h _ hmem
  · obtain ⟨hδ₁, hδ₂⟩ := mem_support_axisBlowupSubst_iff.mp hδ
    exact hδ₁ ▸ h _ hδ₂

/-- After `β` point blowups, the pullback of `p` has order `(β + 1) ord₀(p)` at the origin. -/
theorem orderAt_axisBlowupSubst (β : ℕ) (p : MvPolynomial σ R) :
    (axisBlowupSubst β p).orderAt 0 = (β + 1 : ℕ) * p.orderAt 0 := by
  refine ENat.eq_of_forall_natCast_le_iff fun n ↦ ?_
  rw [← forall_mem_support_le_mul_degree_iff (Nat.succ_ne_zero β), le_orderAt_iff, taylor_zero]
  refine ⟨fun h γ hγ ↦ not_lt.mp fun hlt ↦ ?_, fun h δ hδ ↦ ?_⟩
  · refine mem_support_iff.mp hγ ?_
    simpa using h (γ.optionElim (β * γ.degree))
      (by
        rw [Finsupp.degree_optionElim]
        exact_mod_cast (by linarith : β * γ.degree + γ.degree < n))
  · rw [coeff_axisBlowupSubst]
    split_ifs with hδ₁
    · by_contra hne
      have hdeg : δ.degree = (β + 1) * δ.some.degree := by
        conv_lhs => rw [← Finsupp.optionElim_some δ]
        rw [Finsupp.degree_optionElim, hδ₁]
        ring
      have := h _ (mem_support_iff.mpr hne)
      exact absurd hδ (not_lt.mpr (by exact_mod_cast hdeg ▸ this))
    · rfl

end Subst

section AxisTestSet

variable {ι : Type*}

/-- The set `S` of pairs `(β, α)` of a family `(f i, d i)` at a point `a`: the pairs with `β ≥ 1`
for which some sequence `g` of transforms satisfies

* `g 0` is the pullback of the family to the product with a line, with `(a, 0)` moved to the
  origin;
* for `k < β`, the origin lies in the cosupport of `g k`, and `g (k + 1)` is the controlled
  transform of `g k` in the chart of `t = X none` of the blowup of the origin;
* for `β ≤ k < β + α`, `g (k + 1)` is the controlled transform of `g k` under the blowup of the
  Cartier centre `t = 0`, which may be blown up because `t ^ d i` divides each member;
* the hypersurface `t = 0` lies in the cosupport of `g (β + α)`: `t ^ d i` divides each member. -/
def axisTestSet (f : ι → MvPolynomial σ R) (d : ι → ℕ) (a : σ → R) : Set (ℕ × ℕ) :=
  {q | 0 < q.1 ∧ ∃ g : ℕ → ι → MvPolynomial (Option σ) R,
    (∀ i, g 0 i = rename some (taylor a (f i))) ∧
    (∀ k < q.1, ∀ i, (d i : ℕ∞) ≤ (g k i).orderAt 0 ∧
      X none ^ d i * g (k + 1) i = coordinateBlowupSubst Set.univ none (g k i)) ∧
    (∀ k, q.1 ≤ k → k < q.1 + q.2 → ∀ i, X none ^ d i * g (k + 1) i = g k i) ∧
    ∀ i, X none ^ d i ∣ g (q.1 + q.2) i}

variable {f : ι → MvPolynomial σ R} {d : ι → ℕ} {a : σ → R} {β α : ℕ}

/-- Unfolding `TauCeti.axisTestSet`. -/
theorem mem_axisTestSet_def :
    (β, α) ∈ axisTestSet f d a ↔ 0 < β ∧ ∃ g : ℕ → ι → MvPolynomial (Option σ) R,
      (∀ i, g 0 i = rename some (taylor a (f i))) ∧
      (∀ k < β, ∀ i, (d i : ℕ∞) ≤ (g k i).orderAt 0 ∧
        X none ^ d i * g (k + 1) i = coordinateBlowupSubst Set.univ none (g k i)) ∧
      (∀ k, β ≤ k → k < β + α → ∀ i, X none ^ d i * g (k + 1) i = g k i) ∧
      ∀ i, X none ^ d i ∣ g (β + α) i :=
  Iff.rfl

/-- Along a sequence of transforms of `TauCeti.axisTestSet`, `t ^ (k d i) g k i` is the pullback
after `min k β` point blowups, for `k ≤ β + α`. -/
private theorem X_pow_mul_eq_axisBlowupSubst {g : ℕ → ι → MvPolynomial (Option σ) R}
    (h₀ : ∀ i, g 0 i = rename some (taylor a (f i)))
    (hpt : ∀ k < β, ∀ i, X none ^ d i * g (k + 1) i = coordinateBlowupSubst Set.univ none (g k i))
    (hcart : ∀ k, β ≤ k → k < β + α → ∀ i, X none ^ d i * g (k + 1) i = g k i) (i : ι) :
    ∀ k ≤ β + α, X none ^ (k * d i) * g k i = axisBlowupSubst (min k β) (taylor a (f i)) := by
  intro k hk
  induction k with
  | zero => simp [h₀, axisBlowupSubst_zero]
  | succ k ih =>
    have ih := ih (by omega)
    rw [add_mul, one_mul, pow_add, mul_assoc]
    rcases lt_or_ge k β with hkβ | hkβ
    · rw [hpt k hkβ i, ← coordinateBlowupSubst_X_pivot (R := R) Set.univ none, ← map_pow,
        ← map_mul, ih, min_eq_left hkβ.le, min_eq_left hkβ, coordinateBlowupSubst_axisBlowupSubst]
    · rw [hcart k hkβ (by omega) i, ih, min_eq_right hkβ, min_eq_right (by omega)]

/-- The admissibility of the point blowups: the origin lies in the cosupport of the quotient of
the pullback after `k` point blowups by `t ^ (k d)`, if `d ≤ ord₀(p)`. -/
private theorem natCast_le_orderAt_divMonomial {p : MvPolynomial σ R} {e k : ℕ}
    (he : (e : ℕ∞) ≤ p.orderAt 0) :
    (e : ℕ∞) ≤ (divMonomial (axisBlowupSubst k p) (Finsupp.single none (k * e))).orderAt 0 := by
  rw [le_orderAt_iff, taylor_zero]
  intro δ hδ
  rw [coeff_divMonomial]
  have hord : (((k + 1) * e : ℕ) : ℕ∞) ≤ (axisBlowupSubst k p).orderAt 0 := by
    rw [orderAt_axisBlowupSubst, Nat.cast_mul]
    exact mul_le_mul_right he _
  have := le_orderAt_iff.mp hord (Finsupp.single none (k * e) + δ)
  rw [taylor_zero] at this
  refine this ?_
  rw [map_add, Finsupp.degree_single]
  have hδ' : δ.degree < e := by exact_mod_cast hδ
  exact_mod_cast (show k * e + δ.degree < (k + 1) * e by rw [add_one_mul]; omega)

/-- The converse direction of `TauCeti.mem_axisTestSet_iff`: the transforms are the quotients of
the pullbacks by the powers of `t`. -/
private theorem mem_axisTestSet_of_forall_le (hβ : 0 < β)
    (h : ∀ i, (((β + α + 1) * d i : ℕ) : ℕ∞) ≤ β * (f i).orderAt a) :
    (β, α) ∈ axisTestSet f d a := by
  have hord (i : ι) : (taylor a (f i)).orderAt 0 = (f i).orderAt a := by
    rw [orderAt_taylor, zero_add]
  -- the marks are at most the orders, so that `a` lies in the cosupport
  have hde (i : ι) : (d i : ℕ∞) ≤ (f i).orderAt a := by
    rcases eq_or_ne ((f i).orderAt a) ⊤ with htop | htop
    · exact htop ▸ le_top
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp htop
    have hi := h i
    rw [← hm, ← Nat.cast_mul, Nat.cast_le] at hi
    rw [← hm, Nat.cast_le]
    exact Nat.le_of_mul_le_mul_left (le_trans (Nat.mul_le_mul_right _ (by omega)) hi) hβ
  have hdvd (i : ι) {k : ℕ} (hk : k ≤ β + α + 1) :
      X none ^ (k * d i) ∣ axisBlowupSubst (min k β) (taylor a (f i)) := by
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp
    rw [X_pow_dvd_axisBlowupSubst_iff (by omega), hord]
    rcases le_total k β with hkβ | hkβ
    · rw [min_eq_left hkβ, Nat.cast_mul]
      exact mul_le_mul_right (hde i) _
    · rw [min_eq_right hkβ]
      exact le_trans (by exact_mod_cast Nat.mul_le_mul_right _ hk) (h i)
  have hmul (i : ι) {k : ℕ} (hk : k ≤ β + α + 1) :
      X none ^ (k * d i) * divMonomial (axisBlowupSubst (min k β) (taylor a (f i)))
        (Finsupp.single none (k * d i)) = axisBlowupSubst (min k β) (taylor a (f i)) := by
    have hk' := divMonomial_add_modMonomial (axisBlowupSubst (min k β) (taylor a (f i)))
      (Finsupp.single none (k * d i))
    have hdvd' := hdvd i hk
    rw [X_pow_eq_monomial] at hdvd' ⊢
    rwa [monomial_one_dvd_iff_modMonomial_eq_zero.mp hdvd', add_zero] at hk'
  refine ⟨hβ, fun k i ↦ divMonomial (axisBlowupSubst (min k β) (taylor a (f i)))
      (Finsupp.single none (k * d i)), fun i ↦ ?_, fun k hk i ↦ ⟨?_, ?_⟩, fun k hk hk' i ↦ ?_,
      fun i ↦ ?_⟩
  · simp [axisBlowupSubst_zero, divMonomial_zero]
  · dsimp only at hk ⊢
    rw [min_eq_left hk.le]
    exact natCast_le_orderAt_divMonomial (by rw [hord]; exact hde i)
  · dsimp only at hk ⊢
    refine (isRegular_X_pow (n := none) (k * d i)).left ?_
    beta_reduce
    rw [← mul_assoc, ← pow_add, ← add_one_mul, hmul i (by omega),
      ← coordinateBlowupSubst_X_pivot (R := R) Set.univ none, ← map_pow, ← map_mul,
      hmul i (by omega), min_eq_left hk.le, min_eq_left hk, coordinateBlowupSubst_axisBlowupSubst]
  · dsimp only at hk hk' ⊢
    refine (isRegular_X_pow (n := none) (k * d i)).left ?_
    beta_reduce
    rw [← mul_assoc, ← pow_add, ← add_one_mul, hmul i (by omega), hmul i (by omega),
      min_eq_right hk, min_eq_right (by omega)]
  · obtain ⟨c, hc⟩ := hdvd i (k := β + α + 1) le_rfl
    rw [min_eq_right (by omega)] at hc
    refine ⟨c, (isRegular_X_pow (n := none) ((β + α) * d i)).left ?_⟩
    beta_reduce
    rw [hmul i (by omega), min_eq_right (by omega), hc, ← mul_assoc, ← pow_add, ← add_one_mul]

/-- **The pairs of `S`.** A pair `(β, α)` lies in `S` exactly when `β ≥ 1` and
`(β + α + 1) d i ≤ β ord_a (f i)` for every `i`. -/
theorem mem_axisTestSet_iff :
    (β, α) ∈ axisTestSet f d a ↔
      0 < β ∧ ∀ i, (((β + α + 1) * d i : ℕ) : ℕ∞) ≤ β * (f i).orderAt a := by
  refine ⟨fun ⟨hβ, g, h₀, hpt, hcart, hfin⟩ ↦ ⟨hβ, fun i ↦ ?_⟩,
    fun ⟨hβ, h⟩ ↦ mem_axisTestSet_of_forall_le hβ h⟩
  have heq := X_pow_mul_eq_axisBlowupSubst h₀ (fun k hk i ↦ (hpt k hk i).2) hcart i
    (β + α) le_rfl
  rw [min_eq_right (by omega)] at heq
  rw [← zero_add a, ← orderAt_taylor, ← X_pow_dvd_axisBlowupSubst_iff hβ.ne', ← heq, add_mul,
    one_mul, pow_add]
  exact mul_dvd_mul_left _ (hfin i)

end AxisTestSet

section NormalizedOrder

variable {ι k : Type*} [Field k] {f : ι → MvPolynomial σ k} {d : ι → ℕ} {a : σ → k} {β α : ℕ}

/-- **The pairs of `S` through the normalized order.** Over a field, a pair `(β, α)` lies in `S`
exactly when `β ≥ 1` and `β + α + 1 ≤ β μ`, that is `β (μ - 1) - α ≥ 1`, for the normalized order
`μ` of the family at the rational point `a`. -/
theorem mem_axisTestSet_iff_normalizedOrder :
    (β, α) ∈ axisTestSet f d a ↔ 0 < β ∧
      ((β + α + 1 : ℕ) : ℝ≥0∞) ≤ β * normalizedOrder f (fun i ↦ (d i : ℚ≥0)) (pointToPoint a) := by
  rw [mem_axisTestSet_iff]
  refine and_congr_right fun hβ ↦ ?_
  have hβ0 : (β : ℝ≥0∞) ≠ 0 := by exact_mod_cast hβ.ne'
  rw [mul_comm, ← ENNReal.div_le_iff_le_mul (Or.inl hβ0) (Or.inl (natCast_ne_top β)),
    le_normalizedOrder_iff]
  refine forall_congr' fun i ↦ ?_
  simp only [orderAt_span_singleton_pointToPoint, ne_eq, Nat.cast_eq_zero]
  rcases eq_or_ne (d i) 0 with hd | hd
  · simp [hd]
  simp only [hd, not_false_eq_true, forall_const, NNRat.cast_natCast, ENNReal.coe_natCast]
  rw [div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv,
    ENNReal.div_le_iff_le_mul (Or.inl hβ0) (Or.inl (natCast_ne_top β)), mul_comm _ (β : ℝ≥0∞),
    ← ENat.toENNReal_coe, ← ENat.toENNReal_coe, ← ENat.toENNReal_coe,
    ← ENat.toENNReal_mul, ← ENat.toENNReal_mul, ENat.toENNReal_le, Nat.cast_mul]

/-- The pairs of `S` are the `(β, α)` with `β ≥ 1` and `(α + 1) / β ≤ μ - 1`. -/
private theorem mem_axisTestSet_iff_div_le :
    (β, α) ∈ axisTestSet f d a ↔ 0 < β ∧
      ((α : ℝ≥0∞) + 1) / β ≤ normalizedOrder f (fun i ↦ (d i : ℚ≥0)) (pointToPoint a) - 1 := by
  rw [mem_axisTestSet_iff_normalizedOrder]
  refine and_congr_right fun hβ ↦ ?_
  set μ := normalizedOrder f (fun i ↦ (d i : ℚ≥0)) (pointToPoint a)
  have hβ0 : (β : ℝ≥0∞) ≠ 0 := by exact_mod_cast hβ.ne'
  rw [ENNReal.div_le_iff_le_mul (Or.inl hβ0) (Or.inl (natCast_ne_top β)),
    ENNReal.sub_mul fun _ _ ↦ natCast_ne_top β, one_mul, mul_comm μ]
  push_cast
  constructor
  · intro h
    exact ENNReal.le_sub_of_add_le_left (natCast_ne_top β) ((le_of_eq (by ring)).trans h)
  · intro h
    have hlt : (β : ℝ≥0∞) < β * μ :=
      tsub_pos_iff_lt.mp ((by positivity : (0 : ℝ≥0∞) < α + 1).trans_le h)
    rw [ENNReal.le_sub_iff_add_le_left (natCast_ne_top β) hlt.le] at h
    calc (β : ℝ≥0∞) + α + 1 = β + (α + 1) := by ring
      _ ≤ β * μ := h

/-- **`S` is empty exactly when `μ ≤ 1`.** At a point of the cosupport, where `1 ≤ μ`, this says
that `S` is empty exactly when `μ = 1`. -/
theorem axisTestSet_eq_empty_iff :
    axisTestSet f d a = ∅ ↔ normalizedOrder f (fun i ↦ (d i : ℚ≥0)) (pointToPoint a) ≤ 1 := by
  set μ := normalizedOrder f (fun i ↦ (d i : ℚ≥0)) (pointToPoint a)
  rw [Set.eq_empty_iff_forall_notMem]
  refine ⟨fun h ↦ not_lt.mp fun hμ ↦ ?_, fun hμ q hq ↦ ?_⟩
  · -- choose `β` with `1 ≤ β (μ - 1)` and take `α = 0`
    obtain ⟨β, hβ, hlt⟩ := ENNReal.exists_nat_pos_mul_gt (tsub_pos_of_lt hμ).ne' one_ne_top
    refine h (β, 0) (mem_axisTestSet_iff_div_le.mpr ⟨hβ, ?_⟩)
    rw [ENNReal.div_le_iff_le_mul (Or.inl (by exact_mod_cast hβ.ne'))
      (Or.inl (natCast_ne_top β)), mul_comm]
    simpa using hlt.le
  · obtain ⟨hβ, hle⟩ := mem_axisTestSet_iff_div_le.mp (show (q.1, q.2) ∈ _ from hq)
    rw [tsub_eq_zero_of_le hμ, ENNReal.div_le_iff_le_mul (Or.inl (by exact_mod_cast hβ.ne'))
      (Or.inl (natCast_ne_top _)), zero_mul] at hle
    simp at hle

/-- **The supremum over `S`.** Over a field, the supremum of `(α + 1) / β` over the pairs of `S`
is `μ - 1`. -/
theorem iSup_axisTestSet_eq_normalizedOrder_sub_one :
    ⨆ q ∈ axisTestSet f d a, ((q.2 : ℝ≥0∞) + 1) / q.1 =
      normalizedOrder f (fun i ↦ (d i : ℚ≥0)) (pointToPoint a) - 1 := by
  refine le_antisymm (iSup₂_le fun q hq ↦ ?_) (le_of_forall_lt fun y hy ↦ ?_)
  · exact (mem_axisTestSet_iff_div_le.mp (show (q.1, q.2) ∈ _ from hq)).2
  -- a positive rational `(n + 1) / m` strictly between `y` and `μ - 1` gives `(m, n) ∈ S`
  obtain ⟨r, hr0, hyr, hrμ⟩ := ENNReal.lt_iff_exists_rat_btwn.mp hy
  rw [ENNReal.ofNNReal_toNNReal] at hyr hrμ
  have hr : 0 < r := hr0.lt_of_ne fun h ↦ by simp [← h] at hyr
  obtain ⟨n, hn⟩ : ∃ n : ℕ, r.num = n + 1 :=
    ⟨r.num.toNat - 1, by have := Rat.num_pos.mpr hr; omega⟩
  have key : ENNReal.ofReal r = ((n : ℝ≥0∞) + 1) / r.den := by
    have hr' : (r : ℝ) = ((n : ℝ) + 1) / r.den := by
      rw [Rat.cast_def, hn]
      push_cast
      ring
    rw [hr', ENNReal.ofReal_div_of_pos (by exact_mod_cast r.den_pos),
      ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one,
      ENNReal.ofReal_natCast]
  rw [key] at hyr hrμ
  exact hyr.trans_le (le_iSup₂_of_le (r.den, n)
    (mem_axisTestSet_iff_div_le.mpr ⟨r.den_pos, hrμ.le⟩) le_rfl)

/-- **Recovering the normalized order from `S`.** At a point of the cosupport, where `1 ≤ μ`,
`μ = 1 + sup_{(β, α) ∈ S} (α + 1) / β`. -/
theorem normalizedOrder_eq_one_add_iSup_axisTestSet
    (h : 1 ≤ normalizedOrder f (fun i ↦ (d i : ℚ≥0)) (pointToPoint a)) :
    normalizedOrder f (fun i ↦ (d i : ℚ≥0)) (pointToPoint a) =
      1 + ⨆ q ∈ axisTestSet f d a, ((q.2 : ℝ≥0∞) + 1) / q.1 := by
  rw [iSup_axisTestSet_eq_normalizedOrder_sub_one, add_tsub_cancel_of_le h]

end NormalizedOrder

end TauCeti
