/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LaurentSeries
public import TauCeti.Algebra.CharP.Frobenius.Fixed
public import TauCeti.RingTheory.Robba.PuncturedDisc.CoeffFrobenius
import TauCeti.Algebra.Order.Ring.IsPowMul
import TauCeti.RingTheory.LaurentSeries.Multiplication

/-!
# The fixed ring of the coefficient Frobenius

Let `R` be a complete ultrametric normed ring of characteristic exponent `p` whose norm is
power-multiplicative, and let `p ^ n > 1`. A bilateral series on the punctured open unit disc over
`R` is fixed by the coefficient Frobenius `∑ aᵢ tⁱ ↦ ∑ aᵢ ^ p ^ n tⁱ` exactly when `aᵢ ^ p ^ n = aᵢ`
for all `i`. Such an `aᵢ` has norm zero or one, so convergence near `t = 0` leaves finitely many
terms of negative degree. Hence the fixed ring is the ring of formal Laurent series over the subring
`{a | a ^ p ^ n = a}` of `R`.

For a perfectoid affinoid algebra `(R, R⁺)` over the field `𝔽_q` with `q = p ^ n` elements, this
computes the global sections of the structure sheaf of the relative Fargues–Fontaine curve over
`Spa (R, R⁺)` for the local field `𝔽_q((t))`.

## Main definitions

* `TauCeti.PuncturedDiscRing.laurentSeriesEquivFixedRing`: the ring isomorphism from the formal
  Laurent series over `TauCeti.frobeniusFixedSubring R p n`, the subring `{a | a ^ p ^ n = a}`, to
  the fixed ring.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021), Proposition II.2.5.
-/

public section

open Filter Topology

namespace TauCeti.PuncturedDiscRing

open OpenAnnulusRing

variable {R : Type*} [NormedCommRing R] {p : ℕ} [ExpChar R p] {n : ℕ}

/-- For a power-multiplicative norm and `p ^ n > 1`, a formal Laurent series whose coefficients are
fixed by the `p ^ n`-th power map converges on the punctured open unit disc. -/
private theorem coeff_mem_annularCoeff (hR : IsPowMul (‖·‖ : R → ℝ)) (hq : 1 < p ^ n)
    (f : LaurentSeries (frobeniusFixedSubring R p n)) :
    (fun i ↦ (f.coeff i : R)) ∈ annularCoeff R 0 := by
  -- The coefficients have norm at most one.
  refine mem_annularCoeff.2 fun ρ h₀ _ h₁ ↦ laurentConvergesAt_of_tendsto_atBot (C := 1)
    (by rwa [abs_of_pos h₀]) ?_ (.of_forall fun i ↦
      hR.apply_le_one_of_pow_eq_self hq (mem_frobeniusFixedSubring.1 (f.coeff i).property))
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_lt_atBot f.order] with i hi
  simp [HahnSeries.coeff_eq_zero_of_lt_order hi]

variable [IsUltrametricDist R] [CompleteSpace R]

/-- If `p ^ n > 1`, a series fixed by the coefficient Frobenius has finitely many terms of negative
degree. -/
private theorem bddBelow_support_of_mem_fixedRing (hq : 1 < p ^ n)
    {f : PuncturedDiscRing R} (hf : f ∈ fixedRing R p n) :
    BddBelow (Function.support (f : ℤ → R)) := by
  -- Nonzero coefficients have norm at least one, while all coefficients tend to zero at `-∞`.
  obtain ⟨N, hN⟩ := eventually_atBot.1 (f.tendsto_coeff_atBot.norm.eventually
    (gt_mem_nhds (by simp : ‖(0 : R)‖ < 1)))
  refine ⟨N, fun i hi ↦ le_of_not_ge fun hiN ↦ hi ?_⟩
  by_contra h
  have h1 := norm_pow_le' ((f : ℤ → R) i) (zero_lt_one.trans hq)
  rw [mem_fixedRing_iff.1 hf i] at h1
  exact (pow_lt_self_of_lt_one₀ (norm_pos_iff.2 h) (hN i hiN) hq).not_ge h1

variable (R p n) in
/-- **The fixed ring is a ring of formal Laurent series.** If the norm of `R` is
power-multiplicative and `p ^ n > 1`, then a formal Laurent series with coefficients in
`{a : R | a ^ p ^ n = a}` converges on the punctured open unit disc, and these are the series fixed
by the coefficient Frobenius. -/
noncomputable def laurentSeriesEquivFixedRing (hR : IsPowMul (‖·‖ : R → ℝ)) (hq : 1 < p ^ n) :
    LaurentSeries (frobeniusFixedSubring R p n) ≃+* fixedRing R p n where
  toFun f := ⟨ofCoeffs _ (coeff_mem_annularCoeff hR hq f), mem_fixedRing_iff.2 fun i ↦ by
    rw [coe_ofCoeffs]
    exact mem_frobeniusFixedSubring.1 (f.coeff i).property⟩
  invFun f := HahnSeries.ofSuppBddBelow
    (fun i ↦ ⟨(f : ℤ → R) i, mem_frobeniusFixedSubring.2 (mem_fixedRing_iff.1 f.property i)⟩) <| by
      refine (bddBelow_support_of_mem_fixedRing hq f.property).mono ?_
      intro i hi h
      exact hi (Subtype.ext h)
  left_inv f := by
    ext i
    simp
  right_inv f := Subtype.ext <| ext fun i ↦ by simp
  map_add' f g := Subtype.ext <| ext fun i ↦ by simp
  map_mul' f g := Subtype.ext <| ext fun i ↦ by
    refine HasSum.unique ?_ (hasSum_coeff_mul _ _ i)
    simpa [Function.comp_def, mul_comm] using
      (LaurentSeries.hasSum_coeff_mul g f i).map (frobeniusFixedSubring R p n).subtype
        continuous_subtypeVal

@[simp]
theorem coe_laurentSeriesEquivFixedRing_apply (hR : IsPowMul (‖·‖ : R → ℝ)) (hq : 1 < p ^ n)
    (f : LaurentSeries (frobeniusFixedSubring R p n)) (i : ℤ) :
    (laurentSeriesEquivFixedRing R p n hR hq f : ℤ → R) i = f.coeff i := by
  simp [laurentSeriesEquivFixedRing]

@[simp]
theorem coe_coeff_laurentSeriesEquivFixedRing_symm_apply (hR : IsPowMul (‖·‖ : R → ℝ))
    (hq : 1 < p ^ n) (f : fixedRing R p n) (i : ℤ) :
    (((laurentSeriesEquivFixedRing R p n hR hq).symm f).coeff i : R) = (f : ℤ → R) i := by
  rw [← coe_laurentSeriesEquivFixedRing_apply hR hq, RingEquiv.apply_symm_apply]

end TauCeti.PuncturedDiscRing
