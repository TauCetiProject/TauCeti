/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.NovikovSeries.ExpLog

/-!
# Averaging over a finite group of classes in a Novikov ring

Let `G` be a finite abelian group and consider the Novikov ring `Nov(K, G × ℤ, N)` with
`N (c, n) = n`: its exponents are pairs of a class `c ∈ G` and a period `n ∈ ℤ`. Multiplying by
`∑_{c ∈ G} k e^(c, 0)` replaces each coefficient by `k` times the sum of the coefficients in the
same period (`TauCeti.NovikovSeries.coeff_finsum_single_mul`). For `k = |G|⁻¹` over a `ℚ`-algebra
this is the averaging idempotent `P = |G|⁻¹ ∑_{c ∈ G} e^(c, 0)`
(`TauCeti.NovikovSeries.finsum_single_mul_self`), and for a power series `f` without constant term,
evaluated at `t = e^(0, 1)`, `exp (P f) = 1 + P (exp f - 1)`
(`TauCeti.NovikovSeries.exp_finsum_single_mul_ofPowerSeries`).

## Main results

* `TauCeti.NovikovSeries.coeff_finsum_single_mul`: the coefficients of a product with
  `∑_{c ∈ G} k e^(c, 0)`.
* `TauCeti.NovikovSeries.finsum_coeff_ofPowerSeries`: the coefficients of a power series at
  `t = e^(0, 1)`, summed over the classes, are its coefficients.
* `TauCeti.NovikovSeries.finsum_single_mul_self`: the square of `∑_{c ∈ G} k e^(c, 0)`.
* `TauCeti.NovikovSeries.exp_finsum_single_mul_ofPowerSeries`: the exponential of an averaged
  power series.
-/

public section

noncomputable section

open scoped PowerSeries

namespace TauCeti.NovikovSeries

variable {G : Type*} [AddCommGroup G] {K : Type*} [CommRing K]

/-- Multiplying by `∑_{c ∈ G} k e^(c, 0)` replaces the coefficient at `(c, n)` by `k` times the
sum of the coefficients at `(c', n)`, `c' ∈ G`. -/
theorem coeff_finsum_single_mul [Finite G] (k : K)
    (a : NovikovSeries K (G × ℤ) ((Int.castAddHom ℝ).comp (AddMonoidHom.snd G ℤ))) (c : G)
    (n : ℤ) :
    ((∑ᶠ c' : G, single (c', (0 : ℤ)) k) * a).coeff (c, n) = k * ∑ᶠ c' : G, a.coeff (c', n) := by
  have := Fintype.ofFinite G
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.sum_mul, coeff_sum,
    Finset.mul_sum, ← (Equiv.subLeft c).sum_comp]
  refine Finset.sum_congr rfl fun c' _ ↦ ?_
  rw [coeff_single_mul, Equiv.subLeft_apply, Prod.neg_mk, Prod.mk_add_mk, neg_zero, zero_add,
    neg_add_eq_sub, sub_sub_cancel]

/-- The coefficients of the image of a power series at `t = e^(0, 1)`, summed over the classes
`c' ∈ G`, are its coefficients. -/
theorem finsum_coeff_ofPowerSeries (f : K⟦X⟧) (n : ℕ) :
    ∑ᶠ c' : G, (ofPowerSeries (N := (Int.castAddHom ℝ).comp (AddMonoidHom.snd G ℤ))
      ((0 : G), (1 : ℤ)) (by simp) f).coeff (c', (n : ℤ)) = PowerSeries.coeff n f := by
  refine (finsum_eq_single _ 0 fun c' hc' ↦ coeff_ofPowerSeries_of_forall_nsmul_ne _
    (fun m (hm : m • ((0 : G), (1 : ℤ)) = (c', (n : ℤ))) ↦ hc' ?_) f).trans ?_
  · have := congrArg Prod.fst hm
    simp only [Prod.smul_fst, smul_zero] at this
    exact this.symm
  convert coeff_ofPowerSeries_nsmul (N := (Int.castAddHom ℝ).comp (AddMonoidHom.snd G ℤ))
    (γ := ((0 : G), (1 : ℤ))) (by simp) f n using 2
  simp

/-- The square of `∑_{c ∈ G} k e^(c, 0)` is `∑_{c ∈ G} |G| k² e^(c, 0)`. -/
theorem finsum_single_mul_self [Finite G] (k : K) :
    (∑ᶠ c : G, single (c, (0 : ℤ)) k :
        NovikovSeries K (G × ℤ) ((Int.castAddHom ℝ).comp (AddMonoidHom.snd G ℤ))) *
      ∑ᶠ c : G, single (c, (0 : ℤ)) k = ∑ᶠ c : G, single (c, (0 : ℤ)) (Nat.card G • (k * k)) := by
  have := Fintype.ofFinite G
  simp only [finsum_eq_sum_of_fintype, Finset.sum_mul_sum, single_mul_single, Prod.mk_add_mk,
    add_zero, Nat.card_eq_fintype_card]
  -- Each translate `∑_c e^(c + c', 0)` of the averaging element is the averaging element.
  have h (c' : G) : ∑ c : G, (single (c + c', (0 : ℤ)) (k * k) :
      NovikovSeries K (G × ℤ) ((Int.castAddHom ℝ).comp (AddMonoidHom.snd G ℤ))) =
      ∑ c : G, single (c, 0) (k * k) :=
    Fintype.sum_equiv (Equiv.addRight c') _ _ fun _ ↦ rfl
  rw [Finset.sum_comm]
  simp only [h, Finset.sum_const, Finset.card_univ, Finset.smul_sum, smul_single]

/-- **The exponential of an averaged power series.** For `P = ∑_{c ∈ G} |G|⁻¹ e^(c, 0)` and a power
series `f` without constant term, `exp (P f(e^(0, 1))) = 1 + P (exp f (e^(0, 1)) - 1)`: `P` is an
idempotent of the nonnegative subring and `f(e^(0, 1))` lies in its positive ideal. -/
theorem exp_finsum_single_mul_ofPowerSeries [Finite G] [Algebra ℚ K] {f : K⟦X⟧}
    (hf : PowerSeries.constantCoeff f = 0) :
    NormedSpace.exp ((∑ᶠ c : G, single (c, (0 : ℤ)) (algebraMap ℚ K (Nat.card G : ℚ)⁻¹)) *
      ofPowerSeries (N := (Int.castAddHom ℝ).comp (AddMonoidHom.snd G ℤ))
        ((0 : G), (1 : ℤ)) (by simp) f) =
      1 + (∑ᶠ c : G, single (c, (0 : ℤ)) (algebraMap ℚ K (Nat.card G : ℚ)⁻¹)) *
        (ofPowerSeries ((0 : G), (1 : ℤ)) (by simp) ((PowerSeries.exp K).subst f) - 1) := by
  have := Fintype.ofFinite G
  have hG : (Nat.card G : ℚ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  -- The averaging element is an idempotent of the nonnegative subring.
  have hP : (∑ᶠ c : G, single (c, (0 : ℤ)) (algebraMap ℚ K (Nat.card G : ℚ)⁻¹) :
      NovikovSeries K (G × ℤ) ((Int.castAddHom ℝ).comp (AddMonoidHom.snd G ℤ))) *
      ∑ᶠ c : G, single (c, (0 : ℤ)) (algebraMap ℚ K (Nat.card G : ℚ)⁻¹) =
      ∑ᶠ c : G, single (c, (0 : ℤ)) (algebraMap ℚ K (Nat.card G : ℚ)⁻¹) := by
    rw [finsum_single_mul_self]
    refine finsum_congr fun c ↦ congrArg _ ?_
    rw [nsmul_eq_mul, ← map_natCast (algebraMap ℚ K), ← _root_.map_mul, ← _root_.map_mul]
    congr 1
    field_simp
  have hPmem : (∑ᶠ c : G, single (c, (0 : ℤ)) (algebraMap ℚ K (Nat.card G : ℚ)⁻¹) :
      NovikovSeries K (G × ℤ) ((Int.castAddHom ℝ).comp (AddMonoidHom.snd G ℤ))) ∈
      nonnegSubring K _ := by
    rw [finsum_eq_sum_of_fintype]
    exact Subring.sum_mem _ fun c _ ↦ single_mem_nonnegSubring (by simp) _
  -- The image of `f` lies in the positive ideal, since `f` has no constant term.
  have hLmem := ofPowerSeries_mem_nonnegSubring
    (N := (Int.castAddHom ℝ).comp (AddMonoidHom.snd G ℤ)) (γ := ((0 : G), (1 : ℤ))) (by simp) f
  have hLpos : (⟨_, hLmem⟩ : nonnegSubring K _) ∈ posIdeal K _ := mem_posIdeal.2 fun h hh ↦
    mem_periodFiltration.1 (ofPowerSeries_mem_periodFiltration
      (N := (Int.castAddHom ℝ).comp (AddMonoidHom.snd G ℤ)) (γ := ((0 : G), (1 : ℤ))) (by simp)
      (n := 1) (by simpa using PowerSeries.X_dvd_iff.2 hf)) h (hh.trans_lt (by simp))
  have h := congrArg Subtype.val ((isTopologicallyNilpotent_of_mem_posIdeal' hLpos)
    |>.exp_mul_of_isIdempotentElem (e := ⟨_, hPmem⟩) (Subtype.ext hP))
  rw [ofPowerSeries_subst_exp _ hf]
  simpa only [Subring.coe_mul, coe_exp_nonnegSubring, Subring.coe_add, AddSubgroupClass.coe_sub,
    Subring.coe_one] using h

end TauCeti.NovikovSeries
