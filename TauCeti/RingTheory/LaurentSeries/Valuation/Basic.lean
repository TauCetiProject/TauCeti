/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Int.TypeTags
public import Mathlib.Algebra.Ring.Action.End
public import Mathlib.RingTheory.HahnSeries.Valuation
public import Mathlib.RingTheory.LaurentSeries
public import TauCeti.RingTheory.LaurentSeries.Ramified
public import TauCeti.RingTheory.LaurentSeries.Rescale
import TauCeti.RingTheory.LaurentSeries.Convergence

/-!
# The real order valuation on Laurent series

For a domain `R`, the order of vanishing `ord = HahnSeries.orderTop` on `R⸨X⸩`, with
`ord(0) = ⊤` and `ord(X) = 1`, becomes a real additive valuation `LaurentSeries.realAddVal R`
after the inclusion `ℤ → ℝ`. Real values are what the general Newton-polygon API expects of
coefficient heights, so this lets it apply to polynomials over `R⸨X⸩`.

## Main definitions

* `LaurentSeries.realAddVal R`: the real additive valuation `ord` on `R⸨X⸩`.
* `LaurentSeries.embReal R`: `R⸨X⸩` read in the Hahn series with real exponents.

## Main results

* `LaurentSeries.realAddVal_apply`: `realAddVal R f` is `f.orderTop` cast to the reals.
* `LaurentSeries.realAddVal_eq_top_iff`: only zero has infinite valuation.
* `LaurentSeries.realAddVal_le_of_coeff_ne_zero`: a nonzero coefficient at `k` bounds the
  valuation by `k`.
* `LaurentSeries.realAddVal_expand`: the ramification `X ↦ X ^ d` multiplies the valuation by
  `d`.
* `LaurentSeries.realAddVal_complete`: sequential completeness of `k⸨X⸩` with respect to
  `realAddVal k`.
* `LaurentSeries.realAddVal_zpowers_rescale_smul`: rescaling by a unit preserves `realAddVal k`.

The valuation can also be read in the Hahn series with real exponents, through the embedding
`LaurentSeries.embReal R`, which is `HahnSeries.embDomainRingHom` along `ℤ → ℝ`:
`realAddVal R f` is the order of the image of `f` (`LaurentSeries.realAddVal_eq_orderTop_embReal`),
and it is at least `s` exactly when every real exponent of that image is
(`LaurentSeries.le_realAddVal_iff_forall_mem_support`). `LaurentSeries.coeff_embReal_intCast`
reads its coefficients at integers, and `LaurentSeries.coeff_embReal_of_notMem_range` says they
vanish elsewhere.
-/

public section

open HahnSeries
open scoped LaurentSeries

namespace LaurentSeries

section embReal

variable (R : Type*) [NonAssocSemiring R]

/-- A Laurent series read in the Hahn series with real exponents: the embedding
`HahnSeries.embDomainRingHom` along the inclusion `ℤ → ℝ`. -/
noncomputable def embReal : R⸨X⸩ →+* HahnSeries ℝ R :=
  embDomainRingHom (Int.castAddHom ℝ) Int.cast_injective (fun _ _ => Int.cast_le)

variable {R}

/-- `embReal R` is `HahnSeries.embDomain` along `ℤ → ℝ`, as an order embedding. -/
theorem embReal_apply (f : R⸨X⸩) :
    embReal R f = embDomain ⟨⟨Int.castAddHom ℝ, Int.cast_injective⟩, Int.cast_le⟩ f :=
  -- The ring homomorphism `HahnSeries.embDomainRingHom` has this `embDomain` as its underlying
  -- function.
  embDomainRingHom_apply _ _ _ f

/-- Read in the Hahn series with real exponents, a Laurent series has its coefficients at the
integers. -/
@[simp]
theorem coeff_embReal_intCast (f : R⸨X⸩) (k : ℤ) : (embReal R f).coeff (k : ℝ) = f.coeff k := by
  rw [embReal_apply]
  -- The order embedding `ℤ ↪o ℝ` above sends `k` to `(k : ℝ)` by definition.
  exact embDomain_coeff (a := k)

/-- Read in the Hahn series with real exponents, a Laurent series has zero coefficients away from
the integers. -/
theorem coeff_embReal_of_notMem_range {f : R⸨X⸩} {r : ℝ} (hr : r ∉ Set.range ((↑) : ℤ → ℝ)) :
    (embReal R f).coeff r = 0 := by
  rw [embReal_apply]
  -- The order embedding `ℤ ↪o ℝ` above coerces to `Int.cast` by definition.
  exact embDomain_of_notMem_range hr

end embReal

variable (R : Type*) [Ring R] [IsDomain R]

/-- The order of vanishing `ord = orderTop` on `R⸨X⸩` as a real additive valuation: a nonzero
Laurent series of order `n` has valuation `n`, and zero has valuation `⊤`. -/
noncomputable def realAddVal : AddValuation R⸨X⸩ (WithTop ℝ) :=
  (HahnSeries.addVal ℤ R).map
    { (Int.castAddHom ℝ).withTopMap with
      monotone' := WithTop.monotone_map_iff.mpr fun _ _ h => Int.cast_le.mpr h }
    rfl

variable {R}

/-- The real valuation of a Laurent series is its order, cast to the reals. -/
@[simp]
theorem realAddVal_apply (f : R⸨X⸩) :
    realAddVal R f = f.orderTop.map ((↑) : ℤ → ℝ) := by
  rw [← HahnSeries.addVal_apply (Γ := ℤ)]
  -- By construction, `realAddVal R` is `HahnSeries.addVal ℤ R` followed by `WithTop.map`.
  rfl

/-- The real valuation of a nonzero Laurent series is its order. -/
theorem realAddVal_of_ne_zero {f : R⸨X⸩} (hf : f ≠ 0) :
    realAddVal R f = ((f.order : ℝ) : WithTop ℝ) := by
  rw [realAddVal_apply, ← order_eq_orderTop_of_ne_zero hf, WithTop.map_coe]

/-- Only the zero Laurent series has infinite valuation. -/
theorem realAddVal_eq_top_iff {f : R⸨X⸩} : realAddVal R f = ⊤ ↔ f = 0 := by
  simp

/-- The monomial `r Xⁿ`, for `r ≠ 0`, has valuation `n`; in particular `X` has valuation one. -/
theorem realAddVal_single (n : ℤ) {r : R} (hr : r ≠ 0) :
    realAddVal R (single n r) = ((n : ℝ) : WithTop ℝ) := by
  rw [realAddVal_apply, orderTop_single hr, WithTop.map_coe]

/-- A Laurent series with a nonzero coefficient at `k` has valuation at most `k`. -/
theorem realAddVal_le_of_coeff_ne_zero {f : R⸨X⸩} {k : ℤ} (hk : f.coeff k ≠ 0) :
    realAddVal R f ≤ ((k : ℝ) : WithTop ℝ) := by
  rw [realAddVal_of_ne_zero (ne_zero_of_coeff_ne_zero hk), WithTop.coe_le_coe, Int.cast_le]
  exact order_le_of_coeff_ne_zero hk

/-- The real valuation of a Laurent series is the order of the series read in the Hahn series with
real exponents. -/
theorem realAddVal_eq_orderTop_embReal (f : R⸨X⸩) : realAddVal R f = (embReal R f).orderTop := by
  rw [realAddVal_apply, embReal_apply, orderTop_embDomain]
  -- The order embedding `ℤ ↪o ℝ` above coerces to `Int.cast` by definition.
  rfl

/-- A Laurent series whose reading in the Hahn series with real exponents has a nonzero coefficient
at `r` has valuation at most `r`. -/
theorem realAddVal_le_of_coeff_embReal_ne_zero {f : R⸨X⸩} {r : ℝ}
    (hr : (embReal R f).coeff r ≠ 0) : realAddVal R f ≤ (r : WithTop ℝ) := by
  rw [realAddVal_eq_orderTop_embReal]
  exact orderTop_le_of_coeff_ne_zero hr

/-- The real valuation of a Laurent series is at least `s` exactly when every exponent of the
series, read in the Hahn series with real exponents, is at least `s`. -/
theorem le_realAddVal_iff_forall_mem_support {f : R⸨X⸩} {s : ℝ} :
    (s : WithTop ℝ) ≤ realAddVal R f ↔
      ∀ r ∈ (embReal R f).support, s ≤ r := by
  refine ⟨fun h r hr => WithTop.coe_le_coe.mp
    (h.trans (realAddVal_le_of_coeff_embReal_ne_zero hr)), fun h => ?_⟩
  rw [realAddVal_eq_orderTop_embReal, le_orderTop_iff_forall]
  exact fun r hr => by_contra fun hne => (WithTop.coe_lt_coe.mp hr).not_ge (h r hne)

/-- The ramification `X ↦ X ^ d` multiplies the valuation by `d`. -/
theorem realAddVal_expand {R : Type*} [CommRing R] [IsDomain R] (d : ℕ+) (f : R⸨X⸩) :
    realAddVal R (expand R d f) = (realAddVal R f).map ((d : ℝ) * ·) := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  rw [realAddVal_of_ne_zero hf, realAddVal_of_ne_zero
    ((map_ne_zero_iff _ (expand_injective d)).mpr hf), order_expand, WithTop.map_coe]
  norm_cast

/-- Formal Laurent series over a field are sequentially complete with respect to
`LaurentSeries.realAddVal`. -/
theorem realAddVal_complete {k : Type*} [Field k] (u : ℕ → k⸨X⸩)
    (hu : ∀ M : ℝ, ∃ N : ℕ, ∀ n ≥ N, (M : WithTop ℝ) ≤ realAddVal k (u (n + 1) - u n)) :
    ∃ x : k⸨X⸩, ∀ M : ℝ, ∃ N : ℕ, ∀ n ≥ N, (M : WithTop ℝ) ≤ realAddVal k (x - u n) := by
  have hord (D : ℤ) : ∃ N : ℕ, ∀ n ≥ N, (D : WithTop ℤ) ≤ (u (n + 1) - u n).orderTop := by
    obtain ⟨N, hN⟩ := hu (D : ℝ); refine ⟨N, fun n hn ↦ ?_⟩
    by_cases h0 : u (n + 1) - u n = 0; · simp [h0]
    simpa [realAddVal_of_ne_zero h0, ← order_eq_orderTop_of_ne_zero h0] using hN n hn
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete (show CauchySeq u by
    rw [CauchySeq, Valued.cauchy_iff]; refine ⟨inferInstance, fun γ ↦ ?_⟩
    let D := -(WithZero.log (MonoidWithZeroHom.ValueGroup₀.embedding γ.val) - 1)
    have hD : WithZero.exp (-D) < MonoidWithZeroHom.ValueGroup₀.embedding γ.val := by
      rw [← WithZero.lt_log_iff_exp_lt (by simp)]; dsimp [D]; omega
    obtain ⟨N, hN⟩ := hord D
    refine ⟨u '' Set.Ici N, Filter.image_mem_map (Filter.Ici_mem_atTop N), ?_⟩
    rintro _ ⟨m, hm, rfl⟩ _ ⟨n, hn, rfl⟩; rw [Valued.v.restrict_lt_iff_lt_embedding]
    refine lt_of_le_of_lt ((_root_.LaurentSeries.valuation_le_iff_coeff_lt_eq_zero k).mpr
      fun i hi ↦ ?_) hD
    rcases le_total m n with hmn | hnm
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
      exact le_orderTop_iff_forall.mp
        (TauCeti.LaurentSeries.orderTop_sub_nat_le u (fun k hk ↦ hN k (hm.trans hk)) d) i
        (WithTop.coe_lt_coe.mpr hi)
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
      rw [← neg_sub (u (n + d)) (u n), coeff_neg, le_orderTop_iff_forall.mp
        (TauCeti.LaurentSeries.orderTop_sub_nat_le u (fun k hk ↦ hN k (hn.trans hk)) d) i
        (WithTop.coe_lt_coe.mpr hi), neg_zero])
  refine ⟨x, fun M ↦ ?_⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    ((TauCeti.tendsto_laurentSeries_iff_orderTop_sub u x).mp hx ⌈M⌉)
  refine ⟨N, fun n hn ↦ ?_⟩; by_cases h0 : x - u n = 0; · simp [h0]
  have h := hN n hn
  rw [← neg_sub x (u n), orderTop_neg, ← order_eq_orderTop_of_ne_zero h0,
    WithTop.coe_le_coe] at h
  rw [realAddVal_of_ne_zero h0, WithTop.coe_le_coe]
  exact le_trans (Int.le_ceil M) (Int.cast_le.mpr h)

/-- Formal Laurent series rescaling by a unit preserves `LaurentSeries.realAddVal`. -/
theorem realAddVal_zpowers_rescale_smul {k : Type*} [CommRing k] [IsDomain k]
    (q : kˣ) (a : Multiplicative ℤ) (f : k⸨X⸩) :
    letI : MulSemiringAction (Multiplicative ℤ) k⸨X⸩ := MulSemiringAction.compHom k⸨X⸩
      (zpowersHom (RingAut k⸨X⸩) (TauCeti.LaurentSeries.rescale q).toRingEquiv)
    realAddVal k (a • f) = realAddVal k f := by
  let _ : MulSemiringAction (Multiplicative ℤ) k⸨X⸩ := MulSemiringAction.compHom k⸨X⸩
    (zpowersHom (RingAut k⸨X⸩) (TauCeti.LaurentSeries.rescale q).toRingEquiv)
  rw [MulAction.compHom_smul_def, zpowersHom_apply, RingAut.smul_def]
  have hpow : (TauCeti.LaurentSeries.rescale q).toRingEquiv ^ a.toAdd =
      (TauCeti.LaurentSeries.rescale (q ^ a.toAdd)).toRingEquiv := by
    let φ : kˣ →* RingAut k⸨X⸩ :=
      { toFun := fun u ↦ (TauCeti.LaurentSeries.rescale u).toRingEquiv
        map_one' := by ext x; simp
        map_mul' := fun u v ↦ by ext x; simp [RingAut.mul_apply] }
    exact (φ.map_zpow q a.toAdd).symm
  rw [hpow, AlgEquiv.coe_toRingEquiv, realAddVal_apply, realAddVal_apply,
    TauCeti.LaurentSeries.orderTop_rescale]

end LaurentSeries
