/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.ClassGroup
public import TauCeti.RingTheory.DedekindDomain.Ideal.Away
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.MulIndicator

/-!
# Integral ideals of integral finite ideles

A finite idele defines an integral ideal exactly when each of its coordinates is integral.
Restricting the fractional-ideal map therefore gives a surjective monoid homomorphism to
the nonzero integral ideals. Its fibres are the orbits of the everywhere-integral units.
An integral finite idele need not have integral inverse; these ideles form a monoid,
whereas `integralUnits` is a group.

Restricting further to ideles that are local units on a finite set `S` gives
`TauCeti.toIntegralIdealsAway`, a surjective homomorphism to
`TauCeti.NumberFieldArithmetic.integralIdealsAway S`, with the same fibre criterion.

A nonzero integral ideal `N` is defined by an integral finite idele that is `1` at the places
not dividing `N` (`IsDedekindDomain.FiniteAdeleRing.exists_toIntegralIdeal_eq_and_apply_eq_one`).

A finite idele `t` whose fractional ideal is a nonzero integral ideal `N` is a local unit at the
places not dividing `N`
(`IsDedekindDomain.FiniteAdeleRing.valued_coe_units_apply_eq_one_of_toFractionalIdeal_eq`), so if
`t y` is integral then `y` is integral away from any set `S` containing the places that divide `N`
(`one_sub_indicatorOne_mul_mem_integralAdeles_of_toFractionalIdeal_eq`).

An element of `K` lies in the fractional ideal of a finite idele `x` exactly when it is
divisible by `x_v` in `𝒪_v` at every finite place `v`.

As divisibility of ideals is well founded, a nonempty set of finite ideles integral outside a set
`S` of places has a member minimal for divisibility outside `S`
(`IsDedekindDomain.FiniteAdeleRing.exists_mem_forall_eq_mul_imp_mem_sIntegralUnits`).

The construction uses `FiniteAdeleRing.toFractionalIdeal` and Mathlib's
`FractionalIdeal.le_one_iff_exists_coeIdeal`.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter VI, §1.
* `IsDedekindDomain.FiniteAdeleRing.exists_toIntegralIdeal_eq_and_apply_eq_one` is adapted from
  `New.exists_idele_v_eq_exp_neg_multiplicity` in `src/Lib/Adelic/Adeles/LocalFactors.lean` of
  https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6` (Apache 2.0,
  descended from https://github.com/lsernau/grh-lean), restated on `toIntegralIdeal`.
-/

public section
noncomputable section

open IsDedekindDomain HeightOneSpectrum
open scoped nonZeroDivisors

namespace IsDedekindDomain.FiniteAdeleRing

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- A finite-idele order is nonnegative exactly when its coordinate is integral. -/
theorem adicOrd_nonneg_iff (x : 𝔸ᶠ[R, K]ˣ) (v : HeightOneSpectrum R) :
    0 ≤ adicOrd x v ↔ (x : 𝔸ᶠ[R, K]) v ∈ v.adicCompletionIntegers K := by
  rw [adicOrd_def, neg_nonneg, mem_adicCompletionIntegers,
    ← WithZero.exp_zero, ← WithZero.log_le_iff_le_exp
      (valued_coe_units_apply_ne_zero x v)]

/-- The fractional ideal of a finite idele is integral exactly when all its coordinates are. -/
@[simp]
theorem toFractionalIdeal_le_one_iff (x : 𝔸ᶠ[R, K]ˣ) :
    (toFractionalIdeal x : FractionalIdeal R⁰ K) ≤ 1 ↔
      (x : 𝔸ᶠ[R, K]) ∈ integralAdeles R K := by
  rw [mem_integralAdeles]
  refine ⟨fun h v ↦ ?_, fun h ↦ ?_⟩
  · rw [← adicOrd_nonneg_iff, ← count_coe_toFractionalIdeal]
    simpa only [FractionalIdeal.count_one] using
      FractionalIdeal.count_mono K v (Units.ne_zero (toFractionalIdeal x)) h
  · rw [toFractionalIdeal_apply]
    have hmap := (Units.coeHom (FractionalIdeal R⁰ K)).map_finprod
      (hasFiniteMulSupport_unitOfPrime_zpow_adicOrd x)
    simp only [Units.coeHom_apply] at hmap
    rw [hmap]
    apply finprod_induction (fun I : FractionalIdeal R⁰ K ↦ I ≤ 1) le_rfl
      (fun _ _ hI hJ ↦ (mul_le_mul' hI hJ).trans_eq (one_mul _))
    intro v
    have hv := (adicOrd_nonneg_iff x v).mpr (h v)
    rw [Units.val_zpow_eq_zpow_val, coe_unitOfPrime,
      ← Int.toNat_of_nonneg hv, zpow_natCast]
    exact pow_le_one FractionalIdeal.coeIdeal_le_one _

/-- A finite idele whose fractional ideal is a nonzero integral ideal `N` is a local unit at every
finite place that does not divide `N`. -/
theorem valued_coe_units_apply_eq_one_of_toFractionalIdeal_eq {N : Ideal R} (hN : N ≠ ⊥)
    {t : 𝔸ᶠ[R, K]ˣ}
    (ht : toFractionalIdeal t = FractionalIdeal.mk0 K ⟨N, mem_nonZeroDivisors_of_ne_zero hN⟩)
    {v : HeightOneSpectrum R} (hv : ¬v.asIdeal ∣ N) : Valued.v ((t : 𝔸ᶠ[R, K]) v) = 1 := by
  rw [← adicOrd_eq_zero_iff, ← count_coe_toFractionalIdeal, ht, FractionalIdeal.coe_mk0,
    FractionalIdeal.count_coeIdeal_eq_zero_iff hN]
  exact hv

/-- Let `t` be a finite idele whose fractional ideal is a nonzero integral ideal `N`, and let `S`
contain the finite places that divide `N`. If `t y` is integral, then `y` is integral away from
`S`. -/
theorem one_sub_indicatorOne_mul_mem_integralAdeles_of_toFractionalIdeal_eq {N : Ideal R}
    (hN : N ≠ ⊥) {t : 𝔸ᶠ[R, K]ˣ}
    (ht : toFractionalIdeal t = FractionalIdeal.mk0 K ⟨N, mem_nonZeroDivisors_of_ne_zero hN⟩)
    {S : Set (HeightOneSpectrum R)} (hS : ∀ v : HeightOneSpectrum R, v.asIdeal ∣ N → v ∈ S)
    {y : 𝔸ᶠ[R, K]} (hy : (t : 𝔸ᶠ[R, K]) * y ∈ integralAdeles R K) :
    (1 - indicatorOne (K := K) S) * y ∈ integralAdeles R K := by
  rw [one_sub_indicatorOne, indicatorOne_mul_mem_integralAdeles_iff]
  intro v hv
  have h := mem_integralAdeles.1 hy v
  rw [mem_adicCompletionIntegers]
  rwa [mul_apply, mem_adicCompletionIntegers, map_mul,
    valued_coe_units_apply_eq_one_of_toFractionalIdeal_eq hN ht fun h ↦ hv (hS v h),
    one_mul] at h

/-- **Membership in the fractional ideal of a finite idele.** An element `a` of `K` lies in the
fractional ideal of `x` exactly when `x_v⁻¹ a` is integral at every finite place, that is, when
the valuation of `a` at `v` is at most that of `x_v` for every `v`. -/
theorem mem_toFractionalIdeal_iff (x : 𝔸ᶠ[R, K]ˣ) {a : K} :
    a ∈ (toFractionalIdeal x : FractionalIdeal R⁰ K) ↔
      ∀ v : HeightOneSpectrum R,
        ((x⁻¹ : 𝔸ᶠ[R, K]ˣ) : 𝔸ᶠ[R, K]) v * algebraMap K (v.adicCompletion K) a ∈
          v.adicCompletionIntegers K := by
  rcases eq_or_ne a 0 with rfl | ha
  · exact iff_of_true (FractionalIdeal.zero_mem _) fun v ↦ by simp
  -- `a ∈ I` exactly when `(a) I⁻¹ ≤ 1`, and `(a) I⁻¹` is the fractional ideal of `a x⁻¹`.
  set u := Units.mk0 a ha
  have hle : (toPrincipalIdeal R K u : FractionalIdeal R⁰ K) ≤ toFractionalIdeal x ↔
      ((toFractionalIdeal (unitEmbedding R K u * x⁻¹) : (FractionalIdeal R⁰ K)ˣ) :
        FractionalIdeal R⁰ K) ≤ 1 := by
    rw [map_mul, toFractionalIdeal_unitEmbedding, map_inv, Units.val_mul]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · simpa using mul_le_mul_left h ((toFractionalIdeal x)⁻¹ : (FractionalIdeal R⁰ K)ˣ).val
    · simpa [mul_assoc] using mul_le_mul_left h (toFractionalIdeal x : FractionalIdeal R⁰ K)
  rw [← FractionalIdeal.spanSingleton_le_iff_mem, ← Units.val_mk0 ha, ← coe_toPrincipalIdeal,
    hle, toFractionalIdeal_le_one_iff, mem_integralAdeles]
  refine forall_congr' fun v ↦ ?_
  simp [u, mul_comm, unitEmbedding_apply, algebraMap_adicCompletion]

/-- **Global integers lie in the fractional ideal of an idele with everywhere-integral inverse.**
If the inverse idele `x⁻¹` is integral at every finite place, then the fractional ideal of `x`
contains the image of every global integer `r : R`: the local valuation of `algebraMap R K r` at a
place `v` is at most one, while that of `x_v⁻¹` is at most one by hypothesis. -/
theorem algebraMap_mem_toFractionalIdeal_of_inv_mem_integralAdeles (x : 𝔸ᶠ[R, K]ˣ)
    (hx : ((x⁻¹ : 𝔸ᶠ[R, K]ˣ) : 𝔸ᶠ[R, K]) ∈ integralAdeles R K) (r : R) :
    algebraMap R K r ∈ (toFractionalIdeal x : FractionalIdeal R⁰ K) := by
  rw [mem_toFractionalIdeal_iff]
  intro v
  refine mul_mem (mem_integralAdeles.mp hx v) ?_
  rw [← IsScalarTower.algebraMap_apply R K (v.adicCompletion K)]
  exact v.coe_mem_adicCompletionIntegers r

variable (R K) in
/-- Finite ideles whose underlying adeles are integral at every finite place. -/
def integralFiniteIdeles : Submonoid 𝔸ᶠ[R, K]ˣ :=
  (integralAdeles R K).toSubmonoid.comap (Units.coeHom _)

/-- Membership in the integral finite-idele monoid is integrality of the underlying adele. -/
@[simp]
theorem mem_integralFiniteIdeles {x : 𝔸ᶠ[R, K]ˣ} :
    x ∈ integralFiniteIdeles R K ↔ (x : 𝔸ᶠ[R, K]) ∈ integralAdeles R K :=
  Iff.rfl

private theorem exists_integralIdeal (x : integralFiniteIdeles R K) :
    ∃ I : (Ideal R)⁰, (I : FractionalIdeal R⁰ K) = toFractionalIdeal (x : 𝔸ᶠ[R, K]ˣ) := by
  obtain ⟨I, hI⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.mp
    ((toFractionalIdeal_le_one_iff _).mpr x.property)
  have hI0 : I ≠ 0 := by
    intro h
    exact Units.ne_zero (toFractionalIdeal (x : 𝔸ᶠ[R, K]ˣ)) (by simpa [h] using hI.symm)
  exact ⟨⟨I, mem_nonZeroDivisors_of_ne_zero hI0⟩, hI⟩

/-- The nonzero integral ideal defined by an integral finite idele. -/
def toIntegralIdeal : integralFiniteIdeles R K →* (Ideal R)⁰ where
  toFun x := (exists_integralIdeal x).choose
  map_one' := by
    apply Subtype.ext
    apply FractionalIdeal.coeIdeal_injective (K := K)
    simpa using (exists_integralIdeal (1 : integralFiniteIdeles R K)).choose_spec
  map_mul' x y := by
    apply Subtype.ext
    apply FractionalIdeal.coeIdeal_injective (K := K)
    simp only [Submonoid.coe_mul, FractionalIdeal.coeIdeal_mul]
    rw [(exists_integralIdeal (x * y)).choose_spec,
      (exists_integralIdeal x).choose_spec, (exists_integralIdeal y).choose_spec,
      Submonoid.coe_mul, map_mul]
    exact Units.val_mul _ _

/-- The integral-ideal map agrees with the fractional-ideal map. -/
@[simp]
theorem coe_toIntegralIdeal (x : integralFiniteIdeles R K) :
    (toIntegralIdeal x : FractionalIdeal R⁰ K) = toFractionalIdeal (x : 𝔸ᶠ[R, K]ˣ) :=
  (exists_integralIdeal x).choose_spec

/-- Every nonzero integral ideal `N` is defined by an integral finite idele `t` with `t_v = 1` at
the places `v` not dividing `N`. -/
theorem exists_toIntegralIdeal_eq_and_apply_eq_one (N : (Ideal R)⁰) :
    ∃ t : integralFiniteIdeles R K, toIntegralIdeal t = N ∧
      ∀ v : HeightOneSpectrum R, ¬(N : Ideal R) ≤ v.asIdeal →
        ((t : 𝔸ᶠ[R, K]ˣ) : 𝔸ᶠ[R, K]) v = 1 := by
  obtain ⟨t, ht, ht1⟩ := exists_toFractionalIdeal_eq_and_apply_eq_one (FractionalIdeal.mk0 K N)
  have hint : t ∈ integralFiniteIdeles R K := by
    rw [mem_integralFiniteIdeles, ← toFractionalIdeal_le_one_iff, ht, FractionalIdeal.coe_mk0]
    exact FractionalIdeal.coeIdeal_le_one
  refine ⟨⟨t, hint⟩, Subtype.ext (FractionalIdeal.coeIdeal_injective (K := K) ?_), fun v hv ↦ ?_⟩
  · dsimp only
    rw [coe_toIntegralIdeal, ht, FractionalIdeal.coe_mk0]
  · refine ht1 v ?_
    rw [FractionalIdeal.coe_mk0]
    exact (FractionalIdeal.count_coeIdeal_eq_zero_iff (nonZeroDivisors.coe_ne_zero N)).mpr
      (by rwa [Ideal.dvd_iff_le])

/-- Every nonzero integral ideal is defined by an integral finite idele. -/
theorem toIntegralIdeal_surjective : Function.Surjective (toIntegralIdeal (R := R) (K := K)) :=
  fun N ↦ (exists_toIntegralIdeal_eq_and_apply_eq_one N).imp fun _ ht ↦ ht.1

/-- An integral finite idele defines the unit ideal exactly when it is an everywhere-integral
unit. -/
@[simp]
theorem toIntegralIdeal_eq_one_iff (x : integralFiniteIdeles R K) :
    toIntegralIdeal x = 1 ↔ (x : 𝔸ᶠ[R, K]ˣ) ∈ integralUnits R K := by
  rw [← ker_toFractionalIdeal, MonoidHom.mem_ker]
  constructor
  · intro h
    apply Units.ext
    rw [← coe_toIntegralIdeal, h]
    simp
  · intro h
    apply Subtype.ext
    apply FractionalIdeal.coeIdeal_injective (K := K)
    dsimp only
    rw [coe_toIntegralIdeal, h]
    simp

/-- The kernel of the integral-ideal map is the preimage of the everywhere-integral units. -/
theorem mker_toIntegralIdeal :
    MonoidHom.mker (toIntegralIdeal (R := R) (K := K)) =
      (integralUnits R K).toSubmonoid.comap (integralFiniteIdeles R K).subtype := by
  ext x
  exact toIntegralIdeal_eq_one_iff x

/-- Two integral finite ideles define the same ideal exactly when their ratio is an
everywhere-integral unit. -/
@[simp]
theorem toIntegralIdeal_eq_iff (x y : integralFiniteIdeles R K) :
    toIntegralIdeal x = toIntegralIdeal y ↔
      (x : 𝔸ᶠ[R, K]ˣ) / (y : 𝔸ᶠ[R, K]ˣ) ∈ integralUnits R K := by
  rw [← ker_toFractionalIdeal, MonoidHom.mem_ker, map_div, div_eq_one]
  constructor
  · intro h
    apply Units.ext
    rw [← coe_toIntegralIdeal, ← coe_toIntegralIdeal, h]
  · intro h
    apply Subtype.ext
    apply FractionalIdeal.coeIdeal_injective (K := K)
    dsimp only
    rw [coe_toIntegralIdeal, coe_toIntegralIdeal, h]

/-- **Minimal finite ideles.** A nonempty set `Q` of finite ideles integral outside `S` has a member
`u` minimal for divisibility outside `S`: if `u = u' n` with `u' ∈ Q` and `n` integral outside `S`,
then `n` is a unit outside `S`. -/
theorem exists_mem_forall_eq_mul_imp_mem_sIntegralUnits {S : Set (HeightOneSpectrum R)}
    {Q : Set 𝔸ᶠ[R, K]ˣ} (hQ : Q.Nonempty)
    (h_int : ∀ u ∈ Q, (u : 𝔸ᶠ[R, K]) ∈ sIntegralAdeles R K S) :
    ∃ u ∈ Q, ∀ u' ∈ Q, ∀ n : 𝔸ᶠ[R, K]ˣ, (n : 𝔸ᶠ[R, K]) ∈ sIntegralAdeles R K S →
      u = u' * n → n ∈ sIntegralUnits R K S := by
  -- cut to the places outside `S`, the members of `Q` define integral ideals
  let m : 𝔸ᶠ[R, K]ˣ →* 𝔸ᶠ[R, K]ˣ := Units.map (mulIndicator Sᶜ)
  have h_mem {u : 𝔸ᶠ[R, K]ˣ} (hu : (u : 𝔸ᶠ[R, K]) ∈ sIntegralAdeles R K S) :
      m u ∈ integralFiniteIdeles R K :=
    mem_integralFiniteIdeles.2 (mulIndicator_mem_integralAdeles.2 fun v hv ↦
      mem_sIntegralAdeles.1 hu v hv)
  let I (u : Q) : Ideal R := toIntegralIdeal ⟨m u, h_mem (h_int u u.property)⟩
  have : Nonempty Q := hQ.to_subtype
  -- choose `u` with ideal minimal for proper divisibility
  obtain ⟨-, ⟨u, rfl⟩, hu⟩ := (wellFounded_dvdNotUnit (α := Ideal R)).has_min (Set.range I)
    (Set.range_nonempty I)
  refine ⟨u, u.property, fun u' hu' n hn h ↦ ?_⟩
  have hI : I u = I ⟨u', hu'⟩ * toIntegralIdeal ⟨m n, h_mem hn⟩ := by
    simp only [I, ← Submonoid.coe_mul, ← map_mul, Submonoid.mk_mul_mk, h]
  -- by minimality the ideal of `n` is trivial
  have hn1 : m n ∈ integralUnits R K := by
    rw [← toIntegralIdeal_eq_one_iff ⟨m n, h_mem hn⟩]
    by_contra h1
    exact hu _ ⟨⟨u', hu'⟩, rfl⟩ ⟨nonZeroDivisors.coe_ne_zero _, _, fun hunit ↦
      h1 (Subtype.ext ((Ideal.isUnit_iff.1 hunit).trans Ideal.one_eq_top.symm)), hI⟩
  refine mem_sIntegralUnits_iff.2 fun v hv ↦ ?_
  simpa [m, mulIndicator_apply_of_mem _ (Set.mem_compl hv)] using mem_integralUnits_iff.1 hn1 v

end IsDedekindDomain.FiniteAdeleRing

namespace TauCeti

open IsDedekindDomain.FiniteAdeleRing

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- Integral finite ideles that are local units at every place in `S`. -/
def integralFiniteIdelesAway (S : Finset (HeightOneSpectrum R)) :
    Submonoid (integralFiniteIdeles R K) :=
  (NumberFieldArithmetic.idealsAway K S).toSubmonoid.comap
    (toFractionalIdeal.comp (integralFiniteIdeles R K).subtype)

/-- The excluded places are precisely those at which the orders must vanish. -/
@[simp]
theorem mem_integralFiniteIdelesAway_iff (S : Finset (HeightOneSpectrum R))
    (x : integralFiniteIdeles R K) :
    x ∈ integralFiniteIdelesAway (K := K) S ↔ ∀ v ∈ S, adicOrd (x : 𝔸ᶠ[R, K]ˣ) v = 0 := by
  simp [integralFiniteIdelesAway, count_coe_toFractionalIdeal]

/-- The integral ideal away from `S` defined by an integral finite idele locally a unit on `S`.
This map takes values in the existing integral prime-to monoid. -/
def toIntegralIdealsAway (S : Finset (HeightOneSpectrum R)) :
    integralFiniteIdelesAway (K := K) S →* NumberFieldArithmetic.integralIdealsAway S :=
  (((Ideal R)⁰).subtype.comp
    (toIntegralIdeal.comp (integralFiniteIdelesAway (K := K) S).subtype)).codRestrict _ fun x ↦ by
    simp only [MonoidHom.comp_apply, Submonoid.subtype_apply]
    rw [NumberFieldArithmetic.mem_integralIdealsAway_iff_count_eq_zero (K := K)]
    refine ⟨nonZeroDivisors.coe_ne_zero (toIntegralIdeal x.val), fun v hv ↦ ?_⟩
    rw [coe_toIntegralIdeal, count_coe_toFractionalIdeal]
    exact (mem_integralFiniteIdelesAway_iff S x.val).mp x.property v hv

/-- The prime-to integral-ideal map is the restriction of the integral-ideal map. -/
@[simp]
theorem coe_toIntegralIdealsAway (S : Finset (HeightOneSpectrum R))
    (x : integralFiniteIdelesAway (K := K) S) :
    (toIntegralIdealsAway S x : Ideal R) = (toIntegralIdeal x.val : Ideal R) :=
  (rfl)

/-- Every integral ideal prime to `S` comes from an integral finite idele locally a unit on `S`.
-/
theorem toIntegralIdealsAway_surjective (S : Finset (HeightOneSpectrum R)) :
    Function.Surjective (toIntegralIdealsAway (K := K) S) := by
  intro I
  let J : (Ideal R)⁰ := ⟨I, NumberFieldArithmetic.integralIdealsAway_le_nonZeroDivisors S
      I.property⟩
  obtain ⟨x, hx⟩ := toIntegralIdeal_surjective (K := K) J
  have hxS : x ∈ integralFiniteIdelesAway (K := K) S := by
    rw [mem_integralFiniteIdelesAway_iff]
    intro v hv
    have hcount : FractionalIdeal.count K v (toIntegralIdeal x : FractionalIdeal R⁰ K) =
        adicOrd (x : 𝔸ᶠ[R, K]ˣ) v := by simp
    rw [← hcount, hx]
    exact (NumberFieldArithmetic.mem_integralIdealsAway_iff_count_eq_zero.mp I.property).2 v hv
  refine ⟨⟨x, hxS⟩, Subtype.ext ?_⟩
  rw [coe_toIntegralIdealsAway, hx]

/-- The integral prime-to map has unit ideal exactly on the everywhere-integral units. -/
@[simp]
theorem toIntegralIdealsAway_eq_one_iff (S : Finset (HeightOneSpectrum R))
    (x : integralFiniteIdelesAway (K := K) S) :
    toIntegralIdealsAway S x = 1 ↔ (x.val : 𝔸ᶠ[R, K]ˣ) ∈ integralUnits R K := by
  rw [← toIntegralIdeal_eq_one_iff]
  constructor
  · intro h
    apply Subtype.ext
    simpa only [coe_toIntegralIdealsAway, Submonoid.coe_one] using congrArg Subtype.val h
  · intro h
    apply Subtype.ext
    simp only [coe_toIntegralIdealsAway, h, Submonoid.coe_one]

/-- The kernel of the integral prime-to map is the preimage of the everywhere-integral units.
-/
theorem mker_toIntegralIdealsAway (S : Finset (HeightOneSpectrum R)) :
    MonoidHom.mker (toIntegralIdealsAway (K := K) S) =
      (integralUnits R K).toSubmonoid.comap
        ((integralFiniteIdeles R K).subtype.comp
          (integralFiniteIdelesAway (K := K) S).subtype) := by
  ext x
  exact toIntegralIdealsAway_eq_one_iff S x

/-- Two integral finite ideles locally units on `S` define the same prime-to ideal exactly
when their ratio is an everywhere-integral unit. -/
@[simp]
theorem toIntegralIdealsAway_eq_iff (S : Finset (HeightOneSpectrum R))
    (x y : integralFiniteIdelesAway (K := K) S) :
    toIntegralIdealsAway S x = toIntegralIdealsAway S y ↔
      (x.val : 𝔸ᶠ[R, K]ˣ) / (y.val : 𝔸ᶠ[R, K]ˣ) ∈ integralUnits R K := by
  simpa only [← Subtype.coe_inj, coe_toIntegralIdealsAway] using
    toIntegralIdeal_eq_iff x.val y.val

end TauCeti
