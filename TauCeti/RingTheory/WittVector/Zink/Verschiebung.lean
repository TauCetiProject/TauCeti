/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WittVector.Zink.Basic
import TauCeti.Algebra.CharP.RingHom
import TauCeti.RingTheory.WittVector.Frobenius.Basic
import TauCeti.RingTheory.WittVector.Truncated.Units
import TauCeti.RingTheory.WittVector.Units

/-!
# The modified Verschiebung of Zink's ring

Let `k` be a perfect ring of characteristic `p` and `π : R →+* k` a surjection along whose kernel
`𝔞` the ring `R` is complete. Zink's coefficient ring `W^(R) ⊆ W(R)` (`RingHom.zinkRing`) carries
the ideal `I^_R` (Zink writes `I` with a hat) of its elements with vanishing zeroth Witt coordinate
(`RingHom.zinkIdeal`), the kernel of `w₀ : W^(R) → R`. The divided Frobenius of the Dieudonné frame
of `R` is the inverse of a bijection `W^(R) → I^_R`, a modification of the Verschiebung due to Lau.

For odd `p` this bijection is the Verschiebung `V` itself. For `p = 2` the Verschiebung does not
preserve `W^(R)` in general (already for `R = ℤ₂`), and Lau replaces it by `V' x = V (u₀ x)`, where
`u₀` is the Witt vector with `V u₀ = 2 - [2]` (`WittVector.zinkUnit`). We treat all primes
uniformly: `u₀ = 1` for odd `p`, and `V' x = V (u₀ x)` (`WittVector.zinkVerschiebung`). The
properties of `u₀` that make `V'` work are:

* `p - V u₀` lies in Zink's ideal `W^(𝔞)` whenever `p ∈ 𝔞`
  (`WittVector.natCast_sub_verschiebung_zinkUnit_mem_decayingIdeal`): for odd `p` this is
  `WittVector.natCast_sub_verschiebung_one_mem_decayingIdeal`, and for `p = 2` the difference is
  the Teichmüller lift `[2]`;
* `u₀` is a unit as soon as `p` lies in the Jacobson radical of `R`
  (`WittVector.isUnit_zinkUnit`), because its zeroth Witt coordinate is `-1` for `p = 2`;
* `u₀ = 1` in characteristic `p` (`WittVector.zinkUnit_of_charP`), so that `V' = V` on `W(k)`.

Then `V'` restricts to an additive bijection `W^(R) ≃ I^_R`
(`RingHom.zinkVerschiebungEquiv`). Its inverse `V'⁻¹` is Frobenius-semilinear,
`V'⁻¹ (b a) = F b · V'⁻¹ a` (`RingHom.zinkVerschiebungEquiv_symm_smul`), and satisfies
`F a = p u₀ · V'⁻¹ a` on `I^_R`
(`RingHom.coe_zinkRingFrobenius_eq_mul_zinkVerschiebungEquiv_symm`), where
`p u₀ = F (V u₀)` is `p` for odd `p` and `2 - [4]` for `p = 2`
(`WittVector.natCast_mul_zinkUnit_of_eq_two`). The reduction `W^(R) → W(k)` carries `V'` to the
Verschiebung of `W(k)` (`RingHom.zinkRingReduction_zinkVerschiebungEquiv`).

Surjectivity onto `I^_R` is the heart of the matter. An element `y` of `I^_R` reduces to
`V (F c) = p c` in `W(k)`, so it differs from `V' (F (s c)) = V u₀ · s c` by an element of `W^(𝔞)`
with vanishing zeroth coordinate, which is `V t` for some `t ∈ W^(𝔞)`; then
`y = V' (F (s c) + u₀⁻¹ t)`.

## Main definitions

* `WittVector.zinkUnit p R`: Lau's unit `u₀`, equal to `1` for odd `p`.
* `WittVector.zinkVerschiebung p R`: the modified Verschiebung `V' x = V (u₀ x)` of `W(R)`.
* `RingHom.zinkIdeal π hπ`: the ideal `I^_R` of Zink's ring.
* `RingHom.zinkVerschiebungEquiv π hπ`: the additive bijection `V' : W^(R) ≃ I^_R`.

## Main results

* `RingHom.zinkVerschiebung_mem_zinkRing`: `V'` preserves Zink's ring, for every prime `p`.
* `RingHom.exists_zinkVerschiebung_eq`: every element of `I^_R` is `V' x` for some `x ∈ W^(R)`.
* `RingHom.zinkVerschiebungEquiv_symm_smul`,
  `RingHom.coe_zinkRingFrobenius_eq_mul_zinkVerschiebungEquiv_symm`: `V'⁻¹` is
  Frobenius-semilinear, and `F = p u₀ · V'⁻¹` on `I^_R`.
* `WittVector.isUnit_zinkUnit`, `WittVector.natCast_mul_zinkUnit_of_eq_two`: `u₀` is a unit, and
  `2 u₀ = 2 - [4]` for `p = 2`.

## References

* E. Lau, *Relations between Dieudonné displays and crystalline Dieudonné theory*, Algebra Number
  Theory 8 (2014), §1B, Lemmas 1.6 and 1.7: the unit `u₀` and the modified Verschiebung.
* T. Zink, *A Dieudonné theory for p-divisible groups*, in: Class Field Theory – Its Centenary and
  Prospect, Adv. Stud. Pure Math. 30 (2001), §2: the ideal `I^_R` and `V⁻¹` for odd `p`.
-/

public section

noncomputable section

namespace WittVector

variable (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R]

local notation "𝕎" => WittVector p

/-- **Lau's unit** `u₀`: for `p = 2` the Witt vector with `V u₀ = 2 - [2]`
(`verschiebung_zinkUnit_of_eq_two`), and `1` for odd `p`. It is a unit when `p` lies in the
Jacobson radical (`isUnit_zinkUnit`), and `1` in characteristic `p` (`zinkUnit_of_charP`). -/
def zinkUnit : 𝕎 R :=
  if p = 2 then ((p : 𝕎 R) - teichmuller p (p : R)).shift 1 else 1

variable {p R}

/-- For odd `p`, Lau's unit is `1`. -/
theorem zinkUnit_of_ne_two (hp2 : p ≠ 2) : zinkUnit p R = 1 := by
  simp [zinkUnit, hp2]

/-- For `p = 2`, Lau's unit `u₀` is determined by `V u₀ = 2 - [2]`. -/
theorem verschiebung_zinkUnit_of_eq_two (hp2 : p = 2) :
    verschiebung (zinkUnit p R) = p - teichmuller p (p : R) := by
  have h0 : ((p : 𝕎 R) - teichmuller p (p : R)).coeff 0 = 0 := by
    rw [sub_coeff_zero, teichmuller_coeff_zero, ← constantCoeff_apply, map_natCast, sub_self]
  have h := eq_teichmuller_add_verschiebung_shift ((p : 𝕎 R) - teichmuller p (p : R))
  rw [h0, teichmuller_zero, zero_add] at h
  simpa [zinkUnit, hp2] using h.symm

/-- Lau's unit is compatible with every ring homomorphism. -/
@[simp]
theorem map_zinkUnit {S : Type*} [CommRing S] (f : R →+* S) :
    map f (zinkUnit p R) = zinkUnit p S := by
  by_cases hp2 : p = 2
  · refine verschiebung_injective p S ?_
    rw [← map_verschiebung, verschiebung_zinkUnit_of_eq_two hp2,
      verschiebung_zinkUnit_of_eq_two hp2, map_sub, map_natCast, map_teichmuller, map_natCast]
  · rw [zinkUnit_of_ne_two hp2, zinkUnit_of_ne_two hp2, map_one]

/-- In characteristic `p`, Lau's unit is `1`: for `p = 2` both `V u₀ = 2 - [2]` and
`V 1 = V (F 1)` are `2`. -/
@[simp]
theorem zinkUnit_of_charP [CharP R p] : zinkUnit p R = 1 := by
  by_cases hp2 : p = 2
  · refine verschiebung_injective p R ?_
    rw [verschiebung_zinkUnit_of_eq_two hp2, CharP.cast_eq_zero R p, teichmuller_zero, sub_zero,
      ← map_one frobenius, verschiebung_frobenius, one_mul]
  · exact zinkUnit_of_ne_two hp2

/-- For `p = 2`, the zeroth Witt coordinate of Lau's unit is `-1`. Over `ℤ` this is the first
ghost equation `2 u₀,₀ = w₁ (V u₀) = w₁ (2 - [2]) = 2 - 4`. -/
theorem coeff_zero_zinkUnit_of_eq_two (hp2 : p = 2) : (zinkUnit p R).coeff 0 = -1 := by
  subst hp2
  have hℤ : (zinkUnit 2 ℤ).coeff 0 = -1 := by
    have h := congrArg (ghostComponent 1) (verschiebung_zinkUnit_of_eq_two (R := ℤ) rfl)
    rw [ghostComponent_verschiebung, map_sub, map_natCast, ghostComponent_teichmuller,
      ghostComponent_apply, wittPolynomial_zero, MvPolynomial.aeval_X] at h
    push_cast at h
    omega
  rw [← map_zinkUnit (Int.castRingHom R), map_coeff, hℤ, map_neg, map_one]

/-- If `p` lies in the Jacobson radical of `R`, Lau's unit is a unit of `W(R)`. -/
theorem isUnit_zinkUnit (hp : (p : R) ∈ Ring.jacobson R) : IsUnit (zinkUnit p R) := by
  by_cases hp2 : p = 2
  · rw [isUnit_iff_isUnit_coeff_zero_of_natCast_mem_jacobson hp,
      coeff_zero_zinkUnit_of_eq_two hp2]
    exact isUnit_one.neg
  · rw [zinkUnit_of_ne_two hp2]
    exact isUnit_one

/-- For an ideal `𝔞` containing `p`, the Witt vector `p - V u₀` lies in Zink's ideal `W^(𝔞)`. For
odd `p` this is `natCast_sub_verschiebung_one_mem_decayingIdeal`; for `p = 2` the difference is
the Teichmüller lift `[2]`. -/
theorem natCast_sub_verschiebung_zinkUnit_mem_decayingIdeal {𝔞 : Ideal R} (hp𝔞 : (p : R) ∈ 𝔞) :
    (p : 𝕎 R) - verschiebung (zinkUnit p R) ∈ decayingIdeal p 𝔞 := by
  by_cases hp2 : p = 2
  · rw [verschiebung_zinkUnit_of_eq_two hp2, sub_sub_cancel]
    exact teichmuller_mem_decayingIdeal_iff.2 hp𝔞
  · rw [zinkUnit_of_ne_two hp2]
    exact natCast_sub_verschiebung_one_mem_decayingIdeal hp2 hp𝔞

/-- For `p = 2`, `p u₀ = F (V u₀)` is `2 - [4]`. This is the constant of the Dieudonné frame,
which for odd `p` is `p u₀ = p`. -/
theorem natCast_mul_zinkUnit_of_eq_two (hp2 : p = 2) :
    (p : 𝕎 R) * zinkUnit p R = p - teichmuller p ((p : R) ^ p) := by
  rw [mul_comm, ← frobenius_verschiebung, verschiebung_zinkUnit_of_eq_two hp2, map_sub,
    map_natCast, frobenius_teichmuller, map_pow]

variable (p R) in
/-- **Lau's modified Verschiebung** `V' x = V (u₀ x)` of `W(R)`. It is the Verschiebung for odd `p`
(`zinkVerschiebung_of_ne_two`) and in characteristic `p` (`zinkVerschiebung_of_charP`). -/
def zinkVerschiebung : 𝕎 R →+ 𝕎 R :=
  verschiebung.comp (AddMonoidHom.mulLeft (zinkUnit p R))

theorem zinkVerschiebung_apply (x : 𝕎 R) :
    zinkVerschiebung p R x = verschiebung (zinkUnit p R * x) :=
  (rfl)

/-- For odd `p`, the modified Verschiebung is the Verschiebung. -/
theorem zinkVerschiebung_of_ne_two (hp2 : p ≠ 2) : zinkVerschiebung p R = verschiebung :=
  AddMonoidHom.ext fun x ↦ by rw [zinkVerschiebung_apply, zinkUnit_of_ne_two hp2, one_mul]

/-- In characteristic `p`, the modified Verschiebung is the Verschiebung. -/
@[simp]
theorem zinkVerschiebung_of_charP [CharP R p] : zinkVerschiebung p R = verschiebung :=
  AddMonoidHom.ext fun x ↦ by rw [zinkVerschiebung_apply, zinkUnit_of_charP, one_mul]

/-- Every value of the modified Verschiebung has vanishing zeroth Witt coordinate. -/
@[simp]
theorem coeff_zero_zinkVerschiebung (x : 𝕎 R) : (zinkVerschiebung p R x).coeff 0 = 0 :=
  verschiebung_coeff_zero _

/-- The modified Verschiebung is compatible with every ring homomorphism. -/
@[simp]
theorem map_zinkVerschiebung {S : Type*} [CommRing S] (f : R →+* S) (x : 𝕎 R) :
    map f (zinkVerschiebung p R x) = zinkVerschiebung p S (map f x) := by
  rw [zinkVerschiebung_apply, zinkVerschiebung_apply, map_verschiebung, map_mul, map_zinkUnit]

/-- `F (V' x) = p u₀ x`. -/
theorem frobenius_zinkVerschiebung (x : 𝕎 R) :
    frobenius (zinkVerschiebung p R x) = p * zinkUnit p R * x := by
  rw [zinkVerschiebung_apply, frobenius_verschiebung]
  ring

/-- The projection formula `V' (x F y) = V' x · y`. -/
theorem zinkVerschiebung_mul_frobenius (x y : 𝕎 R) :
    zinkVerschiebung p R (x * frobenius y) = zinkVerschiebung p R x * y := by
  rw [zinkVerschiebung_apply, zinkVerschiebung_apply, ← mul_assoc, verschiebung_mul_frobenius]

/-- If `p` lies in the Jacobson radical of `R`, the modified Verschiebung is injective. -/
theorem zinkVerschiebung_injective (hp : (p : R) ∈ Ring.jacobson R) :
    Function.Injective (zinkVerschiebung p R) :=
  (verschiebung_injective p R).comp (isUnit_zinkUnit hp).isRegular.left

end WittVector

namespace RingHom

open WittVector

variable {p : ℕ} [Fact p.Prime] {k R : Type*} [CommRing k] [CharP k p] [PerfectRing k p]
  [CommRing R] (π : R →+* k) (hπ : Function.Surjective π) [IsAdicComplete (ker π) R]

local notation "𝕎" => WittVector p

/-- The ideal `I^_R` of Zink's ring: the kernel of the zeroth Witt coordinate
`w₀ : W^(R) → R`. -/
def zinkIdeal : Ideal (zinkRing π hπ) :=
  ker (constantCoeff.comp (zinkRing π hπ).subtype)

variable {π hπ}

@[simp]
theorem mem_zinkIdeal {x : zinkRing π hπ} : x ∈ zinkIdeal π hπ ↔ (x : 𝕎 R).coeff 0 = 0 :=
  mem_ker

variable (π hπ) in
/-- `V u₀ = V' 1` lies in Zink's ring. -/
theorem verschiebung_zinkUnit_mem_zinkRing : verschiebung (zinkUnit p R) ∈ zinkRing π hπ := by
  have h := mem_zinkRing_of_mem_decayingIdeal (hπ := hπ)
    (natCast_sub_verschiebung_zinkUnit_mem_decayingIdeal (π.natCast_mem_ker p))
  simpa using sub_mem (natCast_mem (zinkRing π hπ) p) h

/-- **Zink's ring is stable under the modified Verschiebung**, for every prime `p`. -/
theorem zinkVerschiebung_mem_zinkRing {x : 𝕎 R} (hx : x ∈ zinkRing π hπ) :
    zinkVerschiebung p R x ∈ zinkRing π hπ :=
  verschiebung_mul_mem_zinkRing (verschiebung_zinkUnit_mem_zinkRing π hπ) hx

/-- **Every element of `I^_R` is in the image of the modified Verschiebung**: if `y ∈ W^(R)` has
vanishing zeroth Witt coordinate, then `y = V' x` for some `x ∈ W^(R)`. -/
theorem exists_zinkVerschiebung_eq {y : 𝕎 R} (hy : y ∈ zinkRing π hπ) (hy0 : y.coeff 0 = 0) :
    ∃ x ∈ zinkRing π hπ, zinkVerschiebung p R x = y := by
  -- The reduction of `y` has vanishing zeroth coordinate, so it is `V (F c) = p c` in `W(k)`.
  obtain ⟨c, hc⟩ : ∃ c, map π y = verschiebung (frobenius c) := by
    obtain ⟨c, hc⟩ := (frobenius_bijective p k).surjective ((map π y).shift 1)
    have h := eq_teichmuller_add_verschiebung_shift (map π y)
    rw [map_coeff, hy0, map_zero, teichmuller_zero, zero_add] at h
    exact ⟨c, hc ▸ h⟩
  -- So `t = y - V' (F (s c))` lies in `W^(𝔞)`, because `V' (F (s c)) = V u₀ · s c` and
  -- `s (p c) = p · s c`.
  set t := y - zinkVerschiebung p R (frobenius (residueSection π hπ c)) with ht_def
  have ht : t ∈ decayingIdeal p (ker π) := by
    have h := mem_zinkRing_iff.1 hy
    rw [hc, verschiebung_frobenius, map_mul, map_natCast] at h
    have h' := Ideal.mul_mem_right (residueSection π hπ c) _
      (natCast_sub_verschiebung_zinkUnit_mem_decayingIdeal (π.natCast_mem_ker p))
    convert add_mem h h' using 1
    rw [ht_def, ← one_mul (WittVector.frobenius _), zinkVerschiebung_mul_frobenius,
      zinkVerschiebung_apply, mul_one]
    ring
  -- Since `t` has vanishing zeroth coordinate, `t = V t'` with `t' ∈ W^(𝔞)`.
  have htV : verschiebung (t.shift 1) = t := by
    have h := eq_teichmuller_add_verschiebung_shift t
    rw [sub_coeff_zero, hy0, coeff_zero_zinkVerschiebung, sub_zero, teichmuller_zero,
      zero_add] at h
    exact h.symm
  have ht' : t.shift 1 ∈ decayingIdeal p (ker π) :=
    verschiebung_mem_decayingIdeal_iff.1 (by rwa [htV])
  -- Then `y = V' (F (s c) + u₀⁻¹ t')`.
  obtain ⟨u, hu⟩ := isUnit_zinkUnit (p := p) (IsAdicComplete.le_jacobson _ (π.natCast_mem_ker p))
  refine ⟨frobenius (residueSection π hπ c) + (↑u⁻¹ : 𝕎 R) * t.shift 1, add_mem ?_
    (mem_zinkRing_of_mem_decayingIdeal (Ideal.mul_mem_left _ _ ht')), ?_⟩
  · exact frobenius_mem_zinkRing (residueSection_mem_zinkRing π hπ c)
  · rw [map_add, zinkVerschiebung_apply ((↑u⁻¹ : 𝕎 R) * t.shift 1), ← mul_assoc, ← hu,
      Units.mul_inv, one_mul, htV, add_sub_cancel]

variable (π hπ) in
/-- **The modified Verschiebung of Zink's ring**: the additive bijection `V' : W^(R) ≃ I^_R`,
`x ↦ V (u₀ x)`. It is the Verschiebung for odd `p` (`WittVector.zinkVerschiebung_of_ne_two`).
Its inverse `V'⁻¹` is Frobenius-semilinear (`zinkVerschiebungEquiv_symm_smul`) with
`F = p u₀ · V'⁻¹` on `I^_R` (`coe_zinkRingFrobenius_eq_mul_zinkVerschiebungEquiv_symm`). -/
def zinkVerschiebungEquiv : zinkRing π hπ ≃+ zinkIdeal π hπ :=
  AddEquiv.ofBijective (({
      toFun x := ⟨⟨zinkVerschiebung p R x, zinkVerschiebung_mem_zinkRing x.property⟩,
        mem_zinkIdeal.2 (coeff_zero_zinkVerschiebung _)⟩
      map_zero' := Subtype.ext (Subtype.ext (map_zero _))
      map_add' x y := Subtype.ext (Subtype.ext (map_add _ _ _)) }) :
      zinkRing π hπ →+ zinkIdeal π hπ)
    ⟨fun _ _ h ↦ Subtype.ext <| zinkVerschiebung_injective
      (IsAdicComplete.le_jacobson _ (π.natCast_mem_ker p))
      (congrArg (fun z ↦ (z.val.val : 𝕎 R)) h),
      fun y ↦ by
        obtain ⟨x, hx, hxy⟩ :=
          exists_zinkVerschiebung_eq y.val.property (mem_zinkIdeal.1 y.property)
        exact ⟨⟨x, hx⟩, Subtype.ext (Subtype.ext hxy)⟩⟩

@[simp]
theorem coe_zinkVerschiebungEquiv (x : zinkRing π hπ) :
    ((zinkVerschiebungEquiv π hπ x : zinkRing π hπ) : 𝕎 R) = zinkVerschiebung p R x :=
  (rfl)

/-- The modified Verschiebung of `V'⁻¹ a` is `a`. -/
@[simp]
theorem zinkVerschiebung_zinkVerschiebungEquiv_symm (a : zinkIdeal π hπ) :
    zinkVerschiebung p R ((zinkVerschiebungEquiv π hπ).symm a : 𝕎 R) =
      ((a : zinkRing π hπ) : 𝕎 R) := by
  rw [← coe_zinkVerschiebungEquiv, AddEquiv.apply_symm_apply]

/-- The inverse `V'⁻¹ : I^_R → W^(R)` of the modified Verschiebung is Frobenius-semilinear:
`V'⁻¹ (b a) = F b · V'⁻¹ a`. -/
theorem zinkVerschiebungEquiv_symm_smul (b : zinkRing π hπ) (a : zinkIdeal π hπ) :
    (zinkVerschiebungEquiv π hπ).symm (b • a) =
      zinkRingFrobenius π hπ b * (zinkVerschiebungEquiv π hπ).symm a := by
  rw [AddEquiv.symm_apply_eq]
  refine Subtype.ext (Subtype.ext ?_)
  rw [coe_zinkVerschiebungEquiv, Subring.coe_mul, coe_zinkRingFrobenius, mul_comm,
    zinkVerschiebung_mul_frobenius, ← coe_zinkVerschiebungEquiv, AddEquiv.apply_symm_apply]
  simp [mul_comm]

/-- On `I^_R`, the Frobenius is `p u₀ · V'⁻¹`. Here `p u₀` is `p` for odd `p`, and `2 - [4]` for
`p = 2` (`WittVector.natCast_mul_zinkUnit_of_eq_two`). -/
theorem coe_zinkRingFrobenius_eq_mul_zinkVerschiebungEquiv_symm (a : zinkIdeal π hπ) :
    (zinkRingFrobenius π hπ a : 𝕎 R) =
      p * zinkUnit p R * ((zinkVerschiebungEquiv π hπ).symm a : 𝕎 R) := by
  rw [coe_zinkRingFrobenius, ← zinkVerschiebung_zinkVerschiebungEquiv_symm,
    frobenius_zinkVerschiebung]

/-- The reduction `W^(R) → W(k)` carries the modified Verschiebung to the Verschiebung of
`W(k)`. -/
theorem zinkRingReduction_zinkVerschiebungEquiv (x : zinkRing π hπ) :
    zinkRingReduction π hπ (zinkVerschiebungEquiv π hπ x) =
      verschiebung (zinkRingReduction π hπ x) := by
  rw [zinkRingReduction_apply, coe_zinkVerschiebungEquiv, map_zinkVerschiebung,
    zinkVerschiebung_of_charP, zinkRingReduction_apply]

end RingHom
