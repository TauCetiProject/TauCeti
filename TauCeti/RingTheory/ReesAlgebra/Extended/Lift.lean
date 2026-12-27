/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.NonZeroDivisors
public import TauCeti.RingTheory.ReesAlgebra.Extended
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# The universal property of the extended Rees algebra

Let `I` be an ideal of a commutative ring `R`, let `f : R → S` be a ring homomorphism and let
`s ∈ S` be a nonzerodivisor which divides `f a` for every `a ∈ I`. Then there is a unique ring
homomorphism `R[It, t⁻¹] → S` which extends `f` and sends the parameter `t⁻¹` to `s`: it sends
`a t`, for `a ∈ I`, to the quotient of `f a` by `s`.

Geometrically, the spectrum of the extended Rees algebra is the deformation to the normal cone of
the closed subscheme `V(I)`, and this is its universal property among schemes with a regular
function `s` which is a nonzerodivisor and generates an ideal containing the pullback of `I`.

## Main declarations

* `Ideal.extendedReesAlgebra.lift f hs h`: the homomorphism `R[It, t⁻¹] → S`, with
  `lift_algebraMap`, `lift_tInv` and `lift_C_mul_T_one_mul`.
* `Ideal.extendedReesAlgebra.ringHom_ext_of_mem_nonZeroDivisors`: a homomorphism from the extended
  Rees algebra which sends `t⁻¹` to a nonzerodivisor is determined by its restriction to `R` and
  by the image of `t⁻¹`.

## References

* W. Fulton, *Intersection Theory*, 2nd ed., Chapter 5.
-/

public section

open LaurentPolynomial

namespace Ideal.extendedReesAlgebra

variable {R S : Type*} [CommRing R] [CommRing S] {I : Ideal R}

/-- A ring homomorphism from the extended Rees algebra which sends the parameter `t⁻¹` to a
nonzerodivisor is determined by its restriction to `R` and by the image of `t⁻¹`. -/
theorem ringHom_ext_of_mem_nonZeroDivisors {f g : I.extendedReesAlgebra →+* S}
    (h : f.comp (algebraMap R I.extendedReesAlgebra) =
      g.comp (algebraMap R I.extendedReesAlgebra))
    (ht : f (tInv I) = g (tInv I)) (hs : g (tInv I) ∈ nonZeroDivisors S) : f = g := by
  ext x
  rw [as_sum_support x, map_sum, map_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  generalize_proofs hn
  generalize (x : R[T;T⁻¹]).coeff n = r at hn
  have hr := RingHom.congr_fun h r
  rw [RingHom.comp_apply, RingHom.comp_apply] at hr
  -- In degree `n ≤ 0` the term is `r (t⁻¹)⁻ⁿ`; in degree `n ≥ 0` it is `r` after multiplication
  -- by `(t⁻¹)ⁿ`.
  rcases Int.le_total n 0 with hn' | hn'
  · obtain ⟨m, rfl⟩ := Int.exists_eq_neg_ofNat hn'
    have hx : (⟨C r * T (-(m : ℤ)), hn⟩ : I.extendedReesAlgebra) =
        algebraMap R _ r * tInv I ^ m := by
      refine Subtype.ext ?_
      rw [Subalgebra.coe_mul, Subalgebra.coe_pow, coe_tInv, T_pow, Subalgebra.coe_algebraMap,
        ← C_eq_algebraMap, mul_neg_one]
    rw [hx, map_mul, map_mul, map_pow, map_pow, hr, ht]
  · lift n to ℕ using hn'
    have hx : (⟨C r * T (n : ℤ), hn⟩ : I.extendedReesAlgebra) * tInv I ^ n =
        algebraMap R _ r := by
      refine Subtype.ext ?_
      rw [Subalgebra.coe_mul, Subalgebra.coe_pow, coe_tInv, T_pow, Subalgebra.coe_algebraMap,
        ← C_eq_algebraMap, mul_neg_one, mul_T_assoc, add_neg_cancel, T_zero, mul_one]
    refine mul_cancel_right_mem_nonZeroDivisors (pow_mem hs n) |>.mp ?_
    rw [← map_pow, ← map_mul, hx, ← hr, ← hx, map_mul, map_pow, map_pow, ht]

section Lift

variable (f : R →+* S) {s : S} (hs : s ∈ nonZeroDivisors S)

/-- The homomorphism from Laurent polynomials to `S` with `s` inverted which sends `T⁻¹` to `s`. -/
private noncomputable def evalAway (s : S) : R[T;T⁻¹] →+* Localization.Away s :=
  eval₂ ((algebraMap S (Localization.Away s)).comp f)
    (IsLocalization.Away.algebraMap_isUnit s).unit⁻¹

private lemma evalAway_C (s : S) (r : R) : evalAway f s (C r) = algebraMap S _ (f r) :=
  eval₂_C _ _ _

private lemma evalAway_T_neg_one (s : S) : evalAway f s (T (-1)) = algebraMap S _ s := by
  rw [evalAway, eval₂_T, zpow_neg_one, inv_inv, IsUnit.unit_spec]

private lemma evalAway_mem_range {s : S} (h : ∀ a ∈ I, s ∣ f a) (x : I.extendedReesAlgebra) :
    evalAway f s x ∈ (algebraMap S (Localization.Away s)).range := by
  let A : Subalgebra R R[T;T⁻¹] :=
    { (algebraMap S (Localization.Away s)).range.comap (evalAway f s) with
      algebraMap_mem' r := ⟨f r, by rw [← C_eq_algebraMap]; exact (evalAway_C f s r).symm⟩ }
  suffices hA : I.extendedReesAlgebra ≤ A from hA x.property
  rw [← adjoin_eq_extendedReesAlgebra]
  refine Algebra.adjoin_le ?_
  rintro _ (rfl | ⟨a, ha, rfl⟩)
  · exact ⟨s, (evalAway_T_neg_one f s).symm⟩
  · obtain ⟨b, hb⟩ := h a ha
    refine ⟨b, (IsLocalization.Away.algebraMap_isUnit s).mul_left_cancel ?_⟩
    dsimp only
    rw [← map_mul, ← hb, map_mul, evalAway_C, ← evalAway_T_neg_one f s, mul_left_comm, ← map_mul,
      ← T_add, neg_add_cancel, T_zero, map_one, mul_one]

/-- The identification of `S` with its image in `S` with the nonzerodivisor `s` inverted. -/
private noncomputable def rangeEquiv {s : S} (hs : s ∈ nonZeroDivisors S) :
    S ≃+* (algebraMap S (Localization.Away s)).range :=
  RingEquiv.ofBijective (algebraMap S (Localization.Away s)).rangeRestrict
    ⟨fun _ _ hxy ↦ IsLocalization.injective (Localization.Away s) (Submonoid.powers_le.mpr hs)
      (congrArg Subtype.val hxy), RingHom.rangeRestrict_surjective _⟩

/-- **The universal property of the extended Rees algebra.** For a ring homomorphism `f : R → S`
and a nonzerodivisor `s ∈ S` which divides `f a` for every `a ∈ I`, the ring homomorphism
`R[It, t⁻¹] → S` which extends `f` and sends `t⁻¹` to `s`. -/
noncomputable def lift (h : ∀ a ∈ I, s ∣ f a) : I.extendedReesAlgebra →+* S :=
  (rangeEquiv hs).symm.toRingHom.comp
    (((evalAway f s).comp I.extendedReesAlgebra.val.toRingHom).codRestrict _
      (evalAway_mem_range f h))

variable (h : ∀ a ∈ I, s ∣ f a)

private lemma algebraMap_lift (x : I.extendedReesAlgebra) :
    algebraMap S (Localization.Away s) (lift f hs h x) = evalAway f s x :=
  congrArg Subtype.val ((rangeEquiv hs).apply_symm_apply ⟨_, evalAway_mem_range f h x⟩)

/-- The homomorphism `lift f hs h` extends `f`. -/
@[simp]
theorem lift_algebraMap (r : R) :
    lift f hs h (algebraMap R I.extendedReesAlgebra r) = f r := by
  refine IsLocalization.injective (Localization.Away s) (Submonoid.powers_le.mpr hs) ?_
  rw [algebraMap_lift, Subalgebra.coe_algebraMap, ← C_eq_algebraMap, evalAway_C]

/-- The homomorphism `lift f hs h` extends `f`. -/
@[simp]
theorem lift_comp_algebraMap :
    (lift f hs h).comp (algebraMap R I.extendedReesAlgebra) = f :=
  RingHom.ext (lift_algebraMap f hs h)

/-- The homomorphism `lift f hs h` sends the parameter `t⁻¹` to `s`. -/
@[simp]
theorem lift_tInv : lift f hs h (tInv I) = s := by
  refine IsLocalization.injective (Localization.Away s) (Submonoid.powers_le.mpr hs) ?_
  rw [algebraMap_lift, coe_tInv, evalAway_T_neg_one]

/-- The homomorphism `lift f hs h` sends `a t`, for `a ∈ I`, to the quotient of `f a` by `s`. -/
theorem lift_C_mul_T_one_mul {a : R} (ha : C a * T 1 ∈ I.extendedReesAlgebra) :
    lift f hs h ⟨C a * T 1, ha⟩ * s = f a := by
  refine (congrArg _ (lift_tInv f hs h).symm).trans <| (map_mul _ _ _).symm.trans <|
    (congrArg _ (Subtype.ext ?_)).trans (lift_algebraMap f hs h a)
  rw [Subalgebra.coe_mul, coe_tInv, Subalgebra.coe_algebraMap, ← C_eq_algebraMap, mul_T_assoc,
    add_neg_cancel, T_zero, mul_one]

end Lift

end Ideal.extendedReesAlgebra
