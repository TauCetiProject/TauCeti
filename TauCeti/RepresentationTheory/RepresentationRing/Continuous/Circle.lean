/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Laurent
public import TauCeti.RepresentationTheory.Compact.Circle
public import TauCeti.RepresentationTheory.RepresentationRing.Compact
import TauCeti.Algebra.MonoidAlgebra.CharEval.Pairing
import TauCeti.Topology.Instances.AddCircle.DiscontinuousCharacter

/-!
# The representation ring of the circle group is the ring of Laurent polynomials

For a positive period `T`, the circle group `Multiplicative (AddCircle T)` is a compact abelian
group whose continuous finite-dimensional irreducible representations over `ℂ` are the Fourier
characters `fourierRep T n`, `n : ℤ` (`TauCeti/RepresentationTheory/Compact/Circle.lean`). This file
computes its representation ring `TauCeti.contRepRing ℂ (Multiplicative (AddCircle T))`, the ring
`R(S¹)` of equivariant K-theory at a point: it is the ring `ℤ[t, t⁻¹]` of integer Laurent
polynomials, with `t ^ n` the class of `fourierRep T n`
(`TauCeti.contRepRingAddCircleEquiv`).

The isomorphism sends `t ^ n` to the class of `fourierRep T n`; this is a ring homomorphism
because the tensor product of two Fourier characters is the Fourier character of the sum of their
indices. Both bijectivity statements are read off characters, which detect the representation ring
of a compact group (`TauCeti.repRingCharacter_contRepRingToRepRing_injective`):

* it is injective because the Fourier monomials are distinct characters of the group, and a
  separating pairing determines the elements of a group algebra
  (`AddMonoidAlgebra.eq_of_forall_lift_mul_flip_eq`);
* it is surjective because the character of every continuous finite-dimensional representation is
  a nonnegative integer combination of Fourier monomials
  (`Representation.exists_character_eq_sum_fourier`).

## Main definitions

* `TauCeti.contRepRingAddCircleEquiv T`: the ring isomorphism `R(S¹) ≃+* ℤ[t, t⁻¹]`.

## Main statements

* `TauCeti.contRepRingAddCircleEquiv_symm_T` and `TauCeti.contRepRingAddCircleEquiv_of_fourierRep`:
  the isomorphism matches `t ^ n` with the class of `fourierRep T n`.
* `TauCeti.not_surjective_contRepRingToRepRing_addCircle`: forgetting continuity
  `R(S¹) → repRing ℂ S¹` is not surjective, because the abstract circle group has a discontinuous
  character.

## References

* G. Segal, *Equivariant K-theory*, Publ. Math. IHÉS 34 (1968), §2, for the representation ring of
  a compact group.
* T. Bröcker and T. tom Dieck, *Representations of Compact Lie Groups*, Springer GTM 98 (1985),
  Chapter II, for representation rings of compact Lie groups and the characters of the circle.
-/

public section

namespace TauCeti

variable (T : ℝ) [hT : Fact (0 < T)]

/-- The class `[fourierRep T n]` in the representation ring of the circle group. -/
private noncomputable def fourierClass (n : ℤ) : contRepRing ℂ (Multiplicative (AddCircle T)) :=
  SplitK0.of (ContFDRep.ofContRepresentation (fourierRep T n) (continuous_fourierRep T n))

omit hT in
private theorem character_fourierClass (n : ℤ) :
    repRingCharacter ℂ _ (contRepRingToRepRing ℂ _ (fourierClass T n)) =
      fun x => AddCircle.fourier n x.toAdd := by
  funext x
  simp [fourierClass, FDRep.character_ofShrink, toRepresentation_fourierRep,
    Representation.char_ofLinearCharacter]

include hT in
/-- `n ↦ [fourierRep T n]` is multiplicative, as `fourier (m + n) = fourier m * fourier n`; this
is checked on characters. -/
private noncomputable def fourierClassHom :
    Multiplicative ℤ →* contRepRing ℂ (Multiplicative (AddCircle T)) where
  toFun n := fourierClass T n.toAdd
  map_one' := repRingCharacter_contRepRingToRepRing_injective <| by
    simp only [toAdd_one, character_fourierClass, map_one]
    funext x
    simp
  map_mul' m n := repRingCharacter_contRepRingToRepRing_injective <| by
    simp only [toAdd_mul, character_fourierClass, map_mul]
    funext x
    simp

private theorem fourierClassHom_apply (n : Multiplicative ℤ) :
    fourierClassHom T n = fourierClass T n.toAdd :=
  rfl

/-- The ring homomorphism `ℤ[t, t⁻¹] → R(S¹)` sending `t ^ n` to `[fourierRep T n]`. -/
private noncomputable def laurentPolynomialToContRepRing :
    LaurentPolynomial ℤ →+* contRepRing ℂ (Multiplicative (AddCircle T)) :=
  (AddMonoidAlgebra.lift ℤ (contRepRing ℂ (Multiplicative (AddCircle T))) ℤ
    (fourierClassHom T)).toRingHom

private theorem laurentPolynomialToContRepRing_apply (p : LaurentPolynomial ℤ) :
    laurentPolynomialToContRepRing T p = p.coeff.sum fun n a => a • fourierClass T n := by
  simp [laurentPolynomialToContRepRing, AddMonoidAlgebra.lift_apply, fourierClassHom_apply]

private theorem laurentPolynomialToContRepRing_T (n : ℤ) :
    laurentPolynomialToContRepRing T (LaurentPolynomial.T n) = fourierClass T n := by
  rw [laurentPolynomialToContRepRing_apply, LaurentPolynomial.T, AddMonoidAlgebra.coeff_single]
  simp

private theorem character_laurentPolynomialToContRepRing (p : LaurentPolynomial ℤ) :
    repRingCharacter ℂ _ (contRepRingToRepRing ℂ _ (laurentPolynomialToContRepRing T p)) =
      p.coeff.sum fun n a => a • fun x => AddCircle.fourier n x.toAdd := by
  simp [laurentPolynomialToContRepRing_apply, map_finsuppSum, character_fourierClass]

/-- The pairing `(n, x) ↦ fourier n x` of `ℤ` with the circle group. -/
private noncomputable def fourierPairing :
    Multiplicative ℤ →* Multiplicative (AddCircle T) →* ℂ :=
  (MonoidHom.compHom Circle.coeHom).comp
    (zpowersHom (Multiplicative (AddCircle T) →* Circle) AddCircle.toCircle_addChar.toMonoidHom)

omit hT in
private theorem fourierPairing_apply (n : Multiplicative ℤ) (x : Multiplicative (AddCircle T)) :
    fourierPairing T n x = AddCircle.fourier n.toAdd x.toAdd := by
  -- These two maps have the stated values by definition.
  have h : AddCircle.toCircle_addChar.toMonoidHom x = AddCircle.toCircle x.toAdd := rfl
  have hcoe (z : Circle) : Circle.coeHom z = z := rfl
  simp only [fourierPairing, MonoidHom.comp_apply, zpowersHom_apply, MonoidHom.compHom_apply_apply,
    pow_apply, h, hcoe, Circle.coe_zpow, fourier_apply_eq_coe_toCircle_zpow]

private theorem laurentPolynomialToContRepRing_injective :
    Function.Injective (laurentPolynomialToContRepRing T) := by
  refine (injective_iff_map_eq_zero _).2 fun p hp => ?_
  have h := congrArg (fun y => repRingCharacter ℂ _ (contRepRingToRepRing ℂ _ y)) hp
  simp only [character_laurentPolynomialToContRepRing, map_zero] at h
  refine AddMonoidAlgebra.eq_of_forall_lift_mul_flip_eq (P := fourierPairing T) (r := 1)
    (fun _ => one_ne_zero) (fun m _ n _ hmn => fourierAddChar_injective hT.out.ne' ?_) fun x => ?_
  · refine DFunLike.ext _ _ fun x => ?_
    simpa only [fourierPairing_apply, fourierAddChar_apply, toAdd_ofAdd] using
      DFunLike.congr_fun hmn (Multiplicative.ofAdd x)
  · have hx := congrFun h x
    rw [Finsupp.sum_apply'] at hx
    simpa [AddMonoidAlgebra.lift_apply, fourierPairing_apply] using hx

private theorem laurentPolynomialToContRepRing_surjective :
    Function.Surjective (laurentPolynomialToContRepRing T) := by
  -- Every class of a continuous representation is hit: its character is a sum of Fourier
  -- monomials, and characters detect the representation ring.
  have h (V : ContFDRep ℂ (Multiplicative (AddCircle T))) :
      ∃ p, laurentPolynomialToContRepRing T p = SplitK0.of V := by
    obtain ⟨m, hm⟩ := Representation.exists_character_eq_sum_fourier V.obj.ρ
      (FDRep.isContinuous_iff.mp V.property)
    refine ⟨m.sum fun n k => k • LaurentPolynomial.T n,
      repRingCharacter_contRepRingToRepRing_injective ?_⟩
    funext x
    simp only [map_finsuppSum, map_nsmul, laurentPolynomialToContRepRing_T, character_fourierClass,
      contRepRingToRepRing_of, repRingCharacter_of]
    rw [← FDRep.character_ρ, hm, Finsupp.sum_apply']
    simp only [Pi.smul_apply, nsmul_eq_mul]
  intro x
  obtain ⟨V, W, rfl⟩ := SplitK0.exists_eq_sub x
  obtain ⟨p, hp⟩ := h V
  obtain ⟨q, hq⟩ := h W
  exact ⟨p - q, by rw [map_sub, hp, hq]⟩

private theorem laurentPolynomialToContRepRing_bijective :
    Function.Bijective (laurentPolynomialToContRepRing T) :=
  ⟨laurentPolynomialToContRepRing_injective T, laurentPolynomialToContRepRing_surjective T⟩

/-- **The representation ring of the circle group is the ring of Laurent polynomials.** For a
positive period `T`, the representation ring `R(S¹)` of continuous finite-dimensional complex
representations of `Multiplicative (AddCircle T)` is isomorphic to `ℤ[t, t⁻¹]`, the class of the
Fourier character `fourierRep T n` corresponding to `t ^ n`
(`TauCeti.contRepRingAddCircleEquiv_of_fourierRep`). -/
noncomputable def contRepRingAddCircleEquiv :
    contRepRing ℂ (Multiplicative (AddCircle T)) ≃+* LaurentPolynomial ℤ :=
  (RingEquiv.ofBijective (laurentPolynomialToContRepRing T)
    (laurentPolynomialToContRepRing_bijective T)).symm

/-- The inverse of `TauCeti.contRepRingAddCircleEquiv` sends `t ^ n` to the class of the Fourier
character `fourierRep T n`. -/
@[simp]
theorem contRepRingAddCircleEquiv_symm_T (n : ℤ) :
    (contRepRingAddCircleEquiv T).symm (LaurentPolynomial.T n) =
      SplitK0.of (ContFDRep.ofContRepresentation (fourierRep T n) (continuous_fourierRep T n)) := by
  rw [contRepRingAddCircleEquiv, RingEquiv.symm_symm, RingEquiv.ofBijective_apply,
    laurentPolynomialToContRepRing_T, fourierClass]

/-- `TauCeti.contRepRingAddCircleEquiv` sends the class of the Fourier character `fourierRep T n`
to `t ^ n`. -/
@[simp]
theorem contRepRingAddCircleEquiv_of_fourierRep (n : ℤ) :
    contRepRingAddCircleEquiv T
        (SplitK0.of (ContFDRep.ofContRepresentation (fourierRep T n) (continuous_fourierRep T n))) =
      LaurentPolynomial.T n := by
  rw [← contRepRingAddCircleEquiv_symm_T, RingEquiv.apply_symm_apply]

/-- **Forgetting continuity is not surjective for the circle group.** The circle group
`Multiplicative (AddCircle T)` has a character `χ` that is not continuous
(`AddCircle.exists_monoidHom_circle_not_continuous`). The class of its one-dimensional
representation in `repRing ℂ` has the discontinuous character `χ`, so it is not the image of a
class of `R(S¹)`
(`TauCeti.splitK0Of_notMem_range_contRepRingToRepRing_of_not_continuous_character`).
Unlike for a discrete group (`TauCeti.contRepRingEquivRepRing`), `R(S¹)` is a proper part of the
representation ring of the abstract circle group. -/
theorem not_surjective_contRepRingToRepRing_addCircle :
    ¬Function.Surjective (contRepRingToRepRing ℂ (Multiplicative (AddCircle T))) := by
  obtain ⟨χ, hχ⟩ := AddCircle.exists_monoidHom_circle_not_continuous T
  refine fun h ↦ splitK0Of_notMem_range_contRepRingToRepRing_of_not_continuous_character
    (fun hc ↦ hχ ?_) (h (SplitK0.of (FDRep.ofLinearCharacter (Circle.toUnits.comp χ))))
  have hc' : Continuous fun x ↦ (χ x : ℂ) := by
    simpa [funext (FDRep.char_ofLinearCharacter (Circle.toUnits.comp χ))] using hc
  -- `Circle` carries the subspace topology of `ℂ`.
  exact continuous_induced_rng.2 hc'

end TauCeti
