/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Laurent
public import TauCeti.RepresentationTheory.Compact.Circle
public import TauCeti.RepresentationTheory.RepresentationRing.Compact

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

* it is injective because the Fourier monomials, being distinct characters of the group, are
  linearly independent functions (`TauCeti.linearIndependent_fourier`);
* it is surjective because the character of every continuous finite-dimensional representation is
  a nonnegative integer combination of Fourier monomials
  (`Representation.exists_character_eq_sum_fourier`).

## Main definitions

* `TauCeti.contRepRingAddCircleEquiv T`: the ring isomorphism `R(S¹) ≃+* ℤ[t, t⁻¹]`.

## Main statements

* `TauCeti.contRepRingAddCircleEquiv_symm_T` and `TauCeti.contRepRingAddCircleEquiv_of_fourierRep`:
  the isomorphism matches `t ^ n` with the class of `fourierRep T n`.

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

private theorem laurentPolynomialToContRepRing_T (n : ℤ) :
    laurentPolynomialToContRepRing T (LaurentPolynomial.T n) = fourierClass T n := by
  rw [LaurentPolynomial.T]
  simp only [laurentPolynomialToContRepRing, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    AddMonoidAlgebra.lift_single, one_smul, fourierClassHom_apply, toAdd_ofAdd]

private theorem character_laurentPolynomialToContRepRing (p : LaurentPolynomial ℤ) :
    repRingCharacter ℂ _ (contRepRingToRepRing ℂ _ (laurentPolynomialToContRepRing T p)) =
      p.coeff.sum fun n a => a • fun x => AddCircle.fourier n x.toAdd := by
  rw [laurentPolynomialToContRepRing, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    AddMonoidAlgebra.lift_apply,
    map_finsuppSum, map_finsuppSum]
  simp only [map_zsmul, fourierClassHom_apply, toAdd_ofAdd, character_fourierClass]

private theorem laurentPolynomialToContRepRing_injective :
    Function.Injective (laurentPolynomialToContRepRing T) := by
  refine (injective_iff_map_eq_zero _).2 fun p hp => ?_
  have h := congrArg (fun y => repRingCharacter ℂ _ (contRepRingToRepRing ℂ _ y)) hp
  simp only [character_laurentPolynomialToContRepRing, map_zero] at h
  -- Read the integer coefficients as complex ones: the Fourier monomials are independent.
  -- `Multiplicative (AddCircle T)` is `AddCircle T`, so these are the functions `fourier n`.
  have hli : LinearIndependent ℂ fun (n : ℤ) (x : Multiplicative (AddCircle T)) =>
      AddCircle.fourier n x.toAdd :=
    linearIndependent_fourier hT.out.ne'
  have h0 := linearIndependent_iff.1 hli
    (p.coeff.mapRange (Int.cast) Int.cast_zero) (by
      rw [Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (by simp), ← h]
      simp only [Int.cast_smul_eq_zsmul])
  have hc : p.coeff = 0 :=
    Finsupp.mapRange_injective _ Int.cast_zero Int.cast_injective (by simpa using h0)
  exact AddMonoidAlgebra.coeff_injective (by simpa using hc)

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
    rw [← FDRep.character_ρ, hm]
    -- Evaluate the sum of functions at `x` through the evaluation homomorphism.
    have he := map_finsuppSum (Pi.evalAddMonoidHom (fun _ : Multiplicative (AddCircle T) => ℂ) x)
      m fun n k => k • fun y => AddCircle.fourier n y.toAdd
    simp only [Pi.evalAddMonoidHom_apply, Pi.smul_apply] at he
    rw [he]
    simp only [nsmul_eq_mul]
  intro x
  obtain ⟨V, W, rfl⟩ := SplitK0.exists_eq_sub x
  obtain ⟨p, hp⟩ := h V
  obtain ⟨q, hq⟩ := h W
  exact ⟨p - q, by rw [map_sub, hp, hq]⟩

/-- **The representation ring of the circle group is the ring of Laurent polynomials.** For a
positive period `T`, the representation ring `R(S¹)` of continuous finite-dimensional complex
representations of `Multiplicative (AddCircle T)` is isomorphic to `ℤ[t, t⁻¹]`, the class of the
Fourier character `fourierRep T n` corresponding to `t ^ n`
(`TauCeti.contRepRingAddCircleEquiv_of_fourierRep`). -/
noncomputable def contRepRingAddCircleEquiv :
    contRepRing ℂ (Multiplicative (AddCircle T)) ≃+* LaurentPolynomial ℤ :=
  (RingEquiv.ofBijective (laurentPolynomialToContRepRing T)
    ⟨laurentPolynomialToContRepRing_injective T,
      laurentPolynomialToContRepRing_surjective T⟩).symm

/-- The inverse of `TauCeti.contRepRingAddCircleEquiv` sends `t ^ n` to the class of the Fourier
character `fourierRep T n`. -/
@[simp]
theorem contRepRingAddCircleEquiv_symm_T (n : ℤ) :
    (contRepRingAddCircleEquiv T).symm (LaurentPolynomial.T n) =
      SplitK0.of (ContFDRep.ofContRepresentation (fourierRep T n) (continuous_fourierRep T n)) :=
  laurentPolynomialToContRepRing_T T n

/-- `TauCeti.contRepRingAddCircleEquiv` sends the class of the Fourier character `fourierRep T n`
to `t ^ n`. -/
@[simp]
theorem contRepRingAddCircleEquiv_of_fourierRep (n : ℤ) :
    contRepRingAddCircleEquiv T
        (SplitK0.of (ContFDRep.ofContRepresentation (fourierRep T n) (continuous_fourierRep T n))) =
      LaurentPolynomial.T n := by
  rw [← contRepRingAddCircleEquiv_symm_T, RingEquiv.apply_symm_apply]

end TauCeti
