/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Laurent
public import TauCeti.RepresentationTheory.Compact.Circle
public import TauCeti.RepresentationTheory.RepresentationRing.Compact

import TauCeti.RepresentationTheory.Irreducible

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
  linearly independent functions (Dedekind's lemma, `linearIndependent_monoidHom`);
* it is surjective because the character of every continuous finite-dimensional representation is
  a nonnegative integer combination of Fourier monomials
  (`Representation.exists_character_eq_sum_fourier`). Complete reducibility splits off an
  irreducible subrepresentation with an invariant complement, and the irreducible piece, a
  representation of a commutative group, acts by a continuous character, which is a Fourier
  character (`Representation.IsIrreducible.exists_character_eq_fourier`).

## Main definitions

* `TauCeti.contRepRingAddCircleEquiv T`: the ring isomorphism `R(S¹) ≃+* ℤ[t, t⁻¹]`.

## Main statements

* `Representation.IsIrreducible.exists_character_eq_fourier`: the character of an irreducible
  continuous finite-dimensional representation of the circle group is a Fourier monomial.
* `Representation.exists_character_eq_sum_fourier`: the character of a continuous
  finite-dimensional representation of the circle group is a nonnegative integer combination of
  Fourier monomials.
* `TauCeti.linearIndependent_fourier_toAdd`: the Fourier monomials are linearly independent
  functions on the circle group.
* `TauCeti.contRepRingAddCircleEquiv_symm_T` and `TauCeti.contRepRingAddCircleEquiv_of_fourierRep`:
  the isomorphism matches `t ^ n` with the class of `fourierRep T n`.

## References

* G. Segal, *Equivariant K-theory*, Publ. Math. IHÉS 34 (1968), §2, for the representation ring of
  a compact group.
* T. Bröcker and T. tom Dieck, *Representations of Compact Lie Groups*, Springer GTM 98 (1985),
  Chapter II, for representation rings of compact Lie groups and the characters of the circle.
-/

public section

namespace Representation

open TauCeti

variable {T : ℝ} [hT : Fact (0 < T)] {V : Type*} [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V]

include hT in
/-- **An irreducible continuous representation of the circle group has a Fourier character.** The
group is commutative and `ℂ` is algebraically closed, so by Schur's lemma each group element acts by
a scalar; these scalars form a continuous linear character, which is a Fourier character
(`MonoidHom.exists_fourierChar_eq`), and on the line that carries the representation the character
is that scalar.

This is the form of `ContRepresentation.exists_nonempty_equiv_fourierRep` for a carrier without a
chosen norm, with continuity expressed through the matrix coefficients. -/
theorem IsIrreducible.exists_character_eq_fourier
    (ρ : Representation ℂ (Multiplicative (AddCircle T)) V) [ρ.IsIrreducible]
    (hρ : ∀ (f : Module.Dual ℂ V) (v : V), Continuous fun g => f (ρ g v)) :
    ∃ n : ℤ, ∀ x, ρ.character x = AddCircle.fourier n x.toAdd := by
  have := IsIrreducible.nontrivial ‹ρ.IsIrreducible›
  choose c hc using fun g => IsIrreducible.exists_forall_apply_eq_smul (ρ := ρ) (ρ g)
    fun h v => by simpa only [map_mul, mul_apply_eq_comp] using congrArg (ρ · v) (mul_comm g h)
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one ℂ hv
  let χ : Multiplicative (AddCircle T) →* ℂ :=
    { toFun := c
      map_one' := map_one_of_forall_apply_eq_smul ρ hc
      map_mul' := map_mul_of_forall_apply_eq_smul ρ hc }
  -- The scalar `c x` is the matrix coefficient `f (ρ x v)`, hence continuous in `x`.
  have hχ : Continuous fun x => (χ.toHomUnits x : ℂ) := by
    have h (x : Multiplicative (AddCircle T)) : (χ.toHomUnits x : ℂ) = f (ρ x v) := by
      simp [χ, hc, hf]
    simpa only [h] using hρ f v
  obtain ⟨n, hn⟩ := MonoidHom.exists_fourierChar_eq χ.toHomUnits hχ
  refine ⟨n, fun x => ?_⟩
  have hρx : ρ x = c x • LinearMap.id := LinearMap.ext (hc x)
  rw [← coe_fourierChar, hn, character, hρx, map_smul, LinearMap.trace_id,
    IsIrreducible.finrank_eq_one_of_isMulCommutative ρ]
  simp [χ]

include hT in
/-- **The character of a continuous representation of the circle group is a sum of Fourier
monomials.** For a finite-dimensional representation of `Multiplicative (AddCircle T)` over `ℂ`
with continuous matrix coefficients there are multiplicities `m n : ℕ`, finitely many nonzero, with
`χ_ρ(x) = ∑ₙ m n • fourier n x`. -/
theorem exists_character_eq_sum_fourier (ρ : Representation ℂ (Multiplicative (AddCircle T)) V)
    (hρ : ∀ (f : Module.Dual ℂ V) (v : V), Continuous fun g => f (ρ g v)) :
    ∃ m : ℤ →₀ ℕ, ∀ x, ρ.character x = m.sum fun n k => k * AddCircle.fourier n x.toAdd := by
  -- Strong induction on the dimension: split off an irreducible subrepresentation, whose character
  -- is a Fourier monomial, together with an invariant complement, which is again continuous.
  induction hd : Module.finrank ℂ V using Nat.strong_induction_on generalizing V with
  | _ d ih =>
  rcases subsingleton_or_nontrivial V with hV | hV
  · exact ⟨0, fun x => by simp [character, Subsingleton.elim (ρ x) 0]⟩
  obtain ⟨σ, hσ⟩ := exists_isAtom ρ
  have := isSemisimpleRepresentation_of_continuous ρ hρ
  obtain ⟨τ, hστ⟩ := exists_isCompl σ
  have := isIrreducible_toRepresentation_of_isAtom hσ
  obtain ⟨n, hn⟩ := IsIrreducible.exists_character_eq_fourier σ.toRepresentation
    (σ.continuous_dual_apply_toRepresentation hρ)
  have hlt : Module.finrank ℂ τ.toSubmodule < d := by
    have hadd := Submodule.finrank_add_eq_of_isCompl
      (Subrepresentation.isCompl_toSubmodule.mpr hστ)
    have hpos : 0 < Module.finrank ℂ σ.toSubmodule := Nat.pos_of_ne_zero fun h =>
      hσ.1 (Subrepresentation.toSubmodule_injective (Submodule.finrank_eq_zero.mp h))
    omega
  obtain ⟨m, hm⟩ := ih _ hlt τ.toRepresentation (τ.continuous_dual_apply_toRepresentation hρ) rfl
  refine ⟨Finsupp.single n 1 + m, fun x => ?_⟩
  rw [← Subrepresentation.char_add_eq_of_isCompl hστ, Pi.add_apply, hn, hm,
    Finsupp.sum_add_index' (by simp) (by intros; push_cast; ring),
    Finsupp.sum_single_index (by simp)]
  simp

end Representation

namespace TauCeti

variable (T : ℝ) [hT : Fact (0 < T)]

include hT in
/-- **The Fourier monomials are linearly independent** as functions on the circle group: they are
pairwise distinct characters (`TauCeti.fourier_injective`), so this is Dedekind's lemma
`linearIndependent_monoidHom`. -/
theorem linearIndependent_fourier_toAdd :
    LinearIndependent ℂ fun (n : ℤ) (x : Multiplicative (AddCircle T)) =>
      AddCircle.fourier n x.toAdd := by
  have hinj : Function.Injective fun n : ℤ => (Units.coeHom ℂ).comp (fourierChar T n) := by
    intro m n h
    refine fourier_injective hT.out.ne' (ContinuousMap.ext fun x => ?_)
    simpa using DFunLike.congr_fun h (Multiplicative.ofAdd x)
  convert (linearIndependent_monoidHom (Multiplicative (AddCircle T)) ℂ).comp _ hinj using 1
  funext n x
  simp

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
  rw [← one_mul (LaurentPolynomial.T n), ← map_one LaurentPolynomial.C,
    ← LaurentPolynomial.single_eq_C_mul_T, laurentPolynomialToContRepRing,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AddMonoidAlgebra.lift_single, one_smul,
    fourierClassHom_apply, toAdd_ofAdd]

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
  have h0 := linearIndependent_iff.1 (linearIndependent_fourier_toAdd T)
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
    rw [← FDRep.character_ρ, hm, Finsupp.sum, Finsupp.sum, Finset.sum_apply]
    simp only [Pi.smul_apply, nsmul_eq_mul]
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
