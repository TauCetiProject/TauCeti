/-
Copyright (c) 2026 GromovWitten Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GromovWitten Contributors, Codex
-/
module

public import TauCeti.RingTheory.ReesAlgebra.Extended.Map
import TauCeti.Algebra.Polynomial.Laurent.Polynomial
import TauCeti.Algebra.Polynomial.Laurent.Coeff

/-!
# The closed subscheme in the affine deformation to the normal cone

The extended Rees algebra of the zero ideal is polynomial in the inverse Laurent
variable. Reducing the coefficients modulo the given ideal therefore gives a
surjective map to the polynomial ring of the closed subscheme.

Adapted from Paul-Lez/GromovWitten (Apache-2.0), revision
`f27f369076556f42df6f09bb02cdd802fc0bfa2f`,
`GromovWitten/AlgebraicGeometry/Cones/DeformationSpaceGeometry.lean`, lines 420–500.
-/

public section

open LaurentPolynomial

namespace Ideal.extendedReesAlgebra

variable {R : Type*} [CommRing R]

/-- For the zero ideal, the deformation parameter generates the extended Rees algebra. -/
noncomputable def polynomialEquivBot :
    Polynomial R ≃ₐ[R] (⊥ : Ideal R).extendedReesAlgebra :=
  AlgEquiv.ofBijective (aevalTInv ⊥) ⟨aevalTInv_injective _, fun f ↦ by
    obtain ⟨p, hp⟩ := (TauCeti.exists_toLaurent_eq_iff
      (p := invert (f : R[T;T⁻¹]))).mpr (fun n hn ↦ by
        rw [invert_apply]
        have h := mem_extendedReesAlgebra_iff.mp f.property (-n)
        rwa [bot_pow (by omega), Ideal.mem_bot] at h)
    exact ⟨p, Subtype.ext (by rw [coe_aevalTInv, hp, involutive_invert _])⟩⟩

/-- The polynomial equivalence evaluates at the deformation parameter. -/
@[simp]
theorem polynomialEquivBot_apply (p : Polynomial R) :
    polynomialEquivBot p = aevalTInv ⊥ p :=
  AlgEquiv.ofBijective_apply _ _ _

/-- Evaluation at the deformation parameter is cancelled by the inverse equivalence. -/
@[simp]
theorem polynomialEquivBot_symm_aevalTInv (p : Polynomial R) :
    polynomialEquivBot.symm (aevalTInv ⊥ p) = p := by
  rw [← polynomialEquivBot_apply, AlgEquiv.symm_apply_apply]

/-- Evaluating the polynomial recovered by the inverse equivalence returns the original
extended Rees element. -/
@[simp]
theorem aevalTInv_polynomialEquivBot_symm (f : (⊥ : Ideal R).extendedReesAlgebra) :
    aevalTInv ⊥ (polynomialEquivBot.symm f) = f := by
  rw [← polynomialEquivBot_apply, AlgEquiv.apply_symm_apply]

/-- The inverse polynomial equivalence reads the Laurent coefficient of degree `-n`. -/
@[simp]
theorem coeff_polynomialEquivBot_symm (f : (⊥ : Ideal R).extendedReesAlgebra) (n : ℕ) :
    (polynomialEquivBot.symm f).coeff n = (f : R[T;T⁻¹]).coeff (-(n : ℤ)) := by
  have h := congrArg (fun x : (⊥ : Ideal R).extendedReesAlgebra ↦
    (x : R[T;T⁻¹]).coeff (-(n : ℤ))) (aevalTInv_polynomialEquivBot_symm f)
  rw [coe_aevalTInv, invert_apply, neg_neg, coeff_toLaurent_natCast] at h
  exact h

/-- The inverse equivalence sends the parameter to the polynomial variable. -/
@[simp]
theorem polynomialEquivBot_symm_tInv :
    polynomialEquivBot.symm (tInv (⊥ : Ideal R)) = Polynomial.X := by
  rw [← aevalTInv_X, polynomialEquivBot_symm_aevalTInv]

variable (I : Ideal R)

/-- The coordinate ring map of the constant family of the closed subscheme in the
affine deformation, obtained by reducing coefficients modulo the ideal. -/
noncomputable def closedFamilyMap :
    I.extendedReesAlgebra →+* Polynomial (R ⧸ I) :=
  polynomialEquivBot.symm.toRingHom.comp
    (map (Ideal.Quotient.mk I) (J := ⊥)
      (by rw [← RingHom.ker_eq_comap_bot]; exact Ideal.mk_ker.ge))

/-- The closed-family map is coefficient comparison followed by the inverse polynomial
equivalence for the zero ideal. -/
theorem closedFamilyMap_def :
    closedFamilyMap I = polynomialEquivBot.symm.toRingHom.comp
      (map (Ideal.Quotient.mk I) (J := ⊥)
        (by rw [← RingHom.ker_eq_comap_bot]; exact Ideal.mk_ker.ge)) :=
  (rfl)

/-- The constant family is cut out by a surjective ring map. -/
theorem closedFamilyMap_surjective : Function.Surjective (closedFamilyMap I) :=
  polynomialEquivBot.symm.surjective.comp
    (map_surjective _ _ Ideal.Quotient.mk_surjective bot_le)

/-- The closed family respects the coordinate on the parameter line. -/
@[simp]
theorem closedFamilyMap_comp_aevalTInv :
    (closedFamilyMap I).comp (aevalTInv I) =
      Polynomial.mapRingHom (Ideal.Quotient.mk I) := by
  rw [closedFamilyMap_def, RingHom.comp_assoc, map_aevalTInv]
  apply RingHom.ext
  intro p
  simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom]
  exact polynomialEquivBot_symm_aevalTInv _

/-- Evaluation at the deformation parameter followed by the closed-family map reduces the
polynomial coefficients modulo the ideal. -/
@[simp]
theorem closedFamilyMap_aevalTInv (p : Polynomial R) :
    closedFamilyMap I (aevalTInv I p) = p.map (Ideal.Quotient.mk I) :=
  RingHom.congr_fun (closedFamilyMap_comp_aevalTInv I) p

/-- The closed-family map reduces the Laurent coefficient of degree `-n` modulo the ideal. -/
@[simp]
theorem coeff_closedFamilyMap (f : I.extendedReesAlgebra) (n : ℕ) :
    (closedFamilyMap I f).coeff n = Ideal.Quotient.mk I ((f : R[T;T⁻¹]).coeff (-(n : ℤ))) := by
  rw [closedFamilyMap_def, RingHom.comp_apply]
  change (polynomialEquivBot.symm _).coeff n = _
  rw [coeff_polynomialEquivBot_symm, coe_map, AddMonoidAlgebra.coeff_mapRingHom]

/-- The defining ideal of the closed family consists of the extended Rees elements whose
nonpositive Laurent coefficients belong to `I`. The positive coefficients already belong
to `I` by the extended Rees condition. -/
theorem mem_ker_closedFamilyMap_iff {f : I.extendedReesAlgebra} :
    f ∈ RingHom.ker (closedFamilyMap I) ↔
      ∀ n : ℕ, (f : R[T;T⁻¹]).coeff (-(n : ℤ)) ∈ I := by
  rw [RingHom.mem_ker]
  constructor
  · intro h n
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← coeff_closedFamilyMap, h, Polynomial.coeff_zero]
  · intro h
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro n
    rw [coeff_closedFamilyMap, Polynomial.coeff_zero, Ideal.Quotient.eq_zero_iff_mem]
    exact h n

/-- The constant family has the same deformation parameter. -/
@[simp]
theorem closedFamilyMap_tInv : closedFamilyMap I (tInv I) = Polynomial.X := by
  rw [closedFamilyMap_def, RingHom.comp_apply, map_tInv]
  exact polynomialEquivBot_symm_tInv

/-- Embedded constants map to their residue classes. -/
@[simp]
theorem closedFamilyMap_algebraMap (r : R) :
    closedFamilyMap I (algebraMap R I.extendedReesAlgebra r) =
      Polynomial.C (Ideal.Quotient.mk I r) := by
  rw [closedFamilyMap_def, RingHom.comp_apply, map_algebraMap, Polynomial.C_eq_algebraMap]
  exact polynomialEquivBot.symm.commutes _

end Ideal.extendedReesAlgebra
