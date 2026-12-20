/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Content.DividedPower.Decomposition
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Content.DividedPower.Pairing
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Content.Induction.Pairing
public import TauCeti.Algebra.NilHecke.Coinvariant.Dimension

/-!
# Quantum factorials in cyclotomic induction on projective classes

Induction with a block of `m` strands of colour `i` acts on the Laurent Grothendieck group
as `[m]ᵢ!` times normalized divided-power induction. The equality holds integrally over
`ℤ[q,q⁻¹]`, over every commutative coefficient ring with homogeneous parameters. In particular,
it requires neither division by the quantum factorial nor torsion-freeness of the group.

The first formula records the individual Artin-monomial shifts of the decomposition. The
second identifies their sum with the quantum factorial after the substitution `q ↦ q^(dᵢ)`.
Together with the identification of iterated one-strand induction with block induction, this
is the divided-power relation for the lowering operators on projective classes.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.2, for the nilHecke decomposition and quantum factorial multiplicities.
* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §6, for normalized cyclotomic divided powers.
-/

public section

noncomputable section

open CategoryTheory LaurentPolynomial

namespace TauCeti.KLR.CyclotomicQuiverHeckeAlgebra

universe u₁ u₂

variable {I : Type u₁} {k : Type u₂} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) [Fact P.IsHomogeneous]
  (Λ : I → ℕ) (β : I →₀ ℕ) (i : I) (m : ℕ)

/-- Block induction on projective classes is the sum of the Artin-monomial shifts of
normalized divided-power induction. -/
theorem gradedInductionK0_eq_sum_T_smul_gradedDividedPowerInductionK0 :
    gradedInductionK0 P Λ β (Finsupp.single i m) =
      (∑ a : ArtinExponent (Finsupp.single i m).degree,
        (T ((A.symmetrizer i : ℤ) * (m.choose 2 - 2 * ∑ r, (a r : ℤ))) : LaurentPolynomial ℤ)) •
          gradedDividedPowerInductionK0 P Λ β i m := by
  classical
  apply LaurentK0.hom_ext
  intro X
  obtain ⟨E, -⟩ := exists_iso_directSumObj_gradedDividedPowerInductionFunctor.{u₁, u₂, max u₁ u₂}
    P Λ β i m
  let Y := (gradedDividedPowerInductionFunctor P Λ β i m).obj X.obj
  have hY : gradedFiniteProjectiveModules _ Y :=
    gradedFiniteProjectiveModules_gradedDividedPowerInductionFunctor_obj P Λ β i m X
  let s (a : ArtinExponent (Finsupp.single i m).degree) : ℤ :=
    (A.symmetrizer i : ℤ) * (m.choose 2 - 2 * ∑ r, (a r : ℤ))
  have hsum := gradedFiniteProjectiveModules_directSumObj (fun a ↦ Y.shiftObj (s a))
    (fun a ↦ gradedFiniteProjectiveModules_shiftObj hY (s a))
  rw [gradedInductionK0, IsIdempotentElem.gradedFiniteProjectiveModulesK0Induction_of,
    LaurentK0.of_congr.{max u₁ u₂} _ (ObjectProperty.isoMk _ (E X.obj) :
      _ ≅ ⟨GradedModuleCat.directSumObj (fun a ↦ Y.shiftObj (s a)), hsum⟩),
    laurentK0_projective_of_directSumObj _
      (fun a ↦ gradedFiniteProjectiveModules_shiftObj hY (s a)),
    LinearMap.smul_apply, gradedDividedPowerInductionK0_of, Finset.sum_smul]
  exact Finset.sum_congr rfl fun a _ ↦ laurentK0_projective_of_shiftObj ⟨Y, hY⟩ (s a)

/-- **The integral quantum-factorial relation for cyclotomic induction.** Block induction
along `mαᵢ` is `[m]ᵢ!` times normalized divided-power induction on projective classes.
The exponent map in `mapDomainRingHom` substitutes `q^(dᵢ)` for `q`. -/
theorem gradedInductionK0_eq_mapDomainRingHom_laurentQuantumFactorial_smul :
    gradedInductionK0 P Λ β (Finsupp.single i m) =
      AddMonoidAlgebra.mapDomainRingHom ℤ (AddMonoidHom.mulRight (A.symmetrizer i : ℤ))
        (laurentQuantumFactorial m) • gradedDividedPowerInductionK0 P Λ β i m := by
  rw [gradedInductionK0_eq_sum_T_smul_gradedDividedPowerInductionK0]
  congr 1
  rw [Finsupp.degree_single]
  have h := congrArg
    (AddMonoidAlgebra.mapDomainRingHom ℤ (AddMonoidHom.mulRight (A.symmetrizer i : ℤ)))
    (congrArg (invert (R := ℤ)) (NilHeckeAlgebra.sum_T_artinExponent_degree m))
  have hT (n : ℤ) :
      AddMonoidAlgebra.mapDomainRingHom ℤ (AddMonoidHom.mulRight (A.symmetrizer i : ℤ))
        (T n) = T (n * (A.symmetrizer i : ℤ)) := by
    simp only [T, AddMonoidAlgebra.mapDomainRingHom_apply,
      AddMonoidAlgebra.mapDomain_single, AddMonoidHom.mulRight_apply]
  simp only [map_sum, invert_T, invert_laurentQuantumFactorial, hT] at h
  rw [← h]
  exact Finset.sum_congr rfl fun a _ ↦ congrArg T (by ring)

end TauCeti.KLR.CyclotomicQuiverHeckeAlgebra
