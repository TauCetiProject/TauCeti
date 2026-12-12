/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.RingTheory.Extension.Presentation.Core
public import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Finitely generated models of finitely presented algebras

A finitely presented algebra over `A` is obtained by base change from a finitely presented
algebra over a finitely generated `R`-subalgebra of `A`. This is the affine approximation
step for spreading out finitely presented algebras. For `R = ℤ`, finite generation makes
the coefficient subalgebra Noetherian by the Hilbert basis theorem.

* `Algebra.FinitePresentation.exists_subalgebra_fg_isPushout_and_subset_range` also lifts a
  prescribed finite set of elements to the model.
* `Algebra.FinitePresentation.exists_isNoetherianRing_and_eq_one_tmul` lifts a finite family
  to a model over a Noetherian ring.

The coefficient-model argument adapts
`Algebra.IsStandardSmoothOfRelativeDimension.exists_subalgebra_fg` from
`Mathlib.RingTheory.Smooth.NoetherianDescent` (Judith Ludwig and Christian Merten) to
finitely presented algebras. It uses `Algebra.Presentation.ModelOfHasCoeffs` and
`Algebra.Presentation.tensorModelOfHasCoeffsEquiv`.

## References

* The Stacks Project, Tags 00R0 and 05N9.
-/

public noncomputable section

universe u

open TensorProduct MvPolynomial

namespace Algebra.FinitePresentation

/-- A finitely presented algebra and any finite set of its elements descend to a finitely
 generated coefficient subalgebra. The selected elements lie in the image of the model. -/
theorem exists_subalgebra_fg_isPushout_and_subset_range
    (R : Type*) [CommRing R] (A : Type u) (B : Type*) [CommRing A] [CommRing B]
    [Algebra R A] [Algebra A B] [Algebra.FinitePresentation A B] (s : Finset B) :
    ∃ (A₀ : Subalgebra R A) (B₀ : Type u) (_ : CommRing B₀) (_ : Algebra A₀ B₀)
      (_ : Algebra B₀ B) (_ : IsScalarTower A₀ B₀ B),
      A₀.FG ∧ Algebra.FinitePresentation A₀ B₀ ∧ Algebra.IsPushout A₀ A B₀ B ∧
        (s : Set B) ⊆ Set.range (algebraMap B₀ B) := by
  classical
  let P := Presentation.ofFinitePresentation A B
  choose Q hQ using P.aeval_val_surjective
  let T : Finset A := s.biUnion fun b ↦ (Q b).coeffs
  let A₀ : Subalgebra R A := Algebra.adjoin R (P.coeffs ∪ (T : Set A))
  have hA₀ : A₀.FG := Subalgebra.fg_def.mpr
    ⟨_, P.finite_coeffs.union T.finite_toSet, rfl⟩
  have : P.HasCoeffs A₀ := ⟨by
    rw [Subalgebra.setRange_algebraMap]
    exact (Set.subset_union_left).trans Algebra.subset_adjoin⟩
  let B₀ := P.ModelOfHasCoeffs A₀
  let e := P.tensorModelOfHasCoeffsEquiv A₀
  let f : B₀ →ₐ[A₀] B :=
    (e.toAlgHom.restrictScalars A₀).comp Algebra.TensorProduct.includeRight
  let _ : Algebra B₀ B := f.toRingHom.toAlgebra
  have : IsScalarTower A₀ B₀ B := .of_algebraMap_eq fun x ↦ (f.commutes x).symm
  refine ⟨A₀, B₀, inferInstance, inferInstance, inferInstance, inferInstance, hA₀,
    inferInstance, ⟨IsBaseChange.of_equiv e.toLinearEquiv fun _ ↦ rfl⟩, ?_⟩
  intro b hb
  have hcoeff : ((Q b).coeffs : Set A) ⊆ A₀ := by
    intro a ha
    exact Algebra.subset_adjoin (Or.inr (Finset.mem_biUnion.mpr ⟨b, hb, ha⟩))
  obtain ⟨q, hq⟩ : Q b ∈ Set.range (MvPolynomial.map (algebraMap A₀ A)) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    exact fun a ha ↦ ⟨⟨a, hcoeff ha⟩, rfl⟩
  refine ⟨Ideal.Quotient.mk _ q, ?_⟩
  -- The model algebra map is the right tensor inclusion followed by `e`.
  change e (1 ⊗ₜ Ideal.Quotient.mk _ q) = b
  rw [← hQ b, ← hq, MvPolynomial.aeval_map_algebraMap,
    ← P.tensorModelOfHasCoeffsEquiv_symm_tmul A₀]
  exact e.apply_symm_apply _

/-- A finitely presented algebra and a finite family of its elements descend to a noetherian
model. -/
theorem exists_isNoetherianRing_and_eq_one_tmul {A : Type u} {B ι : Type*}
    [CommRing A] [CommRing B] [Algebra A B] [Algebra.FinitePresentation A B]
    [Finite ι] (v : ι → B) :
    ∃ (R₀ : Type u) (_ : CommRing R₀) (_ : IsNoetherianRing R₀) (_ : Algebra R₀ A)
      (S₀ : Type u) (_ : CommRing S₀) (_ : Algebra R₀ S₀) (_ : Algebra.FiniteType R₀ S₀)
      (e : A ⊗[R₀] S₀ ≃ₐ[A] B) (v₀ : ι → S₀), ∀ i, e (1 ⊗ₜ v₀ i) = v i := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  obtain ⟨R₀, S₀, _, _, _, _, hR₀, _, _, hmem⟩ :=
    exists_subalgebra_fg_isPushout_and_subset_range ℤ A B (Finset.univ.image v)
  have : Algebra.FiniteType ℤ R₀ := (Subalgebra.fg_iff_finiteType R₀).mp hR₀
  have : IsNoetherianRing R₀ := Algebra.FiniteType.isNoetherianRing ℤ R₀
  have hlift (i : ι) : v i ∈ Set.range (algebraMap S₀ B) :=
    hmem (Finset.mem_image_of_mem v (Finset.mem_univ i))
  choose v₀ hv₀ using hlift
  refine ⟨R₀, inferInstance, inferInstance, inferInstance, S₀, inferInstance, inferInstance,
    inferInstance, Algebra.IsPushout.equiv R₀ A S₀ B, v₀, ?_⟩
  intro i
  simpa only [Algebra.IsPushout.equiv_tmul, map_one, one_mul] using hv₀ i

end Algebra.FinitePresentation
