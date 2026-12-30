/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.GradedCochainComplex
public import TauCeti.RingTheory.Kaehler.DeRham.Basic

/-!
# The algebraic de Rham complex as a cochain complex of modules

For a tower of commutative rings `k → R → S`, this file packages the algebraic de Rham complex of
`S` over `R` as a `ℤ`-graded cochain complex of `k`-modules.

## Main definitions

* `TauCeti.KaehlerDeRham.cochainComplexRestrictScalars`: the de Rham complex of `S` over `R` as a
  complex of `k`-modules.
* `TauCeti.KaehlerDeRham.cochainComplexRestrictScalarsMap`: pullback as a map of these complexes.
-/

public section

noncomputable section

open TauCeti TauCeti.KaehlerDeRham

universe uk uR u

variable (k : Type uk) (R : Type uR) (S : Type u) [CommRing k] [CommRing R] [CommRing S]
  [Algebra k R] [Algebra k S] [Algebra R S] [IsScalarTower k R S]

/-- The algebraic de Rham complex of `S` over `R`, as a complex of `k`-modules. The elements of its
terms are described by `TauCeti.gradedCochainComplexXEquiv`. -/
abbrev TauCeti.KaehlerDeRham.cochainComplexRestrictScalars : CochainComplex (ModuleCat.{u} k) ℤ :=
  gradedCochainComplex
    (fun p ↦ (ExteriorAlgebra.restrictScalarsIntegerGrading R S Ω[S⁄R] p).restrictScalars k)
    ((extDeriv R S).restrictScalars k)
    (LinearMap.isHomogeneous_def.mpr fun _ _ hx ↦ (isDGAlgebra R S).map_mem hx)
    fun _ x ↦ extDeriv_extDeriv x.val

namespace TauCeti.KaehlerDeRham

open CategoryTheory

variable {R S} {B C : Type u} [CommRing B] [CommRing C] [Algebra k B] [Algebra k C]
  [Algebra R B] [Algebra R C] [IsScalarTower k R B] [IsScalarTower k R C]

/-- Pullback of relative forms along an algebra map, as a cochain map over the smaller
ring `k`. These are the restriction maps for local lifts of base derivations. -/
noncomputable def cochainComplexRestrictScalarsMap (f : S →ₐ[R] B) :
    cochainComplexRestrictScalars k R S ⟶ cochainComplexRestrictScalars k R B :=
  gradedCochainComplexHom ((map f).toGradedAlgHom.toAlgHom.toLinearMap.restrictScalars k)
    (by simpa only [LinearMap.isHomogeneous_def, Submodule.restrictScalars_mem] using
      (map f).toGradedAlgHom.isHomogeneous_toLinearMap.restrictScalars k)
    fun _ x ↦ (map f).map_d x

/-- Evaluation of pullback on homogeneous forms. -/
@[simp]
theorem cochainComplexRestrictScalarsMap_f_apply (f : S →ₐ[R] B) (p : ℤ)
    (x : (cochainComplexRestrictScalars k R S).X p) :
    (gradedCochainComplexXEquiv p (((cochainComplexRestrictScalarsMap k f).f p).hom x) :
      ExteriorAlgebra B Ω[B⁄R]) = map f (gradedCochainComplexXEquiv p x) :=
  gradedCochainComplexXEquiv_gradedCochainComplexHom_f_apply _ _ _ p x

/-- Defining formula on a form transported into the source complex. -/
@[simp]
theorem cochainComplexRestrictScalarsMap_symm_apply (f : S →ₐ[R] B) (p : ℤ)
    (x : (ExteriorAlgebra.restrictScalarsIntegerGrading R S Ω[S⁄R] p).restrictScalars k) :
    ((cochainComplexRestrictScalarsMap k f).f p).hom
        ((gradedCochainComplexXEquiv (R := k) p).symm x) =
      (gradedCochainComplexXEquiv (R := k) p).symm (⟨map f x.val, (map f).map_mem x.property⟩ :
        (ExteriorAlgebra.restrictScalarsIntegerGrading R B Ω[B⁄R] p).restrictScalars k) := by
  apply (gradedCochainComplexXEquiv p).injective
  apply Subtype.ext
  simp

/-- The pullback is determined by its values on homogeneous forms. -/
theorem cochainComplexRestrictScalarsMap_eq_iff (f : S →ₐ[R] B)
    (g : cochainComplexRestrictScalars k R S ⟶ cochainComplexRestrictScalars k R B) :
    cochainComplexRestrictScalarsMap k f = g ↔ ∀ p x,
      (gradedCochainComplexXEquiv p ((g.f p).hom x) : ExteriorAlgebra B Ω[B⁄R]) =
        map f (gradedCochainComplexXEquiv p x) := by
  constructor
  · rintro rfl
    exact cochainComplexRestrictScalarsMap_f_apply k f
  · intro h
    exact gradedCochainComplex_hom_ext fun p x ↦
      (cochainComplexRestrictScalarsMap_f_apply k f p x).trans (h p x).symm

/-- Pullback along the identity acts as the identity. -/
@[simp]
theorem cochainComplexRestrictScalarsMap_id :
    cochainComplexRestrictScalarsMap k (AlgHom.id R S) = 𝟙 _ := by
  rw [cochainComplexRestrictScalarsMap_eq_iff]
  intro p x
  simp

/-- Pullback respects composition. -/
@[simp]
theorem cochainComplexRestrictScalarsMap_comp (g : B →ₐ[R] C) (f : S →ₐ[R] B) :
    cochainComplexRestrictScalarsMap k (g.comp f) =
      cochainComplexRestrictScalarsMap k f ≫ cochainComplexRestrictScalarsMap k g := by
  rw [cochainComplexRestrictScalarsMap_eq_iff]
  intro p x
  simp

/-- An `R`-algebra equivalence induces an isomorphism of restricted-scalar de Rham cochain
complexes. -/
noncomputable def cochainComplexRestrictScalarsIso (e : S ≃ₐ[R] B) :
    cochainComplexRestrictScalars k R S ≅ cochainComplexRestrictScalars k R B where
  hom := cochainComplexRestrictScalarsMap k e.toAlgHom
  inv := cochainComplexRestrictScalarsMap k e.symm.toAlgHom
  hom_inv_id := by
    rw [← cochainComplexRestrictScalarsMap_comp, AlgEquiv.symm_comp,
      cochainComplexRestrictScalarsMap_id]
  inv_hom_id := by
    rw [← cochainComplexRestrictScalarsMap_comp, AlgEquiv.comp_symm,
      cochainComplexRestrictScalarsMap_id]

/-- The forward morphism of `cochainComplexRestrictScalarsIso k e` is
`cochainComplexRestrictScalarsMap k e.toAlgHom`. -/
@[simp]
theorem cochainComplexRestrictScalarsIso_hom (e : S ≃ₐ[R] B) :
    (cochainComplexRestrictScalarsIso k e).hom = cochainComplexRestrictScalarsMap k e.toAlgHom :=
  (rfl)

/-- The inverse morphism of `cochainComplexRestrictScalarsIso k e` is
`cochainComplexRestrictScalarsMap k e.symm.toAlgHom`. -/
@[simp]
theorem cochainComplexRestrictScalarsIso_inv (e : S ≃ₐ[R] B) :
    (cochainComplexRestrictScalarsIso k e).inv =
      cochainComplexRestrictScalarsMap k e.symm.toAlgHom :=
  (rfl)

/-- The identity algebra equivalence induces the identity isomorphism of de Rham complexes. -/
@[simp]
theorem cochainComplexRestrictScalarsIso_refl :
    cochainComplexRestrictScalarsIso k (AlgEquiv.refl : S ≃ₐ[R] S) =
      Iso.refl (cochainComplexRestrictScalars k R S) := by
  ext : 1
  exact cochainComplexRestrictScalarsMap_id k

/-- Reversing an algebra equivalence reverses the induced isomorphism of de Rham complexes. -/
@[simp]
theorem cochainComplexRestrictScalarsIso_symm (e : S ≃ₐ[R] B) :
    cochainComplexRestrictScalarsIso k e.symm = (cochainComplexRestrictScalarsIso k e).symm := by
  ext : 1
  exact cochainComplexRestrictScalarsIso_hom k e.symm

/-- Composing algebra equivalences composes the induced isomorphisms of de Rham complexes. -/
@[simp]
theorem cochainComplexRestrictScalarsIso_trans (e₁ : S ≃ₐ[R] B) (e₂ : B ≃ₐ[R] C) :
    cochainComplexRestrictScalarsIso k (e₁.trans e₂) =
      cochainComplexRestrictScalarsIso k e₁ ≪≫ cochainComplexRestrictScalarsIso k e₂ := by
  ext : 1
  exact cochainComplexRestrictScalarsMap_comp k e₂.toAlgHom e₁.toAlgHom

end TauCeti.KaehlerDeRham

end
