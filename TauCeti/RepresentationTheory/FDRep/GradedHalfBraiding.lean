/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Center
public import TauCeti.RepresentationTheory.FDRep.TensorProduct
public import TauCeti.RepresentationTheory.Graded.Braiding

/-!
# Graded representations as objects of the Drinfeld centre

Let `X` be a finite-dimensional representation of a group `G` with a grading by `G` such that `h`
maps the part of degree `g` into the part of degree `h * g * h⁻¹`. Then `X` is an object of the
Drinfeld centre of `FDRep k G`: the half-braiding `X ⊗ U ⟶ U ⊗ X` sends `x ⊗ u` to `g u ⊗ x` for
`x` of degree `g`. Morphisms that preserve the degrees are morphisms of the centre. If `G` is
finite, all morphisms of the centre between such objects preserve the degrees.

The half-braiding has the direction of Mathlib's `CategoryTheory.HalfBraiding`. The half-braidings
of [egno15] have the opposite direction and correspond to the inverse, `u ⊗ x ↦ x ⊗ g⁻¹ u`.

The base may be any commutative ring, with `FDRep k G` the category of representations on finitely
generated modules.

## Main definitions

* `FDRep.gradedHalfBraiding`: the half-braiding.
* `FDRep.gradedCenterObj`: the object of the centre.
* `FDRep.gradedCenterObjHom`: the morphism of the centre given by a morphism preserving the degrees.

## Main results

* `FDRep.gradedBraidingIso_hom_hom_hom_hom`, `FDRep.gradedBraidingIso_inv_hom_hom_hom`: the
  underlying maps are `Representation.gradedBraiding` and its inverse.
* `FDRep.gradedBraidingIso_hom_tmul_of_mem`, `FDRep.gradedBraidingIso_inv_tmul_of_mem`: the values
  of the half-braiding and its inverse.
* `FDRep.gradedCenterObj_hom_mem`: for a finite group, morphisms of the centre preserve the degrees.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §§7.13–7.15
-/

public section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace FDRep

universe u v

variable {k : Type u} {G : Type v} [CommRing k] [Group G] [DecidableEq G]

/-- The braiding of a representation `X` past a representation `U`, for a grading of `X` by `G`
whose degrees are permuted by conjugation, as an isomorphism of `FDRep k G`. -/
noncomputable def gradedBraidingIso (X : FDRep k G) (𝒜 : G → Submodule k X)
    [DirectSum.Decomposition 𝒜]
    (h𝒜 : ∀ (h g : G) (x : X), x ∈ 𝒜 g → X.ρ h x ∈ 𝒜 (h * g * h⁻¹)) (U : FDRep k G) :
    X ⊗ U ≅ U ⊗ X :=
  LinearEquiv.toFDRepIso (X := X ⊗ U) (Y := U ⊗ X) (Representation.gradedBraiding U.ρ 𝒜)
    fun h z ↦ Representation.gradedBraiding_map U.ρ 𝒜 h𝒜 h z

variable (X : FDRep k G) (𝒜 : G → Submodule k X) [DirectSum.Decomposition 𝒜]
    (h𝒜 : ∀ (h g : G) (x : X), x ∈ 𝒜 g → X.ρ h x ∈ 𝒜 (h * g * h⁻¹))

/-- The underlying map of the braiding is `Representation.gradedBraiding`. -/
theorem gradedBraidingIso_hom_hom_hom_hom (U : FDRep k G) (z : X ⊗[k] U) :
    (gradedBraidingIso X 𝒜 h𝒜 U).hom.hom.hom.hom z = Representation.gradedBraiding U.ρ 𝒜 z := by
  rw [gradedBraidingIso]
  exact LinearEquiv.toFDRepIso_hom_hom_hom (X := X ⊗ U) (Y := U ⊗ X) _ _ z

/-- The underlying map of the inverse braiding is the inverse of
`Representation.gradedBraiding`. -/
theorem gradedBraidingIso_inv_hom_hom_hom (U : FDRep k G) (z : U ⊗[k] X) :
    (gradedBraidingIso X 𝒜 h𝒜 U).inv.hom.hom.hom z =
      (Representation.gradedBraiding U.ρ 𝒜).symm z := by
  obtain ⟨w, rfl⟩ := (Representation.gradedBraiding U.ρ 𝒜).surjective z
  rw [LinearEquiv.symm_apply_apply, ← gradedBraidingIso_hom_hom_hom_hom X 𝒜 h𝒜 U w,
    ← comp_hom_hom_hom_apply, Iso.hom_inv_id, Action.id_hom, FGModuleCat.hom_hom_id,
    LinearMap.id_apply]

/-- The braiding sends `x ⊗ u` to `g u ⊗ x` for `x` of degree `g`. -/
theorem gradedBraidingIso_hom_tmul_of_mem (U : FDRep k G) {g : G} {x : X} (hx : x ∈ 𝒜 g) (u : U) :
    (gradedBraidingIso X 𝒜 h𝒜 U).hom.hom.hom.hom (x ⊗ₜ[k] u) = U.ρ g u ⊗ₜ[k] x := by
  rw [gradedBraidingIso_hom_hom_hom_hom, Representation.gradedBraiding_tmul_of_mem U.ρ 𝒜 hx]

/-- The inverse of the braiding sends `u ⊗ x` to `x ⊗ g⁻¹ u` for `x` of degree `g`. -/
theorem gradedBraidingIso_inv_tmul_of_mem (U : FDRep k G) {g : G} {x : X} (hx : x ∈ 𝒜 g) (u : U) :
    (gradedBraidingIso X 𝒜 h𝒜 U).inv.hom.hom.hom (u ⊗ₜ[k] x) = x ⊗ₜ[k] U.ρ g⁻¹ u := by
  rw [gradedBraidingIso_inv_hom_hom_hom, Representation.gradedBraiding_symm_tmul_of_mem U.ρ 𝒜 hx]

include 𝒜 in
/-- Morphisms out of `X ⊗ U` agree if they agree on `x ⊗ u` for homogeneous `x`. -/
private theorem hom_ext_of_mem {U Y : FDRep k G} {f f' : X ⊗ U ⟶ Y}
    (h : ∀ (g : G) (x : X), x ∈ 𝒜 g → ∀ u : U,
      f.hom.hom.hom (x ⊗ₜ[k] u) = f'.hom.hom.hom (x ⊗ₜ[k] u)) : f = f' := by
  refine tensor_hom_ext fun x u ↦ ?_
  -- Compare the two maps `x ↦ f (x ⊗ u)`, which are linear on the carrier of `X`.
  let r (f : X ⊗ U ⟶ Y) : X →ₗ[k] Y := f.hom.hom.hom ∘ₗ (TensorProduct.mk k X U).flip u
  have H : r f = r f' :=
    DirectSum.decompose_lhom_ext 𝒜 fun g ↦ LinearMap.ext fun x ↦ h g x x.property u
  exact LinearMap.congr_fun H x

include 𝒜 in
/-- Morphisms out of `X ⊗ U ⊗ U'` agree if they agree on `x ⊗ (u ⊗ u')` for homogeneous `x`. -/
private theorem hom_ext_of_mem₂ {U U' Y : FDRep k G} {f f' : X ⊗ U ⊗ U' ⟶ Y}
    (h : ∀ (g : G) (x : X), x ∈ 𝒜 g → ∀ (u : U) (u' : U'),
      f.hom.hom.hom (x ⊗ₜ[k] (u ⊗ₜ[k] u')) = f'.hom.hom.hom (x ⊗ₜ[k] (u ⊗ₜ[k] u'))) : f = f' := by
  refine hom_ext_of_mem X 𝒜 fun g x hx w ↦ ?_
  -- Compare the two maps `w ↦ f (x ⊗ w)`, which are linear on `U ⊗[k] U'`.
  let r (f : X ⊗ U ⊗ U' ⟶ Y) : U ⊗[k] U' →ₗ[k] Y :=
    f.hom.hom.hom ∘ₗ TensorProduct.mk k X (U ⊗[k] U') x
  have H : r f = r f' := TensorProduct.ext' (h g x hx)
  exact LinearMap.congr_fun H w

/-- **The half-braiding of a graded representation.** For a grading of `X` by `G` whose degrees are
permuted by conjugation, `x ⊗ u ↦ g u ⊗ x` for `x` of degree `g` is natural and monoidal in `U`. -/
noncomputable def gradedHalfBraiding : HalfBraiding X where
  β := gradedBraidingIso X 𝒜 h𝒜
  monoidal U U' := by
    refine hom_ext_of_mem₂ X 𝒜 fun g x hx u u' ↦ ?_
    -- Evaluate the two associators and the two whiskered braidings on pure tensors.
    have h₁ : (α_ X U U').inv.hom.hom.hom (x ⊗ₜ[k] (u ⊗ₜ[k] u')) = (x ⊗ₜ[k] u) ⊗ₜ[k] u' := by simp
    have h₂ : ((gradedBraidingIso X 𝒜 h𝒜 U).hom ▷ U').hom.hom.hom ((x ⊗ₜ[k] u) ⊗ₜ[k] u') =
        (U.ρ g u ⊗ₜ[k] x) ⊗ₜ[k] u' := by
      rw [← gradedBraidingIso_hom_tmul_of_mem X 𝒜 h𝒜 U hx u]
      simp
    have h₃ : (α_ U X U').hom.hom.hom.hom ((U.ρ g u ⊗ₜ[k] x) ⊗ₜ[k] u') =
        U.ρ g u ⊗ₜ[k] (x ⊗ₜ[k] u') := by simp
    have h₄ : (U ◁ (gradedBraidingIso X 𝒜 h𝒜 U').hom).hom.hom.hom (U.ρ g u ⊗ₜ[k] (x ⊗ₜ[k] u')) =
        U.ρ g u ⊗ₜ[k] (U'.ρ g u' ⊗ₜ[k] x) := by
      rw [← gradedBraidingIso_hom_tmul_of_mem X 𝒜 h𝒜 U' hx u']
      simp
    have h₅ : (α_ U U' X).inv.hom.hom.hom (U.ρ g u ⊗ₜ[k] (U'.ρ g u' ⊗ₜ[k] x)) =
        (U.ρ g u ⊗ₜ[k] U'.ρ g u') ⊗ₜ[k] x := by simp
    have h₆ : (U ⊗ U').ρ g (u ⊗ₜ[k] u') = U.ρ g u ⊗ₜ[k] U'.ρ g u' := by
      rw [tensor_ρ]
      exact TensorProduct.map_tmul ..
    simp only [comp_hom_hom_hom_apply]
    rw [gradedBraidingIso_hom_tmul_of_mem X 𝒜 h𝒜 _ hx, h₁, h₂, h₃, h₄, h₅, h₆]
  naturality {U U'} f := by
    refine hom_ext_of_mem X 𝒜 fun g x hx u ↦ ?_
    have h₁ := gradedBraidingIso_hom_tmul_of_mem X 𝒜 h𝒜 U hx u
    have h₂ := gradedBraidingIso_hom_tmul_of_mem X 𝒜 h𝒜 U' hx (f.hom.hom.hom u)
    have h₃ := LinearMap.congr_fun (hom_hom_hom_comm f g) u
    rw [LinearMap.comp_apply, LinearMap.comp_apply] at h₃
    simp [h₁, h₂, h₃]

/-- The components of the half-braiding of a graded representation. -/
@[simp]
theorem gradedHalfBraiding_β (U : FDRep k G) :
    (gradedHalfBraiding X 𝒜 h𝒜).β U = gradedBraidingIso X 𝒜 h𝒜 U :=
  (rfl)

/-- **The object of the Drinfeld centre given by a graded representation** whose degrees are
permuted by conjugation. The definition is exposed because the types of morphisms of
the centre mention the underlying object. -/
@[expose] noncomputable def gradedCenterObj : Center (FDRep k G) :=
  ⟨X, gradedHalfBraiding X 𝒜 h𝒜⟩

/-- The underlying representation of `FDRep.gradedCenterObj`. -/
@[simp]
theorem gradedCenterObj_fst : (gradedCenterObj X 𝒜 h𝒜).1 = X :=
  rfl

/-- The half-braiding of `FDRep.gradedCenterObj`. -/
@[simp]
theorem gradedCenterObj_β (U : FDRep k G) :
    (gradedCenterObj X 𝒜 h𝒜).2.β U = gradedBraidingIso X 𝒜 h𝒜 U :=
  gradedHalfBraiding_β X 𝒜 h𝒜 U

variable {X} {Y : FDRep k G} (ℬ : G → Submodule k Y) [DirectSum.Decomposition ℬ]
    (hℬ : ∀ (h g : G) (y : Y), y ∈ ℬ g → Y.ρ h y ∈ ℬ (h * g * h⁻¹))

/-- The braiding is natural in `X` for morphisms that preserve the degrees. -/
private theorem whiskerRight_comp_gradedBraidingIso_hom (f : X ⟶ Y)
    (hf : ∀ g, ∀ x ∈ 𝒜 g, f.hom.hom.hom x ∈ ℬ g) (U : FDRep k G) :
    f ▷ U ≫ (gradedBraidingIso Y ℬ hℬ U).hom = (gradedBraidingIso X 𝒜 h𝒜 U).hom ≫ U ◁ f := by
  refine hom_ext_of_mem X 𝒜 fun g x hx u ↦ ?_
  have h₁ : (f ▷ U).hom.hom.hom (x ⊗ₜ[k] u) = f.hom.hom.hom x ⊗ₜ[k] u := by simp
  have h₂ : (U ◁ f).hom.hom.hom (U.ρ g u ⊗ₜ[k] x) = U.ρ g u ⊗ₜ[k] f.hom.hom.hom x := by simp
  rw [comp_hom_hom_hom_apply, comp_hom_hom_hom_apply, h₁,
    gradedBraidingIso_hom_tmul_of_mem X 𝒜 h𝒜 U hx,
    gradedBraidingIso_hom_tmul_of_mem Y ℬ hℬ U (hf g x hx), h₂]

/-- A morphism of representations that preserves the degrees is a morphism of the Drinfeld
centre. -/
noncomputable def gradedCenterObjHom (f : X ⟶ Y) (hf : ∀ g, ∀ x ∈ 𝒜 g, f.hom.hom.hom x ∈ ℬ g) :
    gradedCenterObj X 𝒜 h𝒜 ⟶ gradedCenterObj Y ℬ hℬ where
  f := f
  comm U := by
    rw [gradedCenterObj_β, gradedCenterObj_β]
    -- The underlying objects are `X` and `Y` by definition, see `gradedCenterObj_fst`.
    exact whiskerRight_comp_gradedBraidingIso_hom 𝒜 h𝒜 ℬ hℬ f hf U

/-- The underlying morphism of `FDRep.gradedCenterObjHom`. -/
@[simp]
theorem gradedCenterObjHom_f (f : X ⟶ Y) (hf : ∀ g, ∀ x ∈ 𝒜 g, f.hom.hom.hom x ∈ ℬ g) :
    (gradedCenterObjHom 𝒜 h𝒜 ℬ hℬ f hf).f = f :=
  (rfl)

/-- **Morphisms of the Drinfeld centre between graded representations preserve the degrees**, if the
group is finite. -/
theorem gradedCenterObj_hom_mem [Finite G]
    (f : gradedCenterObj X 𝒜 h𝒜 ⟶ gradedCenterObj Y ℬ hℬ) {g : G} {x : X} (hx : x ∈ 𝒜 g) :
    (f.f : X ⟶ Y).hom.hom.hom x ∈ ℬ g := by
  -- The underlying objects are `X` and `Y` by definition, see `gradedCenterObj_fst`.
  let f' : X ⟶ Y := f.f
  have hf (U : FDRep k G) : f' ▷ U ≫ (gradedBraidingIso Y ℬ hℬ U).hom =
      (gradedBraidingIso X 𝒜 h𝒜 U).hom ≫ U ◁ f' := by
    rw [← gradedCenterObj_β, ← gradedCenterObj_β]
    exact f.comm U
  -- Braid with the regular representation, whose basis separates the elements of the group.
  let e := ofShrinkEquiv (Representation.leftRegular k G)
  let U := ofShrink (Representation.leftRegular k G)
  let u : U := e.symm (.single 1 1)
  let φ : U →ₗ[k] k :=
    FunLike.evalLinearMap k (G →₀ k) g ∘ₗ (MonoidAlgebra.coeffLinearEquiv k).toLinearMap ∘ₗ
      e.toLinearMap
  have hφ (h : G) : φ (U.ρ h u) = if h = g then 1 else 0 := by
    have he : e (U.ρ h u) = Representation.leftRegular k G h (e u) :=
      Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap h u
    refine (congrArg (fun z ↦ z.coeff g) he).trans ?_
    simp [u, Finsupp.single_apply, eq_comm]
  let y : Y := f'.hom.hom.hom x
  have hc : (gradedBraidingIso Y ℬ hℬ U).hom.hom.hom.hom (y ⊗ₜ[k] u) = U.ρ g u ⊗ₜ[k] y := by
    have h := congrArg (fun t ↦ t.hom.hom.hom (x ⊗ₜ[k] u)) (hf U)
    have h₁ : (f' ▷ U).hom.hom.hom (x ⊗ₜ[k] u) = y ⊗ₜ[k] u := by simp [y]
    have h₂ : (U ◁ f').hom.hom.hom (U.ρ g u ⊗ₜ[k] x) = U.ρ g u ⊗ₜ[k] y := by simp [y]
    simp only [comp_hom_hom_hom_apply] at h
    rwa [gradedBraidingIso_hom_tmul_of_mem X 𝒜 h𝒜 U hx u, h₁, h₂] at h
  have hy := Representation.lid_rTensor_gradedBraiding_tmul U.ρ ℬ hφ y
  rw [← gradedBraidingIso_hom_hom_hom_hom Y ℬ hℬ U, hc, LinearMap.rTensor_tmul,
    TensorProduct.lid_tmul, hφ, ite_eq_left rfl, one_smul] at hy
  exact (congrArg (· ∈ ℬ g) hy).mpr (DirectSum.decompose ℬ y g).property

end FDRep
