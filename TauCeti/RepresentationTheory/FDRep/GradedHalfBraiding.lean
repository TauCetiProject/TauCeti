/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Center.Basic
public import TauCeti.RepresentationTheory.FDRep.Basic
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
* `FDRep.gradedCenter`: the object of the centre.
* `FDRep.gradedCenterHom`: the morphism of the centre given by a morphism preserving the degrees.

## Main results

* `FDRep.gradedBraidingIso_hom_tmul_of_mem`, `FDRep.gradedBraidingIso_inv_tmul_of_mem`: the values
  of the half-braiding and its inverse.
* `FDRep.gradedCenter_hom_mem`: for a finite group, morphisms of the centre preserve the degrees.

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

/-- The braiding sends `x ⊗ u` to `g u ⊗ x` for `x` of degree `g`. -/
theorem gradedBraidingIso_hom_tmul_of_mem (U : FDRep k G) {g : G} {x : X} (hx : x ∈ 𝒜 g) (u : U) :
    (gradedBraidingIso X 𝒜 h𝒜 U).hom.hom.hom.hom (x ⊗ₜ[k] u) = U.ρ g u ⊗ₜ[k] x :=
  (LinearEquiv.toFDRepIso_hom_hom_hom _ _ _).trans
    (Representation.gradedBraiding_tmul_of_mem U.ρ 𝒜 hx u)

/-- The inverse of the braiding sends `u ⊗ x` to `x ⊗ g⁻¹ u` for `x` of degree `g`. -/
theorem gradedBraidingIso_inv_tmul_of_mem (U : FDRep k G) {g : G} {x : X} (hx : x ∈ 𝒜 g) (u : U) :
    (gradedBraidingIso X 𝒜 h𝒜 U).inv.hom.hom.hom (u ⊗ₜ[k] x) = x ⊗ₜ[k] U.ρ g⁻¹ u := by
  have h := gradedBraidingIso_hom_tmul_of_mem X 𝒜 h𝒜 U hx (U.ρ g⁻¹ u)
  rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self] at h
  rw [← h, ← comp_hom_hom_hom_apply, Iso.hom_inv_id, Action.id_hom, FGModuleCat.hom_hom_id,
    LinearMap.id_apply]

include 𝒜 in
/-- Morphisms out of `X ⊗ U` agree if they agree on `x ⊗ u` for homogeneous `x`. -/
private theorem hom_ext_of_mem {U Y : FDRep k G} {f f' : X ⊗ U ⟶ Y}
    (h : ∀ (g : G) (x : X), x ∈ 𝒜 g → ∀ u : U,
      f.hom.hom.hom (x ⊗ₜ[k] u) = f'.hom.hom.hom (x ⊗ₜ[k] u)) : f = f' := by
  ext z
  induction z using TensorProduct.inductionOn (R := k) (M := X) (N := U) with
  | add z z' hz hz' => exact (map_add _ _ _).trans ((congrArg₂ _ hz hz').trans (map_add _ _ _).symm)
  | tmul x u =>
    induction x using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => rw [TensorProduct.zero_tmul]; exact (map_zero _).trans (map_zero _).symm
    | homogeneous x => exact h _ x x.property u
    | add x y hx hy =>
      rw [TensorProduct.add_tmul]
      exact (map_add _ _ _).trans ((congrArg₂ _ hx hy).trans (map_add _ _ _).symm)

/-- **The half-braiding of a graded representation.** For a grading of `X` by `G` whose degrees are
permuted by conjugation, `x ⊗ u ↦ g u ⊗ x` for `x` of degree `g` is natural and monoidal in `U`. -/
noncomputable def gradedHalfBraiding : HalfBraiding X where
  β := gradedBraidingIso X 𝒜 h𝒜
  monoidal U U' := by
    refine hom_ext_of_mem X 𝒜 fun g x hx w ↦ ?_
    rw [gradedBraidingIso_hom_tmul_of_mem X 𝒜 h𝒜 _ hx]
    induction w using TensorProduct.inductionOn with
    | tmul u u' =>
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
      simp only [comp_hom_hom_hom_apply]
      rw [h₁, h₂, h₃, h₄, h₅, tensor_ρ]
      -- The diagonal action on a pure tensor, as in `TensorProduct.map_tmul`.
      rfl
    | add w w' hw hw' =>
      rw [map_add, TensorProduct.add_tmul, TensorProduct.tmul_add, hw, hw']
      exact (map_add _ _ _).symm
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
@[expose] noncomputable def gradedCenter : Center (FDRep k G) :=
  ⟨X, gradedHalfBraiding X 𝒜 h𝒜⟩

variable {X} {Y : FDRep k G} (ℬ : G → Submodule k Y) [DirectSum.Decomposition ℬ]
    (hℬ : ∀ (h g : G) (y : Y), y ∈ ℬ g → Y.ρ h y ∈ ℬ (h * g * h⁻¹))

/-- A morphism of representations that preserves the degrees is a morphism of the Drinfeld
centre. -/
noncomputable def gradedCenterHom (f : X ⟶ Y) (hf : ∀ g, ∀ x ∈ 𝒜 g, f.hom.hom.hom x ∈ ℬ g) :
    gradedCenter X 𝒜 h𝒜 ⟶ gradedCenter Y ℬ hℬ where
  f := f
  comm U := by
    refine hom_ext_of_mem X 𝒜 fun g x hx u ↦ ?_
    refine (comp_hom_hom_hom_apply _ _ _).trans (Eq.trans ?_ (comp_hom_hom_hom_apply _ _ _).symm)
    refine (gradedBraidingIso_hom_tmul_of_mem Y ℬ hℬ U (hf g x hx) u).trans ?_
    exact (congrArg (U ◁ f).hom.hom.hom (gradedBraidingIso_hom_tmul_of_mem X 𝒜 h𝒜 U hx u)).symm

/-- The underlying morphism of `FDRep.gradedCenterHom`. -/
@[simp]
theorem gradedCenterHom_f (f : X ⟶ Y) (hf : ∀ g, ∀ x ∈ 𝒜 g, f.hom.hom.hom x ∈ ℬ g) :
    (gradedCenterHom 𝒜 h𝒜 ℬ hℬ f hf).f = f :=
  (rfl)

/-- **Morphisms of the Drinfeld centre between graded representations preserve the degrees**, if the
group is finite. -/
theorem gradedCenter_hom_mem [Finite G] (f : gradedCenter X 𝒜 h𝒜 ⟶ gradedCenter Y ℬ hℬ) {g : G}
    {x : X} (hx : x ∈ 𝒜 g) : (f.f : X ⟶ Y).hom.hom.hom x ∈ ℬ g := by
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
  let y : Y := (f.f : X ⟶ Y).hom.hom.hom x
  have hc : (gradedBraidingIso Y ℬ hℬ U).hom.hom.hom.hom (y ⊗ₜ[k] u) = U.ρ g u ⊗ₜ[k] y :=
    (congrArg (fun t ↦ t.hom.hom.hom (x ⊗ₜ[k] u)) (f.comm U)).trans
      (congrArg ((U ◁ (f.f : X ⟶ Y)).hom.hom.hom)
        (gradedBraidingIso_hom_tmul_of_mem X 𝒜 h𝒜 U hx u))
  have hy := Representation.lid_rTensor_gradedBraiding_tmul U.ρ ℬ hφ y
  rw [(LinearEquiv.toFDRepIso_hom_hom_hom _ _ _).symm.trans hc, LinearMap.rTensor_tmul,
    TensorProduct.lid_tmul, hφ, ite_eq_left rfl, one_smul] at hy
  exact (congrArg (· ∈ ℬ g) hy).mpr (DirectSum.decompose ℬ y g).property

end FDRep
