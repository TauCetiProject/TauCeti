/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.Representation.NilpotentLocus.Equations
public import TauCeti.AlgebraicGeometry.AffineSpace.Linear
import TauCeti.RingTheory.MvPolynomial.Ideal

/-!
# The nilpotent cone as a closed subscheme of a quiver representation space

For finite-dimensional vertex spaces, choose a basis `B` of the representation space. The
spectrum of the quotient by `nilpotentIdeal B` is a reduced affine scheme of finite type over
the ground field. Its closed immersion into affine space identifies its rational points with
the nilpotent representations. Changing bases at the vertices induces an isomorphism of
cones compatible with the ambient linear transformation.

We use the representation spaces of G. Lusztig, *Quivers, perverse sheaves, and quantized
enveloping algebras*, §1. The rational point comparison uses `Ideal.zeroLocusEquivAlgHom`
and the affine spectrum equivalence over the base field.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory Module MvPolynomial

open TauCeti (RepresentationSpace)
open TauCeti.RepresentationSpace
open TauCeti.RepresentationSpace renaming congr → reprCongr

namespace Module.Basis

universe u

section Cone

variable {k : Type u} [CommRing k] {Q : Type*} [Quiver Q] [Fintype Q]
  {V : Q → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
  {ι : Type u} [Fintype ι] (B : Basis ι k (RepresentationSpace k V))

/-- The reduced nilpotent cone in the affine representation space with coordinates `B`. -/
abbrev nilpotentCone : Scheme.{u} :=
  Spec (.of (MvPolynomial ι k ⧸ nilpotentIdeal B))

/-- The closed immersion of the nilpotent cone into the representation space. -/
def nilpotentConeι : nilpotentCone B ⟶ 𝔸(ι; Spec (.of k)) :=
  AffineSpace.homOfAlgebra k fun i ↦ Ideal.Quotient.mk (nilpotentIdeal B) (X i)

theorem nilpotentConeι_def :
    nilpotentConeι B =
      AffineSpace.homOfAlgebra k fun i ↦ Ideal.Quotient.mk (nilpotentIdeal B) (X i) :=
  (rfl)

instance : IsClosedImmersion (nilpotentConeι B) := by
  rw [nilpotentConeι_def, AffineSpace.isClosedImmersion_homOfAlgebra_iff]
  exact Ideal.adjoin_range_quotient_mk_X_eq_top _

instance : (nilpotentConeι B).IsOver (Spec (.of k)) := by
  rw [Scheme.Hom.isOver_iff, nilpotentConeι_def, AffineSpace.homOfAlgebra_over,
    specOverSpec_over]

section Transport

variable [DecidableEq ι] {κ : Type u} [Fintype κ] {W : Q → Type*}
  [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]
  (D : Basis κ k (RepresentationSpace k W)) (φ : ∀ i, V i ≃ₗ[k] W i)

/-- The morphism of nilpotent cones induced by transport of the vertex spaces. -/
def nilpotentConeMap : nilpotentCone B ⟶ nilpotentCone D :=
  Spec.map (CommRingCat.ofHom (Ideal.quotientMapₐ (I := nilpotentIdeal D) (nilpotentIdeal B)
    (aeval (R := k) ((reprCongr φ).toLinearMap.toMvPolynomial B D))
    (comap_nilpotentIdeal_congr B D φ).ge).toRingHom)

/-- Transport on the nilpotent cone is the restriction of the ambient linear transformation. -/
@[reassoc (attr := simp)]
theorem nilpotentConeMap_ι :
    nilpotentConeMap B D φ ≫ nilpotentConeι D =
      nilpotentConeι B ≫ AffineSpace.linearMap (Spec (.of k))
        ((LinearMap.toMatrix B D (reprCongr φ).toLinearMap).map
          (Scheme.ΓSpecIso (.of k)).inv) := by
  rw [nilpotentConeMap, nilpotentConeι_def, nilpotentConeι_def,
    AlgHom.toRingHom_eq_coe, AffineSpace.homOfAlgebra_linearMap, AffineSpace.specMap_homOfAlgebra]
  congr 1
  funext i
  simp only [Function.comp_apply, Ideal.quotient_map_mkₐ, aeval_X, LinearMap.toMvPolynomial,
    Matrix.toMvPolynomial_eq_sum_smul_X, map_sum, map_smul, Ideal.Quotient.mkₐ_eq_mk]

instance : (nilpotentConeMap B D φ).IsOver (Spec (.of k)) := by
  unfold nilpotentConeMap
  infer_instance

@[simp]
theorem nilpotentConeMap_refl :
    nilpotentConeMap B B (fun i ↦ LinearEquiv.refl k (V i)) = 𝟙 _ := by
  apply (cancel_mono (nilpotentConeι B)).mp
  simp [Matrix.map_one _ (map_zero _) (map_one _)]

/-- Transport on cones respects composition of vertex isomorphisms. -/
@[reassoc (attr := simp)]
theorem nilpotentConeMap_comp [DecidableEq κ] {τ : Type u} [Fintype τ] {U : Q → Type*}
    [∀ i, AddCommGroup (U i)] [∀ i, Module k (U i)]
    (E : Basis τ k (RepresentationSpace k U)) (ψ : ∀ i, W i ≃ₗ[k] U i) :
    nilpotentConeMap B D φ ≫ nilpotentConeMap D E ψ =
      nilpotentConeMap B E (fun i ↦ (φ i).trans (ψ i)) := by
  apply (cancel_mono (nilpotentConeι E)).mp
  simp only [Category.assoc, nilpotentConeMap_ι, nilpotentConeMap_ι_assoc]
  rw [AffineSpace.linearMap_comp, ← Matrix.map_mul, ← LinearMap.toMatrix_comp B D E,
    ← congr_trans, LinearEquiv.coe_trans]

/-- Each vertex isomorphism acts by a scheme isomorphism on the reduced cones. -/
instance : IsIso (nilpotentConeMap B D φ) := by
  classical
  exact ⟨⟨nilpotentConeMap D B (fun i ↦ (φ i).symm), by simp, by simp⟩⟩

@[simp]
theorem inv_nilpotentConeMap [DecidableEq κ] :
    inv (nilpotentConeMap B D φ) = nilpotentConeMap D B (fun i ↦ (φ i).symm) :=
  IsIso.inv_eq_of_hom_inv_id (by simp)

end Transport

end Cone

section Points

variable {k : Type u} [Field k] {Q : Type*} [Quiver Q] [Fintype Q]
  {V : Q → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
  {ι : Type u} [Fintype ι] (B : Basis ι k (RepresentationSpace k V))

variable [∀ i, FiniteDimensional k (V i)]

/-- Nilpotent representations are the rational points of the reduced nilpotent cone. -/
def nilpotentLocusEquiv :
    nilpotentLocus k V ≃
      {f : Spec (.of k) ⟶ nilpotentCone B // f.IsOver (Spec (.of k))} :=
  (B.equivFun.toEquiv.subtypeEquiv fun _ ↦ by
    simp only [LinearEquiv.coe_toEquiv, Basis.equivFun_apply,
      mem_zeroLocus_nilpotentIdeal_iff]).trans
    ((Ideal.zeroLocusEquivAlgHom (nilpotentIdeal B)).trans
      TauCeti.AlgebraicGeometry.specOverHomEquivAlgHom.symm)

/-- In the ambient affine space the point corresponding to `x` has coordinates `B.equivFun x`. -/
@[reassoc (attr := simp)]
theorem nilpotentLocusEquiv_ι (x : nilpotentLocus k V) :
    (nilpotentLocusEquiv B x).val ≫ nilpotentConeι B =
      AffineSpace.homOfAlgebra k (B.equivFun x.val) := by
  rw [nilpotentConeι_def]
  simp only [nilpotentLocusEquiv, Equiv.trans_apply,
    TauCeti.AlgebraicGeometry.coe_specOverHomEquivAlgHom_symm_apply,
    AffineSpace.specMap_homOfAlgebra]
  congr 1
  funext i
  simp [Equiv.subtypeEquiv_apply]

/-- A representation is nilpotent exactly when its point of affine space factors through
the closed immersion of the nilpotent cone. -/
theorem mem_nilpotentLocus_iff_exists_lift {x : RepresentationSpace k V} :
    x ∈ nilpotentLocus k V ↔ ∃ f : Spec (.of k) ⟶ nilpotentCone B,
      f ≫ nilpotentConeι B = AffineSpace.homOfAlgebra k (B.equivFun x) := by
  refine ⟨fun hx ↦ ⟨_, nilpotentLocusEquiv_ι B ⟨x, hx⟩⟩, ?_⟩
  rintro ⟨f, hf⟩
  have h : f.IsOver (Spec (.of k)) := by
    rw [Scheme.Hom.isOver_iff, ← comp_over (nilpotentConeι B), ← Category.assoc, hf,
      AffineSpace.homOfAlgebra_over, specOverSpec_over]
  obtain ⟨y, hy⟩ := (nilpotentLocusEquiv B).surjective ⟨f, h⟩
  have he := nilpotentLocusEquiv_ι B y
  rw [hy] at he
  simp only [hf, AffineSpace.homOfAlgebra_inj, EmbeddingLike.apply_eq_iff_eq] at he
  exact he.symm ▸ y.property

variable [DecidableEq ι] {κ : Type u} [Fintype κ] {W : Q → Type*}
  [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]
  (D : Basis κ k (RepresentationSpace k W)) (φ : ∀ i, V i ≃ₗ[k] W i)

/-- On rational points the cone isomorphism transports the underlying representation. -/
@[reassoc (attr := simp)]
theorem nilpotentLocusEquiv_nilpotentConeMap
    [∀ i, FiniteDimensional k (W i)]
    (x : nilpotentLocus k V) :
    (nilpotentLocusEquiv B x).val ≫ nilpotentConeMap B D φ =
      (nilpotentLocusEquiv D
        ⟨reprCongr φ x.val, (congr_mem_nilpotentLocus_iff φ).mpr x.property⟩).val := by
  apply (cancel_mono (nilpotentConeι D)).mp
  rw [Category.assoc, nilpotentConeMap_ι, nilpotentLocusEquiv_ι_assoc,
    nilpotentLocusEquiv_ι, AffineSpace.homOfAlgebra_linearMap]
  congr 1
  funext i
  simpa only [Basis.equivFun_apply, smul_eq_mul, Matrix.mulVec_apply_eq_sum,
    LinearEquiv.coe_toLinearMap] using
    congrFun (LinearMap.toMatrix_mulVec_repr B D (reprCongr φ).toLinearMap x.val) i

end Points

end Module.Basis
