/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Langlands.LGroup.Basic
import TauCeti.GroupTheory.SemidirectProduct

/-!
# Change of coefficients on an L-group

A homomorphism of coefficient algebras acts on the points of the affine
group and fixes the component in `W`. This commutes with the maps of
L-groups induced by equivariant homomorphisms, and with the comparison
of an L-group with its finite forms. For instance, one can
restrict from a Galois group to a decomposition group before or after
changing coefficients.

An injective homomorphism of coefficient algebras induces an injective
homomorphism of L-groups. An element of the L-group lies in the image of
coefficient change exactly when its coordinate in the affine group does.

In the real-place comparison of Buzzard–Gee, Conjecture 3.2.1, the
coefficient isomorphism is abstract. Topological hypotheses are only used
for the statements about the point topology: a continuous homomorphism of
coefficients induces a continuous map, and a topological embedding induces
a topological embedding.
-/

public section

noncomputable section

open CategoryTheory SemidirectProduct TauCeti.CommHopfAlgCat Topology

namespace TauCeti.Langlands.LGroup

universe u

variable {k : Type u} [CommRing k] {H : _root_.CommHopfAlgCat.{u} k}
  {W : Type*} [Group W] (σ : W →* Aut H)
  {A B C : Type*} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] [CommRing C] [Algebra k C]

/-- Change the coefficient algebra of the points in an L-group. -/
def mapValue (f : A →ₐ[k] B) : LGroup σ A →* LGroup σ B :=
  SemidirectProduct.map (AlgHom.mapValue f) (.id W)
    fun w ↦ MonoidHom.ext (mapValue_pointsAction σ f w)

@[simp]
theorem mapValue_left (f : A →ₐ[k] B) (x : LGroup σ A) :
    (mapValue σ f x).left = AlgHom.mapValue f x.left :=
  SemidirectProduct.map_left ..

@[simp]
theorem mapValue_right (f : A →ₐ[k] B) (x : LGroup σ A) :
    (mapValue σ f x).right = x.right :=
  SemidirectProduct.map_right ..

@[simp]
theorem mapValue_inl (f : A →ₐ[k] B) (g : WithConv (H →ₐ[k] A)) :
    mapValue σ f (inl g) = inl (AlgHom.mapValue f g) :=
  SemidirectProduct.map_inl ..

@[simp]
theorem mapValue_inr (f : A →ₐ[k] B) (w : W) :
    mapValue σ f (inr w) = inr w :=
  SemidirectProduct.map_inr ..

@[simp]
theorem mapValue_id : mapValue σ (AlgHom.id k A) = MonoidHom.id _ := by
  ext x <;> simp

theorem mapValue_comp (g : B →ₐ[k] C) (f : A →ₐ[k] B) :
    mapValue σ (g.comp f) = (mapValue σ g).comp (mapValue σ f) := by
  ext x <;> simp

/-- Coefficient change along an injective homomorphism is injective on L-groups. -/
theorem mapValue_injective {f : A →ₐ[k] B} (hf : Function.Injective f) :
    Function.Injective (mapValue σ f) :=
  SemidirectProduct.map_injective _ (AlgHom.mapValue_injective hf) Function.injective_id

variable {σ} in
/-- An element of the L-group comes from an element with coefficients in `A` exactly when its
coordinate in the affine group comes from a point with values in `A`. -/
theorem mem_range_mapValue_iff {f : A →ₐ[k] B} {x : LGroup σ B} :
    x ∈ (mapValue σ f).range ↔ x.left ∈ (AlgHom.mapValue (H := H) f).range := by
  rw [mapValue, SemidirectProduct.mem_range_map_iff]
  exact and_iff_left ⟨x.right, MonoidHom.id_apply ..⟩

/-- Coefficient change commutes with every L-group homomorphism induced by
an equivariant homomorphism of affine groups. -/
theorem mapValue_map {H' : _root_.CommHopfAlgCat.{u} k} {W' : Type*} [Group W']
    {σ : W →* Aut H} {σ' : W' →* Aut H'} (φ : H' ⟶ H) (η : W →* W')
    (h : ∀ w, (σ' (η w)).asIso.hom ≫ φ = φ ≫ (σ w).asIso.hom)
    (f : A →ₐ[k] B) (x : LGroup σ A) :
    mapValue σ' f (map φ η h A x) = map φ η h B (mapValue σ f x) := by
  apply SemidirectProduct.ext
  · rw [mapValue_left, map_left, map_left, mapValue_left, BialgHom.mapDomain_mapValue_apply]
  · simp

/-- Coefficient change commutes with the isomorphism of L-groups induced by an equivariant
isomorphism of affine groups. -/
theorem mapValue_congr {H' : _root_.CommHopfAlgCat.{u} k} {W' : Type*} [Group W']
    {σ : W →* Aut H} {σ' : W' →* Aut H'} (e : H ≅ H') (η : W ≃* W')
    (h : ∀ w, (σ w).asIso.hom ≫ e.hom = e.hom ≫ (σ' (η w)).asIso.hom)
    (f : A →ₐ[k] B) (x : LGroup σ A) :
    mapValue σ' f (congr e η h A x) = congr e η h B (mapValue σ f x) := by
  rw [congr_apply, congr_apply, mapValue_map]

/-- The comparison of the L-group with a finite form is natural in the coefficient algebra. -/
theorem mapValue_toFiniteForm {σ : W →* Aut H} {Q : Type u} [Group Q] [Finite Q] {ρ : Q →* Aut H}
    {η : W →* Q} (h : ρ.comp η = σ) {A B : Type u} [CommRing A] [Algebra k A] [CommRing B]
    [Algebra k B] (f : A →ₐ[k] B) (x : LGroup σ A) :
    AlgHom.mapValue f (toFiniteForm h x) = toFiniteForm h (mapValue σ f x) := by
  rw [toFiniteForm_apply, toFiniteForm_apply, ConstantGroup.mapValue_semidirectPoint,
    mapValue_left, mapValue_right]

/-- The homomorphism from `G(A) ⋊ Q` to the points of the affine group `G ⋊ Q` is natural in the
coefficient algebra. -/
theorem mapValue_semidirectPoint {Q : Type u} [Group Q] [Finite Q] (ρ : Q →* Aut H) {A B : Type u}
    [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] (f : A →ₐ[k] B) (x : LGroup ρ A) :
    AlgHom.mapValue f (ConstantGroup.semidirectPoint ρ A x) =
      ConstantGroup.semidirectPoint ρ B (mapValue ρ f x) := by
  rw [← toFiniteForm_id, ← toFiniteForm_id, mapValue_toFiniteForm]

/-- An abstract isomorphism of coefficient algebras transports the L-group
by a group isomorphism over the identity on `W`. -/
def mapValueMulEquiv (e : A ≃ₐ[k] B) : LGroup σ A ≃* LGroup σ B :=
  SemidirectProduct.congr e.mapValueMulEquiv (MulEquiv.refl W)
    fun w ↦ MulEquiv.ext fun x ↦ by
      simpa only [MulEquiv.trans_apply, MulEquiv.refl_apply, AlgEquiv.mapValueMulEquiv_apply]
        using mapValue_pointsAction σ (e : A →ₐ[k] B) w x

@[simp]
theorem mapValueMulEquiv_apply (e : A ≃ₐ[k] B) (x : LGroup σ A) :
    mapValueMulEquiv σ e x = mapValue σ (e : A →ₐ[k] B) x :=
  SemidirectProduct.ext (AlgEquiv.mapValueMulEquiv_apply e x.left) rfl

@[simp]
theorem mapValueMulEquiv_symm_apply (e : A ≃ₐ[k] B) (x : LGroup σ B) :
    (mapValueMulEquiv σ e).symm x = mapValue σ (e.symm : B →ₐ[k] A) x :=
  SemidirectProduct.ext (AlgEquiv.mapValueMulEquiv_symm_apply e x.left) rfl

/-- Continuity in the point topology only requires continuity of the
coefficient homomorphism. -/
@[fun_prop]
theorem continuous_mapValue [TopologicalSpace W] [TopologicalSpace A] [TopologicalSpace B]
    {f : A →ₐ[k] B} (hf : Continuous f) : Continuous (mapValue σ f) :=
  SemidirectProduct.continuous_map (AlgHom.continuous_mapValue hf) continuous_id

/-- Coefficient change along a topological embedding is a topological embedding of L-groups. -/
theorem isEmbedding_mapValue [TopologicalSpace W] [TopologicalSpace A] [TopologicalSpace B]
    {f : A →ₐ[k] B} (hf : IsEmbedding f) : IsEmbedding (mapValue σ f) :=
  SemidirectProduct.isEmbedding_map (AlgHom.isEmbedding_mapValue hf) .id

end TauCeti.Langlands.LGroup
