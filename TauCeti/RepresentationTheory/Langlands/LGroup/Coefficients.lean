/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Langlands.LGroup.Basic

/-!
# Change of coefficients on an L-group

A homomorphism of coefficient algebras acts on the points of the affine
group and fixes the component in `W`. This commutes with the maps of
L-groups induced by equivariant homomorphisms. For instance, one can
restrict from a Galois group to a decomposition group before or after
changing coefficients.

In the real-place comparison of Buzzard–Gee, Conjecture 3.2.1, the
coefficient isomorphism is abstract. We only assume continuity for the
statement about the point topology.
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

theorem mapValue_injective {f : A →ₐ[k] B} (hf : Function.Injective f) :
    Function.Injective (mapValue σ f) := fun x y h ↦
  SemidirectProduct.ext
    (AlgHom.mapValue_injective hf (by simpa using congrArg SemidirectProduct.left h))
    (by simpa using congrArg SemidirectProduct.right h)

variable {σ} in
/-- An element of the L-group comes from an element with coefficients in `A` exactly when its
coordinate in the affine group comes from a point with values in `A`. -/
theorem mem_range_mapValue_iff {f : A →ₐ[k] B} {x : LGroup σ B} :
    x ∈ (mapValue σ f).range ↔ x.left ∈ (AlgHom.mapValue (H := H) f).range := by
  refine ⟨?_, ?_⟩
  · rintro ⟨y, rfl⟩
    exact ⟨y.left, (mapValue_left σ f y).symm⟩
  · rintro ⟨g, hg⟩
    exact ⟨⟨g, x.right⟩, SemidirectProduct.ext (by simpa using hg) (by simp)⟩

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
    {f : A →ₐ[k] B} (hf : IsEmbedding f) : IsEmbedding (mapValue σ f) := by
  have h := ((AlgHom.isEmbedding_mapValue (H₁ := H) hf).prodMap (.id (X := W))).comp
    (homeomorphProd (φ := pointsAction σ A)).isEmbedding
  refine .of_comp (continuous_mapValue σ hf.continuous)
    (homeomorphProd (φ := pointsAction σ B)).continuous ?_
  convert h using 1
  exact funext fun x ↦ by simp

end TauCeti.Langlands.LGroup
