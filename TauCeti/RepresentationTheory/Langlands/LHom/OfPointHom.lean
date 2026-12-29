/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Vanishing
public import TauCeti.RepresentationTheory.Langlands.LHom.Basic
import TauCeti.GroupTheory.SemidirectProduct

/-!
# L-homomorphisms and their point homomorphisms

Let a topological group `W` act on two affine groups `G₁` and `G₂` over a topological field `E`. If
the points `G₁(E)` are schematically dense in `G₁`, then an L-homomorphism `(f, a)` is determined by
its point homomorphism `(g, w) ↦ (f(g) a(w), w)`. The point homomorphisms are then exactly the
continuous homomorphisms `ρ : G₁(E) ⋊ W → G₂(E) ⋊ W` over `W` whose restriction to `G₁(E)` is the
map on points of a homomorphism `G₁ → G₂` of affine groups.

The points of a split reductive group over an infinite field are dense. By
`TauCeti.HopfIdeal.vanishingIdeal_top` the points of every reduced affine group of finite type over
an algebraically closed field are dense. Over a finite field density can fail, and then uniqueness
can fail: the identity and the `q`-power map of `GL₁` agree on the points with values in the field of `q`
elements.

## Main definitions

* `TauCeti.Langlands.LHom.ofPointHom`: the L-homomorphism of a homomorphism of L-groups over `W`
  that is algebraic on `G₁(E)`.

## Main results

* `TauCeti.Langlands.LHom.pointHom_injective`: an L-homomorphism is determined by its point
  homomorphism.
* `TauCeti.Langlands.LHom.existsUnique_pointHom_eq`: the characterization of point homomorphisms.

## References

* A. Borel, *Automorphic L-functions*, §15.1.
-/

public section

noncomputable section

open CategoryTheory WithConv SemidirectProduct TauCeti.CommHopfAlgCat

namespace TauCeti.Langlands.LHom

universe u

variable {E : Type u} [Field E] [TopologicalSpace E] [IsTopologicalSemiring E]
  {A B : _root_.CommHopfAlgCat.{u} E} {W : Type*} [Group W] [TopologicalSpace W]
  {σ : W →* Aut A} {τ : W →* Aut B}

/-- **An L-homomorphism is determined by its point homomorphism**, if the points of the source are
schematically dense. -/
theorem pointHom_injective
    (hA : HopfIdeal.vanishingIdeal (⊤ : Subgroup (WithConv (A →ₐ[E] E))) = ⊥) :
    Function.Injective (pointHom : LHom σ τ → LGroup σ E →ₜ* LGroup τ E) := fun φ ψ h ↦
  ext_of_pointHom (CommHopfAlgCat.hom_ext <|
    HopfIdeal.bialgHom_ext_of_vanishingIdeal_eq_bot hA fun g _ ↦ inl_injective <| by
      rw [← pointHom_inl, ← pointHom_inl, h]) h

/-- A continuous homomorphism `ρ` of L-groups over `W` whose restriction to `G₁(E)` is the map on
points of `f` is the point homomorphism of the L-homomorphism `(f, a)`, where `ρ(1, w) = (a(w), w)`.
The points of the source are assumed to be schematically dense. -/
def ofPointHom (hA : HopfIdeal.vanishingIdeal (⊤ : Subgroup (WithConv (A →ₐ[E] E))) = ⊥)
    (ρ : LGroup σ E →ₜ* LGroup τ E) (hρ : ∀ x, (ρ x).right = x.right) (f : B ⟶ A)
    (hf : ∀ g, ρ (inl g) = inl (BialgHom.mapDomain f.hom g)) : LHom σ τ where
  hom := f
  cocycle := CrossedCocycle.ofSemidirectHom (η := .id W) ((ρ : LGroup σ E →* LGroup τ E).comp inr)
    (MonoidHom.ext fun w ↦ (hρ (inr w)).trans (right_inr w))
  continuous_cocycle := (continuous_left.comp (ρ.continuous_toFun.comp continuous_inr)).congr
    fun w ↦ (CrossedCocycle.ofSemidirectHom_apply (η := .id W)
      ((ρ : LGroup σ E →* LGroup τ E).comp inr) _ w).symm
  cocycle_smul w := CommHopfAlgCat.hom_ext <|
      HopfIdeal.bialgHom_ext_of_vanishingIdeal_eq_bot hA fun g _ ↦ by
    -- Compare the values of `ρ` on the two sides of `(w g, 1) (1, w) = (1, w) (g, 1)`.
    have h := congrArg (fun x ↦ (ρ x).left) (inr_mul_inl (φ := pointsAction σ E) w g).symm
    have hw : (ρ (inr w)).right = w := (hρ _).trans (right_inr w)
    simp only [map_mul, hf, mul_left, left_inl, right_inl, hw, map_one, MulAut.one_apply] at h
    have key := CommHopfAlgCat.Hom.mapDomain_smul_apply (((τ w)⁻¹).asIso.hom ≫ f)
      (ρ (inr w)).left (CommAlgCat.of E E) g
    rw [HopfAlgebra.extendPoint_self] at key
    rw [CrossedCocycle.ofSemidirectHom_apply]
    refine key.trans ?_
    simp only [_root_.CommHopfAlgCat.hom_comp, BialgHom.mapDomain_comp, MonoidHom.comp_apply,
      ← pointsAction_apply, ← h, mul_inv_cancel_right]

omit [IsTopologicalSemiring E] in
@[simp]
theorem ofPointHom_hom (hA : HopfIdeal.vanishingIdeal (⊤ : Subgroup (WithConv (A →ₐ[E] E))) = ⊥)
    (ρ : LGroup σ E →ₜ* LGroup τ E) (hρ : ∀ x, (ρ x).right = x.right) (f : B ⟶ A)
    (hf : ∀ g, ρ (inl g) = inl (BialgHom.mapDomain f.hom g)) :
    (ofPointHom hA ρ hρ f hf).hom = f :=
  (rfl)

omit [IsTopologicalSemiring E] in
@[simp]
theorem ofPointHom_cocycle_apply
    (hA : HopfIdeal.vanishingIdeal (⊤ : Subgroup (WithConv (A →ₐ[E] E))) = ⊥)
    (ρ : LGroup σ E →ₜ* LGroup τ E) (hρ : ∀ x, (ρ x).right = x.right) (f : B ⟶ A)
    (hf : ∀ g, ρ (inl g) = inl (BialgHom.mapDomain f.hom g)) (w : W) :
    (ofPointHom hA ρ hρ f hf).cocycle w = (ρ (inr w)).left :=
  CrossedCocycle.ofSemidirectHom_apply (η := .id W) ((ρ : LGroup σ E →* LGroup τ E).comp inr) _ w

/-- The point homomorphism of `ofPointHom` is the given homomorphism. -/
@[simp]
theorem pointHom_ofPointHom
    (hA : HopfIdeal.vanishingIdeal (⊤ : Subgroup (WithConv (A →ₐ[E] E))) = ⊥)
    (ρ : LGroup σ E →ₜ* LGroup τ E) (hρ : ∀ x, (ρ x).right = x.right) (f : B ⟶ A)
    (hf : ∀ g, ρ (inl g) = inl (BialgHom.mapDomain f.hom g)) :
    (ofPointHom hA ρ hρ f hf).pointHom = ρ :=
  ContinuousMonoidHom.ext fun x ↦ by
    rw [← inl_left_mul_inr_right x, map_mul, map_mul, pointHom_inl, pointHom_inr,
      ofPointHom_hom, hf]
    exact congrArg _ (SemidirectProduct.ext (ofPointHom_cocycle_apply hA ρ hρ f hf x.right)
      (hρ (inr x.right)).symm)

/-- **The characterization of point homomorphisms.** Let the points of the source be schematically
dense. Every continuous homomorphism of L-groups over `W` whose restriction to `G₁(E)` is the map on
points of a homomorphism of affine groups is the point homomorphism of a unique
L-homomorphism. -/
theorem existsUnique_pointHom_eq
    (hA : HopfIdeal.vanishingIdeal (⊤ : Subgroup (WithConv (A →ₐ[E] E))) = ⊥)
    (ρ : LGroup σ E →ₜ* LGroup τ E) (hρ : ∀ x, (ρ x).right = x.right)
    (hf : ∃ f : B ⟶ A, ∀ g, ρ (inl g) = inl (BialgHom.mapDomain f.hom g)) :
    ∃! φ : LHom σ τ, φ.pointHom = ρ :=
  let ⟨f, hf⟩ := hf
  ⟨ofPointHom hA ρ hρ f hf, pointHom_ofPointHom hA ρ hρ f hf, fun _ h ↦
    pointHom_injective hA (h.trans (pointHom_ofPointHom hA ρ hρ f hf).symm)⟩

end TauCeti.Langlands.LHom
