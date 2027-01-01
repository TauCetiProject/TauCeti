/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.RepresentationTheory.Rep.Basic

/-!
# The retraction onto a part of a monomial basis

Let `C` be a representation of a group `G` with a *monomial* basis: the basis `b` is indexed by a
`G`-set `X`, and `g` sends `b x` to a scalar multiple of `b (g • x)`. Let `f : A ⟶ C` be a morphism
which identifies a basis `a` of `A` with a part of the basis `b`, by `f (a y) = b (e y)` for an
injective map `e` of the index sets. Then `f` is the inclusion of a direct summand: the linear map
`C → A` which sends `b (e y)` to `a y` and the other basis vectors to zero is a morphism of
representations.

Representations with a monomial basis whose index set is a free `G`-set are treated in
`TauCeti.RepresentationTheory.FreeOfBasis`.

## Main definitions

* `Rep.monomialRetraction`: the retraction `C ⟶ A` of `f`.

## Main results

* `Rep.comp_monomialRetraction`: it is a retraction of `f`.
* `Rep.repr_monomialRetraction_hom`: its coordinates are the coordinates at the indices `e y`.
-/

public section

noncomputable section

universe u v w

open CategoryTheory MulAction Module

namespace Rep

variable {k : Type u} {G : Type v} [CommRing k] [Group G] {A C : Rep.{w} k G} {X Y : Type*}
  (f : A ⟶ C) (a : Basis Y k A.V) (b : Basis X k C.V) {e : Y → X} (he : Function.Injective e)

/-- The linear map `C → A` which sends the basis vector `b (e y)` to `a y` and the other basis
vectors to zero. -/
private def retractionLinearMap : C.V →ₗ[k] A.V :=
  a.repr.symm.toLinearMap ∘ₗ Finsupp.lcomapDomain e he ∘ₗ b.repr.toLinearMap

private theorem repr_retractionLinearMap (v : C.V) (y : Y) :
    a.repr (retractionLinearMap a b he v) y = b.repr v (e y) := by
  simp [retractionLinearMap]

private theorem retractionLinearMap_basis (y : Y) :
    retractionLinearMap a b he (b (e y)) = a y := by
  simp [retractionLinearMap]

private theorem retractionLinearMap_of_notMem {x : X} (hx : x ∉ Set.range e) :
    retractionLinearMap a b he (b x) = 0 := by
  simp [retractionLinearMap, Finsupp.comapDomain_single_of_notMem_range hx]

variable (hf : ∀ y, f.hom (a y) = b (e y))

include hf in
private theorem retractionLinearMap_hom (v : A.V) :
    retractionLinearMap a b he (f.hom v) = v := by
  have h : retractionLinearMap a b he ∘ₗ f.hom.toLinearMap = LinearMap.id :=
    a.ext fun y ↦ by simp [hf, retractionLinearMap_basis a b he]
  rw [← Representation.IntertwiningMap.coe_toLinearMap, ← LinearMap.comp_apply, h,
    LinearMap.id_apply]

variable [MulAction G X] (hb : ∀ g x, ∃ u : k, C.ρ g (b x) = u • b (g • x))

include hf hb in
/-- If `g` moves an index outside the range of `e` into it, then the basis vector there is zero:
this only happens over the zero ring. -/
private theorem basis_smul_eq_zero (g : G) {x : X} (hx : x ∉ Set.range e)
    (h : g • x ∈ Set.range e) : b (g • x) = 0 := by
  -- `g⁻¹` moves `b (g • x)`, which is in the image of `f`, to a multiple `u • b x`, so `u = 0`.
  obtain ⟨u, hu⟩ := hb g⁻¹ (g • x)
  rw [inv_smul_smul] at hu
  have hmem : C.ρ g⁻¹ (b (g • x)) ∈ Submodule.span k (b '' Set.range e) := by
    obtain ⟨y, hy⟩ := h
    have hle : LinearMap.range f.hom.toLinearMap ≤ Submodule.span k (b '' Set.range e) := by
      rw [LinearMap.range_eq_map, ← a.span_eq, Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
      exact Submodule.subset_span ⟨e z, ⟨z, rfl⟩, (hf z).symm⟩
    rw [← hy, ← hf, ← Rep.hom_comm_apply]
    exact hle ⟨_, rfl⟩
  have hu0 : u = 0 := by
    have h0 := Finsupp.notMem_support_iff.1 fun hs ↦
      hx (b.mem_span_image.1 hmem (Finset.mem_coe.2 hs))
    simpa [hu] using h0
  rw [← C.ρ.self_inv_apply g (b (g • x)), hu, hu0, zero_smul, map_zero]

/-- **The retraction onto a part of a monomial basis.** Let `C` have a monomial basis `b` and let
`f : A ⟶ C` send a basis `a` of `A` injectively to basis vectors of `C`. The linear map `C → A`
inverse to `f` on these basis vectors and zero on the others is a morphism of representations. -/
def monomialRetraction : C ⟶ A :=
  Rep.ofHom <| (retractionLinearMap a b he).intertwiningMap_of_isIntertwiningMap _ _ fun g v ↦ by
    have h : retractionLinearMap a b he ∘ₗ C.ρ g = A.ρ g ∘ₗ retractionLinearMap a b he :=
      b.ext fun x ↦ by
        rw [LinearMap.comp_apply, LinearMap.comp_apply]
        by_cases hx : x ∈ Set.range e
        · obtain ⟨y, rfl⟩ := hx
          rw [retractionLinearMap_basis a b he, ← hf, ← Rep.hom_comm_apply,
            retractionLinearMap_hom f a b he hf]
        · obtain ⟨u, hu⟩ := hb g x
          rw [retractionLinearMap_of_notMem a b he hx, map_zero, hu, map_smul]
          by_cases h : g • x ∈ Set.range e
          · rw [basis_smul_eq_zero f a b hf hb g hx h, map_zero, smul_zero]
          · rw [retractionLinearMap_of_notMem a b he h, smul_zero]
    rw [← LinearMap.comp_apply, h, LinearMap.comp_apply]

private theorem monomialRetraction_hom_apply (v : C.V) :
    (monomialRetraction f a b he hf hb).hom v = retractionLinearMap a b he v :=
  (rfl)

/-- The retraction sends the basis vector `b (e y) = f (a y)` to `a y`. -/
@[simp]
theorem monomialRetraction_hom_basis (y : Y) :
    (monomialRetraction f a b he hf hb).hom (b (e y)) = a y := by
  rw [monomialRetraction_hom_apply, retractionLinearMap_basis a b he]

/-- The retraction vanishes on the basis vectors which are not in the image of `f`. -/
theorem monomialRetraction_hom_of_notMem {x : X} (hx : x ∉ Set.range e) :
    (monomialRetraction f a b he hf hb).hom (b x) = 0 := by
  rw [monomialRetraction_hom_apply, retractionLinearMap_of_notMem a b he hx]

/-- The coordinate of the retraction at `y` is the coordinate at `e y`. -/
theorem repr_monomialRetraction_hom (v : C.V) (y : Y) :
    a.repr ((monomialRetraction f a b he hf hb).hom v) y = b.repr v (e y) := by
  rw [monomialRetraction_hom_apply, repr_retractionLinearMap]

/-- The retraction is a left inverse of `f` on underlying modules. -/
@[reassoc (attr := simp)]
theorem comp_monomialRetraction : f ≫ monomialRetraction f a b he hf hb = 𝟙 A := by
  ext v
  simp only [Representation.IntertwiningMap.coe_toLinearMap]
  rw [Rep.comp_apply, monomialRetraction_hom_apply, retractionLinearMap_hom f a b he hf,
    Rep.id_apply]

end Rep
