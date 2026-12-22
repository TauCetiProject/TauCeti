/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Monoidal.Limits.Preserves
public import TauCeti.GroupTheory.GroupAction.Orbit.Sigma
public import TauCeti.RepresentationTheory.Rep.OfMulAction

/-!
# Permutation representations of disjoint unions and tensor products

The permutation representation `k[X]` takes disjoint unions to coproducts. The union can have any
index type, and the acting object can be a monoid. For a group, `X` is the disjoint union of its
orbits, so `k[X]` is the coproduct of the representations `k[G • x i]` for every family `x` of
representatives of the orbits. Tensoring with a representation `M` preserves this coproduct,
so `k[X] ⊗ M` is the coproduct of the representations `k[G • x i] ⊗ M`.

`TauCeti.ofMulActionSumEquiv` is the case of two pieces, as an equivalence with a product.

## Main definitions

* `TauCeti.isColimitOfMulActionCofan`: if equivariant maps `f i : Y i → X` give a bijection from
  the disjoint union of the `Y i` to `X`, then `k[X]` is the coproduct of the `k[Y i]`.
* `TauCeti.isColimitOrbitCofan`: `k[X]` is the coproduct of the permutation representations of the
  orbits of a family of representatives.
* `Rep.isColimitOrbitTensorCofan`: the orbit coproduct after tensoring with `M`.
-/

public section

noncomputable section

open CategoryTheory Limits _root_.MulAction _root_.Rep

namespace TauCeti

universe u v w w'

variable (k : Type u) [Ring k] {G : Type v} {ι : Type w'} {X : Type w}

/-- **The permutation representation of a disjoint union is the coproduct.** If the equivariant maps
`f i : Y i → X` together give a bijection from the disjoint union of the `Y i` to `X`, then `k[X]`
is the coproduct of the representations `k[Y i]`. -/
def isColimitOfMulActionCofan [Monoid G] [MulAction G X] {Y : ι → Type w}
    [∀ i, MulAction G (Y i)] (f : ∀ i, Y i →[G] X)
    (hf : Function.Bijective fun y : Σ i, Y i ↦ f y.1 y.2) :
    IsColimit (Cofan.mk (ofMulAction k G X) fun i ↦
      ((f i).toRepRes (φ := MonoidHom.id G) : ofMulAction k G (Y i) ⟶ ofMulAction k G X)) :=
  -- The target of `toRepRes` is the restriction of `k[X]` along `MonoidHom.id G`. This restriction
  -- is `k[X]` by definition, and the type ascriptions and the uses of `hF` below rely on that.
  let b := (MonoidAlgebra.basis X k).reindex (Equiv.ofBijective _ hf).symm
  have hb (i : ι) (y : Y i) : b ⟨i, y⟩ = MonoidAlgebra.single (f i y) 1 := by simp [b]
  have hF (i : ι) (y : Y i) := (f i).toRepRes_hom_single (φ := MonoidHom.id G) y (1 : k)
  have hc (s : Cofan fun i ↦ ofMulAction k G (Y i)) (i : ι) (y : Y i) :
      b.constr ℕ (fun y ↦ (s.inj y.1).hom (MonoidAlgebra.single y.2 (1 : k)))
        (MonoidAlgebra.single (f i y) 1) = (s.inj i).hom (MonoidAlgebra.single y 1) := by
    rw [← hb, b.constr_basis]
  Cofan.IsColimit.mk _
    (fun s ↦ ofHom
      { toLinearMap := b.constr ℕ fun y ↦ (s.inj y.1).hom (MonoidAlgebra.single y.2 1)
        isIntertwining' g := by
          refine b.ext fun ⟨i, y⟩ ↦ ?_
          have h := hom_comm_apply (s.inj i) g (MonoidAlgebra.single y 1)
          rw [Representation.ofMulAction_single] at h
          rw [LinearMap.comp_apply, LinearMap.comp_apply, hb, Representation.ofMulAction_single,
            ← map_smul, hc, hc, h] })
    (fun s i ↦ ofMulAction_hom_ext fun y ↦ (congrArg _ (hF i y)).trans (hc s i y))
    (fun s m hm ↦ by
      refine ofMulAction_hom_ext fun x ↦ ?_
      obtain ⟨⟨i, y⟩, rfl⟩ := hf.surjective x
      have h := congr(($(hm i)).hom (MonoidAlgebra.single y 1))
      exact ((congrArg m.hom (hF i y)).symm.trans h).trans (hc s i y).symm)

/-- **The orbit decomposition of a permutation representation.** If the family `x` contains exactly
one point of each orbit of the group `G` on `X`, then `k[X]` is the coproduct of the permutation
representations of the orbits of the points `x i`. -/
def isColimitOrbitCofan [Group G] [MulAction G X] {x : ι → X}
    (hx : Function.Bijective fun i ↦ (Quotient.mk'' (x i) : orbitRel.Quotient G X)) :
    IsColimit (Cofan.mk (ofMulAction k G X) fun i ↦
      ((MulAction.orbitInclusion G (x i)).toRepRes (φ := MonoidHom.id G) :
        ofMulAction k G (orbit G (x i)) ⟶ ofMulAction k G X)) :=
  isColimitOfMulActionCofan k (fun i ↦ MulAction.orbitInclusion G (x i)) <| by
    simpa only [MulAction.orbitInclusion_apply] using (MulAction.bijective_sigma_orbit_iff G).2 hx

section Tensor

open CategoryTheory Limits MonoidalCategory

variable {k X : Type u} {G : Type v} {ι : Type w'} [CommRing k] [Group G] [MulAction G X]
  {x : ι → X}

/-- The tensor of a permutation representation with a representation is the coproduct of the
tensors over the orbits. -/
def _root_.Rep.isColimitOrbitTensorCofan (M : Rep.{u} k G)
    (hx : Function.Bijective fun i ↦ (Quotient.mk'' (x i) : orbitRel.Quotient G X)) :
    IsColimit (Cofan.mk (Rep.ofMulAction k G X ⊗ M) fun i ↦
      (((MulAction.orbitInclusion G (x i)).toRepRes (φ := MonoidHom.id G) :
        Rep.ofMulAction k G (orbit G (x i)) ⟶ Rep.ofMulAction k G X) ▷ M)) :=
  isColimitCofanMkObjOfIsColimit (tensorRight M) _ _ (isColimitOrbitCofan k hx)

end Tensor

end TauCeti
