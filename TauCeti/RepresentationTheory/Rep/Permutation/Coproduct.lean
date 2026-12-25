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

## Main results

* `TauCeti.isSplitMono_toRepRes_orbitInclusion`: the representation on one orbit is a direct
  summand of `k[X]`.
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
  -- is `k[X]` by definition, and the type ascriptions and the statement of `hF` rely on that.
  let e := Equiv.ofBijective _ hf
  have he (i : ι) (y : Y i) : e.symm (f i y) = ⟨i, y⟩ := e.symm_apply_apply ⟨i, y⟩
  have hF (i : ι) (y : Y i) :
      ((f i).toRepRes (φ := MonoidHom.id G) : ofMulAction k G (Y i) ⟶ ofMulAction k G X).hom
        (MonoidAlgebra.single y 1) = MonoidAlgebra.single (f i y) 1 :=
    (f i).toRepRes_hom_single (φ := MonoidHom.id G) y (1 : k)
  Cofan.IsColimit.mk _
    (fun s ↦ ofMulActionLift s.pt
      (fun x ↦ (s.inj (e.symm x).1).hom (MonoidAlgebra.single (e.symm x).2 1)) fun g x ↦ by
        obtain ⟨⟨i, y⟩, rfl⟩ := e.surjective x
        rw [e.symm_apply_apply, Equiv.ofBijective_apply, ← (f i).map_smul, he,
          ofMulAction_hom_single_smul])
    (fun s i ↦ ofMulAction_hom_ext fun y ↦ by
      rw [cofan_mk_inj, Rep.hom_comp, Representation.IntertwiningMap.comp_apply, hF,
        ofMulActionLift_hom_single, one_smul, he])
    (fun s m hm ↦ by
      refine (ofMulActionLift_unique _ _ _ m fun x ↦ ?_).symm
      obtain ⟨⟨i, y⟩, rfl⟩ := e.surjective x
      rw [e.symm_apply_apply, ← hm i, cofan_mk_inj, Rep.hom_comp,
        Representation.IntertwiningMap.comp_apply, hF, Equiv.ofBijective_apply])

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

/-- **The representation on one orbit is a direct summand.** The inclusion `k[G x] ⟶ k[X]` of the
permutation representation on the orbit of `x` has a retraction, which vanishes on the other
orbits. -/
theorem isSplitMono_toRepRes_orbitInclusion [Group G] [MulAction G X] (x : X) :
    IsSplitMono ((MulAction.orbitInclusion G x).toRepRes (φ := MonoidHom.id G) :
      ofMulAction k G (orbit G x) ⟶ ofMulAction k G X) := by
  classical
  -- complete `x` to a family of representatives of the orbits
  obtain ⟨y, hy, i, rfl⟩ : ∃ y : orbitRel.Quotient G X → X,
      Function.Bijective (fun i ↦ (Quotient.mk'' (y i) : orbitRel.Quotient G X)) ∧
        ∃ i, y i = x := by
    refine ⟨Function.update Quotient.out (Quotient.mk'' x) x, ?_, _, Function.update_self _ _ _⟩
    convert Function.bijective_id using 1
    funext i
    rcases eq_or_ne i (Quotient.mk'' x) with rfl | hi
    · simp
    · simp [Function.update_of_ne hi]
  let hc := isColimitOrbitCofan k hy
  refine IsSplitMono.mk' ⟨Cofan.IsColimit.desc hc fun j ↦
    if h : j = i then eqToHom (by rw [h]) else 0, ?_⟩
  exact (Cofan.IsColimit.fac hc _ i).trans ((dite_eq_left rfl).trans (eqToHom_refl _ _))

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
