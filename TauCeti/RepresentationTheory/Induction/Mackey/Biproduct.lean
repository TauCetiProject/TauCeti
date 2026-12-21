/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Rep.DirectSum.Biproduct
public import TauCeti.RepresentationTheory.Induction.Mackey.Decomposition

/-!
# Mackey decomposition as a biproduct

For subgroups `H` and `K` of `G`, the canonical maps from the Mackey summands exhibit
the restriction to `K` of a representation induced from `H` as their biproduct whenever
that biproduct exists. In particular this applies when there are finitely many double
cosets, even for infinite groups.

We use the representatives and conventions of `Rep.mackeyDecomposition` (see Curtis and
Reiner, *Methods of Representation Theory*, Vol. I, §§10–11).
-/

public section

open CategoryTheory CategoryTheory.Limits Representation

namespace Rep

universe u

/-- The Mackey inclusions induce an isomorphism from the categorical biproduct over
`K \ G / H` to the restriction of the induced representation. -/
theorem isIso_biproductDesc_mackeyInclusion {k G : Type u} [CommRing k] [Group G]
    {H K : Subgroup G} (A : Rep.{u} k H)
    [HasBiproduct (fun D : DoubleCoset.Quotient (K : Set G) (H : Set G) ↦
      mackeySummand H K D.out A)] :
    IsIso (biproduct.desc fun D : DoubleCoset.Quotient (K : Set G) (H : Set G) ↦
      mackeyInclusion K D.out A) := by
  classical
  let B := fun D : DoubleCoset.Quotient (K : Set G) (H : Set G) ↦ mackeySummand H K D.out A
  let d := biproduct.desc (f := B) fun i ↦
    ofHom (IntertwiningMap.lof (fun j ↦ (B j).ρ) i)
  have : IsIso d := isIso_biproductDesc_lof B
  suffices biproduct.desc (f := B) (fun D ↦ mackeyInclusion K D.out A) =
      d ≫ (mackeyDecomposition A).inv by
    rw [this]
    infer_instance
  refine biproduct.hom_ext' _ _ fun D ↦ ?_
  unfold d
  rw [biproduct.ι_desc, biproduct.ι_desc_assoc]
  refine hom_ext (IntertwiningMap.ext (IndV.hom_ext _ _ fun u ↦ LinearMap.ext fun a ↦ ?_))
  rw [hom_comp_toLinearMap, hom_ofHom, IntertwiningMap.lof_toLinearMap]
  exact (mackeyInclusion_hom_apply_mk (K := K) D.out A u a).trans
    (mackeyDecomposition_inv_hom_apply_lof A D u a).symm

end Rep
