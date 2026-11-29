/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.FiniteRank.Bundle.Atlas.Basic
public import TauCeti.Topology.VectorBundle.FiniteRank.Bundle.ULift.Basic

/-!
# Comparison of universe lifting with the forward atlas functor

`FiniteRankBundle.uliftFunctor 𝕜 X` commutes unconditionally with
`FiniteRankBundle.toAtlasFunctor 𝕜 X` up to the canonical natural isomorphism
`FiniteRankBundle.uliftToAtlasNatIso`, which is the identity on every coordinate fibre.
Combining this with full faithfulness of `toAtlasFunctor 𝕜 X` shows that `uliftFunctor 𝕜 X` is
unconditionally fully faithful (`FiniteRankBundle.fullyFaithfulUliftFunctor`). For the
conditional equivalence instance when `[UnivLE.{v, w}]` holds, see
`TauCeti.Topology.VectorBundle.FiniteRank.Bundle.ULift.Equivalence`.

## References

* A. Hatcher, *Vector Bundles and K-Theory*, §1.1.
* D. Husemoller, *Fibre Bundles*, Chapter 3.
-/

public section

open Bundle CategoryTheory

namespace TauCeti.FiniteRankBundle

universe w w' u v

variable {𝕜 : Type v} [NontriviallyNormedField 𝕜] {X : Type u} [TopologicalSpace X]

private noncomputable def uliftToAtlasIso (V : FiniteRankBundle.{w} 𝕜 X) :
    (toAtlasFunctor.{max w w'} 𝕜 X).obj V.ulift ≅ (toAtlasFunctor.{w} 𝕜 X).obj V :=
  FiniteRankAtlas.isoMk (fun x ↦ LinearEquiv.refl 𝕜 (V.toAtlas.Fiber x))
    (continuous_totalSpace_conj V.ulift.toAtlasHomeomorph.symm.continuous
      (V.toAtlasHomeomorph.continuous.comp V.uliftTotalSpaceHomeomorph.continuous)
      (f := fun q ↦ q.snd)
      (b := fun q ↦ V.fiberContinuousLinearEquiv q.proj q.snd.down)
      (toAtlasHomeomorph_symm_apply V.ulift)
      (fun q ↦ by
        simp only [Function.comp_apply, uliftTotalSpaceHomeomorph_apply, toAtlasHomeomorph_apply])
      (fun p ↦ by
        rw [fiberContinuousLinearEquiv_ulift.{w, w'} V p.proj,
          ContinuousLinearEquiv.symm_trans_apply, ContinuousLinearEquiv.ulift_symm_apply,
          ContinuousLinearEquiv.apply_symm_apply]
        exact LinearEquiv.refl_apply _)
      continuous_id)
    (continuous_totalSpace_conj V.toAtlasHomeomorph.symm.continuous
      (V.ulift.toAtlasHomeomorph.continuous.comp V.uliftTotalSpaceHomeomorph.symm.continuous)
      (f := fun q ↦ q.snd)
      (b := fun q ↦ V.ulift.fiberContinuousLinearEquiv q.proj (ULift.up q.snd))
      (toAtlasHomeomorph_symm_apply V)
      (fun q ↦ by
        simp only [Function.comp_apply, uliftTotalSpaceHomeomorph_symm_apply,
          toAtlasHomeomorph_apply]
        -- Align `TotalSpace Unit V.ulift.toAtlas.Fiber` with
        -- `TotalSpace Unit ((toAtlasFunctor 𝕜 X).obj V.ulift).Fiber` via `toAtlasFunctor_obj`.
        rfl)
      (fun p ↦ by
        rw [fiberContinuousLinearEquiv_ulift.{w, w'} V p.proj]
        exact ((V.fiberContinuousLinearEquiv p.proj).apply_symm_apply _).symm)
      continuous_id)

@[simp] private theorem fiberMap_uliftToAtlasIso_hom (V : FiniteRankBundle.{w} 𝕜 X) (x : X) :
    (uliftToAtlasIso.{w, w'} V).hom.fiberMap x = LinearMap.id :=
  (FiniteRankAtlas.fiberMap_isoMk_hom _ _ _ x).trans LinearEquiv.refl_toLinearMap

@[simp] private theorem fiberMap_uliftToAtlasIso_inv (V : FiniteRankBundle.{w} 𝕜 X) (x : X) :
    (uliftToAtlasIso.{w, w'} V).inv.fiberMap x = LinearMap.id :=
  (FiniteRankAtlas.fiberMap_isoMk_inv _ _ _ x).trans
    ((congrArg LinearEquiv.toLinearMap LinearEquiv.refl_symm).trans LinearEquiv.refl_toLinearMap)

variable (𝕜 X)

/-- `uliftFunctor` commutes with `toAtlasFunctor` up to canonical natural isomorphism,
given by the identity on every coordinate fibre. -/
noncomputable def uliftToAtlasNatIso :
    uliftFunctor.{w, w'} 𝕜 X ⋙ toAtlasFunctor.{max w w'} 𝕜 X ≅
      toAtlasFunctor.{w} 𝕜 X :=
  NatIso.ofComponents uliftToAtlasIso fun {V W} f ↦
    FiniteRankAtlas.hom_ext fun _ ↦ LinearMap.ext fun _ ↦ by
      simp only [Functor.comp_obj, Functor.comp_map, toAtlasFunctor_map,
        FiniteRankAtlas.fiberMap_comp, fiberMap_uliftToAtlasIso_hom, LinearMap.id_comp,
        LinearMap.comp_id]
      rw [fiberMap_toAtlasMap_apply, fiberMap_toAtlasMap_apply, fiberMap_uliftFunctor_map_apply,
        fiberContinuousLinearEquiv_uliftFunctor_obj, fiberContinuousLinearEquiv_uliftFunctor_obj,
        ContinuousLinearEquiv.symm_trans_apply, ContinuousLinearEquiv.trans_apply,
        ContinuousLinearEquiv.ulift_apply, ContinuousLinearEquiv.ulift_symm_apply]

variable {𝕜 X}

/-- On every coordinate fibre, the forward component of `uliftToAtlasNatIso` is the identity. -/
@[simp] theorem fiberMap_uliftToAtlasNatIso_hom_app (V : FiniteRankBundle.{w} 𝕜 X)
    (x : X) : ((uliftToAtlasNatIso.{w, w'} 𝕜 X).hom.app V).fiberMap x = LinearMap.id :=
  fiberMap_uliftToAtlasIso_hom V x

/-- On every coordinate fibre, the inverse component of `uliftToAtlasNatIso` is the identity. -/
@[simp] theorem fiberMap_uliftToAtlasNatIso_inv_app (V : FiniteRankBundle.{w} 𝕜 X)
    (x : X) : ((uliftToAtlasNatIso.{w, w'} 𝕜 X).inv.app V).fiberMap x = LinearMap.id :=
  fiberMap_uliftToAtlasIso_inv V x

variable (𝕜 X) in
/-- `uliftFunctor 𝕜 X` is unconditionally fully faithful in all universes `w, w', u, v`. -/
noncomputable def fullyFaithfulUliftFunctor : (uliftFunctor.{w, w'} 𝕜 X).FullyFaithful :=
  ((fullyFaithfulToAtlasFunctor.{w} (𝕜 := 𝕜) (X := X)).ofIso
    (uliftToAtlasNatIso.{w, w'} 𝕜 X).symm).ofCompFaithful

/-- Evaluating the descended morphism `(fullyFaithfulUliftFunctor 𝕜 X).preimage g` at a fibre
element `v` conjugates `g.fiberMap x` by `ULift.up` and `ULift.down`. -/
@[simp] theorem fiberMap_fullyFaithfulUliftFunctor_preimage_apply
    {V W : FiniteRankBundle.{w} 𝕜 X}
    (g : (uliftFunctor.{w, w'} 𝕜 X).obj V ⟶ (uliftFunctor.{w, w'} 𝕜 X).obj W)
    (x : X) (v : V.Fiber x) :
    ((fullyFaithfulUliftFunctor.{w, w'} 𝕜 X).preimage g).fiberMap x v =
      (g.fiberMap x (ULift.up v)).down := by
  have h := congrArg (fun h ↦ (h.fiberMap x (ULift.up v)).down)
    ((fullyFaithfulUliftFunctor.{w, w'} 𝕜 X).map_preimage g)
  simpa only [fiberMap_uliftFunctor_map_apply] using h

instance : (uliftFunctor.{w, w'} 𝕜 X).Full := (fullyFaithfulUliftFunctor 𝕜 X).full

instance : (uliftFunctor.{w, w'} 𝕜 X).Faithful := (fullyFaithfulUliftFunctor 𝕜 X).faithful

end TauCeti.FiniteRankBundle
