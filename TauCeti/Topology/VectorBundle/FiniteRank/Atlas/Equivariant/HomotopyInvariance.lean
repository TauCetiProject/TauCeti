/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Topology.Homotopy.Basic
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Equivariant.Pullback

import Mathlib.Topology.Connected.Clopen
import TauCeti.Topology.Compactness.Compact
import TauCeti.Topology.Maps.IsClosedEmbedding
import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Chart
import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Equivariant.ClosedExtension
import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.HomotopyInvariance

/-!
# Equivariant homotopy invariance of pullbacks of `G`-vector bundles

Let `G` be a compact group and `X` a compact Hausdorff, or more generally a compact R₁, `G`-space.
Two equivariant maps `f₀ f₁ : X → Y` that are homotopic *through equivariant maps* pull a real or
complex `G`-vector bundle over `Y` back to isomorphic `G`-vector bundles over `X`. The homotopy
condition is `ContinuousMap.HomotopicWith` for the predicate `fun f ↦ ∀ g x, f (g • x) = g • f x`.

The charts of a `G`-vector bundle are not equivariant, so the chart-by-chart construction used
without a group action does not apply directly. Instead, regard the homotopy as an equivariant map
on `X × [0, 1]`, with the trivial action of `G` on `[0, 1]`, and let `B` be the bundle over
`X × [0, 1]` pulled back along it. For `s` in `[0, 1]`, the identity of the restriction
of `B` to the closed invariant slice `X × {s}` extends to an equivariant bundle map to `B` from the
bundle that is constant along `[0, 1]`, by
`TauCeti.EquivariantFiniteRankAtlas.full_pullbackFunctor_of_isClosedEmbedding`. The extension is
bijective on the fibres over an open set, which contains `X × {t}` for all `t` near `s` because `X`
is compact. So the isomorphism class of the restriction of `B` to `X × {t}` is locally constant in
`t`, hence constant.

## Main results

* `TauCeti.EquivariantFiniteRankAtlas.isIso_pullbackMap_iff`: an equivariant bundle map pulls back
  along `f` to an isomorphism exactly when it is bijective on the fibres over the image of `f`.
* `TauCeti.EquivariantFiniteRankAtlas.nonempty_pullback_iso_pullback_of_homotopicWith`: equivariant
  homotopy invariance of pullbacks.

## References

* G. Segal, *Equivariant K-theory*, Publ. Math. IHÉS 34 (1968), §1–2.
* M. F. Atiyah, *K-Theory*, W. A. Benjamin (1967), §1.4 and §1.6, for the argument by extension
  from slices.
-/

public section

open CategoryTheory Topology

namespace TauCeti.EquivariantFiniteRankAtlas

universe u v w z

section Field

variable {𝕜 : Type v} [NontriviallyNormedField 𝕜] {G : Type w} [Monoid G] [TopologicalSpace G]
  {X : Type u} [TopologicalSpace X] [MulAction G X] {Y : Type z} [TopologicalSpace Y]
  [MulAction G Y] [ContinuousSMul G Y] {A D : EquivariantFiniteRankAtlas 𝕜 G X}

/-- The pullback of an equivariant bundle map along an equivariant map `f` is an isomorphism exactly
when the bundle map is bijective on every fibre over the image of `f`. -/
theorem isIso_pullbackMap_iff {f : C(Y, X)} (hf : ∀ (g : G) (y : Y), f (g • y) = g • f y)
    (φ : A ⟶ D) :
    IsIso (pullbackMap f hf φ) ↔ ∀ y, Function.Bijective (φ.hom.fiberMap (f y)) := by
  rw [← isIso_iff_of_reflects_iso _ (forget 𝕜 G Y), forget_map, pullbackMap_hom]
  exact FiniteRankAtlas.isIso_pullbackMap_iff f φ.hom

end Field

variable {𝕜 : Type v} [RCLike 𝕜] {G : Type w} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]
  {X : Type u} [TopologicalSpace X] [CompactSpace X] [MulAction G X] [ContinuousSMul G X]

/-- Let `B` be a `G`-vector bundle over `X × T`, for a compact space `X` and the trivial action of
`G` on `T`. The restrictions of `B` to the slices `X × {t}` for `t` near `s` are isomorphic to its
restriction to `X × {s}`. -/
private theorem eventually_nonempty_pullback_iso_slice {T : Type z} [TopologicalSpace T] [T1Space T]
    [MulAction G T] [ContinuousSMul G T] [NormalSpace (X × T)] [ParacompactSpace (X × T)]
    (hT : ∀ (g : G) (t : T), g • t = t) (B : EquivariantFiniteRankAtlas 𝕜 G (X × T)) (s : T) :
    ∀ᶠ t in 𝓝 s, Nonempty
      (B.pullback ((ContinuousMap.id X).prodMk (.const X s))
          (fun g x ↦ by simp [hT]) ≅
        B.pullback ((ContinuousMap.id X).prodMk (.const X t))
          (fun g x ↦ by simp [hT])) := by
  let e (t : T) : C(X, X × T) := (ContinuousMap.id X).prodMk (.const X t)
  have he (t : T) (g : G) (x : X) : e t (g • x) = g • e t x := by simp [e, hT]
  -- Extend the restriction `E` of `B` to `X × {s}` constantly along `T`.
  let E := B.pullback (e s) (he s)
  let Q := E.pullback (ContinuousMap.fst : C(X × T, X)) fun _ _ ↦ by simp
  -- The composite of `e t` with the projection to `X` is the identity by definition. Using this
  -- avoids an isomorphism between the pullbacks along two equal maps.
  let α (t : T) : Q.pullback (e t) (he t) ≅ E := pullbackCompIso _ _ E ≪≫ pullbackIdIso E
  -- The identity of `E` over `X × {s}` extends to an equivariant bundle map `ψ : Q ⟶ B`.
  have := full_pullbackFunctor_of_isClosedEmbedding (𝕜 := 𝕜) (i := e s)
    (isClosedEmbedding_prodMkLeft s) (he s)
  obtain ⟨ψ, hψ⟩ := (pullbackFunctor 𝕜 G (e s) (he s)).map_surjective (X := Q) (Y := B) (α s).hom
  -- It is bijective over `X × {s}`, hence over `X × {t}` for `t` near `s`, as `X` is compact.
  have hs : ∀ x, Function.Bijective (ψ.hom.fiberMap (e s x)) :=
    (isIso_pullbackMap_iff (he s) ψ).1 <| (pullbackFunctor_map (he s) ψ).symm.trans hψ ▸
      (α s).isIso_hom
  have hopen := isOpen_forall_prodMk_mem (ι := id) continuous_id
    ((FiniteRankAtlas.isOpen_setOf_bijective_fiberMap ψ.hom).preimage continuous_swap)
  -- Here `hs` and `ht` are used through `e t x = (x, t)`, which holds by definition of `e`.
  filter_upwards [hopen.mem_nhds hs] with t ht
  have := (isIso_pullbackMap_iff (he t) ψ).2 ht
  exact ⟨(α t).symm ≪≫ asIso (pullbackMap (e t) (he t) ψ)⟩

/-- **Equivariant homotopy invariance of pullbacks.** Let `G` be a compact group and `X` a
compact R₁ `G`-space, for instance a compact Hausdorff one. If two equivariant maps
`f₀ f₁ : X → Y` are homotopic through equivariant maps, then the pullbacks along `f₀` and `f₁` of a
real or complex `G`-vector bundle over `Y` are isomorphic as `G`-vector bundles. -/
theorem nonempty_pullback_iso_pullback_of_homotopicWith [R1Space X] {Y : Type z}
    [TopologicalSpace Y] [MulAction G Y] (A : EquivariantFiniteRankAtlas 𝕜 G Y) {f₀ f₁ : C(X, Y)}
    (h : f₀.HomotopicWith f₁ fun f ↦ ∀ (g : G) (x : X), f (g • x) = g • f x)
    (hf₀ : ∀ (g : G) (x : X), f₀ (g • x) = g • f₀ x)
    (hf₁ : ∀ (g : G) (x : X), f₁ (g • x) = g • f₁ x) :
    Nonempty (A.pullback f₀ hf₀ ≅ A.pullback f₁ hf₁) := by
  obtain ⟨H⟩ := h
  -- Let `G` act trivially on `[0, 1]`, so that `H` is an equivariant map on `X × [0, 1]`.
  let _ : MulAction G unitInterval :=
    { smul := fun _ t ↦ t, one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl }
  have hT (g : G) (t : unitInterval) : g • t = t := rfl
  have : ContinuousSMul G unitInterval := ⟨continuous_snd⟩
  let K : C(X × unitInterval, Y) := H.toContinuousMap.comp .prodSwap
  have hK (g : G) (p : X × unitInterval) : K (g • p) = g • K p := by
    simpa [K, hT] using H.prop p.2 g p.1
  let e (t : unitInterval) : C(X, X × unitInterval) := (ContinuousMap.id X).prodMk (.const X t)
  have he (t : unitInterval) (g : G) (x : X) : e t (g • x) = g • e t x := by simp [e, hT]
  let P (s t : unitInterval) : Prop := Nonempty
    ((A.pullback K hK).pullback (e s) (he s) ≅
      (A.pullback K hK).pullback (e t) (he t))
  -- The slices of `K* A` over `X × {t}` are locally constant in `t`, hence constant.
  have : Std.Symm P := ⟨fun _ _ ↦ fun ⟨i⟩ ↦ ⟨i.symm⟩⟩
  obtain ⟨i⟩ : P 0 1 := PreconnectedSpace.induction₂ P
    (eventually_nonempty_pullback_iso_slice hT _)
    ⟨fun _ _ _ ⟨i⟩ ⟨j⟩ ↦ ⟨i ≪≫ j⟩⟩ 0 1
  have h₀ : K.comp (e 0) = f₀ := by ext; simp [K, e]
  have h₁ : K.comp (e 1) = f₁ := by ext; simp [K, e]
  simpa only [h₀, h₁] using
    Nonempty.intro ((pullbackCompIso _ hK A).symm ≪≫ i ≪≫ pullbackCompIso _ hK A)

end TauCeti.EquivariantFiniteRankAtlas
