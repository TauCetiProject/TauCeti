/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.KTheory.Relative.Homotopy
public import TauCeti.Topology.KTheory.Relative.Triple
public import TauCeti.Topology.Homotopy.RelativeCylinder

import TauCeti.Data.Set.Function
import TauCeti.Topology.KTheory.Relative.Excision
import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.ClosedExtension

/-!
# The connecting map in relative topological `K`-theory

For closed subspaces `Z ⊆ Y` of a compact Hausdorff space `X`, and real or complex bundles, this
file constructs the connecting map

```text
δ : K(Y × [0, 1], Z × [0, 1] ∪ Y × {0, 1}) ──▶ K(X, Y)
```

(`TauCeti.RelativeTopologicalKZero.connecting`). Its source is `K⁻¹(Y, Z)`, written without a
quotient space. The map is natural, and it continues the exact sequence of the triple
`K(X, Y) → K(X, Z) → K(Y, Z)` two terms to the left:

```text
K(X × [0, 1], Z × [0, 1] ∪ X × {0, 1}) ──▶ K(Y × [0, 1], Z × [0, 1] ∪ Y × {0, 1}) ──δ──▶
  K(X, Y) ──▶ K(X, Z) ──▶ K(Y, Z)
```

The cone boundary `B = Z × [0, 1] ∪ X × {0} ∪ Y × {1}` in `X × [0, 1]` (`TauCeti.coneBoundary`)
gives the construction.
Restriction `K(X × [0, 1], B) → K(Y × [0, 1], Z × [0, 1] ∪ Y × {0, 1})` is an isomorphism, and `δ`
is its inverse followed by pullback along `x ↦ (x, 1)`. Restriction is injective because
`K(X × [0, 1], X × {0} ∪ Y × [0, 1])` vanishes. It is surjective because every class is represented
by an automorphism of a trivial bundle that is the identity at the parameter `0`, and such an
automorphism extends to `X × [0, 1]` as an endomorphism that is the identity over `X × {0}`.

## Sign convention

The cone parameter runs from `0` to `1`, and the end `1` counts positively. For bundles `E` and `F`
on `X` and an isomorphism `σ` over `Z × [0, 1] ∪ Y × {0, 1}` between their pullbacks to
`Y × [0, 1]`, the class of `σ` goes to `[E, F, σ₁] − [E, F, σ₀]`, where `σₜ` is the restriction of
`σ` to `Y × {t}`
(`TauCeti.RelativeTopologicalKZero.connecting_of`). Reversing the parameter negates `δ`
(`TauCeti.RelativeTopologicalKZero.connecting_pullback_prodMap_symm`).

## Main definitions

* `TauCeti.RelativeTopologicalKZero.connecting`: the connecting map. The subspaces that define the
  groups in degree `-1` are the boundaries `TauCeti.relativeCylinderBoundary` of relative cylinders.

## Main results

* `TauCeti.RelativeTopologicalKZero.connecting_of`: the connecting map on triples whose
  bundles are pulled back from `X`.
* `TauCeti.RelativeTopologicalKZero.exact_connecting_mapOfSubset`,
  `TauCeti.RelativeTopologicalKZero.exact_pullback_subsetCylinderInclusion_connecting`: exactness at
  `K(X, Y)` and at the source of `δ`.
* `TauCeti.RelativeTopologicalKZero.connecting_naturality`: naturality of the connecting map.
* `TauCeti.RelativeTopologicalKZero.connecting_pullback_prodMap_symm`: reversing the parameter.
* `TauCeti.RelativeTopologicalKZero.mapOfSubset_union_injective_of_retraction`:
  `K(X, Y ∪ Z) → K(X, Y)` is injective if `Z` is a retract of `X` by a retraction that
  preserves `Y`.
* `TauCeti.RelativeTopologicalKZero.toTopologicalKZero_union_injective_of_retraction`: for such a
  `Z`, if `K(X, Y) → K⁰(X)` is injective, then so is `K(X, Y ∪ Z) → K⁰(X)`.

## References

* A. Hatcher, *Vector Bundles and K-Theory*, version 2.2 (2017), Proposition 2.9 and Lemma 2.10.
* M. Karoubi, *K-Theory: An Introduction*, Grundlehren **226**, Springer (1978), Chapter II, §4.
* M. F. Atiyah, *K-Theory*, Benjamin (1967), §2.4.
-/

public section

open CategoryTheory CategoryTheory.Limits Topology

namespace TauCeti.RelativeTopologicalKZero

open FiniteRankAtlas

universe u u' v

section Extension

variable {𝕜 : Type v} [RCLike 𝕜] {X : Type u} [TopologicalSpace X]

/-- If `X` is a compact R₁ space and `P ⊆ X × [0, 1]` contains `X × {0}`, then every class of
`K(X × [0, 1], P)`, for real or complex bundles, is represented by an automorphism, over `P`, of a
trivial bundle that is the identity over `X × {0}`. -/
theorem exists_fiberMap_eq_id_and_eq_of_trivial_of_mk_zero_mem [CompactSpace X] [R1Space X]
    {P : Set (X × unitInterval)} (h₀ : ∀ x, (x, 0) ∈ P)
    (z : RelativeTopologicalKZero 𝕜 (X × unitInterval) P) :
    ∃ (n : ℕ) (τ : (restrictFunctor 𝕜 _ P).obj (trivial 𝕜 _ (.const _ n)) ≅
      (restrictFunctor 𝕜 _ P).obj (trivial 𝕜 _ (.const _ n))),
      (∀ x, τ.hom.fiberMap ⟨(x, 0), h₀ x⟩ = LinearMap.id) ∧ z = of ⟨_, _, τ⟩ := by
  -- As `K(X × [0, 1], X × {0})` vanishes, `z` has a representative `σ : A ≅ D` that agrees over
  -- `X × {0}` with an isomorphism `γ` over all of `X × [0, 1]`.
  let S : Set (X × unitInterval) := {p | p.2 = 0}
  have hS : IsClosed S := isClosed_singleton.preimage continuous_snd
  have hSP : Set.MapsTo (ContinuousMap.id (X × unitInterval)) S P := by
    rintro ⟨x, t⟩ (rfl : t = 0)
    exact h₀ x
  have : Subsingleton (RelativeTopologicalKZero 𝕜 (X × unitInterval) S) :=
    subsingleton_of_mul_mem (fun _ ↦ rfl) fun _ s t (ht : t = 0) ↦ by
      rw [ht, mul_zero]; exact rfl
  obtain ⟨A, D, σ, γ, rfl, hγ⟩ := exists_eq_of_and_fiberMap_eq_of_pullback_eq_zero hS (.id _) hSP
    (Subsingleton.elim (pullback 𝕜 (.id _) hSP z) 0)
  -- So `z` is also the class of the automorphism `β = σ ∘ γ⁻¹` of `D`, the identity over `X × {0}`.
  let R := restrictFunctor 𝕜 _ P
  let γ' : A ≅ D := (pullbackIdIso A).symm ≪≫ γ ≪≫ pullbackIdIso D
  let β : R.obj D ≅ R.obj D := (R.mapIso γ').symm ≪≫ σ
  let k : C(X, P) := ⟨fun x ↦ ⟨(x, 0), h₀ x⟩, by fun_prop⟩
  let K := pullbackFunctor 𝕜 k
  -- The fibres of `A` and `D` are literally those of their pullbacks along the identity, in which
  -- `hγ` is stated.
  have hβ : K.mapIso β = Iso.refl _ := by
    refine Iso.ext (FiniteRankAtlas.hom_ext fun x ↦ (fiberMap_pullbackMap k β.hom x).trans <|
      fiberMap_mapIso_symm_trans_eq_id γ' σ (k x) <| (hγ ⟨(x, 0), rfl⟩).symm.trans
        (fiberMap_pullbackIdIso_inv_comp_comp_hom γ.hom _).symm)
  -- Add the identity of a complement `C` of `D` in a trivial bundle.
  obtain ⟨n, C, ⟨e⟩⟩ := D.exists_biprod_iso_trivial
  let B := Functor.mapBiprodIso β (Iso.refl (R.obj C))
  have hB : K.mapIso B = Iso.refl _ := by
    rw [Functor.mapIso_mapBiprodIso, hβ, Functor.mapIso_refl]
    exact Functor.mapBiprodIso_refl
  let τ := (R.mapIso e).symm ≪≫ B ≪≫ R.mapIso e
  have hτ : K.mapIso τ = Iso.refl _ := by
    simp only [τ, Functor.mapIso_trans, hB, Functor.mapIso_symm]
    simp
  refine ⟨n, τ, fun x ↦ ?_, ?_⟩
  · exact (fiberMap_pullbackMap k τ.hom x).symm.trans <|
      (congrArg (fun i ↦ Hom.fiberMap i.hom x) hτ).trans (fiberMap_id _ x)
  · have hB' : of ⟨_, _, B ≪≫ R.mapIso e⟩ = of ⟨D, D, β⟩ :=
      (mk_of _).symm.trans <|
        (congrArg mk (RelativeK0.of_biprod_refl_trans_mapIso β C e)).trans (mk_of _)
    rw [of_trans, of_symm, of_mapIso, neg_zero, zero_add, hB', of_trans, of_symm, of_mapIso,
      neg_zero, zero_add]

end Extension

section Connecting

variable {𝕜 : Type v} [RCLike 𝕜] {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {Y Z : Set X}

/-- Let `A` be a bundle on `X`, and let `τ` be an automorphism, over `Z × [0, 1] ∪ Y × {0, 1}`, of
the pullback of `A` to `Y × [0, 1]`, with `τ` the identity at the parameter `0`. The class of `τ` is
the restriction of a class on `X × [0, 1]` relative to the cone boundary, whose pullback along
`x ↦ (x, 1)` is the class of `τ` at the parameter `1`. -/
private theorem exists_pullback_eq_of (hY : IsClosed Y) (hZ : IsClosed Z) (hZY : Z ⊆ Y)
    {A : FiniteRankAtlas 𝕜 X}
    (τ : (restrictFunctor 𝕜 (Y × unitInterval) (relativeCylinderBoundary (Subtype.val ⁻¹' Z))).obj
        ((A.pullback (.subtypeVal Y)).pullback .fst) ≅
      (restrictFunctor 𝕜 (Y × unitInterval) (relativeCylinderBoundary (Subtype.val ⁻¹' Z))).obj
        ((A.pullback (.subtypeVal Y)).pullback .fst))
    (hτ : ∀ y, τ.hom.fiberMap ⟨(y, 0), mk_zero_mem_relativeCylinderBoundary y⟩ = LinearMap.id) :
    ∃ v : RelativeTopologicalKZero 𝕜 (X × unitInterval) (coneBoundary Y Z),
      pullback 𝕜 (subsetCylinderInclusion Y) mapsTo_subsetCylinderInclusion_coneBoundary v =
          of ⟨_, _, τ⟩ ∧
        pullback 𝕜 (cylinderEnd X 1) mapsTo_cylinderEnd_one_coneBoundary v =
          of ⟨A, A, (pullbackFunctor 𝕜 (relativeCylinderEnd _ 1 (.inr rfl))).mapIso τ⟩ := by
  let J : Set (Y × unitInterval) := relativeCylinderBoundary (Subtype.val ⁻¹' Z)
  have hJ : IsClosed J := isClosed_relativeCylinderBoundary (hZ.preimage continuous_subtypeVal)
  let i : C(J, X × unitInterval) := (subsetCylinderInclusion Y).comp (.subtypeVal J)
  have hi : IsClosedEmbedding i :=
    (hY.isClosedEmbedding_subtypeVal.prodMap .id).comp hJ.isClosedEmbedding_subtypeVal
  -- The projection of `i w` to `X` is that of `w`, so the iterated pullbacks of `A` to `J`, here
  -- and in the first restriction below, are literally equal (`FiniteRankAtlas.pullback_comp`).
  obtain ⟨h, h₀, h₁⟩ := exists_hom_of_fiberMap_eq_id hi (A := A) τ.hom
    fun w ↦ ⟨⟨(w.val.1, 0), mk_zero_mem_relativeCylinderBoundary _⟩, rfl, hτ _⟩
  have hJb (w : J) : Function.Bijective (h.fiberMap (i w)) :=
    h₁ w ▸ (isIso_iff_bijective τ.hom).1 inferInstance w
  have hb : ∀ p ∈ coneBoundary Y Z, Function.Bijective (h.fiberMap p) := by
    rintro ⟨x, t⟩ hp
    obtain (rfl : t = 0) | ⟨hx, rfl : t = 1⟩ | hx := mem_coneBoundary.1 hp
    · exact h₀ x ▸ Function.bijective_id
    · exact hJb ⟨(⟨x, hx⟩, 1), mk_one_mem_relativeCylinderBoundary _⟩
    · exact hJb ⟨(⟨x, hZY hx⟩, t), mem_relativeCylinderBoundary.2 (.inr (.inr hx))⟩
  refine ⟨ofHom h hb, ?_, ?_⟩
  · rw [pullback_ofHom, ofHom_def]
    refine congrArg (fun τ ↦ of ⟨_, _, τ⟩) (Iso.ext (FiniteRankAtlas.hom_ext fun w ↦ ?_))
    exact (fiberMap_pullbackIsoOfBijective_hom _ _ _ w).trans <|
      (fiberMap_pullbackMap (subsetCylinderInclusion Y) h w).trans (h₁ w)
  · rw [pullback_ofHom, ofHom_def]
    -- The pullback of `A` along `fst ∘ cylinderEnd X 1` is literally that along the identity.
    refine of_eq_of_pullback_id fun y ↦ ?_
    exact (fiberMap_pullbackIsoOfBijective_hom _ _ _ y).trans <|
      (fiberMap_pullbackMap (cylinderEnd X 1) h y).trans <|
        (h₁ ⟨(y, 1), mk_one_mem_relativeCylinderBoundary y⟩).trans <|
          (fiberMap_pullbackMap (relativeCylinderEnd _ 1 (.inr rfl)) τ.hom y).symm

/-- Restriction `K(X × [0, 1], B) → K(Y × [0, 1], Z × [0, 1] ∪ Y × {0, 1})` is injective, for closed
subspaces `Z ⊆ Y` of `X` and the cone boundary `B = Z × [0, 1] ∪ X × {0} ∪ Y × {1}`. -/
private theorem pullback_subsetCylinderInclusion_injective (hY : IsClosed Y) (hZ : IsClosed Z)
    (hZY : Z ⊆ Y) : Function.Injective
      (pullback 𝕜 (subsetCylinderInclusion Y)
        (mapsTo_subsetCylinderInclusion_coneBoundary (Z := Z))) := by
  refine (injective_iff_map_eq_zero _).2 fun z hz ↦ ?_
  have : CompactSpace Y := isCompact_iff_compactSpace.1 hY.isCompact
  -- By excision the kernel is the image of `K(X × [0, 1], P)`, which vanishes.
  let P : Set (X × unitInterval) := {p | p.2 = 0 ∨ p.1 ∈ Y}
  have hP : IsClosed P :=
    (isClosed_singleton.preimage continuous_snd).union (hY.preimage continuous_fst)
  have : CompactSpace P := isCompact_iff_compactSpace.1 hP.isCompact
  have hBP : coneBoundary Y Z ⊆ P := by
    intro p hp
    rcases mem_coneBoundary.1 hp with h | h | h
    exacts [.inl h, .inr h.1, .inr (hZY h)]
  have hbij : Set.BijOn (subsetCylinderInclusion Y) (relativeCylinderBoundary (Subtype.val ⁻¹' Z))ᶜ
      (P \ coneBoundary Y Z) := by
    have hpre : subsetCylinderInclusion Y ⁻¹' (P \ coneBoundary Y Z) =
        (relativeCylinderBoundary (Subtype.val ⁻¹' Z))ᶜ := by
      ext p
      simp [P]
    rw [← hpre, Set.bijOn_preimage_iff]
    refine ⟨(Subtype.val_injective.prodMap Function.injective_id).injOn, fun p hp ↦ ?_⟩
    have hpY : p.1 ∈ Y := hp.1.resolve_left fun h ↦ hp.2 (mem_coneBoundary.2 (.inl h))
    exact ⟨(⟨p.1, hpY⟩, p.2), subsetCylinderInclusion_apply _⟩
  obtain ⟨w, rfl⟩ := (exact_mapOfSubset_pullback_of_bijOn (isClosed_coneBoundary hY hZ) hBP
    (subsetCylinderInclusion Y) mapsTo_subsetCylinderInclusion_coneBoundary hbij z).1 hz
  have : Subsingleton (RelativeTopologicalKZero 𝕜 (X × unitInterval) P) :=
    subsingleton_of_mul_mem (fun _ ↦ .inl rfl) fun _ s t h ↦ h.imp_left fun (h : t = 0) ↦ by
      rw [h, mul_zero]
  rw [Subsingleton.elim w 0, map_zero]

/-- Restriction `K(X × [0, 1], B) → K(Y × [0, 1], Z × [0, 1] ∪ Y × {0, 1})` is bijective, for closed
subspaces `Z ⊆ Y` of a compact Hausdorff space `X` and the cone boundary
`B = Z × [0, 1] ∪ X × {0} ∪ Y × {1}`. -/
theorem pullback_subsetCylinderInclusion_bijective (hY : IsClosed Y) (hZ : IsClosed Z)
    (hZY : Z ⊆ Y) :
    Function.Bijective (pullback 𝕜 (subsetCylinderInclusion Y)
      (mapsTo_subsetCylinderInclusion_coneBoundary (Z := Z))) := by
  refine ⟨pullback_subsetCylinderInclusion_injective hY hZ hZY, fun w ↦ ?_⟩
  have : CompactSpace Y := isCompact_iff_compactSpace.1 hY.isCompact
  obtain ⟨n, τ, hτ, rfl⟩ := exists_fiberMap_eq_id_and_eq_of_trivial_of_mk_zero_mem
    (P := relativeCylinderBoundary (Subtype.val ⁻¹' Z)) mk_zero_mem_relativeCylinderBoundary w
  -- The pullback of a trivial bundle is literally a trivial bundle.
  obtain ⟨v, hv, -⟩ := exists_pullback_eq_of hY hZ hZY (A := trivial 𝕜 X (.const X n)) τ hτ
  exact ⟨v, hv⟩

/-- The connecting map `δ : K(Y × [0, 1], Z × [0, 1] ∪ Y × {0, 1}) → K(X, Y)`, for closed subspaces
`Z ⊆ Y` of a compact Hausdorff space `X`. A class in the source is the restriction of a unique class
on `X × [0, 1]` relative to the cone boundary `Z × [0, 1] ∪ X × {0} ∪ Y × {1}`, and `δ` sends it to
the pullback of the latter along `x ↦ (x, 1)`. The formula on triples whose bundles are pulled back
from `X` is `TauCeti.RelativeTopologicalKZero.connecting_of`. -/
noncomputable def connecting (hY : IsClosed Y) (hZ : IsClosed Z) (hZY : Z ⊆ Y) :
    RelativeTopologicalKZero 𝕜 (Y × unitInterval) (relativeCylinderBoundary (Subtype.val ⁻¹' Z)) →+
      RelativeTopologicalKZero 𝕜 X Y :=
  (pullback 𝕜 (cylinderEnd X 1) mapsTo_cylinderEnd_one_coneBoundary).comp
    (AddEquiv.ofBijective _
      (pullback_subsetCylinderInclusion_bijective hY hZ hZY)).symm.toAddMonoidHom

/-- The characterization of the connecting map by classes relative to the cone boundary. -/
@[simp]
theorem connecting_pullback_subsetCylinderInclusion (hY : IsClosed Y) (hZ : IsClosed Z)
    (hZY : Z ⊆ Y)
    (v : RelativeTopologicalKZero 𝕜 (X × unitInterval) (coneBoundary Y Z)) :
    connecting hY hZ hZY
        (pullback 𝕜 (subsetCylinderInclusion Y) mapsTo_subsetCylinderInclusion_coneBoundary v) =
      pullback 𝕜 (cylinderEnd X 1) mapsTo_cylinderEnd_one_coneBoundary v :=
  congrArg (pullback 𝕜 (cylinderEnd X 1) mapsTo_cylinderEnd_one_coneBoundary)
    ((AddEquiv.ofBijective _
      (pullback_subsetCylinderInclusion_bijective hY hZ hZY)).symm_apply_apply v)

/-- The connecting map on triples whose bundles are pulled back from `X`. Let `E` and `F` be bundles
on `X`, and let `σ` be an isomorphism over `Z × [0, 1] ∪ Y × {0, 1}` between their pullbacks to
`Y × [0, 1]`. Then `δ` sends the class of `σ` to `[E, F, σ₁] − [E, F, σ₀]`, where `σₜ` is the
restriction of `σ` to `Y × {t}`. -/
theorem connecting_of (hY : IsClosed Y) (hZ : IsClosed Z) (hZY : Z ⊆ Y) {A D : FiniteRankAtlas 𝕜 X}
    (σ : (restrictFunctor 𝕜 (Y × unitInterval) (relativeCylinderBoundary (Subtype.val ⁻¹' Z))).obj
        ((A.pullback (.subtypeVal Y)).pullback .fst) ≅
      (restrictFunctor 𝕜 (Y × unitInterval) (relativeCylinderBoundary (Subtype.val ⁻¹' Z))).obj
        ((D.pullback (.subtypeVal Y)).pullback .fst)) :
    connecting hY hZ hZY (of ⟨_, _, σ⟩) =
      of ⟨A, D, (pullbackFunctor 𝕜 (relativeCylinderEnd _ 1 (.inr rfl))).mapIso σ⟩ -
        of ⟨A, D, (pullbackFunctor 𝕜 (relativeCylinderEnd _ 0 (.inl rfl))).mapIso σ⟩ := by
  let J : Set (Y × unitInterval) := relativeCylinderBoundary (Subtype.val ⁻¹' Z)
  let e₀ : C(Y, J) := relativeCylinderEnd _ 0 (.inl rfl)
  let e₁ : C(Y, J) := relativeCylinderEnd _ 1 (.inr rfl)
  -- Pulling back a bundle on `X` to `Y`, to `Y × [0, 1]` and along an end is literally restricting
  -- it to `Y`, and its fibre over `(y, t)` is literally its fibre over `y`. The types below use
  -- this.
  let σ₀ : (restrictFunctor 𝕜 X Y).obj A ≅ (restrictFunctor 𝕜 X Y).obj D :=
    (pullbackFunctor 𝕜 e₀).mapIso σ
  let σ₁ : (restrictFunctor 𝕜 X Y).obj A ≅ (restrictFunctor 𝕜 X Y).obj D :=
    (pullbackFunctor 𝕜 e₁).mapIso σ
  let R := restrictFunctor 𝕜 (Y × unitInterval) J
  let κ : (A.pullback (.subtypeVal Y)).pullback (.fst : C(Y × unitInterval, Y)) ≅
    (D.pullback (.subtypeVal Y)).pullback .fst := (pullbackFunctor 𝕜 .fst).mapIso σ₀
  let τ : R.obj ((A.pullback (.subtypeVal Y)).pullback .fst) ≅
    R.obj ((A.pullback (.subtypeVal Y)).pullback .fst) := σ ≪≫ (R.mapIso κ).symm
  -- Over `(y, t)` the isomorphism `τ` is `σ₀⁻¹ ∘ σ`.
  let r (y : Y) (t : unitInterval) (ht : (y, t) ∈ J) :
    A.Fiber y →ₗ[𝕜] D.Fiber y := σ.hom.fiberMap ⟨(y, t), ht⟩
  have hτ (y : Y) (t : unitInterval) (ht : (y, t) ∈ J) :
      τ.hom.fiberMap ⟨(y, t), ht⟩ = σ₀.inv.fiberMap y ∘ₗ r y t ht :=
    (fiberMap_comp _ _ _).trans <| congrArg (· ∘ₗ r y t ht) <|
      (fiberMap_pullbackMap (.subtypeVal J) κ.inv _).trans (fiberMap_pullbackMap .fst σ₀.inv _)
  have hσ₀ (y : Y) : σ₀.hom.fiberMap y = r y 0 (mk_zero_mem_relativeCylinderBoundary y) :=
    fiberMap_pullbackMap e₀ σ.hom y
  have hσ₁ (y : Y) : σ₁.hom.fiberMap y = r y 1 (mk_one_mem_relativeCylinderBoundary y) :=
    fiberMap_pullbackMap e₁ σ.hom y
  obtain ⟨v, hv, hv₁⟩ := exists_pullback_eq_of hY hZ hZY τ fun y ↦
    (hτ y 0 _).trans <| (congrArg (σ₀.inv.fiberMap y ∘ₗ ·) (hσ₀ y).symm).trans
      (σ₀.finiteRankAtlas_fiberMap_hom_inv_id y)
  have hσ : of ⟨_, _, σ⟩ = of ⟨_, _, τ⟩ := by
    rw [of_trans, of_symm, of_mapIso, neg_zero, add_zero]
  have h : (pullbackFunctor 𝕜 e₁).mapIso τ = σ₁ ≪≫ σ₀.symm :=
    Iso.ext <| FiniteRankAtlas.hom_ext fun y ↦ (fiberMap_pullbackMap e₁ τ.hom y).trans <|
      (hτ y 1 _).trans <| (congrArg (σ₀.inv.fiberMap y ∘ₗ ·) (hσ₁ y).symm).trans
        (fiberMap_comp σ₁.hom σ₀.inv y).symm
  rw [hσ, ← hv, connecting_pullback_subsetCylinderInclusion, hv₁, h, of_trans, of_symm,
    ← sub_eq_add_neg]

/-- Exactness at `K(X, Y)`: a class of `K(X, Y)` maps to `0` in `K(X, Z)` if and only if it is in
the image of the connecting map. -/
theorem exact_connecting_mapOfSubset (hY : IsClosed Y) (hZ : IsClosed Z) (hZY : Z ⊆ Y) :
    Function.Exact (connecting (𝕜 := 𝕜) hY hZ hZY) (mapOfSubset 𝕜 hZY) := by
  let B : Set (X × unitInterval) := coneBoundary Y Z
  have hB : IsClosed B := isClosed_coneBoundary hY hZ
  refine fun a ↦ ⟨fun ha ↦ ?_, ?_⟩
  · -- Pull `a` back to the cylinder, relative to the part `C` of `B` away from `X × {0}`.
    let C : Set (X × unitInterval) := {p | p.1 ∈ Y ∧ p.2 = 1 ∨ p.1 ∈ Z}
    have hC : IsClosed C := ((hY.preimage continuous_fst).inter
      (isClosed_singleton.preimage continuous_snd)).union (hZ.preimage continuous_fst)
    have hCB : C ⊆ B := fun p hp ↦ mem_coneBoundary.2 (.inr hp)
    have hCY : Set.MapsTo (ContinuousMap.fst : C(X × unitInterval, X)) C Y :=
      fun p hp ↦ hp.elim And.left fun h ↦ hZY h
    have : CompactSpace B := isCompact_iff_compactSpace.1 hB.isCompact
    -- By excision, its restriction to `(B, C)` is determined on `X × {0}`, where it is the image of
    -- `a` in `K(X, Z)`.
    have hk : Set.MapsTo (cylinderEnd X 0) Z C := fun _ h ↦ .inr h
    have hbij : Set.BijOn (cylinderEnd X 0) Zᶜ (B \ C) := by
      have hpre : cylinderEnd X 0 ⁻¹' (B \ C) = Zᶜ := by
        ext x
        simp [B, C]
      rw [← hpre, Set.bijOn_preimage_iff]
      refine ⟨fun x _ y _ h ↦ congrArg Prod.fst h, ?_⟩
      rintro ⟨x, t⟩ ⟨hp, h⟩
      obtain (rfl : t = 0) | hx := mem_coneBoundary.1 hp
      exacts [⟨x, cylinderEnd_apply 0 x⟩, absurd hx h]
    -- The composite `fst ∘ cylinderEnd X t` is literally the identity, for `t = 0` here and for
    -- `t = 1` at the end.
    obtain ⟨v, hv⟩ := (exact_mapOfSubset_pullback_of_bijOn (𝕜 := 𝕜) hC hCB (cylinderEnd X 0) hk
      hbij (pullback 𝕜 .fst hCY a)).1 <|
        (pullback_pullback .fst hCY _ _ a).trans <|
          (DFunLike.congr_fun (mapOfSubset_def hZY) a).symm.trans ha
    have h₁ : Set.MapsTo (cylinderEnd X 1) Y C := fun _ h ↦ .inl ⟨h, rfl⟩
    refine ⟨pullback 𝕜 (subsetCylinderInclusion Y)
      mapsTo_subsetCylinderInclusion_coneBoundary v, ?_⟩
    refine (connecting_pullback_subsetCylinderInclusion hY hZ hZY v).trans <|
      (pullback_mapOfSubset hCB (cylinderEnd X 1) h₁ v).symm.trans ?_
    rw [hv]
    exact (pullback_pullback .fst hCY (cylinderEnd X 1) h₁ a).trans
      (DFunLike.congr_fun (pullback_id 𝕜 X Y) a)
  · rintro ⟨w, rfl⟩
    obtain ⟨v, rfl⟩ := (pullback_subsetCylinderInclusion_bijective hY hZ hZY).2 w
    have h₀ : Set.MapsTo (cylinderEnd X 0) Set.univ B :=
      fun _ _ ↦ mem_coneBoundary.2 (.inl rfl)
    have h : (cylinderEnd X 1).HomotopicWith (cylinderEnd X 0) fun f ↦ Set.MapsTo f Z B :=
      ⟨⟨⟨⟨fun p ↦ (p.2, unitInterval.symm p.1), by fun_prop⟩, fun x ↦ by simp, fun x ↦ by simp⟩,
        fun _ _ hx ↦ mem_coneBoundary.2 (.inr (.inr hx))⟩⟩
    rw [connecting_pullback_subsetCylinderInclusion, mapOfSubset_pullback,
      pullback_eq_of_homotopicWith h _ (h₀.mono_left (Set.subset_univ Z)),
      pullback_eq_zero_of_mapsTo_univ _ _ h₀, zero_apply]

/-- Exactness at the source of the connecting map: the kernel of `δ` is the image of the restriction
map from `K(X × [0, 1], Z × [0, 1] ∪ X × {0, 1})`. -/
theorem exact_pullback_subsetCylinderInclusion_connecting (hY : IsClosed Y) (hZ : IsClosed Z)
    (hZY : Z ⊆ Y) :
    Function.Exact (pullback 𝕜 (subsetCylinderInclusion Y)
        (mapsTo_subsetCylinderInclusion_coneBoundary.mono_right
          coneBoundary_subset_relativeCylinderBoundary))
      (connecting (𝕜 := 𝕜) hY hZ hZY) := by
  let B : Set (X × unitInterval) := coneBoundary Y Z
  let P : Set (X × unitInterval) := relativeCylinderBoundary Z
  have hB : IsClosed B := isClosed_coneBoundary hY hZ
  have hBP : B ⊆ P := coneBoundary_subset_relativeCylinderBoundary
  refine fun w ↦ ⟨fun hw ↦ ?_, ?_⟩
  · obtain ⟨v, rfl⟩ := (pullback_subsetCylinderInclusion_bijective hY hZ hZY).2 w
    rw [connecting_pullback_subsetCylinderInclusion] at hw
    have := compactSpace_relativeCylinderBoundary hZ
    have hbij : Set.BijOn (cylinderEnd X 1) Yᶜ (P \ B) := by
      have hpre : cylinderEnd X 1 ⁻¹' (P \ B) = Yᶜ := by
        ext x
        simpa [P, B] using fun hx h ↦ hx (hZY h)
      rw [← hpre, Set.bijOn_preimage_iff]
      refine ⟨fun x _ y _ h ↦ congrArg Prod.fst h, ?_⟩
      rintro ⟨x, t⟩ ⟨hp, h⟩
      obtain hx | (rfl : t = 1) | hx := mem_relativeCylinderBoundary.1 hp
      exacts [absurd (mem_coneBoundary.2 (.inl hx)) h, ⟨x, cylinderEnd_apply 1 x⟩,
        absurd (mem_coneBoundary.2 (.inr (.inr hx))) h]
    obtain ⟨u, rfl⟩ := (exact_mapOfSubset_pullback_of_bijOn hB hBP (cylinderEnd X 1)
      mapsTo_cylinderEnd_one_coneBoundary hbij v).1 hw
    exact ⟨u, (pullback_mapOfSubset _ _ _ u).symm⟩
  · rintro ⟨u, rfl⟩
    have h₁ : Set.MapsTo (cylinderEnd X 1) Set.univ P :=
      fun x _ ↦ mk_one_mem_relativeCylinderBoundary x
    rw [← pullback_mapOfSubset hBP _ mapsTo_subsetCylinderInclusion_coneBoundary,
      connecting_pullback_subsetCylinderInclusion, pullback_mapOfSubset,
      pullback_eq_zero_of_mapsTo_univ _ _ h₁, zero_apply]

/-- The connecting map is natural for maps of triples `(X, Y, Z) → (X', Y', Z')`. -/
theorem connecting_naturality {X' : Type u'} [TopologicalSpace X'] [CompactSpace X'] [T2Space X']
    {Y' Z' : Set X'} (hY : IsClosed Y) (hZ : IsClosed Z) (hZY : Z ⊆ Y) (hY' : IsClosed Y')
    (hZ' : IsClosed Z') (hZY' : Z' ⊆ Y') (f : C(X, X')) (hfY : Set.MapsTo f Y Y')
    (hfZ : Set.MapsTo f Z Z')
    (w : RelativeTopologicalKZero 𝕜 (Y' × unitInterval)
      (relativeCylinderBoundary (Subtype.val ⁻¹' Z'))) :
    connecting hY hZ hZY (pullback 𝕜 _ (mapsTo_prodMap_relativeCylinderBoundary
        (f := ⟨hfY.restrict f Y Y', f.continuous.restrict hfY⟩) fun _ h ↦ hfZ h) w) =
      pullback 𝕜 f hfY (connecting hY' hZ' hZY' w) := by
  obtain ⟨v, rfl⟩ := (pullback_subsetCylinderInclusion_bijective hY' hZ' hZY').2 w
  let F : C(X × unitInterval, X' × unitInterval) := f.prodMap (.id _)
  have hF : Set.MapsTo F (coneBoundary Y Z) (coneBoundary Y' Z') :=
    fun p hp ↦ mem_coneBoundary.2 <| (mem_coneBoundary.1 hp).imp_right
      (Or.imp (And.imp_left fun h ↦ hfY h) fun h ↦ hfZ h)
  rw [connecting_pullback_subsetCylinderInclusion, pullback_pullback]
  -- Both composites `Y × [0, 1] → X' × [0, 1]` are `(y, t) ↦ (f y, t)`.
  refine (congrArg (connecting hY hZ hZY)
    (pullback_pullback F hF (subsetCylinderInclusion Y) mapsTo_subsetCylinderInclusion_coneBoundary
      v)).symm.trans ?_
  rw [connecting_pullback_subsetCylinderInclusion]
  -- Both composites `X → X' × [0, 1]` are literally `x ↦ (f x, 1)`.
  exact (pullback_pullback F hF _ mapsTo_cylinderEnd_one_coneBoundary v).trans
    (pullback_pullback (cylinderEnd X' 1) mapsTo_cylinderEnd_one_coneBoundary f hfY v).symm

/-- Reversing the cone parameter negates the connecting map. -/
theorem connecting_pullback_prodMap_symm (hY : IsClosed Y) (hZ : IsClosed Z) (hZY : Z ⊆ Y)
    (w : RelativeTopologicalKZero 𝕜 (Y × unitInterval)
      (relativeCylinderBoundary (Subtype.val ⁻¹' Z))) :
    connecting hY hZ hZY (pullback 𝕜 _ mapsTo_prodMap_symm_relativeCylinderBoundary w) =
      -connecting hY hZ hZY w := by
  have : CompactSpace Y := isCompact_iff_compactSpace.1 hY.isCompact
  obtain ⟨n, τ, -, rfl⟩ := exists_fiberMap_eq_id_and_eq_of_trivial_of_mk_zero_mem
    (P := relativeCylinderBoundary (Subtype.val ⁻¹' Z)) mk_zero_mem_relativeCylinderBoundary w
  -- The bundle under `τ` is literally the pullback of the trivial bundle `A` on `X`.
  let A := trivial 𝕜 X (.const X n)
  let J : Set (Y × unitInterval) := relativeCylinderBoundary (Subtype.val ⁻¹' Z)
  have h : Set.MapsTo (ContinuousMap.prodMap (.id Y)
      ⟨unitInterval.symm, unitInterval.continuous_symm⟩) J J :=
    mapsTo_prodMap_symm_relativeCylinderBoundary
  let q : C(J, J) := ⟨h.restrict _ J J, (ContinuousMap.continuous _).restrict h⟩
  -- The map `q` does not change the projection to `Y`, so the pullback along `q` of a bundle pulled
  -- back from `Y` is literally that bundle (`FiniteRankAtlas.pullback_comp`). The statement of
  -- `key` and the use of `connecting_of` for the pullback of `τ` along `q` rely on this.
  -- The reversed isomorphism at an end `s` is `τ` at the other end `t`.
  have key (s t : unitInterval) (hs : s = 0 ∨ s = 1) (ht : t = 0 ∨ t = 1)
      (hst : unitInterval.symm s = t) :
      (pullbackFunctor 𝕜 (relativeCylinderEnd (Subtype.val ⁻¹' Z) s hs)).mapIso
          ((pullbackFunctor 𝕜 q).mapIso τ) =
        (pullbackFunctor 𝕜 (relativeCylinderEnd (Subtype.val ⁻¹' Z) t ht)).mapIso τ := by
    subst hst
    exact Iso.ext <| FiniteRankAtlas.hom_ext fun y ↦
      (fiberMap_pullbackMap _ (pullbackMap q τ.hom) y).trans <|
        (fiberMap_pullbackMap q τ.hom _).trans
          (fiberMap_pullbackMap (relativeCylinderEnd _ _ ht) τ.hom y).symm
  refine (congrArg (connecting hY hZ hZY) (pullback_of _ h τ)).trans <|
    (connecting_of hY hZ hZY (A := A) (D := A) _).trans <| Eq.trans ?_
      (congrArg Neg.neg (connecting_of hY hZ hZY (A := A) (D := A) τ)).symm
  rw [neg_sub]
  exact congrArg₂ (fun σ σ' ↦ of ⟨A, A, σ⟩ - of ⟨A, A, σ'⟩)
    (key 1 0 (.inr rfl) (.inl rfl) unitInterval.symm_one)
    (key 0 1 (.inl rfl) (.inr rfl) unitInterval.symm_zero)

/-- Let `X` be a compact Hausdorff space, `Y` a closed subspace of `X`, and `r : X → Z` a retraction
onto a subspace with `r(Y) ⊆ Y`. Then `K(X, Y ∪ Z) → K(X, Y)` is injective: the connecting map of
the triple `(X, Y ∪ Z, Y)` vanishes, as `r` extends the classes of `K⁻¹(Y ∪ Z, Y)` to `(X, Y)`. -/
theorem mapOfSubset_union_injective_of_retraction (hY : IsClosed Y) (r : C(X, Z))
    (hr : r.comp (.subtypeVal Z) = .id Z) (hrY : ∀ y ∈ Y, (r y : X) ∈ Y) :
    Function.Injective (mapOfSubset 𝕜 (Set.subset_union_left : Y ⊆ Y ∪ Z)) := by
  have hZ : IsClosed Z := Subtype.range_val (s := Z) ▸
    Function.LeftInverse.isClosed_range (DFunLike.congr_fun hr) r.continuous continuous_subtypeVal
  have hW := hY.union hZ
  have := isCompact_iff_compactSpace.1 hW.isCompact
  have := isCompact_iff_compactSpace.1 hZ.isCompact
  refine (injective_iff_map_eq_zero _).2 fun z hz ↦ ?_
  obtain ⟨w, rfl⟩ := (exact_connecting_mapOfSubset hW hY Set.subset_union_left z).1 hz
  let i : C(Z, (Y ∪ Z : Set X)) := .inclusion Set.subset_union_right
  have hi : Set.MapsTo i (Subtype.val ⁻¹' Y) (Subtype.val ⁻¹' Y) := fun _ h ↦ h
  have hir : Set.MapsTo (i.comp r) Y (Subtype.val ⁻¹' Y) := hrY
  refine (exact_pullback_subsetCylinderInclusion_connecting hW hY Set.subset_union_left _).2
    ⟨pullback 𝕜 _ (mapsTo_prodMap_relativeCylinderBoundary hir) w, ?_⟩
  -- By excision it is enough to compare the two classes on the cylinder over `Z`, which `r` fixes.
  refine (pullback_bijective_of_bijOn (𝕜 := 𝕜) (i.prodMap (.id unitInterval))
    (mapsTo_prodMap_relativeCylinderBoundary hi)
    (isClosed_relativeCylinderBoundary (hY.preimage continuous_subtypeVal)) ?_).1 ?_
  · have hmem (p : Z × unitInterval) : i.prodMap (.id unitInterval) p ∈
        relativeCylinderBoundary (Subtype.val ⁻¹' Y) ↔
          p ∈ relativeCylinderBoundary (Subtype.val ⁻¹' Y) := by
      simp [i]
    refine ⟨fun p hp h ↦ hp ((hmem p).1 h), ((Set.inclusion_injective
      Set.subset_union_right).prodMap Function.injective_id).injOn, fun p hp ↦ ?_⟩
    have hp' : (p.1 : X) ∈ Z := p.1.property.resolve_left fun h ↦
      hp (mem_relativeCylinderBoundary.2 (.inr (.inr h)))
    exact ⟨(⟨p.1, hp'⟩, p.2), fun h ↦ hp ((hmem _).2 h), rfl⟩
  · rw [pullback_pullback, pullback_pullback]
    refine DFunLike.congr_fun (pullback_congr (ContinuousMap.ext fun p ↦ ?_) _ _) w
    exact Prod.ext (congrArg i (DFunLike.congr_fun hr p.1)) rfl

/-- Let `X` be a compact Hausdorff space, `Y` a closed subspace of `X`, and `r : X → Z` a retraction
onto a subspace with `r(Y) ⊆ Y`. If classes relative to `Y` are determined by their difference class
in `K⁰(X)`, then so are classes relative to `Y ∪ Z`. -/
theorem toTopologicalKZero_union_injective_of_retraction (hY : IsClosed Y) (r : C(X, Z))
    (hr : r.comp (.subtypeVal Z) = .id Z) (hrY : ∀ y ∈ Y, (r y : X) ∈ Y)
    (h : Function.Injective (toTopologicalKZero 𝕜 X Y)) :
    Function.Injective (toTopologicalKZero 𝕜 X (Y ∪ Z)) := by
  refine fun z w hzw ↦ mapOfSubset_union_injective_of_retraction hY r hr hrY (h ?_)
  rwa [toTopologicalKZero_mapOfSubset, toTopologicalKZero_mapOfSubset]

end Connecting

end TauCeti.RelativeTopologicalKZero
