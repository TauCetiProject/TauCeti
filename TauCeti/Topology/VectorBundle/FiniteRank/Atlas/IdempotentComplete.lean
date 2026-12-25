/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Idempotents.Basic
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Complement
public import TauCeti.Topology.VectorBundle.FiniteRank.Bundle.Atlas
public import TauCeti.Topology.VectorBundle.IdempotentRange

/-!
# Idempotent endomorphisms of bundles split

A continuous family `p : X → (Fin N → 𝕜) →L[𝕜] (Fin N → 𝕜)` of idempotent operators has ranges of
locally constant dimension, which form a bundle over `X`, topologized as a subspace of the trivial
bundle (`TauCeti.FiniteRankBundle.range`). Hence every idempotent endomorphism of a trivial atlas of
constant rank splits, over any base and any complete nontrivially normed field
(`TauCeti.FiniteRankAtlas.exists_split_trivial`).

Over a compact normal base every real or complex bundle is a retract of a trivial one, so there all
idempotents split: the category `TauCeti.FiniteRankAtlas 𝕜 X` is idempotent complete
(`TauCeti.FiniteRankAtlas.isIdempotentComplete`).

## Main definitions

* `TauCeti.FiniteRankBundle.range`: the bundle of ranges of a continuous family of idempotents.

## Main results

* `TauCeti.FiniteRankBundle.continuous_mk_range_iff`: a section of the range bundle is continuous
  exactly when it is continuous as a family of vectors.
* `TauCeti.FiniteRankAtlas.exists_split_trivial`: idempotents of trivial atlases split.
* `TauCeti.FiniteRankAtlas.isIdempotentComplete`: over a compact normal base all idempotents split.

## References

* M. Karoubi, *K-Theory: An Introduction*, Grundlehren **226**, Springer (1978), Chapter I, §6, for
  the bundle image of a projection and pseudo-abelian categories of bundles.
* M. F. Atiyah, *K-Theory*, W. A. Benjamin (1967), Chapter I, §1.3.
-/

public section

open Bundle CategoryTheory

namespace TauCeti

universe u v

section Range

variable {𝕜 : Type v} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {X : Type u}
  [TopologicalSpace X] {N : ℕ} (p : C(X, (Fin N → 𝕜) →L[𝕜] (Fin N → 𝕜)))
  (hp : ∀ x, IsIdempotentElem (p x))

/-- The bundle of ranges of a continuous family `p` of idempotent operators on `Fin N → 𝕜`. Its
rank at `x` is the rank of `p x`, and its fibre there is the subspace `(p x).range`. -/
-- Expose the fibres, so that vectors in the range of `p x` are points of the fibre over `x`.
@[expose] noncomputable def FiniteRankBundle.range : FiniteRankBundle.{v} 𝕜 X :=
  let r : LocallyConstant X ℕ :=
    ⟨fun x ↦ Module.finrank 𝕜 (p x).range, isLocallyConstant_finrank_range p.continuous hp⟩
  have e (n : ℕ) (x : {x : X // r x = n}) : Nonempty ((Fin n → 𝕜) ≃L[𝕜] (p x.val).range) :=
    ⟨.ofFinrankEq ((Module.finrank_fin_fun 𝕜).trans x.property.symm)⟩
  have hc (n : ℕ) : Continuous fun x : {x : X // r x = n} ↦ p x.val :=
    p.continuous.comp continuous_subtypeVal
  { rank := r
    Fiber x := (p x).range
    topologicalSpaceStratum n :=
      instTopologicalSpaceTotalSpaceRange (Fin n → 𝕜) fun x : {x : X // r x = n} ↦ p x.val
    fiberBundleStratum n := rangeFiberBundle (hc n) (fun x ↦ hp x) (e n)
    vectorBundleStratum n := rangeVectorBundle (hc n) (fun x ↦ hp x) (e n) }

namespace FiniteRankBundle

/-- A map into the total space of the bundle of ranges, over a continuous base map, is continuous
exactly when it is continuous as a family of vectors in `Fin N → 𝕜`. -/
theorem continuous_mk_range_iff {Y : Type*} [TopologicalSpace Y] {b : Y → X} (hb : Continuous b)
    (s : ∀ y, (p (b y)).range) :
    Continuous (fun y ↦ (⟨b y, s y⟩ : TotalSpace Unit (range p hp).Fiber)) ↔
      Continuous fun y ↦ (s y : Fin N → 𝕜) := by
  refine ((range p hp).continuous_mk_iff_rankStrata hb s).trans ?_
  have h (n : ℕ) := (isEmbedding_totalSpace_range (Fin n → 𝕜)
    fun x : {x : X // (range p hp).rank x = n} ↦ p x.val).isInducing.continuous_iff
      (f := fun y : {y : Y // (range p hp).rank (b y) = n} ↦
        (⟨⟨b y.val, y.property⟩, s y.val⟩ : TotalSpace (Fin n → 𝕜)
          fun x : {x : X // (range p hp).rank x = n} ↦ (p x.val).range))
  refine (forall_congr' fun n ↦ (h n).trans (continuous_prodMk.trans (and_iff_right
    ((hb.comp continuous_subtypeVal).subtype_mk _)))).trans ?_
  refine ⟨fun h ↦ continuous_of_cover_nhds
    (s := fun n ↦ {y | (range p hp).rank (b y) = n})
    (fun y ↦ ⟨(range p hp).rank (b y), (((range p hp).rank.isLocallyConstant.isOpen_fiber
      _).preimage hb).mem_nhds rfl⟩) fun n ↦ continuousOn_iff_continuous_domRestrict.2 (h n),
    fun h n ↦ h.comp continuous_subtypeVal⟩

end FiniteRankBundle

end Range

namespace FiniteRankAtlas

section Field

variable {𝕜 : Type v} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {X : Type u}
  [TopologicalSpace X]

/-- Every idempotent endomorphism of a trivial atlas of constant rank splits, through the bundle of
its ranges. -/
theorem exists_split_trivial {N : ℕ} (f : trivial 𝕜 X (.const X N) ⟶ trivial 𝕜 X (.const X N))
    (hf : f ≫ f = f) : ∃ (B : FiniteRankAtlas 𝕜 X) (i : B ⟶ trivial 𝕜 X (.const X N))
      (q : trivial 𝕜 X (.const X N) ⟶ B), i ≫ q = 𝟙 B ∧ q ≫ i = f := by
  let P := trivialConstHomEquiv N N f
  have hPf (x : X) (v : Fin N → 𝕜) : P x v = f.fiberMap x v :=
    congrArg (fun k : (Fin N → 𝕜) →ₗ[𝕜] (Fin N → 𝕜) ↦ k v) (coe_trivialConstHomEquiv_apply f x)
  have hP (x : X) : IsIdempotentElem (P x) := ContinuousLinearMap.ext fun v ↦ by
    refine (hPf x _).trans <| (congrArg (f.fiberMap x) (hPf x v)).trans <|
      Eq.trans ?_ (hPf x v).symm
    exact (congrArg (fun k ↦ k v) (fiberMap_comp f f x)).symm.trans
      (congrArg (fun k ↦ Hom.fiberMap k x v) hf)
  let E := FiniteRankBundle.range P hP
  let i : E.toAtlas ⟶ trivial 𝕜 X (.const X N) :=
    { fiberMap x := (P x).range.subtype ∘ₗ (E.fiberContinuousLinearEquiv x).symm.toLinearMap
      continuous_totalSpaceMap := by
        have hE : Continuous fun v : TotalSpace Unit E.Fiber ↦
            (P v.proj).range.subtype v.snd :=
          (FiniteRankBundle.continuous_mk_range_iff P hP E.continuous_proj fun v ↦ v.snd).1
            continuous_id
        refine continuous_mk_trivial_const_iff.2 ⟨E.toAtlas.continuous_proj,
          (hE.comp E.toAtlasHomeomorph.symm.continuous).congr fun v ↦ ?_⟩
        rw [Function.comp_apply, E.toAtlasHomeomorph_symm_apply]
        -- Both sides are the vector underlying a point of the range of `P v.proj`.
        rfl }
  let q : trivial 𝕜 X (.const X N) ⟶ E.toAtlas :=
    { fiberMap x := (E.fiberContinuousLinearEquiv x).toLinearMap ∘ₗ (P x).rangeRestrict.toLinearMap
      continuous_totalSpaceMap := by
        have hv := continuous_mk_trivial_const_iff.1 (continuous_id
          (X := TotalSpace Unit (trivial 𝕜 X (.const X N)).Fiber))
        have hE := (FiniteRankBundle.continuous_mk_range_iff P hP hv.1
          fun v ↦ (P v.proj).rangeRestrict v.snd).2
            ((P.continuous.comp hv.1).clm_apply hv.2)
        refine (E.toAtlasHomeomorph.continuous.comp hE).congr fun v ↦ ?_
        rw [Function.comp_apply, E.toAtlasHomeomorph_apply]
        -- Both sides read the point `P v.proj v.snd` of the range through the preferred chart.
        rfl }
  refine ⟨E.toAtlas, i, q, hom_ext fun x ↦ LinearMap.ext fun v ↦ ?_,
    hom_ext fun x ↦ LinearMap.ext fun v ↦ ?_⟩
  · have h : (P x).rangeRestrict ((P x).range.subtype ((E.fiberContinuousLinearEquiv x).symm v)) =
        (E.fiberContinuousLinearEquiv x).symm v :=
      Subtype.ext (ContinuousLinearMap.IsIdempotentElem.apply_coe_range (hP x) _)
    exact (congrArg (fun k ↦ k v) (fiberMap_comp i q x)).trans <|
      (congrArg (E.fiberContinuousLinearEquiv x) h).trans
        ((E.fiberContinuousLinearEquiv x).apply_symm_apply v)
  · exact (congrArg (fun k ↦ k v) (fiberMap_comp q i x)).trans <|
      (congrArg (P x).range.subtype
        ((E.fiberContinuousLinearEquiv x).symm_apply_apply ((P x).rangeRestrict v))).trans (hPf x v)

end Field

variable {𝕜 : Type v} [RCLike 𝕜] {X : Type u} [TopologicalSpace X]

/-- **Idempotents split.** Over a compact normal base the category of real or complex bundle atlases
is idempotent complete. -/
instance isIdempotentComplete [CompactSpace X] [NormalSpace X] :
    IsIdempotentComplete (FiniteRankAtlas 𝕜 X) where
  idempotents_split A p hp := by
    obtain ⟨N, ⟨a⟩⟩ := A.exists_retract_trivial
    obtain ⟨B, i, q, hiq, hqi⟩ := exists_split_trivial (a.r ≫ p ≫ a.i) (by simp [reassoc_of% hp])
    have hi : i ≫ a.r ≫ a.i = i := by
      have : i = i ≫ a.r ≫ p ≫ a.i := by rw [← hqi, reassoc_of% hiq]
      rw [this]
      simp
    refine ⟨B, i ≫ a.r, a.i ≫ q, ?_, ?_⟩
    · rw [Category.assoc, reassoc_of% hi, hiq]
    · rw [Category.assoc, reassoc_of% hqi]
      simp

end FiniteRankAtlas

end TauCeti
