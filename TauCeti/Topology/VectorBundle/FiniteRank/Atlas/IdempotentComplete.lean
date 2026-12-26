/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Idempotents.Basic
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Complement
public import TauCeti.Topology.VectorBundle.FiniteRank.Bundle.Atlas
public import TauCeti.Topology.VectorBundle.FiniteRank.Bundle.Range

/-!
# Idempotent endomorphisms of bundles split

The ranges of a continuous family of idempotent operators on `Fin N → 𝕜` form a bundle
(`TauCeti.FiniteRankBundle.range`). Hence every idempotent endomorphism of a trivial atlas of
constant rank splits, over any base and any complete nontrivially normed field
(`TauCeti.FiniteRankAtlas.exists_split_trivial`).

Over a compact normal base every real or complex bundle is a retract of a trivial one, so there all
idempotents split: the category `TauCeti.FiniteRankAtlas 𝕜 X` is idempotent complete
(`TauCeti.FiniteRankAtlas.isIdempotentComplete`).

## Main results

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

namespace FiniteRankAtlas

section Field

variable {𝕜 : Type v} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {X : Type u}
  [TopologicalSpace X]

/-- Every idempotent endomorphism of a trivial atlas of constant rank splits. -/
theorem exists_split_trivial {N : ℕ} (f : trivial 𝕜 X (.const X N) ⟶ trivial 𝕜 X (.const X N))
    (hf : f ≫ f = f) : ∃ (B : FiniteRankAtlas 𝕜 X) (i : B ⟶ trivial 𝕜 X (.const X N))
      (q : trivial 𝕜 X (.const X N) ⟶ B), i ≫ q = 𝟙 B ∧ q ≫ i = f := by
  let P := trivialConstHomAddEquiv N N f
  have hPf (x : X) (v : Fin N → 𝕜) : P x v = f.fiberMap x v :=
    congrArg (fun k : (Fin N → 𝕜) →ₗ[𝕜] (Fin N → 𝕜) ↦ k v) (coe_trivialConstHomAddEquiv_apply f x)
  have hP (x : X) : IsIdempotentElem (P x) :=
    (trivialConstHomAddEquiv_comp_apply f f x).symm.trans
      (DFunLike.congr_fun (congrArg (trivialConstHomAddEquiv N N) hf) x)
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
  -- The fibre maps of `i` and `q`, by definition: the inclusion of the range read through the
  -- preferred chart of `E`, and `P x` read into that chart.
  have hi (x : X) (v : E.toAtlas.Fiber x) :
      i.fiberMap x v = (P x).range.subtype ((E.fiberContinuousLinearEquiv x).symm v) := rfl
  have hq (x : X) (v : (trivial 𝕜 X (.const X N)).Fiber x) :
      q.fiberMap x v = E.fiberContinuousLinearEquiv x ((P x).rangeRestrict v) := rfl
  -- `rw` cannot use `hq`, because `E.toAtlas.Fiber x` is `Fin (E.rank x) → 𝕜` only up to the `rfl`
  -- lemma `rank_ofBundles`, so it is applied by unification.
  refine ⟨E.toAtlas, i, q, hom_ext fun x ↦ LinearMap.ext fun v ↦ ?_,
    hom_ext fun x ↦ LinearMap.ext fun v ↦ ?_⟩
  · have h : (P x).rangeRestrict ((P x).range.subtype ((E.fiberContinuousLinearEquiv x).symm v)) =
        (E.fiberContinuousLinearEquiv x).symm v :=
      Subtype.ext (ContinuousLinearMap.IsIdempotentElem.apply_coe_range (hP x) _)
    rw [fiberMap_comp, LinearMap.comp_apply, hi, fiberMap_id, LinearMap.id_apply]
    exact (hq x _).trans <| (congrArg (E.fiberContinuousLinearEquiv x) h).trans
      ((E.fiberContinuousLinearEquiv x).apply_symm_apply v)
  · rw [fiberMap_comp, LinearMap.comp_apply, hq]
    exact (hi x _).trans <| (congrArg (P x).range.subtype
      ((E.fiberContinuousLinearEquiv x).symm_apply_apply ((P x).rangeRestrict v))).trans (hPf x v)

end Field

variable {𝕜 : Type v} [RCLike 𝕜] {X : Type u} [TopologicalSpace X]

/-- **Idempotents split.** Over a compact normal base the category of real or complex bundle atlases
is idempotent complete. -/
instance isIdempotentComplete [CompactSpace X] [NormalSpace X] :
    IsIdempotentComplete (FiniteRankAtlas 𝕜 X) where
  idempotents_split A p hp := by
    obtain ⟨N, D, ⟨e⟩⟩ := A.exists_biprod_iso_trivial
    let a := (Limits.BinaryBiproduct.bicone A D).retract_left.trans (.ofIso e)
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
