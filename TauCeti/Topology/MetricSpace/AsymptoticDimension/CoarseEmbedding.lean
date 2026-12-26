/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.AsymptoticDimension.Basic
public import TauCeti.Topology.MetricSpace.Coarse.QuasiIsometry

/-!
# Asymptotic dimension and coarse embeddings

A coarse embedding `X → Y` gives `asdim X ≤ asdim Y`, so asymptotic dimension is an invariant of
coarse equivalence and, in particular, of quasi-isometry. The invariance under quasi-isometry is
what makes the asymptotic dimension of a finitely generated group independent of the word metric.

The proof pulls colourings back. If `f` moves points at distance at most `r` to points at distance
at most `R`, then preimages of `R`-disjoint sets are `r`-disjoint, and if `f` reflects bounds on
distances, then preimages of uniformly bounded sets are uniformly bounded.

For a subset `s` of `X` with the induced distance, `Metric.asdimLE_coe_iff` describes
`Metric.AsdimLE s n` by subsets of `X`.

## Main statements

* `Metric.HasDimZeroAtScale.preimage`: preimages of sets of dimension zero at a scale.
* `Metric.asdimLE_coe_iff`: asymptotic dimension of a subset, by subsets of the ambient space.
* `Metric.IsCoarseEmbedding.asdim_le`: a coarse embedding `X → Y` gives `asdim X ≤ asdim Y`.
* `Metric.asdim_mono`: asymptotic dimension is monotone in the subset.
* `Metric.IsCoarseEquivalence.asdim_eq`, `Metric.QuasiIsometric.asdim_eq`: invariance under coarse
  equivalence and under quasi-isometry.
* `Dense.asdim_eq`: a dense subset has the asymptotic dimension of the whole space.
* `Metric.asdim_real`: the real line has asymptotic dimension `1`.

## References

* G. Bell, *Asymptotic dimension*, Office Hour 11 of M. Clay and D. Margalit (eds.),
  *Office Hours with a Geometric Group Theorist*, Princeton University Press (2017), Theorem 11.3.
* G. Bell and A. Dranishnikov, *Asymptotic dimension*, Topology Appl. 155 (2008), 1265–1296.
-/

public section

open Set
open scoped NNReal

namespace Metric

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] {f : X → Y} {s t : Set X}
  {r R : ℝ≥0} {n : ℕ} {L C : ℝ}

/-! ### Dimension zero at a scale under maps -/

/-- If `f` moves points at distance at most `r` to points at distance at most `R` and reflects
bounds on distances, then the preimage of a set of dimension zero at scale `R` has dimension zero
at scale `r`. -/
theorem HasDimZeroAtScale.preimage {t : Set Y} (ht : HasDimZeroAtScale t R)
    (hf : ∀ x x', dist x x' ≤ r → dist (f x) (f x') ≤ R)
    (hf' : ∀ S : ℝ, ∃ D : ℝ, ∀ x x', dist (f x) (f x') ≤ S → dist x x' ≤ D) :
    HasDimZeroAtScale (f ⁻¹' t) r := by
  obtain ⟨S, 𝒰, hcov, hS, hdisj⟩ := hasDimZeroAtScale_iff.1 ht
  obtain ⟨D, hD⟩ := hf' S
  refine hasDimZeroAtScale_iff.2 ⟨D.toNNReal, (f ⁻¹' ·) '' 𝒰, fun x hx ↦ ?_, ?_, ?_⟩
  · obtain ⟨U, hU, hxU⟩ := hcov hx
    exact ⟨_, mem_image_of_mem _ hU, hxU⟩
  · rintro _ ⟨U, hU, rfl⟩ x hx y hy
    exact (hD x y (hS U hU _ hx _ hy)).trans (Real.le_coe_toNNReal D)
  · rintro _ ⟨U, hU, rfl⟩ _ ⟨V, hV, rfl⟩ hne x hx y hy
    by_contra! hxy
    exact (hf x y hxy).not_gt (hdisj hU hV (ne_of_apply_ne _ hne) _ hx _ hy)

/-- An isometry preserves and reflects dimension zero at a scale. -/
@[simp]
theorem _root_.Isometry.hasDimZeroAtScale_image_iff (hf : Isometry f) :
    HasDimZeroAtScale (f '' s) r ↔ HasDimZeroAtScale s r := by
  refine ⟨fun h ↦ (h.preimage (fun x x' hx ↦ by rwa [hf.dist_eq])
    hf.isCoarseEmbedding.exists_dist_le).subset (subset_preimage_image f s), ?_⟩
  intro h
  obtain ⟨D, 𝒰, hcov, hD, hdisj⟩ := hasDimZeroAtScale_iff.1 h
  refine hasDimZeroAtScale_iff.2 ⟨D, (f '' ·) '' 𝒰, ?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨U, hU, hxU⟩ := hcov hx
    exact ⟨_, mem_image_of_mem _ hU, mem_image_of_mem f hxU⟩
  · rintro _ ⟨U, hU, rfl⟩ _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact (hf.dist_eq x y).trans_le (hD U hU x hx y hy)
  · rintro _ ⟨U, hU, rfl⟩ _ ⟨V, hV, rfl⟩ hne _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact (hdisj hU hV (ne_of_apply_ne _ hne) x hx y hy).trans_eq (hf.dist_eq x y).symm

/-- A subset `s` of `X` has asymptotic dimension at most `n` if and only if at every scale it is
covered by `n + 1` subsets of `X` of dimension zero at that scale. -/
theorem asdimLE_coe_iff : AsdimLE s n ↔
    ∀ r : ℝ≥0, ∃ c : Fin (n + 1) → Set X, s ⊆ ⋃ i, c i ∧ ∀ i, HasDimZeroAtScale (c i) r := by
  refine asdimLE_iff.trans <| forall_congr' fun r ↦ ⟨?_, ?_⟩
  · rintro ⟨c, hc, h⟩
    refine ⟨fun i ↦ (↑) '' c i, ?_,
      fun i ↦ isometry_subtypeVal.hasDimZeroAtScale_image_iff.2 (h i)⟩
    rw [← image_iUnion, hc, image_univ, Subtype.range_coe]
  · rintro ⟨c, hc, h⟩
    refine ⟨fun i ↦ (↑) ⁻¹' c i, ?_, fun i ↦ (h i).preimage (fun _ _ ↦ id)
      isometry_subtypeVal.isCoarseEmbedding.exists_dist_le⟩
    rw [← preimage_iUnion]
    exact eq_univ_of_forall fun x ↦ hc x.property

/-! ### Coarse embeddings -/

/-- If `Y` has asymptotic dimension at most `n` and `X → Y` is a coarse embedding, then `X` has
asymptotic dimension at most `n`. -/
theorem IsCoarseEmbedding.asdimLE (hf : IsCoarseEmbedding f) (h : AsdimLE Y n) : AsdimLE X n := by
  refine asdimLE_iff.2 fun r ↦ ?_
  obtain ⟨R, hR⟩ := bornologous_iff.1 hf.bornologous r
  obtain ⟨c, hc, hcR⟩ := asdimLE_iff.1 h R.toNNReal
  refine ⟨fun i ↦ f ⁻¹' c i, by rw [← preimage_iUnion, hc, preimage_univ], fun i ↦ ?_⟩
  exact (hcR i).preimage (fun x x' hx ↦ (hR x x' hx).trans (Real.le_coe_toNNReal R))
    hf.exists_dist_le

/-- **Asymptotic dimension and coarse embeddings.** A coarse embedding `X → Y` gives
`asdim X ≤ asdim Y`. -/
theorem IsCoarseEmbedding.asdim_le (hf : IsCoarseEmbedding f) : asdim X ≤ asdim Y := by
  rcases eq_or_ne (asdim Y) ⊤ with h | h
  · exact h ▸ le_top
  · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 h
    exact hn ▸ (hf.asdimLE (asdim_le_iff.1 hn.ge)).asdim_le

/-- An isometry `X → Y` gives `asdim X ≤ asdim Y`. -/
theorem _root_.Isometry.asdim_le (hf : Isometry f) : asdim X ≤ asdim Y :=
  hf.isCoarseEmbedding.asdim_le

/-- A quasi-isometric embedding `X → Y` gives `asdim X ≤ asdim Y`. -/
theorem QuasiIsometricEmbeddingWith.asdim_le (hf : QuasiIsometricEmbeddingWith L C f) :
    asdim X ≤ asdim Y :=
  hf.isCoarseEmbedding.asdim_le

/-- **Coarse invariance.** Coarsely equivalent spaces have the same asymptotic dimension. -/
theorem IsCoarseEquivalence.asdim_eq (hf : IsCoarseEquivalence f) : asdim X = asdim Y := by
  obtain ⟨hfb, g, hg, hgf, hfg⟩ := isCoarseEquivalence_def.1 hf
  have hg' : IsCoarseEquivalence g := isCoarseEquivalence_def.2 ⟨hg, f, hfb, hfg, hgf⟩
  exact hf.isCoarseEmbedding.asdim_le.antisymm hg'.isCoarseEmbedding.asdim_le

/-- **Quasi-isometry invariance.** Quasi-isometric spaces have the same asymptotic dimension. -/
theorem QuasiIsometric.asdim_eq (h : QuasiIsometric X Y) : asdim X = asdim Y := by
  obtain ⟨L, C, f, hf⟩ := quasiIsometric_iff.1 h
  exact hf.isCoarseEquivalence.asdim_eq

/-- Isometric spaces have the same asymptotic dimension. -/
theorem _root_.IsometryEquiv.asdim_eq (e : X ≃ᵢ Y) : asdim X = asdim Y :=
  e.quasiIsometric.asdim_eq

/-! ### Subsets -/

/-- A subset has at most the asymptotic dimension of the whole space. -/
theorem asdim_coe_le (s : Set X) : asdim s ≤ asdim X :=
  isometry_subtypeVal.asdim_le

/-- Asymptotic dimension is monotone in the subset. -/
theorem asdim_mono (hst : s ⊆ t) : asdim s ≤ asdim t :=
  Isometry.asdim_le (f := inclusion hst) fun _ _ ↦ rfl

/-- A subset that comes within a uniform distance of every point has the asymptotic dimension of
the whole space. -/
theorem asdim_coe_eq_of_forall_exists_dist_le {D : ℝ} (h : ∀ x, ∃ y ∈ s, dist y x ≤ D) :
    asdim s = asdim X :=
  IsCoarseEquivalence.asdim_eq (f := ((↑) : s → X)) <| isCoarseEquivalence_iff.2
    ⟨isometry_subtypeVal.isCoarseEmbedding, D, fun x ↦ by simpa using h x⟩

/-- A dense subset has the asymptotic dimension of the whole space. -/
theorem _root_.Dense.asdim_eq (hs : Dense s) : asdim s = asdim X :=
  asdim_coe_eq_of_forall_exists_dist_le (D := 1) fun x ↦ by
    obtain ⟨y, hy, hxy⟩ := hs.exists_dist_lt x one_pos
    exact ⟨y, hy, (dist_comm y x).trans_le hxy.le⟩

/-- The whole space, as a subset of itself, has the asymptotic dimension of the space. -/
@[simp]
theorem asdim_univ : asdim (univ : Set X) = asdim X :=
  dense_univ.asdim_eq

/-! ### The real line -/

/-- The real line has asymptotic dimension `1`: it is quasi-isometric to the integers. -/
@[simp]
theorem asdim_real : asdim ℝ = 1 :=
  quasiIsometryWith_intCast.quasiIsometric.asdim_eq.symm.trans asdim_int

end Metric
