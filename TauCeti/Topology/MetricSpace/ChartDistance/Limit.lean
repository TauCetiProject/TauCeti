/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Topology.MetricSpace.Lipschitz.Basic
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import TauCeti.Topology.MetricSpace.ChartDistance.Coverage
import Mathlib.Topology.MetricSpace.UniformConvergence
import TauCeti.Topology.ContinuousMap.Ascoli
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Simultaneous limits of distances between charts

For countably many locally compact, σ-compact parameter spaces, uniformly Lipschitz
parametrizations with pointwise bounded cross distances admit a common subsequence on which every
cross distance converges locally uniformly. The extraction follows the compact product argument in
`TauCeti/Analysis/Calculus/ContDiff/Compactness.lean`.

Along any nontrivial filter, the pointwise limits of the cross distances give a pseudometric on
the disjoint union of the parameter spaces. Its separation quotient realizes the limit distances.
When the source charts are open embeddings, have positive lower distance bounds and their source
balls are preconnected, the realized charts are also open embeddings.

## References

* [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions).
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture).
-/

public section

open Filter Metric Set
open scoped NNReal Topology

namespace TauCeti

section Realization

variable {ι : Type u} {X : ι → Type v} {κ : Type*} {l : Filter κ} [l.NeBot]
  {Y : κ → Type*} [∀ n, PseudoMetricSpace (Y n)]

/-- Pointwise limits of the distances between all pairs of parametrizations are realized by
maps into a metric space. Every point of that space lies in the image of some parametrization. -/
theorem exists_metricSpace_of_tendsto_distances (e : ∀ n i, X i → Y n)
    (D : ∀ i j, X i × X j → ℝ)
    (hD : ∀ i j (x : X i) (y : X j),
      Tendsto (fun n ↦ dist (e n i x) (e n j y)) l (𝓝 (D i j (x, y)))) :
    ∃ (Z : Type (max u v)) (_ : MetricSpace Z) (f : ∀ i, X i → Z),
      (∀ i j x y, dist (f i x) (f j y) = D i j (x, y)) ∧ (⋃ i, range (f i)) = univ := by
  let : PseudoMetricSpace (Σ i, X i) :=
    { dist := fun x y ↦ D x.1 y.1 (x.2, y.2)
      dist_self := fun x ↦ tendsto_nhds_unique (hD x.1 x.1 x.2 x.2) (by simp)
      dist_comm := fun x y ↦ tendsto_nhds_unique (hD x.1 y.1 x.2 y.2)
        (by simpa only [dist_comm] using hD y.1 x.1 y.2 x.2)
      dist_triangle := fun x y z ↦
        le_of_tendsto_of_tendsto (hD x.1 z.1 x.2 z.2)
          ((hD x.1 y.1 x.2 y.2).add (hD y.1 z.1 y.2 z.2))
          (Eventually.of_forall fun n ↦ dist_triangle (e n x.1 x.2) (e n y.1 y.2) (e n z.1 z.2)) }
  let f (i : ι) (x : X i) : SeparationQuotient (Σ i, X i) := SeparationQuotient.mk ⟨i, x⟩
  refine ⟨SeparationQuotient (Σ i, X i), inferInstance, f, fun i j x y ↦
    SeparationQuotient.dist_mk (Sigma.mk i x) (Sigma.mk j y), ?_⟩
  exact (Set.range_sigma_eq_iUnion_range (SeparationQuotient.mk : (Σ i, X i) → _)).symm.trans
    SeparationQuotient.range_mk

end Realization

section Extraction

variable {ι : Type u} {X : ι → Type v} [∀ i, PseudoMetricSpace (X i)]
    {Y : ℕ → Type*} [∀ n, PseudoMetricSpace (Y n)]

/-- Extract one subsequence along which the distance between points in any pair of parameter
spaces converges locally uniformly. The parametrizations are uniformly Lipschitz on each space,
and each pair of points has bounded image distance along the sequence. -/
theorem exists_strictMono_tendstoLocallyUniformly_distances [Countable ι]
    [∀ i, LocallyCompactSpace (X i)] [∀ i, SigmaCompactSpace (X i)]
    (e : ∀ n i, X i → Y n) (L : ι → ℝ≥0) (he : ∀ n i, LipschitzWith (L i) (e n i))
    (hb : ∀ i j (x : X i) (y : X j), ∃ B, ∀ n, dist (e n i x) (e n j y) ≤ B) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ D : ∀ i j, C(X i × X j, ℝ),
      ∀ i j, TendstoLocallyUniformly
        (fun n (p : X i × X j) ↦ dist (e (σ n) i p.1) (e (σ n) j p.2)) (D i j) atTop := by
  let lip (a : ι × ι) (n : ℕ) := (he n a.1).dist_pair (he n a.2)
  let u (a : ι × ι) (n : ℕ) : C(X a.1 × X a.2, ℝ) :=
    ⟨fun p ↦ dist (e n a.1 p.1) (e n a.2 p.2), (lip a n).continuous⟩
  have hc (a : ι × ι) : IsCompact (closure (range (u a))) := by
    apply ArzelaAscoli.isCompact_closure_range_of_equicontinuous
    · exact (LipschitzWith.uniformEquicontinuous (fun n ↦ ⇑(u a n)) _ (lip a)).equicontinuous
    · intro p
      obtain ⟨B, hB⟩ := hb a.1 a.2 p.1 p.2
      exact ⟨Icc 0 B, isCompact_Icc, fun n ↦ ⟨dist_nonneg, hB n⟩⟩
  let (a : ι × ι) : FirstCountableTopology C(X a.1 × X a.2, ℝ) :=
    UniformSpace.firstCountableTopology _
  obtain ⟨F, -, σ, hσ, hF⟩ := (isCompact_pi_infinite hc).tendsto_subseq
    (x := fun n a ↦ u a n) (fun n a ↦ subset_closure (mem_range_self n))
  exact ⟨σ, hσ, fun i j ↦ F (i, j), fun i j ↦
    ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp (tendsto_pi_nhds.mp hF (i, j))⟩

/-- Simultaneously realize the local uniform limits of all distances between the images of
countably many parametrizations. The maps to the limit space obey the same chartwise Lipschitz
bounds and any chartwise lower distance bounds common to the sequence. -/
theorem exists_strictMono_tendstoLocallyUniformly_distances_metricSpace [Countable ι]
    [∀ i, LocallyCompactSpace (X i)] [∀ i, SigmaCompactSpace (X i)]
    (e : ∀ n i, X i → Y n) (L : ι → ℝ≥0) (he : ∀ n i, LipschitzWith (L i) (e n i))
    (hb : ∀ i j (x : X i) (y : X j), ∃ B, ∀ n, dist (e n i x) (e n j y) ≤ B) :
    ∃ (σ : ℕ → ℕ) (_ : StrictMono σ) (Z : Type (max u v)) (_ : MetricSpace Z)
      (f : ∀ i, X i → Z),
      (∀ i j, TendstoLocallyUniformly
        (fun n (p : X i × X j) ↦ dist (e (σ n) i p.1) (e (σ n) j p.2))
        (fun p ↦ dist (f i p.1) (f j p.2)) atTop) ∧
      (⋃ i, range (f i)) = univ ∧ (∀ i, LipschitzWith (L i) (f i)) ∧
      ∀ (c : ι → ℝ), (∀ n i x y, c i * dist x y ≤ dist (e n i x) (e n i y)) →
        ∀ i x y, c i * dist x y ≤ dist (f i x) (f i y) := by
  obtain ⟨σ, hσ, D, hD⟩ := exists_strictMono_tendstoLocallyUniformly_distances e L he hb
  have hpoint (i j : ι) (x : X i) (y : X j) := (hD i j).tendsto_at (x, y)
  obtain ⟨Z, inst, f, hf, hcover⟩ :=
    exists_metricSpace_of_tendsto_distances (fun n ↦ e (σ n)) (fun i j ↦ D i j) hpoint
  let := inst
  refine ⟨σ, hσ, Z, inst, f, fun i j ↦ ?_, hcover, fun i ↦ ?_, ?_⟩
  · simpa only [hf] using hD i j
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [hf]
    exact le_of_tendsto (hpoint i i x y) (Eventually.of_forall fun n ↦ (he (σ n) i).dist_le_mul x y)
  · intro c hl i x y
    rw [hf]
    exact ge_of_tendsto (hpoint i i x y) (Eventually.of_forall fun n ↦ hl (σ n) i x y)

end Extraction

section OpenCharts

variable {ι : Type u} {X : ι → Type v} [∀ i, MetricSpace (X i)]
    {Y : ℕ → Type*} [∀ n, MetricSpace (Y n)]

/-- For uniformly Lipschitz source charts with bounded cross distances, extract a common
subsequence and realize its limiting distances by open embeddings covering the limit space.
The source charts must eventually be open embeddings with positive lower distance bounds,
and each source ball about a chart point's image must eventually be preconnected. -/
theorem exists_strictMono_tendstoLocallyUniformly_distances_openCharts [Countable ι]
    [∀ i, LocallyCompactSpace (X i)] [∀ i, SigmaCompactSpace (X i)]
    (e : ∀ n i, X i → Y n) (L : ι → ℝ≥0) (he : ∀ n i, LipschitzWith (L i) (e n i))
    (hb : ∀ i j (x : X i) (y : X j), ∃ B, ∀ n, dist (e n i x) (e n j y) ≤ B)
    (a : ι → ℝ) (ha : ∀ i, 0 < a i)
    (hlower : ∀ i, ∀ᶠ n in atTop, ∀ x y, a i * dist x y ≤ dist (e n i x) (e n i y))
    (hopen : ∀ i, ∀ᶠ n in atTop, Topology.IsOpenEmbedding (e n i))
    (hconn : ∀ i (x : X i) r, ∀ᶠ n in atTop, IsPreconnected (ball (e n i x) r)) :
    ∃ (σ : ℕ → ℕ) (_ : StrictMono σ) (Z : Type (max u v)) (_ : MetricSpace Z)
      (c : ∀ i, X i → Z),
      (∀ i j, TendstoLocallyUniformly
        (fun n (p : X i × X j) ↦ dist (e (σ n) i p.1) (e (σ n) j p.2))
        (fun p ↦ dist (c i p.1) (c j p.2)) atTop) ∧
      (⋃ i, range (c i)) = univ ∧ (∀ i, LipschitzWith (L i) (c i)) ∧
      ∀ i, Topology.IsOpenEmbedding (c i) := by
  obtain ⟨σ, hσ, Z, inst, c, hdist, hcover, hlip, _⟩ :=
    exists_strictMono_tendstoLocallyUniformly_distances_metricSpace e L he hb
  let := inst
  refine ⟨σ, hσ, Z, inst, c, hdist, hcover, hlip, ?_⟩
  have hσ' := hσ.tendsto_atTop
  exact fun i ↦ isOpenEmbedding_of_tendstoLocallyUniformly_distances (fun j ↦ hdist j i) hcover
    (hlip i).continuous (ha i) (hσ'.eventually ((hopen i).and (hlower i)))
    (fun x r ↦ hσ'.eventually (hconn i x r))

end OpenCharts

end TauCeti
