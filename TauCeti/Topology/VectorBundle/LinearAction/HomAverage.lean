/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Topology.VectorBundle.Hom
public import TauCeti.Topology.VectorBundle.LinearAction

import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Operator.CompleteCodomain
import TauCeti.Topology.VectorBundle.Hom

/-!
# Haar averages of bundle maps between `G`-vector bundles

Let a group `G` act on two vector bundles `E₁ → M` and `E₂ → M` by linear isomorphisms of the
fibres covering one action on `M` (`TauCeti.LinearBundleAction`). An element `g` moves a bundle map
`s`, a family of continuous linear maps `s y : E₁ y → E₂ y`, to the bundle map
`y ↦ Φ₂ g y ∘ s (g⁻¹ • y) ∘ (Φ₁ g y)⁻¹`, and `s` is *equivariant* when every `g` fixes it, that is
`s y (Φ₁ g y w) = Φ₂ g y (s (g⁻¹ • y) w)`. For a finite measure `μ` on `G`, the average of `s` is

`s_G y = ∫ Φ₂ g y ∘ s (g⁻¹ • y) ∘ (Φ₁ g y)⁻¹ dμ(g)` (`TauCeti.LinearBundleAction.averageHom`).

When `G` is a compact topological group, `E₁` has finite rank and `s` is continuous as a section of
the bundle of homomorphisms, so is `s_G` (`TauCeti.LinearBundleAction.continuous_averageHom`).
For a left-invariant `μ`, such as Haar measure, `s_G` is equivariant
(`TauCeti.LinearBundleAction.averageHom_equivariant`). For a probability measure and complete fibres
of `E₂`, averaging fixes equivariant bundle maps
(`TauCeti.LinearBundleAction.averageHom_of_forall`). When the moved maps are integrable as
operators, averaging commutes with composition by equivariant bundle maps, on the right
(`TauCeti.LinearBundleAction.averageHom_comp`) and, if the fibres of both targets are complete, on
the left (`TauCeti.LinearBundleAction.comp_averageHom`). Over a single point, with normalized Haar
measure, this is the averaging of operators between two representations,
`ContRepresentation.averageOperator`; here the operators vary with the base point.

For continuous maps between vector bundles of finite rank with an action of a compact group,
averaging with normalized Haar measure therefore respects composition with equivariant maps and
fixes the identity, so it turns continuous one-sided inverses of an equivariant bundle map into
equivariant one-sided inverses; this gives the equivariant splitting of exact sequences of
`G`-vector bundles in `TauCeti.Topology.VectorBundle.LinearAction.Splitting`.

Continuity is checked in charts, as for the Haar average of a metric in
`TauCeti.Topology.VectorBundle.Riemannian.HaarAverage`: read in a chart of `E₂`, the averaged map is
a parametric integral, over the compact group, of a function continuous jointly in the group element
and the vector it is applied to (`TauCeti.LinearBundleAction.continuousOn_apply_averageHom`).

Apart from `TauCeti.LinearBundleAction.continuous_averageHom`, the results do not use a model fibre
of `E₁` or `E₂`. Where continuity matters, they are stated for bundle maps that are continuous on
total spaces. For vector bundles with `E₁` of finite rank this is equivalent to continuity as a
section of the bundle of homomorphisms (`TauCeti.continuous_hom_bundle_iff`). The results without a
model fibre also apply to bundles whose rank varies over the base.

Integrals of the moved maps are integrals of operators, and the results which evaluate them assume
that the moved maps are integrable in the operator norm at the points considered. This holds for a
continuous bundle map and a finite measure on a compact group when the fibre of `E₁` has finite
dimension and the fibre of `E₂` has the topology induced from the total space
(`TauCeti.LinearBundleAction.integrable_comp_symm`), since continuity vector by vector then gives
continuity in the operator norm. The fibres of `E₂` may have infinite dimension; some results need
them to be complete.

## Main definitions

* `TauCeti.LinearBundleAction.averageHom`: the `μ`-average of a bundle map between two `G`-vector
  bundles.

## Main results

* `TauCeti.LinearBundleAction.averageHom_def`: the averaged map is the integral of the moved maps.
* `TauCeti.LinearBundleAction.continuous_apply_comp_symm`: the moved maps of a continuous bundle
  map, applied to a vector, depend continuously on the group element.
* `TauCeti.LinearBundleAction.integrable_comp_symm`,
  `TauCeti.LinearBundleAction.integrable_apply_comp_symm`: for a finite measure on a compact group,
  the moved maps of a continuous bundle map are integrable, as operators on a fibre of `E₁` of
  finite dimension and, on any fibre, vector by vector, if the fibre of `E₂` has the topology
  induced from the total space.
* `TauCeti.LinearBundleAction.averageHom_apply`: if the moved maps are integrable as operators, the
  averaged map is their integral vector by vector.
* `TauCeti.LinearBundleAction.averageHom_add`: if the moved maps of both summands are integrable as
  operators, the average of a sum is the sum of the averages.
* `TauCeti.LinearBundleAction.continuousOn_apply_averageHom`: over a set where the fibres of `E₂`
  are complete and the moved maps are integrable as operators, the average of a continuous bundle
  map for a finite measure on a compact group is continuous on the total space, read in a chart.
* `TauCeti.LinearBundleAction.continuous_averageHom`: the average of a continuous bundle map between
  vector bundles, for a finite measure on a compact group, is continuous if `E₁` has finite rank.
* `TauCeti.LinearBundleAction.averageHom_equivariant`: the average over a left-invariant measure is
  equivariant.
* `TauCeti.LinearBundleAction.averageHom_of_forall`: averaging with a probability measure fixes a
  bundle map at the points where it is equivariant and the fibre of `E₂` is complete.
* `TauCeti.LinearBundleAction.averageHom_comp`, `TauCeti.LinearBundleAction.comp_averageHom`: if the
  moved maps are integrable as operators, averaging commutes with composition by equivariant bundle
  maps, on the left for complete fibres of the targets.

## References

* G. Segal, *Equivariant K-theory*, Publ. Math. IHÉS 34 (1968), §1 (averaging over a compact
  group acting on `G`-vector bundles).
-/

public section

noncomputable section

open Bundle MeasureTheory Set Topology

namespace TauCeti

namespace LinearBundleAction

variable {𝕜 M F₀ F₁ F₂ F₃ : Type*} [RCLike 𝕜]
  {E₀ E₁ E₂ E₃ : M → Type*}
  [TopologicalSpace (TotalSpace F₀ E₀)] [∀ x, NormedAddCommGroup (E₀ x)]
  [∀ x, NormedSpace 𝕜 (E₀ x)]
  [TopologicalSpace (TotalSpace F₁ E₁)] [∀ x, NormedAddCommGroup (E₁ x)]
  [∀ x, NormedSpace 𝕜 (E₁ x)]
  [TopologicalSpace (TotalSpace F₂ E₂)] [∀ x, NormedAddCommGroup (E₂ x)]
  [∀ x, NormedSpace 𝕜 (E₂ x)] [∀ x, NormedSpace ℝ (E₂ x)]
  [TopologicalSpace (TotalSpace F₃ E₃)] [∀ x, NormedAddCommGroup (E₃ x)]
  [∀ x, NormedSpace 𝕜 (E₃ x)] [∀ x, NormedSpace ℝ (E₃ x)]
  {G : Type*} [Group G] [TopologicalSpace G] [MulAction G M] [MeasurableSpace G]
  (Φ₀ : LinearBundleAction 𝕜 F₀ E₀ G) (Φ₁ : LinearBundleAction 𝕜 F₁ E₁ G)
  (Φ₂ : LinearBundleAction 𝕜 F₂ E₂ G) (Φ₃ : LinearBundleAction 𝕜 F₃ E₃ G) (μ : Measure G)

/-- **The Haar average of a bundle map.** For linear actions `Φ₁` and `Φ₂` of a group `G` on vector
bundles `E₁` and `E₂` over `M` and a measure `μ` on `G`, the average of a family of continuous
linear maps `s y : E₁ y → E₂ y` is `y ↦ ∫ Φ₂ g y ∘ s (g⁻¹ • y) ∘ (Φ₁ g y)⁻¹ dμ(g)`. For a continuous
bundle map, `E₁` of finite rank and a finite measure on a compact group it is continuous
(`TauCeti.LinearBundleAction.continuous_averageHom`), and for a left-invariant measure it is
equivariant (`TauCeti.LinearBundleAction.averageHom_equivariant`). -/
def averageHom (s : ∀ y, E₁ y →L[𝕜] E₂ y) (y : M) : E₁ y →L[𝕜] E₂ y :=
  ∫ g, (Φ₂ g y : E₂ (g⁻¹ • y) →L[𝕜] E₂ y).comp
    ((s (g⁻¹ • y)).comp ((Φ₁ g y).symm : E₁ y →L[𝕜] E₁ (g⁻¹ • y))) ∂μ

/-- The averaged bundle map at `y` is the integral of the moved maps, with no assumption on `s` or
`μ`. -/
theorem averageHom_def (s : ∀ y, E₁ y →L[𝕜] E₂ y) (y : M) :
    Φ₁.averageHom Φ₂ μ s y = ∫ g, (Φ₂ g y : E₂ (g⁻¹ • y) →L[𝕜] E₂ y).comp
      ((s (g⁻¹ • y)).comp ((Φ₁ g y).symm : E₁ y →L[𝕜] E₁ (g⁻¹ • y))) ∂μ :=
  (rfl)

/-- **Averaging fixes bundle maps where they are equivariant.** If
`s y (Φ₁ g y w) = Φ₂ g y (s (g⁻¹ • y) w)` for all `g` at a point `y` over which the fibre
of `E₂` is complete, then averaging `s` with a probability measure does not change `s` at `y`. No
continuity is needed. -/
theorem averageHom_of_forall [IsProbabilityMeasure μ] {s : ∀ y, E₁ y →L[𝕜] E₂ y} {y : M}
    [CompleteSpace (E₂ y)]
    (hs : ∀ (g : G) (w : E₁ (g⁻¹ • y)), s y (Φ₁ g y w) = Φ₂ g y (s (g⁻¹ • y) w)) :
    Φ₁.averageHom Φ₂ μ s y = s y := by
  -- Every moved map equals `s y`, so the integrand is constant.
  have hconst (g : G) : (Φ₂ g y : E₂ (g⁻¹ • y) →L[𝕜] E₂ y).comp
      ((s (g⁻¹ • y)).comp ((Φ₁ g y).symm : E₁ y →L[𝕜] E₁ (g⁻¹ • y))) = s y := by
    ext w
    simp [← hs]
  rw [averageHom, funext hconst, integral_const, probReal_univ, one_smul]

/-- **The average is equivariant.** For a left-invariant measure `μ`, the average of `s` satisfies
`s_G y (Φ₁ k y w) = Φ₂ k y (s_G (k⁻¹ • y) w)` for every `k`. No continuity is needed. -/
theorem averageHom_equivariant [MeasurableMul G] [μ.IsMulLeftInvariant]
    (s : ∀ y, E₁ y →L[𝕜] E₂ y) (k : G) (y : M) (w : E₁ (k⁻¹ • y)) :
    Φ₁.averageHom Φ₂ μ s y (Φ₁ k y w) = Φ₂ k y (Φ₁.averageHom Φ₂ μ s (k⁻¹ • y) w) := by
  -- Moving the average over `k⁻¹ • y` by `k` gives the average over `y`.
  have h : Φ₁.averageHom Φ₂ μ s y =
      (Φ₁ k y).arrowCongr (Φ₂ k y) (Φ₁.averageHom Φ₂ μ s (k⁻¹ • y)) := by
    rw [averageHom_def, averageHom_def, ← ContinuousLinearEquiv.integral_comp_comm]
    -- Substitute `k * g` for `g`, and move by `k * g` in two steps.
    refine (integral_mul_left_eq_self _ k).symm.trans <|
      integral_congr_ae <| ae_of_all _ fun g ↦ ContinuousLinearMap.ext fun v ↦ ?_
    -- Applying `s` to equal points of the total space gives equal points.
    exact Φ₂.apply_mul_of_totalSpaceMk_eq k g y <|
      congrArg (fun q : TotalSpace F₁ E₁ ↦ TotalSpace.mk' F₂ q.proj (s q.proj q.snd))
        (Φ₁.totalSpaceMk_symm_mul k g y v)
  rw [h, ContinuousLinearEquiv.arrowCongr_apply, ContinuousLinearEquiv.symm_apply_apply]

/-- The averaged bundle map at `y` is the integral of the moved maps, vector by vector, when the
moved maps are integrable as operators on the fibre over `y`.
`TauCeti.LinearBundleAction.integrable_comp_symm` gives a sufficient condition. -/
theorem averageHom_apply {s : ∀ y, E₁ y →L[𝕜] E₂ y} {y : M}
    (hint : Integrable (fun g ↦ (Φ₂ g y : E₂ (g⁻¹ • y) →L[𝕜] E₂ y).comp
      ((s (g⁻¹ • y)).comp ((Φ₁ g y).symm : E₁ y →L[𝕜] E₁ (g⁻¹ • y)))) μ) (v : E₁ y) :
    Φ₁.averageHom Φ₂ μ s y v = ∫ g, Φ₂ g y (s (g⁻¹ • y) ((Φ₁ g y).symm v)) ∂μ := by
  simp only [averageHom_def, ContinuousLinearMap.integral_apply hint,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]

/-- The average of a sum of two bundle maps at `y` is the sum of their averages, when the maps
obtained by moving each of them are integrable as operators on the fibre over `y`. -/
theorem averageHom_add {s t : ∀ y, E₁ y →L[𝕜] E₂ y} {y : M}
    (hs : Integrable (fun g ↦ (Φ₂ g y : E₂ (g⁻¹ • y) →L[𝕜] E₂ y).comp
      ((s (g⁻¹ • y)).comp ((Φ₁ g y).symm : E₁ y →L[𝕜] E₁ (g⁻¹ • y)))) μ)
    (ht : Integrable (fun g ↦ (Φ₂ g y : E₂ (g⁻¹ • y) →L[𝕜] E₂ y).comp
      ((t (g⁻¹ • y)).comp ((Φ₁ g y).symm : E₁ y →L[𝕜] E₁ (g⁻¹ • y)))) μ) :
    Φ₁.averageHom Φ₂ μ (fun y ↦ s y + t y) y =
      Φ₁.averageHom Φ₂ μ s y + Φ₁.averageHom Φ₂ μ t y := by
  simp only [averageHom_def, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add,
    integral_add hs ht]

/-- **Averaging commutes with composition by an equivariant map on the right.** Let `s : E₁ → E₂`
and `i : E₀ → E₁` be families of continuous linear maps, with `i` equivariant at the point `y`. If
the maps obtained by moving `s` are integrable as operators on the fibre over `y`, then at `y` the
average of `s`, precomposed with `i`, is the average of `s ∘ i`. -/
theorem averageHom_comp {s : ∀ y, E₁ y →L[𝕜] E₂ y} {i : ∀ y, E₀ y →L[𝕜] E₁ y} {y : M}
    (hint : Integrable (fun g ↦ (Φ₂ g y : E₂ (g⁻¹ • y) →L[𝕜] E₂ y).comp
      ((s (g⁻¹ • y)).comp ((Φ₁ g y).symm : E₁ y →L[𝕜] E₁ (g⁻¹ • y)))) μ)
    (hiΦ : ∀ (g : G) (u : E₀ (g⁻¹ • y)), i y (Φ₀ g y u) = Φ₁ g y (i (g⁻¹ • y) u)) :
    (Φ₁.averageHom Φ₂ μ s y).comp (i y) = Φ₀.averageHom Φ₂ μ (fun y ↦ (s y).comp (i y)) y := by
  -- Moving `s ∘ i` by `g` is moving `s` by `g` and precomposing with `i`.
  have h (g : G) : (Φ₂ g y : E₂ (g⁻¹ • y) →L[𝕜] E₂ y).comp
      (((s (g⁻¹ • y)).comp (i (g⁻¹ • y))).comp ((Φ₀ g y).symm : E₀ y →L[𝕜] E₀ (g⁻¹ • y))) =
      ((Φ₂ g y : E₂ (g⁻¹ • y) →L[𝕜] E₂ y).comp
        ((s (g⁻¹ • y)).comp ((Φ₁ g y).symm : E₁ y →L[𝕜] E₁ (g⁻¹ • y)))).comp (i y) := by
    ext v
    have hv : (Φ₁ g y).symm (i y v) = i (g⁻¹ • y) ((Φ₀ g y).symm v) := by
      rw [ContinuousLinearEquiv.symm_apply_eq, ← hiΦ, ContinuousLinearEquiv.apply_symm_apply]
    simp [hv]
  have hint' := ((ContinuousLinearMap.compL 𝕜 (E₀ y) (E₁ y) (E₂ y)).flip (i y)).integrable_comp hint
  simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply] at hint'
  ext v
  simp only [averageHom_def, h, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.integral_apply hint, ContinuousLinearMap.integral_apply hint']

/-- **Averaging commutes with composition by an equivariant map on the left.** Let `s : E₁ → E₂` and
`p : E₂ → E₃` be families of continuous linear maps, with `p` equivariant at the point `y`, and let
the fibres of `E₂` and `E₃` over `y` be complete. If the maps obtained by moving `s` are integrable
as operators on the fibre over `y`, then at `y` the map `p` composed with the average of `s` is the
average of `p ∘ s`. -/
theorem comp_averageHom {s : ∀ y, E₁ y →L[𝕜] E₂ y} {p : ∀ y, E₂ y →L[𝕜] E₃ y} {y : M}
    [CompleteSpace (E₂ y)] [CompleteSpace (E₃ y)]
    (hint : Integrable (fun g ↦ (Φ₂ g y : E₂ (g⁻¹ • y) →L[𝕜] E₂ y).comp
      ((s (g⁻¹ • y)).comp ((Φ₁ g y).symm : E₁ y →L[𝕜] E₁ (g⁻¹ • y)))) μ)
    (hpΦ : ∀ (g : G) (u : E₂ (g⁻¹ • y)), p y (Φ₂ g y u) = Φ₃ g y (p (g⁻¹ • y) u)) :
    (p y).comp (Φ₁.averageHom Φ₂ μ s y) = Φ₁.averageHom Φ₃ μ (fun y ↦ (p y).comp (s y)) y := by
  rw [averageHom_def, averageHom_def, ← ContinuousLinearMap.compL_apply,
    ← ContinuousLinearMap.integral_comp_comm _ hint]
  exact integral_congr_ae <| ae_of_all _ fun g ↦ by ext v; simp [hpΦ]

section Fibres

omit [MeasurableSpace G] [∀ x, NormedSpace ℝ (E₂ x)] in
/-- A continuous bundle map moved by `g`, applied to a vector `v`, depends continuously on the
pair `(g, v)`, as a point of the total space. -/
theorem continuous_totalSpaceMk_apply_comp_symm [ContinuousInv G] {s : ∀ y, E₁ y →L[𝕜] E₂ y}
    (hs : Continuous fun v : TotalSpace F₁ E₁ ↦ TotalSpace.mk' F₂ v.proj (s v.proj v.snd)) :
    Continuous fun q : G × TotalSpace F₁ E₁ ↦ TotalSpace.mk' F₂ q.2.proj
      (Φ₂ q.1 q.2.proj (s (q.1⁻¹ • q.2.proj) ((Φ₁ q.1 q.2.proj).symm q.2.snd))) := by
  -- Move the vector back by `g`, apply `s`, and move the result forward by `g`, which is moving
  -- it back by `g⁻¹`.
  exact (Φ₂.continuous_symm.comp (continuous_fst.inv.prodMk (hs.comp Φ₁.continuous_symm))).congr
    fun q ↦ (Φ₂.totalSpaceMk_apply _ _ _).symm

omit [MeasurableSpace G] [∀ x, NormedSpace ℝ (E₂ x)] in
/-- A continuous bundle map moved by `g`, applied to a fixed vector `v` of the fibre over `y`,
depends continuously on `g`, as a vector of the fibre of `E₂` over `y`, if this fibre has the
topology induced from the total space. -/
theorem continuous_apply_comp_symm [ContinuousInv G] {s : ∀ y, E₁ y →L[𝕜] E₂ y}
    (hs : Continuous fun v : TotalSpace F₁ E₁ ↦ TotalSpace.mk' F₂ v.proj (s v.proj v.snd))
    {y : M} (hy : IsInducing (TotalSpace.mk' F₂ y : E₂ y → TotalSpace F₂ E₂)) (v : E₁ y) :
    Continuous fun g ↦ Φ₂ g y (s (g⁻¹ • y) ((Φ₁ g y).symm v)) :=
  hy.continuous_iff.2 <| (Φ₁.continuous_totalSpaceMk_apply_comp_symm Φ₂ hs).comp
    (continuous_id.prodMk (continuous_const (y := TotalSpace.mk' F₁ y v)))

variable [CompactSpace G] [OpensMeasurableSpace G] [IsFiniteMeasure μ]

omit [∀ x, NormedSpace ℝ (E₂ x)] in
/-- For a finite measure on a compact group, a continuous bundle map moved by `g` is integrable in
`g`, as a family of operators between the fibres over `y`, if the fibre of `E₁` has finite dimension
and the fibre of `E₂` has the topology induced from the total space: it then depends continuously on
`g` in the operator norm. -/
theorem integrable_comp_symm [ContinuousInv G] {s : ∀ y, E₁ y →L[𝕜] E₂ y}
    (hs : Continuous fun v : TotalSpace F₁ E₁ ↦ TotalSpace.mk' F₂ v.proj (s v.proj v.snd))
    {y : M} [FiniteDimensional 𝕜 (E₁ y)]
    (hy : IsInducing (TotalSpace.mk' F₂ y : E₂ y → TotalSpace F₂ E₂)) :
    Integrable (fun g ↦ (Φ₂ g y : E₂ (g⁻¹ • y) →L[𝕜] E₂ y).comp
      ((s (g⁻¹ • y)).comp ((Φ₁ g y).symm : E₁ y →L[𝕜] E₁ (g⁻¹ • y)))) μ :=
  Continuous.integrable_of_hasCompactSupport
    (continuous_clm_apply.2 (Φ₁.continuous_apply_comp_symm Φ₂ hs hy))
    (HasCompactSupport.of_compactSpace _)

omit [∀ x, NormedSpace ℝ (E₂ x)] in
/-- A continuous bundle map moved by `g`, applied to a vector `v` of the fibre over `y`, is
integrable in `g`, for a finite measure on a compact group, if the fibre of `E₂` over `y` has the
topology induced from the total space. -/
theorem integrable_apply_comp_symm [ContinuousInv G] {s : ∀ y, E₁ y →L[𝕜] E₂ y}
    (hs : Continuous fun v : TotalSpace F₁ E₁ ↦ TotalSpace.mk' F₂ v.proj (s v.proj v.snd))
    {y : M} (hy : IsInducing (TotalSpace.mk' F₂ y : E₂ y → TotalSpace F₂ E₂)) (v : E₁ y) :
    Integrable (fun g ↦ Φ₂ g y (s (g⁻¹ • y) ((Φ₁ g y).symm v))) μ :=
  (Φ₁.continuous_apply_comp_symm Φ₂ hs hy v).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- **The average of a continuous bundle map, read in a chart, is continuous.** Let `G` be
compact and `μ` finite, and let `c y : E₂ y → F` be continuous linear maps that are jointly
continuous over `U`. If for every `y` in `U` the fibre `E₂ y` is complete and the moved maps are
integrable as operators on the fibre over `y`, then the composites of the maps `c y` with the
average of `s` are jointly continuous over `U`. `TauCeti.LinearBundleAction.integrable_comp_symm`
gives a sufficient condition for the integrability. -/
theorem continuousOn_apply_averageHom {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [ContinuousInv G] {s : ∀ y, E₁ y →L[𝕜] E₂ y}
    (hs : Continuous fun v : TotalSpace F₁ E₁ ↦ TotalSpace.mk' F₂ v.proj (s v.proj v.snd))
    {U : Set M} (hE₂ : ∀ y ∈ U, CompleteSpace (E₂ y))
    (hint : ∀ y ∈ U, Integrable (fun g ↦ (Φ₂ g y : E₂ (g⁻¹ • y) →L[𝕜] E₂ y).comp
      ((s (g⁻¹ • y)).comp ((Φ₁ g y).symm : E₁ y →L[𝕜] E₁ (g⁻¹ • y)))) μ)
    {c : ∀ y, E₂ y →L[𝕜] F}
    (hc : ContinuousOn (fun q : TotalSpace F₂ E₂ ↦ c q.proj q.snd) (TotalSpace.proj ⁻¹' U)) :
    ContinuousOn (fun p : TotalSpace F₁ E₁ ↦ c p.proj (Φ₁.averageHom Φ₂ μ s p.proj p.snd))
      (TotalSpace.proj ⁻¹' U) := by
  -- Integrate in the completion of `F`, which induces the topology of `F`.
  let _ : NormedSpace ℝ (UniformSpace.Completion F) := .restrictScalars ℝ 𝕜 _
  let ι : F →ₗᵢ[𝕜] UniformSpace.Completion F := UniformSpace.Completion.toComplₗᵢ
  refine ι.isometry.isEmbedding.isInducing.continuousOn_iff.2 ?_
  -- This is a parametric integral, over the compact group, of a jointly continuous function.
  have hcont : ContinuousOn (Function.uncurry fun (p : TotalSpace F₁ E₁) (g : G) ↦
      ι (c p.proj (Φ₂ g p.proj (s (g⁻¹ • p.proj) ((Φ₁ g p.proj).symm p.snd)))))
      ((TotalSpace.proj ⁻¹' U) ×ˢ univ) :=
    ι.continuous.comp_continuousOn <| hc.comp
      ((Φ₁.continuous_totalSpaceMk_apply_comp_symm Φ₂ hs).comp continuous_swap).continuousOn
      fun _ hp ↦ hp.1
  refine (continuousOn_integral_of_compact_support (μ := μ) isCompact_univ hcont
    fun _ _ _ hg ↦ absurd (mem_univ _) hg).congr fun p hp ↦ ?_
  have := hE₂ p.proj hp
  rw [Function.comp_apply, averageHom_apply Φ₁ Φ₂ μ (hint _ hp)]
  exact (ContinuousLinearMap.integral_comp_comm (ι.toContinuousLinearMap.comp (c p.proj))
    ((hint _ hp).apply_continuousLinearMap _)).symm

end Fibres

variable [TopologicalSpace M] [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
  [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
  [FiberBundle F₁ E₁] [VectorBundle 𝕜 F₁ E₁] [FiberBundle F₂ E₂] [VectorBundle 𝕜 F₂ E₂]
  [FiniteDimensional 𝕜 F₁] [CompactSpace G] [OpensMeasurableSpace G] [IsFiniteMeasure μ]

/-- **The average of a continuous bundle map is continuous.** For a finite measure on a compact
topological group and a bundle `E₁` of finite rank, the average of a bundle map `E₁ → E₂` which is
continuous as a section of the bundle of homomorphisms is again continuous. -/
theorem continuous_averageHom [ContinuousInv G] {s : ∀ y, E₁ y →L[𝕜] E₂ y}
    (hs : Continuous fun y ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂) (E := fun y ↦ E₁ y →L[𝕜] E₂ y) y (s y)) :
    Continuous fun y ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂) (E := fun y ↦ E₁ y →L[𝕜] E₂ y) y
      (Φ₁.averageHom Φ₂ μ s y) := by
  have hcomplete (y : M) : CompleteSpace (E₂ y) ↔ CompleteSpace F₂ :=
    let L := (trivializationAt F₂ E₂ y).continuousLinearEquivAt 𝕜 y
      (mem_baseSet_trivializationAt F₂ E₂ y)
    completeSpace_congr (e := L.toEquiv) L.isUniformEmbedding
  by_cases hF₂ : CompleteSpace F₂
  swap
  · -- Integrals in spaces that are not complete are zero by definition.
    have h₀ (y : M) : Φ₁.averageHom Φ₂ μ s y = 0 := by
      rcases subsingleton_or_nontrivial (E₁ y) with _ | _
      · exact Subsingleton.elim _ _
      · exact integral_of_not_completeSpace <|
          mt (SeparatingDual.completeSpace_continuousLinearMap_iff 𝕜 _ _).1 (mt (hcomplete y).1 hF₂)
    have hzero := Trivialization.continuous_zeroSection 𝕜 (F := F₁ →L[𝕜] F₂)
      (E := fun y ↦ E₁ y →L[𝕜] E₂ y)
    unfold zeroSection at hzero
    simpa only [h₀] using hzero
  have hs' := (continuous_hom_bundle_iff s).1 hs
  refine continuous_iff_continuousAt.2 fun x₀ ↦ ?_
  rw [continuousAt_hom_bundle]
  refine ⟨continuousAt_id, ?_⟩
  set e₁ := trivializationAt F₁ E₁ x₀
  set e₂ := trivializationAt F₂ E₂ x₀
  have hU : e₁.baseSet ∩ e₂.baseSet ∈ 𝓝 x₀ :=
    (e₁.open_baseSet.inter e₂.open_baseSet).mem_nhds
      ⟨mem_baseSet_trivializationAt F₁ E₁ x₀, mem_baseSet_trivializationAt F₂ E₂ x₀⟩
  have := fun y ↦ VectorBundle.finiteDimensional 𝕜 F₁ E₁ y
  -- Read in the charts at `x₀`, the averaged map at `y` is `v ↦ e₂ (s_G y (e₁⁻¹ v))`.
  refine ContinuousOn.continuousAt (continuousOn_clm_apply.2 fun v ↦ ?_) hU
  have hc : ContinuousOn (fun q : TotalSpace F₂ E₂ ↦ e₂.continuousLinearMapAt 𝕜 q.proj q.snd)
      (TotalSpace.proj ⁻¹' e₂.baseSet) :=
    (continuous_snd.comp_continuousOn (e₂.source_eq ▸ e₂.continuousOn)).congr fun q hq ↦ by
      rw [Trivialization.continuousLinearMapAt_apply_of_mem 𝕜 e₂ hq, Function.comp_apply]
  have hv : ContinuousOn (fun y ↦ TotalSpace.mk' F₁ y (e₁.symm y v))
      (e₁.baseSet ∩ e₂.baseSet) :=
    e₁.continuousOn_symm.comp (continuousOn_id.prodMk continuousOn_const)
      fun y hy ↦ ⟨hy.1, mem_univ _⟩
  refine ((Φ₁.continuousOn_apply_averageHom Φ₂ μ hs' (fun y _ ↦ (hcomplete y).2 hF₂)
    (fun y _ ↦ Φ₁.integrable_comp_symm Φ₂ μ hs' (FiberBundle.totalSpaceMk_isInducing F₂ E₂ y))
    hc).comp hv fun y hy ↦ hy.2).congr fun y hy ↦ ?_
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.coe_comp, Function.comp_apply]
  rw [e₁.symmL_apply hy.1]

end LinearBundleAction

end TauCeti
