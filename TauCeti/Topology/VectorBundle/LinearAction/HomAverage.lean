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

import TauCeti.Topology.VectorBundle.Hom

/-!
# Haar averages of bundle maps between `G`-vector bundles

Let a group `G` act on two vector bundles `E₁ → M` and `E₂ → M` by linear isomorphisms of the
fibres covering one action on `M` (`TauCeti.LinearBundleAction`). An element `g` moves a bundle map
`s`, a family of continuous linear maps `s y : E₁ y → E₂ y`, to the bundle map
`y ↦ Φ₂ g y ∘ s (g⁻¹ • y) ∘ (Φ₁ g y)⁻¹`, and `s` is *equivariant* when every `g` fixes it, that is
`s y (Φ₁ g y w) = Φ₂ g y (s (g⁻¹ • y) w)`. For a finite measure `μ` on `G`, the average of `s` is

`s_G y = ∫ Φ₂ g y ∘ s (g⁻¹ • y) ∘ (Φ₁ g y)⁻¹ dμ(g)` (`TauCeti.LinearBundleAction.averageHom`).

When `G` is a compact topological group, the bundles have finite rank and `s` is continuous as a
section of the bundle of homomorphisms, so is `s_G`
(`TauCeti.LinearBundleAction.continuous_averageHom`). For a left-invariant `μ`, such as Haar
measure, `s_G` is equivariant (`TauCeti.LinearBundleAction.averageHom_equivariant`); for a
probability measure, averaging fixes equivariant bundle maps
(`TauCeti.LinearBundleAction.averageHom_of_forall`), and it commutes with composition by
equivariant bundle maps on either side (`TauCeti.LinearBundleAction.comp_averageHom` and
`TauCeti.LinearBundleAction.averageHom_comp`). Over a single point, with normalized Haar
measure, this is the averaging of operators between two representations,
`ContRepresentation.averageOperator`; here the operators vary with the base point.

Since averaging respects composition with equivariant maps and fixes the identity, it turns
one-sided inverses of an equivariant bundle map into equivariant one-sided inverses; this gives the
equivariant splitting of exact sequences of `G`-vector bundles in
`TauCeti.Topology.VectorBundle.LinearAction.Splitting`.

Continuity is checked in charts, as for the Haar average of a metric in
`TauCeti.Topology.VectorBundle.Riemannian.HaarAverage`: read in trivializations of `E₁` and `E₂`,
each matrix entry of the averaged map is a parametric integral, over the compact group, of a
function continuous jointly in the base point and the group element.

## Main definitions

* `TauCeti.LinearBundleAction.averageHom`: the `μ`-average of a bundle map between two `G`-vector
  bundles.

## Main results

* `TauCeti.LinearBundleAction.averageHom_def`: the averaged map is the integral of the moved maps.
* `TauCeti.LinearBundleAction.integrable_comp_symm`,
  `TauCeti.LinearBundleAction.integrable_apply_comp_symm`: the moved maps of a continuous bundle
  map are integrable, as operators and vector by vector.
* `TauCeti.LinearBundleAction.averageHom_apply`: the averaged map is the integral of the moved
  maps, vector by vector.
* `TauCeti.LinearBundleAction.continuous_averageHom`: the average of a continuous bundle map is
  continuous.
* `TauCeti.LinearBundleAction.averageHom_equivariant`: the average is equivariant.
* `TauCeti.LinearBundleAction.averageHom_of_forall`: averaging fixes equivariant bundle maps.
* `TauCeti.LinearBundleAction.comp_averageHom`, `TauCeti.LinearBundleAction.averageHom_comp`:
  averaging commutes with composition by equivariant bundle maps.

## References

* G. Segal, *Equivariant K-theory*, Publ. Math. IHÉS 34 (1968), §1 (averaging over a compact
  group acting on `G`-vector bundles).
-/

public section

noncomputable section

open Bundle MeasureTheory Set
open scoped Topology

namespace TauCeti

namespace LinearBundleAction

variable {𝕜 M F₀ F₁ F₂ F₃ : Type*} [RCLike 𝕜] [TopologicalSpace M]
  [NormedAddCommGroup F₀] [NormedSpace 𝕜 F₀] [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
  [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
  [NormedAddCommGroup F₃] [NormedSpace 𝕜 F₃]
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
bundle map between bundles of finite rank and a finite measure on a compact group it is continuous
(`TauCeti.LinearBundleAction.continuous_averageHom`), and for a left-invariant measure it is
equivariant (`TauCeti.LinearBundleAction.averageHom_equivariant`). -/
def averageHom (s : ∀ y, E₁ y →L[𝕜] E₂ y) (y : M) : E₁ y →L[𝕜] E₂ y :=
  ∫ g, (Φ₂ g y : E₂ (g⁻¹ • y) →L[𝕜] E₂ y).comp
    ((s (g⁻¹ • y)).comp ((Φ₁ g y).symm : E₁ y →L[𝕜] E₁ (g⁻¹ • y))) ∂μ

omit [TopologicalSpace M] [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁] [NormedAddCommGroup F₂]
  [NormedSpace 𝕜 F₂] in
/-- The averaged bundle map at `y` is the integral of the moved maps, with no assumption on `s` or
`μ`. -/
theorem averageHom_def (s : ∀ y, E₁ y →L[𝕜] E₂ y) (y : M) :
    Φ₁.averageHom Φ₂ μ s y = ∫ g, (Φ₂ g y : E₂ (g⁻¹ • y) →L[𝕜] E₂ y).comp
      ((s (g⁻¹ • y)).comp ((Φ₁ g y).symm : E₁ y →L[𝕜] E₁ (g⁻¹ • y))) ∂μ :=
  (rfl)

omit [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁] in
/-- **Averaging fixes equivariant bundle maps.** If `s y (Φ₁ g y w) = Φ₂ g y (s (g⁻¹ • y) w)` for
all `g`, then averaging `s` with a probability measure gives back `s`. No continuity is needed. -/
theorem averageHom_of_forall [FiberBundle F₂ E₂] [VectorBundle 𝕜 F₂ E₂] [FiniteDimensional 𝕜 F₂]
    [IsProbabilityMeasure μ] {s : ∀ y, E₁ y →L[𝕜] E₂ y}
    (hs : ∀ (g : G) (y : M) (w : E₁ (g⁻¹ • y)), s y (Φ₁ g y w) = Φ₂ g y (s (g⁻¹ • y) w)) :
    Φ₁.averageHom Φ₂ μ s = s := by
  funext y
  have := VectorBundle.finiteDimensional 𝕜 F₂ E₂ y
  have := FiniteDimensional.completeSpace 𝕜 (E₂ y)
  -- Every moved map equals `s y`, so the integrand is constant.
  have hconst (g : G) : (Φ₂ g y : E₂ (g⁻¹ • y) →L[𝕜] E₂ y).comp
      ((s (g⁻¹ • y)).comp ((Φ₁ g y).symm : E₁ y →L[𝕜] E₁ (g⁻¹ • y))) = s y := by
    ext w
    simp [← hs]
  rw [averageHom, funext hconst, integral_const, probReal_univ, one_smul]

variable [FiberBundle F₁ E₁] [VectorBundle 𝕜 F₁ E₁] [FiberBundle F₂ E₂] [VectorBundle 𝕜 F₂ E₂]
  [FiniteDimensional 𝕜 F₁]

omit [MeasurableSpace G] [∀ x, NormedSpace ℝ (E₂ x)] in
/-- A continuous bundle map moved by `g`, applied to a vector `v`, depends continuously on the
pair `(g, v)`, as a point of the total space. -/
theorem continuous_totalSpaceMk_apply_comp_symm [ContinuousInv G] {s : ∀ y, E₁ y →L[𝕜] E₂ y}
    (hs : Continuous fun y ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂) (E := fun y ↦ E₁ y →L[𝕜] E₂ y) y (s y)) :
    Continuous fun q : G × TotalSpace F₁ E₁ ↦ TotalSpace.mk' F₂ q.2.proj
      (Φ₂ q.1 q.2.proj (s (q.1⁻¹ • q.2.proj) ((Φ₁ q.1 q.2.proj).symm q.2.snd))) := by
  -- Move the vector back by `g`, apply `s`, and move the result forward by `g`, which is moving
  -- it back by `g⁻¹`.
  have hback : Continuous fun q : G × TotalSpace F₁ E₁ ↦ TotalSpace.mk' F₂ (q.1⁻¹ • q.2.proj)
      (s (q.1⁻¹ • q.2.proj) ((Φ₁ q.1 q.2.proj).symm q.2.snd)) :=
    ((continuous_hom_bundle_iff s).1 hs).comp Φ₁.continuous_symm
  exact (Φ₂.continuous_symm.comp (continuous_fst.inv.prodMk hback)).congr fun q ↦
    (Φ₂.totalSpaceMk_apply _ _ _).symm

variable [CompactSpace G] [OpensMeasurableSpace G] [IsFiniteMeasure μ]

omit [∀ x, NormedSpace ℝ (E₂ x)] in
/-- A continuous bundle map moved by `g` is integrable in `g`, as a family of operators on one
fibre: it depends continuously on `g`, and `G` is compact. -/
theorem integrable_comp_symm [ContinuousInv G] {s : ∀ y, E₁ y →L[𝕜] E₂ y}
    (hs : Continuous fun y ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂) (E := fun y ↦ E₁ y →L[𝕜] E₂ y) y (s y))
    (y : M) :
    Integrable (fun g ↦ (Φ₂ g y : E₂ (g⁻¹ • y) →L[𝕜] E₂ y).comp
      ((s (g⁻¹ • y)).comp ((Φ₁ g y).symm : E₁ y →L[𝕜] E₁ (g⁻¹ • y)))) μ := by
  have := VectorBundle.finiteDimensional 𝕜 F₁ E₁ y
  refine Continuous.integrable_of_hasCompactSupport (continuous_clm_apply.2 fun v ↦ ?_)
    (HasCompactSupport.of_compactSpace _)
  -- The fibre over `y` carries the topology induced from the total space.
  refine (FiberBundle.totalSpaceMk_isInducing F₂ E₂ y).continuous_iff.2 ?_
  exact (Φ₁.continuous_totalSpaceMk_apply_comp_symm Φ₂ hs).comp
    (continuous_id.prodMk (continuous_const (y := TotalSpace.mk' F₁ y v)))

omit [∀ x, NormedSpace ℝ (E₂ x)] in
/-- A continuous bundle map moved by `g`, applied to a vector `v`, is integrable in `g`. -/
theorem integrable_apply_comp_symm [ContinuousInv G] {s : ∀ y, E₁ y →L[𝕜] E₂ y}
    (hs : Continuous fun y ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂) (E := fun y ↦ E₁ y →L[𝕜] E₂ y) y (s y))
    (y : M) (v : E₁ y) :
    Integrable (fun g ↦ Φ₂ g y (s (g⁻¹ • y) ((Φ₁ g y).symm v))) μ :=
  (integrable_comp_symm Φ₁ Φ₂ μ hs y).apply_continuousLinearMap v

/-- The averaged bundle map is the integral of the moved maps, vector by vector. -/
theorem averageHom_apply [ContinuousInv G] {s : ∀ y, E₁ y →L[𝕜] E₂ y}
    (hs : Continuous fun y ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂) (E := fun y ↦ E₁ y →L[𝕜] E₂ y) y (s y))
    (y : M) (v : E₁ y) :
    Φ₁.averageHom Φ₂ μ s y v = ∫ g, Φ₂ g y (s (g⁻¹ • y) ((Φ₁ g y).symm v)) ∂μ :=
  ContinuousLinearMap.integral_apply (integrable_comp_symm Φ₁ Φ₂ μ hs y) v

/-- **The average is equivariant.** For a left-invariant finite measure `μ` on a compact group, the
average of a continuous bundle map `s` satisfies
`s_G y (Φ₁ k y w) = Φ₂ k y (s_G (k⁻¹ • y) w)` for every `k`. -/
theorem averageHom_equivariant [MeasurableMul G] [μ.IsMulLeftInvariant] [ContinuousInv G]
    {s : ∀ y, E₁ y →L[𝕜] E₂ y}
    (hs : Continuous fun y ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂) (E := fun y ↦ E₁ y →L[𝕜] E₂ y) y (s y))
    (k : G) (y : M) (w : E₁ (k⁻¹ • y)) :
    Φ₁.averageHom Φ₂ μ s y (Φ₁ k y w) = Φ₂ k y (Φ₁.averageHom Φ₂ μ s (k⁻¹ • y) w) := by
  rw [averageHom_apply Φ₁ Φ₂ μ hs, averageHom_apply Φ₁ Φ₂ μ hs,
    ← (Φ₂ k y).integral_comp_comm]
  -- Substitute `k * g` for `g`, and move by `k * g` in two steps.
  refine (integral_mul_left_eq_self _ k).symm.trans (integral_congr_ae (ae_of_all _ fun g ↦ ?_))
  have h₁ := Φ₁.totalSpaceMk_symm_mul k g y (Φ₁ k y w)
  rw [ContinuousLinearEquiv.symm_apply_apply] at h₁
  -- Applying `s` to equal points of the total space gives equal points.
  have h₂ := congrArg (fun q : TotalSpace F₁ E₁ ↦ TotalSpace.mk' F₂ q.proj (s q.proj q.snd)) h₁
  exact Φ₂.apply_mul_of_totalSpaceMk_eq k g y h₂

/-- **Averaging commutes with composition by an equivariant map on the right.** If `i : E₀ → E₁` is
a continuous equivariant bundle map, then the average of `s`, precomposed with `i`, is the average
of `s ∘ i`. -/
theorem averageHom_comp [FiberBundle F₀ E₀] [VectorBundle 𝕜 F₀ E₀] [FiniteDimensional 𝕜 F₀]
    [ContinuousInv G] {s : ∀ y, E₁ y →L[𝕜] E₂ y} {i : ∀ y, E₀ y →L[𝕜] E₁ y}
    (hs : Continuous fun y ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂) (E := fun y ↦ E₁ y →L[𝕜] E₂ y) y (s y))
    (hi : Continuous fun y ↦ TotalSpace.mk' (F₀ →L[𝕜] F₁) (E := fun y ↦ E₀ y →L[𝕜] E₁ y) y (i y))
    (hiΦ : ∀ (g : G) (y : M) (u : E₀ (g⁻¹ • y)), i y (Φ₀ g y u) = Φ₁ g y (i (g⁻¹ • y) u))
    (y : M) :
    (Φ₁.averageHom Φ₂ μ s y).comp (i y) = Φ₀.averageHom Φ₂ μ (fun y ↦ (s y).comp (i y)) y := by
  ext v
  rw [ContinuousLinearMap.comp_apply, averageHom_apply Φ₁ Φ₂ μ hs,
    averageHom_apply Φ₀ Φ₂ μ (hs.clm_bundle_comp hi)]
  refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
  -- Moving `i v` back by `g` is applying `i` to `v` moved back by `g`.
  have h : (Φ₁ g y).symm (i y v) = i (g⁻¹ • y) ((Φ₀ g y).symm v) := by
    rw [ContinuousLinearEquiv.symm_apply_eq, ← hiΦ, ContinuousLinearEquiv.apply_symm_apply]
  simp [h]

variable [FiniteDimensional 𝕜 F₂]

/-- **The average of a continuous bundle map is continuous.** For a finite measure on a compact
topological group and bundles of finite rank, the average of a bundle map which is continuous as a
section of the bundle of homomorphisms is again continuous. -/
theorem continuous_averageHom [NormedSpace ℝ F₂] [ContinuousInv G] {s : ∀ y, E₁ y →L[𝕜] E₂ y}
    (hs : Continuous fun y ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂) (E := fun y ↦ E₁ y →L[𝕜] E₂ y) y (s y)) :
    Continuous fun y ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂) (E := fun y ↦ E₁ y →L[𝕜] E₂ y) y
      (Φ₁.averageHom Φ₂ μ s y) := by
  refine continuous_iff_continuousAt.2 fun x₀ ↦ ?_
  rw [continuousAt_hom_bundle]
  refine ⟨continuousAt_id, ?_⟩
  set e₁ := trivializationAt F₁ E₁ x₀
  set e₂ := trivializationAt F₂ E₂ x₀
  have hU : e₁.baseSet ∩ e₂.baseSet ∈ 𝓝 x₀ :=
    (e₁.open_baseSet.inter e₂.open_baseSet).mem_nhds
      ⟨mem_baseSet_trivializationAt F₁ E₁ x₀, mem_baseSet_trivializationAt F₂ E₂ x₀⟩
  -- Read in the charts at `x₀`, the averaged map at `y` is `v ↦ e₂ (s_G y (e₁⁻¹ v))`; each of its
  -- values is a parametric integral over the compact group of a jointly continuous function.
  refine ContinuousOn.continuousAt (continuousOn_clm_apply.2 fun v ↦ ?_) hU
  have hmove : ContinuousOn (fun p : M × G ↦ TotalSpace.mk' F₂ p.1
      (Φ₂ p.2 p.1 (s (p.2⁻¹ • p.1) ((Φ₁ p.2 p.1).symm (e₁.symm p.1 v)))))
      ((e₁.baseSet ∩ e₂.baseSet) ×ˢ univ) :=
    (Φ₁.continuous_totalSpaceMk_apply_comp_symm Φ₂ hs).comp_continuousOn
      (continuousOn_snd.prodMk (e₁.continuousOn_symm.comp
        (continuousOn_fst.prodMk continuousOn_const)
        fun p (hp : p ∈ (e₁.baseSet ∩ e₂.baseSet) ×ˢ (univ : Set G)) ↦ ⟨hp.1.1, mem_univ _⟩))
  have hcoord : ContinuousOn (fun p : M × G ↦
      (e₂ (TotalSpace.mk' F₂ p.1
        (Φ₂ p.2 p.1 (s (p.2⁻¹ • p.1) ((Φ₁ p.2 p.1).symm (e₁.symm p.1 v)))))).2)
      ((e₁.baseSet ∩ e₂.baseSet) ×ˢ univ) :=
    continuous_snd.comp_continuousOn <| e₂.continuousOn.comp hmove
      fun p (hp : p ∈ (e₁.baseSet ∩ e₂.baseSet) ×ˢ (univ : Set G)) ↦ e₂.mem_source.2 hp.1.2
  refine (continuousOn_integral_of_compact_support (μ := μ) (f := fun (y : M) (g : G) ↦
      (e₂ (TotalSpace.mk' F₂ y (Φ₂ g y (s (g⁻¹ • y) ((Φ₁ g y).symm (e₁.symm y v)))))).2)
    isCompact_univ hcoord fun _ _ _ hg ↦ absurd (mem_univ _) hg).congr fun y hy ↦ ?_
  have := VectorBundle.finiteDimensional 𝕜 F₂ E₂ y
  have := FiniteDimensional.completeSpace 𝕜 (E₂ y)
  have := FiniteDimensional.completeSpace 𝕜 F₂
  -- Pull the chart of `E₂` out of the integral.
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.coe_comp, Function.comp_apply,
    averageHom_apply Φ₁ Φ₂ μ hs]
  rw [← ContinuousLinearMap.integral_comp_comm _ (integrable_apply_comp_symm Φ₁ Φ₂ μ hs y _)]
  refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
  rw [Trivialization.continuousLinearMapAt_apply, e₂.coe_linearMapAt_of_mem hy.2,
    e₁.symmL_apply hy.1]

/-- **Averaging commutes with composition by an equivariant map on the left.** If `p : E₂ → E₃` is
a continuous equivariant bundle map, then `p` composed with the average of `s` is the average of
`p` composed with `s`. -/
theorem comp_averageHom [FiberBundle F₃ E₃] [VectorBundle 𝕜 F₃ E₃] [FiniteDimensional 𝕜 F₃]
    [ContinuousInv G] {s : ∀ y, E₁ y →L[𝕜] E₂ y} {p : ∀ y, E₂ y →L[𝕜] E₃ y}
    (hs : Continuous fun y ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂) (E := fun y ↦ E₁ y →L[𝕜] E₂ y) y (s y))
    (hp : Continuous fun y ↦ TotalSpace.mk' (F₂ →L[𝕜] F₃) (E := fun y ↦ E₂ y →L[𝕜] E₃ y) y (p y))
    (hpΦ : ∀ (g : G) (y : M) (u : E₂ (g⁻¹ • y)), p y (Φ₂ g y u) = Φ₃ g y (p (g⁻¹ • y) u))
    (y : M) :
    (p y).comp (Φ₁.averageHom Φ₂ μ s y) = Φ₁.averageHom Φ₃ μ (fun y ↦ (p y).comp (s y)) y := by
  have := VectorBundle.finiteDimensional 𝕜 F₂ E₂ y
  have := FiniteDimensional.completeSpace 𝕜 (E₂ y)
  have := VectorBundle.finiteDimensional 𝕜 F₃ E₃ y
  have := FiniteDimensional.completeSpace 𝕜 (E₃ y)
  ext v
  rw [ContinuousLinearMap.comp_apply, averageHom_apply Φ₁ Φ₂ μ hs,
    averageHom_apply Φ₁ Φ₃ μ (hp.clm_bundle_comp hs),
    ← ContinuousLinearMap.integral_comp_comm _ (integrable_apply_comp_symm Φ₁ Φ₂ μ hs y v)]
  simp [hpΦ]

end LinearBundleAction

end TauCeti
