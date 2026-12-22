/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.VectorBundle.Riemannian
public import TauCeti.Topology.VectorBundle.Riemannian.Hermitian
import TauCeti.Topology.Algebra.Module.BilinearForm
import TauCeti.Topology.VectorBundle.Bilinear

/-!
# Metrics induced along isomorphisms of vector bundles

Let `E' → B'` and `E → B` be real vector bundles, the fibres of `E` carrying inner products whose
norms vary continuously (`TauCeti.ContinuousFiberNorm`), let `f : B' → B` be a map of the bases and
let `Φ b : E' b ≃L E (f b)` be linear isomorphisms of the fibres, continuous as a map of total
spaces. Pulling the inner products of `E` back along `Φ`, `(u, v) ↦ ⟪Φ u, Φ v⟫`, gives a continuous
Riemannian metric on `E'` (`TauCeti.inducedMetric`), for which every `Φ b` is an isometry. This
is how a bundle isomorphism that is not isometric is turned into an isometric one, by changing the
metric of its source.

## Main definitions

* `TauCeti.inducedMetric Φ hΦ`: the continuous Riemannian metric on `E'`
  induced by the inner products of `E` along `Φ`.

## Main results

* `TauCeti.inducedMetric_inner_apply`: it is `(u, v) ↦ ⟪Φ u, Φ v⟫`.
* `TauCeti.ContinuousFiberNorm.isContinuousRiemannianBundle`: on a bundle of finite rank,
  continuously varying fibre norms make the fibre inner products a continuous Riemannian metric.
* `TauCeti.continuousFiberNorm_of_isInducing`: the fibre norm stays continuous for a new model
  fibre whose total space topology induces the old one along the identity of points.
-/

public section

noncomputable section

open Bundle Set
open scoped InnerProductSpace

namespace TauCeti

section Induced

variable {B : Type*} [TopologicalSpace B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ b, NormedAddCommGroup (E b)]
  [∀ b, InnerProductSpace ℝ (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContinuousFiberNorm F E]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {B' : Type*} [TopologicalSpace B']
  {E' : B' → Type*} [TopologicalSpace (TotalSpace F' E')] [∀ b, NormedAddCommGroup (E' b)]
  [∀ b, NormedSpace ℝ (E' b)] [FiberBundle F' E'] [VectorBundle ℝ F' E']
  {f : B' → B} (Φ : ∀ b, E' b ≃L[ℝ] E (f b))

/-- The bilinear forms `(u, v) ↦ ⟪Φ u, Φ v⟫` on the fibres of `E'` vary continuously with the base
point, as a section of the bundle of bilinear forms, when `Φ` is continuous on total spaces. -/
private theorem continuous_innerSL_bilinearComp
    (hΦ : Continuous fun v : TotalSpace F' E' ↦ TotalSpace.mk' F (f v.proj) (Φ v.proj v.snd)) :
    Continuous fun b ↦ TotalSpace.mk' (F' →L[ℝ] F' →L[ℝ] ℝ)
      (E := fun b ↦ E' b →L[ℝ] E' b →L[ℝ] ℝ) b
      ((innerSL ℝ : E (f b) →L[ℝ] E (f b) →L[ℝ] ℝ).bilinearComp (Φ b : E' b →L[ℝ] E (f b))
        (Φ b : E' b →L[ℝ] E (f b))) :=
  continuous_totalSpaceMk_bilinear_of_continuousOn fun b₀ v w ↦ by
    set e := trivializationAt F' E' b₀
    -- Read in the chart `e` at `b₀`, each entry is the inner product `⟪Φ (e⁻¹ v), Φ (e⁻¹ w)⟫` of
    -- two maps into `E`, continuous on the base set.
    have hmove (u : F') : ContinuousOn (fun b ↦ TotalSpace.mk' F (f b) (Φ b (e.symm b u)))
        e.baseSet :=
      hΦ.comp_continuousOn (e.continuousOn_symm.comp (continuousOn_id.prodMk continuousOn_const)
        fun b hb ↦ ⟨hb, mem_univ _⟩)
    exact ((hmove v).inner_bundle_of_continuousFiberNorm (𝕜 := ℝ) (b := f) (hmove w)).congr
      fun b _ ↦ by simp

/-- The **metric induced along a bundle isomorphism**. For a map `f : B' → B` of the bases and
linear isomorphisms `Φ b : E' b ≃L E (f b)` of the fibres, continuous as a map of total spaces,
into a bundle whose fibre inner products have continuously varying norms, the continuous
Riemannian metric `(u, v) ↦ ⟪Φ u, Φ v⟫` on `E'`
(`TauCeti.inducedMetric_inner_apply`). Every `Φ b` is an isometry from it to the
inner product of `E (f b)`. -/
def inducedMetric
    (hΦ : Continuous fun v : TotalSpace F' E' ↦ TotalSpace.mk' F (f v.proj) (Φ v.proj v.snd)) :
    ContinuousRiemannianMetric F' E' :=
  -- Each form reads as the inner product of `E (f b)` through `Φ b`.
  let hk b := (Φ b).mem_setOfPred_symm_pos_isVonNBounded_of_inner
    (g := (innerSL ℝ : E (f b) →L[ℝ] E (f b) →L[ℝ] ℝ).bilinearComp (Φ b : E' b →L[ℝ] E (f b))
      (Φ b : E' b →L[ℝ] E (f b))) fun _ _ ↦ by simp
  { inner b := (innerSL ℝ : E (f b) →L[ℝ] E (f b) →L[ℝ] ℝ).bilinearComp
      (Φ b : E' b →L[ℝ] E (f b)) (Φ b : E' b →L[ℝ] E (f b))
    symm b := (hk b).1
    pos b := (hk b).2.1
    isVonNBounded b := (hk b).2.2
    continuous := continuous_innerSL_bilinearComp Φ hΦ }

/-- The metric induced along `Φ` is `(u, v) ↦ ⟪Φ u, Φ v⟫`. -/
@[simp]
theorem inducedMetric_inner_apply
    (hΦ : Continuous fun v : TotalSpace F' E' ↦ TotalSpace.mk' F (f v.proj) (Φ v.proj v.snd))
    (b : B') (u v : E' b) : (inducedMetric Φ hΦ).inner b u v = ⟪Φ b u, Φ b v⟫_ℝ := by
  simp [inducedMetric]

end Induced

section FiniteRank

variable {B : Type*} [TopologicalSpace B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ b, NormedAddCommGroup (E b)]
  [∀ b, InnerProductSpace ℝ (E b)] [FiberBundle F E] [VectorBundle ℝ F E]

/-- On a bundle of finite rank, fibre inner products whose norms vary continuously vary
continuously themselves: they are the metric induced along the identity of the bundle. -/
theorem ContinuousFiberNorm.isContinuousRiemannianBundle [ContinuousFiberNorm F E] :
    IsContinuousRiemannianBundle F E :=
  let g := inducedMetric (fun b ↦ ContinuousLinearEquiv.refl ℝ (E b))
    (continuous_id.congr fun _ ↦ by simp)
  ⟨⟨g.inner, g.continuous, fun _ _ _ ↦ by simp [g]⟩⟩

end FiniteRank

section ModelFiber

variable {B : Type*} {F F' : Type*} {E : B → Type*}
  [TopologicalSpace (TotalSpace F E)] [TopologicalSpace (TotalSpace F' E)]
  [∀ b, NormedAddCommGroup (E b)]

/-- The fibre norm stays continuous on the total space when the model fibre changes, for a
topology on the new total space that induces the old one along the identity of points. -/
theorem continuousFiberNorm_of_isInducing [ContinuousFiberNorm F E]
    (hi : Topology.IsInducing fun p : TotalSpace F' E ↦ TotalSpace.mk' F p.proj p.snd) :
    ContinuousFiberNorm F' E :=
  ⟨(ContinuousFiberNorm.continuous_norm (F := F) (E := E)).comp hi.continuous⟩

end ModelFiber

end TauCeti
