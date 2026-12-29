/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Polar.Bounded
public import TauCeti.Topology.VectorBundle.Riemannian.Hermitian
public import TauCeti.Topology.VectorBundle.Riemannian.MetricChange.Basic
public import TauCeti.Topology.VectorBundle.Riemannian.WithFiberMetric
import TauCeti.Topology.VectorBundle.FiniteDimensional.Model
import TauCeti.Topology.VectorBundle.Hom
import TauCeti.Topology.VectorBundle.OrthonormalFrame.Basic

/-!
# The unitary change of a Hermitian metric

Let `E` and `E'` be vector bundles over the same base, whose fibres are inner product spaces over
`𝕜 = ℝ` or `ℂ` with continuous fibre norms, and let `G x : E x ≃L[𝕜] E' x` be a bundle isomorphism.
The case to keep in mind is that of one bundle with two Hermitian metrics `h₀` and `h₁`: then `E`
and `E'` are the copies of the bundle carrying `h₀` and `h₁`, and `G` is the identity.

The Gram operator `H x = (G x)† (G x)` of `E x` is positive and satisfies
`⟪H u, v⟫ = ⟪G u, G v⟫`; for two metrics on one bundle this is `h₀(H u, v) = h₁(u, v)`. Its positive
square root is the modulus `|G x|` (`ContinuousLinearMap.modulus`), and

`U x = |G x| (G x)⁻¹ : E' x ≃ₗᵢ[𝕜] E x`

is a linear isometric equivalence (`TauCeti.metricChangeUnitary`): for two metrics on one bundle it
is `H^{1/2}`, as a unitary from the metric `h₁` to the metric `h₀`. It is the only isometric
equivalence for which `U x ∘ G x` is positive (`TauCeti.eq_metricChangeUnitary_iff`), so it does not
depend on any choice of frames. In a unitary frame `σ` of the fibre `E x` the operator `|G x|` is
read as the modulus of `G x ∘ σ`, by `ContinuousLinearMap.modulus_comp_linearIsometryEquiv`.

For bundles of finite rank, `|G x|`, `U x` and the inverse of `U x` are continuous on total spaces
as soon as `G` is (`TauCeti.continuous_totalSpaceMk_modulus`,
`TauCeti.continuous_metricChangeUnitary`, `TauCeti.continuous_metricChangeUnitary_symm`).

For a second continuous Riemannian metric `h` on a real Riemannian bundle, the inverse of
`Bundle.ContinuousRiemannianMetric.metricChangeIsometry` is the case where `E'` is the copy
`TauCeti.WithFiberMetric h` of `E` (`TauCeti.metricChangeUnitary_toWithFiberMetric`).

## Main definitions

* `TauCeti.metricChangeUnitary`: the isometric equivalence `|G x| (G x)⁻¹ : E' x ≃ₗᵢ[𝕜] E x`.

## Main results

* `TauCeti.eq_metricChangeUnitary_iff`: its characterization by positivity.
* `TauCeti.continuous_totalSpaceMk_modulus`: the fibrewise moduli of a continuous bundle map are
  continuous on the total space.
* `TauCeti.continuous_metricChangeUnitary`, `TauCeti.continuous_metricChangeUnitary_symm`:
  continuity of the isometric equivalences and of their inverses.
* `TauCeti.WithFiberMetric.inner_adjoint_comp_metricChange`: for two Riemannian metrics `g` and `h`
  on one bundle, `H = G† G` satisfies `g(H u, v) = h(u, v)`.
* `TauCeti.WithFiberMetric.modulus_metricChange_eq_smul_one`: if `h = c² g` on a fibre, with
  `0 ≤ c`, then `H^{1/2} = c`.
* `TauCeti.metricChangeUnitary_toWithFiberMetric`: agreement with `metricChangeIsometry`.

## References

* L. I. Nicolaescu, *Lectures on the Geometry of Manifolds*, 3rd ed., §10.2.3, for the comparison
  of the `L²` spaces of sections for two metrics.
-/

public section

noncomputable section

open Bundle
open scoped InnerProduct InnerProductSpace

namespace TauCeti

/-! ### The fibrewise unitary -/

section Fiber

variable {𝕜 B : Type*} [RCLike 𝕜]
  {E : B → Type*} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace 𝕜 (E x)]
  [∀ x, CompleteSpace (E x)]
  {E' : B → Type*} [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace 𝕜 (E' x)]
  [∀ x, CompleteSpace (E' x)]

/-- The **metric change unitary** `|G x| (G x)⁻¹ : E' x ≃ₗᵢ[𝕜] E x` of a family of invertible
operators `G x : E x ≃L[𝕜] E' x`, the inverse of the polar isometry of `G x`. When `E x` and `E' x`
are one space with two inner products `h₀` and `h₁`, and `G x` is the identity, it is the positive
square root `H^{1/2}` of the operator with `h₀(H u, v) = h₁(u, v)`. -/
def metricChangeUnitary (G : ∀ x, E x ≃L[𝕜] E' x) (x : B) : E' x ≃ₗᵢ[𝕜] E x :=
  ((G x : E x →L[𝕜] E' x).polarIsometryEquiv (G x).injective
    (G x).surjective.denseRange).symm

variable (G : ∀ x, E x ≃L[𝕜] E' x) (x : B)

/-- The metric change unitary is `|G x| (G x)⁻¹`. -/
theorem metricChangeUnitary_apply (w : E' x) :
    metricChangeUnitary G x w = (G x : E x →L[𝕜] E' x).modulus ((G x).symm w) :=
  (G x).polarIsometryEquiv_symm_apply _ _ w

/-- The metric change unitary composed with `G x` is the modulus of `G x`. -/
@[simp]
theorem metricChangeUnitary_apply_apply (v : E x) :
    metricChangeUnitary G x (G x v) = (G x : E x →L[𝕜] E' x).modulus v := by
  rw [metricChangeUnitary_apply, ContinuousLinearEquiv.symm_apply_apply]

/-- The inverse of the metric change unitary sends `|G x| v` to `G x v`. -/
@[simp]
theorem metricChangeUnitary_symm_modulus_apply (v : E x) :
    (metricChangeUnitary G x).symm ((G x : E x →L[𝕜] E' x).modulus v) = G x v := by
  rw [LinearIsometryEquiv.symm_apply_eq, metricChangeUnitary_apply_apply]

/-- **Uniqueness of the metric change unitary.** It is the only linear isometric equivalence
`U : E' x ≃ₗᵢ[𝕜] E x` such that `U ∘ G x` is a positive operator. -/
theorem eq_metricChangeUnitary_iff {U : E' x ≃ₗᵢ[𝕜] E x} :
    U = metricChangeUnitary G x ↔
      ((U : E' x →L[𝕜] E x) ∘L (G x : E x →L[𝕜] E' x)).IsPositive := by
  constructor
  · rintro rfl
    have h : (metricChangeUnitary G x : E' x →L[𝕜] E x) ∘L (G x : E x →L[𝕜] E' x) =
        (G x : E x →L[𝕜] E' x).modulus :=
      ContinuousLinearMap.ext fun v ↦ metricChangeUnitary_apply_apply G x v
    rw [h]
    exact ContinuousLinearMap.isPositive_modulus _
  · intro hU
    -- `U ∘ G x` is a positive square root of the Gram operator of `G x`.
    have h : (U : E' x →L[𝕜] E x) ∘L (G x : E x →L[𝕜] E' x) =
        (G x : E x →L[𝕜] E' x).modulus := by
      refine ContinuousLinearMap.eq_modulus_iff.2 ⟨hU, ContinuousLinearMap.ext fun v ↦ ?_⟩
      refine ext_inner_right 𝕜 fun w ↦ ?_
      rw [ContinuousLinearMap.comp_apply, hU.inner_left_eq_inner_right,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_coe'',
        LinearIsometryEquiv.inner_map_map, ContinuousLinearMap.adjoint_inner_left]
    refine LinearIsometryEquiv.ext fun w ↦ ?_
    have hw := DFunLike.congr_fun h ((G x).symm w)
    rw [ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_coe'',
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply] at hw
    rw [hw, metricChangeUnitary_apply]

end Fiber

/-! ### Continuity on total spaces -/

section Continuity

variable {𝕜 B F F' : Type*} [RCLike 𝕜] [TopologicalSpace B]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace 𝕜 (E x)] [∀ x, CompleteSpace (E x)] [FiberBundle F E]
  [VectorBundle 𝕜 F E] [ContinuousFiberNorm F E]
  {E' : B → Type*} [TopologicalSpace (TotalSpace F' E')] [∀ x, NormedAddCommGroup (E' x)]
  [∀ x, InnerProductSpace 𝕜 (E' x)] [∀ x, CompleteSpace (E' x)] [FiberBundle F' E']
  [VectorBundle 𝕜 F' E'] [ContinuousFiberNorm F' E']

/-- **Continuity of the fibrewise modulus.** Let `G x : E x →L[𝕜] E' x` be a bundle map, continuous
on total spaces, between vector bundles with continuous fibre metrics, with `E` of finite rank.
Applying the modulus `|G x|` in each fibre is a continuous map of the total space of `E`. The maps
`G x` need not be invertible. -/
theorem continuous_totalSpaceMk_modulus {G : ∀ x, E x →L[𝕜] E' x}
    (hG : Continuous fun z : TotalSpace F E ↦ TotalSpace.mk' F' z.proj (G z.proj z.snd)) :
    Continuous fun z : TotalSpace F E ↦ TotalSpace.mk' F z.proj ((G z.proj).modulus z.snd) := by
  have (x : B) : FiniteDimensional 𝕜 (E x) := VectorBundle.finiteDimensional 𝕜 F E x
  suffices hc : Continuous fun p : Unit × TotalSpace F E ↦
      (⟨p.2.proj, (G p.2.proj).modulus p.2.snd⟩ : TotalSpace F E) from
    hc.comp ((continuous_const (y := ())).prodMk continuous_id)
  refine continuous_totalSpaceMk_apply_of_orthonormalFrame (A := fun _ x ↦ (G x).modulus)
    fun e _ n c ↦ ?_
  let b := EuclideanSpace.basisFun (Fin n) 𝕜
  let σ := e.orthonormalFrame c b
  -- Read in the frame `σ`, the modulus of `G` is the modulus of `T = G ∘ σ`, whose source is fixed.
  let T (y : e.baseSet) : EuclideanSpace 𝕜 (Fin n) →L[𝕜] E' y :=
    G y ∘L (σ y : EuclideanSpace 𝕜 (Fin n) →L[𝕜] E y)
  have hT (y : e.baseSet) (v : EuclideanSpace 𝕜 (Fin n)) : T y v = G y (σ y v) := by
    simp only [T, ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_coe'']
  have hσ (v : EuclideanSpace 𝕜 (Fin n)) :
      Continuous fun y : e.baseSet ↦ TotalSpace.mk' F' (y : B) (G y (σ y v)) :=
    hG.comp ((OrthonormalFrameBundle.continuous_totalSpaceMk_frame v).comp
      (e.continuous_orthonormalFrame c b))
  -- The matrix coefficients of the Gram operator of `T` are inner products of continuous vectors.
  have hGram : Continuous fun y : e.baseSet ↦ (T y)† ∘L T y := by
    refine continuous_clm_apply.2 fun v ↦ ?_
    refine (continuous_finsetSum Finset.univ fun i _ ↦
      ((hσ (b i)).inner_bundle_of_continuousFiberNorm (𝕜 := 𝕜) (hσ v)).smul
        (continuous_const (y := b i))).congr fun y ↦ ?_
    refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) (b.sum_repr' (((T y)† ∘L T y) v))
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, hT, hT,
      Pi.smul_apply']
  refine ((ContinuousLinearMap.continuous_modulus_of_continuous_adjoint_comp_self hGram).comp
    continuous_snd).congr fun p ↦ ?_
  exact ContinuousLinearMap.modulus_comp_linearIsometryEquiv (G p.2) (σ p.2)

variable (G : ∀ x, E x ≃L[𝕜] E' x)
  (hG : Continuous fun z : TotalSpace F E ↦ TotalSpace.mk' F' z.proj (G z.proj z.snd))

include hG

/-- The metric change unitaries of a continuous bundle isomorphism form a continuous map of total
spaces. -/
theorem continuous_metricChangeUnitary :
    Continuous fun z : TotalSpace F' E' ↦
      TotalSpace.mk' F z.proj (metricChangeUnitary G z.proj z.snd) :=
  ((continuous_totalSpaceMk_modulus (G := fun x ↦ (G x : E x →L[𝕜] E' x)) hG).comp
    (continuous_bundle_symm G hG)).congr fun z ↦
      congrArg (TotalSpace.mk' F z.proj) (metricChangeUnitary_apply G z.proj z.snd).symm

/-- The inverses of the metric change unitaries of a continuous bundle isomorphism form a continuous
map of total spaces. -/
theorem continuous_metricChangeUnitary_symm :
    Continuous fun z : TotalSpace F E ↦
      TotalSpace.mk' F' z.proj ((metricChangeUnitary G z.proj).symm z.snd) := by
  rcases isEmpty_or_nonempty B with _ | ⟨⟨x⟩⟩
  · exact continuous_of_const fun z ↦ (IsEmpty.false z.proj).elim
  · have : FiniteDimensional 𝕜 F' := finiteDimensional_of_equiv_fiber (F := F) (G x).toLinearEquiv
    exact continuous_bundle_symm (fun x ↦ (metricChangeUnitary G x).toContinuousLinearEquiv)
      (continuous_metricChangeUnitary G hG)

end Continuity

/-! ### Two Riemannian metrics on one bundle -/

namespace WithFiberMetric

variable {B : Type*} [TopologicalSpace B] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
  [FiberBundle F E] [VectorBundle ℝ F E] (g h : ContinuousRiemannianMetric F E)
  [∀ b, CompleteSpace (WithFiberMetric g b)] [∀ b, CompleteSpace (WithFiberMetric h b)]

/-- The Gram operator `H = G† G` of the change of metric `G` from `g` to `h` is the operator with
`g(H u, v) = h(u, v)`. -/
theorem inner_adjoint_comp_metricChange (b : B) (u v : WithFiberMetric g b) :
    ⟪((metricChange g h b : WithFiberMetric g b →L[ℝ] WithFiberMetric h b)† ∘L
      (metricChange g h b : WithFiberMetric g b →L[ℝ] WithFiberMetric h b)) u, v⟫_ℝ =
      h.inner b u v := by
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearEquiv.coe_coe, inner_metricChange]

/-- If `h = c² g` on the fibre over `b`, with `0 ≤ c`, then the positive square root `H^{1/2}` of
the operator with `g(H u, v) = h(u, v)` is multiplication by `c`. -/
theorem modulus_metricChange_eq_smul_one {b : B} {c : ℝ} (hc : 0 ≤ c)
    (hgh : ∀ u v : E b, h.inner b u v = c ^ 2 * g.inner b u v) :
    (metricChange g h b : WithFiberMetric g b →L[ℝ] WithFiberMetric h b).modulus =
      c • (1 : WithFiberMetric g b →L[ℝ] WithFiberMetric g b) := by
  refine (ContinuousLinearMap.eq_modulus_iff.2
    ⟨ContinuousLinearMap.isPositive_one.smul_of_nonneg hc,
      ContinuousLinearMap.ext fun u ↦ ext_inner_right ℝ fun v ↦ ?_⟩).symm
  rw [inner_adjoint_comp_metricChange, hgh u v, ← inner_eq g b u v]
  simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply, _root_.one_apply_eq_self,
    real_inner_smul_left]
  ring

end WithFiberMetric

/-- For a second continuous metric `h` on a real bundle with fibre inner products, the metric change
unitary from the copy carrying `h` is the inverse of the metric change isometry of `h`. -/
theorem metricChangeUnitary_toWithFiberMetric {B : Type*} [TopologicalSpace B] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
    [∀ b, NormedAddCommGroup (E b)] [∀ b, InnerProductSpace ℝ (E b)]
    [∀ b, FiniteDimensional ℝ (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
    (h : ContinuousRiemannianMetric F E) (b : B) :
    metricChangeUnitary (WithFiberMetric.toWithFiberMetric h) b =
      (h.metricChangeIsometry b).symm := by
  refine ((eq_metricChangeUnitary_iff (WithFiberMetric.toWithFiberMetric h) b).2 ?_).symm
  have hc : ((h.metricChangeIsometry b).symm : WithFiberMetric h b →L[ℝ] E b) ∘L
      (WithFiberMetric.toWithFiberMetric h b : E b →L[ℝ] WithFiberMetric h b) =
      CFC.sqrt (InnerProductSpace.continuousLinearMapOfBilin (𝕜 := ℝ) (h.inner b)) :=
    ContinuousLinearMap.ext fun v ↦ by
      rw [ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_coe'',
        ContinuousLinearEquiv.coe_coe, h.metricChangeIsometry_symm_apply,
        ContinuousLinearEquiv.symm_apply_apply]
  rw [hc]
  exact ContinuousLinearMap.nonneg_iff_isPositive.1 (CFC.sqrt_nonneg _)

end TauCeti
