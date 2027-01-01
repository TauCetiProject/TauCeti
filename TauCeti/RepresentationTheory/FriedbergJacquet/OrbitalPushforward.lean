/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.LocallyConstant.Basic
public import TauCeti.RepresentationTheory.FriedbergJacquet.Cutoff
public import TauCeti.RepresentationTheory.FriedbergJacquet.LocalSection
import Mathlib.Analysis.Normed.Field.ProperSpace
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Topology.MetricSpace.Ultra.Basic
import Mathlib.Topology.MetricSpace.Ultra.Pi

/-!
# Orbital pushforward along the contraction torsor

Let `F` be a locally compact nontrivially normed field, `K` a finite-dimensional field extension
of `F` with an ultrametric norm and an involution `σ` fixing `F` (for instance a quadratic extension
`E/F` of nonarchimedean local fields), and let `(W₁, h₁)` and `(W₂, h₂)` be finite-dimensional
signed hermitian spaces over `K` carrying norms. On the invertible maps `X : W₂ ≃ W₁`, the signed
contraction `r₁(X) = -X X^τ` is a right `U(W₂)`-torsor over its image `Ω(W₁, W₂)` inside the
invertible self-adjoint endomorphisms of `W₁`, with local analytic sections
(`TauCeti/RepresentationTheory/FriedbergJacquet/LocalSection.lean`).

Fix a left-invariant measure `μ` on `U(W₂)` (finite on compact sets). The **orbital pushforward**
`r_! f` of a function `f : Hom(W₂, W₁) → E` along `r₁` is defined by integrating over the right
`U(W₂)`-fibre:

  `r_! f (y) = ∫ u : U(W₂), f (X u) ∂μ`

whenever `y = r₁(X) ∈ Ω(W₁, W₂)` for an invertible `X`, and `r_! f (y) = 0` for `y ∉ Ω(W₁, W₂)`.
Because `r₁` is a right `U(W₂)`-torsor on invertible maps and `μ` is left-invariant, the integral is
independent of the choice of lift `X` (`TauCeti.FriedbergJacquet.orbitalPushforward_apply_of_eq`).

This file establishes:

* **Linearity and support.** `r_!` is linear on continuous compactly supported functions, depends
  only on the values of `f` on `r₁⁻¹(B)` over any set `B`
  (`TauCeti.FriedbergJacquet.orbitalPushforward_eq_of_eqOn`), and satisfies
  `supp (r_! f) ⊆ r₁ (supp f ∩ Iso(W₂, W₁))`. Thus if `f` has compact support in `Hom(W₂, W₁)`,
  then `r_! f` has relatively compact support in `Herm(W₁)`, and if `f` has compact support in the
  invertible maps, then `r_! f` has compact support in `Ω(W₁, W₂)`.
* **Local constancy.** Away from characteristic `2`, for any locally constant compactly supported
  `f` on `Hom(W₂, W₁)` (not necessarily supported away from singular maps), `r_! f` is locally
  constant on the invertible self-adjoint endomorphisms of `W₁`
  (`TauCeti.FriedbergJacquet.isLocallyConstant_domRestrict_orbitalPushforward_inv`). Near a point of
  `Ω(W₁, W₂)` this uses an invariant cutoff
  (`TauCeti.FriedbergJacquet.exists_isClopen_indicator_cutoff`) together with a local section;
  outside `Ω(W₁, W₂)` it follows from closedness of `Ω(W₁, W₂)` inside the invertible self-adjoint
  endomorphisms.

Surjectivity of `r_!` onto compactly supported locally constant functions on `Ω(W₁, W₂)` is proved
in `TauCeti/RepresentationTheory/FriedbergJacquet/FiberIntegration.lean`.

For example, in unramified standard rank one with `vol U(1) = 1`, `r_! 1_{O_E}` is the indicator
of `{t ∈ F^× | v_F(-t) ≥ 0 even}`, which is locally constant on `F^×` with support accumulating at
`0`, while `r_! 1_{O_E^×} = 1_{O_F^×}` is compactly supported in `Ω = -N(E^×)`.

## Main definitions

* `TauCeti.FriedbergJacquet.orbitalPushforward`: the fibre integral `r_! f` along `r₁`, extended
  by zero outside `Ω(W₁, W₂)`.

## Main results

* `TauCeti.FriedbergJacquet.orbitalPushforward_apply_of_eq`: independence of the invertible lift.
* `TauCeti.FriedbergJacquet.orbitalPushforward_add`,
  `TauCeti.FriedbergJacquet.orbitalPushforward_smul`,
  `TauCeti.FriedbergJacquet.orbitalPushforward_finsetSum`: linearity.
* `TauCeti.FriedbergJacquet.tsupport_orbitalPushforward_subset`,
  `TauCeti.FriedbergJacquet.hasCompactSupport_domRestrict_orbitalPushforward`: support control.
* `TauCeti.FriedbergJacquet.isLocallyConstant_domRestrict_orbitalPushforward_inv`: local constancy
  on the invertible self-adjoint endomorphisms.

## References

* S. Leslie, *The endoscopic fundamental lemma for unitary Friedberg–Jacquet periods*,
  Ann. of Math. 201 (2025), 551–645, arXiv:1911.07907, §2.1, equation (2.4) and discussion.
* S. Leslie, *Endoscopy for unitary symmetric spaces*, arXiv:1910.09685, §3.2 and Appendix A
  (Proposition A.3).
-/

public section

open Filter MeasureTheory Module Set Topology

namespace TauCeti.FriedbergJacquet

/-! ### Definition and lift independence -/

section Definition

variable {K V₁ V₂ E : Type*} [NontriviallyNormedField K] [CompleteSpace K]
  [NormedAddCommGroup V₁] [NormedSpace K V₁] [FiniteDimensional K V₁]
  [NormedAddCommGroup V₂] [NormedSpace K V₂] [FiniteDimensional K V₂]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {σ : K →+* K} {ε : ℤˣ} (H₁ : SignedHermitianSpace K V₁ σ ε) (H₂ : SignedHermitianSpace K V₂ σ ε)
  [MeasurableSpace H₂.form.isometryGroup] (μ : Measure H₂.form.isometryGroup)

/-- The **orbital pushforward** `r_! f` of `f : Hom(W₂, W₁) → E` along the signed contraction
`r₁(X) = -X X^τ`. At a point `y ∈ Ω(W₁, W₂)` it is the fibre integral `∫ u : U(W₂), f (X u) ∂μ`
over a bijective lift `X` with `r₁(X) = y` (independent of `X` when `μ` is left-invariant, by
`TauCeti.FriedbergJacquet.orbitalPushforward_apply_of_eq`), and outside `Ω(W₁, W₂)` it is `0`. -/
noncomputable def orbitalPushforward (f : (V₂ →L[K] V₁) → E) (y : V₁ →L[K] V₁) : E :=
  open scoped Classical in
  if hy : y ∈ continuousLeftContraction H₁ H₂ '' {X | Function.Bijective X} then
    ∫ u : H₂.form.isometryGroup,
      f (hy.choose.comp (LinearMap.toContinuousLinearMap (u : V₂ ≃ₗ[K] V₂).toLinearMap)) ∂μ
  else 0

/-- Outside the image `Ω(W₁, W₂)` of the invertible maps under `r₁`, the orbital pushforward
vanishes. -/
@[simp]
theorem orbitalPushforward_apply_of_notMem {f : (V₂ →L[K] V₁) → E} {y : V₁ →L[K] V₁}
    (hy : y ∉ continuousLeftContraction H₁ H₂ '' {X | Function.Bijective X}) :
    orbitalPushforward H₁ H₂ μ f y = 0 := by
  simp [orbitalPushforward, hy]

omit [MeasurableSpace H₂.form.isometryGroup] in
/-- The contraction `r₁` is invariant under the right action of `U(W₂)`. -/
@[simp]
theorem continuousLeftContraction_comp_isometryGroup (X : V₂ →L[K] V₁)
    (u : H₂.form.isometryGroup) :
    continuousLeftContraction H₁ H₂
        (X.comp (LinearMap.toContinuousLinearMap (u : V₂ ≃ₗ[K] V₂).toLinearMap)) =
      continuousLeftContraction H₁ H₂ X :=
  ContinuousLinearMap.coe_injective <| by
    rw [coe_continuousLeftContraction, coe_continuousLeftContraction]
    exact leftContraction_comp_isometryGroup H₁ H₂ X u

/-- **Independence of the lift.** When `μ` is left-invariant, the value of `r_! f` at `y = r₁(X)`
is `∫ u : U(W₂), f (X u) ∂μ` for every bijective lift `X` of `y`. -/
theorem orbitalPushforward_apply_of_eq [MeasurableMul H₂.form.isometryGroup]
    [μ.IsMulLeftInvariant] {f : (V₂ →L[K] V₁) → E}
    {X : V₂ →L[K] V₁} {y : V₁ →L[K] V₁} (hX : Function.Bijective X)
    (hXy : continuousLeftContraction H₁ H₂ X = y) :
    orbitalPushforward H₁ H₂ μ f y =
      ∫ u : H₂.form.isometryGroup,
        f (X.comp (LinearMap.toContinuousLinearMap (u : V₂ ≃ₗ[K] V₂).toLinearMap)) ∂μ := by
  have hy : y ∈ continuousLeftContraction H₁ H₂ '' {X | Function.Bijective X} := ⟨X, hX, hXy⟩
  rw [orbitalPushforward, dite_eq_left hy]
  obtain ⟨hX₀, hX₀y⟩ := hy.choose_spec
  set eX : V₂ ≃ₗ[K] V₁ := .ofBijective (X : V₂ →ₗ[K] V₁) hX
  set eX₀ : V₂ ≃ₗ[K] V₁ := .ofBijective (hy.choose : V₂ →ₗ[K] V₁) hX₀
  -- Since `r₁(X₀) = r₁(X)`, the torsor gives `u₀ ∈ U(W₂)` with `X₀ = X u₀`.
  have heq : leftContraction H₁ H₂ eX = leftContraction H₁ H₂ eX₀ := by
    have h1 : leftContraction H₁ H₂ eX = (continuousLeftContraction H₁ H₂ X : Module.End K V₁) := by
      rw [coe_continuousLeftContraction]
      exact congrArg (leftContraction H₁ H₂) (LinearMap.ext fun _ ↦ rfl)
    have h2 : leftContraction H₁ H₂ eX₀ =
        (continuousLeftContraction H₁ H₂ hy.choose : Module.End K V₁) := by
      rw [coe_continuousLeftContraction]
      exact congrArg (leftContraction H₁ H₂) (LinearMap.ext fun _ ↦ rfl)
    rw [h1, h2, hXy, hX₀y]
  let u₀ : H₂.form.isometryGroup :=
    (leftContractionFiberEquiv H₁ H₂ eX).symm ⟨eX₀, heq.symm⟩
  have hcomp (u : H₂.form.isometryGroup) :
      hy.choose.comp (LinearMap.toContinuousLinearMap (u : V₂ ≃ₗ[K] V₂).toLinearMap) =
        X.comp (LinearMap.toContinuousLinearMap ((u₀ * u : H₂.form.isometryGroup) :
          V₂ ≃ₗ[K] V₂).toLinearMap) := by
    ext v
    change eX₀ ((u : V₂ ≃ₗ[K] V₂) v) = eX ((u₀ : V₂ ≃ₗ[K] V₂) ((u : V₂ ≃ₗ[K] V₂) v))
    simp [u₀]
  simp_rw [hcomp]
  exact integral_mul_left_eq_self
    (fun u : H₂.form.isometryGroup ↦
      f (X.comp (LinearMap.toContinuousLinearMap (u : V₂ ≃ₗ[K] V₂).toLinearMap))) u₀

/-- At the contraction `r₁(X)` of an invertible map `X`, `r_! f (r₁(X)) = ∫ u, f (X u) ∂μ`. -/
@[simp]
theorem orbitalPushforward_continuousLeftContraction [MeasurableMul H₂.form.isometryGroup]
    [μ.IsMulLeftInvariant] {f : (V₂ →L[K] V₁) → E}
    {X : V₂ →L[K] V₁} (hX : Function.Bijective X) :
    orbitalPushforward H₁ H₂ μ f (continuousLeftContraction H₁ H₂ X) =
      ∫ u : H₂.form.isometryGroup,
        f (X.comp (LinearMap.toContinuousLinearMap (u : V₂ ≃ₗ[K] V₂).toLinearMap)) ∂μ :=
  orbitalPushforward_apply_of_eq H₁ H₂ μ hX rfl

/-- Because the right action of `U(W₂)` preserves `r₁`, the value of `r_! f` on a set `B` depends
only on the restriction of `f` to `r₁⁻¹(B)`. -/
theorem orbitalPushforward_eq_of_eqOn {f g : (V₂ →L[K] V₁) → E} {B : Set (V₁ →L[K] V₁)}
    (hfg : EqOn f g (continuousLeftContraction H₁ H₂ ⁻¹' B)) {y : V₁ →L[K] V₁} (hyB : y ∈ B) :
    orbitalPushforward H₁ H₂ μ f y = orbitalPushforward H₁ H₂ μ g y := by
  by_cases hy : y ∈ continuousLeftContraction H₁ H₂ '' {X | Function.Bijective X}
  · simp only [orbitalPushforward, dite_eq_left hy]
    refine integral_congr_ae (.of_forall fun u ↦ hfg ?_)
    rw [mem_preimage, continuousLeftContraction_comp_isometryGroup, hy.choose_spec.2]
    exact hyB
  · simp [orbitalPushforward, hy]

/-- The orbital pushforward of `0` is `0`. -/
@[simp]
theorem orbitalPushforward_zero :
    orbitalPushforward H₁ H₂ μ (0 : (V₂ →L[K] V₁) → E) = 0 := by
  ext y
  by_cases hy : y ∈ continuousLeftContraction H₁ H₂ '' {X | Function.Bijective X} <;>
    simp [orbitalPushforward, hy]

/-- The orbital pushforward commutes with scalar multiplication. -/
@[simp]
theorem orbitalPushforward_smul {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 E]
    [NormSMulClass 𝕜 E] [SMulCommClass ℝ 𝕜 E] (c : 𝕜) (f : (V₂ →L[K] V₁) → E) :
    orbitalPushforward H₁ H₂ μ (c • f) = c • orbitalPushforward H₁ H₂ μ f := by
  ext y
  by_cases hy : y ∈ continuousLeftContraction H₁ H₂ '' {X | Function.Bijective X}
  · simp only [orbitalPushforward, dite_eq_left hy, Pi.smul_apply]
    exact integral_smul c _
  · simp [orbitalPushforward, hy]

/-- The orbital pushforward commutes with negation. -/
@[simp]
theorem orbitalPushforward_neg (f : (V₂ →L[K] V₁) → E) :
    orbitalPushforward H₁ H₂ μ (-f) = -orbitalPushforward H₁ H₂ μ f := by
  ext y
  by_cases hy : y ∈ continuousLeftContraction H₁ H₂ '' {X | Function.Bijective X}
  · simp only [orbitalPushforward, dite_eq_left hy, Pi.neg_apply]
    exact integral_neg _
  · simp [orbitalPushforward, hy]

/-- The support of `r_! f` lies in the contraction image of `supp f ∩ Iso(W₂, W₁)`. -/
theorem support_orbitalPushforward_subset (f : (V₂ →L[K] V₁) → E) :
    Function.support (orbitalPushforward H₁ H₂ μ f) ⊆
      continuousLeftContraction H₁ H₂ '' (Function.support f ∩ {X | Function.Bijective X}) := by
  intro y hy
  rw [Function.mem_support] at hy
  by_cases hyΩ : y ∈ continuousLeftContraction H₁ H₂ '' {X | Function.Bijective X}
  · rw [orbitalPushforward, dite_eq_left hyΩ] at hy
    by_contra hnot
    refine hy (integral_eq_zero_of_ae (.of_forall fun u ↦ ?_))
    by_contra hfu
    refine hnot ⟨hyΩ.choose.comp (LinearMap.toContinuousLinearMap (u : V₂ ≃ₗ[K] V₂).toLinearMap),
      ⟨hfu, hyΩ.choose_spec.1.comp (u : V₂ ≃ₗ[K] V₂).bijective⟩, ?_⟩
    rw [continuousLeftContraction_comp_isometryGroup, hyΩ.choose_spec.2]
  · exact (hy (orbitalPushforward_apply_of_notMem H₁ H₂ μ hyΩ)).elim

/-- The topological support of `r_! f` lies in `r₁ (tsupport f)` whenever `f` has compact support:
in particular, `r_! f` has relatively compact support in `Herm(W₁)`. -/
theorem tsupport_orbitalPushforward_subset {F : Type*} [NontriviallyNormedField F] [CompleteSpace F]
    [NormedAlgebra F K] [FiniteDimensional F K]
    (hσ : ∀ c : F, σ (algebraMap F K c) = algebraMap F K c)
    {f : (V₂ →L[K] V₁) → E} (hfc : HasCompactSupport f) :
    tsupport (orbitalPushforward H₁ H₂ μ f) ⊆ continuousLeftContraction H₁ H₂ '' tsupport f := by
  have hcomp : IsCompact (continuousLeftContraction H₁ H₂ '' tsupport f) :=
    hfc.image (continuous_continuousLeftContraction H₁ H₂ hσ)
  exact closure_minimal
    ((support_orbitalPushforward_subset H₁ H₂ μ f).trans
      (image_mono (inter_subset_left.trans subset_closure)))
    hcomp.isClosed

/-- If `f` has compact support in `Hom(W₂, W₁)`, then `r_! f` has compact support in `End(W₁)`. -/
theorem hasCompactSupport_orbitalPushforward {F : Type*} [NontriviallyNormedField F]
    [CompleteSpace F] [NormedAlgebra F K] [FiniteDimensional F K]
    (hσ : ∀ c : F, σ (algebraMap F K c) = algebraMap F K c)
    {f : (V₂ →L[K] V₁) → E} (hfc : HasCompactSupport f) :
    HasCompactSupport (orbitalPushforward H₁ H₂ μ f) :=
  (hfc.image (continuous_continuousLeftContraction H₁ H₂ hσ)).of_isClosed_subset
    isClosed_closure (tsupport_orbitalPushforward_subset H₁ H₂ μ hσ hfc)

/-- If `f` is compactly supported in the invertible Hom maps, the topological support of `r_! f`
lies inside `Ω(W₁, W₂)`. -/
theorem tsupport_orbitalPushforward_subset_image {F : Type*} [NontriviallyNormedField F]
    [CompleteSpace F] [NormedAlgebra F K] [FiniteDimensional F K]
    (hσ : ∀ c : F, σ (algebraMap F K c) = algebraMap F K c)
    {f : (V₂ →L[K] V₁) → E} (hfc : HasCompactSupport f)
    (hinv : tsupport f ⊆ {X | Function.Bijective X}) :
    tsupport (orbitalPushforward H₁ H₂ μ f) ⊆
      continuousLeftContraction H₁ H₂ '' {X | Function.Bijective X} :=
  (tsupport_orbitalPushforward_subset H₁ H₂ μ hσ hfc).trans (image_mono hinv)

/-- If `f` is compactly supported in the invertible Hom maps, the restriction of `r_! f` to any
subset `S` containing `Ω(W₁, W₂)` (such as `Ω(W₁, W₂)` itself or the invertible self-adjoint
endomorphisms) has compact support in `S`. -/
theorem hasCompactSupport_domRestrict_orbitalPushforward {F : Type*} [NontriviallyNormedField F]
    [CompleteSpace F] [NormedAlgebra F K] [FiniteDimensional F K]
    (hσ : ∀ c : F, σ (algebraMap F K c) = algebraMap F K c)
    {f : (V₂ →L[K] V₁) → E} (hfc : HasCompactSupport f)
    (hinv : tsupport f ⊆ {X | Function.Bijective X})
    {S : Set (V₁ →L[K] V₁)}
    (hS : continuousLeftContraction H₁ H₂ '' {X | Function.Bijective X} ⊆ S) :
    HasCompactSupport (S.domRestrict (orbitalPushforward H₁ H₂ μ f)) := by
  have hcomp : IsCompact (continuousLeftContraction H₁ H₂ '' tsupport f) :=
    hfc.image (continuous_continuousLeftContraction H₁ H₂ hσ)
  have hsub : continuousLeftContraction H₁ H₂ '' tsupport f ⊆ S :=
    (image_mono hinv).trans hS
  have hpre : IsCompact ((Subtype.val : S → V₁ →L[K] V₁) ⁻¹'
      (continuousLeftContraction H₁ H₂ '' tsupport f)) := by
    have h_isCompact : IsCompact ((Subtype.val : S → V₁ →L[K] V₁) ''
        ((Subtype.val : S → V₁ →L[K] V₁) ⁻¹'
          (continuousLeftContraction H₁ H₂ '' tsupport f))) := by
      rwa [Subtype.image_preimage_coe, inter_eq_self_of_subset_right hsub]
    exact Topology.IsEmbedding.subtypeVal.isCompact_iff.2 h_isCompact
  refine hpre.of_isClosed_subset isClosed_closure
    (closure_minimal ?_ (hcomp.isClosed.preimage continuous_subtypeVal))
  intro y hy
  exact tsupport_orbitalPushforward_subset H₁ H₂ μ hσ hfc (subset_closure hy)

end Definition

/-! ### Closed embedding of `U(W₂)` and continuity helpers -/

section Topology

variable {F K V₁ V₂ : Type*} [NontriviallyNormedField F] [CompleteSpace F]
  [NontriviallyNormedField K] [CompleteSpace K] [NormedAlgebra F K] [FiniteDimensional F K]
  [NormedAddCommGroup V₁] [NormedSpace K V₁] [FiniteDimensional K V₁]
  [NormedAddCommGroup V₂] [NormedSpace K V₂] [FiniteDimensional K V₂]
  {σ : K →+* K} {ε : ℤˣ} (H₂ : SignedHermitianSpace K V₂ σ ε)

/-- The self-adjoint endomorphisms of a normed signed hermitian space form a closed subset of
`End(W)`. -/
theorem isClosed_selfAdjoint {V : Type*} [NormedAddCommGroup V] [NormedSpace K V]
    [FiniteDimensional K V] (H : SignedHermitianSpace K V σ ε)
    (hσ : ∀ c : F, σ (algebraMap F K c) = algebraMap F K c) :
    IsClosed {y : V →L[K] V | signedHermitianAdjoint H (y : Module.End K V) = y} := by
  let _ : NormedSpace F V := NormedSpace.restrictScalars F K V
  have : IsScalarTower F K V := .of_algebraMap_smul fun _ _ ↦ rfl
  have hset : {y : V →L[K] V | signedHermitianAdjoint H (y : Module.End K V) = y} =
      {y : V →L[K] V | signedHermitianHomAdjointL H H hσ y = y} := by
    ext y; simp [← ContinuousLinearMap.coe_inj, signedHermitianHomAdjoint_self]
  rw [hset]
  exact isClosed_eq (signedHermitianHomAdjointL H H hσ).continuous continuous_id

private theorem range_isometryGroup_toCLM
    [NormedSpace F V₂] [IsScalarTower F K V₂]
    (hσ : ∀ c : F, σ (algebraMap F K c) = algebraMap F K c) :
    range (fun u : H₂.form.isometryGroup ↦
        LinearMap.toContinuousLinearMap (u : V₂ ≃ₗ[K] V₂).toLinearMap) =
      {u : V₂ →L[K] V₂ | signedHermitianHomAdjointL H₂ H₂ hσ u ∘L u =
        ContinuousLinearMap.id K V₂} := by
  ext u
  constructor
  · rintro ⟨g, rfl⟩
    ext v
    have h := (SignedHermitianSpace.mem_isometryGroup_iff_signedHermitianAdjoint_eq_symm H₂).1
      g.property
    simpa [signedHermitianHomAdjoint_self] using
      congrArg (fun f : V₂ →ₗ[K] V₂ ↦ f ((g : V₂ ≃ₗ[K] V₂) v)) h
  · intro hu
    have hleft (v : V₂) : signedHermitianHomAdjoint H₂ H₂ (u : V₂ →ₗ[K] V₂) (u v) = v := by
      simpa [signedHermitianHomAdjointL_apply_apply] using
        congrArg (fun f : V₂ →L[K] V₂ ↦ f v) hu
    have hinj : Function.Injective (u : V₂ →ₗ[K] V₂) := Function.LeftInverse.injective hleft
    let e : V₂ ≃ₗ[K] V₂ := .ofBijective (u : V₂ →ₗ[K] V₂)
      ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩
    have he : e ∈ H₂.form.isometryGroup := by
      rw [SignedHermitianSpace.mem_isometryGroup_iff_signedHermitianAdjoint_eq_symm]
      ext v
      have h := hleft (e.symm v)
      have hev : u (e.symm v) = v := e.apply_symm_apply v
      rw [hev] at h
      have he_coe : (e : Module.End K V₂) = (u : Module.End K V₂) := rfl
      rw [he_coe, ← signedHermitianHomAdjoint_self]
      exact h
    exact ⟨⟨e, he⟩, ContinuousLinearMap.ext fun _ ↦ rfl⟩

/-- The inclusion of `U(W₂)` into `End(W₂)` is a closed embedding when `U(W₂)` carries the induced
topology. -/
theorem isClosedEmbedding_isometryGroup_toCLM
    (hσ : ∀ c : F, σ (algebraMap F K c) = algebraMap F K c)
    [TopologicalSpace H₂.form.isometryGroup]
    (ht : Topology.IsInducing
      (fun u : H₂.form.isometryGroup ↦
        LinearMap.toContinuousLinearMap (u : V₂ ≃ₗ[K] V₂).toLinearMap)) :
    Topology.IsClosedEmbedding
      (fun u : H₂.form.isometryGroup ↦
        LinearMap.toContinuousLinearMap (u : V₂ ≃ₗ[K] V₂).toLinearMap) := by
  let _ : NormedSpace F V₂ := NormedSpace.restrictScalars F K V₂
  have : IsScalarTower F K V₂ := .of_algebraMap_smul fun _ _ ↦ rfl
  refine ⟨⟨ht, fun _ _ huv ↦ Subtype.ext (LinearEquiv.ext fun x ↦
    congrArg (fun f : V₂ →L[K] V₂ ↦ f x) huv)⟩, ?_⟩
  rw [range_isometryGroup_toCLM H₂ hσ]
  exact isClosed_eq
    ((signedHermitianHomAdjointL H₂ H₂ hσ).continuous.clm_comp continuous_id)
    continuous_const

omit [FiniteDimensional K V₁] in
/-- Left multiplication by an invertible map `X : W₂ ≃ W₁` gives a closed embedding of `U(W₂)` into
`Hom(W₂, W₁)`. -/
private theorem isClosedEmbedding_comp_isometryGroup
    (hσ : ∀ c : F, σ (algebraMap F K c) = algebraMap F K c)
    [TopologicalSpace H₂.form.isometryGroup]
    (ht : Topology.IsInducing
      (fun u : H₂.form.isometryGroup ↦
        LinearMap.toContinuousLinearMap (u : V₂ ≃ₗ[K] V₂).toLinearMap))
    {X : V₂ →L[K] V₁} (hX : Function.Bijective X) :
    Topology.IsClosedEmbedding (fun u : H₂.form.isometryGroup ↦
      X.comp (LinearMap.toContinuousLinearMap (u : V₂ ≃ₗ[K] V₂).toLinearMap)) := by
  let e : V₂ ≃L[K] V₁ := (LinearEquiv.ofBijective (X : V₂ →ₗ[K] V₁) hX).toContinuousLinearEquiv
  let φ : (V₂ →L[K] V₂) ≃ₜ (V₂ →L[K] V₁) :=
    { toFun := fun f ↦ (e : V₂ →L[K] V₁).comp f
      invFun := fun g ↦ (e.symm : V₁ →L[K] V₂).comp g
      left_inv := fun _ ↦ ContinuousLinearMap.ext fun _ ↦ by simp
      right_inv := fun _ ↦ ContinuousLinearMap.ext fun _ ↦ by simp
      continuous_toFun := continuous_const.clm_comp continuous_id
      continuous_invFun := continuous_const.clm_comp continuous_id }
  exact φ.isClosedEmbedding.comp (isClosedEmbedding_isometryGroup_toCLM H₂ hσ ht)

end Topology

/-! ### Continuous inverses and ultrametric compact open neighbourhoods -/

section Helpers

variable {K V₁ V₂ : Type*} [NontriviallyNormedField K] [CompleteSpace K]
  [NormedAddCommGroup V₁] [NormedSpace K V₁] [FiniteDimensional K V₁]
  [NormedAddCommGroup V₂] [NormedSpace K V₂] [FiniteDimensional K V₂]

/-- Inverse of a continuous linear map as a continuous linear map, returning `0` when not
bijective. -/
noncomputable def invCLM (X : V₂ →L[K] V₁) : V₁ →L[K] V₂ :=
  open scoped Classical in
  if h : Function.Bijective X then
    LinearMap.toContinuousLinearMap (LinearEquiv.ofBijective (X : V₂ →ₗ[K] V₁) h).symm.toLinearMap
  else 0

omit [FiniteDimensional K V₂] in
/-- Left-inverse identity for `invCLM` on a bijective map. -/
theorem invCLM_comp_self {X : V₂ →L[K] V₁} (hX : Function.Bijective X) (v : V₂) :
    invCLM X (X v) = v := by
  rw [invCLM, dite_eq_left hX]
  exact (LinearEquiv.ofBijective (X : V₂ →ₗ[K] V₁) hX).symm_apply_apply v

omit [FiniteDimensional K V₂] in
/-- Right-inverse identity for `invCLM` on a bijective map. -/
theorem self_comp_invCLM {X : V₂ →L[K] V₁} (hX : Function.Bijective X) (w : V₁) :
    X (invCLM X w) = w := by
  rw [invCLM, dite_eq_left hX]
  exact (LinearEquiv.ofBijective (X : V₂ →ₗ[K] V₁) hX).apply_symm_apply w

/-- For a continuous map `s` into `Hom(W₂, W₁)` that is invertible on `S`, the map
`(y, X) ↦ (s y)⁻¹ ∘ X` is continuous on `S × Hom(W₂, W₁)`. -/
theorem continuousOn_invCLM_comp_of_bijective
    {S : Set (V₁ →L[K] V₁)} {s : (V₁ →L[K] V₁) → (V₂ →L[K] V₁)}
    (hs : ContinuousOn s S) (hbij : ∀ y ∈ S, Function.Bijective (s y))
    {y₀ : V₁ →L[K] V₁} (hy₀ : y₀ ∈ S) :
    ContinuousOn
      (fun p : (V₁ →L[K] V₁) × (V₂ →L[K] V₁) ↦ (invCLM (s p.1)).comp p.2) (S ×ˢ univ) := by
  have : CompleteSpace V₂ := FiniteDimensional.completeSpace K V₂
  let e₀ : V₂ ≃L[K] V₁ :=
    (LinearEquiv.ofBijective (s y₀ : V₂ →ₗ[K] V₁) (hbij y₀ hy₀)).toContinuousLinearEquiv
  let unitOf {y : V₁ →L[K] V₁} (hy : y ∈ S) : (V₂ →L[K] V₂)ˣ :=
    let e : V₂ ≃L[K] V₁ :=
      (LinearEquiv.ofBijective (s y : V₂ →ₗ[K] V₁) (hbij y hy)).toContinuousLinearEquiv
    { val := (e₀.symm : V₁ →L[K] V₂).comp (e : V₂ →L[K] V₁)
      inv := (e.symm : V₁ →L[K] V₂).comp (e₀ : V₂ →L[K] V₁)
      val_inv := ContinuousLinearMap.ext fun _ ↦ by simp
      inv_val := ContinuousLinearMap.ext fun _ ↦ by simp }
  have hunit_eq {y : V₁ →L[K] V₁} (hy : y ∈ S) (w : V₁) :
      Ring.inverse ((e₀.symm : V₁ →L[K] V₂).comp (s y)) (e₀.symm w) = invCLM (s y) w := by
    have hsy : (e₀.symm : V₁ →L[K] V₂).comp (s y) =
        ((unitOf hy : (V₂ →L[K] V₂)ˣ) : V₂ →L[K] V₂) :=
      ContinuousLinearMap.ext fun _ ↦ by simp [unitOf]
    rw [hsy, Ring.inverse_unit]
    refine (hbij y hy).1 ?_
    rw [self_comp_invCLM (hbij y hy)]
    change s y ((LinearEquiv.ofBijective (s y : V₂ →ₗ[K] V₁) (hbij y hy)).symm (e₀ (e₀.symm w))) = w
    rw [e₀.apply_symm_apply]
    exact (LinearEquiv.ofBijective (s y : V₂ →ₗ[K] V₁) (hbij y hy)).apply_symm_apply w
  intro p hp
  have hS : p.1 ∈ S := hp.1
  have h1 : ContinuousWithinAt (fun q : (V₁ →L[K] V₁) × (V₂ →L[K] V₁) ↦
      (e₀.symm : V₁ →L[K] V₂).comp (s q.1)) (S ×ˢ univ) p :=
    continuousWithinAt_const.clm_comp ((hs p.1 hS).comp continuous_fst.continuousWithinAt
      (fun _ hq ↦ hq.1))
  have h2 : ContinuousWithinAt (fun q : (V₁ →L[K] V₁) × (V₂ →L[K] V₁) ↦
      (e₀.symm : V₁ →L[K] V₂).comp q.2) (S ×ˢ univ) p :=
    continuousWithinAt_const.clm_comp continuous_snd.continuousWithinAt
  have hinv_at : ContinuousAt (Ring.inverse (M₀ := V₂ →L[K] V₂))
      ((e₀.symm : V₁ →L[K] V₂).comp (s p.1)) := by
    have hsp : (e₀.symm : V₁ →L[K] V₂).comp (s p.1) =
        ((unitOf hS : (V₂ →L[K] V₂)ˣ) : V₂ →L[K] V₂) :=
      ContinuousLinearMap.ext fun _ ↦ by simp [unitOf]
    rw [hsp]; exact NormedRing.inverse_continuousAt (unitOf hS)
  have hinv_comp : ContinuousWithinAt
      (fun q : (V₁ →L[K] V₁) × (V₂ →L[K] V₁) ↦
        Ring.inverse ((e₀.symm : V₁ →L[K] V₂).comp (s q.1))) (S ×ˢ univ) p :=
    ContinuousWithinAt.comp (s := S ×ˢ univ) (t := univ)
      (g := Ring.inverse (M₀ := V₂ →L[K] V₂))
      (f := fun q : (V₁ →L[K] V₁) × (V₂ →L[K] V₁) ↦ (e₀.symm : V₁ →L[K] V₂).comp (s q.1))
      hinv_at.continuousWithinAt h1 (mapsTo_univ _ _)
  exact (hinv_comp.clm_comp h2).congr
    (fun q hq ↦ ContinuousLinearMap.ext fun v ↦ (hunit_eq hq.1 (q.2 v)).symm)
    (ContinuousLinearMap.ext fun v ↦ (hunit_eq hS (p.2 v)).symm)

/-- Over a finite-dimensional space over a proper ultrametric field, every point has a compact open
neighbourhood inside any given open neighbourhood. -/
theorem exists_isCompact_isOpen_mem_subset {W : Type*} [NormedAddCommGroup W]
    [NormedSpace K W] [FiniteDimensional K W] [ProperSpace K] [IsUltrametricDist K]
    {x : W} {U : Set W} (hU : IsOpen U) (hx : x ∈ U) :
    ∃ B : Set W, IsCompact B ∧ IsOpen B ∧ x ∈ B ∧ B ⊆ U := by
  let e : W ≃L[K] (Fin (finrank K W) → K) := (Module.finBasis K W).equivFun.toContinuousLinearEquiv
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 (e.toHomeomorph.isOpen_image.2 hU) (e x) ⟨x, hx, rfl⟩
  have hcl : Metric.closedBall (e x) (r / 2) ⊆ e '' U :=
    (Metric.closedBall_subset_ball (half_lt_self hr)).trans hsub
  refine ⟨e ⁻¹' Metric.closedBall (e x) (r / 2),
    e.toHomeomorph.isCompact_preimage.2 (isCompact_closedBall _ _),
    (IsUltrametricDist.isOpen_closedBall (e x) (by positivity)).preimage e.continuous,
    Metric.mem_closedBall_self (by positivity), fun _ hy ↦ ?_⟩
  obtain ⟨z, hzU, hz⟩ := hcl hy
  rwa [← e.injective hz]

end Helpers

/-! ### Integrability and additivity -/

section Linearity

variable {F K V₁ V₂ E : Type*} [NontriviallyNormedField F] [CompleteSpace F]
  [NontriviallyNormedField K] [CompleteSpace K] [NormedAlgebra F K] [FiniteDimensional F K]
  [NormedAddCommGroup V₁] [NormedSpace K V₁] [FiniteDimensional K V₁]
  [NormedAddCommGroup V₂] [NormedSpace K V₂] [FiniteDimensional K V₂]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {σ : K →+* K} {ε : ℤˣ} (H₁ : SignedHermitianSpace K V₁ σ ε) (H₂ : SignedHermitianSpace K V₂ σ ε)
  [TopologicalSpace H₂.form.isometryGroup] [MeasurableSpace H₂.form.isometryGroup]
  [BorelSpace H₂.form.isometryGroup] (μ : Measure H₂.form.isometryGroup)

omit [FiniteDimensional K V₁] [NormedSpace ℝ E] in
/-- For a continuous compactly supported function `f` on `Hom(W₂, W₁)` and a bijective `X`, the
fibre integrand `u ↦ f (X u)` is integrable on `U(W₂)`. -/
theorem integrable_comp_isometryGroup
    (hσ : ∀ c : F, σ (algebraMap F K c) = algebraMap F K c)
    (ht : Topology.IsInducing
      (fun u : H₂.form.isometryGroup ↦
        LinearMap.toContinuousLinearMap (u : V₂ ≃ₗ[K] V₂).toLinearMap))
    [IsFiniteMeasureOnCompacts μ] {f : (V₂ →L[K] V₁) → E}
    (hf : Continuous f) (hfc : HasCompactSupport f)
    {X : V₂ →L[K] V₁} (hX : Function.Bijective X) :
    Integrable
      (fun u : H₂.form.isometryGroup ↦
        f (X.comp (LinearMap.toContinuousLinearMap (u : V₂ ≃ₗ[K] V₂).toLinearMap))) μ := by
  have hemb := isClosedEmbedding_comp_isometryGroup H₂ hσ ht hX
  have hcs : HasCompactSupport (fun u : H₂.form.isometryGroup ↦
      f (X.comp (LinearMap.toContinuousLinearMap (u : V₂ ≃ₗ[K] V₂).toLinearMap))) :=
    (hemb.isCompact_preimage hfc).of_isClosed_subset isClosed_closure
      (closure_minimal (fun _ hu ↦ subset_closure hu) (isClosed_closure.preimage hemb.continuous))
  exact (hf.comp hemb.continuous).integrable_of_hasCompactSupport hcs

/-- The orbital pushforward is additive on continuous compactly supported functions. -/
theorem orbitalPushforward_add
    (hσ : ∀ c : F, σ (algebraMap F K c) = algebraMap F K c)
    (ht : Topology.IsInducing
      (fun u : H₂.form.isometryGroup ↦
        LinearMap.toContinuousLinearMap (u : V₂ ≃ₗ[K] V₂).toLinearMap))
    [IsFiniteMeasureOnCompacts μ] {f g : (V₂ →L[K] V₁) → E}
    (hf : Continuous f) (hfc : HasCompactSupport f)
    (hg : Continuous g) (hgc : HasCompactSupport g) :
    orbitalPushforward H₁ H₂ μ (f + g) =
      orbitalPushforward H₁ H₂ μ f + orbitalPushforward H₁ H₂ μ g := by
  ext y
  by_cases hy : y ∈ continuousLeftContraction H₁ H₂ '' {X | Function.Bijective X}
  · simp only [orbitalPushforward, dite_eq_left hy, Pi.add_apply]
    exact integral_add
      (integrable_comp_isometryGroup H₂ μ hσ ht hf hfc hy.choose_spec.1)
      (integrable_comp_isometryGroup H₂ μ hσ ht hg hgc hy.choose_spec.1)
  · simp [orbitalPushforward, hy]

/-- The orbital pushforward preserves subtraction of continuous compactly supported functions. -/
theorem orbitalPushforward_sub
    (hσ : ∀ c : F, σ (algebraMap F K c) = algebraMap F K c)
    (ht : Topology.IsInducing
      (fun u : H₂.form.isometryGroup ↦
        LinearMap.toContinuousLinearMap (u : V₂ ≃ₗ[K] V₂).toLinearMap))
    [IsFiniteMeasureOnCompacts μ] {f g : (V₂ →L[K] V₁) → E}
    (hf : Continuous f) (hfc : HasCompactSupport f)
    (hg : Continuous g) (hgc : HasCompactSupport g) :
    orbitalPushforward H₁ H₂ μ (f - g) =
      orbitalPushforward H₁ H₂ μ f - orbitalPushforward H₁ H₂ μ g := by
  rw [sub_eq_add_neg, orbitalPushforward_add H₁ H₂ μ hσ ht hf hfc hg.neg hgc.neg,
    orbitalPushforward_neg, sub_eq_add_neg]

/-- The orbital pushforward commutes with finite sums of continuous compactly supported
functions. -/
theorem orbitalPushforward_finsetSum {ι : Type*}
    (hσ : ∀ c : F, σ (algebraMap F K c) = algebraMap F K c)
    (ht : Topology.IsInducing
      (fun u : H₂.form.isometryGroup ↦
        LinearMap.toContinuousLinearMap (u : V₂ ≃ₗ[K] V₂).toLinearMap))
    [IsFiniteMeasureOnCompacts μ] (s : Finset ι) {f : ι → (V₂ →L[K] V₁) → E}
    (hf : ∀ i ∈ s, Continuous (f i)) (hfc : ∀ i ∈ s, HasCompactSupport (f i)) :
    orbitalPushforward H₁ H₂ μ (∑ i ∈ s, f i) =
      ∑ i ∈ s, orbitalPushforward H₁ H₂ μ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hcont_s : Continuous (∑ i ∈ s, f i) := by
      suffices ∀ (t : Finset ι), (∀ i ∈ t, Continuous (f i)) → Continuous (∑ i ∈ t, f i) from
        this s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      intro t
      induction t using Finset.induction_on with
      | empty =>
        intro _; rw [Finset.sum_empty]
        change Continuous (fun _ : V₂ →L[K] V₁ ↦ (0 : E)); exact continuous_const
      | insert b t hb iht =>
        intro ht; rw [Finset.sum_insert hb]
        exact (ht b (Finset.mem_insert_self b t)).add
          (iht fun i hi ↦ ht i (Finset.mem_insert_of_mem hi))
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      orbitalPushforward_add H₁ H₂ μ hσ ht (hf a (Finset.mem_insert_self a s))
        (hfc a (Finset.mem_insert_self a s)) hcont_s
        (HasCompactSupport.finset_sum fun i hi ↦ hfc i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfc i (Finset.mem_insert_of_mem hi))]

end Linearity

/-! ### Local constancy on the invertible locus -/

section LocalConstancy

variable {F K V₁ V₂ E : Type*} [NontriviallyNormedField F] [LocallyCompactSpace F]
  [NontriviallyNormedField K] [CompleteSpace K] [NormedAlgebra F K] [FiniteDimensional F K]
  [IsUltrametricDist K]
  [NormedAddCommGroup V₁] [NormedSpace K V₁] [NormedSpace F V₁] [IsScalarTower F K V₁]
  [FiniteDimensional K V₁]
  [NormedAddCommGroup V₂] [NormedSpace K V₂] [NormedSpace F V₂] [IsScalarTower F K V₂]
  [FiniteDimensional K V₂]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {σ : K →+* K} {ε : ℤˣ} (H₁ : SignedHermitianSpace K V₁ σ ε) (H₂ : SignedHermitianSpace K V₂ σ ε)

omit [LocallyCompactSpace F] [IsUltrametricDist K] [NormedSpace F V₁] [IsScalarTower F K V₁]
  [NormedSpace F V₂] [IsScalarTower F K V₂] [NormedSpace ℝ E] in
private theorem exists_open_eq_of_section [CompleteSpace F]
    (hσ : ∀ c : F, σ (algebraMap F K c) = algebraMap F K c)
    [TopologicalSpace H₂.form.isometryGroup]
    (ht : Topology.IsInducing
      (fun u : H₂.form.isometryGroup ↦
        LinearMap.toContinuousLinearMap (u : V₂ ≃ₗ[K] V₂).toLinearMap))
    {WH : Set (V₁ →L[K] V₁)} (hWHc : IsCompact WH)
    {s : (V₁ →L[K] V₁) → (V₂ →L[K] V₁)} (hs_cont : ContinuousOn s WH)
    (hWH_bij : ∀ y ∈ WH, Function.Bijective (s y))
    {y₀ : V₁ →L[K] V₁} (hy₀WH : y₀ ∈ WH)
    {g : (V₂ →L[K] V₁) → E} (hg_lc : IsLocallyConstant g) (hgc : HasCompactSupport g) :
    ∃ N : Set WH, IsOpen N ∧ ⟨y₀, hy₀WH⟩ ∈ N ∧
      ∀ y ∈ N, ∀ u : H₂.form.isometryGroup,
        g ((s y.val).comp (LinearMap.toContinuousLinearMap (u : V₂ ≃ₗ[K] V₂).toLinearMap)) =
          g ((s y₀).comp (LinearMap.toContinuousLinearMap (u : V₂ ≃ₗ[K] V₂).toLinearMap)) := by
  let toCLM (u : H₂.form.isometryGroup) : V₂ →L[K] V₂ :=
    LinearMap.toContinuousLinearMap (u : V₂ ≃ₗ[K] V₂).toLinearMap
  let φ : (V₁ →L[K] V₁) × (V₂ →L[K] V₁) → V₂ →L[K] V₂ := fun p ↦ (invCLM (s p.1)).comp p.2
  have hφ_comp : IsCompact (φ '' (WH ×ˢ tsupport g)) :=
    (hWHc.prod hgc).image_of_continuousOn
      ((continuousOn_invCLM_comp_of_bijective hs_cont hWH_bij hy₀WH).mono
        (prod_mono Subset.rfl (subset_univ _)))
  set C : Set H₂.form.isometryGroup := toCLM ⁻¹' (φ '' (WH ×ˢ tsupport g))
  have hCc : IsCompact C :=
    (isClosedEmbedding_isometryGroup_toCLM H₂ hσ ht).isCompact_preimage hφ_comp
  have hsupp : ∀ y ∈ WH, ∀ u : H₂.form.isometryGroup,
      g ((s y).comp (toCLM u)) ≠ 0 → u ∈ C := fun y hy u hgu ↦
    ⟨(y, (s y).comp (toCLM u)), ⟨hy, subset_closure hgu⟩,
      ContinuousLinearMap.ext fun v ↦ invCLM_comp_self (hWH_bij y hy) (toCLM u v)⟩
  let Ψ : WH × H₂.form.isometryGroup → E := fun p ↦ g ((s p.1.val).comp (toCLM p.2))
  have hΨ_lc : IsLocallyConstant Ψ := hg_lc.comp_continuous
    ((hs_cont.comp_continuous continuous_subtypeVal (fun p : WH ↦ p.property) |>.comp
      continuous_fst).clm_comp (ht.continuous.comp continuous_snd))
  have hev : ∀ u ∈ C, ∃ (N_u : Set WH) (O_u : Set H₂.form.isometryGroup),
      IsOpen N_u ∧ ⟨y₀, hy₀WH⟩ ∈ N_u ∧ IsOpen O_u ∧ u ∈ O_u ∧
        ∀ y ∈ N_u, ∀ v ∈ O_u, Ψ (y, v) = Ψ (⟨y₀, hy₀WH⟩, v) := fun u _ ↦ by
    obtain ⟨N_u, O_u, hNo, hOo, hNo_mem, hOo_mem, hsub⟩ :=
      isOpen_prod_iff.1 (hΨ_lc.isOpen_fiber (Ψ (⟨y₀, hy₀WH⟩, u))) ⟨y₀, hy₀WH⟩ u rfl
    exact ⟨N_u, O_u, hNo, hNo_mem, hOo, hOo_mem, fun y hy v hv ↦
      (hsub (mk_mem_prod hy hv)).trans (hsub (mk_mem_prod hNo_mem hv)).symm⟩
  choose N_u O_u hNo hNo_mem hOo hOo_mem hagree using hev
  obtain ⟨t, hcov⟩ := hCc.elim_finite_subcover (fun u : C ↦ O_u u.val u.property)
    (fun u ↦ hOo u.val u.property) fun u hu ↦ mem_iUnion.2 ⟨⟨u, hu⟩, hOo_mem u hu⟩
  refine ⟨⋂ u ∈ t, N_u u.val u.property, isOpen_biInter_finset fun u _ ↦ hNo u.val u.property,
    mem_iInter₂.2 fun u _ ↦ hNo_mem u.val u.property, fun y hy u ↦ ?_⟩
  by_cases huC : u ∈ C
  · obtain ⟨u₀, hu₀t, huO⟩ := mem_iUnion₂.1 (hcov huC)
    exact hagree u₀.val u₀.property y (mem_iInter₂.1 hy u₀ hu₀t) u huO
  · rw [by_contra fun h ↦ huC (hsupp y.val y.property u h),
      by_contra fun h ↦ huC (hsupp y₀ hy₀WH u h)]

/-- **Local constancy of the orbital pushforward.** Over a locally compact ultrametric field away
from characteristic `2`, for every locally constant compactly supported function `f` on
`Hom(W₂, W₁)` (including functions whose support meets the singular locus), the orbital pushforward
`r_! f` is locally constant on the invertible self-adjoint endomorphisms of `W₁`. -/
theorem isLocallyConstant_domRestrict_orbitalPushforward_inv
    (hσ : ∀ c : F, σ (algebraMap F K c) = algebraMap F K c) (h2 : (2 : K) ≠ 0)
    [TopologicalSpace H₂.form.isometryGroup] [MeasurableSpace H₂.form.isometryGroup]
    (ht : Topology.IsInducing
      (fun u : H₂.form.isometryGroup ↦
        LinearMap.toContinuousLinearMap (u : V₂ ≃ₗ[K] V₂).toLinearMap))
    [MeasurableMul H₂.form.isometryGroup]
    (μ : Measure H₂.form.isometryGroup) [μ.IsMulLeftInvariant]
    {f : (V₂ →L[K] V₁) → E} (hf : IsLocallyConstant f) (hfc : HasCompactSupport f) :
    IsLocallyConstant
      (({y : V₁ →L[K] V₁ |
          signedHermitianAdjoint H₁ (y : Module.End K V₁) = y ∧ IsUnit y}).domRestrict
        (orbitalPushforward H₁ H₂ μ f)) := by
  set T := {y : V₁ →L[K] V₁ | signedHermitianAdjoint H₁ (y : Module.End K V₁) = y ∧ IsUnit y}
  let Ω : Set (V₁ →L[K] V₁) := continuousLeftContraction H₁ H₂ '' {X | Function.Bijective X}
  have : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  have : ProperSpace K := FiniteDimensional.proper F K
  have : ProperSpace (V₁ →L[K] V₁) :=
    have : FiniteDimensional F (V₁ →L[K] V₁) := Module.Finite.trans K _
    FiniteDimensional.proper F _
  have : ProperSpace (V₂ →L[K] V₁) :=
    have : FiniteDimensional F (V₂ →L[K] V₁) := Module.Finite.trans K _
    FiniteDimensional.proper F _
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun y₀ ↦ ?_
  by_cases hy₀Ω : (y₀ : V₁ →L[K] V₁) ∈ Ω
  · obtain ⟨X₀, hX₀, hX₀y⟩ := hy₀Ω
    obtain ⟨B, hB, hX₀B, -, -, hgf_lc, hgfc, -⟩ :=
      exists_isClopen_indicator_cutoff H₁ H₂ hσ hX₀ hf hfc
    obtain ⟨V, hV, hy₀V, s, hsa, -, hs⟩ :=
      exists_analyticOnNhd_section_continuousLeftContraction H₁ H₂ hσ h2 X₀ hX₀
    rw [hX₀y] at hy₀V
    obtain ⟨W, hWc, hWo, hy₀W, hWsub⟩ :=
      exists_isCompact_isOpen_mem_subset (K := K) (hV.inter hB.isOpen) ⟨hy₀V, hX₀y ▸ hX₀B⟩
    set WH : Set (V₁ →L[K] V₁) := W ∩ {y | signedHermitianAdjoint H₁ (y : Module.End K V₁) = y}
    have hWH_bij : ∀ y ∈ WH, Function.Bijective (s y) := fun y hy ↦ (hs y (hWsub hy.1).1 hy.2).1
    have hWH_r : ∀ y ∈ WH, continuousLeftContraction H₁ H₂ (s y) = y := fun y hy ↦
      (hs y (hWsub hy.1).1 hy.2).2
    have hy₀WH : (y₀ : V₁ →L[K] V₁) ∈ WH := ⟨hy₀W, y₀.property.1⟩
    obtain ⟨N, hN_open, hN_mem, hN_eq⟩ := exists_open_eq_of_section H₂ hσ ht
      (hWc.inter_right (isClosed_selfAdjoint H₁ hσ))
      (hsa.continuousOn.mono fun y hy ↦ (hWsub hy.1).1) hWH_bij hy₀WH hgf_lc hgfc
    obtain ⟨U', hU'o, hU'eq⟩ := isOpen_induced_iff.1 hN_open
    refine Filter.mem_of_superset (((hWo.inter hU'o).preimage continuous_subtypeVal).mem_nhds
      ⟨hy₀W, (Set.ext_iff.1 hU'eq ⟨y₀, hy₀WH⟩).2 hN_mem⟩) ?_
    rintro ⟨y', hy'T⟩ ⟨hy'W, hy'U'⟩
    have hy'WH : y' ∈ WH := ⟨hy'W, hy'T.1⟩
    change orbitalPushforward H₁ H₂ μ f y' = orbitalPushforward H₁ H₂ μ f y₀
    rw [orbitalPushforward_eq_of_eqOn H₁ H₂ μ (fun _ hX ↦ (indicator_of_mem hX f).symm)
          (hWsub hy'WH.1).2,
        orbitalPushforward_eq_of_eqOn H₁ H₂ μ (fun _ hX ↦ (indicator_of_mem hX f).symm)
          (hWsub hy₀W).2,
        orbitalPushforward_apply_of_eq H₁ H₂ μ (hWH_bij y' hy'WH) (hWH_r y' hy'WH),
        orbitalPushforward_apply_of_eq H₁ H₂ μ (hWH_bij y₀ hy₀WH) (hWH_r y₀ hy₀WH)]
    exact integral_congr_ae (.of_forall fun u ↦
      hN_eq ⟨y', hy'WH⟩ ((Set.ext_iff.1 hU'eq ⟨y', hy'WH⟩).1 hy'U') u)
  · refine Filter.mem_of_superset
      ((isClopen_image_continuousLeftContraction H₁ H₂ hσ h2).isClosed.isOpen_compl.mem_nhds hy₀Ω)
      fun y hy ↦ ?_
    change orbitalPushforward H₁ H₂ μ f y = orbitalPushforward H₁ H₂ μ f y₀
    rw [orbitalPushforward_apply_of_notMem H₁ H₂ μ hy,
      orbitalPushforward_apply_of_notMem H₁ H₂ μ hy₀Ω]

end LocalConstancy

end TauCeti.FriedbergJacquet
