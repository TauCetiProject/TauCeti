/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Topology.VectorBundle.Hom
public import TauCeti.Topology.VectorBundle.FiberNorm
public import TauCeti.Topology.VectorBundle.Pullback
public import TauCeti.Topology.VectorBundle.Riemannian.Basic
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Topology.Algebra.Support
import TauCeti.Topology.FiberBundle.Trivialization
import TauCeti.Topology.VectorBundle.Smul
import TauCeti.Topology.VectorBundle.Trivialization

/-!
# Continuous Hermitian metrics on vector bundles

Mathlib's `IsContinuousRiemannianBundle` asks for real inner products on the fibres depending
continuously on the base point, so it does not apply to complex vector bundles with Hermitian
fibre metrics. This file records the continuity of a fibre metric over any `RCLike` field `𝕜`
through its norm: `TauCeti.ContinuousFiberNorm F E` asks that the fibre norm be continuous on
the total space. By polarization, the inner product of two continuous maps into the fibres of a
vector bundle over `𝕜` with such a norm is then continuous
(`ContinuousWithinAt.inner_bundle_of_continuousFiberNorm`), as it is for Mathlib's continuous
Riemannian bundles. A continuous Riemannian bundle has a continuous fibre norm, so the real case
is an instance of this class; so is every trivial bundle, whose fibre is any normed space, in
particular a complex inner product space. The class passes to pullback bundles, and to a new model
fibre whose total space maps continuously to the old one along the identity of points
(`Continuous.continuousFiberNorm`).

This is the continuity hypothesis under which the Gram–Schmidt process is continuous in
`TauCeti.Topology.VectorBundle.GramSchmidt`, and under which the orthonormal frame bundle over
`𝕜` is locally trivial; for `𝕜 = ℂ` the latter is the unitary frame bundle of a Hermitian
vector bundle.

## Main definitions

* `TauCeti.ContinuousFiberNorm F E`: the fibre norm is continuous on the total space.
* `TauCeti.bundleToDual F E 𝕜 b`: for a complete model fibre `F`, the Riesz isometric
  isomorphism `E_b ≃ E_b*`, `v ↦ ⟪v, ·⟫`.

## Main results

* `ContinuousWithinAt.norm_bundle_of_continuousFiberNorm`: the fibre norm of a continuous map
  into the fibres is continuous, with `ContinuousAt`, `ContinuousOn` and `Continuous` versions.
* `ContinuousWithinAt.normalize_bundle_of_continuousFiberNorm`: normalizing a continuous map into
  the fibres to unit length, `v ↦ ‖v‖⁻¹ • v`, keeps it continuous where it does not vanish, with
  `ContinuousAt`, `ContinuousOn` and `Continuous` versions. For instance a nowhere vanishing
  continuous vector field normalizes to a continuous field of unit vectors.
* `Bundle.Trivialization.continuousAt_inner_symm_of_continuousFiberNorm`,
  `Bundle.Trivialization.continuousWithinAt_inner_of_continuousFiberNorm`: at points of the base
  set of a linear trivialization, inner products of fixed model coordinates are continuous, and
  inner products of continuous maps into the fibres are continuous requiring only separately
  continuous addition on the model fibre.
* `ContinuousWithinAt.inner_bundle_of_continuousFiberNorm`: inner products of continuous maps into
  the fibres of a vector bundle are continuous, with `ContinuousAt`, `ContinuousOn` and
  `Continuous` versions.
* `Bundle.Trivialization.exists_norm_symm_le_and_norm_le_of_isCompact`: with a finite-dimensional
  model fibre, the fibre norms are uniformly comparable to the norm of the model fibre over each
  compact subset of the base set of a linear trivialization.
* `Bundle.Trivialization.exists_norm_continuousLinearMapAt_le_of_isCompact`: over a compact subset
  of the base set, coordinates are bounded by the fibre norm.
* `Bundle.Trivialization.norm_symmL_comp_continuousLinearMapAt_le`: the identification of two
  fibres with the same coordinates has operator norm at most `r` if it stretches norms by at most
  the factor `r`.
* `TauCeti.IsContinuousFiberNorm.eventually_norm_symmL_comp_continuousLinearMapAt_le`: for a
  continuous fibre norm, the identifications of the fibres over `x₀` and over a nearby point with
  the same coordinates have operator norm at most `r`, for any prescribed `r > 1`.
* `Bundle.Trivialization.exists_norm_mul_norm_continuousLinearMapAt_le`: over a linear
  trivialization, a continuous linear map of the coordinates, cut off by a continuous compactly
  supported function, is bounded by a constant times the fibre norm.
* `Bundle.Trivialization.exists_eventually_norm_le_mul_norm_symm`: the local version of the lower
  bound, near each point of the base set, with no compactness assumption.
* `TauCeti.ContinuousFiberNorm.isContinuousFiberNorm_norm`: for a finite-dimensional model fibre,
  continuity on the total space makes the fibre norms a continuous fibre norm in the sense of
  `TauCeti.IsContinuousFiberNorm`, which is uniform on the unit ball of the model fibre.
* `TauCeti.continuous_bundleToDual`: for a finite-dimensional model fibre and a continuous fibre
  norm, the fibrewise Riesz isomorphism is continuous from the total space of `E` to that of its
  dual bundle.
-/

public section

open Bundle Filter Set
open scoped Topology InnerProductSpace

variable {B : Type*} [TopologicalSpace B] {F : Type*} [NormedAddCommGroup F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]

namespace TauCeti

variable (F E) in
/-- The fibres of the bundle `E` with model fibre `F` carry norms that vary continuously: the
fibre norm is a continuous function on the total space. For fibres with inner products over an
`RCLike` field, this is continuity of the fibre metric. -/
class ContinuousFiberNorm : Prop where
  /-- The fibre norm is continuous on the total space. -/
  continuous_norm : Continuous fun z : TotalSpace F E ↦ ‖z.snd‖

/-- The fibre norm of a continuous Riemannian bundle is continuous. -/
instance [NormedSpace ℝ F] [∀ x, InnerProductSpace ℝ (E x)] [FiberBundle F E]
    [VectorBundle ℝ F E] [IsContinuousRiemannianBundle F E] : ContinuousFiberNorm F E :=
  ⟨continuous_norm_bundle F E⟩

/-- The fibre norm of a trivial bundle is the norm of the model fibre, which is continuous. -/
instance (B : Type*) [TopologicalSpace B] (F : Type*) [NormedAddCommGroup F] :
    ContinuousFiberNorm F (Trivial B F) :=
  ⟨continuous_norm.comp (continuous_snd.comp (Trivial.isInducing_toProd B F).continuous)⟩

/-- The fibre norm of a pullback bundle is the fibre norm of the original bundle composed with
the canonical lift of total spaces, which is continuous. -/
instance [ContinuousFiberNorm F E] {B' : Type*} [TopologicalSpace B'] (f : B' → B) :
    ContinuousFiberNorm F (f *ᵖ E) :=
  ⟨(ContinuousFiberNorm.continuous_norm (F := F) (E := E)).comp (Pullback.continuous_lift F E f)⟩

omit [TopologicalSpace B] [NormedAddCommGroup F] in
/-- The fibre norm stays continuous on the total space when the model fibre changes, for a
topology on the new total space for which the identity of points to the old one is continuous. -/
theorem _root_.Continuous.continuousFiberNorm [ContinuousFiberNorm F E] {F' : Type*}
    [TopologicalSpace (TotalSpace F' E)]
    (hc : Continuous fun p : TotalSpace F' E ↦ TotalSpace.mk' F p.proj p.snd) :
    ContinuousFiberNorm F' E :=
  ⟨(ContinuousFiberNorm.continuous_norm (F := F) (E := E)).comp hc⟩

end TauCeti

open TauCeti

section Norm

omit [TopologicalSpace B] [NormedAddCommGroup F]

variable [ContinuousFiberNorm F E] {X : Type*} [TopologicalSpace X] {b : X → B}
  {v : ∀ y, E (b y)} {s : Set X} {x : X}

/-- Given a map into the fibres of a bundle with a continuous fibre norm, continuous within `s`
at `x`, its fibre norm is continuous within `s` at `x`. -/
theorem ContinuousWithinAt.norm_bundle_of_continuousFiberNorm
    (hv : ContinuousWithinAt (fun y ↦ (v y : TotalSpace F E)) s x) :
    ContinuousWithinAt (fun y ↦ ‖v y‖) s x :=
  ContinuousFiberNorm.continuous_norm.continuousAt.comp_continuousWithinAt hv

/-- Given a map into the fibres of a bundle with a continuous fibre norm, continuous at `x`, its
fibre norm is continuous at `x`. -/
theorem ContinuousAt.norm_bundle_of_continuousFiberNorm
    (hv : ContinuousAt (fun y ↦ (v y : TotalSpace F E)) x) :
    ContinuousAt (fun y ↦ ‖v y‖) x :=
  ContinuousFiberNorm.continuous_norm.continuousAt.comp hv

/-- Given a map into the fibres of a bundle with a continuous fibre norm, continuous on `s`, its
fibre norm is continuous on `s`. -/
theorem ContinuousOn.norm_bundle_of_continuousFiberNorm
    (hv : ContinuousOn (fun y ↦ (v y : TotalSpace F E)) s) :
    ContinuousOn (fun y ↦ ‖v y‖) s :=
  ContinuousFiberNorm.continuous_norm.comp_continuousOn hv

/-- Given a continuous map into the fibres of a bundle with a continuous fibre norm, its fibre
norm is continuous. -/
theorem Continuous.norm_bundle_of_continuousFiberNorm
    (hv : Continuous fun y ↦ (v y : TotalSpace F E)) :
    Continuous fun y ↦ ‖v y‖ :=
  ContinuousFiberNorm.continuous_norm.comp hv

end Norm

section Normalize

variable [NormedSpace ℝ F] [∀ x, NormedSpace ℝ (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContinuousFiberNorm F E] {X : Type*} [TopologicalSpace X] {b : X → B} {v : ∀ y, E (b y)}
  {s : Set X} {x : X}

/-- Given a map into the fibres of a bundle with a continuous fibre norm, continuous within `s` at
`x` and nonzero at `x`, its normalization `y ↦ ‖v y‖⁻¹ • v y` to unit length is continuous within
`s` at `x`. -/
theorem ContinuousWithinAt.normalize_bundle_of_continuousFiberNorm
    (hv : ContinuousWithinAt (fun y ↦ (v y : TotalSpace F E)) s x) (hx : v x ≠ 0) :
    ContinuousWithinAt (fun y ↦ ((NormedSpace.normalize (v y) : E (b y)) : TotalSpace F E)) s x :=
  -- `NormedSpace.normalize w` is `‖w‖⁻¹ • w` by definition, a fibrewise rescaling of `v`.
  (VectorBundle.continuous_smul ℝ F E).continuousAt.comp_continuousWithinAt
    (f := fun y ↦ (‖v y‖⁻¹, (v y : TotalSpace F E)))
    ((hv.norm_bundle_of_continuousFiberNorm.inv₀ (norm_ne_zero_iff.2 hx)).prodMk hv)

/-- Given a map into the fibres of a bundle with a continuous fibre norm, continuous at `x` and
nonzero at `x`, its normalization `y ↦ ‖v y‖⁻¹ • v y` to unit length is continuous at `x`. -/
theorem ContinuousAt.normalize_bundle_of_continuousFiberNorm
    (hv : ContinuousAt (fun y ↦ (v y : TotalSpace F E)) x) (hx : v x ≠ 0) :
    ContinuousAt (fun y ↦ ((NormedSpace.normalize (v y) : E (b y)) : TotalSpace F E)) x := by
  rw [← continuousWithinAt_univ] at hv ⊢
  exact hv.normalize_bundle_of_continuousFiberNorm hx

/-- Given a map into the fibres of a bundle with a continuous fibre norm, continuous on `s` and
nonzero on `s`, its normalization `y ↦ ‖v y‖⁻¹ • v y` to unit length is continuous on `s`. -/
theorem ContinuousOn.normalize_bundle_of_continuousFiberNorm
    (hv : ContinuousOn (fun y ↦ (v y : TotalSpace F E)) s) (hs : ∀ y ∈ s, v y ≠ 0) :
    ContinuousOn (fun y ↦ ((NormedSpace.normalize (v y) : E (b y)) : TotalSpace F E)) s :=
  fun y hy ↦ (hv y hy).normalize_bundle_of_continuousFiberNorm (hs y hy)

/-- **Normalizing a nowhere vanishing section.** Given a continuous map into the fibres of a bundle
with a continuous fibre norm which vanishes nowhere, its normalization `y ↦ ‖v y‖⁻¹ • v y` is a
continuous map into the unit vectors of the fibres. -/
theorem Continuous.normalize_bundle_of_continuousFiberNorm
    (hv : Continuous fun y ↦ (v y : TotalSpace F E)) (h : ∀ y, v y ≠ 0) :
    Continuous fun y ↦ ((NormedSpace.normalize (v y) : E (b y)) : TotalSpace F E) :=
  continuous_iff_continuousAt.2 fun y ↦
    hv.continuousAt.normalize_bundle_of_continuousFiberNorm (h y)

end Normalize

section Compact

variable {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 F] [∀ x, NormedSpace 𝕜 (E x)] [FiberBundle F E]
  [ContinuousFiberNorm F E] [FiniteDimensional 𝕜 F]

namespace Bundle.Trivialization

variable (𝕜) in
include 𝕜 in
/-- **Comparison with the model fibre over compact sets.** Over a compact subset `K` of the base
set of a linear trivialization `e` of a vector bundle with finite-dimensional model fibre `F` and
continuous fibre norm, the fibre norms are uniformly comparable to the norm of `F`: there are
constants `C` and `C'` with `‖e.symm x v‖ ≤ C ‖v‖` and `‖v‖ ≤ C' ‖e.symm x v‖` for all `x ∈ K`
and `v : F`. On a noncompact part of the base set no such constants need exist. -/
theorem exists_norm_symm_le_and_norm_le_of_isCompact (e : Trivialization F (π F E))
    [e.IsLinear 𝕜] {K : Set B} (hK : IsCompact K) (hKe : K ⊆ e.baseSet) :
    ∃ C C' : NNReal, ∀ x ∈ K, ∀ v : F, ‖e.symm x v‖ ≤ C * ‖v‖ ∧ ‖v‖ ≤ C' * ‖e.symm x v‖ := by
  -- On `K × sphere 0 1`, the continuous function `(x, u) ↦ ‖e.symm x u‖` is bounded above, and
  -- below by its positive minimum; homogeneity in `u` extends both bounds to all of `F`.
  have := FiniteDimensional.proper_rclike 𝕜 F
  set S := K ×ˢ Metric.sphere (0 : F) 1
  have hS : IsCompact S := hK.prod (isCompact_sphere 0 1)
  have hφ : ContinuousOn (fun z : B × F ↦ ‖e.symm z.1 z.2‖) S :=
    (e.continuousOn_symm.norm_bundle_of_continuousFiberNorm).mono
      (Set.prod_mono hKe (Set.subset_univ _))
  -- Over the base set, `e.symm x` is the inverse of the linear equivalence
  -- `e.continuousLinearEquivAt 𝕜 x`.
  have hΦ (x : B) (hx : x ∈ K) : ⇑(e.continuousLinearEquivAt 𝕜 x (hKe hx)).symm = e.symm x :=
    e.continuousLinearEquivAt_symm_apply 𝕜 x (hKe hx)
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn hφ
  -- The minimum of `‖e.symm x u‖` on `S` is positive, as `e.symm x` is injective on the base set.
  obtain ⟨m, hm, hmS⟩ : ∃ m : ℝ, 0 < m ∧ ∀ z ∈ S, m ≤ ‖e.symm z.1 z.2‖ := by
    rcases S.eq_empty_or_nonempty with hSe | hSne
    · exact ⟨1, one_pos, by simp [hSe]⟩
    obtain ⟨z, hz, hmin⟩ := hS.exists_isMinOn hSne hφ
    refine ⟨‖e.symm z.1 z.2‖, ?_, fun w hw ↦ hmin hw⟩
    rw [← hΦ z.1 hz.1, norm_pos_iff, ne_eq, ContinuousLinearEquiv.map_eq_zero_iff]
    exact fun h ↦ by simpa [h] using hz.2
  refine ⟨Real.toNNReal C, Real.toNNReal m⁻¹, fun x hx v ↦ ?_⟩
  have hup (u : F) (hu : u ∈ Metric.sphere (0 : F) 1) : ‖e.symm x u‖ ≤ C := by
    simpa using hC (x, u) ⟨hx, hu⟩
  have hlow (u : F) (hu : u ∈ Metric.sphere (0 : F) 1) : m ≤ ‖e.symm x u‖ := hmS (x, u) ⟨hx, hu⟩
  rw [← hΦ x hx] at hup hlow ⊢
  set Φ := (e.continuousLinearEquivAt 𝕜 x (hKe hx)).symm
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  -- Writing `v = ‖v‖ • u` with `‖u‖ = 1`, linearity of `Φ` reduces both bounds to `u`.
  have hv' : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  set u : F := ((‖v‖⁻¹ : ℝ) : 𝕜) • v
  have hu : u ∈ Metric.sphere (0 : F) 1 := by simp [u, norm_smul, hv']
  have hnorm : ‖Φ v‖ = ‖v‖ * ‖Φ u‖ := by simp [u, norm_smul, hv']
  -- Prove both bounds with real constants, then enlarge them to their `toNNReal`.
  have h₁ : ‖Φ v‖ ≤ C * ‖v‖ := by rw [hnorm, mul_comm]; gcongr; exact hup u hu
  have h₂ : ‖v‖ ≤ m⁻¹ * ‖Φ v‖ :=
    calc ‖v‖ = m⁻¹ * (‖v‖ * m) := by field_simp
      _ ≤ m⁻¹ * ‖Φ v‖ := by rw [hnorm]; gcongr; exact hlow u hu
  exact ⟨h₁.trans (by gcongr; exact C.le_coe_toNNReal),
    h₂.trans (by gcongr; exact m⁻¹.le_coe_toNNReal)⟩

/-- **Coordinates are bounded by the fibre norm over compact sets.** Over a compact subset of the
base set of a linear trivialization `e`, the norm of the coordinates of a vector is at most a fixed
multiple of its fibre norm. -/
theorem exists_norm_continuousLinearMapAt_le_of_isCompact (e : Trivialization F (π F E))
    [e.IsLinear 𝕜] {K : Set B} (hK : IsCompact K) (hKe : K ⊆ e.baseSet) :
    ∃ C : NNReal, ∀ x ∈ K, ∀ v : E x, ‖e.continuousLinearMapAt 𝕜 x v‖ ≤ C * ‖v‖ := by
  obtain ⟨_, C, hC⟩ := e.exists_norm_symm_le_and_norm_le_of_isCompact 𝕜 hK hKe
  refine ⟨C, fun x hx v ↦ ?_⟩
  have h := (hC x hx (e.continuousLinearMapAt 𝕜 x v)).2
  rwa [← e.symmL_apply (R := 𝕜) (hKe hx), e.symmL_continuousLinearMapAt (hKe hx)] at h

/-- **Cut-off coordinates are bounded by the fibre norm.** Let `ρ` be a continuous compactly
supported function whose support lies in the base set of a linear trivialization `e` over any
`RCLike` field, and `ℓ` a continuous linear map on the model fibre. Then `|ρ x| ‖ℓ(eₓ v)‖` is
bounded by a constant times the fibre norm of `v`, uniformly in `x` and `v`. -/
theorem exists_norm_mul_norm_continuousLinearMapAt_le (e : Trivialization F (π F E))
    [e.IsLinear 𝕜] {ρ : B → ℝ} (hρ : Continuous ρ) (hρc : HasCompactSupport ρ)
    (hρe : tsupport ρ ⊆ e.baseSet) {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    (ℓ : F →L[𝕜] G) :
    ∃ D : NNReal, ∀ (x : B) (v : E x), ‖ρ x‖ * ‖ℓ (e.continuousLinearMapAt 𝕜 x v)‖ ≤ D * ‖v‖ := by
  obtain ⟨C', hC'⟩ := e.exists_norm_continuousLinearMapAt_le_of_isCompact (𝕜 := 𝕜) hρc hρe
  obtain ⟨A, hA⟩ := hρ.bounded_above_of_compact_support hρc
  refine ⟨A.toNNReal * ‖ℓ‖₊ * C', fun x v ↦ ?_⟩
  by_cases hx : x ∈ tsupport ρ
  · have h1 := hC' x hx v
    calc ‖ρ x‖ * ‖ℓ (e.continuousLinearMapAt 𝕜 x v)‖
        ≤ A.toNNReal * (‖ℓ‖ * ‖e.continuousLinearMapAt 𝕜 x v‖) :=
          mul_le_mul ((hA x).trans A.le_coe_toNNReal) (ℓ.le_opNorm _) (norm_nonneg _)
            (NNReal.coe_nonneg _)
      _ ≤ A.toNNReal * (‖ℓ‖ * (C' * ‖v‖)) := by gcongr
      _ = _ := by push_cast; ring
  · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero, zero_mul]
    positivity

variable (𝕜) in
/-- Near a point `x₀` of the base set of a linear trivialization `e` with finite-dimensional model
fibre, the fibre norm `‖e.symm x v‖` differs from `‖e.symm x₀ v‖` by at most `ε ‖v‖`, uniformly
in `v`: by compactness of the unit sphere of the model fibre and homogeneity in `v`. -/
private theorem eventually_abs_norm_symm_sub_le (e : Trivialization F (π F E)) [e.IsLinear 𝕜]
    {x₀ : B} (hx₀ : x₀ ∈ e.baseSet) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in 𝓝 x₀, ∀ v : F, |‖e.symm x v‖ - ‖e.symm x₀ v‖| ≤ ε * ‖v‖ := by
  have := FiniteDimensional.proper_rclike 𝕜 F
  -- The bound holds near `x₀` uniformly on the compact unit sphere.
  have hsphere : ∀ᶠ x in 𝓝 x₀, ∀ u ∈ Metric.sphere (0 : F) 1,
      |‖e.symm x u‖ - ‖e.symm x₀ u‖| < ε := by
    refine (isCompact_sphere (0 : F) 1).eventually_forall_of_forall_eventually fun u _ ↦ ?_
    have hφ : ContinuousAt (fun z : B × F ↦ ‖e.symm z.1 z.2‖) (x₀, u) :=
      e.continuousOn_symm.norm_bundle_of_continuousFiberNorm.continuousAt
        (prod_mem_nhds (e.open_baseSet.mem_nhds hx₀) univ_mem)
    have hφ₀ : ContinuousAt (fun z : B × F ↦ ‖e.symm x₀ z.2‖) (x₀, u) :=
      ContinuousAt.comp (x := (x₀, u)) (f := fun z : B × F ↦ (x₀, z.2)) hφ
        (continuousAt_const.prodMk continuousAt_snd)
    exact (hφ.sub hφ₀).abs.eventually (gt_mem_nhds (by simpa using hε))
  filter_upwards [hsphere, e.open_baseSet.mem_nhds hx₀] with x hx hxe v
  rcases eq_or_ne v 0 with rfl | hv
  · simp [← e.symmL_apply (R := 𝕜) hxe, ← e.symmL_apply (R := 𝕜) hx₀]
  -- Writing `v = ‖v‖ • u` with `‖u‖ = 1`, linearity of `e.symm` reduces the bound to `u`.
  have hv' : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  have h := (hx (((‖v‖⁻¹ : ℝ) : 𝕜) • v) (by simp [norm_smul, hv'])).le
  have hhom : |‖e.symm x (((‖v‖⁻¹ : ℝ) : 𝕜) • v)‖ - ‖e.symm x₀ (((‖v‖⁻¹ : ℝ) : 𝕜) • v)‖| =
      ‖v‖⁻¹ * |‖e.symm x v‖ - ‖e.symm x₀ v‖| := by
    simp [← e.symmL_apply (R := 𝕜) hxe, ← e.symmL_apply (R := 𝕜) hx₀, norm_smul, ← mul_sub,
      abs_mul]
  rw [hhom, inv_mul_le_iff₀ (norm_pos_iff.2 hv)] at h
  rwa [mul_comm]

variable (𝕜) in
/-- **Local lower bound of the fibre norms.** For a linear trivialization `e` of a vector bundle
with finite-dimensional model fibre `F` and continuous fibre norm, near each point `x₀` of the base
set the norm of `F` is bounded by a fixed multiple of the fibre norm: `‖v‖ ≤ C ‖e.symm x v‖` for
all `v : F` and all `x` near `x₀`. Compactness of the base is not needed, unlike for the comparison
`Bundle.Trivialization.exists_norm_symm_le_and_norm_le_of_isCompact` on a compact set. -/
theorem exists_eventually_norm_le_mul_norm_symm (e : Trivialization F (π F E)) [e.IsLinear 𝕜]
    {x₀ : B} (hx₀ : x₀ ∈ e.baseSet) :
    ∃ C : ℝ, ∀ᶠ x in 𝓝 x₀, ∀ v : F, ‖v‖ ≤ C * ‖e.symm x v‖ := by
  -- At `x₀` itself, the comparison on the compact set `{x₀}` gives `‖v‖ ≤ C' ‖e.symm x₀ v‖`;
  -- near `x₀`, the fibre norm moves by at most `‖v‖ / (2 (C' + 1))`.
  obtain ⟨_, C', hC'⟩ := e.exists_norm_symm_le_and_norm_le_of_isCompact 𝕜 isCompact_singleton
    (singleton_subset_iff.2 hx₀)
  have hC'₀ : (0 : ℝ) < C' + 1 := by positivity
  refine ⟨2 * ((C' : ℝ) + 1), ?_⟩
  filter_upwards [e.eventually_abs_norm_symm_sub_le 𝕜 hx₀ (inv_pos.2 (mul_pos two_pos hC'₀))]
    with x hx v
  have h := calc ‖v‖ ≤ C' * ‖e.symm x₀ v‖ := (hC' x₀ rfl v).2
    _ ≤ (C' + 1) * (‖e.symm x v‖ + (2 * ((C' : ℝ) + 1))⁻¹ * ‖v‖) := by
      gcongr
      · linarith
      · linarith [(abs_le.1 (hx v)).1]
    _ = (C' + 1) * ‖e.symm x v‖ + ‖v‖ / 2 := by field_simp
  linarith

end Bundle.Trivialization

end Compact

namespace Bundle.Trivialization

/-- The identification of the fibre over `b'` with the fibre over `b` with the same coordinates in a
linear trivialization `e` has operator norm at most `r`, if it does not increase norms by more than
the factor `r`. Outside the base set of `e` the identification is `0`. -/
theorem norm_symmL_comp_continuousLinearMapAt_le [NormedSpace ℝ F] [∀ x, NormedSpace ℝ (E x)]
    [FiberBundle F E] (e : Trivialization F (π F E)) [e.IsLinear ℝ] {b b' : B} {r : ℝ}
    (hr : 0 ≤ r) (h : ∀ v : F, ‖e.symmL ℝ b v‖ ≤ r * ‖e.symmL ℝ b' v‖) :
    ‖e.symmL ℝ b ∘L e.continuousLinearMapAt ℝ b'‖ ≤ r := by
  refine ContinuousLinearMap.opNorm_le_bound _ hr fun v ↦ ?_
  by_cases hb' : b' ∈ e.baseSet
  · have h := h (e.continuousLinearMapAt ℝ b' v)
    rwa [e.symmL_continuousLinearMapAt hb', ← ContinuousLinearMap.comp_apply] at h
  · simp [e.linearMapAt_def_of_notMem hb', mul_nonneg hr (norm_nonneg v)]

end Bundle.Trivialization

/-- Near a point `x₀` of the base set of a trivialization `e` of the atlas, the identifications of
the fibres over `x` and over `x₀` with the same coordinates in `e` have operator norm at most `r`,
in both directions, for any prescribed `r > 1`. -/
theorem TauCeti.IsContinuousFiberNorm.eventually_norm_symmL_comp_continuousLinearMapAt_le
    [NormedSpace ℝ F] [∀ x, NormedSpace ℝ (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
    (h : IsContinuousFiberNorm F E fun b ↦ normSeminorm ℝ (E b)) (e : Trivialization F (π F E))
    [MemTrivializationAtlas e] {x₀ : B} (hx₀ : x₀ ∈ e.baseSet) {r : ℝ} (hr : 1 < r) :
    ∀ᶠ x in 𝓝 x₀, x ∈ e.baseSet ∧ ‖e.symmL ℝ x ∘L e.continuousLinearMapAt ℝ x₀‖ ≤ r ∧
      ‖e.symmL ℝ x₀ ∘L e.continuousLinearMapAt ℝ x‖ ≤ r := by
  have hr0 : 0 ≤ r := zero_le_one.trans hr.le
  filter_upwards [e.open_baseSet.mem_nhds hx₀, h.eventually_le_mul_of_mem e hx₀ hr] with x hx hle
  exact ⟨hx, e.norm_symmL_comp_continuousLinearMapAt_le hr0 fun v ↦ (hle v).1,
    e.norm_symmL_comp_continuousLinearMapAt_le hr0 fun v ↦ (hle v).2⟩

section FiniteDimensional

variable [NormedSpace ℝ F] [∀ x, NormedSpace ℝ (E x)] [FiberBundle F E] [VectorBundle ℝ F E]

variable (F E) in
/-- With a finite-dimensional model fibre, fibre norms that are continuous on the total space form a
continuous fibre norm: by compactness of the unit sphere of the model fibre, they vary continuously
uniformly on its unit ball. -/
theorem TauCeti.ContinuousFiberNorm.isContinuousFiberNorm_norm [FiniteDimensional ℝ F]
    [ContinuousFiberNorm F E] : IsContinuousFiberNorm F E fun b ↦ normSeminorm ℝ (E b) where
  exists_bounds b := by
    set e := trivializationAt F E b
    have hb : b ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' b
    obtain ⟨C, C', h⟩ := e.exists_norm_symm_le_and_norm_le_of_isCompact ℝ isCompact_singleton
      (singleton_subset_iff.2 hb)
    refine ⟨(C' + 1 : ℝ)⁻¹, by positivity, C, fun v ↦ ?_⟩
    rw [coe_normSeminorm, e.symmL_apply hb, inv_mul_le_iff₀ (by positivity)]
    exact ⟨(h b rfl v).2.trans (by gcongr; exact le_add_of_nonneg_right zero_le_one), (h b rfl v).1⟩
  eventually_abs_sub_le b₀ ε hε := by
    have hb₀ := FiberBundle.mem_baseSet_trivializationAt' (F := F) (E := E) b₀
    filter_upwards [(trivializationAt F E b₀).eventually_abs_norm_symm_sub_le ℝ hb₀ hε,
      (trivializationAt F E b₀).open_baseSet.mem_nhds hb₀] with b hb hbe v
    simpa only [coe_normSeminorm, Trivialization.symmL_apply _ hbe,
      Trivialization.symmL_apply _ hb₀] using hb v

end FiniteDimensional

namespace Bundle.Trivialization

section Inner

variable {𝕜 : Type*} [RCLike 𝕜] {B : Type*} [TopologicalSpace B]
  {F : Type*} [TopologicalSpace F] [AddCommMonoid F] [Module 𝕜 F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace 𝕜 (E x)]
  [ContinuousFiberNorm F E]

/-- For fixed model coordinates `u, w : F`, the fibre inner product `⟪e.symm y u, e.symm y w⟫_𝕜`
is continuous at every point of the base set of a linear trivialization `e`. -/
theorem continuousAt_inner_symm_of_continuousFiberNorm
    (e : Trivialization F (π F E)) [e.IsLinear 𝕜] {x : B} (hx : x ∈ e.baseSet) (u w : F) :
    ContinuousAt (fun y ↦ ⟪e.symm y u, e.symm y w⟫_𝕜) x := by
  have hmem : ∀ᶠ y in 𝓝 x, y ∈ e.baseSet := e.open_baseSet.mem_nhds hx
  have hnorm (c : 𝕜) : ContinuousAt (fun y ↦ ((‖e.symm y u + c • e.symm y w‖ : ℝ) : 𝕜)) x := by
    have hlin (y : B) (hy : y ∈ e.baseSet) :
        e.symm y (u + c • w) = e.symm y u + c • e.symm y w := by
      simp only [← e.linearEquivAt_symm_apply (R := 𝕜) y hy, map_add, map_smul]
    have hmk : ContinuousAt (fun y ↦ TotalSpace.mk' F y (e.symm y u + c • e.symm y w)) x :=
      (e.continuousAt_totalSpaceMk_symm hx (u + c • w)).congr
        (hmem.mono fun y hy ↦ congrArg (TotalSpace.mk' F y) (hlin y hy))
    exact RCLike.continuous_ofReal.continuousAt.comp hmk.norm_bundle_of_continuousFiberNorm
  have h1 := hnorm 1; have h2 := hnorm (-1)
  have h3 := hnorm (-RCLike.I); have h4 := hnorm RCLike.I
  simp only [one_smul, neg_smul, ← sub_eq_add_neg] at h1 h2 h3 h4
  exact ((((h1.pow 2).sub (h2.pow 2)).add (((h3.pow 2).sub (h4.pow 2)).mul
    continuousAt_const)).div_const 4).congr
      (Eventually.of_forall fun y ↦ (inner_eq_sum_norm_sq_div_four _ _).symm)

variable [SeparatelyContinuousAdd F] {X : Type*} [TopologicalSpace X] {b : X → B}
  {v w : ∀ y, E (b y)} {s : Set X} {x : X}

/-- Given two maps into the same fibres of a bundle with a continuous fibre norm, both continuous
within `s` at `x` with `b x` in the base set of a linear trivialization `e`, their inner product is
continuous within `s` at `x`. Only separately continuous addition on the model fibre is needed. -/
theorem continuousWithinAt_inner_of_continuousFiberNorm
    (e : Trivialization F (π F E)) [e.IsLinear 𝕜] (he : b x ∈ e.baseSet)
    (hv : ContinuousWithinAt (fun y ↦ (v y : TotalSpace F E)) s x)
    (hw : ContinuousWithinAt (fun y ↦ (w y : TotalSpace F E)) s x) :
    ContinuousWithinAt (fun y ↦ ⟪v y, w y⟫_𝕜) s x := by
  -- Compare `v`, `w` with the constant-coordinate sections matching them at `x`: their inner
  -- product is continuous by polarization, and the error terms vanish by Cauchy–Schwarz.
  obtain ⟨hb, hv'⟩ := (e.tendsto_nhds_iff (e.mem_source.2 he)).1 hv
  have hw' := ((e.tendsto_nhds_iff (e.mem_source.2 he)).1 hw).2
  have hmem : ∀ᶠ y in 𝓝[s] x, b y ∈ e.baseSet := hb (e.open_baseSet.mem_nhds he)
  let u₀ : F := (e ⟨b x, v x⟩).2
  let w₀ : F := (e ⟨b x, w x⟩).2
  have hu₀ : ContinuousWithinAt (fun y ↦ TotalSpace.mk' F (b y) (e.symm (b y) u₀)) s x :=
    (e.continuousAt_totalSpaceMk_symm he u₀).comp_continuousWithinAt hb
  have hinner₀ : ContinuousWithinAt (fun y ↦ ⟪e.symm (b y) u₀, e.symm (b y) w₀⟫_𝕜) s x :=
    (e.continuousAt_inner_symm_of_continuousFiberNorm he u₀ w₀).comp_continuousWithinAt hb
  have hdiff {f : ∀ y, E (b y)} (hf' : ContinuousWithinAt (fun y ↦ (e ⟨b y, f y⟩).2) s x) :
      Tendsto (fun y ↦ ‖f y - e.symm (b y) (e ⟨b x, f x⟩).2‖) (𝓝[s] x) (𝓝 0) := by
    let a : F := (e ⟨b x, f x⟩).2
    have hform (y : X) (hy : b y ∈ e.baseSet) :
        (e ⟨b y, f y - e.symm (b y) a⟩).2 = (e ⟨b y, f y⟩).2 + (-1 : 𝕜) • a := by
      rw [sub_eq_add_neg, ← neg_one_smul 𝕜 (e.symm (b y) a)]
      simp only [(e.linear 𝕜 hy).map_add, e.snd_apply_mk_smul hy, e.apply_mk_symm hy]
    have hsub : ContinuousWithinAt (fun y ↦ TotalSpace.mk' F (b y) (f y - e.symm (b y) a)) s x :=
      (e.tendsto_nhds_iff (e.mem_source.2 he)).2 ⟨hb, (hf'.add_const ((-1 : 𝕜) • a))
        |>.congr_of_eventuallyEq (hmem.mono hform) (hform x he)⟩
    simpa [a, e.symm_apply_apply_mk he] using hsub.norm_bundle_of_continuousFiberNorm.tendsto
  have hdiff_tendsto : Tendsto (fun y ↦ ⟪v y, w y⟫_𝕜 - ⟪e.symm (b y) u₀, e.symm (b y) w₀⟫_𝕜)
      (𝓝[s] x) (𝓝 0) := by
    refine squeeze_zero_norm (fun y ↦ ?_) <| by
      simpa using ((hdiff hv').mul hw.norm_bundle_of_continuousFiberNorm.tendsto).add
        (hu₀.norm_bundle_of_continuousFiberNorm.tendsto.mul (hdiff hw'))
    have heq : ⟪v y, w y⟫_𝕜 - ⟪e.symm (b y) u₀, e.symm (b y) w₀⟫_𝕜 =
        ⟪v y - e.symm (b y) u₀, w y⟫_𝕜 + ⟪e.symm (b y) u₀, w y - e.symm (b y) w₀⟫_𝕜 := by
      rw [inner_sub_left, inner_sub_right]; ring
    rw [heq]
    exact (norm_add_le _ _).trans (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _))
  rw [ContinuousWithinAt]
  simpa [u₀, w₀, e.symm_apply_apply_mk he] using hdiff_tendsto.add hinner₀.tendsto

end Inner

end Bundle.Trivialization

variable {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 F] [∀ x, InnerProductSpace 𝕜 (E x)]
  [FiberBundle F E] [VectorBundle 𝕜 F E] [ContinuousFiberNorm F E]
  {X : Type*} [TopologicalSpace X] {b : X → B} {v w : ∀ y, E (b y)} {s : Set X} {x : X}

/-- Given two maps into the same fibres of a vector bundle with a continuous fibre norm, both
continuous within `s` at `x`, their inner product is continuous within `s` at `x`. -/
theorem ContinuousWithinAt.inner_bundle_of_continuousFiberNorm
    (hv : ContinuousWithinAt (fun y ↦ (v y : TotalSpace F E)) s x)
    (hw : ContinuousWithinAt (fun y ↦ (w y : TotalSpace F E)) s x) :
    ContinuousWithinAt (fun y ↦ ⟪v y, w y⟫_𝕜) s x :=
  (trivializationAt F E (b x)).continuousWithinAt_inner_of_continuousFiberNorm
    (FiberBundle.mem_baseSet_trivializationAt' (b x)) hv hw

/-- Given two maps into the same fibres of a vector bundle with a continuous fibre norm, both
continuous at `x`, their inner product is continuous at `x`. -/
theorem ContinuousAt.inner_bundle_of_continuousFiberNorm
    (hv : ContinuousAt (fun y ↦ (v y : TotalSpace F E)) x)
    (hw : ContinuousAt (fun y ↦ (w y : TotalSpace F E)) x) :
    ContinuousAt (fun y ↦ ⟪v y, w y⟫_𝕜) x := by
  simp only [← continuousWithinAt_univ] at hv hw ⊢
  exact hv.inner_bundle_of_continuousFiberNorm hw

/-- Given two maps into the same fibres of a vector bundle with a continuous fibre norm, both
continuous on `s`, their inner product is continuous on `s`. -/
theorem ContinuousOn.inner_bundle_of_continuousFiberNorm
    (hv : ContinuousOn (fun y ↦ (v y : TotalSpace F E)) s)
    (hw : ContinuousOn (fun y ↦ (w y : TotalSpace F E)) s) :
    ContinuousOn (fun y ↦ ⟪v y, w y⟫_𝕜) s :=
  fun y hy ↦ (hv y hy).inner_bundle_of_continuousFiberNorm (hw y hy)

/-- Given two continuous maps into the same fibres of a vector bundle with a continuous fibre
norm, their inner product is continuous. -/
theorem Continuous.inner_bundle_of_continuousFiberNorm
    (hv : Continuous fun y ↦ (v y : TotalSpace F E))
    (hw : Continuous fun y ↦ (w y : TotalSpace F E)) :
    Continuous fun y ↦ ⟪v y, w y⟫_𝕜 :=
  continuous_iff_continuousAt.2 fun _ ↦
    hv.continuousAt.inner_bundle_of_continuousFiberNorm hw.continuousAt

/-! ### The fibrewise Riesz isomorphism -/

namespace TauCeti

variable [CompleteSpace F]

variable (F E 𝕜) in
omit [ContinuousFiberNorm F E] in
/-- The fibrewise Riesz isomorphism `v ↦ ⟪v, ·⟫` of a bundle `E` of inner product spaces over `𝕜`
with complete model fibre `F`, a conjugate-linear isometric isomorphism `E_b ≃ E_b*`. -/
noncomputable def bundleToDual (b : B) : E b ≃ₗᵢ⋆[𝕜] StrongDual 𝕜 (E b) :=
  haveI := VectorBundle.completeSpace (R := 𝕜) F E b
  InnerProductSpace.toDual 𝕜 (E b)

omit [ContinuousFiberNorm F E] in
@[simp] theorem bundleToDual_apply (b : B) (v w : E b) :
    bundleToDual F E 𝕜 b v w = ⟪v, w⟫_𝕜 :=
  haveI := VectorBundle.completeSpace (R := 𝕜) F E b
  InnerProductSpace.toDual_apply_apply

omit [ContinuousFiberNorm F E] in
@[simp] theorem bundleToDual_symm_apply (b : B) (φ : StrongDual 𝕜 (E b)) (w : E b) :
    ⟪(bundleToDual F E 𝕜 b).symm φ, w⟫_𝕜 = φ w :=
  haveI := VectorBundle.completeSpace (R := 𝕜) F E b
  InnerProductSpace.toDual_symm_apply

variable [FiniteDimensional 𝕜 F]

variable (𝕜) in
/-- **The Riesz isomorphism of a bundle with continuous fibre norm is continuous.** If the model
fibre `F` is finite-dimensional and the fibre norm is continuous on the total space, `v ↦ ⟪v, ·⟫`
is continuous from the total space of `E` to that of its dual. -/
theorem continuous_bundleToDual :
    Continuous fun v : TotalSpace F E ↦
      TotalSpace.mk' (StrongDual 𝕜 F) (E := fun b ↦ StrongDual 𝕜 (E b)) v.proj
        (bundleToDual F E 𝕜 v.proj v.snd) := by
  refine continuous_iff_continuousAt.mpr fun p ↦ ?_
  rw [continuousAt_hom_bundle]
  refine ⟨(FiberBundle.continuous_proj F E).continuousAt, continuousAt_clm_apply.mpr fun w ↦ ?_⟩
  let e := trivializationAt F E p.proj
  have hp : p.proj ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt F E p.proj
  have hs : ContinuousAt (fun q : TotalSpace F E ↦ TotalSpace.mk' F q.proj (e.symm q.proj w)) p :=
    (e.continuousOn_symm.continuousAt
      ((e.open_baseSet.prod isOpen_univ).mem_nhds ⟨hp, mem_univ w⟩)).comp
        ((FiberBundle.continuous_proj F E).continuousAt.prodMk continuousAt_const)
  have hi : ContinuousAt (fun q : TotalSpace F E ↦ ⟪q.snd, e.symm q.proj w⟫_𝕜) p :=
    ContinuousAt.inner_bundle_of_continuousFiberNorm (b := TotalSpace.proj)
      (v := fun q ↦ q.snd) continuousAt_id hs
  refine hi.congr_of_eventuallyEq ?_
  filter_upwards [(FiberBundle.continuous_proj F E).continuousAt.preimage_mem_nhds
    (e.open_baseSet.mem_nhds hp)] with q hq
  simp only [ContinuousLinearMap.inCoordinates, Trivial.eq_trivialization,
    Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_comp,
    ContinuousLinearMap.comp_apply, bundleToDual_apply]
  exact congrArg (⟪q.snd, ·⟫_𝕜) (e.symmL_apply hq w)

end TauCeti
