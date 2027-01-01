/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Topology.MetricSpace.Ultra.Basic
public import TauCeti.RepresentationTheory.FriedbergJacquet.LocalSection

/-!
# Invariant cutoffs to the invertible Hom maps

Let `F` be a complete nontrivially normed field and `K` a complete normed field with an
ultrametric norm, finite-dimensional over `F`, with an involution `σ` fixing `F`; for instance
`E/F` a quadratic extension of nonarchimedean local fields. Let `(W₁, h₁)` and `(W₂, h₂)` be
signed hermitian spaces over `K` of the same finite dimension, carrying norms. Test functions on
`Hom(W₂, W₁)` are compactly supported and locally constant, but the singular Hom maps are where
the contraction `r₁(X) = -X X^τ` stops being a torsor. This file cuts a test function off to the
invertible Hom maps without changing it near a given invertible orbit, which is how relative
orbital integrals and the pushforward along `r₁` reduce to functions supported on invertible
maps.

* **Saturated clopen neighbourhoods.** Every invertible endomorphism `y₀` of `W₁` has an open and
  closed neighbourhood `B`, cut out by the determinant, whose preimage `r₁⁻¹(B)` is open and closed
  in `Hom(W₂, W₁)`, consists of invertible maps and is stable under `U(W₁) × U(W₂)`
  (`TauCeti.FriedbergJacquet.exists_isClopen_preimage_continuousLeftContraction`). Being a
  preimage under `r₁`, it is a union of fibres of `r₁`, so cutting a function off to it does not
  change the integrals of the function over the fibres of `r₁` lying over `B`.
* **The cutoff.** For every invertible `X₀`, in particular every `X₀` whose off-diagonal block
  `δ(X₀)` has a separable characteristic polynomial
  (`TauCeti.FriedbergJacquet.bijective_of_separable_charpoly_offDiagonalBlock`), and every
  compactly supported locally constant `f`, such a preimage `U = r₁⁻¹(B)` with `r₁(X₀) ∈ B`
  contains the `U(W₁) × U(W₂)`-orbit of `X₀`, and the restriction of `f` to `U`, extended by zero,
  is again compactly supported and locally constant and has support inside the invertible maps
  (`TauCeti.FriedbergJacquet.exists_isClopen_indicator_cutoff`). It agrees with `f` on `U`.

The neighbourhood is `B = {y | ‖det y‖ = ‖det y₀‖}`: for an ultrametric norm this sphere is open
as well as closed, and it omits every `y` with `det y = 0`. Since `det r₁(X)` is invariant under
`U(W₁) × U(W₂)` (`TauCeti.FriedbergJacquet.det_leftContraction_homRepresentation`), so is
`r₁⁻¹(B)`. The ultrametric hypothesis is essential: over `ℝ` or `ℂ` the space of Hom maps is
connected, so its only nonempty clopen subset is the whole space, which contains the singular
maps.

For example, for the standard rank-one hermitian forms over an unramified quadratic extension
`E/F` of nonarchimedean local fields and `X₀ = 1`, `r₁(z) = -N(z)` and
`U = {z | |N(z)| = 1} = O_E^×`, so the cutoff of `f = 1_{O_E}` is `1_{O_E^×}`.

## References

* S. Leslie, *The endoscopic fundamental lemma for unitary Friedberg–Jacquet periods*,
  Ann. of Math. 201 (2025), 551–645, arXiv:1911.07907, §2.1 (the discussion before Lemma 2.5).
-/

public section

open Module

namespace TauCeti.FriedbergJacquet

variable {F K V₁ V₂ : Type*} [NontriviallyNormedField F] [CompleteSpace F]
  [NontriviallyNormedField K] [CompleteSpace K] [NormedAlgebra F K] [FiniteDimensional F K]
  [NormedAddCommGroup V₁] [NormedSpace K V₁] [NormedAddCommGroup V₂] [NormedSpace K V₂]
  [FiniteDimensional K V₁] [FiniteDimensional K V₂]
  {σ : K →+* K} {ε : ℤˣ} (H₁ : SignedHermitianSpace K V₁ σ ε) (H₂ : SignedHermitianSpace K V₂ σ ε)

/-- **Saturated clopen neighbourhoods of invertible points.** Over an ultrametric field, every
invertible endomorphism `y₀` of `W₁` has an open and closed neighbourhood `B` whose preimage under
the contraction `r₁` is open and closed in `Hom(W₂, W₁)`, consists of invertible maps when `W₁`
and `W₂` have the same dimension, and is stable under the symmetric representation of
`U(W₁) × U(W₂)`. -/
theorem exists_isClopen_preimage_continuousLeftContraction
    (hσ : ∀ c : F, σ (algebraMap F K c) = algebraMap F K c) [IsUltrametricDist K]
    (h : finrank K V₁ = finrank K V₂) {y₀ : V₁ →L[K] V₁} (hy₀ : IsUnit y₀) :
    ∃ B : Set (V₁ →L[K] V₁), IsClopen B ∧ y₀ ∈ B ∧
      IsClopen (continuousLeftContraction H₁ H₂ ⁻¹' B) ∧
      (∀ X, continuousLeftContraction H₁ H₂ X ∈ B → Function.Bijective X) ∧
      ∀ (g : H₁.form.isometryGroup × H₂.form.isometryGroup) (X : V₂ →L[K] V₁),
        continuousLeftContraction H₁ H₂
            (LinearMap.toContinuousLinearMap (homRepresentation H₁ H₂ g X)) ∈ B ↔
          continuousLeftContraction H₁ H₂ X ∈ B := by
  have hc : ‖y₀.det‖ ≠ 0 := norm_ne_zero_iff.2
    (LinearMap.isUnit_det _ (hy₀.map ContinuousLinearMap.toLinearMapRingHom)).ne_zero
  have hB : IsClopen ((fun y : V₁ →L[K] V₁ ↦ y.det) ⁻¹' Metric.sphere 0 ‖y₀.det‖) :=
    (IsUltrametricDist.isClopen_sphere _ hc).preimage ContinuousLinearMap.continuous_det
  refine ⟨_, hB, mem_sphere_zero_iff_norm.2 rfl,
    hB.preimage (continuous_continuousLeftContraction H₁ H₂ hσ), fun X hX ↦ ?_, fun g X ↦ ?_⟩
  · -- `det r₁(X)` is nonzero, so `r₁(X)` is surjective
    have hu : IsUnit (leftContraction H₁ H₂ X) := (LinearMap.isUnit_iff_isUnit_det _).2 <|
      isUnit_iff_ne_zero.2 fun h0 ↦ hc (by simpa [ContinuousLinearMap.det, h0, eq_comm] using hX)
    simpa using bijective_of_surjective_leftContraction H₁ H₂ h
      ((Module.End.isUnit_iff _).1 hu).2
  · simp only [Set.mem_preimage, ContinuousLinearMap.det, coe_continuousLeftContraction,
      LinearMap.coe_toContinuousLinearMap, det_leftContraction_homRepresentation]

/-- **Invariant cutoff to the invertible Hom maps.** Over an ultrametric field, let `X₀` be an
invertible map between hermitian spaces and `f` a compactly supported locally constant function
on `Hom(W₂, W₁)`. There is an open and closed neighbourhood `B` of `r₁(X₀)` whose preimage
`U = r₁⁻¹(B)` is open and closed and stable under `U(W₁) × U(W₂)`, so that `U` contains the
orbit of `X₀` and is a union of fibres of `r₁`, such that the restriction `U.indicator f` of `f`
to `U`, which agrees with `f` on `U`, is again compactly supported and locally constant, with
support inside the invertible maps. -/
theorem exists_isClopen_indicator_cutoff
    (hσ : ∀ c : F, σ (algebraMap F K c) = algebraMap F K c) [IsUltrametricDist K]
    {X₀ : V₂ →L[K] V₁} (hX₀ : Function.Bijective X₀)
    {M : Type*} [Zero M] {f : (V₂ →L[K] V₁) → M} (hf : IsLocallyConstant f)
    (hfc : HasCompactSupport f) :
    ∃ B : Set (V₁ →L[K] V₁), IsClopen B ∧ continuousLeftContraction H₁ H₂ X₀ ∈ B ∧
      IsClopen (continuousLeftContraction H₁ H₂ ⁻¹' B) ∧
      (∀ (g : H₁.form.isometryGroup × H₂.form.isometryGroup) (X : V₂ →L[K] V₁),
        continuousLeftContraction H₁ H₂
            (LinearMap.toContinuousLinearMap (homRepresentation H₁ H₂ g X)) ∈ B ↔
          continuousLeftContraction H₁ H₂ X ∈ B) ∧
      IsLocallyConstant ((continuousLeftContraction H₁ H₂ ⁻¹' B).indicator f) ∧
      HasCompactSupport ((continuousLeftContraction H₁ H₂ ⁻¹' B).indicator f) ∧
      tsupport ((continuousLeftContraction H₁ H₂ ⁻¹' B).indicator f) ⊆
        {X | Function.Bijective X} := by
  have h : finrank K V₁ = finrank K V₂ :=
    (LinearEquiv.ofBijective (X₀ : V₂ →ₗ[K] V₁) hX₀).finrank_eq.symm
  obtain ⟨B, hB, hX₀B, hU, hbij, hinv⟩ := exists_isClopen_preimage_continuousLeftContraction H₁ H₂
    hσ h ((isUnit_continuousLeftContraction_iff H₁ H₂ h).2 hX₀)
  refine ⟨B, hB, hX₀B, hU, hinv, (LocallyConstant.indicator ⟨f, hf⟩ hU).isLocallyConstant,
    hfc.mono (by rw [Set.support_indicator]; exact Set.inter_subset_right),
    (closure_minimal Set.support_indicator_subset hU.isClosed).trans fun X hX ↦ hbij X hX⟩

end TauCeti.FriedbergJacquet
