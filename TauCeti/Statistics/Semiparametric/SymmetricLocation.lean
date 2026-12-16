/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.Experiments.Location
public import TauCeti.Statistics.Semiparametric.ScoreSpace
import TauCeti.MeasureTheory.Function.L2Space.MeasurePreserving

/-!
# The efficient score of the symmetric location model

Consider the observations `X = θ + e` on the line, where the error `e` has an unknown density `η`
that is symmetric about `0`. The score for the center of symmetry `θ` is the location score
`-(η' / η) (x - θ)`, an odd function of `x - θ`, while the perturbations of `η` within the symmetric
densities have scores that are even functions of `x - θ`. The reflection `x ↦ 2 θ - x` preserves
the law of `X`, so even and odd functions are orthogonal in `L²`. The efficient score for `θ` is
therefore the location score itself, and the efficient information is the Fisher information for
location `∫ η'² / η`: not knowing the shape of the symmetric density costs no information.

The orthogonality holds for every measure `P` and every transformation `T` that preserves `P`: if
the nuisance scores are invariant under `T` and the score `ℓ` changes sign under `T`, then `ℓ` is
its own efficient score.

## Main results

* `MeasureTheory.Measure.efficientScore_eq_self_of_measurePreserving`: a score that a
  measure-preserving map sends to its negative is its own efficient score relative to nuisance
  scores that are invariant under the map.
* `TauCeti.efficientScore_symmetricLocation`: in the symmetric location model the efficient score
  is the location score, and the efficient information is the Fisher information for location.

## References

* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, Example 25.27,
  p. 370.

The argument is adapted from B. Braams, `lean-CKSD` (<https://github.com/bjbraams/lean-CKSD>),
`CKSD/Asymptotics/Semiparametric.lean` (`measurePreserving_reflect_locationLaw`,
`efficientScore_locationScore_eq`).
-/

public section

open MeasureTheory MeasureTheory.Measure
open scoped RealInnerProductSpace

/-- If `T` preserves `P`, the score `ℓ` changes sign under `T`, and every nuisance score in `N` is
invariant under `T`, then `ℓ` is orthogonal to `N`, so it is its own efficient score. -/
theorem MeasureTheory.Measure.efficientScore_eq_self_of_measurePreserving {X : Type*}
    [MeasurableSpace X] {P : Measure X} {T : X → X} (hT : MeasurePreserving T P P)
    {N : Set (Lp ℝ 2 P)} {ℓ : Lp ℝ 2 P} (hN : ∀ u ∈ N, u ∘ T =ᵐ[P] u) (hℓ : ℓ ∘ T =ᵐ[P] -ℓ) :
    efficientScore P N ℓ = ℓ :=
  (efficientScore_eq_self_iff N ℓ).2 fun u hu ↦
    L2.inner_eq_zero_of_measurePreserving hT (hN u hu) hℓ

namespace TauCeti

/-- **Symmetric location** (van der Vaart, Example 25.27). Let `η` be an even probability density
on `ℝ` with an odd derivative `η'`, and let `ℓ` be the `L²` class of the location score
`x ↦ -(η' / η) (x - θ)` under the law with density `η (x - θ)`. For every set `N` of nuisance
scores that are even functions of `x - θ`, the efficient score of `ℓ` is `ℓ`, and the efficient
information is the Fisher information for location `∫ η'² / η`.

Only the symmetries are used: the statement does not assume that `η` has integral `1`, nor that
`η'` is its derivative. -/
theorem efficientScore_symmetricLocation {η η' : ℝ → ℝ} (hm : AEMeasurable η volume)
    (hη : 0 ≤ᵐ[volume] η) (hsymm : ∀ᵐ x, η (-x) = η x) (hodd : ∀ᵐ x, η' (-x) = -η' x) {θ : ℝ}
    {ℓ : Lp ℝ 2 (locationLaw η θ)}
    (hℓ : ℓ =ᵐ[locationLaw η θ] fun x ↦ -(η' (x - θ) / η (x - θ)))
    {N : Set (Lp ℝ 2 (locationLaw η θ))}
    (hN : ∀ u ∈ N, ∃ g : ℝ → ℝ, (∀ x, g (-x) = g x) ∧ u =ᵐ[locationLaw η θ] fun x ↦ g (x - θ))
    (ι : Type*) :
    efficientScore _ N ℓ = ℓ ∧
      efficientInformationMatrix _ N (fun _ : ι ↦ ℓ) =
        Matrix.of fun _ _ ↦ ∫ x, η' x ^ 2 / η x := by
  have hT := measurePreserving_sub_left_locationLaw hsymm θ
  have hθ (x : ℝ) : 2 * θ - x - θ = -(x - θ) := by ring
  -- The location score changes sign under the reflection `x ↦ 2 * θ - x`.
  have hℓT : ℓ ∘ (2 * θ - ·) =ᵐ[locationLaw η θ] -ℓ := by
    have hsub := (measurePreserving_sub_right volume θ).quasiMeasurePreserving
    filter_upwards [hT.quasiMeasurePreserving.ae_eq_comp hℓ, hℓ,
      (locationLaw_absolutelyContinuous η θ).ae_le (hsub.ae hsymm),
      (locationLaw_absolutelyContinuous η θ).ae_le (hsub.ae hodd)] with x h₁ h₂ h₃ h₄
    rw [h₁, Pi.neg_apply, h₂, Function.comp_apply, hθ, h₃, h₄, neg_div]
  -- The nuisance scores are invariant under it.
  have hNT (u) (hu : u ∈ N) : u ∘ (2 * θ - ·) =ᵐ[locationLaw η θ] u := by
    obtain ⟨g, hg, hug⟩ := hN u hu
    filter_upwards [hT.quasiMeasurePreserving.ae_eq_comp hug, hug] with x h₁ h₂
    rw [h₁, h₂, Function.comp_apply, hθ, hg]
  have heff := efficientScore_eq_self_of_measurePreserving hT hNT hℓT
  refine ⟨heff, Matrix.ext fun i j ↦ ?_⟩
  rw [efficientInformationMatrix_apply, heff, L2.inner_def, Matrix.of_apply,
    ← hm.integral_sq_locationScore hη η' θ]
  refine integral_congr_ae (hℓ.mono fun x hx ↦ ?_)
  simp only [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

end TauCeti
