/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.Unitary.SquareIntegrable.ModCenter.Basic

/-!
# Essentially square-integrable representations

A representation `π` of a topological group `G` is **essentially square integrable modulo a subgroup
`Z`** when some twist `δ ⊗ π` by a continuous character `δ` of `G` with positive real values is
unitary and square integrable modulo `Z`
(`ContRepresentation.IsEssentiallySquareIntegrableMod`). Being unitary refers to the given inner
product on the space of `π`.

The character `δ` is unique when the space is not zero
(`ContRepresentation.eq_of_isUnitary_charTwist`). Allowing all continuous characters instead of the
positive ones gives the same notion, because the positive part `|χ|` of a character `χ` differs from
it by a unitary character
(`ContRepresentation.isEssentiallySquareIntegrableMod_iff_exists_charTwist`). So the notion is
invariant under twists by arbitrary continuous characters
(`ContRepresentation.isEssentiallySquareIntegrableMod_charTwist_iff`). For unitary representations
it agrees with square integrability modulo `Z`
(`ContRepresentation.IsUnitary.isEssentiallySquareIntegrableMod_iff`).

## Main definitions

* `ContRepresentation.IsEssentiallySquareIntegrableMod π Z μ`.

## References

* A. W. Knapp, *Local Langlands correspondence: the Archimedean case*, Proc. Sympos. Pure Math. 55,
  Part 2 (1994), pp. 393–410, §§1–2, pp. 395–401.
-/

public section

open MeasureTheory

namespace ContRepresentation

variable {𝕜 G V W : Type*} [RCLike 𝕜] [Group G] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [NormedAddCommGroup W] [InnerProductSpace 𝕜 W]
  {π : ContRepresentation 𝕜 G V} {ρ : ContRepresentation 𝕜 G W} {Z : Subgroup G}

variable [TopologicalSpace G] [MeasurableSpace G] {μ : Measure (G ⧸ Z)}

/-- A representation is **essentially square integrable modulo `Z`** if its twist by some continuous
character of `G` with positive real values is unitary and square integrable modulo `Z`. -/
def IsEssentiallySquareIntegrableMod (π : ContRepresentation 𝕜 G V) (Z : Subgroup G)
    (μ : Measure (G ⧸ Z)) : Prop :=
  ∃ δ : G →* ℝˣ, Continuous δ ∧ (∀ g, 0 < (δ g : ℝ)) ∧
    (charTwist ((Units.map (algebraMap ℝ 𝕜 : ℝ →* 𝕜)).comp δ) π).IsUnitary ∧
    (charTwist ((Units.map (algebraMap ℝ 𝕜 : ℝ →* 𝕜)).comp δ) π).IsSquareIntegrableMod Z μ

theorem isEssentiallySquareIntegrableMod_iff : π.IsEssentiallySquareIntegrableMod Z μ ↔
    ∃ δ : G →* ℝˣ, Continuous δ ∧ (∀ g, 0 < (δ g : ℝ)) ∧
      (charTwist ((Units.map (algebraMap ℝ 𝕜 : ℝ →* 𝕜)).comp δ) π).IsUnitary ∧
      (charTwist ((Units.map (algebraMap ℝ 𝕜 : ℝ →* 𝕜)).comp δ) π).IsSquareIntegrableMod Z μ :=
  Iff.rfl

/-- A representation is essentially square integrable modulo `Z` exactly when its twist by some
continuous character, with values not necessarily positive or real, is unitary and square integrable
modulo `Z`. -/
theorem isEssentiallySquareIntegrableMod_iff_exists_charTwist :
    π.IsEssentiallySquareIntegrableMod Z μ ↔
      ∃ χ : G →* 𝕜ˣ, Continuous χ ∧ (charTwist χ π).IsUnitary ∧
        (charTwist χ π).IsSquareIntegrableMod Z μ := by
  exact exists_pos_charTwist_iff (fun σ ↦ σ.IsSquareIntegrableMod Z μ)
    fun h hσ ↦ hσ.charTwist h

/-- **Invariance under twists**: twisting by any continuous character preserves and reflects
essential square integrability modulo `Z`. -/
@[simp]
theorem isEssentiallySquareIntegrableMod_charTwist_iff {χ : G →* 𝕜ˣ} (hχ : Continuous χ) :
    (charTwist χ π).IsEssentiallySquareIntegrableMod Z μ ↔
      π.IsEssentiallySquareIntegrableMod Z μ := by
  simp only [isEssentiallySquareIntegrableMod_iff_exists_charTwist]
  exact π.exists_charTwist_charTwist_iff (fun σ ↦ σ.IsUnitary ∧ σ.IsSquareIntegrableMod Z μ) hχ

/-- For a unitary representation, essential square integrability modulo `Z` is square integrability
modulo `Z`. -/
theorem IsUnitary.isEssentiallySquareIntegrableMod_iff (hu : π.IsUnitary) :
    π.IsEssentiallySquareIntegrableMod Z μ ↔ π.IsSquareIntegrableMod Z μ := by
  constructor
  · rintro ⟨δ, -, hd, ht, hs⟩
    rwa [hu.charTwist_eq_self_of_pos hd ht] at hs
  · exact fun h ↦ ⟨1, continuous_const, fun g ↦ by simp, by simpa using ⟨hu, h⟩⟩

/-- **Invariance under unitary equivalence**: essential square integrability modulo `Z` is invariant
under equivalences that preserve norms. -/
theorem Equiv.isEssentiallySquareIntegrableMod_iff (e : π.Equiv ρ) (he : ∀ v, ‖e v‖ = ‖v‖) :
    π.IsEssentiallySquareIntegrableMod Z μ ↔ ρ.IsEssentiallySquareIntegrableMod Z μ := by
  simp only [isEssentiallySquareIntegrableMod_iff_exists_charTwist]
  refine exists_congr fun χ ↦ and_congr_right fun _ ↦ ?_
  let t := e.charTwist χ
  have ht (v : V) : ‖t v‖ = ‖v‖ := by simpa [t] using he v
  exact and_congr (t.isUnitary_iff_of_norm_map ht)
    (t.isSquareIntegrableMod_iff_of_norm_map ht)

end ContRepresentation
