/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.Unitary.SquareIntegrable.ModCenter.Basic
import Mathlib.Topology.Algebra.Group.Units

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
  constructor
  · rintro ⟨δ, hδ, -, hu, hs⟩
    exact ⟨_, (Units.continuous_map (RCLike.continuous_ofReal (K := 𝕜))).comp hδ, hu, hs⟩
  · rintro ⟨χ, hχ, hu, hs⟩
    let δ : G →* ℝˣ := (Units.map (normHom : 𝕜 →*₀ ℝ).toMonoidHom).comp χ
    let δ' : G →* 𝕜ˣ := (Units.map (algebraMap ℝ 𝕜 : ℝ →* 𝕜)).comp δ
    have hδ (g : G) : (δ g : ℝ) = ‖(χ g : 𝕜)‖ := by simp [δ]
    have hδ' (g : G) : (δ' g : 𝕜) = ((‖(χ g : 𝕜)‖ : ℝ) : 𝕜) := by simp [δ', δ]
    -- `|χ| ⊗ π` is the twist of `χ ⊗ π` by the unitary character `|χ| χ⁻¹`.
    have hnorm (g : G) : ‖((δ' * χ⁻¹) g : 𝕜)‖ = 1 := by
      simp [hδ']
    have htwist : charTwist δ' π = charTwist (δ' * χ⁻¹) (charTwist χ π) := by
      rw [← charTwist_charTwist, charTwist_inv_charTwist]
    refine ⟨δ, (Units.continuous_map continuous_norm).comp hχ, fun g ↦ ?_, ?_, ?_⟩
    · rw [hδ]
      exact norm_pos_iff.2 (χ g).ne_zero
    · exact htwist ▸ hu.charTwist hnorm
    · exact htwist ▸ hs.charTwist hnorm

/-- **Invariance under twists**: twisting by any continuous character preserves and reflects
essential square integrability modulo `Z`. -/
theorem isEssentiallySquareIntegrableMod_charTwist_iff {χ : G →* 𝕜ˣ} (hχ : Continuous χ) :
    (charTwist χ π).IsEssentiallySquareIntegrableMod Z μ ↔
      π.IsEssentiallySquareIntegrableMod Z μ := by
  simp only [isEssentiallySquareIntegrableMod_iff_exists_charTwist]
  constructor
  · rintro ⟨ψ, hψ, h⟩
    exact ⟨ψ * χ, hψ.mul hχ, by rwa [← charTwist_charTwist]⟩
  · rintro ⟨ψ, hψ, h⟩
    exact ⟨ψ * χ⁻¹, hψ.mul hχ.inv, by rwa [← charTwist_charTwist, charTwist_inv_charTwist]⟩

/-- For a unitary representation, essential square integrability modulo `Z` is square integrability
modulo `Z`. -/
theorem IsUnitary.isEssentiallySquareIntegrableMod_iff (hu : π.IsUnitary) :
    π.IsEssentiallySquareIntegrableMod Z μ ↔ π.IsSquareIntegrableMod Z μ := by
  rw [isEssentiallySquareIntegrableMod_iff_exists_charTwist]
  refine ⟨?_, fun h ↦ ⟨1, continuous_const, by simpa using ⟨hu, h⟩⟩⟩
  rintro ⟨χ, -, hχu, hs⟩
  rcases subsingleton_or_nontrivial V with hV | hV
  · convert hs using 1
    exact DFunLike.ext _ _ fun g ↦ Subsingleton.elim _ _
  · refine (isSquareIntegrableMod_charTwist_iff fun g ↦ ?_).1 hs
    simpa using norm_eq_of_isUnitary_charTwist (χ' := 1) hχu (by simpa using hu) g

/-- **Invariance under unitary equivalence**: essential square integrability modulo `Z` is invariant
under equivalences that preserve norms. -/
theorem Equiv.isEssentiallySquareIntegrableMod_iff (e : π.Equiv ρ) (he : ∀ v, ‖e v‖ = ‖v‖) :
    π.IsEssentiallySquareIntegrableMod Z μ ↔ ρ.IsEssentiallySquareIntegrableMod Z μ := by
  simp only [isEssentiallySquareIntegrableMod_iff_exists_charTwist]
  refine exists_congr fun χ ↦ and_congr_right fun _ ↦ and_congr ?_
    ((e.charTwist χ).isSquareIntegrableMod_iff_of_norm_map fun v ↦ by simpa using he v)
  rw [isUnitary_iff_norm_map, isUnitary_iff_norm_map]
  have hcomm (g : G) (v : V) : ρ g (e v) = e (π g v) :=
    (e.toContIntertwiningMap.isIntertwining g v).symm
  refine forall_congr' fun g ↦
    Iff.trans (forall_congr' fun v ↦ ?_) (EquivLike.surjective e).forall.symm
  rw [charTwist_apply_apply, charTwist_apply_apply, hcomm, ← map_smul e, he, he]

end ContRepresentation
