/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.OpenPos
public import TauCeti.RepresentationTheory.Continuous.Unitary.SquareIntegrable.ModCenter.Basic
import Mathlib.MeasureTheory.Group.LIntegral
import TauCeti.Analysis.Normed.Group.NormSqProduct
import TauCeti.MeasureTheory.Group.QuotientGroup
import TauCeti.RepresentationTheory.Continuous.Unitary.Schur.SquareIntegral
import TauCeti.Topology.Algebra.Group.Quotient.Periodic

/-!
# Irreducible representations that are square integrable modulo a central subgroup

Let `π` be a strongly continuous, topologically irreducible unitary representation of `G` on a
complex Hilbert space, and `Z` a central subgroup. By Schur's lemma `Z` acts through a unitary
character (`ContRepresentation.IsTopologicallyIrreducible.hasUnitaryCentralCharacter`). Let `μ` be a
measure on the group `G ⧸ Z` that is left invariant, invariant under inversion and positive on
nonempty open sets, such as a Haar measure when `G ⧸ Z` is unimodular.

If a single coefficient `⟪π(g) v₀, w₀⟫` with `v₀, w₀ ≠ 0` has its absolute value in `L²(G ⧸ Z, μ)`,
then there is `d > 0` with

`∫ |⟪π(g) v, w⟫|² dμ(gZ) = ‖v‖² ‖w‖² / d` for **all** `v` and `w`

(`ContRepresentation.IsTopologicallyIrreducible.exists_lintegral_normCoeffMod_sq_eq`). So square
integrability modulo `Z` can be tested on any one coefficient of nonzero vectors
(`ContRepresentation.IsTopologicallyIrreducible.isSquareIntegrableMod_iff_memLp`).

The proof applies Schur's lemma for invariant square integrals
(`ContRepresentation.IsTopologicallyIrreducible.exists_lintegral_enorm_inner_sq_eq_of_lt_top`) to
the vectors `π(g) v`, which are determined by `gZ` up to a scalar of absolute value one, first for
`v = v₀` and then, exchanging the two vectors by inversion on `G ⧸ Z`, for every `v`.

## Main statements

* `ContRepresentation.IsTopologicallyIrreducible.exists_lintegral_normCoeffMod_sq_eq_mul`: the
  integrals are `C ‖v‖² ‖w‖²` with `C ≥ 0`, for `μ` not necessarily positive on open sets.
* `ContRepresentation.IsTopologicallyIrreducible.exists_lintegral_normCoeffMod_sq_eq`: **Schur
  orthogonality modulo `Z`** for the squares of the coefficients.
* `ContRepresentation.IsTopologicallyIrreducible.isSquareIntegrableMod_iff_memLp`: independence of
  the nonzero coefficient.

## References

* A. W. Knapp, *Local Langlands correspondence: the Archimedean case*, Proc. Sympos. Pure Math. 55,
  Part 2 (1994), pp. 393–410, §§1–2, pp. 395–401.
-/

public section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace ContRepresentation

/-- For a unitary representation and a measure on `G ⧸ Z` invariant under inversion, the integral of
`|⟪π(g) v, w⟫|²` is symmetric in `v` and `w`. -/
theorem HasUnitaryCentralCharacter.lintegral_normCoeffMod_sq_comm {𝕜 G V : Type*} [RCLike 𝕜]
    [Group G] [MeasurableSpace G] [MeasurableInv G] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    {π : ContRepresentation 𝕜 G V} {Z : Subgroup G} [Z.Normal] {μ : Measure (G ⧸ Z)}
    [μ.IsInvInvariant] (h : π.HasUnitaryCentralCharacter Z) (hu : π.IsUnitary) (v w : V) :
    ∫⁻ x, ‖h.normCoeffMod v w x‖ₑ ^ 2 ∂μ = ∫⁻ x, ‖h.normCoeffMod w v x‖ₑ ^ 2 ∂μ := by
  rw [← lintegral_inv_eq_self (μ := μ) fun x ↦ ‖h.normCoeffMod v w x‖ₑ ^ 2]
  simp only [h.normCoeffMod_inv hu]

/-- For a unitary representation and a left-invariant measure on `G ⧸ Z`, the integral of
`|⟪π(g) v, w⟫|²` does not change when `w` is moved by the group. -/
theorem HasUnitaryCentralCharacter.lintegral_normCoeffMod_map_right_sq {𝕜 G V : Type*} [RCLike 𝕜]
    [Group G] [MeasurableSpace G] [MeasurableMul G] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    {π : ContRepresentation 𝕜 G V} {Z : Subgroup G} [Z.Normal] {μ : Measure (G ⧸ Z)}
    [μ.IsMulLeftInvariant] (h : π.HasUnitaryCentralCharacter Z) (hu : π.IsUnitary) (g : G)
    (v w : V) :
    ∫⁻ x, ‖h.normCoeffMod v (π g w) x‖ₑ ^ 2 ∂μ = ∫⁻ x, ‖h.normCoeffMod v w x‖ₑ ^ 2 ∂μ := by
  simp only [h.normCoeffMod_map_right hu]
  exact lintegral_mul_left_eq_self (fun x ↦ ‖h.normCoeffMod v w x‖ₑ ^ 2) _

namespace IsTopologicallyIrreducible

variable {G V : Type*} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  {π : ContRepresentation ℂ G V} {Z : Subgroup G}

variable [TopologicalSpace G] [MeasurableSpace G] [Z.Normal] [OpensMeasurableSpace (G ⧸ Z)]
  {μ : Measure (G ⧸ Z)} [μ.IsMulLeftInvariant]

/-- Let `π` be a strongly continuous, topologically irreducible unitary representation in which `Z`
acts through a unitary character, and `μ` a left-invariant measure on `G ⧸ Z`. If one coefficient
`⟪π(g) v, w₀⟫` of `v`, with `w₀ ≠ 0`, is square integrable modulo `Z`, then all are, and
`∫ |⟪π(g) v, w⟫|² dμ(gZ) = C ‖w‖²` with a constant `C ≥ 0`. -/
theorem exists_lintegral_normCoeffMod_sq_eq_right [MeasurableMul G]
    (hirr : π.IsTopologicallyIrreducible) (hu : π.IsUnitary)
    (hπ : ∀ v, Continuous fun g ↦ π g v) (h : π.HasUnitaryCentralCharacter Z) {v w₀ : V}
    (hw₀ : w₀ ≠ 0) (hfin : ∫⁻ x, ‖h.normCoeffMod v w₀ x‖ₑ ^ 2 ∂μ < ∞) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ w, ∫⁻ x, ‖h.normCoeffMod v w x‖ₑ ^ 2 ∂μ = ENNReal.ofReal (C * ‖w‖ ^ 2) := by
  -- `x ↦ π(x.out) v` is a choice of `π(g) v`, up to scalars of absolute value one, for each `gZ`.
  have hout (w : V) (x : G ⧸ Z) : ‖⟪π x.out v, w⟫_ℂ‖ₑ = ‖h.normCoeffMod v w x‖ₑ := by
    conv_rhs => rw [← QuotientGroup.out_eq' x, h.normCoeffMod_mk]
    rw [eNorm_norm]
  have hmeas (a b : V) :
      AEStronglyMeasurable (fun x : G ⧸ Z ↦ ⟪a, π x.out v⟫_ℂ * ⟪π x.out v, b⟫_ℂ) μ := by
    have hcont : Continuous fun g ↦ ⟪a, π g v⟫_ℂ * ⟪π g v, b⟫_ℂ :=
      (continuous_const.inner (hπ v)).mul ((hπ v).inner continuous_const)
    exact (QuotientGroup.continuous_apply_out hcont
      fun g _ hz ↦ h.inner_mul_inner_mul_right a b v g hz).aestronglyMeasurable
  have key := hirr.exists_lintegral_enorm_inner_sq_eq_of_lt_top hu hmeas
    (fun g a ↦ by simpa only [hout] using h.lintegral_normCoeffMod_map_right_sq hu g v a) hw₀
    (by simpa only [hout] using hfin)
  simpa only [hout] using key

variable [MeasurableMul G] [MeasurableInv G] [μ.IsInvInvariant]

/-- Let `π` be a strongly continuous, topologically irreducible unitary representation in which `Z`
acts through a unitary character, and `μ` a measure on `G ⧸ Z` that is left invariant and invariant
under inversion. If the absolute value of one coefficient `⟪π(g) v₀, w₀⟫`, with `v₀, w₀ ≠ 0`, is
square integrable for `μ`, then there is `C ≥ 0` with `∫ |⟪π(g) v, w⟫|² dμ(gZ) = C ‖v‖² ‖w‖²` for
all `v` and `w`. -/
theorem exists_lintegral_normCoeffMod_sq_eq_mul (hirr : π.IsTopologicallyIrreducible)
    (hu : π.IsUnitary) (hπ : ∀ v, Continuous fun g ↦ π g v) (h : π.HasUnitaryCentralCharacter Z)
    {v₀ w₀ : V} (hv₀ : v₀ ≠ 0) (hw₀ : w₀ ≠ 0) (hL : MemLp (h.normCoeffMod v₀ w₀) 2 μ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v w,
      ∫⁻ x, ‖h.normCoeffMod v w x‖ₑ ^ 2 ∂μ = ENNReal.ofReal (C * ‖v‖ ^ 2 * ‖w‖ ^ 2) := by
  obtain ⟨C, hC, hCw⟩ := hirr.exists_lintegral_normCoeffMod_sq_eq_right hu hπ h hw₀
    ((h.memLp_normCoeffMod_iff hπ v₀ w₀).1 hL)
  refine ⟨C / ‖v₀‖ ^ 2, by positivity, fun v ↦ ?_⟩
  -- Exchange the vectors: every `v` has a square integrable coefficient, the one with `v₀`.
  have hcomm := h.lintegral_normCoeffMod_sq_comm (μ := μ) hu v v₀
  obtain ⟨C', -, hCw'⟩ := hirr.exists_lintegral_normCoeffMod_sq_eq_right hu hπ h (v := v) hv₀
    (by rw [hcomm, hCw]; exact ENNReal.ofReal_lt_top)
  exact TauCeti.eq_ofReal_mul_norm_sq_mul_norm_sq
    (F := fun v w ↦ ∫⁻ x, ‖h.normCoeffMod v w x‖ₑ ^ 2 ∂μ) (norm_ne_zero_iff.2 hv₀) hcomm hCw hCw'

/-- **Schur orthogonality modulo a central subgroup.** Let `π` be a strongly continuous,
topologically irreducible unitary representation in which `Z` acts through a unitary character, and
`μ` a measure on `G ⧸ Z` that is left invariant, invariant under inversion and positive on nonempty
open sets. If the absolute value of one coefficient `⟪π(g) v₀, w₀⟫`, with `v₀, w₀ ≠ 0`, is square
integrable for `μ`, then there is `d > 0` with `∫ |⟪π(g) v, w⟫|² dμ(gZ) = ‖v‖² ‖w‖² / d` for all `v`
and `w`. -/
theorem exists_lintegral_normCoeffMod_sq_eq [μ.IsOpenPosMeasure]
    (hirr : π.IsTopologicallyIrreducible) (hu : π.IsUnitary)
    (hπ : ∀ v, Continuous fun g ↦ π g v) (h : π.HasUnitaryCentralCharacter Z)
    {v₀ w₀ : V} (hv₀ : v₀ ≠ 0) (hw₀ : w₀ ≠ 0) (hL : MemLp (h.normCoeffMod v₀ w₀) 2 μ) :
    ∃ d : ℝ, 0 < d ∧ ∀ v w,
      ∫⁻ x, ‖h.normCoeffMod v w x‖ₑ ^ 2 ∂μ = ENNReal.ofReal (‖v‖ ^ 2 * ‖w‖ ^ 2 / d) := by
  obtain ⟨C, hC, hall⟩ := hirr.exists_lintegral_normCoeffMod_sq_eq_mul hu hπ h hv₀ hw₀ hL
  -- The constant is positive because the coefficient of `v₀` with itself does not vanish at `1`.
  have hCpos : 0 < C := by
    refine hC.lt_of_ne' fun hC0 ↦ hv₀ ?_
    have h0 : ∫⁻ x, ‖h.normCoeffMod v₀ v₀ x‖ₑ ^ 2 ∂μ = 0 := by simp [hall, hC0]
    have hcont := h.continuous_normCoeffMod hπ v₀ v₀
    have hmeas : Measurable fun x ↦ ‖h.normCoeffMod v₀ v₀ x‖ₑ ^ 2 :=
      ((ENNReal.continuous_pow 2).comp hcont.eNorm).measurable
    rw [lintegral_eq_zero_iff hmeas] at h0
    have h1 : h.normCoeffMod v₀ v₀ = 0 := by
      refine (hcont.ae_eq_iff_eq μ continuous_zero).1 (h0.mono fun x hx ↦ ?_)
      simpa using hx
    simpa using (h.normCoeffMod_mk v₀ v₀ 1).symm.trans (congrFun h1 _)
  exact ⟨C⁻¹, by positivity, fun v w ↦ by rw [hall, div_inv_eq_mul, mul_comm _ C, mul_assoc]⟩

/-- **Independence of the coefficient**: a strongly continuous, topologically irreducible unitary
representation in which `Z` acts through a unitary character is square integrable modulo `Z`, for a
measure on `G ⧸ Z` that is left invariant and invariant under inversion, exactly when the absolute
value of any one given coefficient of nonzero vectors is. -/
theorem isSquareIntegrableMod_iff_memLp (hirr : π.IsTopologicallyIrreducible)
    (hu : π.IsUnitary) (hπ : ∀ v, Continuous fun g ↦ π g v) (h : π.HasUnitaryCentralCharacter Z)
    {v₀ w₀ : V} (hv₀ : v₀ ≠ 0) (hw₀ : w₀ ≠ 0) :
    π.IsSquareIntegrableMod Z μ ↔ MemLp (h.normCoeffMod v₀ w₀) 2 μ := by
  refine ⟨fun h' ↦ h'.memLp v₀ w₀, fun hL ↦ ⟨h, fun v w ↦ ?_⟩⟩
  obtain ⟨C, -, hC⟩ := hirr.exists_lintegral_normCoeffMod_sq_eq_mul hu hπ h hv₀ hw₀ hL
  rw [h.memLp_normCoeffMod_iff hπ, hC]
  exact ENNReal.ofReal_lt_top

end IsTopologicallyIrreducible

end ContRepresentation
