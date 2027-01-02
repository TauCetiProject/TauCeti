/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.GroupTheory.QuotientGroup.LiftPeriodic
public import TauCeti.RepresentationTheory.Continuous.Unitary.CentralCharacter
public import TauCeti.RepresentationTheory.Continuous.Unitary.SquareIntegrable
import Mathlib.MeasureTheory.Group.LIntegral
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.MeasureTheory.Group.QuotientGroup
import TauCeti.Topology.Algebra.Group.Quotient.Periodic

/-!
# Square integrability modulo a central subgroup

Let `π` be a unitary representation of a group `G` and `Z` a subgroup of `G`, in practice closed and
central, which acts through a unitary character `ψ`: `π(z) v = ψ(z) v`
(`ContRepresentation.HasUnitaryCentralCharacter`). The matrix coefficients
`g ↦ ⟪π(g) v, w⟫` are not functions on `G ⧸ Z`, but their absolute values are, because
`|ψ(z)| = 1`. The representation is **square integrable modulo `Z`** for a measure `μ` on `G ⧸ Z`
when all these absolute values lie in `L²(G ⧸ Z, μ)`. For a real reductive group, with `Z` its
connected split centre, this is the condition defining the discrete series.

For `Z = 1` this is the square integrability of
`TauCeti/RepresentationTheory/Continuous/Unitary/SquareIntegrable.lean`
(`ContRepresentation.isSquareIntegrableMod_bot_iff`). The other extreme is a quotient of finite
measure, for instance a compact one: there every strongly continuous unitary representation in which
`Z` acts through a unitary character is square integrable
(`ContRepresentation.IsUnitary.isSquareIntegrableMod`), and a nonzero finite-dimensional unitary
representation is square integrable only in this case
(`ContRepresentation.IsUnitary.isSquareIntegrableMod_iff_isFiniteMeasure`).

Irreducible representations are treated in `ModCenter/Irreducible.lean`, and twists by characters
that are not unitary in `ModCenter/Essential.lean`.

## Main definitions

* `ContRepresentation.HasUnitaryCentralCharacter.normCoeffMod`: the function on `G ⧸ Z` induced by
  `g ↦ |⟪π(g) v, w⟫|`.
* `ContRepresentation.IsSquareIntegrableMod π Z μ`: square integrability modulo `Z`.

## Main statements

* `ContRepresentation.HasUnitaryCentralCharacter.tsum_eNorm_normCoeffMod_sq`: Parseval's identity
  for the functions `normCoeffMod`, integrated over `G ⧸ Z` in
  `ContRepresentation.HasUnitaryCentralCharacter.tsum_lintegral_normCoeffMod_sq`.
* `ContRepresentation.IsSquareIntegrableMod.of_surjective`,
  `ContRepresentation.Equiv.isSquareIntegrableMod_iff`: invariance under surjective intertwining
  maps and under equivalence.
* `ContRepresentation.Equiv.isSquareIntegrableMod_iff_of_norm_map`: invariance under equivalences
  that preserve norms, on spaces that need not be complete.
* `ContRepresentation.isSquareIntegrableMod_charTwist_iff`: invariance under unitary twists.
* `ContRepresentation.isSquareIntegrableMod_bot_iff`: the case `Z = 1`.

## References

* A. W. Knapp, *Local Langlands correspondence: the Archimedean case*, Proc. Sympos. Pure Math. 55,
  Part 2 (1994), pp. 393–410, §§1–2, pp. 395–401.
-/

public section

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace ContRepresentation

section Coefficients

variable {𝕜 G V W : Type*} [RCLike 𝕜] [Group G] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [NormedAddCommGroup W] [InnerProductSpace 𝕜 W]
  {π : ContRepresentation 𝕜 G V} {ρ : ContRepresentation 𝕜 G W} {Z : Subgroup G}

namespace HasUnitaryCentralCharacter

/-- The function on `G ⧸ Z` induced by the absolute value `g ↦ |⟪π(g) v, w⟫|` of a matrix
coefficient, for a subgroup `Z` acting through a unitary character. -/
def normCoeffMod (h : π.HasUnitaryCentralCharacter Z) (v w : V) : G ⧸ Z → ℝ :=
  QuotientGroup.liftPeriodic Z (fun g ↦ ‖⟪π g v, w⟫_𝕜‖) fun g _ hz ↦ h.norm_inner_mul_right v w g hz

variable (h : π.HasUnitaryCentralCharacter Z)

@[simp]
theorem normCoeffMod_mk (v w : V) (g : G) : h.normCoeffMod v w (g : G ⧸ Z) = ‖⟪π g v, w⟫_𝕜‖ :=
  QuotientGroup.liftPeriodic_mk Z _ _ g

@[simp]
theorem normCoeffMod_zero_left (w : V) : h.normCoeffMod 0 w = 0 := by
  ext x
  induction x using QuotientGroup.induction_on with
  | H g => simp

@[simp]
theorem normCoeffMod_zero_right (v : V) : h.normCoeffMod v 0 = 0 := by
  ext x
  induction x using QuotientGroup.induction_on with
  | H g => simp

theorem normCoeffMod_nonneg (v w : V) (x : G ⧸ Z) : 0 ≤ h.normCoeffMod v w x := by
  induction x using QuotientGroup.induction_on with
  | H g => simp

/-- For a unitary representation, `|⟪π(g) v, w⟫| ≤ ‖v‖ ‖w‖`. -/
theorem normCoeffMod_le (hπ : π.IsUnitary) (v w : V) (x : G ⧸ Z) :
    h.normCoeffMod v w x ≤ ‖v‖ * ‖w‖ := by
  induction x using QuotientGroup.induction_on with
  | H g => simpa using hπ.norm_inner_map_le g v w

/-- The absolute values of the coefficients of a strongly continuous representation are continuous
on `G ⧸ Z`. -/
theorem continuous_normCoeffMod [TopologicalSpace G] (hπ : ∀ v, Continuous fun g ↦ π g v)
    (v w : V) : Continuous (h.normCoeffMod v w) :=
  QuotientGroup.continuous_liftPeriodic ((hπ v).inner continuous_const).norm _

/-- The squares of the absolute values of the coefficients of a strongly continuous representation,
as functions to `ℝ≥0∞`, are continuous on `G ⧸ Z`. -/
theorem continuous_eNorm_normCoeffMod_sq [TopologicalSpace G]
    (hπ : ∀ v, Continuous fun g ↦ π g v) (v w : V) :
    Continuous fun x ↦ ‖h.normCoeffMod v w x‖ₑ ^ 2 :=
  (ENNReal.continuous_pow 2).comp (h.continuous_normCoeffMod hπ v w).eNorm

/-- **Parseval's identity** for the coefficients of a unitary representation: the sum of
`|⟪π(g) v, bᵢ⟫|²` over a Hilbert basis `b` is `‖v‖²`. -/
theorem tsum_eNorm_normCoeffMod_sq {ι : Type*} (hπ : π.IsUnitary) (b : HilbertBasis ι 𝕜 V) (v : V)
    (x : G ⧸ Z) : ∑' i, ‖h.normCoeffMod v (b i) x‖ₑ ^ 2 = ‖v‖ₑ ^ 2 := by
  induction x using QuotientGroup.induction_on with
  | H g =>
    simpa [← ofReal_norm, hπ.norm_map, norm_inner_symm] using b.tsum_eNorm_inner_sq (π g v)

/-- Exchanging the two vectors inverts the variable. -/
theorem normCoeffMod_inv [Z.Normal] (hπ : π.IsUnitary) (v w : V) (x : G ⧸ Z) :
    h.normCoeffMod v w x⁻¹ = h.normCoeffMod w v x := by
  induction x using QuotientGroup.induction_on with
  | H g =>
    rw [← QuotientGroup.mk_inv, normCoeffMod_mk, normCoeffMod_mk, hπ.inner_map_left, inv_inv,
      norm_inner_symm]

/-- Moving the second vector by `g` translates the variable by `g⁻¹`. -/
theorem normCoeffMod_map_right [Z.Normal] (hπ : π.IsUnitary) (g : G) (v w : V) (x : G ⧸ Z) :
    h.normCoeffMod v (π g w) x = h.normCoeffMod v w ((g⁻¹ : G) * x) := by
  induction x using QuotientGroup.induction_on with
  | H g' =>
    rw [← QuotientGroup.mk_mul, normCoeffMod_mk, normCoeffMod_mk, hπ.inner_map_right, map_mul,
      mul_apply_eq_comp]

/-- For a unitary representation and a measure on `G ⧸ Z` invariant under inversion, the integral of
`|⟪π(g) v, w⟫|²` is symmetric in `v` and `w`. -/
theorem lintegral_normCoeffMod_sq_comm [MeasurableSpace G] [MeasurableInv G] [Z.Normal]
    {μ : Measure (G ⧸ Z)} [μ.IsInvInvariant] (hu : π.IsUnitary) (v w : V) :
    ∫⁻ x, ‖h.normCoeffMod v w x‖ₑ ^ 2 ∂μ = ∫⁻ x, ‖h.normCoeffMod w v x‖ₑ ^ 2 ∂μ := by
  rw [← lintegral_inv_eq_self (μ := μ) fun x ↦ ‖h.normCoeffMod v w x‖ₑ ^ 2]
  simp only [h.normCoeffMod_inv hu]

/-- For a unitary representation and a left-invariant measure on `G ⧸ Z`, the integral of
`|⟪π(g) v, w⟫|²` does not change when `w` is moved by the group. -/
theorem lintegral_normCoeffMod_map_right_sq [MeasurableSpace G] [MeasurableMul G] [Z.Normal]
    {μ : Measure (G ⧸ Z)} [μ.IsMulLeftInvariant] (hu : π.IsUnitary) (g : G) (v w : V) :
    ∫⁻ x, ‖h.normCoeffMod v (π g w) x‖ₑ ^ 2 ∂μ = ∫⁻ x, ‖h.normCoeffMod v w x‖ₑ ^ 2 ∂μ := by
  simp only [h.normCoeffMod_map_right hu]
  exact lintegral_mul_left_eq_self (fun x ↦ ‖h.normCoeffMod v w x‖ₑ ^ 2) _

/-- For a strongly continuous representation and a measure on `G ⧸ Z` that is positive on nonempty
open sets, the integral of `|⟪π(g) v, v⟫|²` is positive if `v ≠ 0`, because the integrand is
continuous and does not vanish at `1`. -/
theorem lintegral_normCoeffMod_sq_self_pos [TopologicalSpace G] [MeasurableSpace G]
    [OpensMeasurableSpace (G ⧸ Z)] {μ : Measure (G ⧸ Z)} [μ.IsOpenPosMeasure]
    (hπ : ∀ v, Continuous fun g ↦ π g v) {v : V} (hv : v ≠ 0) :
    0 < ∫⁻ x, ‖h.normCoeffMod v v x‖ₑ ^ 2 ∂μ := by
  have hcont := h.continuous_eNorm_normCoeffMod_sq hπ v v
  exact (lintegral_pos_iff_support hcont.measurable).2 <| hcont.isOpen_support.measure_pos μ
    ⟨((1 : G) : G ⧸ Z), by rw [Function.mem_support, h.normCoeffMod_mk]; simpa using hv⟩

/-- For a strongly continuous unitary representation and a Hilbert basis `b`, the sum of the
integrals of `|⟪π(g) v, bᵢ⟫|²` is at most `μ(G ⧸ Z) ‖v‖²`. For a countable basis this is an
equality, see `ContRepresentation.HasUnitaryCentralCharacter.tsum_lintegral_normCoeffMod_sq`. -/
theorem tsum_lintegral_normCoeffMod_sq_le [TopologicalSpace G] [MeasurableSpace G]
    [OpensMeasurableSpace (G ⧸ Z)] {μ : Measure (G ⧸ Z)} {ι : Type*} (hu : π.IsUnitary)
    (hπ : ∀ v, Continuous fun g ↦ π g v) (b : HilbertBasis ι 𝕜 V) (v : V) :
    ∑' i, ∫⁻ x, ‖h.normCoeffMod v (b i) x‖ₑ ^ 2 ∂μ ≤ μ Set.univ * ‖v‖ₑ ^ 2 := by
  refine CompleteLattice.summable.tsum_le_of_sum_le fun s ↦ ?_
  rw [← lintegral_finsetSum _ fun i _ ↦
    (h.continuous_eNorm_normCoeffMod_sq hπ v (b i)).measurable, mul_comm, ← lintegral_const]
  exact lintegral_mono fun x ↦
    (sum_le_tsum s).trans_eq (h.tsum_eNorm_normCoeffMod_sq hu b v x)

/-- **Parseval's identity, integrated over `G ⧸ Z`**: for a strongly continuous unitary
representation and a countable Hilbert basis `b`, the sum of the integrals of `|⟪π(g) v, bᵢ⟫|²` is
`μ(G ⧸ Z) ‖v‖²`. -/
theorem tsum_lintegral_normCoeffMod_sq [TopologicalSpace G] [MeasurableSpace G]
    [OpensMeasurableSpace (G ⧸ Z)] {μ : Measure (G ⧸ Z)} {ι : Type*} [Countable ι]
    (hu : π.IsUnitary) (hπ : ∀ v, Continuous fun g ↦ π g v) (b : HilbertBasis ι 𝕜 V) (v : V) :
    ∑' i, ∫⁻ x, ‖h.normCoeffMod v (b i) x‖ₑ ^ 2 ∂μ = μ Set.univ * ‖v‖ₑ ^ 2 := by
  rw [← lintegral_tsum fun i ↦ (h.continuous_eNorm_normCoeffMod_sq hπ v (b i)).aemeasurable]
  simp only [h.tsum_eNorm_normCoeffMod_sq hu, lintegral_const, mul_comm]

/-- Twisting by a character with values of absolute value one does not change the absolute values
of the coefficients. -/
theorem normCoeffMod_charTwist {χ : G →* 𝕜ˣ} (hχ : ∀ g, ‖(χ g : 𝕜)‖ = 1)
    (h' : (ContRepresentation.charTwist χ π).HasUnitaryCentralCharacter Z) (v w : V) :
    h'.normCoeffMod v w = h.normCoeffMod v w := by
  ext x
  induction x using QuotientGroup.induction_on with
  | H g => simp [inner_smul_left, hχ]

/-- The coefficients of the target of an intertwining map `T` are those of the source with `T†`
applied to the second vector. -/
theorem normCoeffMod_apply_left [CompleteSpace V] [CompleteSpace W] (T : ContIntertwiningMap π ρ)
    (h' : ρ.HasUnitaryCentralCharacter Z) (v : V) (w : W) :
    h'.normCoeffMod (T v) w =
      h.normCoeffMod v (ContinuousLinearMap.adjoint T.toContinuousLinearMap w) := by
  ext x
  induction x using QuotientGroup.induction_on with
  | H g =>
    rw [normCoeffMod_mk, normCoeffMod_mk, ContinuousLinearMap.adjoint_inner_right,
      ContIntertwiningMap.toContinuousLinearMap_apply, T.isIntertwining]

/-- An intertwining map that preserves norms preserves the absolute values of the coefficients. -/
theorem normCoeffMod_map_map (T : ContIntertwiningMap π ρ) (hT : ∀ v, ‖T v‖ = ‖v‖)
    (h' : ρ.HasUnitaryCentralCharacter Z) (v w : V) :
    h'.normCoeffMod (T v) (T w) = h.normCoeffMod v w := by
  ext x
  induction x using QuotientGroup.induction_on with
  | H g =>
    rw [normCoeffMod_mk, normCoeffMod_mk, ← T.isIntertwining,
      (LinearMap.norm_map_iff_inner_map_map (𝕜 := 𝕜) T).1 hT]

end HasUnitaryCentralCharacter

end Coefficients

section SquareIntegrable

variable {𝕜 G V W : Type*} [RCLike 𝕜] [Group G] [MeasurableSpace G]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [NormedAddCommGroup W] [InnerProductSpace 𝕜 W]
  {π : ContRepresentation 𝕜 G V} {ρ : ContRepresentation 𝕜 G W} {Z : Subgroup G}
  {μ : Measure (G ⧸ Z)}

/-- A representation is **square integrable modulo `Z`** for the measure `μ` on `G ⧸ Z` if `Z` acts
through a unitary character and the absolute values of all matrix coefficients, which are functions
on `G ⧸ Z`, lie in `L²(G ⧸ Z, μ)`. The coefficients themselves need not be functions on `G ⧸ Z`.
Unitarity of `π` is not part of the definition. -/
structure IsSquareIntegrableMod (π : ContRepresentation 𝕜 G V) (Z : Subgroup G)
    (μ : Measure (G ⧸ Z)) : Prop where
  /-- The subgroup `Z` acts through a unitary character. -/
  hasUnitaryCentralCharacter : π.HasUnitaryCentralCharacter Z
  /-- The absolute values of the matrix coefficients are square integrable on `G ⧸ Z`. -/
  memLp (v w : V) : MemLp (hasUnitaryCentralCharacter.normCoeffMod v w) 2 μ

/-- When `Z` is known to act through a unitary character, square integrability modulo `Z` is a
condition on the absolute values of the coefficients only. -/
theorem HasUnitaryCentralCharacter.isSquareIntegrableMod_iff
    (h : π.HasUnitaryCentralCharacter Z) :
    π.IsSquareIntegrableMod Z μ ↔ ∀ v w, MemLp (h.normCoeffMod v w) 2 μ :=
  ⟨fun h' ↦ h'.memLp, fun h' ↦ ⟨h, h'⟩⟩

/-- For a strongly continuous representation, the absolute value of a coefficient is in `L²` exactly
when the integral of its square is finite. -/
theorem HasUnitaryCentralCharacter.memLp_normCoeffMod_iff [TopologicalSpace G]
    [OpensMeasurableSpace (G ⧸ Z)] (h : π.HasUnitaryCentralCharacter Z)
    (hπ : ∀ v, Continuous fun g ↦ π g v) (v w : V) :
    MemLp (h.normCoeffMod v w) 2 μ ↔ ∫⁻ x, ‖h.normCoeffMod v w x‖ₑ ^ 2 ∂μ < ∞ :=
  (h.continuous_normCoeffMod hπ v w).aestronglyMeasurable.memLp_two_iff_lintegral_enorm_sq_lt_top

/-- Square integrability modulo `Z` passes to the target of a surjective intertwining map. -/
theorem IsSquareIntegrableMod.of_surjective [CompleteSpace V] [CompleteSpace W]
    (h : π.IsSquareIntegrableMod Z μ) (T : ContIntertwiningMap π ρ)
    (hT : Function.Surjective T) : ρ.IsSquareIntegrableMod Z μ where
  hasUnitaryCentralCharacter := h.hasUnitaryCentralCharacter.of_surjective T hT
  memLp v w := by
    obtain ⟨v, rfl⟩ := hT v
    rw [h.hasUnitaryCentralCharacter.normCoeffMod_apply_left T]
    exact h.memLp _ _

/-- Square integrability modulo `Z` is invariant under equivalence of representations on Hilbert
spaces. The equivalence need not preserve the norms. -/
theorem Equiv.isSquareIntegrableMod_iff [CompleteSpace V] [CompleteSpace W] (e : π.Equiv ρ) :
    π.IsSquareIntegrableMod Z μ ↔ ρ.IsSquareIntegrableMod Z μ :=
  ⟨fun h ↦ h.of_surjective e.toContIntertwiningMap (EquivLike.surjective e),
    fun h ↦ h.of_surjective e.symm.toContIntertwiningMap (EquivLike.surjective e.symm)⟩

/-- Square integrability modulo `Z` is invariant under equivalences that preserve norms. The spaces
need not be complete. -/
theorem Equiv.isSquareIntegrableMod_iff_of_norm_map (e : π.Equiv ρ) (he : ∀ v, ‖e v‖ = ‖v‖) :
    π.IsSquareIntegrableMod Z μ ↔ ρ.IsSquareIntegrableMod Z μ := by
  have hsurj : Function.Surjective e.toContIntertwiningMap := EquivLike.surjective e
  constructor
  · refine fun h ↦ ⟨h.hasUnitaryCentralCharacter.of_surjective _ hsurj, fun v w ↦ ?_⟩
    obtain ⟨v, rfl⟩ := hsurj v
    obtain ⟨w, rfl⟩ := hsurj w
    rw [h.hasUnitaryCentralCharacter.normCoeffMod_map_map _ he]
    exact h.memLp v w
  · refine fun h ↦ ⟨h.hasUnitaryCentralCharacter.of_surjective e.symm.toContIntertwiningMap
      (EquivLike.surjective e.symm), fun v w ↦ ?_⟩
    rw [← HasUnitaryCentralCharacter.normCoeffMod_map_map _ e.toContIntertwiningMap he
      h.hasUnitaryCentralCharacter]
    exact h.memLp _ _

/-- A twist by a character with values of absolute value one preserves square integrability
modulo `Z`. -/
theorem IsSquareIntegrableMod.charTwist (h : π.IsSquareIntegrableMod Z μ) {χ : G →* 𝕜ˣ}
    (hχ : ∀ g, ‖(χ g : 𝕜)‖ = 1) : (charTwist χ π).IsSquareIntegrableMod Z μ where
  hasUnitaryCentralCharacter := h.hasUnitaryCentralCharacter.charTwist hχ
  memLp v w := by
    rw [h.hasUnitaryCentralCharacter.normCoeffMod_charTwist hχ]
    exact h.memLp v w

/-- **Invariance under unitary twists**: a twist by a character with values of absolute value one is
square integrable modulo `Z` exactly when the representation is. -/
theorem isSquareIntegrableMod_charTwist_iff {χ : G →* 𝕜ˣ} (hχ : ∀ g, ‖(χ g : 𝕜)‖ = 1) :
    (charTwist χ π).IsSquareIntegrableMod Z μ ↔ π.IsSquareIntegrableMod Z μ :=
  ⟨fun h ↦ by simpa using h.charTwist (χ := χ⁻¹) (by simp [hχ]), fun h ↦ h.charTwist hχ⟩

/-- **The case `Z = 1`.** A strongly continuous representation is square integrable modulo the
trivial subgroup, for the image on `G ⧸ 1` of a measure `ν` on `G`, exactly when all its vectors are
square integrable for `ν`. -/
theorem isSquareIntegrableMod_bot_iff [TopologicalSpace G] [OpensMeasurableSpace G]
    {ν : Measure G} (hπ : ∀ v, Continuous fun g ↦ π g v) :
    π.IsSquareIntegrableMod ⊥ (ν.map (QuotientGroup.mk : G → G ⧸ (⊥ : Subgroup G))) ↔
      π.squareIntegrableVectors ν = ⊤ := by
  have hbot : π.HasUnitaryCentralCharacter ⊥ := .bot
  have hmeas (v w : V) : Measurable (hbot.normCoeffMod v w) :=
    QuotientGroup.measurable_liftPeriodic _ _ ((hπ v).inner continuous_const).norm.measurable
  rw [hbot.isSquareIntegrableMod_iff, Submodule.eq_top_iff']
  refine forall_congr' fun v ↦ ?_
  rw [mem_squareIntegrableVectors]
  refine forall_congr' fun w ↦ ?_
  rw [memLp_map_measure_iff (hmeas v w).aestronglyMeasurable
    QuotientGroup.measurable_coe.aemeasurable]
  simpa [Function.comp_def] using
    memLp_norm_iff ((hπ v).inner (continuous_const (y := w))).aestronglyMeasurable

/-- If `G ⧸ Z` has finite measure, for instance if it is compact and `μ` is a Haar measure, then
every strongly continuous unitary representation in which `Z` acts through a unitary character is
square integrable modulo `Z`. -/
theorem IsUnitary.isSquareIntegrableMod [TopologicalSpace G] [OpensMeasurableSpace (G ⧸ Z)]
    [IsFiniteMeasure μ] (hu : π.IsUnitary) (hπ : ∀ v, Continuous fun g ↦ π g v)
    (h : π.HasUnitaryCentralCharacter Z) : π.IsSquareIntegrableMod Z μ :=
  ⟨h, fun v w ↦ .of_bound (h.continuous_normCoeffMod hπ v w).aestronglyMeasurable (‖v‖ * ‖w‖)
    (.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (h.normCoeffMod_nonneg v w x)]
      exact h.normCoeffMod_le hu v w x)⟩

/-- A nonzero finite-dimensional unitary representation that is square integrable modulo `Z` forces
`G ⧸ Z` to have finite measure. -/
theorem IsSquareIntegrableMod.isFiniteMeasure [FiniteDimensional 𝕜 V] [Nontrivial V]
    (h : π.IsSquareIntegrableMod Z μ) (hu : π.IsUnitary) : IsFiniteMeasure μ := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  let b := stdOrthonormalBasis 𝕜 V
  -- The sum of the squares of the coefficients along an orthonormal basis is constant.
  have hsum : (fun x ↦ ∑ i, h.hasUnitaryCentralCharacter.normCoeffMod v (b i) x ^ 2) =
      fun _ ↦ ‖v‖ ^ 2 := by
    ext x
    induction x using QuotientGroup.induction_on with
    | H g => simp [b.sum_sq_norm_inner_left, hu.norm_map]
  have hint : Integrable (fun _ : G ⧸ Z ↦ ‖v‖ ^ 2) μ := by
    rw [← hsum]
    exact integrable_finsetSum _ fun i _ ↦ (h.memLp v (b i)).integrable_sq
  exact (integrable_const_iff.1 hint).resolve_left (by simpa using hv)

/-- **Finite-dimensional representations**: a nonzero finite-dimensional strongly continuous unitary
representation in which `Z` acts through a unitary character is square integrable modulo `Z` exactly
when `G ⧸ Z` has finite measure. In particular a continuous unitary character of a noncompact
locally compact group is not square integrable modulo the trivial subgroup for a Haar measure. -/
theorem IsUnitary.isSquareIntegrableMod_iff_isFiniteMeasure [TopologicalSpace G]
    [OpensMeasurableSpace (G ⧸ Z)] [FiniteDimensional 𝕜 V] [Nontrivial V] (hu : π.IsUnitary)
    (hπ : ∀ v, Continuous fun g ↦ π g v) (h : π.HasUnitaryCentralCharacter Z) :
    π.IsSquareIntegrableMod Z μ ↔ IsFiniteMeasure μ :=
  ⟨fun h' ↦ h'.isFiniteMeasure hu, fun _ ↦ hu.isSquareIntegrableMod hπ h⟩

end SquareIntegrable

end ContRepresentation
