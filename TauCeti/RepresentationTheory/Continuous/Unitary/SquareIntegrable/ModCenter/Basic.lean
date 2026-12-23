/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.QuotientGroup.LiftPeriodic
public import TauCeti.RepresentationTheory.Continuous.CharTwist
public import TauCeti.RepresentationTheory.Continuous.Unitary.SquareIntegrable
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.MeasureTheory.Group.QuotientGroup

/-!
# Square integrability modulo a central subgroup

Let `π` be a unitary representation of a group `G` and `Z` a subgroup of `G`, in practice closed and
central, which acts through a unitary character `ψ`: `π(z) v = ψ(z) v`. The matrix coefficients
`g ↦ ⟪π(g) v, w⟫` are not functions on `G ⧸ Z`, but their absolute values are, because
`|ψ(z)| = 1`. The representation is **square integrable modulo `Z`** for a measure `μ` on `G ⧸ Z`
when all these absolute values lie in `L²(G ⧸ Z, μ)`. For a real reductive group, with `Z` its
connected split centre, this is the condition defining the discrete series.

For `Z = 1` this is the square integrability of
`TauCeti/RepresentationTheory/Continuous/Unitary/SquareIntegrable.lean`
(`ContRepresentation.isSquareIntegrableMod_bot_iff`). The other extreme is a quotient of finite
measure, for instance a compact one: there every strongly continuous unitary representation is
square integrable (`ContRepresentation.IsUnitary.isSquareIntegrableMod`), and a nonzero
finite-dimensional representation is square integrable only in this case
(`ContRepresentation.IsUnitary.isSquareIntegrableMod_iff_isFiniteMeasure`).

Irreducible representations are treated in `ModCenter/Irreducible.lean`, and twists by characters
that are not unitary in `ModCenter/Essential.lean`.

## Main definitions

* `ContRepresentation.HasUnitaryCentralCharacter π Z`: `Z` acts through a unitary character.
* `ContRepresentation.HasUnitaryCentralCharacter.normCoeffMod`: the function on `G ⧸ Z` induced by
  `g ↦ |⟪π(g) v, w⟫|`.
* `ContRepresentation.IsSquareIntegrableMod π Z μ`: square integrability modulo `Z`.

## Main statements

* `ContRepresentation.IsSquareIntegrableMod.of_surjective`,
  `ContRepresentation.Equiv.isSquareIntegrableMod_iff`: invariance under surjective intertwining
  maps and under equivalence.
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

section CentralCharacter

variable {𝕜 G V W : Type*} [RCLike 𝕜] [Group G] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [NormedAddCommGroup W] [InnerProductSpace 𝕜 W]
  {π : ContRepresentation 𝕜 G V} {ρ : ContRepresentation 𝕜 G W} {Z : Subgroup G}

/-- The subgroup `Z` acts in `π` through a **unitary character**: `π(z) v = ψ(z) v` for a
homomorphism `ψ` from `Z` to the scalars of absolute value one. The subgroup is not required to be
central. -/
def HasUnitaryCentralCharacter (π : ContRepresentation 𝕜 G V) (Z : Subgroup G) : Prop :=
  ∃ ψ : Z →* unitary 𝕜, ∀ (z : Z) (v : V), π z v = (ψ z : 𝕜) • v

theorem hasUnitaryCentralCharacter_iff : π.HasUnitaryCentralCharacter Z ↔
    ∃ ψ : Z →* unitary 𝕜, ∀ (z : Z) (v : V), π z v = (ψ z : 𝕜) • v :=
  Iff.rfl

/-- If every element of `Z` acts by a scalar in a unitary representation, then `Z` acts through a
unitary character. -/
theorem IsUnitary.hasUnitaryCentralCharacter (hπ : π.IsUnitary)
    (h : ∀ z ∈ Z, ∃ c : 𝕜, ∀ v, π z v = c • v) : π.HasUnitaryCentralCharacter Z := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · exact ⟨1, fun z v ↦ Subsingleton.elim _ _⟩
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  choose c hc using fun z : Z ↦ h z z.property
  have huniq {a b : 𝕜} (hab : a • v₀ = b • v₀) : a = b := smul_left_injective 𝕜 hv₀ hab
  have hnorm (z : Z) : c z ∈ unitary 𝕜 := by
    have h1 : ‖c z‖ * ‖v₀‖ = 1 * ‖v₀‖ := by rw [← norm_smul, ← hc, hπ.norm_map, one_mul]
    rw [Unitary.mem_iff_star_mul_self, RCLike.star_def, RCLike.conj_mul,
      mul_right_cancel₀ (norm_ne_zero_iff.2 hv₀) h1]
    simp
  refine ⟨{ toFun := fun z ↦ ⟨c z, hnorm z⟩, map_one' := ?_, map_mul' := fun z z' ↦ ?_ }, hc⟩
  · exact Subtype.ext (huniq (by simp [← hc]))
  · refine Subtype.ext (huniq ?_)
    simp only [MulMemClass.mk_mul_mk]
    rw [← hc, Subgroup.coe_mul, map_mul, mul_apply_eq_comp, hc z', map_smul, hc z, smul_smul,
      mul_comm]

namespace HasUnitaryCentralCharacter

/-- The trivial subgroup acts through a unitary character. -/
protected theorem bot : π.HasUnitaryCentralCharacter ⊥ :=
  ⟨1, fun z v ↦ by simp [Subgroup.mem_bot.1 z.property]⟩

/-- A subgroup of a group acting through a unitary character does so too. -/
theorem mono (h : π.HasUnitaryCentralCharacter Z) {Z' : Subgroup G} (hZ : Z' ≤ Z) :
    π.HasUnitaryCentralCharacter Z' := by
  obtain ⟨ψ, hψ⟩ := h
  exact ⟨ψ.comp (Subgroup.inclusion hZ), fun z v ↦ hψ (Subgroup.inclusion hZ z) v⟩

/-- The central character passes to the target of a surjective intertwining map. -/
theorem of_surjective (h : π.HasUnitaryCentralCharacter Z) (T : ContIntertwiningMap π ρ)
    (hT : Function.Surjective T) : ρ.HasUnitaryCentralCharacter Z := by
  obtain ⟨ψ, hψ⟩ := h
  refine ⟨ψ, fun z w ↦ ?_⟩
  obtain ⟨v, rfl⟩ := hT w
  rw [← T.isIntertwining, hψ, map_smul]

/-- Twisting by a character with values of absolute value one multiplies the central character by
the restriction of that character. -/
theorem charTwist (h : π.HasUnitaryCentralCharacter Z) {χ : G →* 𝕜ˣ} (hχ : ∀ g, ‖(χ g : 𝕜)‖ = 1) :
    (charTwist χ π).HasUnitaryCentralCharacter Z := by
  obtain ⟨ψ, hψ⟩ := h
  have hmem (g : G) : (χ g : 𝕜) ∈ unitary 𝕜 := by
    rw [Unitary.mem_iff_star_mul_self, RCLike.star_def, RCLike.conj_mul, hχ]
    simp
  let χ' : Z →* unitary 𝕜 := (((Units.coeHom 𝕜).comp χ).codRestrict (unitary 𝕜) hmem).comp Z.subtype
  have hχ' (z : Z) : (χ' z : 𝕜) = χ z := rfl
  exact ⟨χ' * ψ, fun z v ↦ by
    rw [charTwist_apply_apply, hψ, smul_smul, mul_apply, Submonoid.coe_mul, hχ']⟩

/-- Products of two coefficients, one of them conjugated, are invariant under `Z`. -/
theorem inner_mul_inner_mul_right (h : π.HasUnitaryCentralCharacter Z) (a b v : V) (g : G) {z : G}
    (hz : z ∈ Z) : ⟪a, π (g * z) v⟫_𝕜 * ⟪π (g * z) v, b⟫_𝕜 = ⟪a, π g v⟫_𝕜 * ⟪π g v, b⟫_𝕜 := by
  obtain ⟨ψ, hψ⟩ := h
  have h1 : (starRingEnd 𝕜) (ψ ⟨z, hz⟩ : 𝕜) * (ψ ⟨z, hz⟩ : 𝕜) = 1 :=
    Unitary.star_mul_self_of_mem (ψ ⟨z, hz⟩).property
  rw [map_mul, mul_apply_eq_comp, hψ ⟨z, hz⟩, map_smul, inner_smul_left, inner_smul_right]
  linear_combination ⟪a, π g v⟫_𝕜 * ⟪π g v, b⟫_𝕜 * h1

/-- The absolute value of a coefficient is invariant under `Z`. -/
theorem norm_inner_mul_right (h : π.HasUnitaryCentralCharacter Z) (v w : V) (g : G) {z : G}
    (hz : z ∈ Z) : ‖⟪π (g * z) v, w⟫_𝕜‖ = ‖⟪π g v, w⟫_𝕜‖ := by
  have h1 := congrArg norm (h.inner_mul_inner_mul_right w w v g hz)
  rw [norm_mul, norm_mul, norm_inner_symm w, norm_inner_symm w, ← sq, ← sq] at h1
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1

/-- The function on `G ⧸ Z` induced by the absolute value `g ↦ |⟪π(g) v, w⟫|` of a matrix
coefficient, for a subgroup `Z` acting through a unitary character. -/
def normCoeffMod (h : π.HasUnitaryCentralCharacter Z) (v w : V) : G ⧸ Z → ℝ :=
  QuotientGroup.liftPeriodic Z (fun g ↦ ‖⟪π g v, w⟫_𝕜‖) fun g _ hz ↦ h.norm_inner_mul_right v w g hz

variable (h : π.HasUnitaryCentralCharacter Z)

@[simp]
theorem normCoeffMod_mk (v w : V) (g : G) : h.normCoeffMod v w (g : G ⧸ Z) = ‖⟪π g v, w⟫_𝕜‖ :=
  QuotientGroup.liftPeriodic_mk Z _ _ g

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
    (v w : V) : Continuous (h.normCoeffMod v w) := by
  refine (QuotientGroup.isQuotientMap_mk Z).continuous_iff.2 ?_
  simpa [Function.comp_def] using ((hπ v).inner continuous_const).norm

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

end HasUnitaryCentralCharacter

end CentralCharacter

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
    measurable_from_quotient.2 <| by
      simpa [Function.comp_def] using ((hπ v).inner continuous_const).norm.measurable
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
`G ⧸ Z` to have finite measure: the sum of the squares of the coefficients along an orthonormal
basis is constant. -/
theorem IsSquareIntegrableMod.isFiniteMeasure [FiniteDimensional 𝕜 V] [Nontrivial V]
    (h : π.IsSquareIntegrableMod Z μ) (hu : π.IsUnitary) : IsFiniteMeasure μ := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  let b := stdOrthonormalBasis 𝕜 V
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
when `G ⧸ Z` has finite measure. In particular a unitary character of a noncompact locally compact
group is not square integrable modulo the trivial subgroup. -/
theorem IsUnitary.isSquareIntegrableMod_iff_isFiniteMeasure [TopologicalSpace G]
    [OpensMeasurableSpace (G ⧸ Z)] [FiniteDimensional 𝕜 V] [Nontrivial V] (hu : π.IsUnitary)
    (hπ : ∀ v, Continuous fun g ↦ π g v) (h : π.HasUnitaryCentralCharacter Z) :
    π.IsSquareIntegrableMod Z μ ↔ IsFiniteMeasure μ :=
  ⟨fun h' ↦ h'.isFiniteMeasure hu, fun _ ↦ hu.isSquareIntegrableMod hπ h⟩

end SquareIntegrable

end ContRepresentation
