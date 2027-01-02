/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import TauCeti.RepresentationTheory.CentralCharacter.Unitary
public import TauCeti.RepresentationTheory.Smooth.Character
public import TauCeti.RepresentationTheory.Smooth.CompactMatrixCoefficients
import TauCeti.MeasureTheory.Function.Lp.SMulMeasure
import TauCeti.MeasureTheory.Group.Measure
import TauCeti.MeasureTheory.Group.OpenSubgroup.Quotient
import TauCeti.MeasureTheory.Group.QuotientGroup
import TauCeti.MeasureTheory.Measure.Haar.Unique
import TauCeti.RepresentationTheory.Automorphic.CentralCharacter.Quotient
import TauCeti.RepresentationTheory.Smooth.Admissible.Quotient
import TauCeti.RepresentationTheory.Smooth.Dual.Biduality
import TauCeti.Topology.Algebra.Group.Quotient.Basic

/-!
# Square-integrable smooth representations

Let `ρ` be a smooth representation of a topological group `G` over a field `E`, let `ι : E →+* ℂ` be
an embedding and let `Z` be a subgroup of `G`, in practice the centre or a closed subgroup of it.
Suppose that `Z` acts through a character `ω` with `|ι (ω z)| = 1`. Then the absolute values
`g ↦ |ι (l (ρ(g) v))|` of the matrix coefficients are functions on `G ⧸ Z`. The representation is
**`ι`-square-integrable modulo `Z`** for a measure `μ` on `G ⧸ Z` when it is admissible and these
functions are in `L²(G ⧸ Z, μ)` for all vectors `v` and all smooth linear forms `l`. For `E = ℂ`,
`ι = RingHom.id ℂ`, `Z` the centre of a reductive group over a nonarchimedean local field and `μ` a
Haar measure, the irreducible representations with this property are the discrete series.

The condition does not depend on the choice of the Haar measure. For a measure that is finite on
compact sets, it holds for every admissible `ρ` on which `Z` acts as above if `G ⧸ Z` is compact, or
if `Z` is the centre and `ρ` is compact modulo the centre, as the cuspidal representations are. A
character of `G` which is unitary at `ι` satisfies it only if `G ⧸ Z` has finite volume, which for a
Haar measure means that `G ⧸ Z` is compact.

Matrix coefficients for smooth linear forms are locally constant, so square-integrability is a
statement about sums: if the elements `x i` of `G` lie in distinct left cosets of `Z K`, for an open
subgroup `K`, then `∑ |ι (l (ρ(x i) v))| ^ 2` converges.

For representations on inner product spaces, with the coefficients `⟪π(g) v, w⟫` in place of smooth
linear forms, the corresponding condition is `ContRepresentation.IsSquareIntegrableMod`.

## Main definitions

* `Representation.HasIotaUnitaryCentralCharacter.normCoeffMod`: the function on `G ⧸ Z` induced by
  `g ↦ |ι (l (ρ(g) v))|`.
* `Representation.IsIotaSquareIntegrableMod ι ρ Z μ`: square-integrability modulo `Z` at `ι`.

## Main results

* `Representation.IsIotaSquareIntegrableMod.of_surjective`,
  `Representation.IsIotaSquareIntegrableMod.of_injective`,
  `Representation.Equiv.isIotaSquareIntegrableMod_iff`: quotients, subrepresentations and
  equivalences.
* `Representation.isIotaSquareIntegrableMod_charTwist_iff`: twists by smooth characters which are
  unitary at `ι`.
* `Representation.IsIotaSquareIntegrableMod.smoothDual`: the smooth dual.
* `Representation.isIotaSquareIntegrableMod_iff_of_isHaarMeasure`: independence of the Haar measure.
* `Representation.IsIotaSquareIntegrableMod.summable_norm_matrixCoefficient_sq`: the sums over
  cosets for the matrix coefficient of a vector and a smooth linear form.
* `Representation.isIotaSquareIntegrableMod_iff_of_compactSpace`: the case of compact `G ⧸ Z`.
* `Representation.HasCompactMatrixCoefficientsModCenter.isIotaSquareIntegrableMod`: admissible
  representations which are compact modulo the centre.
* `Representation.isIotaSquareIntegrableMod_ofLinearCharacter_iff`,
  `Representation.isIotaSquareIntegrableMod_ofLinearCharacter_iff_compactSpace`: characters of `G`.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §2.5.
* D. Ciubotaru, M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300v1 (2023), §4.1, Definition 4.1.
-/

public section

open MeasureTheory Module TauCeti
open scoped ENNReal NNReal

namespace Representation

variable {E G V W : Type*} [Field E] [Group G] [AddCommGroup V] [Module E V] [AddCommGroup W]
  [Module E W] {ι : E →+* ℂ} {ρ : Representation E G V} {σ : Representation E G W} {Z : Subgroup G}

namespace HasIotaUnitaryCentralCharacter

/-! ### Absolute values of matrix coefficients on the quotient -/

/-- The function on `G ⧸ Z` induced by the absolute value `g ↦ |ι (l (ρ(g) v))|` of a matrix
coefficient, for a subgroup `Z` acting through an `ι`-unitary character. -/
noncomputable def normCoeffMod (h : HasIotaUnitaryCentralCharacter ι ρ Z.subtype) (l : Dual E V)
    (v : V) : G ⧸ Z → ℝ :=
  have hω := ((hasIotaUnitaryCentralCharacter_iff ι ρ _).1 h).choose_spec
  ((hasCentralCharacter_matrixCoefficient (fun z ↦ hω.1 z v) l).map (ι : E →* ℂ)).normQuotient hω.2

variable (h : HasIotaUnitaryCentralCharacter ι ρ Z.subtype)

@[simp]
theorem normCoeffMod_mk (l : Dual E V) (v : V) (g : G) :
    h.normCoeffMod l v (g : G ⧸ Z) = ‖ι (ρ.matrixCoefficient l v g)‖ :=
  HasCentralCharacter.normQuotient_mk _ _ g

theorem normCoeffMod_nonneg (l : Dual E V) (v : V) (x : G ⧸ Z) : 0 ≤ h.normCoeffMod l v x := by
  induction x using QuotientGroup.induction_on with
  | H g => simp

/-- The absolute values of matrix coefficients are subadditive in the linear form. -/
theorem normCoeffMod_add_left_le (l l' : Dual E V) (v : V) (x : G ⧸ Z) :
    h.normCoeffMod (l + l') v x ≤ h.normCoeffMod l v x + h.normCoeffMod l' v x := by
  induction x using QuotientGroup.induction_on with
  | H g => simpa using norm_add_le _ _

/-- The absolute values of matrix coefficients are subadditive in the vector. -/
theorem normCoeffMod_add_right_le (l : Dual E V) (v v' : V) (x : G ⧸ Z) :
    h.normCoeffMod l (v + v') x ≤ h.normCoeffMod l v x + h.normCoeffMod l v' x := by
  induction x using QuotientGroup.induction_on with
  | H g => simpa using norm_add_le _ _

/-- A scalar multiplies the absolute values of the coefficients of a linear form by its absolute
value at `ι`. -/
@[simp]
theorem normCoeffMod_smul_left (c : E) (l : Dual E V) (v : V) :
    h.normCoeffMod (c • l) v = ‖ι c‖ • h.normCoeffMod l v := by
  ext x
  induction x using QuotientGroup.induction_on with
  | H g => simp

/-- A scalar multiplies the absolute values of the coefficients of a vector by its absolute value
at `ι`. -/
@[simp]
theorem normCoeffMod_smul_right (c : E) (l : Dual E V) (v : V) :
    h.normCoeffMod l (c • v) = ‖ι c‖ • h.normCoeffMod l v := by
  ext x
  induction x using QuotientGroup.induction_on with
  | H g => simp

@[simp]
theorem normCoeffMod_zero_left (v : V) : h.normCoeffMod 0 v = 0 := by
  simpa using h.normCoeffMod_smul_left 0 0 v

@[simp]
theorem normCoeffMod_zero_right (l : Dual E V) : h.normCoeffMod l 0 = 0 := by
  simpa using h.normCoeffMod_smul_right 0 l 0

/-- For an intertwining map `f`, the coefficient of the source at `l ∘ f` and `v` is the coefficient
of the target at `l` and `f v`. -/
theorem normCoeffMod_dualMap (f : ρ.IntertwiningMap σ)
    (h' : HasIotaUnitaryCentralCharacter ι σ Z.subtype) (l : Dual E W) (v : V) :
    h.normCoeffMod (f.dualMap l) v = h'.normCoeffMod l (f v) := by
  ext x
  induction x using QuotientGroup.induction_on with
  | H g => simp

/-- Twisting by a character with values of absolute value `1` at `ι` does not change the absolute
values of the coefficients. -/
theorem normCoeffMod_charTwist {χ : G →* Eˣ} (hχ : ∀ g, ‖ι (χ g)‖ = 1)
    (h' : HasIotaUnitaryCentralCharacter ι (Representation.charTwist χ ρ) Z.subtype)
    (l : Dual E V) (v : V) : h'.normCoeffMod l v = h.normCoeffMod l v := by
  ext x
  induction x using QuotientGroup.induction_on with
  | H g => simp [matrixCoefficient_apply, hχ]

/-- The support of the function on `G ⧸ Z` is the image of the support of the coefficient. -/
theorem support_normCoeffMod (l : Dual E V) (v : V) :
    Function.support (h.normCoeffMod l v) =
      (QuotientGroup.mk : G → G ⧸ Z) '' Function.support (ρ.matrixCoefficient l v) := by
  ext x
  induction x using QuotientGroup.induction_on with
  | H g =>
    refine ⟨fun hg ↦ ⟨g, by simpa using hg, rfl⟩, ?_⟩
    rintro ⟨g', hg', hgg'⟩
    rw [← hgg']
    simpa using hg'

section Topology

variable [TopologicalSpace G] [SeparatelyContinuousMul G] [IsSmooth ρ]

/-- For a smooth representation, the absolute values of the coefficients are continuous on
`G ⧸ Z`. -/
theorem continuous_normCoeffMod (l : Dual E V) (v : V) : Continuous (h.normCoeffMod l v) :=
  (QuotientGroup.isQuotientMap_mk Z).continuous_iff.2 <| by
    simpa [Function.comp_def] using
      ((ρ.isLocallyConstant_matrixCoefficient l v).comp fun c ↦ ‖ι c‖).continuous

variable [MeasurableSpace G] [OpensMeasurableSpace (G ⧸ Z)] {μ : Measure (G ⧸ Z)} {p : ℝ≥0∞}

/-- The linear forms with coefficients in `Lᵖ` at a vector are closed under addition. -/
theorem memLp_normCoeffMod_add_left {l l' : Dual E V} {v : V} (hl : MemLp (h.normCoeffMod l v) p μ)
    (hl' : MemLp (h.normCoeffMod l' v) p μ) : MemLp (h.normCoeffMod (l + l') v) p μ :=
  (hl.add hl').mono' (h.continuous_normCoeffMod _ _).aestronglyMeasurable <| .of_forall fun x ↦ by
    rw [Real.norm_of_nonneg (h.normCoeffMod_nonneg _ _ x)]
    exact h.normCoeffMod_add_left_le l l' v x

/-- The vectors with coefficients in `Lᵖ` at a linear form are closed under addition. -/
theorem memLp_normCoeffMod_add_right {l : Dual E V} {v v' : V}
    (hv : MemLp (h.normCoeffMod l v) p μ) (hv' : MemLp (h.normCoeffMod l v') p μ) :
    MemLp (h.normCoeffMod l (v + v')) p μ :=
  (hv.add hv').mono' (h.continuous_normCoeffMod _ _).aestronglyMeasurable <| .of_forall fun x ↦ by
    rw [Real.norm_of_nonneg (h.normCoeffMod_nonneg _ _ x)]
    exact h.normCoeffMod_add_right_le l v v' x

end Topology

end HasIotaUnitaryCentralCharacter

/-! ### Square-integrable representations -/

section SquareIntegrable

variable [TopologicalSpace G] [SeparatelyContinuousMul G] [MeasurableSpace G]
  {μ : Measure (G ⧸ Z)}

/-- A representation `ρ` of `G` over a field `E` is **`ι`-square-integrable modulo `Z`** for a field
embedding `ι : E →+* ℂ` and a measure `μ` on `G ⧸ Z` if it is admissible, `Z` acts through a
character with values of absolute value `1` at `ι`, and the functions on `G ⧸ Z` induced by
`g ↦ |ι (l (ρ(g) v))|` are in `L²(G ⧸ Z, μ)` for every smooth linear form `l` and every vector `v`.
For `E = ℂ` and `ι = RingHom.id ℂ` this is square-integrability modulo `Z`. -/
structure IsIotaSquareIntegrableMod (ι : E →+* ℂ) (ρ : Representation E G V) (Z : Subgroup G)
    (μ : Measure (G ⧸ Z)) : Prop extends IsAdmissible ρ where
  /-- The subgroup `Z` acts through an `ι`-unitary character. -/
  hasIotaUnitaryCentralCharacter : HasIotaUnitaryCentralCharacter ι ρ Z.subtype
  /-- The absolute values of the matrix coefficients are square-integrable on `G ⧸ Z`. -/
  memLp {l : Dual E V} (hl : l ∈ ρ.dual.smoothVectors) (v : V) :
    MemLp (hasIotaUnitaryCentralCharacter.normCoeffMod l v) 2 μ

/-- If `Z` is known to act through an `ι`-unitary character, square-integrability of an admissible
representation is a condition on its coefficients only. -/
theorem HasIotaUnitaryCentralCharacter.isIotaSquareIntegrableMod_iff [IsAdmissible ρ]
    (h : HasIotaUnitaryCentralCharacter ι ρ Z.subtype) :
    IsIotaSquareIntegrableMod ι ρ Z μ ↔
      ∀ l ∈ ρ.dual.smoothVectors, ∀ v, MemLp (h.normCoeffMod l v) 2 μ :=
  ⟨fun h' _ hl ↦ h'.memLp hl, fun h' ↦ ⟨‹_›, h, fun hl ↦ h' _ hl⟩⟩

/-- Square-integrability passes to quotients. -/
theorem IsIotaSquareIntegrableMod.of_surjective (h : IsIotaSquareIntegrableMod ι ρ Z μ)
    (f : ρ.IntertwiningMap σ) (hf : Function.Surjective f) :
    IsIotaSquareIntegrableMod ι σ Z μ where
  toIsAdmissible := by
    have := h.toIsAdmissible
    -- The field `E` embeds in `ℂ`, so indices of open subgroups are invertible in it.
    have := ι.charZero
    exact .of_surjective (fun U hU ↦ have := isCompact_iff_compactSpace.1 hU
      hasUnitProOrder_of_algebra E) f hf
  hasIotaUnitaryCentralCharacter := h.hasIotaUnitaryCentralCharacter.of_surjective f hf
  memLp hl w := by
    obtain ⟨v, rfl⟩ := hf w
    rw [← h.hasIotaUnitaryCentralCharacter.normCoeffMod_dualMap f]
    exact h.memLp (f.dualMap_mem_smoothVectors hl) v

/-- Square-integrability passes to subrepresentations, if the compact open subgroups of `G` of
pro-order invertible in `E` form a neighbourhood basis of `1`: smooth linear forms then extend to
smooth linear forms. -/
theorem IsIotaSquareIntegrableMod.of_injective (h : IsIotaSquareIntegrableMod ι σ Z μ)
    (hG : HasCofinalUnitProOrder E G) (f : ρ.IntertwiningMap σ) (hf : Function.Injective f) :
    IsIotaSquareIntegrableMod ι ρ Z μ where
  toIsAdmissible := have := h.toIsAdmissible; .of_injective f hf
  hasIotaUnitaryCentralCharacter := h.hasIotaUnitaryCentralCharacter.of_injective f hf
  memLp {l} hl v := by
    have := h.toIsAdmissible
    have : IsSmooth ρ := .of_injective f hf
    obtain ⟨m, hm, rfl⟩ := f.exists_dualMap_eq_of_injective hf hG hl
    rw [HasIotaUnitaryCentralCharacter.normCoeffMod_dualMap _ f h.hasIotaUnitaryCentralCharacter]
    exact h.memLp hm (f v)

/-- Equivalent representations are square-integrable together. -/
theorem Equiv.isIotaSquareIntegrableMod_iff (e : ρ.Equiv σ) :
    IsIotaSquareIntegrableMod ι ρ Z μ ↔ IsIotaSquareIntegrableMod ι σ Z μ :=
  ⟨fun h ↦ h.of_surjective e.toIntertwiningMap e.surjective,
    fun h ↦ h.of_surjective e.symm.toIntertwiningMap e.symm.surjective⟩

/-- Twisting by a smooth character with values of absolute value `1` at `ι` preserves
square-integrability. -/
theorem IsIotaSquareIntegrableMod.charTwist (h : IsIotaSquareIntegrableMod ι ρ Z μ) {χ : G →* Eˣ}
    (hχ : IsSmoothCharacter χ) (hχ1 : ∀ g, ‖ι (χ g)‖ = 1) :
    IsIotaSquareIntegrableMod ι (Representation.charTwist χ ρ) Z μ where
  toIsAdmissible := have := h.toIsAdmissible; hχ.isAdmissible_charTwist ρ
  hasIotaUnitaryCentralCharacter := h.hasIotaUnitaryCentralCharacter.charTwist fun z ↦ hχ1 z
  memLp {l} hl v := by
    rw [h.hasIotaUnitaryCentralCharacter.normCoeffMod_charTwist hχ1]
    exact h.memLp (hχ.mem_smoothVectors_dual_charTwist_iff.1 hl) v

/-- **Invariance under unitary twists**: a twist by a smooth character with values of absolute
value `1` at `ι` is square-integrable exactly when the representation is. -/
theorem isIotaSquareIntegrableMod_charTwist_iff {χ : G →* Eˣ} (hχ : IsSmoothCharacter χ)
    (hχ1 : ∀ g, ‖ι (χ g)‖ = 1) :
    IsIotaSquareIntegrableMod ι (charTwist χ ρ) Z μ ↔ IsIotaSquareIntegrableMod ι ρ Z μ :=
  ⟨fun h ↦ by simpa using h.charTwist hχ.inv (by simp [hχ1]), fun h ↦ h.charTwist hχ hχ1⟩

/-- Scaling the measure on `G ⧸ Z` by a positive constant does not change square-integrability. -/
theorem isIotaSquareIntegrableMod_smul_measure_iff {c : ℝ≥0} (hc : c ≠ 0) :
    IsIotaSquareIntegrableMod ι ρ Z (c • μ) ↔ IsIotaSquareIntegrableMod ι ρ Z μ :=
  ⟨fun h ↦ ⟨h.toIsAdmissible, h.hasIotaUnitaryCentralCharacter, fun hl v ↦
      (memLp_smul_measure_nnreal_iff hc).1 (h.memLp hl v)⟩,
    fun h ↦ ⟨h.toIsAdmissible, h.hasIotaUnitaryCentralCharacter, fun hl v ↦
      (memLp_smul_measure_nnreal_iff hc).2 (h.memLp hl v)⟩⟩

/-- **Independence of the Haar measure.** Square-integrability modulo a normal subgroup `Z` is the
same for any two Haar measures on `G ⧸ Z`, if this group is locally compact. They need not be
regular, because the coefficients are continuous. -/
theorem isIotaSquareIntegrableMod_iff_of_isHaarMeasure [Z.Normal] [IsTopologicalGroup (G ⧸ Z)]
    [LocallyCompactSpace (G ⧸ Z)] [BorelSpace (G ⧸ Z)] (μ ν : Measure (G ⧸ Z)) [μ.IsHaarMeasure]
    [ν.IsHaarMeasure] :
    IsIotaSquareIntegrableMod ι ρ Z μ ↔ IsIotaSquareIntegrableMod ι ρ Z ν := by
  suffices H : ∀ (μ ν : Measure (G ⧸ Z)) [μ.IsHaarMeasure] [ν.IsHaarMeasure],
      IsIotaSquareIntegrableMod ι ρ Z μ → IsIotaSquareIntegrableMod ι ρ Z ν from ⟨H μ ν, H ν μ⟩
  intro μ ν _ _ h
  have := h.toIsSmooth
  refine ⟨h.toIsAdmissible, h.hasIotaUnitaryCentralCharacter, fun {l} hl v ↦ ?_⟩
  have hc := h.hasIotaUnitaryCentralCharacter.continuous_normCoeffMod l v
  have hc2 : Continuous fun x ↦ h.hasIotaUnitaryCentralCharacter.normCoeffMod l v x ^ 2 := hc.pow 2
  have hsq (x : G ⧸ Z) : 0 ≤ h.hasIotaUnitaryCentralCharacter.normCoeffMod l v x ^ 2 := sq_nonneg _
  have hμ := (hasFiniteIntegral_iff_ofReal (.of_forall hsq)).1 (h.memLp hl v).integrable_sq.2
  refine (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).2
    ⟨hc2.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (.of_forall hsq)).2 ?_⟩
  rw [Measure.lintegral_ofReal_eq_haarScalarFactor_mul_of_continuous ν μ hc2]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top hμ

/-- **The smooth dual** of a square-integrable representation is square-integrable, for a normal
subgroup `Z` and a measure on `G ⧸ Z` invariant under inversion, if the compact open subgroups of
`G` of pro-order invertible in `E` form a neighbourhood basis of `1`. -/
theorem IsIotaSquareIntegrableMod.smoothDual [MeasurableInv G] [Z.Normal] [μ.IsInvInvariant]
    (h : IsIotaSquareIntegrableMod ι ρ Z μ) (hG : HasCofinalUnitProOrder E G) :
    IsIotaSquareIntegrableMod (V := ρ.dual.smoothVectors.toSubmodule) ι ρ.smoothDual Z μ where
  toIsAdmissible := have := h.toIsAdmissible; .smoothDual hG
  hasIotaUnitaryCentralCharacter := h.hasIotaUnitaryCentralCharacter.dual.of_injective
    ρ.dual.smoothVectors.subtype ρ.dual.smoothVectors.subtype_injective
  memLp {b} hb f := by
    have := h.toIsAdmissible
    have := hG.isTopologicalGroup
    -- The smooth linear form `b` is the evaluation at a vector `v`.
    obtain ⟨v, hv⟩ := ((ρ.smoothDualEval_bijective_iff_isAdmissible hG).2 ‹_›).2 ⟨b, hb⟩
    have hb' : b = (ρ.smoothDualEval v : Dual E _) := (congrArg Subtype.val hv).symm
    refine ((h.memLp f.property v).comp_measurePreserving (Measure.measurePreserving_inv μ)).ae_eq
      (.of_forall fun x ↦ ?_)
    induction x using QuotientGroup.induction_on with
    | H g =>
      simp [← QuotientGroup.mk_inv, hb', matrixCoefficient_apply, Dual.transpose_apply]

/-- **Square-integrability as a sum over cosets.** Let `ρ` be a representation over a field `E` that
is `ι`-square-integrable modulo `Z` for an embedding `ι : E →+* ℂ`, let `K` be an open subgroup and
let the elements `x i` of `G` lie in distinct left cosets of `Z K`. Then `∑ |ι (c (x i))| ^ 2`
converges for every matrix coefficient `c` of a smooth linear form `l`. The measure on `G ⧸ Z`
may be any left-invariant measure that is positive on nonempty open sets, for instance a Haar
measure. -/
theorem IsIotaSquareIntegrableMod.summable_norm_matrixCoefficient_sq [Z.Normal]
    [BorelSpace (G ⧸ Z)] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]
    (h : IsIotaSquareIntegrableMod ι ρ Z μ) {l : Dual E V} (hl : l ∈ ρ.dual.smoothVectors) (v : V)
    {K : Subgroup G} (hK : IsOpen (K : Set G)) {I : Type*} {x : I → G}
    (hx : ∀ i j, (x i)⁻¹ * x j ∈ Z ⊔ K → i = j) :
    Summable fun i ↦ ‖ι (ρ.matrixCoefficient l v (x i))‖ ^ 2 := by
  have := h.toIsSmooth
  -- The absolute value of the coefficient is invariant under the image `B` in `G ⧸ Z` of an open
  -- subgroup `J ≤ K` that fixes `v`. So its sum over the cosets of `B` is finite.
  set J : Subgroup G := K ⊓ ρ.stabilizer v
  have hJ : IsOpen (J : Set G) := hK.inter (IsSmooth.isOpen_stabilizer v)
  set B : Subgroup (G ⧸ Z) := J.map (QuotientGroup.mk' Z)
  have hBo : IsOpen (B : Set (G ⧸ Z)) := QuotientGroup.isOpenMap_coe _ hJ
  let f : G ⧸ Z → ℝ≥0∞ := fun y ↦ ‖h.hasIotaUnitaryCentralCharacter.normCoeffMod l v y‖ₑ ^ 2
  have hf (y : G ⧸ Z) : f (y : (G ⧸ Z) ⧸ B).out = f y := by
    obtain ⟨⟨_, a, ha, rfl⟩, hy⟩ := QuotientGroup.mk_out_eq_mul B y
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
    have hav : ρ a v = v := mem_stabilizer.1 ha.2
    rw [hy]
    simp only [f, QuotientGroup.mk'_apply, ← QuotientGroup.mk_mul, matrixCoefficient_apply, map_mul,
      HasIotaUnitaryCentralCharacter.normCoeffMod_mk, mul_apply_eq_comp, hav]
  have hint : ∫⁻ y, f y ∂μ < ∞ := by
    simpa [f] using lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
      (h.memLp hl v).eLpNorm_lt_top
  have hsum : μ B * ∑' q : (G ⧸ Z) ⧸ B, f q.out < ∞ :=
    (mul_tsum_le_lintegral_comp_quotientGroup_mk μ hBo.measurableSet fun q ↦ f q.out).trans_lt <| by
      simpa only [hf]
  have hlt : ∑' q : (G ⧸ Z) ⧸ B, f q.out ≠ ∞ := fun htop ↦ hsum.ne <| by
    rw [htop, ENNReal.mul_top (hBo.measure_ne_zero μ ⟨1, B.one_mem⟩)]
  -- The `x i` lie in distinct cosets.
  have hinj : Function.Injective fun i ↦ ((x i : G ⧸ Z) : (G ⧸ Z) ⧸ B) := by
    refine fun i j hij ↦ hx i j ?_
    obtain ⟨a, ha, hax⟩ := QuotientGroup.eq.1 hij
    have hz : a⁻¹ * ((x i)⁻¹ * x j) ∈ Z := QuotientGroup.eq.1 hax
    rw [sup_comm]
    simpa using mul_mem (Subgroup.mem_sup_left ha.1) (Subgroup.mem_sup_right hz)
  refine ((ENNReal.summable_toReal hlt).comp_injective hinj).congr fun i ↦ ?_
  rw [Function.comp_apply, hf]
  simp [f]

section Compact

variable [OpensMeasurableSpace (G ⧸ Z)] [IsFiniteMeasureOnCompacts μ]

/-- An admissible representation in which `Z` acts through an `ι`-unitary character is
square-integrable, for a measure that is finite on compact sets, if the supports of its coefficients
have relatively compact image in `G ⧸ Z`. -/
theorem HasIotaUnitaryCentralCharacter.isIotaSquareIntegrableMod_of_isCompact_closure
    [IsAdmissible ρ] (h : HasIotaUnitaryCentralCharacter ι ρ Z.subtype)
    (hc : ∀ l ∈ ρ.dual.smoothVectors, ∀ v, IsCompact (closure
      ((QuotientGroup.mk : G → G ⧸ Z) '' Function.support (ρ.matrixCoefficient l v)))) :
    IsIotaSquareIntegrableMod ι ρ Z μ :=
  h.isIotaSquareIntegrableMod_iff.2 fun l hl v ↦
    (h.continuous_normCoeffMod l v).memLp_of_hasCompactSupport <| by
      rw [HasCompactSupport, tsupport, h.support_normCoeffMod]
      exact hc l hl v

/-- **Compact quotients.** If `G ⧸ Z` is compact, a representation is square-integrable modulo `Z`
exactly when it is admissible and `Z` acts through an `ι`-unitary character, for a measure that is
finite on compact sets. -/
theorem isIotaSquareIntegrableMod_iff_of_compactSpace [CompactSpace (G ⧸ Z)] :
    IsIotaSquareIntegrableMod ι ρ Z μ ↔
      IsAdmissible ρ ∧ HasIotaUnitaryCentralCharacter ι ρ Z.subtype :=
  ⟨fun h ↦ ⟨h.toIsAdmissible, h.hasIotaUnitaryCentralCharacter⟩, fun ⟨_, h⟩ ↦
    h.isIotaSquareIntegrableMod_of_isCompact_closure fun _ _ _ ↦ isClosed_closure.isCompact⟩

end Compact

/-- **Representations which are compact modulo the centre are square-integrable**, if they are
admissible and have an `ι`-unitary central character, for a measure that is finite on compact sets.
This applies to the cuspidal representations of a reductive group over a nonarchimedean local
field. -/
theorem HasCompactMatrixCoefficientsModCenter.isIotaSquareIntegrableMod
    [HasCompactMatrixCoefficientsModCenter ρ] [IsAdmissible ρ]
    [OpensMeasurableSpace (G ⧸ Subgroup.center G)] {μ : Measure (G ⧸ Subgroup.center G)}
    [IsFiniteMeasureOnCompacts μ]
    (h : HasIotaUnitaryCentralCharacter ι ρ (Subgroup.center G).subtype) :
    IsIotaSquareIntegrableMod ι ρ (Subgroup.center G) μ :=
  h.isIotaSquareIntegrableMod_of_isCompact_closure fun _ hl v ↦
    isCompact_closure_image_support_matrixCoefficient hl v

/-- **Characters.** A character `χ` of `G` with values of absolute value `1` at `ι` is
square-integrable modulo `Z` exactly when it is smooth and `G ⧸ Z` has finite measure. -/
theorem isIotaSquareIntegrableMod_ofLinearCharacter_iff {χ : G →* Eˣ} (hχ : ∀ g, ‖ι (χ g)‖ = 1) :
    IsIotaSquareIntegrableMod ι (ofLinearCharacter χ) Z μ ↔
      IsSmoothCharacter χ ∧ IsFiniteMeasure μ := by
  have h : HasIotaUnitaryCentralCharacter ι (ofLinearCharacter χ) Z.subtype :=
    hasIotaUnitaryCentralCharacter_ofLinearCharacter_iff.2 fun z ↦ hχ z
  have hcoeff (l : Dual E E) (v : E) : h.normCoeffMod l v = fun _ ↦ ‖ι (l v)‖ := by
    ext x
    induction x using QuotientGroup.induction_on with
    | H g =>
      have hl : l (χ g * v) = χ g * l v := l.map_smul (χ g : E) v
      simp [matrixCoefficient_apply, hl, hχ]
  rw [← isSmooth_ofLinearCharacter_iff]
  constructor
  · intro h'
    have := h'.toIsSmooth
    refine ⟨this, ?_⟩
    have h1 := h'.memLp (l := LinearMap.id) (by simp [smoothVectors_dual_eq_top]) 1
    rw [hcoeff] at h1
    exact ⟨by simpa [memLp_const_iff] using h1⟩
  · rintro ⟨_, _⟩
    refine h.isIotaSquareIntegrableMod_iff.2 fun l _ v ↦ ?_
    rw [hcoeff]
    exact memLp_const _

/-- **Characters and compact quotients.** For a Haar measure on `G ⧸ Z`, a character of `G` with
values of absolute value `1` at `ι` is square-integrable modulo `Z` exactly when it is smooth and
`G ⧸ Z` is compact. In particular the trivial representation is square-integrable only if `G ⧸ Z`
is compact. -/
theorem isIotaSquareIntegrableMod_ofLinearCharacter_iff_compactSpace [Z.Normal]
    [IsTopologicalGroup (G ⧸ Z)] [WeaklyLocallyCompactSpace (G ⧸ Z)] [BorelSpace (G ⧸ Z)]
    [μ.IsHaarMeasure] {χ : G →* Eˣ} (hχ : ∀ g, ‖ι (χ g)‖ = 1) :
    IsIotaSquareIntegrableMod ι (ofLinearCharacter χ) Z μ ↔
      IsSmoothCharacter χ ∧ CompactSpace (G ⧸ Z) := by
  rw [isIotaSquareIntegrableMod_ofLinearCharacter_iff hχ]
  exact and_congr_right fun _ ↦
    ⟨fun _ ↦ μ.compactSpace_of_isMulLeftInvariant_of_isFiniteMeasure, fun _ ↦ inferInstance⟩

end SquareIntegrable

end Representation
