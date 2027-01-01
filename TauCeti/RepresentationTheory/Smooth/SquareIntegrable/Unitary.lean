/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.RepresentationTheory.InvariantForm.Hermitian
public import TauCeti.RepresentationTheory.Smooth.SquareIntegrable.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Integral
import TauCeti.MeasureTheory.Group.QuotientGroup
import TauCeti.RepresentationTheory.Smooth.Dual.Biduality
import TauCeti.Topology.Algebra.Group.Quotient.Periodic

/-!
# Irreducible square-integrable representations are unitary

Let `ρ` be a smooth complex representation of a topological group `G` that is square-integrable
modulo a subgroup `Z`, for a measure `μ` on `G ⧸ Z`. For a smooth linear form `l`, the function
`g ↦ conj (l (ρ(g) v)) * l (ρ(g) w)` is invariant under `Z` and integrable on `G ⧸ Z`. Its integral
is a positive semidefinite Hermitian form
`⟨v, w⟩_l = ∫ conj (l (ρ(g) v)) * l (ρ(g) w) dμ(g)`,
which is invariant under `G` if `Z` is normal and `μ` is right invariant. If `μ` is positive on
nonempty open sets, a vector `v` has `⟨v, v⟩_l = 0` exactly when `l` vanishes on the translates of
`v`. If moreover `ρ` is irreducible and `l ≠ 0`, the form is therefore positive definite. A nonzero
smooth linear form `l` exists if the compact open subgroups of `G` of pro-order invertible in `ℂ`
form a neighbourhood basis of `1`, as they do in every locally profinite group.

## Main definitions

* `Representation.IsIotaSquareIntegrableMod.coeffForm`: the form `⟨v, w⟩_l`.

## Main results

* `Representation.IsIotaSquareIntegrableMod.isInvariantSesqForm_coeffForm`: it is invariant.
* `Representation.IsIotaSquareIntegrableMod.isPosSemidef_coeffForm`: it is positive semidefinite.
* `Representation.IsIotaSquareIntegrableMod.coeffForm_apply_self_eq_zero_iff`: its null vectors.
* `exists_isInvariantSesqForm_isPosSemidef_apply_self_ne_zero`, in the same namespace: **an
  irreducible square-integrable representation carries a positive definite invariant Hermitian
  form.**

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §2.5, Proposition 2.5.3, p. 28.
-/

public section

open MeasureTheory Module TauCeti
open scoped ComplexConjugate ComplexOrder

namespace Representation

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ G V}
  {Z : Subgroup G}

namespace HasIotaUnitaryCentralCharacter

/-- If `Z` acts through a unitary character, the product of a matrix coefficient with the complex
conjugate of another one is invariant under `Z`. -/
theorem conj_matrixCoefficient_mul_mul_right
    (h : HasIotaUnitaryCentralCharacter (RingHom.id ℂ) ρ Z.subtype) (l : Dual ℂ V) (v w : V) (g : G)
    {z : G} (hz : z ∈ Z) :
    conj (ρ.matrixCoefficient l v (g * z)) * ρ.matrixCoefficient l w (g * z) =
      conj (ρ.matrixCoefficient l v g) * ρ.matrixCoefficient l w g := by
  obtain ⟨ω, hω, hω1⟩ := (hasIotaUnitaryCentralCharacter_iff _ ρ _).1 h
  have hzv (u : V) : ρ z u = (ω ⟨z, hz⟩ : ℂ) • u := hω ⟨z, hz⟩ u
  have h1 : conj (ω ⟨z, hz⟩ : ℂ) * ω ⟨z, hz⟩ = 1 := by
    rw [Complex.conj_mul', ← RingHom.id_apply (ω ⟨z, hz⟩ : ℂ), hω1]
    simp
  simp only [matrixCoefficient_apply, map_mul, mul_apply_eq_comp, hzv, map_smul, smul_eq_mul]
  linear_combination conj (l (ρ g v)) * l (ρ g w) * h1

/-- The function on `G ⧸ Z` induced by `g ↦ conj (l (ρ(g) v)) * l (ρ(g) w)`, for a subgroup `Z`
acting through a unitary character. -/
noncomputable def conjCoeffMulMod (h : HasIotaUnitaryCentralCharacter (RingHom.id ℂ) ρ Z.subtype)
    (l : Dual ℂ V) (v w : V) : G ⧸ Z → ℂ :=
  QuotientGroup.liftPeriodic Z
    (fun g ↦ conj (ρ.matrixCoefficient l v g) * ρ.matrixCoefficient l w g)
    fun g _ hz ↦ h.conj_matrixCoefficient_mul_mul_right l v w g hz

variable (h : HasIotaUnitaryCentralCharacter (RingHom.id ℂ) ρ Z.subtype)

@[simp]
theorem conjCoeffMulMod_mk (l : Dual ℂ V) (v w : V) (g : G) :
    h.conjCoeffMulMod l v w (g : G ⧸ Z) =
      conj (ρ.matrixCoefficient l v g) * ρ.matrixCoefficient l w g :=
  QuotientGroup.liftPeriodic_mk Z _ _ g

/-- The product is additive in the first vector. -/
@[simp]
theorem conjCoeffMulMod_add_left (l : Dual ℂ V) (v v' w : V) (x : G ⧸ Z) :
    h.conjCoeffMulMod l (v + v') w x = h.conjCoeffMulMod l v w x + h.conjCoeffMulMod l v' w x := by
  induction x using QuotientGroup.induction_on with
  | H g => simp [add_mul]

/-- The product is additive in the second vector. -/
@[simp]
theorem conjCoeffMulMod_add_right (l : Dual ℂ V) (v w w' : V) (x : G ⧸ Z) :
    h.conjCoeffMulMod l v (w + w') x = h.conjCoeffMulMod l v w x + h.conjCoeffMulMod l v w' x := by
  induction x using QuotientGroup.induction_on with
  | H g => simp [mul_add]

/-- The product is conjugate-homogeneous in the first vector. -/
@[simp]
theorem conjCoeffMulMod_smul_left (l : Dual ℂ V) (c : ℂ) (v w : V) (x : G ⧸ Z) :
    h.conjCoeffMulMod l (c • v) w x = conj c * h.conjCoeffMulMod l v w x := by
  induction x using QuotientGroup.induction_on with
  | H g => simp [mul_assoc]

/-- The product is homogeneous in the second vector. -/
@[simp]
theorem conjCoeffMulMod_smul_right (l : Dual ℂ V) (c : ℂ) (v w : V) (x : G ⧸ Z) :
    h.conjCoeffMulMod l v (c • w) x = c * h.conjCoeffMulMod l v w x := by
  induction x using QuotientGroup.induction_on with
  | H g => simp [mul_left_comm]

/-- Complex conjugation exchanges the two vectors. -/
@[simp]
theorem conj_conjCoeffMulMod (l : Dual ℂ V) (v w : V) (x : G ⧸ Z) :
    conj (h.conjCoeffMulMod l v w x) = h.conjCoeffMulMod l w v x := by
  induction x using QuotientGroup.induction_on with
  | H g => simp [mul_comm]

/-- The absolute value of the product is the product of the absolute values. -/
theorem norm_conjCoeffMulMod (l : Dual ℂ V) (v w : V) (x : G ⧸ Z) :
    ‖h.conjCoeffMulMod l v w x‖ = h.normCoeffMod l v x * h.normCoeffMod l w x := by
  induction x using QuotientGroup.induction_on with
  | H g => simp

/-- On the diagonal the product is the square of the absolute value of the coefficient. -/
theorem conjCoeffMulMod_self (l : Dual ℂ V) (v : V) (x : G ⧸ Z) :
    h.conjCoeffMulMod l v v x = ((h.normCoeffMod l v x ^ 2 : ℝ) : ℂ) := by
  induction x using QuotientGroup.induction_on with
  | H g => simp [Complex.conj_mul']

/-- Moving both vectors by `g` translates the variable by `g` on the right. -/
theorem conjCoeffMulMod_apply_apply [Z.Normal] (l : Dual ℂ V) (g : G) (v w : V) (x : G ⧸ Z) :
    h.conjCoeffMulMod l (ρ g v) (ρ g w) x = h.conjCoeffMulMod l v w (x * (g : G ⧸ Z)) := by
  induction x using QuotientGroup.induction_on with
  | H g' => simp [← QuotientGroup.mk_mul, matrixCoefficient_apply]

/-- For a smooth representation the function on `G ⧸ Z` is continuous. -/
theorem continuous_conjCoeffMulMod [TopologicalSpace G] [SeparatelyContinuousMul G] [IsSmooth ρ]
    (l : Dual ℂ V) (v w : V) : Continuous (h.conjCoeffMulMod l v w) :=
  QuotientGroup.continuous_liftPeriodic
    ((Complex.continuous_conj.comp (ρ.isLocallyConstant_matrixCoefficient l v).continuous).mul
      (ρ.isLocallyConstant_matrixCoefficient l w).continuous) _

end HasIotaUnitaryCentralCharacter

namespace IsIotaSquareIntegrableMod

variable [TopologicalSpace G] [SeparatelyContinuousMul G] [MeasurableSpace G]
  [OpensMeasurableSpace (G ⧸ Z)] {μ : Measure (G ⧸ Z)} {l : Dual ℂ V}

/-- The product of a coefficient of a square-integrable representation with the complex conjugate of
another one is integrable on `G ⧸ Z`. -/
theorem integrable_conjCoeffMulMod (h : IsIotaSquareIntegrableMod (RingHom.id ℂ) ρ Z μ)
    (hl : l ∈ ρ.dual.smoothVectors) (v w : V) :
    Integrable (h.hasIotaUnitaryCentralCharacter.conjCoeffMulMod l v w) μ := by
  have := h.toIsSmooth
  refine ((h.memLp hl v).integrable_mul (h.memLp hl w)).mono'
    (h.hasIotaUnitaryCentralCharacter.continuous_conjCoeffMulMod l v w).aestronglyMeasurable
    (.of_forall fun x ↦ ?_)
  rw [h.hasIotaUnitaryCentralCharacter.norm_conjCoeffMulMod, Pi.mul_apply]

/-- The sesquilinear form `⟨v, w⟩_l = ∫ conj (l (ρ(g) v)) * l (ρ(g) w) dμ(g)` on a representation
that is square-integrable modulo `Z`, for a smooth linear form `l`. The integral is over
`G ⧸ Z`. -/
noncomputable def coeffForm (h : IsIotaSquareIntegrableMod (RingHom.id ℂ) ρ Z μ)
    (hl : l ∈ ρ.dual.smoothVectors) : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ)
    (fun v w ↦ ∫ x, h.hasIotaUnitaryCentralCharacter.conjCoeffMulMod l v w x ∂μ)
    (fun v v' w ↦ by
      simp only [HasIotaUnitaryCentralCharacter.conjCoeffMulMod_add_left]
      exact integral_add (h.integrable_conjCoeffMulMod hl v w)
        (h.integrable_conjCoeffMulMod hl v' w))
    (fun c v w ↦ by
      simp only [HasIotaUnitaryCentralCharacter.conjCoeffMulMod_smul_left, smul_eq_mul]
      exact integral_const_mul _ _)
    (fun v w w' ↦ by
      simp only [HasIotaUnitaryCentralCharacter.conjCoeffMulMod_add_right]
      exact integral_add (h.integrable_conjCoeffMulMod hl v w)
        (h.integrable_conjCoeffMulMod hl v w'))
    (fun c v w ↦ by
      simp only [HasIotaUnitaryCentralCharacter.conjCoeffMulMod_smul_right, RingHom.id_apply,
        smul_eq_mul]
      exact integral_const_mul _ _)

variable (h : IsIotaSquareIntegrableMod (RingHom.id ℂ) ρ Z μ) (hl : l ∈ ρ.dual.smoothVectors)

/-- The value of the form is an integral over `G ⧸ Z`. -/
theorem coeffForm_apply (v w : V) : h.coeffForm hl v w =
    ∫ x, h.hasIotaUnitaryCentralCharacter.conjCoeffMulMod l v w x ∂μ :=
  (rfl)

/-- On the diagonal the form is the integral of the square of the absolute value of the
coefficient. -/
theorem coeffForm_apply_self (v : V) : h.coeffForm hl v v =
    ((∫ x, h.hasIotaUnitaryCentralCharacter.normCoeffMod l v x ^ 2 ∂μ : ℝ) : ℂ) := by
  simp only [coeffForm_apply, HasIotaUnitaryCentralCharacter.conjCoeffMulMod_self]
  exact integral_ofReal

/-- For a normal subgroup `Z` and a right-invariant measure, the form is invariant. -/
theorem isInvariantSesqForm_coeffForm [Z.Normal] [MeasurableMul G] [μ.IsMulRightInvariant] :
    IsInvariantSesqForm ρ (h.coeffForm hl) :=
  isInvariantSesqForm_iff.2 fun g v w ↦ by
    simp only [coeffForm_apply, HasIotaUnitaryCentralCharacter.conjCoeffMulMod_apply_apply]
    exact integral_mul_right_eq_self _ _

/-- The form is Hermitian and positive semidefinite. -/
theorem isPosSemidef_coeffForm : (h.coeffForm hl).IsPosSemidef where
  eq v w := by
    simp only [coeffForm_apply, ← integral_conj,
      HasIotaUnitaryCentralCharacter.conj_conjCoeffMulMod]
  nonneg v := by
    rw [coeffForm_apply_self]
    exact Complex.zero_le_real.2 (integral_nonneg fun x ↦ sq_nonneg _)

/-- For a measure that is positive on open sets, a vector is a null vector of the form exactly when
its matrix coefficient at `l` is zero, that is, when `l` vanishes on all its translates. -/
theorem coeffForm_apply_self_eq_zero_iff [μ.IsOpenPosMeasure] {v : V} :
    h.coeffForm hl v v = 0 ↔ ρ.matrixCoefficient l v = 0 := by
  have := h.toIsSmooth
  have hc : Continuous fun x ↦ h.hasIotaUnitaryCentralCharacter.normCoeffMod l v x ^ 2 :=
    (h.hasIotaUnitaryCentralCharacter.continuous_normCoeffMod l v).pow 2
  rw [coeffForm_apply_self, Complex.ofReal_eq_zero,
    integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg _) (h.memLp hl v).integrable_sq,
    hc.ae_eq_iff_eq μ continuous_zero, funext_iff, QuotientGroup.forall_mk]
  simp [funext_iff]

/-- For an irreducible representation and a measure that is positive on open sets, a nonzero smooth
linear form `l` gives a positive definite form. -/
theorem coeffForm_apply_self_ne_zero [μ.IsOpenPosMeasure] [ρ.IsIrreducible] (hl0 : l ≠ 0) {v : V}
    (hv : v ≠ 0) : h.coeffForm hl v v ≠ 0 := by
  rw [Ne, coeffForm_apply_self_eq_zero_iff]
  exact fun h0 ↦ hv (IsIrreducible.eq_zero_of_matrixCoefficient_eq_zero hl0 h0)

include h in
/-- **Irreducible square-integrable representations are unitary.** Let `ρ` be an irreducible complex
representation of `G` that is square-integrable modulo a normal subgroup `Z`, for a right-invariant
measure on `G ⧸ Z` that is positive on open sets. If the compact open subgroups of `G` of
pro-order invertible in `ℂ` form a neighbourhood basis of `1`, as they do in every locally profinite
group, then `ρ` carries a positive definite invariant Hermitian form. -/
theorem exists_isInvariantSesqForm_isPosSemidef_apply_self_ne_zero [Z.Normal] [MeasurableMul G]
    [μ.IsMulRightInvariant] [μ.IsOpenPosMeasure] [ρ.IsIrreducible]
    (hG : HasCofinalUnitProOrder ℂ G) :
    ∃ H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ,
      IsInvariantSesqForm ρ H ∧ H.IsPosSemidef ∧ ∀ v, v ≠ 0 → H v v ≠ 0 := by
  have := h.toIsSmooth
  have : Nontrivial V := IsIrreducible.nontrivial ‹_›
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨l, hl, hlv⟩ := ρ.exists_mem_smoothVectors_dual_apply_ne_zero hG hv
  exact ⟨h.coeffForm hl, h.isInvariantSesqForm_coeffForm _, h.isPosSemidef_coeffForm _,
    fun w hw ↦ h.coeffForm_apply_self_ne_zero hl (fun h0 ↦ hlv (by simp [h0])) hw⟩

end IsIotaSquareIntegrableMod

end Representation
