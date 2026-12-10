/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import TauCeti.RepresentationTheory.Continuous.Unitary.Basic

/-!
# The formal degree of a unitary representation

Let `π` be a unitary representation of a group `G` on a Hilbert space `V`, and `μ` a measure on
`G` (in practice a Haar measure). A real number `d > 0` is a *formal degree* of `π` for `μ` when
every matrix coefficient is square integrable with

`∫ |⟪π(g) v, w⟫|² dμ(g) = ‖v‖² ‖w‖² / d`

(`ContRepresentation.HasFormalDegree`). For a square-integrable irreducible unitary representation
of a unimodular locally compact group this is the content of Schur orthogonality, and `d` is the
formal degree `d_π` of `π` relative to `μ`. The constant is unique once `V ≠ 0`
(`ContRepresentation.HasFormalDegree.unique`), so `ContRepresentation.formalDegree π μ` is a
well-defined number (`ContRepresentation.HasFormalDegree.formalDegree_eq`), set to `0` when `π`
has no formal degree for `μ`. Rescaling the measure by `c > 0` divides the formal degree by `c`
(`ContRepresentation.HasFormalDegree.smul_measure`,
`ContRepresentation.formalDegree_smul_measure`).

A nonzero finite-dimensional unitary representation, continuous in the operator norm, has no formal
degree for a measure of infinite total mass: summing `|⟪π(g) v, e_i⟫|²` over an orthonormal basis
`e` gives the constant `‖v‖²`, whose integral is infinite
(`ContRepresentation.not_hasFormalDegree_of_measure_univ_eq_top`). In particular, for a Haar measure
on a noncompact locally compact group, no such representation, for instance a unitary character of
`ℝ`, has a formal degree (`ContRepresentation.not_hasFormalDegree_of_noncompactSpace`). For a
compact group and normalized Haar measure, every finite-dimensional irreducible unitary
representation has formal degree its dimension
(`TauCeti/RepresentationTheory/Compact/FormalDegree/Basic.lean`).

## Main definitions

* `ContRepresentation.HasFormalDegree π μ d`: `d > 0` and
  `∫ |⟪π(g) v, w⟫|² dμ = ‖v‖² ‖w‖² / d` for all `v, w`.
* `ContRepresentation.formalDegree π μ`: the formal degree, or `0` if there is none.

## Main statements

* `ContRepresentation.HasFormalDegree.unique`: the formal degree is unique when `V ≠ 0`;
  `ContRepresentation.HasFormalDegree.eq_of_lintegral_enorm_inner_sq_eq` reads it off a single
  coefficient of nonzero vectors.
* `ContRepresentation.HasFormalDegree.formalDegree_eq`: `formalDegree π μ = d`.
* `ContRepresentation.formalDegree_pos_iff`: `formalDegree π μ > 0` exactly when `π` has a formal
  degree for `μ`.
* `ContRepresentation.HasFormalDegree.smul_measure`: for `c > 0`, the formal degree for `c μ` is
  `d / c`; `ContRepresentation.formalDegree_smul_measure` is the same law for `formalDegree`.
* `ContRepresentation.not_hasFormalDegree_of_measure_univ_eq_top`,
  `ContRepresentation.not_hasFormalDegree_of_noncompactSpace`: finite-dimensional nonzero unitary
  representations have no formal degree for measures of infinite mass, in particular for Haar
  measures on noncompact groups.

## References

* Goodman–de la Harpe–Jones, *Coxeter Graphs and Towers of Algebras*, §3.3, pp. 142–148
  (square-integrable representations and their formal degrees).
-/

public section

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace ContRepresentation

variable {𝕜 G V : Type*} [RCLike 𝕜] [Group G] [MeasurableSpace G]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]

/-- `d` is a **formal degree** of the representation `π` for the measure `μ` on `G`: `d > 0` and
every matrix coefficient satisfies `∫ |⟪π(g) v, w⟫|² dμ(g) = ‖v‖² ‖w‖² / d`. -/
structure HasFormalDegree (π : ContRepresentation 𝕜 G V) (μ : Measure G) (d : ℝ) : Prop where
  /-- A formal degree is positive. -/
  pos : 0 < d
  /-- The orthogonality relation `∫ |⟪π(g) v, w⟫|² dμ(g) = ‖v‖² ‖w‖² / d`. -/
  lintegral_enorm_inner_sq (v w : V) :
    ∫⁻ g, ‖⟪π g v, w⟫_𝕜‖ₑ ^ 2 ∂μ = ENNReal.ofReal (‖v‖ ^ 2 * ‖w‖ ^ 2 / d)

variable {π : ContRepresentation 𝕜 G V} {μ : Measure G} {d d' : ℝ}

namespace HasFormalDegree

/-- The matrix coefficients of a representation with a formal degree are square integrable. -/
theorem lintegral_enorm_inner_sq_lt_top (h : HasFormalDegree π μ d) (v w : V) :
    ∫⁻ g, ‖⟪π g v, w⟫_𝕜‖ₑ ^ 2 ∂μ < ∞ := by
  rw [h.lintegral_enorm_inner_sq]
  exact ENNReal.ofReal_lt_top

/-- The formal degree is determined by a single coefficient of nonzero vectors: if
`∫ |⟪π(g) v, w⟫|² dμ = ‖v‖² ‖w‖² / d'` for some `v, w ≠ 0` and `d' > 0`, then `d = d'`. -/
theorem eq_of_lintegral_enorm_inner_sq_eq (h : HasFormalDegree π μ d) {v w : V} (hv : v ≠ 0)
    (hw : w ≠ 0) (hd' : 0 < d')
    (heq : ∫⁻ g, ‖⟪π g v, w⟫_𝕜‖ₑ ^ 2 ∂μ = ENNReal.ofReal (‖v‖ ^ 2 * ‖w‖ ^ 2 / d')) : d = d' := by
  have hvw : 0 < ‖v‖ ^ 2 * ‖w‖ ^ 2 := by positivity
  rw [h.lintegral_enorm_inner_sq, ENNReal.ofReal_eq_ofReal_iff (div_pos hvw h.pos).le
    (div_pos hvw hd').le, div_eq_div_iff h.pos.ne' hd'.ne'] at heq
  exact mul_left_cancel₀ hvw.ne' heq.symm

/-- **Uniqueness of the formal degree** on a nonzero space. -/
theorem unique [Nontrivial V] (h : HasFormalDegree π μ d) (h' : HasFormalDegree π μ d') :
    d = d' := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  exact h.eq_of_lintegral_enorm_inner_sq_eq hv hv h'.pos (h'.lintegral_enorm_inner_sq v v)

/-- **Haar rescaling**: if `π` has formal degree `d` for `μ`, then it has formal degree `d / c` for
`c μ`, `c > 0`. -/
theorem smul_measure (h : HasFormalDegree π μ d) {c : ℝ} (hc : 0 < c) :
    HasFormalDegree π (ENNReal.ofReal c • μ) (d / c) where
  pos := div_pos h.pos hc
  lintegral_enorm_inner_sq v w := by
    rw [lintegral_smul_measure, h.lintegral_enorm_inner_sq, smul_eq_mul,
      ← ENNReal.ofReal_mul hc.le]
    congr 1
    field_simp

end HasFormalDegree

open Classical in
/-- The **formal degree** of `π` for `μ`: the constant `d` of `ContRepresentation.HasFormalDegree`
when it exists (it is unique when `V ≠ 0`), and `0` otherwise. -/
noncomputable def formalDegree (π : ContRepresentation 𝕜 G V) (μ : Measure G) : ℝ :=
  if h : ∃ d, HasFormalDegree π μ d then h.choose else 0

open Classical in
/-- Unfolding lemma for `ContRepresentation.formalDegree`. -/
theorem formalDegree_def (π : ContRepresentation 𝕜 G V) (μ : Measure G) :
    formalDegree π μ = if h : ∃ d, HasFormalDegree π μ d then h.choose else 0 :=
  (rfl)

/-- If `π` has a formal degree for `μ`, then `formalDegree π μ` is one. -/
theorem HasFormalDegree.hasFormalDegree_formalDegree (h : HasFormalDegree π μ d) :
    HasFormalDegree π μ (formalDegree π μ) := by
  rw [formalDegree_def]
  split_ifs with hex
  · exact hex.choose_spec
  · exact absurd ⟨d, h⟩ hex

/-- On a nonzero space, `formalDegree π μ` is the formal degree `d` of `π`. -/
theorem HasFormalDegree.formalDegree_eq [Nontrivial V] (h : HasFormalDegree π μ d) :
    formalDegree π μ = d := by
  rw [formalDegree_def]
  split_ifs with hex
  · exact hex.choose_spec.unique h
  · exact absurd ⟨d, h⟩ hex

/-- Without a formal degree, `formalDegree π μ = 0`. -/
theorem formalDegree_eq_zero (h : ∀ d, ¬HasFormalDegree π μ d) : formalDegree π μ = 0 := by
  rw [formalDegree_def]
  split_ifs with hex
  · exact absurd hex.choose_spec (h _)
  · rfl

/-- The formal degree is nonnegative. -/
theorem formalDegree_nonneg : 0 ≤ formalDegree π μ := by
  by_cases hex : ∃ d, HasFormalDegree π μ d
  · exact hex.choose_spec.hasFormalDegree_formalDegree.pos.le
  · exact (formalDegree_eq_zero (not_exists.1 hex)).ge

/-- The formal degree is positive exactly when `π` has a formal degree for `μ`. -/
theorem formalDegree_pos_iff : 0 < formalDegree π μ ↔ ∃ d, HasFormalDegree π μ d := by
  refine ⟨fun h ↦ ?_, fun ⟨_, h⟩ ↦ h.hasFormalDegree_formalDegree.pos⟩
  by_contra hex
  exact h.ne' (formalDegree_eq_zero (not_exists.1 hex))

/-- **Haar rescaling** of `formalDegree`: on a nonzero space, the formal degree for `c μ`, `c > 0`,
is the formal degree for `μ` divided by `c` (both sides are `0` when there is none). -/
theorem formalDegree_smul_measure [Nontrivial V] {c : ℝ} (hc : 0 < c) :
    formalDegree π (ENNReal.ofReal c • μ) = formalDegree π μ / c := by
  by_cases hex : ∃ d, HasFormalDegree π μ d
  · obtain ⟨d, h⟩ := hex
    rw [h.formalDegree_eq, (h.smul_measure hc).formalDegree_eq]
  · rw [formalDegree_eq_zero (not_exists.1 hex), zero_div]
    refine formalDegree_eq_zero fun d h ↦ hex ⟨d / c⁻¹, ?_⟩
    simpa [smul_smul, ← ENNReal.ofReal_mul (inv_pos.2 hc).le, inv_mul_cancel₀ hc.ne'] using
      h.smul_measure (inv_pos.2 hc)

/-- **Finite-dimensional representations have no formal degree for infinite measures.** A
nonzero finite-dimensional unitary representation, continuous in the operator norm, has no formal
degree for a measure of infinite total mass: over an orthonormal basis `e`,
`∑ |⟪π(g) v, e_i⟫|² = ‖v‖²` is constant. -/
theorem not_hasFormalDegree_of_measure_univ_eq_top [TopologicalSpace G] [OpensMeasurableSpace G]
    [FiniteDimensional 𝕜 V] [Nontrivial V] (hπ : Continuous π) (hunitary : IsUnitary π)
    (hμ : μ univ = ∞) (d : ℝ) : ¬HasFormalDegree π μ d := by
  intro h
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  let b := stdOrthonormalBasis 𝕜 V
  have hsum (g : G) : ∑ i, ‖⟪π g v, b i⟫_𝕜‖ₑ ^ 2 = ENNReal.ofReal (‖v‖ ^ 2) := by
    simp_rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by positivity, b.sum_sq_norm_inner_left,
      (isUnitary_iff_norm_map π).1 hunitary]
  have hmeas (i) : AEMeasurable (fun g ↦ ‖⟪π g v, b i⟫_𝕜‖ₑ ^ 2) μ := by
    have hc : Continuous fun g ↦ ‖⟪π g v, b i⟫_𝕜‖ := by fun_prop
    simp_rw [← ofReal_norm]
    exact (hc.measurable.ennreal_ofReal.pow_const 2).aemeasurable
  have htop : ∫⁻ g, ∑ i, ‖⟪π g v, b i⟫_𝕜‖ₑ ^ 2 ∂μ = ∞ := by
    simp_rw [hsum]
    rw [lintegral_const, hμ, ENNReal.mul_top]
    exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
  rw [lintegral_finsetSum' _ fun i _ ↦ hmeas i] at htop
  exact (ENNReal.sum_lt_top.2 fun i _ ↦ h.lintegral_enorm_inner_sq_lt_top v (b i)).ne htop

/-- **Finite-dimensional representations of noncompact groups have no formal degree.** For a Haar
measure on a noncompact locally compact group, a nonzero finite-dimensional unitary representation,
continuous in the operator norm, has no formal degree. -/
theorem not_hasFormalDegree_of_noncompactSpace [TopologicalSpace G] [IsTopologicalGroup G]
    [BorelSpace G] [WeaklyLocallyCompactSpace G] [NoncompactSpace G] [μ.IsHaarMeasure]
    [FiniteDimensional 𝕜 V] [Nontrivial V] (hπ : Continuous π) (hunitary : IsUnitary π) (d : ℝ) :
    ¬HasFormalDegree π μ d :=
  not_hasFormalDegree_of_measure_univ_eq_top hπ hunitary (measure_univ_of_isMulLeftInvariant μ) d

end ContRepresentation
