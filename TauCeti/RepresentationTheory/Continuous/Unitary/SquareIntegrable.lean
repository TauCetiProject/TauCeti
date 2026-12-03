/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.OpenPos
public import TauCeti.RepresentationTheory.Continuous.Irreducible
public import TauCeti.RepresentationTheory.Continuous.Unitary.FormalDegree
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.LIntegral
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.RepresentationTheory.Continuous.Unitary.Schur.Basic

/-!
# Square-integrable irreducible representations have a formal degree

Let `π` be a strongly continuous, topologically irreducible unitary representation of a group `G`
on a complex Hilbert space `V`, and let `μ` be a left-invariant and inversion-invariant measure on
`G` (a Haar measure of a unimodular group), positive on open sets. Suppose that some nonzero vector
`w₀` has square-integrable coefficients: `∫ |⟪π(g) v, w₀⟫|² dμ(g) < ∞` for every `v`. Then `π` has
a formal degree for `μ` (`ContRepresentation.IsTopologicallyIrreducible.exists_hasFormalDegree`):
there is `d > 0` with `∫ |⟪π(g) v, w⟫|² dμ(g) = ‖v‖² ‖w‖² / d` for **all** `v, w`. This is Schur
orthogonality for square-integrable representations, from which
`TauCeti/RepresentationTheory/Continuous/Unitary/Schur/Orthogonality.lean` derives the coefficient
isometries and the polarized relations.

The proof:

* The integral `∫ |⟪π(g) v, w⟫|² dμ` is symmetric in `v` and `w`, by unitarity and the inversion
  invariance of `μ` (`ContRepresentation.IsUnitary.lintegral_enorm_inner_sq_comm`), and does not
  change when `w` is replaced by `π(h) w`, by left invariance
  (`ContRepresentation.IsUnitary.lintegral_enorm_inner_map_right_sq`), hence also when `v` is
  replaced by `π(h) v`.
* If all coefficients `w ↦ ⟪π(·) v, w⟫` of `v` are square integrable, then the coefficient map
  `T : V → L²(μ)` (`ContRepresentation.coeffLp`) is bounded by the closed graph theorem (an
  `L²`-convergent sequence converges almost everywhere along a subsequence). As `T(π(h) w)` is a
  left translate of `T w`, the operator `T† T` commutes with `π`, so it is a scalar `c` by Schur's
  lemma (`ContRepresentation.IsTopologicallyIrreducible.exists_eq_smul_one`), and
  `∫ |⟪π(g) v, w⟫|² dμ = c ‖w‖²`
  (`ContRepresentation.IsTopologicallyIrreducible.exists_lintegral_enorm_inner_sq_eq`).
* The vectors `v` with all coefficients square integrable form an invariant subspace `D`
  (`ContRepresentation.squareIntegrableVectors`,
  `ContRepresentation.IsUnitary.map_mem_squareIntegrableVectors`) containing `w₀`. Comparing the
  scalars of `v ∈ D` and `w₀` through the symmetry gives `∫ |⟪π(g) v, w⟫|² dμ = C ‖v‖² ‖w‖²` for
  `v ∈ D` with one constant `C`, so by Fatou's lemma `D` is closed, and by irreducibility `D = V`
  (`ContRepresentation.IsTopologicallyIrreducible.squareIntegrableVectors_eq_top`). The constant is
  positive because the coefficient of `w₀` with itself is continuous and nonzero at `1`.

The subspace `D`, its invariance and the coefficient map make sense over any `RCLike` field; Schur's
lemma, and so everything after it, needs complex scalars.

## Main definitions

* `ContRepresentation.squareIntegrableVectors π μ`: the vectors all of whose matrix coefficients lie
  in `L²(μ)`.
* `ContRepresentation.coeffLp`: the coefficient map `w ↦ ⟪π(·) v, w⟫ : V → L²(μ)` of a
  square-integrable vector `v`.

## Main statements

* `ContRepresentation.IsUnitary.map_mem_squareIntegrableVectors`: the square-integrable vectors are
  invariant.
* `ContRepresentation.IsTopologicallyIrreducible.squareIntegrableVectors_eq_top`: if an irreducible
  unitary representation has one nonzero square-integrable vector, every vector is
  square integrable.
* `ContRepresentation.IsTopologicallyIrreducible.exists_lintegral_enorm_inner_sq_eq`: if every
  coefficient `⟪π(·) v, w⟫` of a fixed `v` is square integrable, its square norm is `c ‖w‖²`.
* `ContRepresentation.IsTopologicallyIrreducible.exists_hasFormalDegree`: **Schur orthogonality**,
  a square-integrable irreducible unitary representation has a formal degree.

## References

* Goodman–de la Harpe–Jones, *Coxeter Graphs and Towers of Algebras*, §3.3, pp. 142–148
  (square-integrable representations and their formal degrees).
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace ContRepresentation

section RCLike

variable {𝕜 G V : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] {π : ContRepresentation 𝕜 G V} {μ : Measure G}

/-- For a strongly continuous representation, a matrix coefficient lies in `L²(μ)` exactly when
the integral of its square norm is finite. -/
theorem memLp_inner_two_iff [OpensMeasurableSpace G] (hπ : ∀ v, Continuous fun g ↦ π g v)
    (v w : V) :
    MemLp (fun g ↦ ⟪π g v, w⟫_𝕜) 2 μ ↔ ∫⁻ g, ‖⟪π g v, w⟫_𝕜‖ₑ ^ 2 ∂μ < ∞ := by
  have hm : AEStronglyMeasurable (fun g ↦ ⟪π g v, w⟫_𝕜) μ :=
    ((hπ v).inner continuous_const).aestronglyMeasurable
  have key := eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (μ := μ) two_ne_zero
    ENNReal.ofNat_ne_top hm
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two] at key
  exact ⟨fun h ↦ key.1 h.eLpNorm_lt_top, fun h ↦ memLp_iff.2 (key.2 h)⟩

namespace IsUnitary

omit [TopologicalSpace G] in
/-- **Symmetry of the square-integrability integral**: for a unitary representation and an
inversion-invariant measure, `∫ |⟪π(g) v, w⟫|² dμ = ∫ |⟪π(g) w, v⟫|² dμ`. -/
theorem lintegral_enorm_inner_sq_comm [MeasurableInv G] [μ.IsInvInvariant] (hu : π.IsUnitary)
    (v w : V) :
    ∫⁻ g, ‖⟪π g v, w⟫_𝕜‖ₑ ^ 2 ∂μ = ∫⁻ g, ‖⟪π g w, v⟫_𝕜‖ₑ ^ 2 ∂μ := by
  rw [← lintegral_inv_eq_self (μ := μ) fun g ↦ ‖⟪π g w, v⟫_𝕜‖ₑ ^ 2]
  refine lintegral_congr fun g ↦ ?_
  rw [hu.inner_map_left, ← ofReal_norm, ← ofReal_norm, norm_inner_symm]

omit [TopologicalSpace G] in
/-- For a unitary representation and a left-invariant measure,
`∫ |⟪π(g) v, π(h) w⟫|² dμ = ∫ |⟪π(g) v, w⟫|² dμ`. -/
theorem lintegral_enorm_inner_map_right_sq [MeasurableMul G] [μ.IsMulLeftInvariant]
    (hu : π.IsUnitary) (h : G) (v w : V) :
    ∫⁻ g, ‖⟪π g v, π h w⟫_𝕜‖ₑ ^ 2 ∂μ = ∫⁻ g, ‖⟪π g v, w⟫_𝕜‖ₑ ^ 2 ∂μ := by
  rw [← lintegral_mul_left_eq_self (fun g ↦ ‖⟪π g v, w⟫_𝕜‖ₑ ^ 2) h⁻¹]
  refine lintegral_congr fun g ↦ ?_
  rw [hu.inner_map_right, map_mul, mul_apply_eq_comp]

omit [TopologicalSpace G] in
/-- For a unitary representation and a left-invariant, inversion-invariant measure,
`∫ |⟪π(g) π(h) v, w⟫|² dμ = ∫ |⟪π(g) v, w⟫|² dμ`. -/
theorem lintegral_enorm_inner_map_left_sq [MeasurableMul G] [MeasurableInv G]
    [μ.IsMulLeftInvariant] [μ.IsInvInvariant] (hu : π.IsUnitary) (h : G) (v w : V) :
    ∫⁻ g, ‖⟪π g (π h v), w⟫_𝕜‖ₑ ^ 2 ∂μ = ∫⁻ g, ‖⟪π g v, w⟫_𝕜‖ₑ ^ 2 ∂μ := by
  rw [hu.lintegral_enorm_inner_sq_comm, hu.lintegral_enorm_inner_map_right_sq,
    hu.lintegral_enorm_inner_sq_comm]

end IsUnitary

/-- The **square-integrable vectors** of `π` for `μ`: the vectors `v` all of whose matrix
coefficients `g ↦ ⟪π(g) v, w⟫` lie in `L²(μ)`. They form a subspace. -/
def squareIntegrableVectors (π : ContRepresentation 𝕜 G V) (μ : Measure G) : Submodule 𝕜 V where
  carrier := {v | ∀ w, MemLp (fun g ↦ ⟪π g v, w⟫_𝕜) 2 μ}
  add_mem' {a b} ha hb w := by
    have h := (ha w).add (hb w)
    simp only [map_add, inner_add_left]
    exact h
  zero_mem' w := by
    simp only [map_zero, inner_zero_left]
    exact MemLp.zero'
  smul_mem' c a ha w := by
    have h := (ha w).const_mul (conj c)
    simp only [map_smul, inner_smul_left]
    exact h

omit [TopologicalSpace G] in
/-- Membership in `ContRepresentation.squareIntegrableVectors`. -/
@[simp]
theorem mem_squareIntegrableVectors {v : V} :
    v ∈ π.squareIntegrableVectors μ ↔ ∀ w, MemLp (fun g ↦ ⟪π g v, w⟫_𝕜) 2 μ :=
  Iff.rfl

/-- For a strongly continuous representation, `v` is square integrable exactly when
`∫ |⟪π(g) v, w⟫|² dμ < ∞` for every `w`. -/
theorem mem_squareIntegrableVectors_iff_lintegral_lt_top [OpensMeasurableSpace G]
    (hπ : ∀ v, Continuous fun g ↦ π g v) {v : V} :
    v ∈ π.squareIntegrableVectors μ ↔ ∀ w, ∫⁻ g, ‖⟪π g v, w⟫_𝕜‖ₑ ^ 2 ∂μ < ∞ :=
  forall_congr' fun w ↦ memLp_inner_two_iff hπ v w

/-- The **coefficient map** `w ↦ ⟪π(·) v, w⟫` of a square-integrable vector `v`, into `L²(μ)`. -/
noncomputable def coeffLp {v : V} (hv : v ∈ π.squareIntegrableVectors μ) :
    V →ₗ[𝕜] Lp 𝕜 2 μ where
  toFun w := (hv w).toLp _
  map_add' w₁ w₂ := by
    simp only [inner_add_right]
    exact MemLp.toLp_add (hv w₁) (hv w₂)
  map_smul' c w := by
    simp only [inner_smul_right, RingHom.id_apply]
    exact MemLp.toLp_const_smul c (hv w)

omit [TopologicalSpace G] in
/-- `coeffLp hv w` is `g ↦ ⟪π g v, w⟫` as an element of `L²(μ)`. -/
theorem coeffLp_apply {v : V} (hv : v ∈ π.squareIntegrableVectors μ) (w : V) :
    coeffLp hv w = (mem_squareIntegrableVectors.1 hv w).toLp _ :=
  (rfl)

omit [TopologicalSpace G] in
/-- `coeffLp hv w` is the class of `g ↦ ⟪π g v, w⟫`. -/
theorem coeFn_coeffLp {v : V} (hv : v ∈ π.squareIntegrableVectors μ) (w : V) :
    coeffLp hv w =ᵐ[μ] fun g ↦ ⟪π g v, w⟫_𝕜 :=
  MemLp.coeFn_toLp (hv w)

omit [TopologicalSpace G] in
/-- The coefficient map of a square-integrable vector is continuous, by the closed graph theorem:
an `L²`-convergent sequence converges almost everywhere along a subsequence. -/
theorem continuous_coeffLp [CompleteSpace V] {v : V}
    (hv : v ∈ π.squareIntegrableVectors μ) :
    Continuous (coeffLp hv) := by
  refine (coeffLp hv).continuous_of_seq_closed_graph fun u x y hu hy ↦ ?_
  obtain ⟨ns, hns, hlim⟩ := (tendstoInMeasure_of_tendsto_Lp hy).exists_seq_tendsto_ae
  have hall : ∀ᵐ g ∂μ, ∀ n, (coeffLp hv (u n) : G → 𝕜) g = ⟪π g v, u n⟫_𝕜 :=
    ae_all_iff.2 fun n ↦ coeFn_coeffLp hv (u n)
  refine Lp.ext ?_
  filter_upwards [hlim, hall, coeFn_coeffLp hv x] with g hg hgn hgx
  rw [hgx]
  refine tendsto_nhds_unique hg ?_
  simp only [Function.comp_apply, hgn]
  exact tendsto_const_nhds.inner (hu.comp hns.tendsto_atTop)

omit [TopologicalSpace G] in
/-- For a left-invariant measure, the coefficient map intertwines `π` with left translations, so
it preserves the inner products of translates. -/
theorem inner_coeffLp_map [MeasurableMul G] [μ.IsMulLeftInvariant] (hu : π.IsUnitary)
    {v : V} (hv : v ∈ π.squareIntegrableVectors μ) (h : G) (a b : V) :
    ⟪coeffLp hv (π h a), coeffLp hv (π h b)⟫_𝕜 = ⟪coeffLp hv a, coeffLp hv b⟫_𝕜 := by
  have hinner (a b : V) :
      ⟪coeffLp hv a, coeffLp hv b⟫_𝕜 = ∫ g, ⟪⟪π g v, a⟫_𝕜, ⟪π g v, b⟫_𝕜⟫_𝕜 ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_coeffLp hv a, coeFn_coeffLp hv b] with g ha hb
    rw [ha, hb]
  rw [hinner, hinner, ← integral_mul_left_eq_self (fun g ↦ ⟪⟪π g v, a⟫_𝕜, ⟪π g v, b⟫_𝕜⟫_𝕜) h⁻¹]
  refine integral_congr_ae (.of_forall fun g ↦ ?_)
  simp only [hu.inner_map_right, map_mul, mul_apply_eq_comp]

/-- For a strongly continuous unitary representation and a left-invariant, inversion-invariant
measure, the square-integrable vectors are invariant. -/
theorem IsUnitary.map_mem_squareIntegrableVectors [OpensMeasurableSpace G] [MeasurableMul G]
    [MeasurableInv G] [μ.IsMulLeftInvariant] [μ.IsInvInvariant] (hu : π.IsUnitary)
    (hπ : ∀ v, Continuous fun g ↦ π g v) (h : G) {v : V} (hv : v ∈ π.squareIntegrableVectors μ) :
    π h v ∈ π.squareIntegrableVectors μ :=
  (mem_squareIntegrableVectors_iff_lintegral_lt_top hπ).2 fun w ↦ by
    rw [hu.lintegral_enorm_inner_map_left_sq h v w]
    exact (mem_squareIntegrableVectors_iff_lintegral_lt_top hπ).1 hv w

/-- If the square-integrable vectors `v` satisfy `∫ |⟪π(g) v, w⟫|² dμ = C ‖v‖² ‖w‖²`, then they
form a closed subspace, by Fatou's lemma. -/
private theorem isClosed_squareIntegrableVectors [OpensMeasurableSpace G]
    (hπ : ∀ v, Continuous fun g ↦ π g v) {C : ℝ}
    (hC : ∀ v ∈ π.squareIntegrableVectors μ, ∀ w,
      ∫⁻ g, ‖⟪π g v, w⟫_𝕜‖ₑ ^ 2 ∂μ = ENNReal.ofReal (C * ‖v‖ ^ 2 * ‖w‖ ^ 2)) :
    IsClosed (π.squareIntegrableVectors μ : Set V) := by
  refine IsSeqClosed.isClosed fun u v hu hlim ↦
    (mem_squareIntegrableVectors_iff_lintegral_lt_top hπ).2 fun w ↦ ?_
  have hpt (g : G) : Tendsto (fun n ↦ ‖⟪π g (u n), w⟫_𝕜‖ₑ ^ 2) atTop
      (𝓝 (‖⟪π g v, w⟫_𝕜‖ₑ ^ 2)) :=
    ((ENNReal.continuous_pow 2).tendsto _).comp
      ((((π g).continuous.tendsto v).comp hlim).inner tendsto_const_nhds).eNorm
  have hmeas (n : ℕ) : AEMeasurable (fun g ↦ ‖⟪π g (u n), w⟫_𝕜‖ₑ ^ 2) μ :=
    ((ENNReal.continuous_pow 2).comp
      ((hπ (u n)).inner continuous_const).eNorm).measurable.aemeasurable
  have hlimint : Tendsto (fun n ↦ ∫⁻ g, ‖⟪π g (u n), w⟫_𝕜‖ₑ ^ 2 ∂μ) atTop
      (𝓝 (ENNReal.ofReal (C * ‖v‖ ^ 2 * ‖w‖ ^ 2))) := by
    simp only [fun n ↦ hC (u n) (hu n) w]
    exact ENNReal.tendsto_ofReal
      ((tendsto_const_nhds.mul (((continuous_norm.tendsto v).comp hlim).pow 2)).mul
        tendsto_const_nhds)
  calc ∫⁻ g, ‖⟪π g v, w⟫_𝕜‖ₑ ^ 2 ∂μ
      = ∫⁻ g, liminf (fun n ↦ ‖⟪π g (u n), w⟫_𝕜‖ₑ ^ 2) atTop ∂μ :=
        lintegral_congr fun g ↦ (hpt g).liminf_eq.symm
    _ ≤ liminf (fun n ↦ ∫⁻ g, ‖⟪π g (u n), w⟫_𝕜‖ₑ ^ 2 ∂μ) atTop := lintegral_liminf_le' hmeas
    _ = ENNReal.ofReal (C * ‖v‖ ^ 2 * ‖w‖ ^ 2) := hlimint.liminf_eq
    _ < ∞ := ENNReal.ofReal_lt_top

end RCLike

section Complex

variable {G V : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] {π : ContRepresentation ℂ G V} {μ : Measure G}

namespace IsTopologicallyIrreducible

variable [CompleteSpace V]

omit [TopologicalSpace G] in
/-- If `v` is a square-integrable vector of an irreducible unitary representation, for a
left-invariant measure, then `∫ |⟪π(g) v, w⟫|² dμ = c ‖w‖²` for a constant `c ≥ 0`: the coefficient
map `T : w ↦ ⟪π(·) v, w⟫` is bounded, and `T† T` commutes with `π`, so it is a scalar by Schur's
lemma. -/
theorem exists_lintegral_enorm_inner_sq_eq [MeasurableMul G] [μ.IsMulLeftInvariant]
    (hirr : π.IsTopologicallyIrreducible) (hu : π.IsUnitary) {v : V}
    (hv : v ∈ π.squareIntegrableVectors μ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ w, ∫⁻ g, ‖⟪π g v, w⟫_ℂ‖ₑ ^ 2 ∂μ = ENNReal.ofReal (c * ‖w‖ ^ 2) := by
  let T : V →L[ℂ] Lp ℂ 2 μ := ⟨coeffLp hv, continuous_coeffLp hv⟩
  set S : V →L[ℂ] V := ContinuousLinearMap.adjoint T ∘L T
  have hS (a b : V) : ⟪S a, b⟫_ℂ = ⟪T a, T b⟫_ℂ := by
    simp only [S, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]
  have hcomm (h : G) : π h * S = S * π h := by
    ext a : 1
    refine ext_inner_right ℂ fun b ↦ ?_
    simp only [mul_apply_eq_comp]
    have hinv : π h⁻¹ (π h a) = a := by
      simpa only [inv_inv] using ContRepresentation.apply_inv_apply _ _ π h⁻¹ a
    have := inner_coeffLp_map hu hv h⁻¹ (π h a) b
    rw [hinv] at this
    rw [hu.inner_map_left, hS, hS]
    exact this
  obtain ⟨c, hc⟩ := hirr.exists_eq_smul_one hu hcomm
  have hnorm (w : V) : ‖T w‖ ^ 2 = c.re * ‖w‖ ^ 2 := by
    have h1 : ((‖T w‖ ^ 2 : ℝ) : ℂ) = ⟪S w, w⟫_ℂ := by
      rw [hS, inner_self_eq_norm_sq_to_K]
      simp
    rw [hc] at h1
    simp only [smul_apply, one_apply_eq_self, inner_smul_left,
      inner_self_eq_norm_sq_to_K] at h1
    simpa [Complex.conj_re, ← Complex.ofReal_pow] using congrArg Complex.re h1
  refine ⟨c.re, ?_, fun w ↦ ?_⟩
  · -- `c.re ≥ 0`, tested on a nonzero vector.
    have := hirr.nontrivial
    obtain ⟨w, hw⟩ := exists_ne (0 : V)
    have hw2 : 0 < ‖w‖ ^ 2 := by positivity
    nlinarith [sq_nonneg ‖T w‖, hnorm w]
  · rw [← TauCeti.eLpNorm_two_sq_eq_lintegral (hv w).aestronglyMeasurable, ← hnorm,
      ContinuousLinearMap.coe_mk', coeffLp_apply, Lp.norm_toLp,
      ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hv w).eLpNorm_ne_top]

omit [TopologicalSpace G] in
/-- On the square-integrable vectors, `∫ |⟪π(g) v, w⟫|² dμ = C ‖v‖² ‖w‖²` with the constant
`C = c₀ / ‖w₀‖²` of one nonzero square-integrable vector `w₀`: compare the scalars of
`exists_lintegral_enorm_inner_sq_eq` for `v` and `w₀` through the symmetry. -/
private theorem lintegral_enorm_inner_sq_eq_of_mem [MeasurableMul G] [MeasurableInv G]
    [μ.IsMulLeftInvariant] [μ.IsInvInvariant] (hirr : π.IsTopologicallyIrreducible)
    (hu : π.IsUnitary) {w₀ : V} (hw₀ : w₀ ≠ 0) {c₀ : ℝ} (hc₀ : 0 ≤ c₀)
    (hb₀ : ∀ w, ∫⁻ g, ‖⟪π g w₀, w⟫_ℂ‖ₑ ^ 2 ∂μ = ENNReal.ofReal (c₀ * ‖w‖ ^ 2))
    {v : V} (hv : v ∈ π.squareIntegrableVectors μ) (w : V) :
    ∫⁻ g, ‖⟪π g v, w⟫_ℂ‖ₑ ^ 2 ∂μ = ENNReal.ofReal (c₀ / ‖w₀‖ ^ 2 * ‖v‖ ^ 2 * ‖w‖ ^ 2) := by
  obtain ⟨c, hc, hb⟩ := hirr.exists_lintegral_enorm_inner_sq_eq hu hv
  have hcw := (hb w₀).symm.trans ((hu.lintegral_enorm_inner_sq_comm v w₀).trans (hb₀ v))
  rw [ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)] at hcw
  rw [hb w]
  congr 1
  have : c = c₀ / ‖w₀‖ ^ 2 * ‖v‖ ^ 2 := by
    field_simp
    linarith
  rw [this]

/-- If a strongly continuous, topologically irreducible unitary representation has one nonzero
square-integrable vector, for a left-invariant, inversion-invariant measure, then every vector is
square integrable: the square-integrable vectors form a closed invariant subspace. -/
theorem squareIntegrableVectors_eq_top [OpensMeasurableSpace G] [MeasurableMul G]
    [MeasurableInv G] [μ.IsMulLeftInvariant] [μ.IsInvInvariant]
    (hirr : π.IsTopologicallyIrreducible) (hu : π.IsUnitary) (hπ : ∀ v, Continuous fun g ↦ π g v)
    {w₀ : V} (hw₀ : w₀ ≠ 0) (hw₀D : w₀ ∈ π.squareIntegrableVectors μ) :
    π.squareIntegrableVectors μ = ⊤ := by
  obtain ⟨c₀, hc₀, hb₀⟩ := hirr.exists_lintegral_enorm_inner_sq_eq hu hw₀D
  rcases (π.isTopologicallyIrreducible_iff_forall_closed_invariant.1 hirr).2 _
      (isClosed_squareIntegrableVectors hπ fun v hv w ↦
        lintegral_enorm_inner_sq_eq_of_mem hirr hu hw₀ hc₀ hb₀ hv w)
      fun h _ hv ↦ hu.map_mem_squareIntegrableVectors hπ h hv with h | h
  · exact absurd (h ▸ hw₀D) (by simpa only [Submodule.mem_bot] using hw₀)
  · exact h

/-- **Schur orthogonality for square-integrable representations.** Let `π` be a strongly
continuous, topologically irreducible unitary representation of `G` on a complex Hilbert space,
and `μ` a left-invariant, inversion-invariant measure on `G`, positive on open sets. If some
nonzero vector `w₀` has square-integrable coefficients, `∫ |⟪π(g) v, w₀⟫|² dμ < ∞` for all `v`,
then `π` has a formal degree: `∫ |⟪π(g) v, w⟫|² dμ = ‖v‖² ‖w‖² / d` for all `v, w`, with `d > 0`. -/
theorem exists_hasFormalDegree [OpensMeasurableSpace G] [MeasurableMul G] [MeasurableInv G]
    [μ.IsMulLeftInvariant] [μ.IsInvInvariant] [μ.IsOpenPosMeasure]
    (hirr : π.IsTopologicallyIrreducible) (hu : π.IsUnitary) (hπ : ∀ v, Continuous fun g ↦ π g v)
    {w₀ : V} (hw₀ : w₀ ≠ 0) (hsq : ∀ v, ∫⁻ g, ‖⟪π g v, w₀⟫_ℂ‖ₑ ^ 2 ∂μ < ∞) :
    ∃ d, HasFormalDegree π μ d := by
  have hw₀D : w₀ ∈ π.squareIntegrableVectors μ :=
    (mem_squareIntegrableVectors_iff_lintegral_lt_top hπ).2 fun w ↦ by
      rw [hu.lintegral_enorm_inner_sq_comm]
      exact hsq w
  obtain ⟨c₀, hc₀, hb₀⟩ := hirr.exists_lintegral_enorm_inner_sq_eq hu hw₀D
  set C := c₀ / ‖w₀‖ ^ 2 with hC
  have hformula (v : V) (hv : v ∈ π.squareIntegrableVectors μ) (w : V) :=
    lintegral_enorm_inner_sq_eq_of_mem hirr hu hw₀ hc₀ hb₀ hv w
  have hDtop := hirr.squareIntegrableVectors_eq_top hu hπ hw₀ hw₀D
  -- The constant is positive: the coefficient of `w₀` with itself is nonzero near `1`.
  have hpos : 0 < ∫⁻ g, ‖⟪π g w₀, w₀⟫_ℂ‖ₑ ^ 2 ∂μ := by
    have hcont : Continuous fun g ↦ ‖⟪π g w₀, w₀⟫_ℂ‖ₑ ^ 2 :=
      (ENNReal.continuous_pow 2).comp ((hπ w₀).inner continuous_const).eNorm
    rw [lintegral_pos_iff_support hcont.measurable]
    refine hcont.isOpen_support.measure_pos μ ⟨1, ?_⟩
    simp [map_one, hw₀]
  have hCpos : 0 < C := by
    rw [hformula w₀ hw₀D w₀, ENNReal.ofReal_pos] at hpos
    have : 0 < ‖w₀‖ ^ 2 * ‖w₀‖ ^ 2 := by positivity
    nlinarith
  refine ⟨C⁻¹, inv_pos.2 hCpos, fun v w ↦ ?_⟩
  rw [hformula v (hDtop ▸ Submodule.mem_top) w, div_inv_eq_mul, hC]
  ring_nf

end IsTopologicallyIrreducible

end Complex

end ContRepresentation
