/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import TauCeti.RepresentationTheory.Continuous.Irreducible
public import TauCeti.RepresentationTheory.Continuous.Unitary.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SemiboundedForm
import TauCeti.Analysis.InnerProductSpace.OperatorIdentities
import TauCeti.RepresentationTheory.Continuous.Unitary.Schur.Basic

/-!
# Schur's lemma for intertwining maps and invariant square integrals

Let `π` be a topologically irreducible unitary representation of a group `G` on a complex Hilbert
space `V`.

* A nonzero bounded intertwining map `T` from a unitary representation on a Hilbert space `W` to
  `π` satisfies `T T† = c` for a constant `c > 0`
  (`ContRepresentation.IsTopologicallyIrreducible.exists_apply_adjoint_eq_smul`). So `T` is
  surjective, and if it is injective then `‖T w‖² = c ‖w‖²`.
* Let `u : X → V` be a family of vectors indexed by a measure space `(X, μ)` for which the
  extended quadratic form `q(a) = ∫ |⟪u x, a⟫|² dμ(x)` is invariant under `π`. If `q(a₀) < ∞` for
  one vector `a₀ ≠ 0`, then `q(a) = C ‖a‖²` for all `a`, for a constant `C ≥ 0`
  (`ContRepresentation.IsTopologicallyIrreducible.exists_lintegral_enorm_inner_sq_eq_of_lt_top`).

The second statement follows from the first: the vectors with `q(a) < ∞` form a Hilbert space for
the norm `(‖a‖² + q(a))^(1/2)`, complete by Fatou's lemma, on which `G` acts unitarily, and its
inclusion into `V` is a nonzero intertwining map. This Hilbert space is the form space
`TauCeti.SemiboundedForm.FormSpace` of `q` for the shift `1`.

Only the products `⟪a, u x⟫ ⟪u x, b⟫` have to be measurable. They do not change when `u x` is
multiplied by a scalar of absolute value one, so the family may be given up to such scalars only.
This is the case for the orbit `g ↦ π(g) v` on the quotient of `G` by a central subgroup, and
`TauCeti/RepresentationTheory/Continuous/Unitary/SquareIntegrable/ModCenter/Irreducible.lean`
applies the second statement there.
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace

namespace ContRepresentation.IsTopologicallyIrreducible

variable {G V : Type*} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {π : ContRepresentation ℂ G V}

section Intertwining

variable [CompleteSpace V] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [CompleteSpace W] {σ : ContRepresentation ℂ G W}

/-- **Schur's lemma for intertwining maps**: a nonzero bounded intertwining map `T` from a unitary
representation to a topologically irreducible unitary representation satisfies `T T† = c` for some
`c > 0`. -/
theorem exists_apply_adjoint_eq_smul (hirr : π.IsTopologicallyIrreducible) (hσ : σ.IsUnitary)
    (hπ : π.IsUnitary) {T : ContIntertwiningMap σ π} (hT : T ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ v, T (T.adjoint hσ hπ v) = c • v := by
  obtain ⟨c, hc⟩ := hirr.exists_eq_smul_one hπ
    (T := (T.comp (T.adjoint hσ hπ)).toContinuousLinearMap)
    fun g ↦ ((T.comp (T.adjoint hσ hπ)).isIntertwining' g).symm
  have happ (v : V) : T (T.adjoint hσ hπ v) = c • v := by
    simpa using congr($hc v)
  have hnorm (v : V) : ((‖T.adjoint hσ hπ v‖ ^ 2 : ℝ) : ℂ) = c * ((‖v‖ ^ 2 : ℝ) : ℂ) := by
    have h := ContinuousLinearMap.adjoint_inner_left T.toContinuousLinearMap (T.adjoint hσ hπ v) v
    rw [← ContIntertwiningMap.adjoint_apply T hσ hπ,
      ContIntertwiningMap.toContinuousLinearMap_apply, happ, inner_smul_right,
      inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
    simpa using h
  -- `T†` is nonzero, and a vector it does not kill shows that `c` is a positive real number.
  obtain ⟨v, hv⟩ : ∃ v, T.adjoint hσ hπ v ≠ 0 := by
    by_contra! h
    refine hT ?_
    rw [← T.adjoint_adjoint hσ hπ, show T.adjoint hσ hπ = 0 from DFunLike.ext _ _ h]
    ext v
    simp
  have hv0 : v ≠ 0 := fun h ↦ hv (by simp [h])
  have hreal : c = ((‖T.adjoint hσ hπ v‖ ^ 2 / ‖v‖ ^ 2 : ℝ) : ℂ) := by
    have : ((‖v‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by simpa using hv0
    rw [Complex.ofReal_div, hnorm, mul_div_cancel_right₀ _ this]
  exact ⟨_, div_pos (pow_pos (norm_pos_iff.2 hv) 2) (pow_pos (norm_pos_iff.2 hv0) 2),
    fun v' ↦ by rw [happ, hreal, Complex.coe_smul]⟩

/-- A nonzero bounded intertwining map from a unitary representation to a topologically irreducible
unitary representation is surjective. -/
theorem surjective_of_ne_zero (hirr : π.IsTopologicallyIrreducible) (hσ : σ.IsUnitary)
    (hπ : π.IsUnitary) {T : ContIntertwiningMap σ π} (hT : T ≠ 0) : Function.Surjective T := by
  obtain ⟨c, hc, h⟩ := hirr.exists_apply_adjoint_eq_smul hσ hπ hT
  exact fun v ↦ ⟨T.adjoint hσ hπ (c⁻¹ • v), by rw [h, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]⟩

/-- A nonzero injective bounded intertwining map from a unitary representation to a topologically
irreducible unitary representation multiplies norms by a constant. -/
theorem exists_norm_apply_sq_eq (hirr : π.IsTopologicallyIrreducible) (hσ : σ.IsUnitary)
    (hπ : π.IsUnitary) {T : ContIntertwiningMap σ π} (hT : T ≠ 0) (hinj : Function.Injective T) :
    ∃ c : ℝ, 0 < c ∧ ∀ w, ‖T w‖ ^ 2 = c * ‖w‖ ^ 2 := by
  obtain ⟨c, hc, h⟩ := hirr.exists_apply_adjoint_eq_smul hσ hπ hT
  have hw (w : W) : T.adjoint hσ hπ (T w) = (c : ℂ) • w :=
    hinj (by rw [h, map_smul, Complex.coe_smul])
  exact ⟨c, hc, ContinuousLinearMap.norm_apply_sq_of_adjoint_comp_eq_smul
    (T := T.toContinuousLinearMap) (ContinuousLinearMap.ext fun w ↦ by simpa using hw w)⟩

end Intertwining

section SquareIntegral

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {u : X → V}

/-- The product `⟪a, u x⟫ ⟪u x, b⟫`, whose integral is the sesquilinear form attached to `u`. -/
private noncomputable def coeffMul (u : X → V) (a b : V) (x : X) : ℂ := ⟪a, u x⟫_ℂ * ⟪u x, b⟫_ℂ

omit [MeasurableSpace X] in
private theorem norm_coeffMul_self (a : V) (x : X) : ‖coeffMul u a a x‖ = ‖⟪u x, a⟫_ℂ‖ ^ 2 := by
  rw [coeffMul, norm_mul, norm_inner_symm, sq]

private theorem lintegral_coeffMul_self (a : V) :
    ∫⁻ x, ‖coeffMul u a a x‖ₑ ∂μ = ∫⁻ x, ‖⟪u x, a⟫_ℂ‖ₑ ^ 2 ∂μ :=
  lintegral_congr fun x ↦ by
    rw [← ofReal_norm, norm_coeffMul_self, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

private theorem integral_coeffMul_self (a : V) :
    ∫ x, coeffMul u a a x ∂μ = ((∫ x, ‖⟪u x, a⟫_ℂ‖ ^ 2 ∂μ : ℝ) : ℂ) := by
  rw [← integral_complex_ofReal]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [coeffMul]
  rw [← inner_conj_symm a, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]

variable (hmeas : ∀ a b : V, AEStronglyMeasurable (fun x ↦ ⟪a, u x⟫_ℂ * ⟪u x, b⟫_ℂ) μ)

include hmeas

private theorem integrable_coeffMul {a b : V} (ha : Integrable (coeffMul u a a) μ)
    (hb : Integrable (coeffMul u b b) μ) : Integrable (coeffMul u a b) μ := by
  refine (ha.norm.add hb.norm).mono' (hmeas a b) (.of_forall fun x ↦ ?_)
  rw [Pi.add_apply, norm_coeffMul_self, norm_coeffMul_self, coeffMul, norm_mul,
    norm_inner_symm a]
  nlinarith [sq_nonneg (‖⟪u x, a⟫_ℂ‖ - ‖⟪u x, b⟫_ℂ‖), norm_nonneg ⟪u x, a⟫_ℂ,
    norm_nonneg ⟪u x, b⟫_ℂ]

/-- The vectors with finite square integral. -/
private def formDomain : Submodule ℂ V where
  carrier := {a | Integrable (coeffMul u a a) μ}
  zero_mem' := by
    have : coeffMul u 0 0 = 0 := by ext; simp [coeffMul]
    simp [this]
  add_mem' {a b} ha hb := by
    have h := ((ha.add (integrable_coeffMul hmeas ha hb)).add
      (integrable_coeffMul hmeas hb ha)).add hb
    refine h.congr (.of_forall fun x ↦ ?_)
    simp only [Pi.add_apply, coeffMul, inner_add_left, inner_add_right]
    ring
  smul_mem' c a ha := by
    refine (ha.const_mul (starRingEnd ℂ c * c)).congr (.of_forall fun x ↦ ?_)
    simp only [coeffMul, inner_smul_left, inner_smul_right]
    ring

private theorem integrable_formDomain (a b : formDomain hmeas) :
    Integrable (coeffMul u (a : V) (b : V)) μ :=
  integrable_coeffMul hmeas a.property b.property

/-- The form `a, b ↦ ∫ ⟪a, u x⟫ ⟪u x, b⟫ dμ(x)` on the vectors with finite square integral. -/
private noncomputable def coeffForm : TauCeti.SemiboundedForm ℂ V where
  domain := formDomain hmeas
  form := LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ)
    (fun a b ↦ ∫ x, coeffMul u (a : V) (b : V) x ∂μ)
    (fun a b c ↦ by
      rw [← integral_add (integrable_formDomain hmeas a c) (integrable_formDomain hmeas b c)]
      simp [coeffMul, inner_add_left, add_mul])
    (fun r a b ↦ by
      rw [smul_eq_mul, ← integral_const_mul]
      simp [coeffMul, inner_smul_left, mul_assoc])
    (fun a b c ↦ by
      rw [← integral_add (integrable_formDomain hmeas a b) (integrable_formDomain hmeas a c)]
      simp [coeffMul, inner_add_right, mul_add])
    (fun r a b ↦ by
      rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
      simp [coeffMul, inner_smul_right, mul_left_comm])
  form_apply_eq_star a b := by
    simp only [LinearMap.mk₂'ₛₗ_apply, RCLike.star_def]
    rw [← integral_conj]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [coeffMul, map_mul, inner_conj_symm]
    ring
  exists_lowerBound := ⟨0, fun a ↦ by
    rw [LinearMap.mk₂'ₛₗ_apply, integral_coeffMul_self, RCLike.re_eq_complex_re,
      Complex.ofReal_re, zero_mul]
    exact integral_nonneg fun x ↦ by positivity⟩

private theorem re_coeffForm_self (a : (coeffForm hmeas).domain) :
    RCLike.re ((coeffForm hmeas).form a a) = ∫ x, ‖⟪u x, (a : V)⟫_ℂ‖ ^ 2 ∂μ := by
  have h : (coeffForm hmeas).form a a = ∫ x, coeffMul u (a : V) (a : V) x ∂μ := rfl
  rw [h, integral_coeffMul_self, RCLike.re_eq_complex_re, Complex.ofReal_re]

private theorem isLowerBound_coeffForm : (coeffForm hmeas).IsLowerBound 0 :=
  (coeffForm hmeas).isLowerBound_iff.2 fun a ↦ by
    rw [re_coeffForm_self, zero_mul]
    exact integral_nonneg fun x ↦ by positivity

private theorem isAdmissibleShift_coeffForm : (coeffForm hmeas).IsAdmissibleShift 1 :=
  (coeffForm hmeas).isAdmissibleShift_iff.2 ⟨0, isLowerBound_coeffForm hmeas, by simp⟩

/-- The vectors with finite square integral, normed by `(‖a‖² + ∫ |⟪u x, a⟫|²)^(1/2)`. -/
private abbrev FormSpace : Type _ :=
  (coeffForm hmeas).FormSpace 1 (isAdmissibleShift_coeffForm hmeas)

/-- The inclusion of `FormSpace` into `V`. -/
private noncomputable abbrev formIncl : FormSpace hmeas →L[ℂ] V :=
  (coeffForm hmeas).inclusion (isAdmissibleShift_coeffForm hmeas)

private theorem enorm_formSpace_sq (a : FormSpace hmeas) :
    ENNReal.ofReal (‖a‖ ^ 2) = ENNReal.ofReal (‖formIncl hmeas a‖ ^ 2) +
      ∫⁻ x, ‖⟪u x, formIncl hmeas a⟫_ℂ‖ₑ ^ 2 ∂μ := by
  obtain ⟨a, rfl⟩ :=
    ((coeffForm hmeas).toFormSpace (isAdmissibleShift_coeffForm hmeas)).surjective a
  have hint : Integrable (fun x ↦ ‖⟪u x, (a : V)⟫_ℂ‖ ^ 2) μ :=
    (integrable_formDomain hmeas a a).norm.congr (.of_forall fun x ↦ norm_coeffMul_self _ x)
  rw [TauCeti.SemiboundedForm.norm_toFormSpace_sq, TauCeti.SemiboundedForm.inclusion_toFormSpace,
    re_coeffForm_self, one_mul, add_comm, ENNReal.ofReal_add (by positivity)
      (integral_nonneg fun x ↦ by positivity),
    ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun x ↦ by positivity)]
  simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

private theorem norm_formIncl_le (a : FormSpace hmeas) : ‖formIncl hmeas a‖ ≤ ‖a‖ := by
  simpa using (coeffForm hmeas).norm_inclusion_le (isAdmissibleShift_coeffForm hmeas)
    (isLowerBound_coeffForm hmeas) (by simp) a

private theorem mem_formDomain_iff {a : V} :
    a ∈ formDomain hmeas ↔ ∫⁻ x, ‖⟪u x, a⟫_ℂ‖ₑ ^ 2 ∂μ < ∞ := by
  rw [← lintegral_coeffMul_self]
  exact ⟨fun h ↦ h.hasFiniteIntegral, fun h ↦ ⟨hmeas a a, h⟩⟩

private theorem exists_formIncl_eq {a : V} (ha : ∫⁻ x, ‖⟪u x, a⟫_ℂ‖ₑ ^ 2 ∂μ < ∞) :
    ∃ b : FormSpace hmeas, formIncl hmeas b = a := by
  rw [← Set.mem_range, TauCeti.SemiboundedForm.range_inclusion]
  exact (mem_formDomain_iff hmeas).2 ha

/-- By Fatou's lemma, a bound for the norms `‖s m - s n‖` in `FormSpace` passes to the square
integral of `s n - y`, for `y` the limit of the sequence in `V`. -/
private theorem lintegral_sub_le {s : ℕ → FormSpace hmeas} {y : V}
    (hy : Tendsto (fun n ↦ formIncl hmeas (s n)) atTop (𝓝 y)) {ε : ℝ} {N : ℕ}
    (hN : ∀ m ≥ N, ∀ n ≥ N, ‖s m - s n‖ ≤ ε) {n : ℕ} (hn : N ≤ n) :
    ∫⁻ x, ‖⟪u x, formIncl hmeas (s n) - y⟫_ℂ‖ₑ ^ 2 ∂μ ≤ ENNReal.ofReal (ε ^ 2) := by
  have hlim (x : X) : Tendsto (fun m ↦ ‖coeffMul u (formIncl hmeas (s n - s m))
      (formIncl hmeas (s n - s m)) x‖ₑ) atTop (𝓝 (‖⟪u x, formIncl hmeas (s n) - y⟫_ℂ‖ₑ ^ 2)) := by
    have h1 : Tendsto (fun m ↦ formIncl hmeas (s n - s m)) atTop
        (𝓝 (formIncl hmeas (s n) - y)) := by
      simpa only [map_sub] using tendsto_const_nhds.sub hy
    have h2 := ((h1.inner (𝕜 := ℂ) (tendsto_const_nhds (x := u x))).mul
      ((tendsto_const_nhds (x := u x)).inner h1)).eNorm
    have h3 : ‖⟪formIncl hmeas (s n) - y, u x⟫_ℂ * ⟪u x, formIncl hmeas (s n) - y⟫_ℂ‖ₑ =
        ‖⟪u x, formIncl hmeas (s n) - y⟫_ℂ‖ₑ ^ 2 := by
      rw [eNorm_mul, ← ofReal_norm, norm_inner_symm, ofReal_norm, sq]
    rw [← h3]
    exact h2
  calc ∫⁻ x, ‖⟪u x, formIncl hmeas (s n) - y⟫_ℂ‖ₑ ^ 2 ∂μ
      = ∫⁻ x, liminf (fun m ↦ ‖coeffMul u (formIncl hmeas (s n - s m))
          (formIncl hmeas (s n - s m)) x‖ₑ) atTop ∂μ :=
        lintegral_congr fun x ↦ (hlim x).liminf_eq.symm
    _ ≤ liminf (fun m ↦ ∫⁻ x, ‖coeffMul u (formIncl hmeas (s n - s m))
          (formIncl hmeas (s n - s m)) x‖ₑ ∂μ) atTop :=
        lintegral_liminf_le' fun m ↦ (hmeas _ _).eNorm
    _ ≤ ENNReal.ofReal (ε ^ 2) := by
        refine liminf_le_of_frequently_le' (Eventually.frequently ?_)
        filter_upwards [eventually_ge_atTop N] with m hm
        rw [lintegral_coeffMul_self]
        refine (le_add_self.trans_eq (enorm_formSpace_sq hmeas (s n - s m)).symm).trans ?_
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hN n hn m hm) 2)

private theorem completeSpace_formSpace [CompleteSpace V] : CompleteSpace (FormSpace hmeas) := by
  refine Metric.complete_of_cauchySeq_tendsto fun s hs ↦ ?_
  have hsV : CauchySeq fun n ↦ formIncl hmeas (s n) :=
    hs.map (formIncl hmeas).uniformContinuous
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hsV
  have hcauchy (ε : ℝ) (hε : 0 < ε) : ∃ N, ∀ m ≥ N, ∀ n ≥ N, ‖s m - s n‖ ≤ ε := by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hs ε hε
    exact ⟨N, fun m hm n hn ↦ by simpa only [dist_eq_norm] using (hN m hm n hn).le⟩
  obtain ⟨z, rfl⟩ : ∃ z, formIncl hmeas z = y := by
    obtain ⟨N, hN⟩ := hcauchy 1 one_pos
    obtain ⟨d, hd⟩ := exists_formIncl_eq hmeas
      ((lintegral_sub_le hmeas hy hN le_rfl).trans_lt ENNReal.ofReal_lt_top)
    exact ⟨s N - d, by rw [map_sub, hd, sub_sub_cancel]⟩
  refine ⟨z, tendsto_iff_norm_sub_tendsto_zero.2 ?_⟩
  have hsq : Tendsto (fun n ↦ ENNReal.ofReal (‖s n - z‖ ^ 2)) atTop (𝓝 0) := by
    simp only [enorm_formSpace_sq, map_sub]
    rw [← add_zero (0 : ℝ≥0∞)]
    refine Tendsto.add ?_ (ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_)
    · simpa using ENNReal.tendsto_ofReal ((tendsto_iff_norm_sub_tendsto_zero.1 hy).pow 2)
    · obtain ⟨δ, hδ, hδε⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
      obtain ⟨N, hN⟩ := hcauchy (√δ) (Real.sqrt_pos.2 (ENNReal.ofReal_pos.1 hδε.1))
      filter_upwards [eventually_ge_atTop N] with n hn
      refine (lintegral_sub_le hmeas hy hN hn).trans ?_
      rw [Real.sq_sqrt hδ]
      exact hδε.2.le
  have hsq' : Tendsto (fun n ↦ ‖s n - z‖ ^ 2) atTop (𝓝 0) := by
    simpa [Function.comp_def, ENNReal.toReal_ofReal] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hsq
  simpa [Real.sqrt_sq (norm_nonneg _)] using hsq'.sqrt

/-- The unitary action of `G` on `FormSpace` when the square integrals are invariant under `π`. -/
private theorem exists_formRep (hπ : π.IsUnitary)
    (hinv : ∀ g a, ∫⁻ x, ‖⟪u x, π g a⟫_ℂ‖ₑ ^ 2 ∂μ = ∫⁻ x, ‖⟪u x, a⟫_ℂ‖ₑ ^ 2 ∂μ) :
    ∃ σ : ContRepresentation ℂ G (FormSpace hmeas), σ.IsUnitary ∧
      ∀ g a, formIncl hmeas (σ g a) = π g (formIncl hmeas a) := by
  have hmem (g : G) (a : V) (ha : a ∈ (coeffForm hmeas).domain) :
      π g a ∈ (coeffForm hmeas).domain := by
    refine (mem_formDomain_iff hmeas).2 ?_
    rw [hinv]
    exact (mem_formDomain_iff hmeas).1 ha
  let e := (coeffForm hmeas).toFormSpace (isAdmissibleShift_coeffForm hmeas)
  let S (g : G) : FormSpace hmeas →ₗ[ℂ] FormSpace hmeas :=
    e.conj ((π g : V →ₗ[ℂ] V).restrict (hmem g))
  have hS (g : G) (a : FormSpace hmeas) : formIncl hmeas (S g a) = π g (formIncl hmeas a) := by
    simp [S, e, LinearEquiv.conj_apply]
  have hnorm (g : G) (a : FormSpace hmeas) : ‖S g a‖ = ‖a‖ := by
    have h : ENNReal.ofReal (‖S g a‖ ^ 2) = ENNReal.ofReal (‖a‖ ^ 2) := by
      rw [enorm_formSpace_sq, enorm_formSpace_sq, hS, hπ.norm_map, hinv]
    rw [ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h
  refine ⟨.ofMonoidHom
    { toFun := fun g ↦ (S g).mkContinuous 1 fun a ↦ by rw [hnorm, one_mul]
      map_one' := ?_
      map_mul' := fun g h ↦ ?_ }, (isUnitary_iff_norm_map _).2 hnorm, hS⟩
  · ext a
    exact (coeffForm hmeas).inclusion_injective _ (by simp [hS])
  · ext a
    exact (coeffForm hmeas).inclusion_injective _ (by simp [hS])

omit hmeas in
/-- **Schur's lemma for invariant square integrals.** Let `π` be a topologically irreducible unitary
representation, and `u : X → V` a family of vectors such that `a ↦ ∫ |⟪u x, a⟫|² dμ(x)` is invariant
under `π`. If this integral is finite for one nonzero vector, it is `C ‖a‖²` for every vector `a`,
with a constant `C ≥ 0`. Only the products `⟪a, u x⟫ ⟪u x, b⟫`, which do not change when `u x` is
multiplied by a scalar of absolute value one, are assumed measurable. -/
theorem exists_lintegral_enorm_inner_sq_eq_of_lt_top [CompleteSpace V]
    (hirr : π.IsTopologicallyIrreducible) (hπ : π.IsUnitary)
    (hmeas : ∀ a b, AEStronglyMeasurable (fun x ↦ ⟪a, u x⟫_ℂ * ⟪u x, b⟫_ℂ) μ)
    (hinv : ∀ g a, ∫⁻ x, ‖⟪u x, π g a⟫_ℂ‖ₑ ^ 2 ∂μ = ∫⁻ x, ‖⟪u x, a⟫_ℂ‖ₑ ^ 2 ∂μ)
    {a₀ : V} (ha₀ : a₀ ≠ 0) (hfin : ∫⁻ x, ‖⟪u x, a₀⟫_ℂ‖ₑ ^ 2 ∂μ < ∞) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a, ∫⁻ x, ‖⟪u x, a⟫_ℂ‖ₑ ^ 2 ∂μ = ENNReal.ofReal (C * ‖a‖ ^ 2) := by
  have := completeSpace_formSpace hmeas
  obtain ⟨σ, hσ, hσπ⟩ := exists_formRep hmeas hπ hinv
  let T : ContIntertwiningMap σ π :=
    { toContinuousLinearMap := formIncl hmeas
      isIntertwining' := fun g ↦ ContinuousLinearMap.ext (hσπ g) }
  have hTa (a : FormSpace hmeas) : T a = formIncl hmeas a := rfl
  obtain ⟨b₀, rfl⟩ := exists_formIncl_eq hmeas hfin
  have hT : T ≠ 0 := fun h ↦ ha₀ <| by rw [← hTa, h, zero_apply]
  obtain ⟨c, hc, hnorm⟩ := hirr.exists_norm_apply_sq_eq hσ hπ hT
    ((coeffForm hmeas).inclusion_injective _)
  -- On every vector, `c (‖a‖² + ∫ |⟪u x, a⟫|²) = ‖a‖²`.
  have hle : 0 ≤ c⁻¹ - 1 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_formIncl_le hmeas b₀) 2
    have h2 : ‖formIncl hmeas b₀‖ ^ 2 = c * ‖b₀‖ ^ 2 := hnorm b₀
    have h3 : 0 < ‖formIncl hmeas b₀‖ ^ 2 := by positivity
    rw [sub_nonneg, one_le_inv₀ hc]
    by_contra! h
    nlinarith
  refine ⟨c⁻¹ - 1, hle, fun a ↦ ?_⟩
  obtain ⟨b, rfl⟩ := hirr.surjective_of_ne_zero hσ hπ hT a
  have h := enorm_formSpace_sq hmeas b
  have hb : ‖b‖ ^ 2 = ‖T b‖ ^ 2 + (c⁻¹ - 1) * ‖T b‖ ^ 2 := by
    rw [hnorm]
    field_simp
    ring
  rw [hb, ENNReal.ofReal_add (by positivity) (by positivity), ← hTa] at h
  exact ((ENNReal.add_right_inj ENNReal.ofReal_ne_top).1 h).symm

end SquareIntegral

end ContRepresentation.IsTopologicallyIrreducible
