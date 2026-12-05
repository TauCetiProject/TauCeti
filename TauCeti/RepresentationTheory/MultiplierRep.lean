/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.MeasureTheory.Group.QuasiInvariant
public import TauCeti.RepresentationTheory.Continuous.Unitary.Basic
public import TauCeti.RepresentationTheory.Multiplier
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Group.MeasurableEquiv

/-!
# Multiplier representations on `L²`

Let a group `G` act on a measure space `(X, μ)` and let `α : G → X → 𝕜` be a multiplier cocycle.
The operators `(T(g) f)(x) = α(g, x) f(g⁻¹ • x)` of `TauCeti.multiplierAction` act on functions;
this file realizes them on `Lᵖ(X, μ)` and, for `p = 2`, characterizes when the realization is
unitary.

A representation on `Lᵖ(μ)` that agrees almost everywhere with the multiplier formula is unique
(`TauCeti.multiplierRep_unique`). It exists as soon as the translations pull `μ`-null sets back
to `μ`-null sets and the operators map `Lᵖ(μ)` into itself
(`TauCeti.exists_multiplierRepresentation`); the operators are then bounded by the closed graph
theorem, since convergence in `Lᵖ` gives almost everywhere convergence along a subsequence. For a
quasi-invariant σ-finite measure with densities `ρ g` (`MeasureTheory.Measure.IsQuasiInvariantWith`)
and a measurable cocycle, a *unitary* realization on `L²(μ)` exists exactly when
`|α(g, x)|² = ρ(g, x)` almost everywhere (`TauCeti.exists_isUnitary_multiplierAction_iff`): by the
change of variables `x = g • y`, `‖T(g) f‖² = ∫ |f|² d((|α g|² μ) ∘ (g • ·))`, and these integrals
agree with `‖f‖²` for every `f` exactly when the measures `|α g|² μ` and `ρ g μ` agree.

`TauCeti.multiplierRep μ α` is a chosen representation on `L²(μ)` realizing the formula, when one
exists; under the unitarity condition it realizes the formula and is unitary
(`TauCeti.multiplierRep_spec`).

## Main definitions

* `TauCeti.multiplierRep μ α`: the multiplier representation on `L²(X, μ)`.

## Main results

* `TauCeti.multiplierRep_unique`: uniqueness of the `Lᵖ` realization.
* `TauCeti.exists_multiplierRepresentation`: existence of the `Lᵖ` realization when the
  operators map `Lᵖ` into itself, along an action that preserves the null sets.
* `TauCeti.exists_isUnitary_multiplierAction_iff`: the unitarity criterion `|α|² = ρ`.
* `TauCeti.multiplierRep_spec`: under that criterion, `multiplierRep μ α` realizes the formula and
  is unitary.

## References

* A. Wawrzyńczyk, *Group Representations and Special Functions*, Reidel, 1984, §2.2,
  (2.2.12)–(2.2.13) and Proposition 2.2.4, pp. 108–109.
* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 1,
  Kluwer, 1991, §2.1.6.

The proofs of uniqueness, existence and the unitarity criterion are adapted from B. Braams'
lean-SFVK (<https://github.com/bjbraams/lean-SFVK>),
`SFVKMathlib/MeasureTheory/Group/Multiplier.lean` (`multiplierRep_unique`,
`exists_multiplierRepresentation`, `exists_isUnitary_multiplierAction_iff`), generalized from
`L²` and `ℂ` to `Lᵖ` and a normed field (respectively an `RCLike` field) and rebased on the
quasi-invariance API of Tau Ceti.
-/

public section

noncomputable section

open MeasureTheory Measure Filter
open scoped ENNReal Topology

namespace TauCeti

variable {G X 𝕜 : Type*} [Group G] [MulAction G X] [MeasurableSpace X]

section Realization

variable [NormedField 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure X} {α : G → X → 𝕜}

/-- **Uniqueness of the `Lᵖ` realization.** Two representations on `Lᵖ(μ)` that agree almost
everywhere with the multiplier formula `(T(g) f)(x) = α(g, x) f(g⁻¹ • x)` are equal. -/
theorem multiplierRep_unique {U V : ContRepresentation 𝕜 G (Lp 𝕜 p μ)}
    (hU : ∀ g f, (U g f : X → 𝕜) =ᵐ[μ] multiplierAction α g f)
    (hV : ∀ g f, (V g f : X → 𝕜) =ᵐ[μ] multiplierAction α g f) : U = V :=
  DFunLike.ext _ _ fun g ↦ ContinuousLinearMap.ext fun f ↦ Lp.ext ((hU g f).trans (hV g f).symm)

/-- A sequence converging in `Lᵖ` has a subsequence converging almost everywhere. -/
private theorem exists_subseq_tendsto_ae {u : ℕ → Lp 𝕜 p μ} {f : Lp 𝕜 p μ}
    (hu : Tendsto u atTop (𝓝 f)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ x ∂μ, Tendsto (fun i ↦ u (ns i) x) atTop (𝓝 (f x)) :=
  (tendstoInMeasure_of_tendsto_eLpNorm (f := fun n ↦ (u n : X → 𝕜))
    (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' u f).1 hu)).exists_seq_tendsto_ae

/-- **The multiplier operator has a closed graph.** If `uₙ → f` and `vₙ → y` in `Lᵖ(μ)` with
`vₙ = T(g) uₙ` almost everywhere, and `g⁻¹ • ·` pulls null sets back to null sets, then
`y = T(g) f` almost everywhere. -/
private theorem ae_eq_multiplierAction_of_tendsto {g : G}
    (hq : Tendsto (fun x : X ↦ g⁻¹ • x) (ae μ) (ae μ)) {u v : ℕ → Lp 𝕜 p μ} {f y : Lp 𝕜 p μ}
    (hu : Tendsto u atTop (𝓝 f)) (hv : Tendsto v atTop (𝓝 y))
    (huv : ∀ n, (v n : X → 𝕜) =ᵐ[μ] multiplierAction α g (u n)) :
    (y : X → 𝕜) =ᵐ[μ] multiplierAction α g f := by
  obtain ⟨ns, hns, hvy⟩ := exists_subseq_tendsto_ae hv
  obtain ⟨ms, hms, hux⟩ := exists_subseq_tendsto_ae (hu.comp hns.tendsto_atTop)
  filter_upwards [hvy, hq.eventually hux, ae_all_iff.2 huv] with x hx hgx hall
  refine tendsto_nhds_unique (hx.comp hms.tendsto_atTop) ?_
  simp only [Function.comp_def, hall, multiplierAction_apply]
  exact hgx.const_mul (α g x)

end Realization

section Existence

variable [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {μ : Measure X} {α : G → X → 𝕜}

/-- **Existence of the `Lᵖ` realization.** Let `α` be a multiplier cocycle, and let every
translation `g • ·` pull `μ`-null sets back to `μ`-null sets (for instance, a
quasi-measure-preserving action). If the operators `f ↦ α(g, ·) f(g⁻¹ • ·)` map `Lᵖ(μ)` into
itself, then they are realized by a representation on `Lᵖ(μ)`; they are bounded by the closed
graph theorem. -/
theorem exists_multiplierRepresentation (hα : IsMultiplierCocycle α)
    (hquasi : ∀ g : G, Tendsto (fun x : X ↦ g • x) (ae μ) (ae μ))
    (hMem : ∀ g (f : Lp 𝕜 p μ), MemLp (multiplierAction α g f) p μ) :
    ∃ U : ContRepresentation 𝕜 G (Lp 𝕜 p μ),
      ∀ g f, (U g f : X → 𝕜) =ᵐ[μ] multiplierAction α g f := by
  let act (g : G) (f : Lp 𝕜 p μ) := (hMem g f).toLp (multiplierAction α g f)
  have hact (g : G) (f : Lp 𝕜 p μ) : (act g f : X → 𝕜) =ᵐ[μ] multiplierAction α g f :=
    (hMem g f).coeFn_toLp
  let linear (g : G) : Lp 𝕜 p μ →ₗ[𝕜] Lp 𝕜 p μ :=
    { toFun := act g
      map_add' := fun f k ↦ Lp.ext <| by
        filter_upwards [hact g (f + k), hact g f, hact g k, Lp.coeFn_add (act g f) (act g k),
          (hquasi g⁻¹).eventually (Lp.coeFn_add f k)] with x hl hf hk hr hfk
        simp only [hl, hr, Pi.add_apply, hf, hk, multiplierAction_apply, hfk, mul_add]
      map_smul' := fun c f ↦ Lp.ext <| by
        filter_upwards [hact g (c • f), hact g f, Lp.coeFn_smul c (act g f),
          (hquasi g⁻¹).eventually (Lp.coeFn_smul c f)] with x hl hf hr hcf
        simp only [hl, RingHom.id_apply, hr, Pi.smul_apply, hf, multiplierAction_apply, hcf,
          smul_eq_mul, mul_left_comm] }
  let operator (g : G) : Lp 𝕜 p μ →L[𝕜] Lp 𝕜 p μ :=
    ⟨linear g, (linear g).continuous_of_seq_closed_graph fun u f y hu hv ↦ Lp.ext <|
      (ae_eq_multiplierAction_of_tendsto (hquasi g⁻¹) hu hv fun n ↦ hact g (u n)).trans
        (hact g f).symm⟩
  refine ⟨.ofMonoidHom { toFun := operator, map_one' := ?_, map_mul' := ?_ }, hact⟩
  · refine ContinuousLinearMap.ext fun f ↦ Lp.ext ?_
    filter_upwards [hact 1 f] with x hx
    change (act 1 f : X → 𝕜) x = f x
    rw [hx, multiplierAction_apply, hα.apply_one, one_mul, inv_one, one_smul]
  · refine fun g h ↦ ContinuousLinearMap.ext fun f ↦ Lp.ext ?_
    filter_upwards [hact (g * h) f, hact g (act h f), (hquasi g⁻¹).eventually (hact h f)]
      with x hl hg hh
    change (act (g * h) f : X → 𝕜) x = (act g (act h f) : X → 𝕜) x
    rw [hl, hg, multiplierAction_apply, multiplierAction_apply, hh, multiplierAction_apply,
      hα.apply_mul, mul_inv_rev, mul_smul, mul_assoc]

end Existence

section Unitary

variable [RCLike 𝕜] [MeasurableConstSMul G X] {μ : Measure X} {α : G → X → 𝕜}

/-- The squared `L²` seminorm as a lower Lebesgue integral. -/
private theorem lintegral_eNorm_sq_eq {f : X → 𝕜} (hf : AEStronglyMeasurable f μ) :
    ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ = eLpNorm f 2 μ ^ 2 := by
  rw [eLpNorm_eq_eLpNorm' (by norm_num) (by simp) hf]
  simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_two] using
    (lintegral_rpow_eNorm_eq_rpow_eLpNorm' (μ := μ) (f := f) (q := 2) (by norm_num))

/-- **Change of variables.** The squared `L²` norm of `T(g) f` is that of `f` for the measure
`|α g|² μ` transported by `x ↦ g⁻¹ • x`. -/
private theorem lintegral_eNorm_multiplierAction_sq (hαm : ∀ g, Measurable (α g)) (g : G)
    (f : X → 𝕜) :
    ∫⁻ x, ‖multiplierAction α g f x‖ₑ ^ 2 ∂μ =
      ∫⁻ x, ‖f x‖ₑ ^ 2 ∂(μ.withDensity fun x ↦ ‖α g x‖ₑ ^ 2).map (MeasurableEquiv.smul g⁻¹) := by
  rw [lintegral_map_equiv, lintegral_withDensity_eq_lintegral_mul_non_measurable μ
    ((hαm g).eNorm.pow_const 2) (Filter.Eventually.of_forall fun x ↦ ENNReal.pow_lt_top (by simp))]
  simp only [multiplierAction_apply, eNorm_mul, mul_pow, Pi.mul_apply, MeasurableEquiv.smul_apply]

/-- For a quasi-invariant measure, `T(g) f` is a.e. strongly measurable when `f` is. -/
private theorem aestronglyMeasurable_multiplierAction {ρ : G → X → ℝ≥0∞}
    (hαm : ∀ g, Measurable (α g)) (hρ : μ.IsQuasiInvariantWith ρ) (g : G) {f : X → 𝕜}
    (hf : AEStronglyMeasurable f μ) : AEStronglyMeasurable (multiplierAction α g f) μ := by
  rw [show multiplierAction α g f = α g * (f ∘ (g⁻¹ • ·)) from
    funext (multiplierAction_apply α g f)]
  exact (hαm g).aestronglyMeasurable.mul (hf.comp_quasiMeasurePreserving
    (hρ.quasiMeasurePreserving_smul g⁻¹))

/-- If `T(g)` preserves the `L²` norms of the indicators of the sets of finite measure, then the
transported measure `(|α g|² μ) ∘ (g⁻¹ • ·)⁻¹` is `μ`. -/
private theorem map_withDensity_eq_of_lintegral_eq [SigmaFinite μ] {ρ : G → X → ℝ≥0∞}
    (hαm : ∀ g, Measurable (α g)) (hρ : μ.IsQuasiInvariantWith ρ) (g : G)
    (h : ∀ f : Lp 𝕜 2 μ, ∫⁻ x, ‖multiplierAction α g f x‖ₑ ^ 2 ∂μ = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ) :
    (μ.withDensity fun x ↦ ‖α g x‖ₑ ^ 2).map (MeasurableEquiv.smul g⁻¹) = μ := by
  have hind (ν : Measure X) {s : Set X} (hs : MeasurableSet s) :
      ∫⁻ x, ‖s.indicator (fun _ ↦ (1 : 𝕜)) x‖ₑ ^ 2 ∂ν = ν s := by
    have heq : (fun x ↦ ‖s.indicator (fun _ ↦ (1 : 𝕜)) x‖ₑ ^ 2) =
        s.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
      ext x
      by_cases hx : x ∈ s <;> simp [hx]
    rw [heq, lintegral_indicator_const hs, one_mul]
  have hsets (s : Set X) (hs : MeasurableSet s) (hfin : μ s ≠ ∞) :
      (μ.withDensity fun x ↦ ‖α g x‖ₑ ^ 2).map (MeasurableEquiv.smul g⁻¹) s = μ s := by
    have hf : (indicatorConstLp 2 hs hfin (1 : 𝕜) : X → 𝕜) =ᵐ[μ] s.indicator fun _ ↦ 1 :=
      indicatorConstLp_coeFn
    have hcomp : multiplierAction α g (indicatorConstLp 2 hs hfin (1 : 𝕜)) =ᵐ[μ]
        multiplierAction α g (s.indicator fun _ ↦ 1) := by
      filter_upwards [(hρ.quasiMeasurePreserving_smul g⁻¹).ae hf] with x hx
      rw [multiplierAction_apply, multiplierAction_apply, hx]
    have e₁ : ∫⁻ x, ‖multiplierAction α g (indicatorConstLp 2 hs hfin (1 : 𝕜)) x‖ₑ ^ 2 ∂μ =
        ∫⁻ x, ‖multiplierAction α g (s.indicator fun _ ↦ 1) x‖ₑ ^ 2 ∂μ :=
      lintegral_congr_ae (hcomp.mono fun x hx ↦ by simp only [hx])
    have e₂ : ∫⁻ x, ‖(indicatorConstLp 2 hs hfin (1 : 𝕜) : X → 𝕜) x‖ₑ ^ 2 ∂μ =
        ∫⁻ x, ‖s.indicator (fun _ ↦ (1 : 𝕜)) x‖ₑ ^ 2 ∂μ :=
      lintegral_congr_ae (hf.mono fun x hx ↦ by simp only [hx])
    rw [← hind _ hs, ← lintegral_eNorm_multiplierAction_sq hαm, ← e₁, h, e₂, hind μ hs]
  refine Measure.ext_of_iUnion_eq_univ (iUnion_spanningSets μ) fun n ↦ ?_
  ext s hs
  rw [Measure.restrict_apply hs, Measure.restrict_apply hs]
  exact hsets _ (hs.inter (measurableSet_spanningSets μ n))
    ((measure_mono Set.inter_subset_right).trans_lt (measure_spanningSets_lt_top μ n)).ne

/-- **Unitarity criterion.** For a measurable multiplier cocycle `α` and a σ-finite measure `μ`
quasi-invariant with densities `ρ`, a unitary representation on `L²(μ)` realizing the multiplier
formula exists exactly when `|α(g, x)|² = ρ(g, x)` for every `g` and almost every `x`. -/
theorem exists_isUnitary_multiplierAction_iff [SigmaFinite μ] {ρ : G → X → ℝ≥0∞}
    (hα : IsMultiplierCocycle α) (hαm : ∀ g, Measurable (α g)) (hρm : ∀ g, Measurable (ρ g))
    (hρ : μ.IsQuasiInvariantWith ρ) :
    (∃ U : ContRepresentation 𝕜 G (Lp 𝕜 2 μ),
        U.IsUnitary ∧ ∀ g f, (U g f : X → 𝕜) =ᵐ[μ] multiplierAction α g f) ↔
      ∀ g, ∀ᵐ x ∂μ, ‖α g x‖ₑ ^ 2 = ρ g x := by
  have hmeas (g : G) (f : Lp 𝕜 2 μ) := aestronglyMeasurable_multiplierAction hαm hρ g
    (Lp.aestronglyMeasurable f)
  constructor
  · rintro ⟨U, hU, hformula⟩ g
    have hmap := map_withDensity_eq_of_lintegral_eq hαm hρ g fun f ↦ by
      rw [lintegral_eNorm_sq_eq (hmeas g f), ← eLpNorm_congr_ae (hformula g f),
        lintegral_eNorm_sq_eq (Lp.aestronglyMeasurable f), ← Lp.eNorm_def, ← Lp.eNorm_def,
        eNorm_eq_iff_norm_eq.mpr (hU.norm_map g f)]
    have hw : (μ.withDensity fun x ↦ ‖α g x‖ₑ ^ 2) = μ.withDensity (ρ g) := by
      rw [← hρ.map_smul g]
      refine MeasurableEquiv.map_measurableEquiv_injective (MeasurableEquiv.smul g⁻¹) ?_
      rw [hmap]
      exact (MeasurableEquiv.map_symm_map (MeasurableEquiv.smul g)).symm
    exact (withDensity_eq_iff_of_sigmaFinite ((hαm g).eNorm.pow_const 2).aemeasurable
      (hρm g).aemeasurable).mp hw
  · intro h
    have hnorm (g : G) (f : Lp 𝕜 2 μ) :
        eLpNorm (multiplierAction α g f) 2 μ ^ 2 = ‖f‖ₑ ^ 2 := by
      rw [← lintegral_eNorm_sq_eq (hmeas g f), lintegral_eNorm_multiplierAction_sq hαm,
        withDensity_congr_ae (h g), ← hρ.map_smul g]
      change ∫⁻ x, ‖f x‖ₑ ^ 2 ∂(μ.map (MeasurableEquiv.smul g)).map
        (MeasurableEquiv.smul g).symm = _
      rw [MeasurableEquiv.map_symm_map, lintegral_eNorm_sq_eq (Lp.aestronglyMeasurable f),
        Lp.eNorm_def]
    have hMem (g : G) (f : Lp 𝕜 2 μ) : MemLp (multiplierAction α g f) 2 μ := by
      refine memLp_iff.mpr (lt_top_iff_ne_top.mpr fun heq ↦ ?_)
      have hfin := ENNReal.pow_ne_top (n := 2) (Lp.eLpNorm_ne_top f)
      rw [← Lp.eNorm_def, ← hnorm, heq] at hfin
      simp at hfin
    have hnorm_toLp (g : G) (f : Lp 𝕜 2 μ) :
        ‖(hMem g f).toLp (multiplierAction α g f)‖ = ‖f‖ := by
      have hsq := congrArg ENNReal.toReal (hnorm g f)
      rw [ENNReal.toReal_pow, ENNReal.toReal_pow, ← Lp.norm_toLp _ (hMem g f),
        toReal_eNorm] at hsq
      nlinarith [norm_nonneg ((hMem g f).toLp (multiplierAction α g f)), norm_nonneg f]
    obtain ⟨U, hU⟩ := exists_multiplierRepresentation hα
      (fun g ↦ (hρ.quasiMeasurePreserving_smul g).tendsto_ae) hMem
    refine ⟨U, (U.isUnitary_iff_norm_map).mpr fun g f ↦ ?_, hU⟩
    rw [Lp.norm_def (U g f), eLpNorm_congr_ae (hU g f), ← Lp.norm_toLp _ (hMem g f)]
    exact hnorm_toLp g f

end Unitary

open scoped Classical in
/-- The **multiplier representation** on `L²(X, μ)`: a continuous representation whose operators
agree almost everywhere with `multiplierAction α`, `(T(g) f)(x) = α(g, x) f(g⁻¹ • x)`, when one
exists (it is then unique, `TauCeti.multiplierRep_unique`), and the trivial representation
otherwise. -/
def multiplierRep [NormedField 𝕜] (μ : Measure X) (α : G → X → 𝕜) :
    ContRepresentation 𝕜 G (Lp 𝕜 2 μ) :=
  if h : ∃ U : ContRepresentation 𝕜 G (Lp 𝕜 2 μ),
      ∀ g f, (U g f : X → 𝕜) =ᵐ[μ] multiplierAction α g f then h.choose
  else .ofMonoidHom 1

/-- A representation on `L²(μ)` realizing the multiplier formula is `multiplierRep μ α`. -/
theorem multiplierRep_eq [NormedField 𝕜] {μ : Measure X} {α : G → X → 𝕜}
    {U : ContRepresentation 𝕜 G (Lp 𝕜 2 μ)}
    (hU : ∀ g f, (U g f : X → 𝕜) =ᵐ[μ] multiplierAction α g f) : multiplierRep μ α = U := by
  have h : ∃ U : ContRepresentation 𝕜 G (Lp 𝕜 2 μ),
      ∀ g f, (U g f : X → 𝕜) =ᵐ[μ] multiplierAction α g f := ⟨U, hU⟩
  simp only [multiplierRep, h, ↓reduceDIte]
  exact multiplierRep_unique h.choose_spec hU

/-- **The multiplier representation.** For a measurable multiplier cocycle `α` and a σ-finite
measure quasi-invariant with densities `ρ`, if `|α(g, x)|² = ρ(g, x)` almost everywhere, then
`multiplierRep μ α` realizes the multiplier formula and is unitary. -/
theorem multiplierRep_spec [RCLike 𝕜] [MeasurableConstSMul G X] {μ : Measure X} [SigmaFinite μ]
    {ρ : G → X → ℝ≥0∞} {α : G → X → 𝕜}
    (hα : IsMultiplierCocycle α) (hαm : ∀ g, Measurable (α g)) (hρm : ∀ g, Measurable (ρ g))
    (hρ : μ.IsQuasiInvariantWith ρ) (hu : ∀ g, ∀ᵐ x ∂μ, ‖α g x‖ₑ ^ 2 = ρ g x) :
    (∀ g f, (multiplierRep μ α g f : X → 𝕜) =ᵐ[μ] multiplierAction α g f) ∧
      (multiplierRep μ α).IsUnitary := by
  obtain ⟨U, hUu, hU⟩ := (exists_isUnitary_multiplierAction_iff hα hαm hρm hρ).2 hu
  rw [multiplierRep_eq hU]
  exact ⟨hU, hUu⟩

end TauCeti
