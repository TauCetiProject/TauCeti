/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Semicontinuity.Defs
public import TauCeti.Analysis.Normed.Lp.Basic
public import TauCeti.MeasureTheory.Integral.OuterIntegral.WeakConvergence
public import TauCeti.MeasureTheory.Measure.BoundedFn

import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.Analysis.Normed.Lp.Infty
import TauCeti.Data.Real.Supremum
import TauCeti.MeasureTheory.Measure.Portmanteau

/-!
# The argmax continuous mapping theorem

Let `M i : Ω i → H → ℝ` be random criterion functions on a Hausdorff space `H` that converge
weakly in `ℓ^∞(K)` to a limit criterion `M₀ : Ω' → H → ℝ` on every compact `K ⊆ H`. Suppose that
almost every sample path of `M₀` is upper semicontinuous and has a unique global maximizer `T`,
whose law is tight, and that approximate maximizers `Tn i` of `M i` (up to an `o_P(1)` remainder)
are uniformly tight. Then `Tn` converges weakly to `T` in the sense of Hoffmann-Jørgensen
(`TauCeti.tendstoInOuterDistribution_argmax`), and in Mathlib's sense of convergence in
distribution when the `Tn i` are almost everywhere measurable
(`TauCeti.tendstoInDistribution_argmax`).

In a proper normed group such as `ℝ^k`, tightness of the limit is automatic and uniform tightness
of `Tn` reduces to boundedness in probability (`TauCeti.IsBoundedInProbabilityAlong`), giving
`TauCeti.tendstoInOuterDistribution_argmax_of_isBoundedInProbabilityAlong` and
`TauCeti.tendstoInDistribution_argmax_of_isBoundedInProbabilityAlong`.

## Main results

* `TauCeti.tendstoInOuterDistribution_argmax`: the argmax continuous mapping theorem for weak
  convergence in the sense of Hoffmann-Jørgensen.
* `TauCeti.tendstoInDistribution_argmax`: the same conclusion in Mathlib's sense of convergence in
  distribution for almost everywhere measurable approximate maximizers.
* `TauCeti.tendstoInOuterDistribution_argmax_of_isBoundedInProbabilityAlong`,
  `TauCeti.tendstoInDistribution_argmax_of_isBoundedInProbabilityAlong`: the proper normed space
  form using boundedness in probability.

## References

* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, Theorem 5.56,
  p. 80, and Corollary 5.58, p. 81.
* A. W. van der Vaart and J. A. Wellner, *Weak Convergence and Empirical Processes*, 2nd edition,
  Springer, 2023, Theorem 3.2.2, p. 394.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace TauCeti

section General

variable {ι H : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)] {l : Filter ι}
  {M : ∀ i, Ω i → H → ℝ} {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'}
  [IsProbabilityMeasure μ'] {M₀ : Ω' → H → ℝ} {Tn : ∀ i, Ω i → H} {R : ∀ i, Ω i → ℝ}

/-- On sets `K` and `F` with `(F ∩ K).Nonempty`, the event `Tn i ∈ F ∩ K` forces the supremum
gap `Φ (Z i) = sup_{F ∩ K} M i - sup_K M i` to be at least `-δ` unless `δ ≤ |R i|`, yielding the
upper bound `(μ'.map (Φ ∘ Z₀)) (Ici 0)` for the limsup of outer probabilities. -/
private theorem limsup_measure_preimage_inter_compact_le_supDiff [l.NeBot]
    {K F : Set H} (hFK : (F ∩ K).Nonempty)
    (hΦ : Continuous fun z : BoundedFn K ↦
      (⨆ h : ((↑) : K → H) ⁻¹' F, z h.val) - ⨆ h : K, z h)
    (hMbdd : ∀ᶠ i in l, ∀ᵐ ω ∂μ i, Memℓp (fun h : K ↦ M i ω h) ∞)
    (hM₀meas : AEMeasurable (fun ω ↦ lp.ofCoeffs ∞ fun h : K ↦ M₀ ω h) μ')
    (hlim : TendstoInOuterDistribution (fun i ω ↦ lp.ofCoeffs ∞ fun h : K ↦ M i ω h) l
      (μ'.map fun ω ↦ lp.ofCoeffs ∞ fun h : K ↦ M₀ ω h) μ)
    (hR : TendstoInProbability μ R l 0)
    (hmax : ∀ᶠ i in l, ∀ᵐ ω ∂μ i, ∀ h, M i ω h ≤ M i ω (Tn i ω) + R i ω) :
    let FK : Set K := ((↑) : K → H) ⁻¹' F
    let Φ : BoundedFn K → ℝ := fun z ↦ (⨆ h : FK, z h.val) - ⨆ h : K, z h
    limsup (fun i ↦ μ i (Tn i ⁻¹' (F ∩ K))) l ≤
      (μ'.map (Φ ∘ fun ω ↦ lp.ofCoeffs ∞ fun h : K ↦ M₀ ω h)) (Ici 0) := by
  intro FK Φ
  have : Nonempty K := ⟨⟨hFK.some, hFK.some_mem.2⟩⟩
  set Z : ∀ i, Ω i → BoundedFn K := fun i ω ↦ lp.ofCoeffs ∞ fun h : K ↦ M i ω h
  set Z₀ : Ω' → BoundedFn K := fun ω ↦ lp.ofCoeffs ∞ fun h : K ↦ M₀ ω h
  have hδ_le (δ : ℝ) (hδ : 0 < δ) :
      limsup (fun i ↦ μ i (Tn i ⁻¹' (F ∩ K))) l ≤ (μ'.map (Φ ∘ Z₀)) (Ici (-δ)) := by
    have hev : ∀ᶠ i in l, μ i (Tn i ⁻¹' (F ∩ K)) ≤
        μ i ((Φ ∘ Z i) ⁻¹' Ici (-δ)) + μ i {ω | δ ≤ dist (R i ω) 0} := by
      filter_upwards [hMbdd, hmax] with i hmem hm
      refine (measure_mono_ae ?_).trans (measure_union_le _ _)
      filter_upwards [hmem, hm] with ω hmemω hmω hTn
      by_cases hRδ : δ ≤ R i ω
      · exact Or.inr (hRδ.trans (by rw [Real.dist_0_eq_abs]; exact le_abs_self _))
      · refine Or.inl ?_
        have hsup : ⨆ h : K, Z i ω h ≤ (⨆ y : FK, Z i ω y.val) + R i ω := by
          refine ciSup_le fun h ↦ ?_
          rw [lp.ofCoeffs_apply hmemω]
          have h2 : M i ω (Tn i ω) ≤ ⨆ y : FK, Z i ω y.val := by
            rw [← lp.ofCoeffs_apply hmemω ⟨Tn i ω, hTn.2⟩]
            exact le_ciSup (lp.infty_bddAbove_range_comp (Z i ω) Subtype.val)
              ⟨⟨Tn i ω, hTn.2⟩, hTn.1⟩
          linarith [hmω h.val]
        simp only [Function.comp_apply, mem_preimage, mem_Ici, Φ]
        linarith
    have hcomp := (hlim.comp hΦ).limsup_measure_preimage_le (F := Ici (-δ)) isClosed_Ici
    rw [AEMeasurable.map_map_of_aemeasurable hΦ.measurable.aemeasurable hM₀meas] at hcomp
    calc limsup (fun i ↦ μ i (Tn i ⁻¹' (F ∩ K))) l
        ≤ limsup (fun i ↦ μ i ((Φ ∘ Z i) ⁻¹' Ici (-δ)) + μ i {ω | δ ≤ dist (R i ω) 0}) l :=
          limsup_le_limsup hev
      _ ≤ limsup (fun i ↦ μ i ((Φ ∘ Z i) ⁻¹' Ici (-δ))) l +
            limsup (fun i ↦ μ i {ω | δ ≤ dist (R i ω) 0}) l := ENNReal.limsup_add_le _ _
      _ ≤ (μ'.map (Φ ∘ Z₀)) (Ici (-δ)) + 0 :=
          add_le_add hcomp (tendstoInProbability_iff_dist.1 hR δ hδ).limsup_eq.le
      _ = (μ'.map (Φ ∘ Z₀)) (Ici (-δ)) := add_zero _
  have hIci : Ici (0 : ℝ) = ⋂ m : ℕ, Ici (-((m : ℝ) + 1)⁻¹) := by
    refine Set.ext fun x ↦
      ⟨fun hx ↦ mem_iInter.2 fun m ↦ le_trans (neg_nonpos.2 (by positivity)) hx, fun hx ↦ ?_⟩
    by_contra hlt
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (neg_pos.2 (lt_of_not_ge (mem_Ici.not.1 hlt)))
    have hxm : -((m : ℝ) + 1)⁻¹ ≤ x := mem_iInter.1 hx m
    rw [one_div] at hm
    linarith
  have hanti : Antitone (fun m : ℕ ↦ Ici (-((m : ℝ) + 1)⁻¹)) := fun m n hmn ↦
    Ici_subset_Ici.2 (neg_le_neg (inv_anti₀ (by positivity) (by gcongr)))
  rw [hIci, hanti.measure_iInter (fun _ ↦ isClosed_Ici.measurableSet.nullMeasurableSet)
    ⟨0, measure_ne_top _ _⟩]
  exact le_iInf fun m ↦ hδ_le _ (by positivity)

variable [TopologicalSpace H] [T2Space H] [MeasurableSpace H] [OpensMeasurableSpace H] {T : Ω' → H}

/-- For a closed `F` and compact `K`, upper semicontinuity and uniqueness of the maximizer `T`
bound the limsup of outer probabilities of `Tn i ∈ F ∩ K` by `(μ'.map T) F + (μ'.map T) Kᶜ`. -/
private theorem limsup_measure_preimage_inter_compact_le [l.NeBot]
    {K F : Set H} (hK : IsCompact K) (hF : IsClosed F)
    (hMbdd : ∀ᶠ i in l, ∀ᵐ ω ∂μ i, Memℓp (fun h : K ↦ M i ω h) ∞)
    (hM₀bdd : ∀ᵐ ω ∂μ', Memℓp (fun h : K ↦ M₀ ω h) ∞)
    (hM₀meas : AEMeasurable (fun ω ↦ lp.ofCoeffs ∞ fun h : K ↦ M₀ ω h) μ')
    (hlim : TendstoInOuterDistribution (fun i ω ↦ lp.ofCoeffs ∞ fun h : K ↦ M i ω h) l
      (μ'.map fun ω ↦ lp.ofCoeffs ∞ fun h : K ↦ M₀ ω h) μ)
    (hT : AEMeasurable T μ')
    (husc : ∀ᵐ ω ∂μ', UpperSemicontinuous (M₀ ω))
    (huniq : ∀ᵐ ω ∂μ', ∀ h, h ≠ T ω → M₀ ω h < M₀ ω (T ω))
    (hR : TendstoInProbability μ R l 0)
    (hmax : ∀ᶠ i in l, ∀ᵐ ω ∂μ i, ∀ h, M i ω h ≤ M i ω (Tn i ω) + R i ω) :
    limsup (fun i ↦ μ i (Tn i ⁻¹' (F ∩ K))) l ≤ (μ'.map T) F + (μ'.map T) Kᶜ := by
  rcases (F ∩ K).eq_empty_or_nonempty with hempty | hFK
  · simp [hempty]
  let FK : Set K := ((↑) : K → H) ⁻¹' F
  let Φ : BoundedFn K → ℝ := fun z ↦ (⨆ h : FK, z h.val) - ⨆ h : K, z h
  set Z₀ : Ω' → BoundedFn K := fun ω ↦ lp.ofCoeffs ∞ fun h : K ↦ M₀ ω h
  have hsup {κ : Type _} (e : κ → K) : Continuous fun z : BoundedFn K ↦ ⨆ k, z (e k) :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun z w ↦ by
      simpa [Real.dist_eq, dist_eq_norm] using
        Real.abs_iSup_sub_iSup_le_of_abs_le (norm_nonneg (z - w))
          fun k ↦ lp.infty_abs_apply_sub_le_norm z w (e k)).continuous
  have hΦ : Continuous Φ := (hsup (Subtype.val : FK → K)).sub (hsup (id : K → K))
  refine (limsup_measure_preimage_inter_compact_le_supDiff hFK hΦ hMbdd hM₀meas hlim hR hmax).trans
    ?_
  rw [Measure.map_apply_of_aemeasurable (hΦ.measurable.comp_aemeasurable hM₀meas)
      isClosed_Ici.measurableSet,
    Measure.map_apply_of_aemeasurable hT hF.measurableSet,
    Measure.map_apply_of_aemeasurable hT hK.isClosed.measurableSet.compl]
  refine (measure_mono_ae ?_).trans (measure_union_le _ _)
  filter_upwards [hM₀bdd, husc, huniq] with ω hmemω huscω huniqω h0
  by_cases hTK : T ω ∈ K
  · left
    by_contra hTF
    obtain ⟨x₀, hx₀, hmax₀⟩ :=
      (huscω.upperSemicontinuousOn (F ∩ K)).exists_isMaxOn hFK (hK.inter_left hF)
    have hlt : M₀ ω x₀ < M₀ ω (T ω) := huniqω x₀ fun heq ↦ hTF (by simpa [heq] using hx₀.1)
    have : Nonempty FK := ⟨⟨⟨hFK.some, hFK.some_mem.2⟩, hFK.some_mem.1⟩⟩
    have hle₁ : ⨆ y : FK, Z₀ ω y.val ≤ M₀ ω x₀ := ciSup_le fun y ↦ by
      rw [lp.ofCoeffs_apply hmemω]
      exact hmax₀ ⟨y.property, y.val.property⟩
    have hle₂ : M₀ ω (T ω) ≤ ⨆ h : K, Z₀ ω h := by
      rw [← lp.ofCoeffs_apply hmemω ⟨T ω, hTK⟩]
      exact le_ciSup (lp.infty_bddAbove_range (Z₀ ω)) ⟨T ω, hTK⟩
    exact (sub_neg.2 (hle₁.trans_lt (hlt.trans_le hle₂))).not_ge h0
  · exact Or.inr hTK

/-- **Argmax continuous mapping theorem.** Suppose random criteria `M i` on a Hausdorff space `H`
converge weakly in `ℓ^∞(K)` to `M₀` on every compact `K ⊆ H`, where almost every sample path of
`M₀` is upper semicontinuous with a unique global maximizer `T` of tight law. If `Tn` are
uniformly tight approximate maximizers of `M` up to an `o_P(1)` remainder `R`, then `Tn` converges
weakly to `μ'.map T` in the sense of Hoffmann-Jørgensen. No measurability of `Tn`, `R` or `M i` is
assumed. -/
theorem tendstoInOuterDistribution_argmax
    (hMbdd : ∀ K : Set H, IsCompact K → ∀ᶠ i in l, ∀ᵐ ω ∂μ i, Memℓp (fun h : K ↦ M i ω h) ∞)
    (hM₀bdd : ∀ K : Set H, IsCompact K → ∀ᵐ ω ∂μ', Memℓp (fun h : K ↦ M₀ ω h) ∞)
    (hM₀meas : ∀ K : Set H, IsCompact K →
      AEMeasurable (fun ω ↦ lp.ofCoeffs ∞ fun h : K ↦ M₀ ω h) μ')
    (hlim : ∀ K : Set H, IsCompact K →
      TendstoInOuterDistribution (fun i ω ↦ lp.ofCoeffs ∞ fun h : K ↦ M i ω h) l
        (μ'.map fun ω ↦ lp.ofCoeffs ∞ fun h : K ↦ M₀ ω h) μ)
    (hT : AEMeasurable T μ') (hTtight : IsTightMeasureSet {μ'.map T})
    (husc : ∀ᵐ ω ∂μ', UpperSemicontinuous (M₀ ω))
    (huniq : ∀ᵐ ω ∂μ', ∀ h, h ≠ T ω → M₀ ω h < M₀ ω (T ω))
    (htight : ∀ ε > 0, ∃ K : Set H, IsCompact K ∧
      ∀ᶠ i in l, (μ i).real {ω | Tn i ω ∉ K} ≤ ε)
    (hR : TendstoInProbability μ R l 0)
    (hmax : ∀ᶠ i in l, ∀ᵐ ω ∂μ i, ∀ h, M i ω h ≤ M i ω (Tn i ω) + R i ω) :
    TendstoInOuterDistribution Tn l (μ'.map T) μ := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendstoInOuterDistribution_iff.2 fun _ ↦ tendsto_bot
  refine tendstoInOuterDistribution_of_forall_limsup_le fun F hF ↦ ?_
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hε2 : (0 : ℝ) < (ε : ℝ) / 2 := half_pos (NNReal.coe_pos.2 hε)
  obtain ⟨K₁, hK₁, hTnK₁⟩ := htight ((ε : ℝ) / 2) hε2
  obtain ⟨K₂, hK₂, hTK₂⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 hTtight
    (ENNReal.ofReal ((ε : ℝ) / 2)) (ENNReal.ofReal_pos.2 hε2)
  set K := K₁ ∪ K₂
  have hK : IsCompact K := hK₁.union hK₂
  have hTcompl : (μ'.map T) Kᶜ ≤ ENNReal.ofReal ((ε : ℝ) / 2) :=
    (measure_mono (compl_subset_compl.2 subset_union_right)).trans (hTK₂ _ rfl)
  have hTncompl : limsup (fun i ↦ μ i {ω | Tn i ω ∉ K}) l ≤ ENNReal.ofReal ((ε : ℝ) / 2) := by
    refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [hTnK₁] with i hi
    have hsub : {ω | Tn i ω ∉ K} ⊆ {ω | Tn i ω ∉ K₁} := fun _ h h1 ↦ h (Or.inl h1)
    exact (measure_mono hsub).trans (by
      rw [← ofReal_measureReal (μ := μ i)]
      exact ENNReal.ofReal_le_ofReal hi)
  have hcover (i : ι) : μ i (Tn i ⁻¹' F) ≤ μ i (Tn i ⁻¹' (F ∩ K)) + μ i {ω | Tn i ω ∉ K} :=
    (measure_mono fun ω hω ↦ by
      by_cases hmem : Tn i ω ∈ K
      · exact Or.inl ⟨hω, hmem⟩
      · exact Or.inr hmem).trans (measure_union_le _ _)
  calc limsup (fun i ↦ μ i (Tn i ⁻¹' F)) l
      ≤ limsup (fun i ↦ μ i (Tn i ⁻¹' (F ∩ K)) + μ i {ω | Tn i ω ∉ K}) l :=
        limsup_le_limsup (.of_forall hcover)
    _ ≤ limsup (fun i ↦ μ i (Tn i ⁻¹' (F ∩ K))) l + limsup (fun i ↦ μ i {ω | Tn i ω ∉ K}) l :=
        ENNReal.limsup_add_le _ _
    _ ≤ ((μ'.map T) F + (μ'.map T) Kᶜ) + ENNReal.ofReal ((ε : ℝ) / 2) :=
        add_le_add (limsup_measure_preimage_inter_compact_le hK hF (hMbdd K hK) (hM₀bdd K hK)
          (hM₀meas K hK) (hlim K hK) hT husc huniq hR hmax) hTncompl
    _ ≤ ((μ'.map T) F + ENNReal.ofReal ((ε : ℝ) / 2)) + ENNReal.ofReal ((ε : ℝ) / 2) := by
        gcongr
    _ = (μ'.map T) F + (ε : ℝ≥0∞) := by
        rw [add_assoc, ← ENNReal.ofReal_add hε2.le hε2.le, add_halves, ENNReal.ofReal_coe_nnreal]

/-- **Argmax continuous mapping theorem in Mathlib's sense of convergence in distribution.**
Under the hypotheses of `TauCeti.tendstoInOuterDistribution_argmax`, if the approximate maximizers
`Tn i` are almost everywhere measurable, then `Tn` converges in distribution to `T`. -/
theorem tendstoInDistribution_argmax
    (hMbdd : ∀ K : Set H, IsCompact K → ∀ᶠ i in l, ∀ᵐ ω ∂μ i, Memℓp (fun h : K ↦ M i ω h) ∞)
    (hM₀bdd : ∀ K : Set H, IsCompact K → ∀ᵐ ω ∂μ', Memℓp (fun h : K ↦ M₀ ω h) ∞)
    (hM₀meas : ∀ K : Set H, IsCompact K →
      AEMeasurable (fun ω ↦ lp.ofCoeffs ∞ fun h : K ↦ M₀ ω h) μ')
    (hlim : ∀ K : Set H, IsCompact K →
      TendstoInOuterDistribution (fun i ω ↦ lp.ofCoeffs ∞ fun h : K ↦ M i ω h) l
        (μ'.map fun ω ↦ lp.ofCoeffs ∞ fun h : K ↦ M₀ ω h) μ)
    (hT : AEMeasurable T μ') (hTtight : IsTightMeasureSet {μ'.map T})
    (husc : ∀ᵐ ω ∂μ', UpperSemicontinuous (M₀ ω))
    (huniq : ∀ᵐ ω ∂μ', ∀ h, h ≠ T ω → M₀ ω h < M₀ ω (T ω))
    (htight : ∀ ε > 0, ∃ K : Set H, IsCompact K ∧
      ∀ᶠ i in l, (μ i).real {ω | Tn i ω ∉ K} ≤ ε)
    (hR : TendstoInProbability μ R l 0)
    (hmax : ∀ᶠ i in l, ∀ᵐ ω ∂μ i, ∀ h, M i ω h ≤ M i ω (Tn i ω) + R i ω)
    (hTn : ∀ i, AEMeasurable (Tn i) (μ i)) :
    TendstoInDistribution Tn l T μ μ' := by
  have h := (tendstoInOuterDistribution_iff_tendstoInDistribution hTn).1
    (tendstoInOuterDistribution_argmax hMbdd hM₀bdd hM₀meas hlim hT hTtight husc huniq
      htight hR hmax)
  exact ⟨hTn, hT, by simpa only [Measure.map_id] using h.tendsto⟩

end General

section ProperNormed

variable {ι H : Type*} [NormedAddCommGroup H] [ProperSpace H] [MeasurableSpace H]
  [OpensMeasurableSpace H] {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {μ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)] {l : Filter ι}
  {M : ∀ i, Ω i → H → ℝ} {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'}
  [IsProbabilityMeasure μ'] {M₀ : Ω' → H → ℝ} {T : Ω' → H} {Tn : ∀ i, Ω i → H}
  {R : ∀ i, Ω i → ℝ}

/-- **Argmax continuous mapping theorem in a proper normed group** (such as `ℝ^k`). Tightness of
the limit law is automatic, and uniform tightness of `Tn` is replaced by boundedness in
probability (`TauCeti.IsBoundedInProbabilityAlong`). -/
theorem tendstoInOuterDistribution_argmax_of_isBoundedInProbabilityAlong
    (hMbdd : ∀ K : Set H, IsCompact K → ∀ᶠ i in l, ∀ᵐ ω ∂μ i, Memℓp (fun h : K ↦ M i ω h) ∞)
    (hM₀bdd : ∀ K : Set H, IsCompact K → ∀ᵐ ω ∂μ', Memℓp (fun h : K ↦ M₀ ω h) ∞)
    (hM₀meas : ∀ K : Set H, IsCompact K →
      AEMeasurable (fun ω ↦ lp.ofCoeffs ∞ fun h : K ↦ M₀ ω h) μ')
    (hlim : ∀ K : Set H, IsCompact K →
      TendstoInOuterDistribution (fun i ω ↦ lp.ofCoeffs ∞ fun h : K ↦ M i ω h) l
        (μ'.map fun ω ↦ lp.ofCoeffs ∞ fun h : K ↦ M₀ ω h) μ)
    (hT : AEMeasurable T μ')
    (husc : ∀ᵐ ω ∂μ', UpperSemicontinuous (M₀ ω))
    (huniq : ∀ᵐ ω ∂μ', ∀ h, h ≠ T ω → M₀ ω h < M₀ ω (T ω))
    (hbdd : IsBoundedInProbabilityAlong μ Tn l)
    (hR : TendstoInProbability μ R l 0)
    (hmax : ∀ᶠ i in l, ∀ᵐ ω ∂μ i, ∀ h, M i ω h ≤ M i ω (Tn i ω) + R i ω) :
    TendstoInOuterDistribution Tn l (μ'.map T) μ := by
  have hTtight : IsTightMeasureSet {μ'.map T} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    obtain ⟨n, hn⟩ :=
      ((Measure.tendsto_measure_nndist_ge_atTop (μ'.map T) 0).eventually (gt_mem_nhds hε)).exists
    refine ⟨Metric.closedBall 0 (n : ℝ), isCompact_closedBall 0 n, ?_⟩
    rintro _ rfl
    refine (measure_mono fun x hx ↦ ?_).trans hn.le
    rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hx
    simpa [← NNReal.coe_le_coe] using hx.le
  have htight : ∀ ε > 0, ∃ K : Set H, IsCompact K ∧
      ∀ᶠ i in l, (μ i).real {ω | Tn i ω ∉ K} ≤ ε := by
    intro ε hε
    obtain ⟨C, -, hC⟩ := isBoundedInProbabilityAlong_iff.1 hbdd ε hε
    refine ⟨Metric.closedBall 0 C, isCompact_closedBall 0 C, ?_⟩
    simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hC
  exact tendstoInOuterDistribution_argmax hMbdd hM₀bdd hM₀meas hlim hT hTtight husc huniq
    htight hR hmax

/-- **Argmax continuous mapping theorem in a proper normed group for measurable estimators**,
giving Mathlib's convergence in distribution. -/
theorem tendstoInDistribution_argmax_of_isBoundedInProbabilityAlong
    (hMbdd : ∀ K : Set H, IsCompact K → ∀ᶠ i in l, ∀ᵐ ω ∂μ i, Memℓp (fun h : K ↦ M i ω h) ∞)
    (hM₀bdd : ∀ K : Set H, IsCompact K → ∀ᵐ ω ∂μ', Memℓp (fun h : K ↦ M₀ ω h) ∞)
    (hM₀meas : ∀ K : Set H, IsCompact K →
      AEMeasurable (fun ω ↦ lp.ofCoeffs ∞ fun h : K ↦ M₀ ω h) μ')
    (hlim : ∀ K : Set H, IsCompact K →
      TendstoInOuterDistribution (fun i ω ↦ lp.ofCoeffs ∞ fun h : K ↦ M i ω h) l
        (μ'.map fun ω ↦ lp.ofCoeffs ∞ fun h : K ↦ M₀ ω h) μ)
    (hT : AEMeasurable T μ')
    (husc : ∀ᵐ ω ∂μ', UpperSemicontinuous (M₀ ω))
    (huniq : ∀ᵐ ω ∂μ', ∀ h, h ≠ T ω → M₀ ω h < M₀ ω (T ω))
    (hbdd : IsBoundedInProbabilityAlong μ Tn l)
    (hR : TendstoInProbability μ R l 0)
    (hmax : ∀ᶠ i in l, ∀ᵐ ω ∂μ i, ∀ h, M i ω h ≤ M i ω (Tn i ω) + R i ω)
    (hTn : ∀ i, AEMeasurable (Tn i) (μ i)) :
    TendstoInDistribution Tn l T μ μ' := by
  have h := (tendstoInOuterDistribution_iff_tendstoInDistribution hTn).1
    (tendstoInOuterDistribution_argmax_of_isBoundedInProbabilityAlong hMbdd hM₀bdd hM₀meas hlim
      hT husc huniq hbdd hR hmax)
  exact ⟨hTn, hT, by simpa only [Measure.map_id] using h.tendsto⟩

end ProperNormed

end TauCeti
