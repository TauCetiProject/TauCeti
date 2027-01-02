/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.HighDimensional.MultipleTesting.FalseDiscoveryRate.StepUp
import TauCeti.MeasureTheory.MeasurableSpace.Pi.SplitAt

/-!
# False discovery rate of the Benjamini–Hochberg procedure

The Benjamini–Hochberg procedure at level `α` is the step-up procedure with `β(k) = k`: for p-values
`p₁, …, pₘ` it rejects those that are at most `α K / m`, where `K` is the largest `k` such that at
least `k` of the p-values are at most `α k / m`. Its false discovery rate is the mean of the false
discovery proportion `|R ∩ I₀| / max(|R|, 1)`, where `R` is the rejection set and `I₀` the set of
true null hypotheses, of cardinality `m₀`.

For `α ≥ 0`, the false discovery rate is at most `α m₀ / m` if the null p-values are valid and
the p-values are weakly positively regression dependent on `I₀`. For `α ∈ [0, 1]`, the rate equals
`α m₀ / m` if each null p-value is uniform on `[0, 1]` and independent of the family of the others.

## Main statements

* `TauCeti.bh_fdr_le`: the bound under weak positive regression dependence. By
  `TauCeti.isWPRD_of_isPRDS` and `TauCeti.isPRDS_of_indepFun` it applies to positively regression
  dependent p-values, and to null p-values that are independent of the others.
* `TauCeti.bh_fdr_eq`: the exact value for independent uniform null p-values.

## Implementation notes

Both proofs write the false discovery rate as
`∑ i ∈ I₀, ∑ k, k⁻¹ μ(pᵢ ≤ α k / m, K = k)`, `1 ≤ k ≤ m`. For the bound, `μ(pᵢ ≤ α k / m) ≤ α k / m`
and the conditional probabilities `μ(K ≤ k | pᵢ ≤ u)`, which are nondecreasing in `u`, give a
telescoping sum. For the equality, `K` is replaced by the count with `pᵢ` set to `0`, which is
independent of `pᵢ` and at least `1`.

## References

* C. Giraud, *Introduction to High-Dimensional Statistics*, 2nd ed., CRC Press, 2021, Theorem 10.5.
* T. Dickhaus, *Simultaneous Statistical Inference*, Springer, 2014, Theorem 5.3.

The proof of the equality is adapted from B. Braams, `lean-CKSD`,
`CKSD/Nonparametric/HighDimensional/FalseDiscoveryRate.lean`,
<https://github.com/bjbraams/lean-CKSD>, which proves the inequality for independent p-values.
-/

public section

open Finset MeasureTheory ProbabilityTheory

namespace TauCeti

variable {m : ℕ} {α : ℝ}

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : Ω → Fin m → ℝ} {I₀ : Finset (Fin m)}

/-- **The Benjamini–Hochberg procedure controls the false discovery rate** under weak positive
regression dependence. If the p-values `p i`, `i ∈ I₀`, of the true null hypotheses are valid and
the vector `p` of all `m` p-values is weakly positively regression dependent on `I₀`, then for every
`α ≥ 0` the false discovery rate at level `α` is at most `α |I₀| / m`. For `m = 0` both sides are
`0`. -/
theorem bh_fdr_le [IsZeroOrProbabilityMeasure μ] (hp : AEMeasurable p μ) (hα : 0 ≤ α)
    (hvalid : ∀ i ∈ I₀, IsValidPValue μ (fun ω ↦ p ω i)) (hW : IsWPRD μ p I₀) :
    ∫ ω, falseDiscoveryProportion I₀ (stepUpRejections (fun k ↦ (k : ℝ)) α (p ω)) ∂μ ≤
      α * #I₀ / m := by
  rw [integral_falseDiscoveryProportion_stepUpRejections_eq_sum Nat.mono_cast hp hα]
  refine (sum_le_card_nsmul I₀ _ (α / m) fun i hi ↦ ?_).trans_eq
    (by rw [nsmul_eq_mul, mul_div_assoc', mul_comm])
  -- `c k` is the threshold and `f k u` the conditional probability of `K ≤ k` given `p i ≤ u`.
  let K : (Fin m → ℝ) → ℕ := stepUpCount (fun k ↦ (k : ℝ)) α
  let c : ℕ → ℝ := fun k ↦ α * k / m
  let f : ℕ → ℝ → ℝ := fun k u ↦
    μ.real ({ω | p ω ∈ {x | K x ≤ k}} ∩ {ω | p ω i ≤ u}) / μ.real {ω | p ω i ≤ u}
  have hD (k : ℕ) : MeasurableSet {x | K x ≤ k} :=
    measurableSet_le (measurable_stepUpCount _ α) measurable_const
  have hmono (k : ℕ) : f k (c k) ≤ f k (c (k + 1)) := by
    have hc : c k ≤ c (k + 1) := by simp only [c]; gcongr; simp
    rcases (measureReal_nonneg (μ := μ) (s := {ω | p ω i ≤ c k})).eq_or_lt with h0 | h0
    · simp only [f, ← h0, div_zero]
      positivity
    · exact isWPRD_iff.1 hW i hi _ (hD k) (fun _ _ h ↦ (stepUpCount_antitone _ α h).trans) h0
        (h0.trans_le (measureReal_mono fun ω hω ↦ hω.trans hc)) hc
  have hterm (k : ℕ) : ((k + 1 : ℕ) : ℝ)⁻¹ * μ.real {ω | p ω i ≤ c (k + 1) ∧ K (p ω) = k + 1} ≤
      α / m * (f (k + 1) (c (k + 1)) - f k (c (k + 1))) := by
    set A := {ω | p ω i ≤ c (k + 1)}
    -- The event `K = k + 1` is the difference of `K ≤ k + 1` and `K ≤ k`.
    have hdiff : μ.real {ω | p ω i ≤ c (k + 1) ∧ K (p ω) = k + 1} =
        μ.real ({ω | p ω ∈ {x | K x ≤ k + 1}} ∩ A) - μ.real ({ω | p ω ∈ {x | K x ≤ k}} ∩ A) := by
      rw [← measureReal_inter_add_sdiff₀ (s := {ω | p ω ∈ {x | K x ≤ k + 1}} ∩ A)
        (hp.nullMeasurableSet_preimage (hD k)), eq_sub_iff_add_eq, add_comm]
      congr 2 <;> ext ω <;> simp [A] <;> grind
    have hA : μ.real A ≤ α / m * (k + 1 : ℕ) :=
      ((hvalid i hi).measureReal_le (by positivity)).trans_eq (by ring)
    rw [hdiff, ← sub_div, ← mul_div_assoc]
    rcases (measureReal_nonneg (μ := μ) (s := A)).eq_or_lt with h0 | h0
    · rw [← h0, div_zero, measureReal_mono_null Set.inter_subset_right h0.symm,
        measureReal_mono_null Set.inter_subset_right h0.symm, sub_zero, mul_zero]
    · have hd := hdiff ▸ measureReal_nonneg (μ := μ)
        (s := {ω | p ω i ≤ c (k + 1) ∧ K (p ω) = k + 1})
      rw [le_div_iff₀ h0, mul_right_comm]
      gcongr
      rwa [inv_mul_le_iff₀ (by positivity), mul_comm]
  -- Telescoping: each conditional probability increases with the threshold.
  have htel (n : ℕ) : ∑ k ∈ range n, (f (k + 1) (c (k + 1)) - f k (c (k + 1))) ≤ f n (c n) := by
    induction n with
    | zero => simpa using (by positivity : 0 ≤ f 0 (c 0))
    | succ n ih => rw [sum_range_succ]; linarith [hmono n]
  calc _ ≤ ∑ k ∈ range m, α / m * (f (k + 1) (c (k + 1)) - f k (c (k + 1))) :=
      sum_le_sum fun k _ ↦ hterm k
    _ ≤ α / m := by
      rw [← mul_sum]
      exact mul_le_of_le_one_right (by positivity) ((htel m).trans (div_le_one_of_le₀
        (measureReal_mono Set.inter_subset_right) measureReal_nonneg))

/-- For `α ∈ [0, 1]`, a uniform null p-value independent of the others contributes `α / m` to the
false discovery rate. -/
private theorem sum_inv_mul_measureReal_bh_eq [IsProbabilityMeasure μ] (hp : AEMeasurable p μ)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) {i : Fin m}
    (hunif : ∀ t ∈ Set.Icc (0 : ℝ) 1, μ.real {ω | p ω i ≤ t} = t)
    (hind : IndepFun (fun ω ↦ p ω i) (fun ω (j : {j // j ≠ i}) ↦ p ω j) μ) :
    ∑ k ∈ range m, ((k + 1 : ℕ) : ℝ)⁻¹ * μ.real {ω | p ω i ≤ α * (k + 1 : ℕ) / m ∧
      stepUpCount (fun k ↦ (k : ℝ)) α (p ω) = k + 1} = α / m := by
  have hm : 0 < (m : ℝ) := Nat.cast_pos.2 i.pos
  -- The count with `p i` replaced by `0` is a function `G` of the other p-values.
  let ext0 : ({j // j ≠ i} → ℝ) → Fin m → ℝ :=
    fun y ↦ (MeasurableEquiv.piSplitAt i fun _ ↦ ℝ).symm (0, y)
  have hupd (ω : Ω) : ext0 (fun j ↦ p ω j) = Function.update (p ω) i 0 := by
    simpa only [↓MeasurableEquiv.symm_apply_apply, MeasurableEquiv.piSplitAt_apply] using
      (MeasurableEquiv.update_piSplitAt_symm (α := fun _ ↦ ℝ) i
        (MeasurableEquiv.piSplitAt i (fun _ ↦ ℝ) (p ω)) 0).symm
  let G : ({j // j ≠ i} → ℝ) → ℕ := fun y ↦ stepUpCount (fun k ↦ (k : ℝ)) α (ext0 y)
  have hG : Measurable G := (measurable_stepUpCount _ α).comp
    ((MeasurableEquiv.measurable _).comp measurable_prodMk_left)
  let N : Ω → ℕ := fun ω ↦ G fun j ↦ p ω j
  have hN : AEMeasurable N μ := hG.comp_aemeasurable
    (aemeasurable_pi_iff.2 fun j ↦ aemeasurable_pi_iff.1 hp j)
  have hterm : ∀ k ∈ range m, ((k + 1 : ℕ) : ℝ)⁻¹ * μ.real {ω | p ω i ≤ α * (k + 1 : ℕ) / m ∧
      stepUpCount (fun k ↦ (k : ℝ)) α (p ω) = k + 1} = α / m * μ.real (N ⁻¹' {k + 1}) := by
    intro k hk
    have hkm : ((k + 1 : ℕ) : ℝ) ≤ m := Nat.cast_le.2 (mem_range.1 hk)
    have hc : α * (k + 1 : ℕ) / m ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by have := hα.1; positivity, (div_le_one hm).2 (by nlinarith [hα.1, hα.2])⟩
    have hset : {ω | p ω i ≤ α * (k + 1 : ℕ) / m ∧
        stepUpCount (fun k ↦ (k : ℝ)) α (p ω) = k + 1} =
        (fun ω ↦ p ω i) ⁻¹' Set.Iic (α * (k + 1 : ℕ) / m) ∩
          (fun ω (j : {j // j ≠ i}) ↦ p ω j) ⁻¹' (G ⁻¹' {k + 1}) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic,
        Set.mem_singleton_iff, G, hupd]
      exact and_congr_right fun h ↦
        (stepUpCount_update_eq_iff Nat.mono_cast hα.1 h hc.1).symm
    have hu : μ.real ((fun ω ↦ p ω i) ⁻¹' Set.Iic _) = _ := hunif _ hc
    rw [hset, measureReal_def, hind.measure_inter_preimage_eq_mul _ _ measurableSet_Iic
      (hG (measurableSet_singleton _)), ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
      hu, ← mul_assoc]
    congr 1
    field_simp
  rw [sum_congr rfl hterm, ← mul_sum]
  -- That count lies between `1` and `m`.
  have hN1 (ω : Ω) : ∃ k ∈ range m, N ω = k + 1 := by
    have h1 : 1 ≤ N ω := one_le_stepUpCount_of_le (i := i) (by
      simp [ext0, div_nonneg hα.1 (Nat.cast_nonneg m)])
    have h2 : N ω ≤ m := stepUpCount_le _ α _
    exact ⟨N ω - 1, mem_range.2 (by omega), by omega⟩
  have huniv : ⋃ k ∈ range m, N ⁻¹' {k + 1} = Set.univ :=
    Set.eq_univ_of_forall fun ω ↦ by simpa using hN1 ω
  have hsum : ∑ k ∈ range m, μ.real (N ⁻¹' {k + 1}) = 1 := by
    rw [← measureReal_biUnion_finset₀ (fun k _ l _ hkl ↦ ?_)
      fun k _ ↦ hN.nullMeasurableSet_preimage (measurableSet_singleton _)]
    · rw [huniv, probReal_univ]
    · exact (Disjoint.preimage N (by simpa using hkl)).aedisjoint
  rw [hsum, mul_one]

/-- **Exact false discovery rate of the Benjamini–Hochberg procedure.** If each p-value `p i`,
`i ∈ I₀`, of a true null hypothesis is uniform on `[0, 1]`, that is `μ {p i ≤ t} = t` for
`t ∈ [0, 1]`, and independent of the family of all the other p-values, then for `α ∈ [0, 1]` the
false discovery rate at level `α` is `α |I₀| / m`. For `m = 0` both sides are `0`. -/
theorem bh_fdr_eq (hp : AEMeasurable p μ) (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hunif : ∀ i ∈ I₀, ∀ t ∈ Set.Icc (0 : ℝ) 1, μ.real {ω | p ω i ≤ t} = t)
    (hind : ∀ i ∈ I₀, IndepFun (fun ω ↦ p ω i) (fun ω (j : {j // j ≠ i}) ↦ p ω j) μ) :
    ∫ ω, falseDiscoveryProportion I₀ (stepUpRejections (fun k ↦ (k : ℝ)) α (p ω)) ∂μ =
      α * #I₀ / m := by
  rcases I₀.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
  · simp [falseDiscoveryProportion_def]
  -- Uniformity and independence of one null p-value force the total mass to be `1`.
  have hμ : IsProbabilityMeasure μ := by
    have h1 := hunif i₀ hi₀ 1 (by simp)
    have h2 : μ {ω | p ω i₀ ≤ 1} = 1 := (ENNReal.toReal_eq_one_iff _).1 h1
    have h3 := (hind i₀ hi₀).measure_inter_preimage_eq_mul (Set.Iic 1) Set.univ measurableSet_Iic
      .univ
    rw [Set.preimage_univ, Set.inter_univ] at h3
    exact ⟨by simpa [Set.preimage, h2] using h3.symm⟩
  rw [integral_falseDiscoveryProportion_stepUpRejections_eq_sum Nat.mono_cast hp hα.1]
  rw [sum_congr rfl fun i hi ↦ sum_inv_mul_measureReal_bh_eq hp hα (hunif i hi) (hind i hi),
    sum_const, nsmul_eq_mul, mul_div_assoc', mul_comm]

end TauCeti
