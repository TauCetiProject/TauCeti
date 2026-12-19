/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Kernel.CondDistrib
public import TauCeti.Statistics.HighDimensional.BenjaminiHochberg

/-!
# Multiple testing: step-up procedures and positive regression dependence

We test `m` hypotheses with p-values `x : Fin m → ℝ`; the true null hypotheses form a set
`I₀ : Finset (Fin m)`.

* The false discovery proportion of a rejection set `R` is `|R ∩ I₀| / max (|R|, 1)`
  (`TauCeti.falseDiscoveryProportion`). It lies in `[0, 1]` and vanishes for `R = ∅`.
* A p-value `q` is valid (super-uniform) under `μ` if `μ {q ≤ t} ≤ t` for `t ∈ [0, 1]`
  (`TauCeti.IsValidPValue`); under a probability measure this extends to all `t ≥ 0`.
* For thresholds `α β(k) / m`, the step-up count `K` is the largest `k ≤ m` such that at least
  `k` p-values are at most `α β(k) / m` (`TauCeti.stepUpCount`), and the step-up procedure rejects
  the hypotheses whose p-values are at most `α β(K) / m` when `K ≥ 1`
  (`TauCeti.stepUpRejections`). For nondecreasing `β` and `α ≥ 0` it rejects exactly `K`
  hypotheses. For `β(k) = k` this is the Benjamini–Hochberg procedure, and the count is
  `TauCeti.benjaminiHochbergCount`.
* For random p-values `p : Ω → Fin m → ℝ`, positive regression dependence on the subset `I₀`
  (`TauCeti.IsPRDS`, Dickhaus, Def 5.1) asks for every `i ∈ I₀` a version of the conditional law
  of `p` given `p i` that is nondecreasing in the conditioning value on every measurable upper set.
  The weaker condition `TauCeti.IsWPRD` (Giraud, (10.14)) asks that
  `u ↦ μ (p ∈ D, p i ≤ u) / μ (p i ≤ u)` be nondecreasing.

## Main results

* `TauCeti.card_stepUpRejections`: for nondecreasing `β` and `α ≥ 0` the step-up procedure rejects
  exactly `K` hypotheses.
* `TauCeti.stepUpCount_natCast`, `TauCeti.stepUpRejections_natCast`: for `β(k) = k` the step-up
  count is the Benjamini–Hochberg count and, for `α ≥ 0`, the rejection set is
  `{i | x i ≤ K α / m}`, with `K` the count.
* `TauCeti.isPRDS_of_indepFun`: p-values each of whose null coordinates is independent of the other
  coordinates are PRDS on the nulls.
* `TauCeti.isWPRD_of_isPRDS`: PRDS implies weak positive regression dependence.

## Implementation notes

Increasing sets of p-value vectors are Mathlib's upper sets `IsUpperSet` for the coordinatewise
order on `Fin m → ℝ`. The version of the conditional law in `isPRDS_of_indepFun` is the law of the
other coordinates with coordinate `i` set to the conditioning value.

## References

* T. Dickhaus, *Simultaneous Statistical Inference*, Springer, 2014, Def 5.1 (pp. 72–73) and
  Def 5.6 (p. 80).
* C. Giraud, *Introduction to High-Dimensional Statistics*, 2nd ed., CRC Press, 2021, §10.2
  ((10.9), pp. 208–209, and (10.14), p. 211).
-/

public section

open MeasureTheory ProbabilityTheory Finset

namespace TauCeti

variable {m : ℕ}

/-! ### False discovery proportion and valid p-values -/

/-- The false discovery proportion `|R ∩ I₀| / max (|R|, 1)` of the rejection set `R` when the true
null hypotheses are `I₀`. -/
noncomputable def falseDiscoveryProportion (I₀ R : Finset (Fin m)) : ℝ :=
  (#(R ∩ I₀) : ℝ) / max (#R : ℝ) 1

/-- The false discovery proportion is nonnegative. -/
theorem falseDiscoveryProportion_nonneg (I₀ R : Finset (Fin m)) :
    0 ≤ falseDiscoveryProportion I₀ R := by
  unfold falseDiscoveryProportion
  positivity

/-- The false discovery proportion is at most `1`. -/
theorem falseDiscoveryProportion_le_one (I₀ R : Finset (Fin m)) :
    falseDiscoveryProportion I₀ R ≤ 1 := by
  unfold falseDiscoveryProportion
  rw [div_le_one (by positivity)]
  exact le_max_of_le_left (mod_cast card_le_card inter_subset_left)

/-- Rejecting nothing makes no false discovery. -/
@[simp]
theorem falseDiscoveryProportion_empty (I₀ : Finset (Fin m)) :
    falseDiscoveryProportion I₀ ∅ = 0 := by
  simp [falseDiscoveryProportion]

/-- A nonempty rejection set of true null hypotheses only has false discovery proportion `1`. -/
theorem falseDiscoveryProportion_eq_one_of_subset {I₀ R : Finset (Fin m)} (hR : R.Nonempty)
    (hRI : R ⊆ I₀) : falseDiscoveryProportion I₀ R = 1 := by
  have h1 : (1 : ℝ) ≤ #R := mod_cast hR.card_pos
  rw [falseDiscoveryProportion, inter_eq_left.2 hRI, max_eq_left h1,
    div_self (by positivity)]

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A p-value `q` is valid (super-uniform) under `μ` if `μ {q ≤ t} ≤ t` for every `t ∈ [0, 1]`. -/
def IsValidPValue (μ : Measure Ω) (q : Ω → ℝ) : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) 1, μ.real {ω | q ω ≤ t} ≤ t

/-- Under a probability measure (or the zero measure), a valid p-value satisfies
`μ {q ≤ t} ≤ t` for every `t ≥ 0`. -/
theorem IsValidPValue.measureReal_le {μ : Measure Ω} [IsZeroOrProbabilityMeasure μ] {q : Ω → ℝ}
    (hq : IsValidPValue μ q) {t : ℝ} (ht : 0 ≤ t) : μ.real {ω | q ω ≤ t} ≤ t := by
  rcases le_total t 1 with h | h
  · exact hq t ⟨ht, h⟩
  · exact measureReal_le_one.trans h

/-! ### Step-up procedures -/

/-- The step-up count with thresholds `α β(k) / m`: the largest `k ≤ m` such that at least `k` of
the p-values `x` are at most `α β(k) / m`, and `0` when no `k ≥ 1` qualifies. -/
noncomputable def stepUpCount (β : ℕ → ℝ) (α : ℝ) (x : Fin m → ℝ) : ℕ :=
  Nat.findGreatest (fun k ↦ k ≤ #{i | x i ≤ α * β k / m}) m

/-- The rejection set of the step-up procedure with thresholds `α β(k) / m`: the hypotheses whose
p-values are at most `α β(K) / m` for the step-up count `K`, and none when `K = 0`. -/
noncomputable def stepUpRejections (β : ℕ → ℝ) (α : ℝ) (x : Fin m → ℝ) : Finset (Fin m) :=
  if stepUpCount β α x = 0 then ∅
  else ({i | x i ≤ α * β (stepUpCount β α x) / m} : Finset (Fin m))

/-- The step-up count is at most the number of p-values. -/
theorem stepUpCount_le (β : ℕ → ℝ) (α : ℝ) (x : Fin m → ℝ) : stepUpCount β α x ≤ m :=
  Nat.findGreatest_le m

/-- Every `k` such that at least `k` p-values are at most `α β(k) / m` is at most the step-up
count. -/
theorem le_stepUpCount (β : ℕ → ℝ) (α : ℝ) (x : Fin m → ℝ) {k : ℕ}
    (h : k ≤ #{i | x i ≤ α * β k / m}) : k ≤ stepUpCount β α x :=
  Nat.le_findGreatest (h.trans ((card_le_univ _).trans_eq (Fintype.card_fin m))) h

/-- At least `K` p-values are at most `α β(K) / m`, where `K` is the step-up count. -/
theorem stepUpCount_le_card_filter (β : ℕ → ℝ) (α : ℝ) (x : Fin m → ℝ) :
    stepUpCount β α x ≤ #{i | x i ≤ α * β (stepUpCount β α x) / m} :=
  Nat.findGreatest_spec (P := fun k ↦ k ≤ #{i | x i ≤ α * β k / m}) (Nat.zero_le m)
    (Nat.zero_le _)

/-- The step-up count is at most `k` iff every `j > k` fails to qualify. -/
theorem stepUpCount_le_iff (β : ℕ → ℝ) (α : ℝ) (x : Fin m → ℝ) {k : ℕ} :
    stepUpCount β α x ≤ k ↔ ∀ j, k < j → #{i | x i ≤ α * β j / m} < j := by
  refine ⟨fun h j hj ↦ lt_of_not_ge fun hq ↦ ?_, fun h ↦ le_of_not_gt fun hk ↦ ?_⟩
  · exact absurd ((le_stepUpCount β α x hq).trans h) (not_le.2 hj)
  · exact absurd (stepUpCount_le_card_filter β α x) (not_le.2 (h _ hk))

/-- The step-up count is antitone in the p-values. -/
theorem stepUpCount_antitone (β : ℕ → ℝ) (α : ℝ) :
    Antitone (stepUpCount (m := m) β α) := fun _ _ hxy ↦
  Nat.findGreatest_mono_left (fun _ hk ↦
    hk.trans (card_le_card (monotone_filter_right _ fun i _ hi ↦ (hxy i).trans hi))) m

/-- For nondecreasing `β` and `α ≥ 0`, the step-up procedure rejects exactly `K` hypotheses,
where `K` is the step-up count. -/
theorem card_stepUpRejections {β : ℕ → ℝ} (hβ : Monotone β) {α : ℝ} (hα : 0 ≤ α)
    (x : Fin m → ℝ) : #(stepUpRejections β α x) = stepUpCount β α x := by
  rw [stepUpRejections]
  split_ifs with h0
  · rw [h0, card_empty]
  set k := stepUpCount β α x
  have hk : k ≤ #{i | x i ≤ α * β k / m} := stepUpCount_le_card_filter β α x
  refine le_antisymm ?_ hk
  -- The number `c` of p-values at most `α β(k) / m` qualifies itself, since `β k ≤ β c`.
  refine le_stepUpCount β α x (card_le_card (monotone_filter_right _ fun i _ hi ↦ hi.trans ?_))
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hβ hk) hα) (Nat.cast_nonneg _)

/-- For `β(k) = k` the step-up count is the Benjamini–Hochberg count. -/
theorem stepUpCount_natCast (α : ℝ) (x : Fin m → ℝ) :
    stepUpCount (fun k ↦ (k : ℝ)) α x = benjaminiHochbergCount x α := by
  simp only [stepUpCount, benjaminiHochbergCount_def, mul_comm α]

/-- For `β(k) = k` and `α ≥ 0`, the step-up procedure is the Benjamini–Hochberg procedure: it
rejects the hypotheses whose p-values are at most `K α / m`, where `K` is the Benjamini–Hochberg
count. -/
theorem stepUpRejections_natCast {α : ℝ} (hα : 0 ≤ α) (x : Fin m → ℝ) :
    stepUpRejections (fun k ↦ (k : ℝ)) α x =
      ({i | x i ≤ benjaminiHochbergCount x α * α / m} : Finset (Fin m)) := by
  rw [stepUpRejections, stepUpCount_natCast]
  split_ifs with h0
  · -- A p-value at most `0` would make `k = 1` qualify.
    refine (eq_empty_of_forall_notMem fun i hi ↦ ?_).symm
    rw [mem_filter, h0, Nat.cast_zero, zero_mul, zero_div] at hi
    have h1 : 1 ≤ #{j | x j ≤ (1 : ℕ) * α / m} :=
      card_pos.2 ⟨i, mem_filter.2 ⟨mem_univ i, hi.2.trans (by positivity)⟩⟩
    exact absurd (le_benjaminiHochbergCount x α h1) (by omega)
  · simp only [mul_comm α]

/-! ### Positive regression dependence -/

/-- Weak positive regression dependence of the p-values `p` on the null coordinates `I₀` (Giraud,
(10.14)): for every `i ∈ I₀` and every measurable upper set `D`, the ratio
`μ (p ∈ D, p i ≤ u) / μ (p i ≤ u)` is nondecreasing in `u` where the denominator is positive. -/
def IsWPRD (μ : Measure Ω) (p : Ω → Fin m → ℝ) (I₀ : Finset (Fin m)) : Prop :=
  ∀ i ∈ I₀, ∀ D : Set (Fin m → ℝ), MeasurableSet D → IsUpperSet D →
    MonotoneOn (fun u ↦ μ.real ({ω | p ω ∈ D} ∩ {ω | p ω i ≤ u}) / μ.real {ω | p ω i ≤ u})
      {u | 0 < μ.real {ω | p ω i ≤ u}}

/-- Positive regression dependence of the p-values `p` on the subset `I₀` (Dickhaus, Def 5.1): for
every `i ∈ I₀` some version `κ` of the conditional law of `p` given `p i` has `t ↦ κ t D`
nondecreasing for every measurable upper set `D`. -/
def IsPRDS (μ : Measure Ω) [IsFiniteMeasure μ] (p : Ω → Fin m → ℝ) (I₀ : Finset (Fin m)) :
    Prop :=
  ∀ i ∈ I₀, ∃ κ : Kernel ℝ (Fin m → ℝ),
    condDistrib p (fun ω ↦ p ω i) μ =ᵐ[μ.map (fun ω ↦ p ω i)] κ ∧
      ∀ D : Set (Fin m → ℝ), MeasurableSet D → IsUpperSet D → Monotone (fun t ↦ κ t D)

/-- The vector with coordinate `i` equal to `z.1` and the other coordinates given by `z.2`. -/
private def insertCoord (i : Fin m) (z : ℝ × ({j // j ≠ i} → ℝ)) : Fin m → ℝ :=
  fun j ↦ if h : j = i then z.1 else z.2 ⟨j, h⟩

private lemma measurable_insertCoord (i : Fin m) : Measurable (insertCoord i) := by
  refine measurable_pi_iff.2 fun j ↦ ?_
  by_cases h : j = i
  · simpa [insertCoord, h] using measurable_fst
  · simp only [insertCoord, h, dite_false]
    fun_prop

private lemma monotone_insertCoord (i : Fin m) (r : {j // j ≠ i} → ℝ) :
    Monotone fun t ↦ insertCoord i (t, r) := fun t t' htt' j ↦ by
  by_cases h : j = i <;> simp [insertCoord, h, htt']

/-- Independence of each null p-value from the other p-values gives positive regression
dependence on the nulls. -/
theorem isPRDS_of_indepFun {μ : Measure Ω} [IsFiniteMeasure μ] {p : Ω → Fin m → ℝ}
    (hp : Measurable p) {I₀ : Finset (Fin m)}
    (hind : ∀ i ∈ I₀, IndepFun (fun ω ↦ p ω i) (fun ω (j : {j // j ≠ i}) ↦ p ω j) μ) :
    IsPRDS μ p I₀ := by
  intro i hi
  set X := fun ω ↦ p ω i
  set Y := fun ω (j : {j // j ≠ i}) ↦ p ω j
  have hX : Measurable X := (measurable_pi_apply i).comp hp
  have hY : Measurable Y := measurable_pi_iff.2 fun j ↦ (measurable_pi_apply _).comp hp
  set g := insertCoord i
  have hg := measurable_insertCoord i
  -- The version: the law of the other coordinates, with coordinate `i` set to `t`.
  let κ : Kernel ℝ (Fin m → ℝ) := (Kernel.id ×ₖ Kernel.const ℝ (μ.map Y)).map g
  have hκ : ∀ t D, MeasurableSet D → κ t D = μ.map Y {r | g (t, r) ∈ D} := fun t D hD ↦ by
    rw [Kernel.map_apply _ hg, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
      Measure.dirac_prod, Measure.map_apply hg hD, Measure.map_apply measurable_prodMk_left
        (hg hD)]
    rfl
  refine ⟨κ, condDistrib_ae_eq_of_measure_eq_compProd hX.aemeasurable hp.aemeasurable ?_,
    fun D hD hDup t t' htt' ↦ ?_⟩
  · have hF : Measurable fun z : ℝ × ({j // j ≠ i} → ℝ) ↦ (z.1, g z) := measurable_fst.prodMk hg
    have hp_eq : (fun ω ↦ (X ω, p ω)) = (fun z ↦ (z.1, g z)) ∘ fun ω ↦ (X ω, Y ω) := by
      funext ω
      refine Prod.ext rfl (funext fun j ↦ ?_)
      by_cases h : j = i
      · subst h
        simp [g, insertCoord, X]
      · simp [g, insertCoord, Y, h]
    ext S hS
    rw [hp_eq, ← Measure.map_map hF (hX.prodMk hY),
      (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).1 (hind i hi),
      Measure.map_apply hF hS, Measure.prod_apply (hF hS), Measure.compProd_apply hS]
    refine lintegral_congr fun t ↦ ?_
    rw [hκ t _ (measurable_prodMk_left hS)]
    rfl
  · change κ t D ≤ κ t' D
    rw [hκ t D hD, hκ t' D hD]
    exact measure_mono fun r hr ↦ hDup (monotone_insertCoord i r htt') hr

/-- Under a version `κ` of the conditional law of `p` given `p i`, the probability of
`{p ∈ D, p i ∈ s}` is the integral of `κ · D` over `s` against the law of `p i`. -/
private lemma measure_inter_preimage_eq_setLIntegral {μ : Measure Ω} [IsFiniteMeasure μ]
    {p : Ω → Fin m → ℝ} (hp : Measurable p) {i : Fin m} {κ : Kernel ℝ (Fin m → ℝ)}
    (hκ : condDistrib p (fun ω ↦ p ω i) μ =ᵐ[μ.map (fun ω ↦ p ω i)] κ)
    {D : Set (Fin m → ℝ)} (hD : MeasurableSet D) {s : Set ℝ} (hs : MeasurableSet s) :
    μ ({ω | p ω ∈ D} ∩ (fun ω ↦ p ω i) ⁻¹' s) = ∫⁻ t in s, κ t D ∂μ.map (fun ω ↦ p ω i) := by
  have hX : Measurable fun ω ↦ p ω i := (measurable_pi_apply i).comp hp
  calc μ ({ω | p ω ∈ D} ∩ (fun ω ↦ p ω i) ⁻¹' s)
      = μ.map (fun ω ↦ (p ω i, p ω)) (s ×ˢ D) := by
        rw [Measure.map_apply (hX.prodMk hp) (hs.prod hD), Set.inter_comm]
        rfl
    _ = ∫⁻ t in s, condDistrib p (fun ω ↦ p ω i) μ t D ∂μ.map (fun ω ↦ p ω i) := by
        rw [← compProd_map_condDistrib hX.aemeasurable hp.aemeasurable,
          Measure.compProd_apply_prod hs hD]
    _ = ∫⁻ t in s, κ t D ∂μ.map (fun ω ↦ p ω i) :=
        lintegral_congr_ae (ae_restrict_of_ae (hκ.mono fun t ht ↦ by simp only [ht]))

/-- The averaging inequality behind `isWPRD_of_isPRDS`: if `a ≤ c b` and `c b' ≤ a'` with
`0 ≤ b'`, then `a / b ≤ (a + a') / (b + b')` for `0 < b`. -/
private lemma div_le_add_div_add {a b a' b' c : ℝ} (hb : 0 < b) (hb' : 0 ≤ b') (h : a ≤ c * b)
    (h' : c * b' ≤ a') : a / b ≤ (a + a') / (b + b') := by
  rw [div_le_div_iff₀ hb (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_right h hb', mul_le_mul_of_nonneg_left h' hb.le]

/-- Positive regression dependence on the nulls implies weak positive regression dependence. -/
theorem isWPRD_of_isPRDS {μ : Measure Ω} [IsFiniteMeasure μ] {p : Ω → Fin m → ℝ}
    (hp : Measurable p) {I₀ : Finset (Fin m)} (h : IsPRDS μ p I₀) : IsWPRD μ p I₀ := by
  intro i hi D hD hDup u hu u' _ huu'
  obtain ⟨κ, hκ, hmono⟩ := h i hi
  set X := fun ω ↦ p ω i
  set ν := μ.map X
  have hX : Measurable X := (measurable_pi_apply i).comp hp
  have hE := fun s (hs : MeasurableSet s) ↦ measure_inter_preimage_eq_setLIntegral hp hκ hD hs
  have hν := fun s (hs : MeasurableSet s) ↦ Measure.map_apply (μ := μ) hX hs
  -- With `c = min (κ u D) 1`, the kernel is at most `c` before `u` and at least `c` after `u`.
  set c := min (κ u D) 1
  have hle : ∫⁻ t in Set.Iic u, κ t D ∂ν ≤ c * ν (Set.Iic u) := by
    rw [← setLIntegral_const]
    refine setLIntegral_mono_ae measurable_const.aemeasurable ?_
    filter_upwards [hκ] with t ht ht'
    rw [← ht]
    exact le_min (ht ▸ hmono D hD hDup ht') prob_le_one
  have hge : c * ν (Set.Ioc u u') ≤ ∫⁻ t in Set.Ioc u u', κ t D ∂ν := by
    rw [← setLIntegral_const]
    exact setLIntegral_mono' measurableSet_Ioc fun t ht ↦
      (min_le_left _ _).trans (hmono D hD hDup ht.1.le)
  have hunion := Set.Iic_union_Ioc_eq_Iic huu'
  have hdisj : Disjoint (Set.Iic u) (Set.Ioc u u') := Set.Iic_disjoint_Ioc le_rfl
  have hEu' : ∫⁻ t in Set.Iic u', κ t D ∂ν =
      ∫⁻ t in Set.Iic u, κ t D ∂ν + ∫⁻ t in Set.Ioc u u', κ t D ∂ν := by
    rw [← hunion, lintegral_union measurableSet_Ioc hdisj]
  have hνu' : ν (Set.Iic u') = ν (Set.Iic u) + ν (Set.Ioc u u') := by
    rw [← hunion, measure_union hdisj measurableSet_Ioc]
  simp only [measureReal_def]
  change (μ ({ω | p ω ∈ D} ∩ X ⁻¹' Set.Iic u)).toReal / (μ (X ⁻¹' Set.Iic u)).toReal ≤
    (μ ({ω | p ω ∈ D} ∩ X ⁻¹' Set.Iic u')).toReal / (μ (X ⁻¹' Set.Iic u')).toReal
  rw [hE _ measurableSet_Iic, hE _ measurableSet_Iic, ← hν _ measurableSet_Iic,
    ← hν _ measurableSet_Iic, hEu', hνu']
  have hfin : ∀ s, MeasurableSet s → ∫⁻ t in s, κ t D ∂ν ≠ ⊤ := fun s hs ↦
    (hE s hs) ▸ measure_ne_top _ _
  have hc : c ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  rw [ENNReal.toReal_add (hfin _ measurableSet_Iic) (hfin _ measurableSet_Ioc),
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  refine div_le_add_div_add (c := c.toReal) ?_ ENNReal.toReal_nonneg ?_ ?_
  · rw [hν _ measurableSet_Iic]
    exact hu
  · rw [← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top hc (measure_ne_top _ _)) hle
  · rw [← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (hfin _ measurableSet_Ioc) hge

end TauCeti
