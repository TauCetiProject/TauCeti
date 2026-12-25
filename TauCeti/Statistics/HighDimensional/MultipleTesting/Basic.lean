/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Kernel.CondDistrib
-- Proof-only: the averaging inequality `TauCeti.div_le_add_div_add`.
import TauCeti.Algebra.Order.Field.Basic

/-!
# Multiple testing: false discoveries and positive regression dependence

We test `m` hypotheses with p-values `x : Fin m → ℝ`; the true null hypotheses form a set
`I₀ : Finset (Fin m)`.

* The false discovery proportion of a rejection set `R` is `|R ∩ I₀| / max (|R|, 1)`
  (`TauCeti.falseDiscoveryProportion`). It lies in `[0, 1]` and vanishes for `R = ∅`.
* A p-value `q` is valid (super-uniform) under `μ` if `μ {q ≤ t} ≤ t` for `t ∈ [0, 1]`
  (`TauCeti.IsValidPValue`); under a probability measure this extends to all `t ≥ 0`.
* For random p-values `p : Ω → Fin m → ℝ`, positive regression dependence on the subset `I₀`
  (`TauCeti.IsPRDS`, Dickhaus, Def 5.1) asks for every `i ∈ I₀` a version of the conditional law
  of `p` given `p i` that is nondecreasing in the conditioning value on every measurable upper set.
  The weaker condition `TauCeti.IsWPRD` (Giraud, (10.14)) asks that
  `u ↦ μ (p ∈ D, p i ≤ u) / μ (p i ≤ u)` be nondecreasing.

## Main results

* `TauCeti.falseDiscoveryProportion_nonneg`, `TauCeti.falseDiscoveryProportion_le_one`: the false
  discovery proportion lies in `[0, 1]`.
* `TauCeti.isPRDS_of_indepFun`: p-values each of whose null coordinates is independent of the other
  coordinates are PRDS on the nulls.
* `TauCeti.isWPRD_of_isPRDS`: PRDS implies weak positive regression dependence.

## Implementation notes

Increasing sets of p-value vectors are Mathlib's upper sets `IsUpperSet` for the coordinatewise
order on `Fin m → ℝ`. The version of the conditional law in `isPRDS_of_indepFun` is the law of the
other coordinates with coordinate `i` set to the conditioning value, through Mathlib's
`Equiv.funSplitAt`. The step-up procedures whose false discovery rate these notions control are in
`TauCeti/Statistics/HighDimensional/MultipleTesting/StepUp.lean`.

## References

* T. Dickhaus, *Simultaneous Statistical Inference*, Springer, 2014, Def 5.1 (pp. 72–73).
* C. Giraud, *Introduction to High-Dimensional Statistics*, 2nd ed., CRC Press, 2021, §10.2
  ((10.14), p. 211).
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

/-- The false discovery proportion, unfolded. -/
theorem falseDiscoveryProportion_def (I₀ R : Finset (Fin m)) :
    falseDiscoveryProportion I₀ R = (#(R ∩ I₀) : ℝ) / max (#R : ℝ) 1 :=
  (rfl)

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

/-- A p-value is valid iff `μ {q ≤ t} ≤ t` for every `t ∈ [0, 1]`. -/
theorem isValidPValue_iff {μ : Measure Ω} {q : Ω → ℝ} :
    IsValidPValue μ q ↔ ∀ t ∈ Set.Icc (0 : ℝ) 1, μ.real {ω | q ω ≤ t} ≤ t :=
  Iff.rfl

/-- Under a probability measure (or the zero measure), a valid p-value satisfies
`μ {q ≤ t} ≤ t` for every `t ≥ 0`. -/
theorem IsValidPValue.measureReal_le {μ : Measure Ω} [IsZeroOrProbabilityMeasure μ] {q : Ω → ℝ}
    (hq : IsValidPValue μ q) {t : ℝ} (ht : 0 ≤ t) : μ.real {ω | q ω ≤ t} ≤ t := by
  rcases le_total t 1 with h | h
  · exact hq t ⟨ht, h⟩
  · exact measureReal_le_one.trans h

/-! ### Positive regression dependence -/

/-- Weak positive regression dependence of the p-values `p` on the null coordinates `I₀` (Giraud,
(10.14)): for every `i ∈ I₀` and every measurable upper set `D`, the ratio
`μ (p ∈ D, p i ≤ u) / μ (p i ≤ u)` is nondecreasing in `u` where the denominator is positive. -/
def IsWPRD (μ : Measure Ω) (p : Ω → Fin m → ℝ) (I₀ : Finset (Fin m)) : Prop :=
  ∀ i ∈ I₀, ∀ D : Set (Fin m → ℝ), MeasurableSet D → IsUpperSet D →
    MonotoneOn (fun u ↦ μ.real ({ω | p ω ∈ D} ∩ {ω | p ω i ≤ u}) / μ.real {ω | p ω i ≤ u})
      {u | 0 < μ.real {ω | p ω i ≤ u}}

/-- Weak positive regression dependence, unfolded. -/
theorem isWPRD_iff {μ : Measure Ω} {p : Ω → Fin m → ℝ} {I₀ : Finset (Fin m)} :
    IsWPRD μ p I₀ ↔ ∀ i ∈ I₀, ∀ D : Set (Fin m → ℝ), MeasurableSet D → IsUpperSet D →
      MonotoneOn (fun u ↦ μ.real ({ω | p ω ∈ D} ∩ {ω | p ω i ≤ u}) / μ.real {ω | p ω i ≤ u})
        {u | 0 < μ.real {ω | p ω i ≤ u}} :=
  Iff.rfl

/-- Positive regression dependence of the p-values `p` on the subset `I₀` (Dickhaus, Def 5.1): for
every `i ∈ I₀` some version `κ` of the conditional law of `p` given `p i` has `t ↦ κ t D`
nondecreasing for every measurable upper set `D`. -/
def IsPRDS (μ : Measure Ω) [IsFiniteMeasure μ] (p : Ω → Fin m → ℝ) (I₀ : Finset (Fin m)) :
    Prop :=
  ∀ i ∈ I₀, ∃ κ : Kernel ℝ (Fin m → ℝ),
    condDistrib p (fun ω ↦ p ω i) μ =ᵐ[μ.map (fun ω ↦ p ω i)] κ ∧
      ∀ D : Set (Fin m → ℝ), MeasurableSet D → IsUpperSet D → Monotone (fun t ↦ κ t D)

/-- Positive regression dependence, unfolded. -/
theorem isPRDS_iff {μ : Measure Ω} [IsFiniteMeasure μ] {p : Ω → Fin m → ℝ}
    {I₀ : Finset (Fin m)} :
    IsPRDS μ p I₀ ↔ ∀ i ∈ I₀, ∃ κ : Kernel ℝ (Fin m → ℝ),
      condDistrib p (fun ω ↦ p ω i) μ =ᵐ[μ.map (fun ω ↦ p ω i)] κ ∧
        ∀ D : Set (Fin m → ℝ), MeasurableSet D → IsUpperSet D → Monotone (fun t ↦ κ t D) :=
  Iff.rfl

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
  -- `g (t, r)` is the vector with coordinate `i` equal to `t` and the other coordinates `r`.
  set g := (Equiv.funSplitAt i ℝ).symm
  have hg : Measurable g := measurable_pi_iff.2 fun j ↦ by
    by_cases h : j = i
    · subst h
      simpa [g] using measurable_fst
    · simp only [g, Equiv.funSplitAt_symm_apply, h, dite_false]
      fun_prop
  -- The version: the law of the other coordinates, with coordinate `i` set to `t`.
  let κ : Kernel ℝ (Fin m → ℝ) := (Kernel.id ×ₖ Kernel.const ℝ (μ.map Y)).map g
  have hκ (t : ℝ) {D : Set (Fin m → ℝ)} (hD : MeasurableSet D) :
      κ t D = μ.map Y (Prod.mk t ⁻¹' (g ⁻¹' D)) := by
    rw [Kernel.map_apply' _ hg _ hD]
    simp only [Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod,
      Measure.map_apply measurable_prodMk_left (hg hD)]
  refine ⟨κ, condDistrib_ae_eq_of_measure_eq_compProd hX.aemeasurable hp.aemeasurable ?_,
    fun D hD hDup t t' htt' ↦ ?_⟩
  · have hF : Measurable fun z : ℝ × ({j // j ≠ i} → ℝ) ↦ (z.1, g z) := measurable_fst.prodMk hg
    -- `p` is recovered from its coordinate `i` and the other coordinates.
    have hp_eq : (fun ω ↦ (X ω, p ω)) = (fun z ↦ (z.1, g z)) ∘ fun ω ↦ (X ω, Y ω) := by
      funext ω
      exact Prod.ext rfl ((Equiv.funSplitAt i ℝ).symm_apply_apply (p ω)).symm
    ext S hS
    rw [hp_eq, ← Measure.map_map hF (hX.prodMk hY),
      (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).1 (hind i hi),
      Measure.map_apply hF hS, Measure.prod_apply (hF hS), Measure.compProd_apply hS]
    refine lintegral_congr fun t ↦ ?_
    rw [hκ t (measurable_prodMk_left hS)]
    simp only [Set.preimage_preimage]
  · dsimp only
    rw [hκ t hD, hκ t' hD]
    refine measure_mono fun r hr ↦ hDup (fun j ↦ ?_) hr
    by_cases h : j = i
    · subst h
      simpa [g] using htt'
    · simp [g, h]

/-- Positive regression dependence on the nulls implies weak positive regression dependence. -/
theorem isWPRD_of_isPRDS {μ : Measure Ω} [IsFiniteMeasure μ] {p : Ω → Fin m → ℝ}
    (hp : Measurable p) {I₀ : Finset (Fin m)} (h : IsPRDS μ p I₀) : IsWPRD μ p I₀ := by
  intro i hi D hD hDup u hu u' _ huu'
  obtain ⟨κ, hκ, hmono⟩ := h i hi
  set X := fun ω ↦ p ω i
  set ν := μ.map X
  have hX : Measurable X := (measurable_pi_apply i).comp hp
  have hsetX (u : ℝ) : {ω | p ω i ≤ u} = X ⁻¹' Set.Iic u := by ext; simp [X]
  have hsetD : {ω | p ω ∈ D} = p ⁻¹' D := by ext; simp
  -- `μ {p ∈ D, X ≤ u}` integrates the version `κ` of the conditional law over `X ≤ u`.
  have hE (s : Set ℝ) (hs : MeasurableSet s) : μ (p ⁻¹' D ∩ X ⁻¹' s) = ∫⁻ t in s, κ t D ∂ν := by
    rw [Set.inter_comm, ← setLIntegral_preimage_condDistrib hX hp.aemeasurable hD hs,
      setLIntegral_map hs (Kernel.measurable_coe _ hD) hX]
    exact setLIntegral_congr_fun_ae (hX hs) ((ae_eq_comp hX.aemeasurable hκ).mono
      fun ω hω _ ↦ by simp only [Function.comp_apply] at hω; rw [hω])
  have hν (s : Set ℝ) (hs : MeasurableSet s) : ν s = μ (X ⁻¹' s) := Measure.map_apply hX hs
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
  have hfin (s : Set ℝ) (hs : MeasurableSet s) : ∫⁻ t in s, κ t D ∂ν ≠ ⊤ :=
    (hE s hs) ▸ measure_ne_top _ _
  have hc : c ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  simp only [measureReal_def, hsetX, hsetD] at hu ⊢
  rw [hE _ measurableSet_Iic, hE _ measurableSet_Iic, ← hν _ measurableSet_Iic,
    ← hν _ measurableSet_Iic, hEu', hνu',
    ENNReal.toReal_add (hfin _ measurableSet_Iic) (hfin _ measurableSet_Ioc),
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  refine div_le_add_div_add (c := c.toReal) ?_ ENNReal.toReal_nonneg ?_ ?_
  · rwa [hν _ measurableSet_Iic]
  · rw [← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top hc (measure_ne_top _ _)) hle
  · rw [← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (hfin _ measurableSet_Ioc) hge

end TauCeti
