/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Kernel.CondDistrib
public import TauCeti.Probability.StochasticOrder.UpperSets
public import TauCeti.Statistics.Testing.PValue
-- Proof-only: the averaging inequality `TauCeti.div_le_add_div_add`.
import TauCeti.Algebra.Order.Field.Basic
import TauCeti.MeasureTheory.Integral.Lebesgue.Basic
import TauCeti.Probability.Independence.Basic
import TauCeti.Probability.Independence.Conditional
import TauCeti.Probability.Kernel.Randomization

/-!
# Multiple testing: false discoveries and positive regression dependence

We test `m` hypotheses with p-values `x : Fin m → ℝ`; the true null hypotheses form a set
`I₀ : Finset (Fin m)`.

* The false discovery proportion of a rejection set `R` is `|R ∩ I₀| / max (|R|, 1)`
  (`TauCeti.falseDiscoveryProportion`). It lies in `[0, 1]` and vanishes for `R = ∅`.
* A p-value `q` is valid (super-uniform) under `μ` if `μ {q ≤ t} ≤ t` for `t ∈ [0, 1]`
  (`TauCeti.IsValidPValue`); under a probability measure this extends to all `t ≥ 0`. For
  measurable `q`, validity under every law of a set of null laws is the notion of p-variable
  `TauCeti.IsPVar` (`TauCeti.isPVar_ofReal_iff`).
* For random p-values `p : Ω → Fin m → ℝ`, positive regression dependence on the subset `I₀`
  (`TauCeti.IsPRDS`, Dickhaus, Def 5.1) asks for every `i ∈ I₀` a version of the conditional law
  of `p` given `p i` that is nondecreasing in the conditioning value on every measurable upper set.
  The weaker condition `TauCeti.IsWPRD` (Giraud, (10.14)) asks that
  `u ↦ μ (p ∈ D, p i ≤ u) / μ (p i ≤ u)` be nondecreasing.

## Main results

* `TauCeti.falseDiscoveryProportion_nonneg`, `TauCeti.falseDiscoveryProportion_le_one`: the false
  discovery proportion lies in `[0, 1]`.
* `TauCeti.isPVar_ofReal_iff`: a measurable real function is a p-variable for a set of laws if and
  only if it is a valid p-value under each of them.
* `TauCeti.isPRDS_of_indepFun`: p-values each of whose null coordinates is independent of the other
  coordinates are PRDS on the nulls.
* `TauCeti.isWPRD_of_isPRDS`: PRDS implies weak positive regression dependence.

## Implementation notes

Increasing sets of p-value vectors are Mathlib's upper sets `IsUpperSet` for the coordinatewise
order on `Fin m → ℝ`. The version of the conditional law in `isPRDS_of_indepFun` is the law of the
other coordinates with coordinate `i` set to the conditioning value, through Mathlib's
`Homeomorph.funSplitAt`. The step-up procedures whose false discovery rate these notions control
are in `TauCeti/Statistics/HighDimensional/MultipleTesting/StepUp.lean`.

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

/-- A measurable real function `q` is a p-variable for a null of measures of mass at most `1` if and
only if it is a valid p-value under every measure of the null. -/
theorem isPVar_ofReal_iff {S : Set (Measure Ω)} (hS : ∀ μ ∈ S, μ Set.univ ≤ 1) {q : Ω → ℝ}
    (hq : Measurable q) :
    IsPVar (fun ω ↦ ENNReal.ofReal (q ω)) S ↔ ∀ μ ∈ S, IsValidPValue μ q := by
  have hle {t : ℝ} (ht : 0 ≤ t) :
      {ω | ENNReal.ofReal (q ω) ≤ ENNReal.ofReal t} = {ω | q ω ≤ t} := by
    simp [ENNReal.ofReal_le_ofReal_iff ht]
  refine ⟨fun h μ hμ t ht ↦ ENNReal.toReal_le_of_le_ofReal ht.1 ?_, fun h ↦ ?_⟩
  · exact hle ht.1 ▸ h.measure_le hμ (ENNReal.ofReal t)
  refine (isPVar_iff_forall_lt_one hS).2 ⟨hq.ennreal_ofReal, fun μ hμ u hu ↦ ?_⟩
  have hfin : μ {ω | q ω ≤ u.toReal} ≠ ⊤ := measure_ne_top_of_subset (Set.subset_univ _)
    ((hS μ hμ).trans_lt ENNReal.one_lt_top).ne
  rw [← ENNReal.ofReal_toReal hu.ne_top, hle ENNReal.toReal_nonneg,
    ENNReal.le_ofReal_iff_toReal_le hfin ENNReal.toReal_nonneg]
  exact h μ hμ _ ⟨ENNReal.toReal_nonneg,
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hu.le)⟩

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
      ∀ ⦃t t' : ℝ⦄, t ≤ t' → StochasticLE (κ t) (κ t')

/-- Positive regression dependence, unfolded. -/
theorem isPRDS_iff {μ : Measure Ω} [IsFiniteMeasure μ] {p : Ω → Fin m → ℝ}
    {I₀ : Finset (Fin m)} :
    IsPRDS μ p I₀ ↔ ∀ i ∈ I₀, ∃ κ : Kernel ℝ (Fin m → ℝ),
      condDistrib p (fun ω ↦ p ω i) μ =ᵐ[μ.map (fun ω ↦ p ω i)] κ ∧
        ∀ ⦃t t' : ℝ⦄, t ≤ t' → StochasticLE (κ t) (κ t') :=
  Iff.rfl

/-- Independence of each null p-value from the other p-values gives positive regression
dependence on the nulls. -/
theorem isPRDS_of_indepFun {μ : Measure Ω} [IsFiniteMeasure μ] {p : Ω → Fin m → ℝ}
    (hp : AEMeasurable p μ) {I₀ : Finset (Fin m)}
    (hind : ∀ i ∈ I₀, IndepFun (fun ω ↦ p ω i) (fun ω (j : {j // j ≠ i}) ↦ p ω j) μ) :
    IsPRDS μ p I₀ := by
  intro i hi
  set X := fun ω ↦ p ω i
  set Y := fun ω (j : {j // j ≠ i}) ↦ p ω j
  have hX : AEMeasurable X μ := hp.eval i
  have hY : AEMeasurable Y μ := aemeasurable_pi_iff.2 fun j ↦ hp.eval j
  -- `g (t, r)` is the vector with coordinate `i` equal to `t` and the other coordinates `r`.
  set g := (Homeomorph.funSplitAt ℝ i).symm
  have hg : Measurable g := (Homeomorph.funSplitAt ℝ i).symm.measurable
  -- The version: the law of the other coordinates, with coordinate `i` set to `t`.
  let κ : Kernel ℝ (Fin m → ℝ) := (Kernel.id ×ₖ Kernel.const ℝ (μ.map Y)).map g
  have hκ (t : ℝ) : κ t = (μ.map Y).map fun r ↦ g (t, r) :=
    Kernel.map_id_prod_const_apply (μ.map Y) g hg t
  refine ⟨κ, ?_, ?_⟩
  · have := (hind i hi).isZeroOrProbabilityMeasure
    rcases eq_zero_or_isProbabilityMeasure μ with rfl | hμ
    · simp [Filter.EventuallyEq]
    have : IsProbabilityMeasure (μ.map Y) := (Measure.isProbabilityMeasure_map_iff
      hY).2 hμ
    have hp_eq : (fun ω ↦ g (X ω, Y ω)) = p := by
      funext ω
      have hsplit : Homeomorph.funSplitAt ℝ i (p ω) = (X ω, Y ω) := Homeomorph.funSplitAt_apply ..
      rw [← hsplit]
      exact (Homeomorph.funSplitAt ℝ i).symm_apply_apply _
    have hae := condDistrib_comp_prodMk_ae_eq_of_indepFun hX
      (hasLaw_map hY) (hind i hi).symm hg
    rw [hp_eq] at hae
    filter_upwards [hae] with t ht using ht.trans (hκ t).symm
  · intro t t' htt'
    rw [hκ t, hκ t']
    refine stochasticLE_map_of_ae_le (by fun_prop) (by fun_prop) (.of_forall fun r j ↦ ?_)
    by_cases h : j = i
    · subst h
      simpa [g] using htt'
    · simp [g, h]

/-- Positive regression dependence on the nulls implies weak positive regression dependence. -/
theorem isWPRD_of_isPRDS {μ : Measure Ω} [IsFiniteMeasure μ] {p : Ω → Fin m → ℝ}
    (hp : AEMeasurable p μ) {I₀ : Finset (Fin m)} (h : IsPRDS μ p I₀) : IsWPRD μ p I₀ := by
  intro i hi D hD hDup u hu u' _ huu'
  obtain ⟨κ, hκ, hmono⟩ := h i hi
  set X := fun ω ↦ p ω i
  set ν := μ.map X
  have hX : AEMeasurable X μ := hp.eval i
  have hsetX (u : ℝ) : {ω | p ω i ≤ u} = X ⁻¹' Set.Iic u := by ext; simp [X]
  have hsetD : {ω | p ω ∈ D} = p ⁻¹' D := by ext; simp
  -- `μ {p ∈ D, X ≤ u}` integrates the version `κ` of the conditional law over `X ≤ u`.
  have hE (s : Set ℝ) (hs : MeasurableSet s) : μ (p ⁻¹' D ∩ X ⁻¹' s) = ∫⁻ t in s, κ t D ∂ν := by
    have he := congrArg (fun ρ ↦ ρ (s ×ˢ D)) (compProd_map_condDistrib hX hp)
    simp only [Measure.compProd_apply_prod hs hD,
      Measure.map_apply_of_aemeasurable (hX.prodMk hp) (hs.prod hD), Set.mk_preimage_prod] at he
    rw [Set.inter_comm, ← he]
    exact setLIntegral_congr_fun_ae hs (hκ.mono fun t ht _ ↦ by rw [ht])
  have hν (s : Set ℝ) (hs : MeasurableSet s) : ν s = μ (X ⁻¹' s) :=
    Measure.map_apply_of_aemeasurable hX hs
  -- With `c = min (κ u D) 1`, the kernel is at most `c` before `u` and at least `c` after `u`.
  set c := min (κ u D) 1
  have hle : ∫⁻ t in Set.Iic u, κ t D ∂ν ≤ c * ν (Set.Iic u) := by
    rw [← setLIntegral_const]
    refine setLIntegral_mono_ae measurable_const.aemeasurable ?_
    filter_upwards [hκ] with t ht ht'
    rw [← ht]
    exact le_min (ht ▸ (hmono ht').measure_le hD hDup) prob_le_one
  have hge : c * ν (Set.Ioc u u') ≤ ∫⁻ t in Set.Ioc u u', κ t D ∂ν :=
    mul_measure_le_setLIntegral₀ measurableSet_Ioc.nullMeasurableSet fun t ht ↦
      (min_le_left _ _).trans ((hmono ht.1.le).measure_le hD hDup)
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
