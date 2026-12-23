/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Order.Filter.Extr
public import TauCeti.Statistics.MissingData.MissingAtRandom

/-!
# The observed-data likelihood and ignorability

A full observation is a triple `(r, x, y) : Bool × X × ℝ`, of which only
`observe (r, x, y) = (r, x, if r then y else 0)` is seen. When the covariate–response pair
`(X, Y)` has density `f` with respect to `ν ⊗ ρ` and the response is missing at random with
propensity `π`, the law of the observed data has a density with respect to the reference measure

  `observedReference ν ρ = δ_true ⊗ (ν ⊗ ρ) + δ_false ⊗ (ν ⊗ δ₀)`,

namely `observedDensity ρ f π`: `π(x) f(x, y)` at an observed point `(true, x, y)` and
`(1 - π(x)) ∫ f(x, y') dρ(y')` at a missing point `(false, x, 0)` (Little–Rubin, (6.46)–(6.47),
pp. 132–133, with the factorization under (6.51), p. 134). The second summand of the reference
measure carries the placeholder response `0` of a missing observation: with `ν ⊗ ρ` there as well
and `ρ` Lebesgue measure, the observed law would charge the null set `{false} × X × {0}` and
have no density.

The observed density factors as a propensity factor, `π(x)` or `1 - π(x)`, times the
`ignorableDensity ρ f`, which is `f(x, y)` at an observed point and the marginal density
`∫ f(x, y') dρ(y')` of `X` at a missing one. Hence for a sample whose propensity factors are all
positive, the observed-data likelihood of a parametric family `f θ` is a positive constant times
the ignorable likelihood, and the two have the same maximizers in `θ`, whatever the propensity
(Little–Rubin, Theorem 6.1A and Corollary 6.1A, p. 134, with the ignorable likelihood (6.48),
p. 133). Positivity is needed: if a propensity factor vanishes, the observed likelihood is
identically zero and every `θ` maximizes it.

## Main definitions

* `TauCeti.observedDensity ρ f π`: the density of one observation of the observed data.
* `TauCeti.ignorableDensity ρ f`: its factor that does not involve the propensity.
* `TauCeti.observedReference ν ρ`: the reference measure of the observed data.

## Main results

* `TauCeti.observedReference_apply`, `TauCeti.lintegral_observedReference`: measure and
  integration against `observedReference ν ρ`, slice by slice.
* `TauCeti.map_observe_apply`: the law of the observed data, slice by slice.
* `TauCeti.map_observe_eq_withDensity`: the observed law of a full-data law that is missing at
  random, with `(X, Y)`-density `f` with respect to `ν ⊗ ρ`, has density `observedDensity ρ f π`
  with respect to `observedReference ν ρ`.
* `TauCeti.observedDensity_eq_mul_ignorableDensity`: the factorization of the observed density.
* `TauCeti.setOf_isMaxOn_observedLikelihood`: ignorability for likelihood inference.

## References

* R. J. A. Little and D. B. Rubin, *Statistical Analysis with Missing Data*, 3rd ed., Wiley, 2019.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {X : Type*}

section Density

/-- The factor of the observed-data density that does not involve the propensity: `f(x, y)` at
an observed point `(true, x, y)`, and the marginal density `∫ f(x, y') dρ(y')` of the covariate at
a missing point `(false, x, y)`. -/
def ignorableDensity (ρ : Measure ℝ) (f : X → ℝ → ℝ) (o : Bool × X × ℝ) : ℝ :=
  if o.1 then f o.2.1 o.2.2 else ∫ y, f o.2.1 y ∂ρ

/-- The density of one observation `o` of the observed data, for a full-data density `f` of
`(X, Y)` with respect to `ν ⊗ ρ` and a propensity `π`: `π(x) f(x, y)` at an observed point
`(true, x, y)`, and `(1 - π(x)) ∫ f(x, y') dρ(y')` at a missing point `(false, x, y)`. -/
def observedDensity (ρ : Measure ℝ) (f : X → ℝ → ℝ) (π : X → ℝ) (o : Bool × X × ℝ) : ℝ :=
  if o.1 then π o.2.1 * f o.2.1 o.2.2 else (1 - π o.2.1) * ∫ y, f o.2.1 y ∂ρ

variable (ρ : Measure ℝ) (f : X → ℝ → ℝ) (π : X → ℝ)

/-- The defining formula of `ignorableDensity`. -/
theorem ignorableDensity_def (o : Bool × X × ℝ) :
    ignorableDensity ρ f o = if o.1 then f o.2.1 o.2.2 else ∫ y, f o.2.1 y ∂ρ := by
  rw [ignorableDensity]

/-- At an observed point the ignorable density is the full-data density. -/
@[simp]
theorem ignorableDensity_true (x : X) (y : ℝ) : ignorableDensity ρ f (true, x, y) = f x y := by
  simp [ignorableDensity_def]

/-- At a missing point the ignorable density is the marginal density of the covariate. -/
@[simp]
theorem ignorableDensity_false (x : X) (y : ℝ) :
    ignorableDensity ρ f (false, x, y) = ∫ y', f x y' ∂ρ := by
  simp [ignorableDensity_def]

/-- The defining formula of `observedDensity`. -/
theorem observedDensity_def (o : Bool × X × ℝ) :
    observedDensity ρ f π o =
      if o.1 then π o.2.1 * f o.2.1 o.2.2 else (1 - π o.2.1) * ∫ y, f o.2.1 y ∂ρ := by
  rw [observedDensity]

/-- At an observed point the observed-data density is `π(x) f(x, y)`. -/
@[simp]
theorem observedDensity_true (x : X) (y : ℝ) :
    observedDensity ρ f π (true, x, y) = π x * f x y := by
  simp [observedDensity_def]

/-- At a missing point the observed-data density is `(1 - π(x)) ∫ f(x, y') dρ(y')`. -/
@[simp]
theorem observedDensity_false (x : X) (y : ℝ) :
    observedDensity ρ f π (false, x, y) = (1 - π x) * ∫ y', f x y' ∂ρ := by
  simp [observedDensity_def]

/-- The observed-data density is the propensity factor, `π(x)` at an observed point and
`1 - π(x)` at a missing one, times the ignorable density. -/
theorem observedDensity_eq_mul_ignorableDensity (o : Bool × X × ℝ) :
    observedDensity ρ f π o =
      (if o.1 then π o.2.1 else 1 - π o.2.1) * ignorableDensity ρ f o := by
  rcases o with ⟨_ | _, x, y⟩ <;> simp

variable {ρ f π}

/-- The ignorable density is nonnegative when `f` is. -/
theorem ignorableDensity_nonneg (hf : ∀ x y, 0 ≤ f x y) (o : Bool × X × ℝ) :
    0 ≤ ignorableDensity ρ f o := by
  rcases o with ⟨_ | _, x, y⟩
  · simpa using integral_nonneg (hf x)
  · simpa using hf x y

/-- The observed-data density is nonnegative when `f` is and `π` takes values in `[0, 1]`. -/
theorem observedDensity_nonneg (hf : ∀ x y, 0 ≤ f x y) (hπ : ∀ x, π x ∈ Icc 0 1)
    (o : Bool × X × ℝ) : 0 ≤ observedDensity ρ f π o := by
  rw [observedDensity_eq_mul_ignorableDensity]
  refine mul_nonneg ?_ (ignorableDensity_nonneg hf o)
  split_ifs
  exacts [(hπ _).1, sub_nonneg.2 (hπ _).2]

variable [MeasurableSpace X] [SFinite ρ]

/-- The ignorable density is measurable when `f` is jointly measurable. -/
@[fun_prop]
theorem measurable_ignorableDensity (hf : Measurable (Function.uncurry f)) :
    Measurable (ignorableDensity ρ f) := by
  have hint : Measurable fun x ↦ ∫ y, f x y ∂ρ :=
    (hf.stronglyMeasurable.integral_prod_right (ν := ρ)).measurable
  exact Measurable.ite (measurable_fst (measurableSet_singleton true)) (hf.comp measurable_snd)
    (hint.comp (measurable_fst.comp measurable_snd))

/-- The observed-data density is measurable when `f` is jointly measurable and `π` is
measurable. -/
@[fun_prop]
theorem measurable_observedDensity (hf : Measurable (Function.uncurry f)) (hπ : Measurable π) :
    Measurable (observedDensity ρ f π) := by
  have hπ' : Measurable fun o : Bool × X × ℝ ↦ π o.2.1 :=
    hπ.comp (measurable_fst.comp measurable_snd)
  simp_rw [funext (observedDensity_eq_mul_ignorableDensity ρ f π)]
  exact (Measurable.ite (measurable_fst (measurableSet_singleton true)) hπ'
    (measurable_const.sub hπ')).mul (measurable_ignorableDensity hf)

/-- The ignorable density of a family `F θ` is jointly measurable in the parameter and the
observation when `F` is jointly measurable. -/
theorem measurable_ignorableDensity_family {Θ : Type*} [MeasurableSpace Θ] {F : Θ → X → ℝ → ℝ}
    (hF : Measurable fun p : Θ × X × ℝ ↦ F p.1 p.2.1 p.2.2) :
    Measurable fun p : Θ × Bool × X × ℝ ↦ ignorableDensity ρ (F p.1) p.2 := by
  -- treat the parameter as part of the covariate
  have h : Measurable fun p : Θ × Bool × X × ℝ ↦ ignorableDensity ρ
      (fun (q : Θ × X) (y : ℝ) ↦ F q.1 q.2 y) (p.2.1, (p.1, p.2.2.1), p.2.2.2) := by fun_prop
  simpa only [ignorableDensity_def] using h

end Density

section Reference

variable [MeasurableSpace X]

/-- The reference measure of the observed data: `ν ⊗ ρ` on observed points `(true, x, y)`, and
`ν ⊗ δ₀` on missing points `(false, x, 0)`, which carry the placeholder response `0`. -/
def observedReference (ν : Measure X) (ρ : Measure ℝ) : Measure (Bool × X × ℝ) :=
  (Measure.dirac true).prod (ν.prod ρ) + (Measure.dirac false).prod (ν.prod (Measure.dirac 0))

/-- The defining formula of `observedReference`. -/
theorem observedReference_def (ν : Measure X) (ρ : Measure ℝ) :
    observedReference ν ρ =
      (Measure.dirac true).prod (ν.prod ρ) +
        (Measure.dirac false).prod (ν.prod (Measure.dirac 0)) := by
  rw [observedReference]

/-- The reference measure of the observed data is s-finite when `ν` and `ρ` are. -/
instance {ν : Measure X} {ρ : Measure ℝ} [SFinite ν] [SFinite ρ] :
    SFinite (observedReference ν ρ) := by
  rw [observedReference_def]
  infer_instance

/-- The reference measure of the observed data is σ-finite when `ν` and `ρ` are. -/
instance {ν : Measure X} {ρ : Measure ℝ} [SigmaFinite ν] [SigmaFinite ρ] :
    SigmaFinite (observedReference ν ρ) := by
  rw [observedReference_def]
  infer_instance

/-- The reference measure of the observed data is finite when `ν` and `ρ` are. -/
instance {ν : Measure X} {ρ : Measure ℝ} [IsFiniteMeasure ν] [IsFiniteMeasure ρ] :
    IsFiniteMeasure (observedReference ν ρ) := by
  rw [observedReference_def]
  infer_instance

variable (ν : Measure X) [SFinite ν] (ρ : Measure ℝ) [SFinite ρ]

/-- The mass that `observedReference ν ρ` gives to a set of observed data: `ν ⊗ ρ` of its
observed slice plus `ν` of its missing slice at the placeholder response `0`. -/
theorem observedReference_apply (S : Set (Bool × X × ℝ)) :
    observedReference ν ρ S =
      ν.prod ρ (Prod.mk true ⁻¹' S) + ν ((fun x ↦ (false, x, (0 : ℝ))) ⁻¹' S) := by
  rw [observedReference_def, add_apply, Measure.dirac_prod, Measure.dirac_prod,
    Measure.prod_dirac, (measurableEmbedding_prodMk_left _).map_apply,
    (measurableEmbedding_prodMk_left _).map_apply,
    (measurableEmbedding_prod_mk_right _).map_apply, preimage_preimage]

/-- Integration against the reference measure of the observed data: the integral of `g` over the
observed points under `ν ⊗ ρ`, plus the integral over the missing points `(false, x, 0)`
under `ν`. -/
theorem lintegral_observedReference (g : Bool × X × ℝ → ℝ≥0∞) :
    ∫⁻ o, g o ∂observedReference ν ρ =
      ∫⁻ z, g (true, z) ∂ν.prod ρ + ∫⁻ x, g (false, x, 0) ∂ν := by
  rw [observedReference_def, lintegral_add_measure, Measure.dirac_prod, Measure.dirac_prod,
    Measure.prod_dirac, (measurableEmbedding_prodMk_left _).lintegral_map,
    (measurableEmbedding_prodMk_left _).lintegral_map,
    (measurableEmbedding_prod_mk_right _).lintegral_map]

end Reference

section Law

variable [MeasurableSpace X] {ν : Measure X} [SFinite ν] {ρ : Measure ℝ} [SFinite ρ]
  {f : X → ℝ → ℝ} {Q : Measure (Bool × X × ℝ)} [IsFiniteMeasure Q] {π : X → ℝ}

/-- The mass that the law of the observed data gives to a set `S`: the probability that the
response is observed and `(X, Y)` lies in the observed slice of `S`, plus the probability that it
is missing and `X` lies in the missing slice of `S` at the placeholder response `0`. -/
theorem map_observe_apply (Q : Measure (Bool × X × ℝ)) {S : Set (Bool × X × ℝ)}
    (hS : MeasurableSet S) :
    Q.map observe S =
      Q {w | w.1 = true ∧ w.2 ∈ Prod.mk true ⁻¹' S} +
        Q {w | w.1 = false ∧ w.2.1 ∈ (fun x ↦ (false, x, (0 : ℝ))) ⁻¹' S} := by
  have hmeas : MeasurableSet {w : Bool × X × ℝ | w.1 = false ∧
      w.2.1 ∈ (fun x ↦ (false, x, (0 : ℝ))) ⁻¹' S} :=
    (measurable_fst (measurableSet_singleton false)).inter
      ((by fun_prop : Measurable fun w : Bool × X × ℝ ↦ (false, w.2.1, (0 : ℝ))) hS)
  rw [Measure.map_apply measurable_observe hS, ← measure_union _ hmeas]
  · -- an observed response is kept, and a missing one is recorded at the placeholder `0`
    congr 1
    ext ⟨r, x, y⟩
    cases r <;> simp
  · rw [Set.disjoint_left]
    rintro ⟨r, z⟩ h1 h2
    simp_all

omit [SFinite ν] in
/-- The full-data law is finite, so the response density `f(x, ·)` has a finite integral for
`ν`-almost every covariate, and the real integral `∫ f(x, y) dρ(y)` is then its lower integral. -/
private theorem ae_ofReal_integral_eq_lintegral (hf : Measurable (Function.uncurry f))
    (hf0 : 0 ≤ᵐ[ν.prod ρ] Function.uncurry f)
    (hlaw : Q.map Prod.snd = (ν.prod ρ).withDensity fun z ↦ ENNReal.ofReal (f z.1 z.2)) :
    ∀ᵐ x ∂ν, ENNReal.ofReal (∫ y, f x y ∂ρ) = ∫⁻ y, ENNReal.ofReal (f x y) ∂ρ := by
  have hm : Measurable fun z : X × ℝ ↦ ENNReal.ofReal (f z.1 z.2) := hf.ennreal_ofReal
  have hfin : ∫⁻ x, ∫⁻ y, ENNReal.ofReal (f x y) ∂ρ ∂ν ≠ ∞ := by
    rw [← lintegral_prod _ hm.aemeasurable, ← setLIntegral_univ, ← withDensity_apply _ .univ,
      ← hlaw]
    exact measure_ne_top _ _
  filter_upwards [ae_lt_top (hm.lintegral_prod_right' (ν := ρ)) hfin,
    Measure.ae_ae_of_ae_prod hf0] with x hx hx0
  rw [integral_eq_lintegral_of_nonneg_ae (f := f x) hx0
    (hf.comp measurable_prodMk_left).aestronglyMeasurable, ENNReal.ofReal_toReal hx.ne]

/-- **The observed-data density.** If the covariate–response pair `(X, Y)` of a finite full-data
law `Q` has density `f` with respect to `ν ⊗ ρ`, and the response is missing at random with
propensity `π`, then the law of the observed data `observe` has density `observedDensity ρ f π`
with respect to `observedReference ν ρ`. -/
theorem map_observe_eq_withDensity (hf : Measurable (Function.uncurry f))
    (hf0 : 0 ≤ᵐ[ν.prod ρ] Function.uncurry f) (hmar : IsMissingAtRandom Q π)
    (hlaw : Q.map Prod.snd = (ν.prod ρ).withDensity fun z ↦ ENNReal.ofReal (f z.1 z.2)) :
    Q.map observe =
      (observedReference ν ρ).withDensity fun o ↦ ENNReal.ofReal (observedDensity ρ f π o) := by
  have hπ := hmar.measurable
  have hfm : Measurable fun z : X × ℝ ↦ ENNReal.ofReal (f z.1 z.2) := hf.ennreal_ofReal
  ext S hS
  set St : Set (X × ℝ) := Prod.mk true ⁻¹' S
  set Sf : Set X := (fun x ↦ (false, x, (0 : ℝ))) ⁻¹' S
  have hSt : MeasurableSet St := measurable_prodMk_left hS
  have hSf : MeasurableSet Sf := (by fun_prop : Measurable fun x : X ↦ (false, x, (0 : ℝ))) hS
  have hF := hmar.measure_false_eq_setLIntegral (hSf.prod (MeasurableSet.univ (α := ℝ)))
  simp only [mem_prod, mem_univ, and_true] at hF
  rw [map_observe_apply Q hS, withDensity_apply _ hS, ← lintegral_indicator hS,
    lintegral_observedReference, hmar.measure_true_eq_setLIntegral hSt, hF, hlaw]
  -- the two slices of `S`, read as indicators on `X × ℝ` and on `X`
  have hsliceT (u : X × ℝ) :
      S.indicator (fun o ↦ ENNReal.ofReal (observedDensity ρ f π o)) (true, u) =
        St.indicator (fun u ↦ ENNReal.ofReal (observedDensity ρ f π (true, u))) u :=
    (indicator_comp_right (Prod.mk true)).symm
  have hsliceF (x : X) :
      S.indicator (fun o ↦ ENNReal.ofReal (observedDensity ρ f π o)) (false, x, 0) =
        Sf.indicator (fun x ↦ ENNReal.ofReal (observedDensity ρ f π (false, x, 0))) x :=
    (indicator_comp_right fun x ↦ (false, x, (0 : ℝ))).symm
  congr 1
  · -- the observed points: `π(x) f(x, y)` on the observed slice
    rw [setLIntegral_withDensity_eq_setLIntegral_mul _ (g := fun z ↦ ENNReal.ofReal (π z.1)) hfm
      (hπ.comp measurable_fst).ennreal_ofReal hSt]
    simp_rw [hsliceT]
    rw [lintegral_indicator hSt]
    refine setLIntegral_congr_fun hSt fun ⟨x, y⟩ _ ↦ ?_
    rw [Pi.mul_apply, observedDensity_true, ENNReal.ofReal_mul (hmar.nonneg x), mul_comm]
  · -- the missing points: `(1 - π(x)) ∫ f(x, y) dρ(y)` on the missing slice
    have hπ' : Measurable fun z : X × ℝ ↦ ENNReal.ofReal (1 - π z.1) :=
      (measurable_const.sub (hπ.comp measurable_fst)).ennreal_ofReal
    rw [setLIntegral_withDensity_eq_setLIntegral_mul _ hfm hπ' (hSf.prod .univ),
      setLIntegral_prod _ (hfm.mul hπ').aemeasurable]
    simp_rw [hsliceF, Measure.restrict_univ, Pi.mul_apply]
    rw [lintegral_indicator hSf]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [ae_ofReal_integral_eq_lintegral hf hf0 hlaw] with x hx
    have hfx : Measurable fun y ↦ ENNReal.ofReal (f x y) :=
      (hf.comp measurable_prodMk_left).ennreal_ofReal
    rw [lintegral_mul_const _ hfx, observedDensity_false,
      ENNReal.ofReal_mul (sub_nonneg.2 (hmar.le_one x)), hx, mul_comm]

end Law

section Ignorability

variable {Θ ι : Type*} [Fintype ι] (ρ : Measure ℝ) (f : Θ → X → ℝ → ℝ) (π : X → ℝ)
  (o : ι → Bool × X × ℝ)

/-- **Ignorability for likelihood inference.** For a parametric family of full-data densities
`f θ` and a sample `o` whose propensity factors, `π(xᵢ)` at an observed point and `1 - π(xᵢ)` at a
missing one, are all positive, the maximizers over `s` of the observed-data likelihood
`θ ↦ ∏ᵢ observedDensity ρ (f θ) π (oᵢ)` are those of the ignorable likelihood
`θ ↦ ∏ᵢ ignorableDensity ρ (f θ) (oᵢ)`, which does not involve the propensity. -/
theorem setOf_isMaxOn_observedLikelihood (s : Set Θ)
    (hpos : ∀ i, 0 < if (o i).1 then π (o i).2.1 else 1 - π (o i).2.1) :
    {θ | IsMaxOn (fun θ' ↦ ∏ i, observedDensity ρ (f θ') π (o i)) s θ} =
      {θ | IsMaxOn (fun θ' ↦ ∏ i, ignorableDensity ρ (f θ') (o i)) s θ} := by
  have hC : 0 < ∏ i, (if (o i).1 then π (o i).2.1 else 1 - π (o i).2.1) :=
    Finset.prod_pos fun i _ ↦ hpos i
  simp_rw [observedDensity_eq_mul_ignorableDensity, Finset.prod_mul_distrib]
  ext θ
  simp only [mem_ofPred_eq, isMaxOn_iff, mul_le_mul_iff_right₀ hC]

end Ignorability

end TauCeti
