/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LocalizedModule.Away
public import TauCeti.RingTheory.FormalGlueing.Data
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import Mathlib.Order.Filter.Finite
import Mathlib.RingTheory.LocalProperties.Exactness
import TauCeti.Algebra.Module.LocalizedModule.Away.Basic
import TauCeti.Algebra.Module.LocalizedModule.BaseChange
import TauCeti.Algebra.Module.LocalizedModule.Map
import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-!
# The counit of formal glueing and Zariski glueing

Let `R → S` be a ring homomorphism, `f` a finite family of elements of `R`, and `D` a glueing datum
for `R → S` and `f`, with module `M'` over `S`, modules `Mᵢ` over `R[1/fᵢ]` and module of compatible
families `H⁰(D)`. This file shows that the projection `H⁰(D) → Mₖ` onto the `k`-th chart is a
localization of `H⁰(D)` away from `fₖ`, for every ring homomorphism `R → S`. Equivalently, the
chart components `R[1/fₖ] ⊗[R] H⁰(D) → Mₖ` of the counit `Can(H⁰(D)) ⟶ D` of the adjunction
`Can ⊣ H⁰` are bijective, so the counit at `D` is an isomorphism as soon as its component
`S ⊗[R] H⁰(D) → M'` over `S` is bijective. This is the input on the basic opens `D(fᵢ)` for
recovering a glueing datum from its compatible families.

When the `fᵢ` generate the unit ideal, the basic opens `D(fᵢ)` cover `Spec R` and the module over
`S` is determined by the charts: the counit and the unit `M → H⁰(Can M)` are isomorphisms, so `Can`
and `H⁰` are quasi-inverse equivalences between `R`-modules and glueing data. This is Zariski
glueing of modules, recorded alongside a redundant module over `S`. The Stacks Project states it for
flat `R → S`; flatness is not needed here.

## Main definitions

* `TauCeti.FormalGlueData.sectionsChart`: the projection `H⁰(D) → Mₖ`.

## Main results

* `TauCeti.FormalGlueData.isLocalizedModule_sectionsChart`: the projection `H⁰(D) → Mₖ` is a
  localization away from `fₖ`.
* `TauCeti.FormalGlueData.canAdjunction_counit_app_chart`: the chart components of the counit are
  the base changes of the projections `H⁰(D) → Mₖ`.
* `TauCeti.FormalGlueData.bijective_canAdjunction_counit_app_chart`: the chart components of the
  counit are bijective.
* `TauCeti.FormalGlueData.isIso_canAdjunction_counit_app_iff`: the counit at `D` is an isomorphism
  if and only if its component over `S` is bijective.
* `TauCeti.FormalGlueData.bijective_toSections_of_span_eq_top`,
  `TauCeti.FormalGlueData.bijective_canAdjunction_counit_app_formal_of_span_eq_top`: if the `fᵢ`
  generate the unit ideal, the unit and the component over `S` of the counit are bijective.
* `TauCeti.FormalGlueData.isEquivalence_can_of_span_eq_top`: if the `fᵢ` generate the unit ideal,
  `Can` is an equivalence, with quasi-inverse `H⁰`.

## References

* [The Stacks Project, Lemma 15.91.14](https://stacks.math.columbia.edu/tag/05EP), Zariski glueing
  as formal glueing for the unit ideal.
* [The Stacks Project, Lemma 15.91.15](https://stacks.math.columbia.edu/tag/05EQ), the
  localizations of `H⁰(D)` away from the `fᵢ`.
-/

public section

noncomputable section

open CategoryTheory TensorProduct

universe v₁ v₂ v w u₁ u₂

namespace TauCeti.FormalGlueData

variable {R : Type u₁} {S : Type u₂} [CommRing R] [CommRing S] [Algebra R S] {ι : Type w}
  {f : ι → R}

section Chart

/-- The projection `H⁰(D) → Mₖ` of the module of compatible families of a glueing datum onto its
`k`-th chart. -/
def sectionsChart (D : FormalGlueData.{v₁, v₂} R S f) (k : ι) : D.sections →ₗ[R] D.chart k :=
  LinearMap.proj k ∘ₗ LinearMap.snd R _ _ ∘ₗ D.sections.subtype

@[simp]
theorem sectionsChart_apply (D : FormalGlueData.{v₁, v₂} R S f) (k : ι) (p : D.sections) :
    D.sectionsChart k p = p.val.2 k := (rfl)

variable (D : FormalGlueData.{v₁, v₂} R S f) (k : ι)

/-- On a chart, which is a module over `R[1/fₖ]`, the map `x ↦ 1 ⊗ x` to its localization away from
`fₖ` is injective. -/
private theorem mk_chart_injective :
    Function.Injective (TensorProduct.mk R (Localization.Away (f k)) (D.chart k) 1) :=
  (IsLocalization.moduleLid (.powers (f k)) _ _).symm.injective

/-- An element of `H⁰(D)` vanishing on the `k`-th chart is killed by a power of `fₖ`. -/
private theorem exists_pow_smul_eq_zero_of_sectionsChart [Finite ι] (p : D.sections)
    (hp : D.sectionsChart k p = 0) : ∃ n : ℕ, f k ^ n • p = 0 := by
  rw [sectionsChart_apply] at hp
  -- The images of `p` in the localizations away from `fₖ` of the other pieces vanish.
  have hchart (i : ι) : ∀ᶠ n in Filter.atTop, f k ^ n • p.val.2 i = 0 := by
    refine IsLocalizedModule.Away.eventually_pow_smul_eq_zero (f := f k)
      (TensorProduct.mk R (Localization.Away (f k)) (D.chart i) 1) ?_
    rw [TensorProduct.mk_apply, ← (mem_sections.mp p.property).2 k i, hp, tmul_zero, map_zero]
  have hformal : ∀ᶠ n in Filter.atTop, f k ^ n • p.val.1 = 0 := by
    refine IsLocalizedModule.Away.eventually_pow_smul_eq_zero (f := f k)
      (TensorProduct.mk R (Localization.Away (f k)) D.formal 1) ?_
    have h : D.formalIso k (p.val.1 ⊗ₜ 1) = 0 := by
      rw [(mem_sections.mp p.property).1 k, hp, tmul_zero]
    rw [TensorProduct.mk_apply, ← TensorProduct.comm_tmul R,
      (D.formalIso k).map_eq_zero_iff.mp h, map_zero]
  obtain ⟨n, hn₁, hn₂⟩ := (hformal.and (Filter.eventually_all.2 hchart)).exists
  exact ⟨n, sections_ext (by simpa using hn₁) fun i ↦ by simpa using hn₂ i⟩

/-- Every element of the `k`-th chart, multiplied by a power of `fₖ`, extends to an element of
`H⁰(D)`. -/
private theorem exists_pow_smul_eq_sectionsChart [Finite ι] (x : D.chart k) :
    ∃ (n : ℕ) (p : D.sections), f k ^ n • x = D.sectionsChart k p := by
  -- Clear the denominators of the images of `x` in the other pieces, localized away from `fₖ`.
  obtain ⟨N₀, hy, y', hy'⟩ := ((Filter.eventually_all.2 fun i ↦
    IsLocalizedModule.Away.eventually_exists_pow_smul_eq (f := f k)
      (TensorProduct.mk R (Localization.Away (f k)) (D.chart i) 1)
      (D.chartIso k i (1 ⊗ₜ x))).and
    (IsLocalizedModule.Away.eventually_exists_pow_smul_eq (f := f k)
      (TensorProduct.mk R (Localization.Away (f k)) D.formal 1)
      (TensorProduct.comm R _ _ ((D.formalIso k).symm (1 ⊗ₜ x))))).exists
  choose y hy using hy
  simp only [TensorProduct.mk_apply] at hy hy'
  have hy'' : D.formalIso k (y' ⊗ₜ 1) = f k ^ N₀ • (1 ⊗ₜ x) := by
    rw [← TensorProduct.comm_symm_tmul R, ← hy', map_smul, LinearEquiv.symm_apply_apply]
    exact ((D.formalIso k).toLinearMap.map_smul_of_tower _ _).trans
      (congrArg _ ((D.formalIso k).apply_symm_apply _))
  -- The family `(y', y)` is compatible after localization away from `fₖ`.
  have hformal (i : ι) : ∀ᶠ n in Filter.atTop,
      f k ^ n • (D.formalIso i (y' ⊗ₜ 1) - 1 ⊗ₜ y i) = 0 := by
    refine IsLocalizedModule.Away.eventually_pow_smul_eq_zero (f := f k)
      ((TensorProduct.mk R (Localization.Away (f k)) (D.chart i) 1).lTensor S) ?_
    have h := D.formalIso_cocycle k i y'
    rw [hy'', LinearMap.map_smul_of_tower] at h
    simp only [LinearMap.lTensor_tmul, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      TensorProduct.mk_apply] at h
    rw [← tmul_smul, hy i] at h
    simp [← h]
  have hchart (i j : ι) : ∀ᶠ n in Filter.atTop,
      f k ^ n • (D.chartIso i j (1 ⊗ₜ y i) - 1 ⊗ₜ y j) = 0 := by
    refine IsLocalizedModule.Away.eventually_pow_smul_eq_zero (f := f k)
      (TensorProduct.mk R (Localization.Away (f k)) _ 1) ?_
    have h := congr(f k ^ N₀ • $(D.chartIso_cocycle k i j x))
    simp only [← LinearMap.map_smul, hy] at h
    simp only [LinearMap.lTensor_tmul, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      TensorProduct.mk_apply] at h
    simp [tmul_sub, h]
  obtain ⟨N₁, hN₁, hN₁'⟩ := ((Filter.eventually_all.2 hformal).and
    (Filter.eventually_all.2 fun i ↦ Filter.eventually_all.2 (hchart i))).exists
  -- Multiplying by `fₖ ^ N₁` makes the family compatible.
  refine ⟨N₁ + N₀, ⟨f k ^ N₁ • (y', y), mem_sections.mpr ⟨fun i ↦ ?_, fun i j ↦ ?_⟩⟩, ?_⟩
  · have h := hN₁ i
    rw [smul_sub, sub_eq_zero] at h
    rw [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, ← smul_tmul', tmul_smul, ← h]
    exact (D.formalIso i).toLinearMap.map_smul_of_tower _ _
  · have h := hN₁' i j
    rw [smul_sub, sub_eq_zero, ← map_smul, ← tmul_smul, ← tmul_smul] at h
    simpa only [Prod.smul_snd, Pi.smul_apply] using h
  · have hk : f k ^ N₀ • x = y k := by
      apply mk_chart_injective D k
      simpa [tmul_smul] using hy k
    simp [pow_add, mul_smul, hk]

/-- **The localizations of `H⁰(D)` away from the `fₖ`.** For a finite family `f`, the projection
`H⁰(D) → Mₖ` onto the `k`-th chart of a glueing datum is a localization away from `fₖ`. No
hypothesis on `R → S` is needed. -/
@[stacks 05EQ]
instance isLocalizedModule_sectionsChart [Finite ι] :
    IsLocalizedModule.Away (f k) (D.sectionsChart k) := by
  have : IsLocalizedModule (.powers (f k)) (LinearMap.id : D.chart k →ₗ[R] D.chart k) :=
    isLocalizedModule_id _ _ (Localization.Away (f k))
  exact .mk_of_addCommGroup
    (IsLocalizedModule.Away.isUnit_algebraMap (LinearMap.id : D.chart k →ₗ[R] D.chart k) (f k))
    (D.exists_pow_smul_eq_sectionsChart k) (D.exists_pow_smul_eq_zero_of_sectionsChart k)

end Chart

section Counit

/-- The `k`-th chart component `R[1/fₖ] ⊗[R] H⁰(D) → Mₖ` of the counit `Can(H⁰(D)) ⟶ D` is the
base change of the projection `H⁰(D) → Mₖ`. -/
theorem canAdjunction_counit_app_chart
    (D : FormalGlueData.{max u₁ u₂ v w, max u₁ u₂ v w} R S f) (k : ι) :
    ((canAdjunction.{v} R S f).counit.app D).chart k =
      (D.sectionsChart k).liftBaseChange (Localization.Away (f k)) := by
  -- `canAdjunction` is not exposed, so unfold the counit by its lemmas; the rest is the definition
  -- of `sectionsChart`.
  rw [canAdjunction_counit_app, homOfSections_chart, LinearMap.comp_id]
  rfl

/-- **The chart components of the counit are bijective.** For a finite family `f`, the counit
`Can(H⁰(D)) ⟶ D` is bijective on each chart: `R[1/fₖ] ⊗[R] H⁰(D) ≃ Mₖ`. -/
theorem bijective_canAdjunction_counit_app_chart [Finite ι]
    (D : FormalGlueData.{max u₁ u₂ v w, max u₁ u₂ v w} R S f) (k : ι) :
    Function.Bijective (((canAdjunction.{v} R S f).counit.app D).chart k) := by
  rw [canAdjunction_counit_app_chart]
  exact ((isLocalizedModule_iff_isBaseChange (.powers (f k)) (Localization.Away (f k))
    (D.sectionsChart k)).mp inferInstance).liftBaseChange_bijective

/-- For a finite family `f`, the counit `Can(H⁰(D)) ⟶ D` is an isomorphism if and only if its
component `S ⊗[R] H⁰(D) → M'` over `S` is bijective. -/
theorem isIso_canAdjunction_counit_app_iff [Finite ι]
    (D : FormalGlueData.{max u₁ u₂ v w, max u₁ u₂ v w} R S f) :
    IsIso ((canAdjunction.{v} R S f).counit.app D) ↔
      Function.Bijective ((canAdjunction.{v} R S f).counit.app D).formal := by
  rw [isIso_iff_bijective]
  exact and_iff_left fun k ↦ bijective_canAdjunction_counit_app_chart.{v} D k

end Counit

section Zariski

variable (hf : Ideal.span (Set.range f) = ⊤)

include hf in
/-- If the `fᵢ` generate the unit ideal, a linear map `g : M → N` is bijective as soon as, for each
`k`, localizations `φₖ : M → Pₖ` and `ψₖ : N → Pₖ` away from `fₖ` with a common target satisfy
`ψₖ ∘ g = φₖ`. -/
private theorem bijective_of_comp_eq_of_span_eq_top {M N : Type*} [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] {P : ι → Type*} [∀ k, AddCommMonoid (P k)] [∀ k, Module R (P k)]
    (φ : ∀ k, M →ₗ[R] P k) (ψ : ∀ k, N →ₗ[R] P k) [∀ k, IsLocalizedModule.Away (f k) (φ k)]
    [∀ k, IsLocalizedModule.Away (f k) (ψ k)] (g : M →ₗ[R] N) (hcomp : ∀ k, ψ k ∘ₗ g = φ k) :
    Function.Bijective g := by
  let i (r : Set.range f) : ι := r.property.choose
  have hi (r : Set.range f) : f (i r) = r.val := r.property.choose_spec
  have hφ (r : Set.range f) : IsLocalizedModule.Away r.val (φ (i r)) := by
    rw [← hi r]
    infer_instance
  have hψ (r : Set.range f) : IsLocalizedModule.Away r.val (ψ (i r)) := by
    rw [← hi r]
    infer_instance
  refine bijective_of_isLocalized_span (Set.range f) hf (fun r ↦ P (i r)) (fun r ↦ φ (i r))
    (fun r ↦ P (i r)) (fun r ↦ ψ (i r)) g fun r ↦ ?_
  rw [IsLocalizedModule.map_eq_id_of_comp_eq _ _ _ (hcomp (i r))]
  exact Function.bijective_id

include hf in
/-- **Zariski glueing, unit.** If the `fᵢ` generate the unit ideal, an `R`-module is the module of
compatible families of its canonical glueing datum. Unlike `bijective_toSections`, this needs no
hypothesis on `R → S`. -/
theorem bijective_toSections_of_span_eq_top [Finite ι] (M : Type v) [AddCommGroup M]
    [Module R M] : Function.Bijective (toSections S f M) := by
  -- Check bijectivity after inverting each `fᵢ`, where both sides become `R[1/fᵢ] ⊗[R] M`.
  -- `ofModule` is reducible, so instance search does not find `isLocalizedModule_sectionsChart`.
  have (k : ι) : IsLocalizedModule.Away (f k) ((ofModule S f M).sectionsChart k) :=
    (ofModule S f M).isLocalizedModule_sectionsChart k
  refine bijective_of_comp_eq_of_span_eq_top hf
    (fun k ↦ TensorProduct.mk R (Localization.Away (f k)) M 1)
    (fun k ↦ (ofModule S f M).sectionsChart k) _ fun k ↦ LinearMap.ext fun m ↦ ?_
  rw [LinearMap.comp_apply, sectionsChart_apply, toSections_snd, TensorProduct.mk_apply]

include hf in
/-- **Zariski glueing, counit.** If the `fᵢ` generate the unit ideal, the component
`S ⊗[R] H⁰(D) → M'` of the counit over `S` is bijective: the module over `S` of a glueing datum is
determined by its charts. -/
theorem bijective_canAdjunction_counit_app_formal_of_span_eq_top [Finite ι]
    (D : FormalGlueData.{max u₁ u₂ v w, max u₁ u₂ v w} R S f) :
    Function.Bijective ((canAdjunction.{v} R S f).counit.app D).formal := by
  rw [canAdjunction_counit_app, homOfSections_formal, LinearMap.comp_id]
  -- Check bijectivity after inverting each `fᵢ`, where both sides become `S ⊗[R] Mᵢ`: the target
  -- through `αᵢ`, the source through the projection `H⁰(D) → Mᵢ`.
  let e (k : ι) : Localization.Away (f k) ⊗[R] D.formal ≃ₗ[R] S ⊗[R] D.chart k :=
    TensorProduct.comm R _ _ ≪≫ₗ (D.formalIso k).restrictScalars R
  have hcomp (k : ι) :
      ((e k).toLinearMap ∘ₗ TensorProduct.mk R (Localization.Away (f k)) D.formal 1) ∘ₗ
        ((LinearMap.fst R _ _ ∘ₗ D.sections.subtype).liftBaseChange S).restrictScalars R =
      (D.sectionsChart k).lTensor S := by
    refine TensorProduct.ext' fun s p ↦ ?_
    have h := congr(s • $((mem_sections.mp p.property).1 k))
    rw [← (D.formalIso k).map_smul, smul_tmul', smul_tmul', smul_eq_mul, mul_one] at h
    simpa [e] using h
  exact bijective_of_comp_eq_of_span_eq_top hf (fun k ↦ (D.sectionsChart k).lTensor S)
    (fun k ↦ (e k).toLinearMap ∘ₗ TensorProduct.mk R (Localization.Away (f k)) D.formal 1) _ hcomp

include hf in
/-- If the `fᵢ` generate the unit ideal, the unit `M → H⁰(Can M)` of `Can ⊣ H⁰` is an
isomorphism. -/
theorem isIso_canAdjunction_unit_of_span_eq_top [Finite ι] :
    IsIso (canAdjunction.{v} R S f).unit := by
  have (M : ModuleCat.{max u₁ u₂ v w} R) : IsIso ((canAdjunction.{v} R S f).unit.app M) := by
    rw [canAdjunction_unit_app]
    exact (ConcreteCategory.isIso_iff_bijective _).mpr (bijective_toSections_of_span_eq_top hf M)
  exact NatIso.isIso_of_isIso_app _

include hf in
/-- If the `fᵢ` generate the unit ideal, the counit `Can(H⁰(D)) ⟶ D` of `Can ⊣ H⁰` is an
isomorphism. -/
theorem isIso_canAdjunction_counit_of_span_eq_top [Finite ι] :
    IsIso (canAdjunction.{v} R S f).counit := by
  have (D : FormalGlueData.{max u₁ u₂ v w, max u₁ u₂ v w} R S f) :
      IsIso ((canAdjunction.{v} R S f).counit.app D) :=
    (isIso_canAdjunction_counit_app_iff D).mpr
      (bijective_canAdjunction_counit_app_formal_of_span_eq_top hf D)
  exact NatIso.isIso_of_isIso_app _

include hf in
/-- **Zariski glueing of modules.** If the `fᵢ` generate the unit ideal, `Can` is an equivalence
from `R`-modules to glueing data for `R → S` and `f`. Its quasi-inverse is `H⁰`, as the unit and the
counit of `Can ⊣ H⁰` are isomorphisms (`isIso_canAdjunction_unit_of_span_eq_top`,
`isIso_canAdjunction_counit_of_span_eq_top`). Unlike the Stacks Project, this does not assume
`R → S` flat. -/
@[stacks 05EP]
theorem isEquivalence_can_of_span_eq_top [Finite ι] :
    (can.{max u₁ u₂ v w} R S f).IsEquivalence := by
  have := isIso_canAdjunction_unit_of_span_eq_top.{v} (S := S) hf
  have := isIso_canAdjunction_counit_of_span_eq_top.{v} (S := S) hf
  exact (canAdjunction.{v} R S f).toEquivalence.isEquivalence_functor

end Zariski

end TauCeti.FormalGlueData
