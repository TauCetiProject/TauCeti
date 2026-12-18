/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.Topology.Algebra.Valued.NormedValued
public import TauCeti.Analysis.LocallyConvex.LatticeGauge.Basic
public import TauCeti.RingTheory.AdicCompletion.Basis

import TauCeti.RingTheory.Valuation.Integers


/-!
# Coordinates on the completion of a free module with denominators

Let `R` be `I`-adically complete, `M` a free `R`-module with basis `b` indexed by `κ`, and `K` an
`R`-algebra. The coordinates `b.adicCompletionCoord I i` of
`TauCeti.RingTheory.AdicCompletion.Basis` identify `AdicCompletion I M` with the families in `R`
tending to zero `I`-adically. Their base changes `b.baseChangeAdicCompletionCoord I K i` are
coordinates on `K ⊗[R] AdicCompletion I M`.

When `K` is the localization of `R` at a submonoid `S` of non-zero-divisors, these coordinates
identify `K ⊗[R] AdicCompletion I M` with `I.localizedRestrictedFamilies K κ`, the `K`-span of the
images of the families tending to zero: the families with a common denominator `s ∈ S` whose
numerators tend to zero `I`-adically (`Ideal.mem_localizedRestrictedFamilies_iff`).

The model case is the ring of integers `R` of a nonarchimedean field `K`, with `I = (ϖ)` for some
`ϖ` with `0 < ‖ϖ‖ < 1`, for instance a uniformiser when `K` is discretely valued. Then
`I.localizedRestrictedFamilies K κ` is the space `c₀(κ, K)` of families tending to zero in `K`
(`Ideal.mem_localizedRestrictedFamilies_span_singleton_iff_tendsto`). Every element of
`K ⊗[R] AdicCompletion I M` is thus a convergent sum `∑ i, c i • b i` with `c i → 0` in `K`, and
the norm whose unit ball is the image of `AdicCompletion I M` is the supremum of the absolute
values of the coordinates (`Module.Basis.latticeGauge_range_one_tmul`).

## Main definitions

* `Ideal.localizedRestrictedFamilies I K κ`: the `K`-span of the images of the families `κ → R`
  tending to zero `I`-adically.
* `Module.Basis.baseChangeAdicCompletionCoord b I K i`: the `i`-th coordinate on
  `K ⊗[R] AdicCompletion I M`.
* `Module.Basis.baseChangeAdicCompletionCoordEquiv b I K S hS`: for a localization `K` of `R`, the
  linear equivalence of `K ⊗[R] AdicCompletion I M` with `I.localizedRestrictedFamilies K κ`.

## Main results

* `Module.Basis.exists_one_tmul_eq_iff`: an element of `K ⊗[R] AdicCompletion I M` comes from
  `AdicCompletion I M` exactly when its coordinates are the images of a family tending to zero.
* `Module.Basis.latticeGauge_range_one_tmul`: over the ring of integers of a nonarchimedean field,
  the gauge of the image of `AdicCompletion I M` is the supremum norm of the coordinates.

## References

* S. Bosch, U. Güntzer and R. Remmert, *Non-Archimedean analysis*, §2.2 (restricted sequences
  and the Banach spaces `c(I)`).
* P. Schneider, *Nonarchimedean functional analysis*, §10 (the Banach spaces `c₀(I)`).
-/

public section

open Filter TensorProduct
open scoped Topology

namespace Ideal

variable {R : Type*} [CommRing R] (I : Ideal R) (K : Type*) [CommRing K] [Algebra R K]
  (κ : Type*)

/-- The `K`-span of the images in `K` of the families `κ → R` tending to zero `I`-adically. For a
localization `K` of `R` these are the families with a common denominator whose numerators tend to
zero (`Ideal.mem_localizedRestrictedFamilies_iff`); over the ring of integers of a
nonarchimedean field and `I = (ϖ)` with `0 < ‖ϖ‖ < 1` they are the families tending to zero in
`K`. -/
def localizedRestrictedFamilies : Submodule K (κ → K) :=
  Submodule.span K (Set.range fun d : I.restrictedFamilies κ => algebraMap R K ∘ (d : κ → R))

variable {I K κ}

/-- The image of a family tending to zero `I`-adically lies in
`Ideal.localizedRestrictedFamilies`. -/
theorem algebraMap_comp_mem_localizedRestrictedFamilies {d : κ → R}
    (hd : d ∈ I.restrictedFamilies κ) :
    algebraMap R K ∘ d ∈ I.localizedRestrictedFamilies K κ :=
  Submodule.subset_span ⟨⟨d, hd⟩, rfl⟩

/-- **Families with a common denominator.** If `K` is the localization of `R` at `S`, a family
`c : κ → K` lies in `I.localizedRestrictedFamilies K κ` exactly when `s • c` is the image of a
family tending to zero `I`-adically, for some `s ∈ S`. -/
theorem mem_localizedRestrictedFamilies_iff (S : Submonoid R) [IsLocalization S K] {c : κ → K} :
    c ∈ I.localizedRestrictedFamilies K κ ↔
      ∃ s ∈ S, ∃ d ∈ I.restrictedFamilies κ,
        ∀ i, algebraMap R K s * c i = algebraMap R K (d i) := by
  refine ⟨fun hc => ?_, fun ⟨s, hs, d, hd, h⟩ => ?_⟩
  · induction hc using Submodule.span_induction with
    | mem c hc =>
      obtain ⟨d, rfl⟩ := hc
      exact ⟨1, S.one_mem, d, d.property, fun i => by simp⟩
    | zero => exact ⟨1, S.one_mem, 0, zero_mem _, fun i => by simp⟩
    | add c₁ c₂ _ _ h₁ h₂ =>
      obtain ⟨s₁, hs₁, d₁, hd₁, h₁⟩ := h₁
      obtain ⟨s₂, hs₂, d₂, hd₂, h₂⟩ := h₂
      refine ⟨s₁ * s₂, S.mul_mem hs₁ hs₂, s₂ • d₁ + s₁ • d₂,
        add_mem (Submodule.smul_mem _ _ hd₁) (Submodule.smul_mem _ _ hd₂), fun i => ?_⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul]
      linear_combination algebraMap R K s₂ * h₁ i + algebraMap R K s₁ * h₂ i
    | smul k c _ h =>
      obtain ⟨s, hs, d, hd, h⟩ := h
      obtain ⟨⟨r, t⟩, rfl⟩ := IsLocalization.mk'_surjective S k
      refine ⟨t * s, S.mul_mem t.property hs, r • d, Submodule.smul_mem _ _ hd, fun i => ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, map_mul]
      linear_combination algebraMap R K s * c i * IsLocalization.mk'_spec' K r t +
        algebraMap R K r * h i
  · have hc : c = IsLocalization.mk' K (1 : R) (⟨s, hs⟩ : S) • (algebraMap R K ∘ d) := by
      funext i
      rw [Pi.smul_apply, Function.comp_apply, ← h i, smul_eq_mul, ← mul_assoc,
        IsLocalization.mk'_spec, map_one, one_mul]
    rw [hc]
    exact Submodule.smul_mem _ _ (algebraMap_comp_mem_localizedRestrictedFamilies hd)

variable (I K κ)

/-- The images in `K` of the families tending to zero `I`-adically, as an `R`-linear map into
`Ideal.localizedRestrictedFamilies`. -/
def toLocalizedRestrictedFamilies :
    I.restrictedFamilies κ →ₗ[R] I.localizedRestrictedFamilies K κ where
  toFun d :=
    ⟨algebraMap R K ∘ (d : κ → R), algebraMap_comp_mem_localizedRestrictedFamilies d.property⟩
  map_add' _ _ := Subtype.ext <| funext fun _ => map_add _ _ _
  map_smul' _ _ := Subtype.ext <| funext fun _ => by simp [Algebra.smul_def]

@[simp]
theorem toLocalizedRestrictedFamilies_apply_coe (d : I.restrictedFamilies κ) (i : κ) :
    (I.toLocalizedRestrictedFamilies K κ d : κ → K) i = algebraMap R K ((d : κ → R) i) :=
  (rfl)

/-- If `K` is the localization of `R` at a submonoid of non-zero-divisors, the images of the
families tending to zero `I`-adically form the localization of the module of such families. -/
theorem isLocalizedModule_toLocalizedRestrictedFamilies (S : Submonoid R) [IsLocalization S K]
    (hS : S ≤ nonZeroDivisors R) :
    IsLocalizedModule S (I.toLocalizedRestrictedFamilies K κ) where
  map_units s := by
    rw [← (Algebra.lsmul R (A := K) R (I.localizedRestrictedFamilies K κ)).commutes]
    exact (IsLocalization.map_units K s).map _
  surj c := by
    obtain ⟨s, hs, d, hd, h⟩ := (mem_localizedRestrictedFamilies_iff S).1 c.property
    exact ⟨(⟨d, hd⟩, ⟨s, hs⟩), Subtype.ext <| funext fun i => by
      simp [Submonoid.smul_def, Algebra.smul_def, h i]⟩
  exists_of_eq {d₁ d₂} h := ⟨1, by
    rw [one_smul, one_smul]
    exact Subtype.ext <| funext fun i => IsLocalization.injective K hS
      (by simpa using congrFun (congrArg Subtype.val h) i)⟩

end Ideal

namespace Module.Basis

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M] {κ : Type*}
  (b : Basis κ R M) (I : Ideal R) [IsAdicComplete I R]

section BaseChange

variable (K : Type*) [CommRing K] [Algebra R K]

/-- The `i`-th coordinate on `K ⊗[R] AdicCompletion I M`: the base change to `K` of the coordinate
`b.adicCompletionCoord I i`. -/
noncomputable def baseChangeAdicCompletionCoord (i : κ) : K ⊗[R] AdicCompletion I M →ₗ[K] K :=
  (AlgebraTensorModule.rid R K K).toLinearMap ∘ₗ (b.adicCompletionCoord I i).baseChange K

@[simp]
theorem baseChangeAdicCompletionCoord_tmul (i : κ) (k : K) (x : AdicCompletion I M) :
    b.baseChangeAdicCompletionCoord I K i (k ⊗ₜ x) =
      k * algebraMap R K (b.adicCompletionCoord I i x) := by
  simp [baseChangeAdicCompletionCoord, Algebra.smul_def, mul_comm]

/-- The coordinates of an element of `K ⊗[R] AdicCompletion I M` lie in
`Ideal.localizedRestrictedFamilies`. -/
theorem baseChangeAdicCompletionCoord_mem_localizedRestrictedFamilies
    (y : K ⊗[R] AdicCompletion I M) :
    (fun i => b.baseChangeAdicCompletionCoord I K i y) ∈ I.localizedRestrictedFamilies K κ := by
  induction y using TensorProduct.inductionOn with
  | tmul k x =>
    have h := Submodule.smul_mem _ k (Ideal.algebraMap_comp_mem_localizedRestrictedFamilies
      (K := K) (b.adicCompletionCoord_mem_restrictedFamilies I x))
    simpa [Pi.smul_def] using h
  | add y z hy hz =>
    simp only [map_add]
    exact add_mem hy hz

variable (S : Submonoid R) [IsLocalization S K] (hS : S ≤ nonZeroDivisors R)

/-- **`K ⊗[R] AdicCompletion I M` is the module of convergent series with denominators.** If `K`
is the localization of `R` at a submonoid `S` of non-zero-divisors, the coordinates identify
`K ⊗[R] AdicCompletion I M` with `I.localizedRestrictedFamilies K κ`. -/
noncomputable def baseChangeAdicCompletionCoordEquiv :
    K ⊗[R] AdicCompletion I M ≃ₗ[K] I.localizedRestrictedFamilies K κ :=
  haveI := I.isLocalizedModule_toLocalizedRestrictedFamilies K κ S hS
  (IsLocalizedModule.isBaseChange S K
    (I.toLocalizedRestrictedFamilies K κ ∘ₗ (b.adicCompletionCoordEquiv I).toLinearMap)).equiv

/-- The equivalence `Module.Basis.baseChangeAdicCompletionCoordEquiv` sends an element to its
family of coordinates. -/
@[simp]
theorem baseChangeAdicCompletionCoordEquiv_apply_coe (y : K ⊗[R] AdicCompletion I M) (i : κ) :
    (b.baseChangeAdicCompletionCoordEquiv I K S hS y : κ → K) i =
      b.baseChangeAdicCompletionCoord I K i y := by
  induction y using TensorProduct.inductionOn with
  | tmul k x => simp [baseChangeAdicCompletionCoordEquiv, IsBaseChange.equiv_tmul]
  | add y z hy hz => simp [hy, hz]

include hS in
/-- Elements of `K ⊗[R] AdicCompletion I M` with the same coordinates are equal. -/
theorem baseChangeAdicCompletion_ext_elem {y z : K ⊗[R] AdicCompletion I M}
    (h : ∀ i, b.baseChangeAdicCompletionCoord I K i y = b.baseChangeAdicCompletionCoord I K i z) :
    y = z :=
  (b.baseChangeAdicCompletionCoordEquiv I K S hS).injective <| Subtype.ext <| funext fun i => by
    simpa using h i

include hS in
/-- Every family in `Ideal.localizedRestrictedFamilies` is the family of coordinates of an element
of `K ⊗[R] AdicCompletion I M`. -/
theorem exists_baseChangeAdicCompletionCoord_eq {c : κ → K}
    (hc : c ∈ I.localizedRestrictedFamilies K κ) :
    ∃ y : K ⊗[R] AdicCompletion I M, ∀ i, b.baseChangeAdicCompletionCoord I K i y = c i :=
  ⟨(b.baseChangeAdicCompletionCoordEquiv I K S hS).symm ⟨c, hc⟩, fun i => by
    rw [← b.baseChangeAdicCompletionCoordEquiv_apply_coe I K S hS, LinearEquiv.apply_symm_apply]⟩

include hS in
/-- **The integral elements.** An element of `K ⊗[R] AdicCompletion I M` is `1 ⊗ x` for some `x`
exactly when its coordinates are the images of a family tending to zero `I`-adically. -/
theorem exists_one_tmul_eq_iff {y : K ⊗[R] AdicCompletion I M} :
    (∃ x : AdicCompletion I M, (1 : K) ⊗ₜ x = y) ↔
      ∃ d ∈ I.restrictedFamilies κ, ∀ i, b.baseChangeAdicCompletionCoord I K i y =
        algebraMap R K (d i) := by
  refine ⟨?_, fun ⟨d, hd, h⟩ => ⟨(b.adicCompletionCoordEquiv I).symm ⟨d, hd⟩, ?_⟩⟩
  · rintro ⟨x, rfl⟩
    exact ⟨_, b.adicCompletionCoord_mem_restrictedFamilies I x, fun i => by simp⟩
  · exact b.baseChangeAdicCompletion_ext_elem I K S hS fun i => by simp [h i]

end BaseChange

end Module.Basis

namespace AdicCompletion

variable {R : Type*} [CommRing R] (I : Ideal R) [IsAdicComplete I R] (M : Type*) [AddCommGroup M]
  [Module R M] [Module.Free R M] {K : Type*} [CommRing K] [Algebra R K] {S : Submonoid R}
  [IsLocalization S K]

/-- For a free module `M` and a localization `K` of `R` at non-zero-divisors, the map `x ↦ 1 ⊗ x`
from `AdicCompletion I M` to `K ⊗[R] AdicCompletion I M` is injective. -/
theorem one_tmul_injective (hS : S ≤ nonZeroDivisors R) :
    Function.Injective fun x : AdicCompletion I M => (1 : K) ⊗ₜ[R] x := fun x y h =>
  let b := Module.Free.chooseBasis R M
  b.adicCompletion_ext_elem I fun i => IsLocalization.injective K hS <| by
    simpa using congrArg (b.baseChangeAdicCompletionCoord I K i) h

end AdicCompletion

/-! ### Over the ring of integers of a nonarchimedean field -/

section Normed

variable {R K : Type*} [CommRing R] [NontriviallyNormedField K] [IsUltrametricDist K]
  [Algebra R K] (hR : (NormedField.valuation (K := K)).Integers R) {ϖ : R}

namespace Valuation.Integers

include hR

/-- The elements of norm at most one are the images of the integers. -/
theorem exists_algebraMap_eq_of_norm_le_one {x : K} (hx : ‖x‖ ≤ 1) :
    ∃ r : R, algebraMap R K r = x :=
  hR.exists_of_le_one (by simpa [NormedField.valuation_apply, ← NNReal.coe_le_coe] using hx)

/-- The images of the integers have norm at most one. -/
theorem norm_algebraMap_le_one (r : R) : ‖algebraMap R K r‖ ≤ 1 := by
  simpa [NormedField.valuation_apply, ← NNReal.coe_le_coe] using hR.map_le_one r

/-- An integer lies in the `n`-th power of the ideal generated by `ϖ` exactly when the norm of its
image is at most `‖ϖ‖ ^ n`. -/
theorem mem_span_singleton_pow_iff {r : R} {n : ℕ} :
    r ∈ Ideal.span {ϖ} ^ n ↔ ‖algebraMap R K r‖ ≤ ‖algebraMap R K ϖ‖ ^ n := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, hR.dvd_iff_le, map_pow, map_pow,
    NormedField.valuation_apply, NormedField.valuation_apply, ← NNReal.coe_le_coe]
  simp

/-- A field is the localization of its integers at the powers of an element `ϖ` with
`0 < ‖ϖ‖ < 1`. -/
theorem isLocalization_powers (hϖ : ϖ ≠ 0) (hϖ₁ : ‖algebraMap R K ϖ‖ < 1) :
    IsLocalization (Submonoid.powers ϖ) K where
  map_units := by
    rintro ⟨_, n, rfl⟩
    rw [map_pow]
    exact (pow_ne_zero n ((map_ne_zero_iff _ hR.hom_inj).2 hϖ)).isUnit
  surj z := by
    obtain ⟨n, hn⟩ := (NormedField.valuation.eventually_pow_mul_mem_integer (π := algebraMap R K ϖ)
      (by simpa [NormedField.valuation_apply, ← NNReal.coe_lt_coe] using hϖ₁) z).exists
    obtain ⟨r, hr⟩ := hR.exists_of_le_one hn
    exact ⟨(r, ⟨ϖ ^ n, n, rfl⟩), by rw [hr, map_pow, mul_comm]⟩
  exists_of_eq h := ⟨1, by simp [hR.hom_inj h]⟩

/-- The powers of a nonzero integer are non-zero-divisors. -/
theorem powers_le_nonZeroDivisors (hϖ : ϖ ≠ 0) : Submonoid.powers ϖ ≤ nonZeroDivisors R :=
  haveI := hR.isDomain
  powers_le_nonZeroDivisors_of_noZeroDivisors hϖ

end Valuation.Integers

namespace Ideal

variable {κ : Type*}

include hR

/-- **Null families.** Over the integers `R` of a nonarchimedean field `K` and for `ϖ ∈ R` with
`0 < ‖ϖ‖ < 1`, the `K`-span of the images of the families tending to zero `ϖ`-adically consists of
the families tending to zero in `K`. -/
theorem mem_localizedRestrictedFamilies_span_singleton_iff_tendsto (hϖ : ϖ ≠ 0)
    (hϖ₁ : ‖algebraMap R K ϖ‖ < 1) {c : κ → K} :
    c ∈ (Ideal.span {ϖ}).localizedRestrictedFamilies K κ ↔ Tendsto c cofinite (𝓝 0) := by
  have := hR.isLocalization_powers hϖ hϖ₁
  have hϖ₀ : 0 < ‖algebraMap R K ϖ‖ := norm_pos_iff.2 ((map_ne_zero_iff _ hR.hom_inj).2 hϖ)
  rw [mem_localizedRestrictedFamilies_iff (Submonoid.powers ϖ)]
  constructor
  · rintro ⟨_, ⟨m, rfl⟩, d, hd, h⟩
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (mul_pos hε (pow_pos hϖ₀ m)) hϖ₁
    refine (Ideal.mem_restrictedFamilies.1 hd n).mono fun i hi => ?_
    have hdi := hR.mem_span_singleton_pow_iff.1 hi
    have hci : ‖algebraMap R K ϖ‖ ^ m * ‖c i‖ = ‖algebraMap R K (d i)‖ := by
      rw [← h i, norm_mul, map_pow, norm_pow]
    rw [dist_zero_right]
    by_contra! hcε
    have := mul_le_mul_of_nonneg_left hcε (pow_pos hϖ₀ m).le
    linarith
  · intro hc
    obtain ⟨B, hB⟩ := (tendsto_zero_iff_norm_tendsto_zero.1 hc).bddAbove_range_of_cofinite
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (inv_pos.2 (by positivity : (0 : ℝ) < |B| + 1))
      hϖ₁
    have hle : ∀ i, ‖algebraMap R K (ϖ ^ m) * c i‖ ≤ 1 := fun i => by
      rw [norm_mul, map_pow, norm_pow]
      calc ‖algebraMap R K ϖ‖ ^ m * ‖c i‖ ≤ (|B| + 1)⁻¹ * (|B| + 1) := by
            gcongr
            exact (hB ⟨i, rfl⟩).trans ((le_abs_self B).trans (by linarith))
        _ = 1 := inv_mul_cancel₀ (by positivity)
    choose d hd using fun i => hR.exists_algebraMap_eq_of_norm_le_one (hle i)
    refine ⟨ϖ ^ m, ⟨m, rfl⟩, d, Ideal.mem_restrictedFamilies.2 fun n => ?_, fun i => (hd i).symm⟩
    have hpos : 0 < ‖algebraMap R K ϖ‖ ^ n / ‖algebraMap R K ϖ‖ ^ m := by positivity
    refine ((tendsto_zero_iff_norm_tendsto_zero.1 hc).eventually (gt_mem_nhds hpos)).mono
      fun i hi => hR.mem_span_singleton_pow_iff.2 ?_
    rw [hd i, norm_mul, map_pow, norm_pow]
    rw [lt_div_iff₀ (pow_pos hϖ₀ m)] at hi
    linarith

end Ideal

namespace Module.Basis

variable {M : Type*} [AddCommGroup M] [Module R M] {κ : Type*} (b : Basis κ R M)
  [IsAdicComplete (Ideal.span {ϖ}) R]

include hR

/-- The coordinates of an element of `K ⊗[R] AdicCompletion (ϖ) M` tend to zero in `K`. -/
theorem tendsto_baseChangeAdicCompletionCoord (hϖ : ϖ ≠ 0) (hϖ₁ : ‖algebraMap R K ϖ‖ < 1)
    (y : K ⊗[R] AdicCompletion (Ideal.span {ϖ}) M) :
    Tendsto (fun i => b.baseChangeAdicCompletionCoord (Ideal.span {ϖ}) K i y) cofinite (𝓝 0) :=
  (Ideal.mem_localizedRestrictedFamilies_span_singleton_iff_tendsto hR hϖ hϖ₁).1
    (b.baseChangeAdicCompletionCoord_mem_localizedRestrictedFamilies _ K y)

/-- **Every family tending to zero in `K` is a family of coordinates** of an element of
`K ⊗[R] AdicCompletion (ϖ) M`. -/
theorem exists_baseChangeAdicCompletionCoord_eq_of_tendsto (hϖ : ϖ ≠ 0)
    (hϖ₁ : ‖algebraMap R K ϖ‖ < 1) {c : κ → K} (hc : Tendsto c cofinite (𝓝 0)) :
    ∃ y : K ⊗[R] AdicCompletion (Ideal.span {ϖ}) M,
      ∀ i, b.baseChangeAdicCompletionCoord (Ideal.span {ϖ}) K i y = c i :=
  haveI := hR.isLocalization_powers hϖ hϖ₁
  b.exists_baseChangeAdicCompletionCoord_eq _ K _ (hR.powers_le_nonZeroDivisors hϖ)
    ((Ideal.mem_localizedRestrictedFamilies_span_singleton_iff_tendsto hR hϖ hϖ₁).2 hc)

/-- Elements of `K ⊗[R] AdicCompletion (ϖ) M` with the same coordinates are equal. -/
theorem baseChangeAdicCompletion_ext_elem_of_integers (hϖ : ϖ ≠ 0)
    (hϖ₁ : ‖algebraMap R K ϖ‖ < 1) {y z : K ⊗[R] AdicCompletion (Ideal.span {ϖ}) M}
    (h : ∀ i, b.baseChangeAdicCompletionCoord (Ideal.span {ϖ}) K i y =
      b.baseChangeAdicCompletionCoord (Ideal.span {ϖ}) K i z) : y = z :=
  haveI := hR.isLocalization_powers hϖ hϖ₁
  b.baseChangeAdicCompletion_ext_elem _ K _ (hR.powers_le_nonZeroDivisors hϖ) h

/-- **The unit ball.** An element of `K ⊗[R] AdicCompletion (ϖ) M` is `1 ⊗ x` for some `x` exactly
when all of its coordinates have norm at most one. -/
theorem exists_one_tmul_eq_iff_forall_norm_le_one (hϖ : ϖ ≠ 0) (hϖ₁ : ‖algebraMap R K ϖ‖ < 1)
    {y : K ⊗[R] AdicCompletion (Ideal.span {ϖ}) M} :
    (∃ x, (1 : K) ⊗ₜ x = y) ↔
      ∀ i, ‖b.baseChangeAdicCompletionCoord (Ideal.span {ϖ}) K i y‖ ≤ 1 := by
  have := hR.isLocalization_powers hϖ hϖ₁
  rw [b.exists_one_tmul_eq_iff _ K _ (hR.powers_le_nonZeroDivisors hϖ)]
  refine ⟨fun ⟨d, _, h⟩ i => h i ▸ hR.norm_algebraMap_le_one (d i), fun h => ?_⟩
  choose d hd using fun i => hR.exists_algebraMap_eq_of_norm_le_one (h i)
  refine ⟨d, Ideal.mem_restrictedFamilies.2 fun n => ?_, fun i => (hd i).symm⟩
  have hpos : 0 < ‖algebraMap R K ϖ‖ ^ n :=
    pow_pos (norm_pos_iff.2 ((map_ne_zero_iff _ hR.hom_inj).2 hϖ)) n
  refine ((tendsto_zero_iff_norm_tendsto_zero.1 (b.tendsto_baseChangeAdicCompletionCoord hR hϖ hϖ₁
    y)).eventually (gt_mem_nhds hpos)).mono fun i hi => hR.mem_span_singleton_pow_iff.2 ?_
  rw [hd i]
  exact hi.le

/-- **The norm is the supremum of the coordinates.** The gauge of the image of
`AdicCompletion (ϖ) M` in `K ⊗[R] AdicCompletion (ϖ) M`, that is the norm whose unit ball is this
image, is the supremum of the norms of the coordinates. -/
theorem latticeGauge_range_one_tmul (hϖ : ϖ ≠ 0) (hϖ₁ : ‖algebraMap R K ϖ‖ < 1)
    (y : K ⊗[R] AdicCompletion (Ideal.span {ϖ}) M) :
    TauCeti.latticeGauge K (Set.range fun x => (1 : K) ⊗ₜ[R] x) y =
      ⨆ i, ‖b.baseChangeAdicCompletionCoord (Ideal.span {ϖ}) K i y‖ :=
  TauCeti.latticeGauge_eq_iSup_norm _
    (fun _ => by rw [Set.mem_range, b.exists_one_tmul_eq_iff_forall_norm_le_one hR hϖ hϖ₁])
    (b.tendsto_baseChangeAdicCompletionCoord hR hϖ hϖ₁)
    (fun _ h => b.baseChangeAdicCompletion_ext_elem_of_integers hR hϖ hϖ₁ fun i => by simp [h i]) y

end Module.Basis

end Normed
