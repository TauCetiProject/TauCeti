/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CompletedIdeal
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Place
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.TorsionClass.Card
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Residue.Level
import TauCeti.Algebra.Module.Torsion.Basic

/-!
# The `w`-torsion of `(𝔸_f/Ô)ⁿ` is `(R/w)ⁿ`

Let `R` be a Dedekind domain with fraction field `K`, `w` a finite place of `K` and `π ∈ K` an
element of `w`-adic valuation `exp (-1)`. Write `Ô` for the integral finite adeles and
`T_n = (𝔸_f/Ô)ⁿ`. The class `t` of the finite adele supported at `w` with component `π⁻¹` is
killed exactly by `w` (`IsDedekindDomain.FiniteAdeleRing.torsionOf_mk_single_inv`), so
`r ↦ r • t` induces, coordinatewise, an injective `R`-linear map `ρ : (R/w)ⁿ → T_n`
(`IsDedekindDomain.FiniteAdeleRing.residueTorsionMap`). Its value at the class of `c ∈ Rⁿ` is the
class of the vector of finite adeles supported at `w` with components `c j * π⁻¹`.

An integral matrix `g ∈ M_{m×n}(Ô)` kills the class of that vector exactly when `g c` reduces to
`0` modulo `wÔ`, that is, when the reduction of `g` modulo `w` kills the class of `c`
(`IsDedekindDomain.FiniteAdeleRing.mk_comp_mulVec_single_mul_inv_eq_zero_iff`). Over the ring of
integers of a number field, the image of `ρ` is the whole `w`-torsion of `T_n`, for any index
type `n`: in one coordinate both have `N(w)` elements
(`IsDedekindDomain.FiniteAdeleRing.range_residueTorsionMap`).

## Main definitions

* `IsDedekindDomain.FiniteAdeleRing.residueTorsionMap`: the map `(R/w)ⁿ → (𝔸_f/Ô)ⁿ`.

## Main results

* `IsDedekindDomain.FiniteAdeleRing.mem_completedIdeal_iff_valued_le`: an integral finite adele
  lies in `wÔ` exactly when its `w`-component has valuation at most `exp (-1)`.
* `IsDedekindDomain.FiniteAdeleRing.single_mul_inv_mem_integralAdeles_iff`: for `y ∈ Ô`, the
  finite adele supported at `w` with component `y_w π⁻¹` is integral exactly when `y ∈ wÔ`.
* `IsDedekindDomain.FiniteAdeleRing.injective_residueTorsionMap`: `ρ` is injective.
* `IsDedekindDomain.FiniteAdeleRing.residueTorsionMap_mk`: `ρ` at the class of `c ∈ Rⁿ`.
* `IsDedekindDomain.FiniteAdeleRing.mk_comp_mulVec_single_mul_inv_eq_zero_iff`: integral
  matrices kill `ρ x` exactly when their reduction modulo `w` kills `x`.
* `IsDedekindDomain.FiniteAdeleRing.range_residueTorsionMap_le`: the image of `ρ` is killed by
  `w`.
* `IsDedekindDomain.FiniteAdeleRing.range_residueTorsionMap`: over a number field, the image of
  `ρ` is the `w`-torsion of `(𝔸_f/Ô)ⁿ`.

## Provenance

Ported from https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`
(Apache 2.0; descends from https://github.com/lsernau/grh-lean), file
`src/Lib/Shimura/CongruenceRelation/HeckeNeighbours.lean`
(`New.Variety.exists_residue_torsion_emb`).
The existential statement there is split into a definition with the uniformiser as a parameter
and separate lemmas, and stated over any Dedekind domain except for the description of the image.
-/

public section

open NumberField Submodule Ideal
open scoped Matrix

namespace IsDedekindDomain.FiniteAdeleRing

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K] [Algebra R K]
  [IsFractionRing R K] {w : HeightOneSpectrum R}

/-- An integral finite adele lies in the completion `wÔ` of the prime `w` exactly when its
`w`-component has valuation at most `exp (-1)`. -/
theorem mem_completedIdeal_iff_valued_le {y : integralAdeles R K} :
    y ∈ completedIdeal K w.asIdeal ↔
      Valued.v ((y : FiniteAdeleRing R K) w) ≤ WithZero.exp (-1) := by
  rw [← HeightOneSpectrum.residue_integralProj_eq_zero_iff, IsLocalRing.residue_eq_zero_iff,
    ← pow_one (IsLocalRing.maximalIdeal _), HeightOneSpectrum.mem_maximalIdeal_pow_iff,
    coe_integralProj_apply, Nat.cast_one]

/-- Let `π ∈ K` have `w`-adic valuation `exp (-1)`. For an integral finite adele `y`, the finite
adele supported at `w` with component `y_w π⁻¹` is integral exactly when `y ∈ wÔ`. -/
theorem single_mul_inv_mem_integralAdeles_iff {π : K}
    (hπ : w.valuation K π = WithZero.exp (-1)) (y : integralAdeles R K) :
    single K w ((y : FiniteAdeleRing R K) w * (π : w.adicCompletion K)⁻¹) ∈ integralAdeles R K ↔
      y ∈ completedIdeal K w.asIdeal := by
  have hπ' : Valued.v (π : w.adicCompletion K) = WithZero.exp (-1) := by
    rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation', hπ]
  have hπ0 : Valued.v (π : w.adicCompletion K) ≠ 0 := by simp [hπ']
  rw [mem_integralAdeles, single_mem_integralAdeles_iff,
    HeightOneSpectrum.mem_adicCompletionIntegers, map_mul, map_inv₀, ← div_eq_mul_inv,
    div_le_one₀ (pos_iff_ne_zero.mpr hπ0), hπ',
    mem_completedIdeal_iff_valued_le]

variable (w) in
/-- The class in `𝔸_f/Ô` of the finite adele supported at `w` with component `π⁻¹`. -/
noncomputable abbrev residueTorsionClass (π : K) : AdeleQuotient R K :=
  Submodule.Quotient.mk (single K w (π : w.adicCompletion K)⁻¹)

/-- `r • [π⁻¹]_w` is the class of the finite adele supported at `w` with component `r π⁻¹`. -/
theorem smul_residueTorsionClass (π : K) (r : R) :
    r • residueTorsionClass w π =
      Submodule.Quotient.mk (single K w
        ((algebraMap R (integralAdeles R K) r : FiniteAdeleRing R K) w *
          (π : w.adicCompletion K)⁻¹)) := by
  rw [← Submodule.Quotient.mk_smul, mul_single, Subalgebra.coe_algebraMap,
    ← Algebra.smul_def]

/-- If `π ∈ K` has `w`-adic valuation `exp (-1)`, then the class of the finite adele supported at
`w` with component `π⁻¹` is killed exactly by `w`. -/
theorem torsionOf_residueTorsionClass {π : K} (hπ : w.valuation K π = WithZero.exp (-1)) :
    torsionOf R (AdeleQuotient R K) (residueTorsionClass w π) = w.asIdeal := by
  ext r
  rw [mem_torsionOf_iff, smul_residueTorsionClass, Submodule.Quotient.mk_eq_zero,
    Subalgebra.mem_toSubmodule, single_mul_inv_mem_integralAdeles_iff hπ,
    algebraMap_mem_completedIdeal_iff w.ne_bot]

variable (n : Type*)

/-- For `π ∈ K` of `w`-adic valuation `exp (-1)`, the `R`-linear map `(R/w)ⁿ → (𝔸_f/Ô)ⁿ` sending
the class of `c ∈ Rⁿ` to the class of the vector of finite adeles supported at `w` with
components `c j * π⁻¹`. -/
noncomputable def residueTorsionMap {π : K} (hπ : w.valuation K π = WithZero.exp (-1)) :
    (n → R ⧸ w.asIdeal) →ₗ[R] n → AdeleQuotient R K :=
  LinearMap.compLeft (w.asIdeal.liftQ (LinearMap.toSpanSingleton R _ (residueTorsionClass w π))
    fun r hr ↦ by
      rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, ← mem_torsionOf_iff,
        torsionOf_residueTorsionClass hπ]
      exact hr) n

variable {n}

/-- If the `j`-th coordinate of `x ∈ (R/w)ⁿ` is the class of `r ∈ R`, then the `j`-th coordinate of
`residueTorsionMap` at `x` is `r` times the class of the finite adele supported at `w` with
component `π⁻¹`. -/
theorem residueTorsionMap_apply {π : K} (hπ : w.valuation K π = WithZero.exp (-1))
    {x : n → R ⧸ w.asIdeal} {j : n} {r : R} (hr : Ideal.Quotient.mk w.asIdeal r = x j) :
    residueTorsionMap n hπ x j = r • residueTorsionClass w π := by
  rw [residueTorsionMap, LinearMap.compLeft_apply, Function.comp_apply, ← hr,
    ← Ideal.Quotient.mk_eq_mk, liftQ_apply, LinearMap.toSpanSingleton_apply]

/-- The value of `residueTorsionMap` at the class of `c ∈ Rⁿ` is the class of the vector of
finite adeles supported at `w` with components `c j * π⁻¹`. -/
theorem residueTorsionMap_mk {π : K} (hπ : w.valuation K π = WithZero.exp (-1)) (c : n → R) :
    residueTorsionMap n hπ (Ideal.Quotient.mk w.asIdeal ∘ c) =
      Submodule.Quotient.mk ∘ fun j ↦ single K w
        ((algebraMap R (integralAdeles R K) (c j) : FiniteAdeleRing R K) w *
          (π : w.adicCompletion K)⁻¹) := by
  ext j
  rw [residueTorsionMap_apply hπ (Function.comp_apply ..).symm, smul_residueTorsionClass,
    Function.comp_apply]

/-- `residueTorsionMap` is injective. -/
theorem injective_residueTorsionMap {π : K} (hπ : w.valuation K π = WithZero.exp (-1)) :
    Function.Injective (residueTorsionMap n hπ) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  ext j
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (x j)
  have hj := congrFun hx j
  rw [residueTorsionMap_apply hπ hr, Pi.zero_apply, ← mem_torsionOf_iff,
    torsionOf_residueTorsionClass hπ] at hj
  rw [← hr, Pi.zero_apply, Ideal.Quotient.eq_zero_iff_mem]
  exact hj

/-- Let `π ∈ K` have `w`-adic valuation `exp (-1)`. An integral matrix `g ∈ M_{m×n}(Ô)` kills the
class of the vector of finite adeles supported at `w` with components `c j * π⁻¹`, the value of
`residueTorsionMap` at the class of `c ∈ Rⁿ`, exactly when every coordinate of `g c` lies in
`wÔ`, that is, when the reduction of `g` modulo `w` kills the class of `c`. -/
theorem mk_comp_mulVec_single_mul_inv_eq_zero_iff {m : Type*} [Fintype n] {π : K}
    (hπ : w.valuation K π = WithZero.exp (-1)) (g : Matrix m n (integralAdeles R K)) (c : n → R) :
    Submodule.Quotient.mk (p := Subalgebra.toSubmodule (integralAdeles R K)) ∘
        (g.map (↑) *ᵥ fun j ↦ single K w
          ((algebraMap R (integralAdeles R K) (c j) : FiniteAdeleRing R K) w *
            (π : w.adicCompletion K)⁻¹)) = 0 ↔
      ∀ i, (g *ᵥ (algebraMap R (integralAdeles R K) ∘ c)) i ∈ completedIdeal K w.asIdeal := by
  rw [mk_comp_eq_zero_iff]
  refine forall_congr' fun i ↦ ?_
  rw [← single_mul_inv_mem_integralAdeles_iff hπ]
  -- Both vectors are supported at `w`, where they agree.
  suffices h : (g.map (↑) *ᵥ fun j ↦ single K w
      ((algebraMap R (integralAdeles R K) (c j) : FiniteAdeleRing R K) w *
        (π : w.adicCompletion K)⁻¹)) i =
      single K w (((g *ᵥ (algebraMap R (integralAdeles R K) ∘ c)) i : FiniteAdeleRing R K) w *
        (π : w.adicCompletion K)⁻¹) by
    rw [h]
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Function.comp_apply,
    ← mul_single, ← mul_assoc, ← map_sum (single K w), ← Finset.sum_mul]
  congr 2
  push_cast
  simp only [← proj_apply, map_sum, map_mul]

/-- The image of `residueTorsionMap` is killed by `w`. -/
theorem range_residueTorsionMap_le {π : K} (hπ : w.valuation K π = WithZero.exp (-1)) :
    LinearMap.range (residueTorsionMap n hπ) ≤
      torsionBySet R (n → AdeleQuotient R K) w.asIdeal := by
  rintro _ ⟨x, rfl⟩
  rw [mem_torsionBySet_iff]
  rintro ⟨a, ha⟩
  dsimp only
  ext j
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (x j)
  rw [Pi.smul_apply, Pi.zero_apply, residueTorsionMap_apply hπ hr, smul_smul,
    ← mem_torsionOf_iff, torsionOf_residueTorsionClass hπ]
  exact w.asIdeal.mul_mem_right r ha

/-- Over the ring of integers `𝓞_E` of a number field `E`, for a finite place `w` and `π ∈ E` of
`w`-adic valuation `exp (-1)`, the image of `residueTorsionMap` is the `w`-torsion of
`(𝔸_f/Ô)ⁿ`. -/
theorem range_residueTorsionMap {E : Type*} [Field E] [NumberField E]
    {w : HeightOneSpectrum (𝓞 E)} {π : E} (hπ : w.valuation E π = WithZero.exp (-1)) :
    LinearMap.range (residueTorsionMap n hπ) =
      torsionBySet (𝓞 E) (n → AdeleQuotient (𝓞 E) E) w.asIdeal := by
  -- One coordinate: the image is contained in the `w`-torsion and both have `N(w)` elements.
  have hunit : LinearMap.range (residueTorsionMap Unit hπ) =
      torsionBySet (𝓞 E) (Unit → AdeleQuotient (𝓞 E) E) w.asIdeal := by
    have hcard : Nat.card (torsionBySet (𝓞 E) (Unit → AdeleQuotient (𝓞 E) E) w.asIdeal) =
        Nat.card (Unit → 𝓞 E ⧸ w.asIdeal) := by
      rw [natCard_torsionBySet_pi_adeleQuotient_eq_absNorm_pow, Nat.card_fun,
        Nat.card_unique (α := Unit), Fintype.card_unit, Ideal.absNorm_apply, cardQuot_apply]
    have : Finite (torsionBySet (𝓞 E) (Unit → AdeleQuotient (𝓞 E) E) w.asIdeal) :=
      Nat.finite_of_card_ne_zero (by
        rw [hcard, Nat.card_fun, ← cardQuot_apply, ← Ideal.absNorm_apply]
        exact pow_ne_zero _ (absNorm_eq_zero_iff.not.mpr w.ne_bot))
    refine SetLike.coe_injective (Set.Finite.eq_of_subset_of_card_le (Set.toFinite _)
      (range_residueTorsionMap_le hπ) ?_)
    rw [SetLike.coe_sort_coe, SetLike.coe_sort_coe, hcard]
    exact (Nat.card_congr (LinearEquiv.ofInjective _ (injective_residueTorsionMap hπ)).toEquiv).le
  -- In general, apply the case of one coordinate to each coordinate.
  refine le_antisymm (range_residueTorsionMap_le hπ) fun y hy ↦ ?_
  rw [mem_torsionBySet_iff] at hy
  have hy' (j : n) : (fun _ : Unit ↦ y j) ∈ LinearMap.range (residueTorsionMap Unit hπ) := by
    rw [hunit, mem_torsionBySet_iff]
    exact fun a ↦ funext fun _ ↦ congrFun (hy a) j
  choose x hx using hy'
  refine ⟨fun j ↦ x j (), funext fun j ↦ ?_⟩
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (x j ())
  have hxj := congrFun (hx j) ()
  rw [residueTorsionMap_apply hπ hr] at hxj
  rw [residueTorsionMap_apply (x := fun j ↦ x j ()) hπ hr, hxj]

end IsDedekindDomain.FiniteAdeleRing
