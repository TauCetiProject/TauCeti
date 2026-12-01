/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.Integral.Tilt
public import TauCeti.RingTheory.Perfectoid.PrimitiveUntilt.Basic
public import TauCeti.RingTheory.Perfectoid.UniformTilt.Tate

import Mathlib.Algebra.CharP.Subring
import Mathlib.LinearAlgebra.SModEq.Pow
import TauCeti.RingTheory.Huber.Pair.Complete
import TauCeti.RingTheory.Huber.Perfect
import TauCeti.RingTheory.Ideal.Quotient.Frobenius
import TauCeti.RingTheory.Perfect.Basic
import TauCeti.RingTheory.Perfectoid.Away
import TauCeti.RingTheory.Perfectoid.Integral.Map
import TauCeti.RingTheory.Perfectoid.Integral.Untilt
import TauCeti.RingTheory.WittVector.Quotient

/-!
# Primitive untilts are perfectoid Tate rings with tilt `R`

Let `(R, R⁺)` be a perfect complete Hausdorff Tate Huber pair of characteristic `p`, and let
`ξ ∈ 𝕎 R⁺` be a primitive element. This file proves that the untilt `A = untilt p P (span {ξ})`
constructed in `TauCeti.RingTheory.Perfectoid.PrimitiveUntilt.Basic` is a perfectoid Tate ring whose
tilt `A♭` is topologically isomorphic to `R`:

* The topological nilpotence of `ξ₀` implies that `R⁺` is `ξ₀`-adically complete.
  The distinguished-quotient theorem `WittVector.IsDistinguished.isIntegralPerfectoid_quotient`
  then gives integral perfectoidness of `A₀ = 𝕎 R⁺ ⧸ (ξ)` and hence of `A⁺`
  (`untilt.isIntegralPerfectoid_quotient`,
  `untilt.isIntegralPerfectoid_untiltPlus`) and `A` is uniform (`untilt.isUniform`), complementing
  `untilt.isPerfectoidTateRing` in `TauCeti.RingTheory.Perfectoid.PrimitiveUntilt.Basic`.
* An elementary induction using `quotientTeichmullerEquiv` proves that `sharp x ∈ A⁺ ↔ x ∈ R⁺`
  (`untilt.sharp_mem_untiltPlus_iff`).
* The tilt `A♭` is a Tate ring (`untilt.instIsTateRingUniformTilt`), and the map
  `x ↦ (sharp (x ^ (1 / p ^ n)))_n` is a topological ring isomorphism `R ≃+* A♭`, whose inverse
  is `untilt.tiltEquiv` (`untilt.isHomeomorph_tiltEquiv`). Surjectivity follows by scaling
  coordinates into `A⁺` and lifting through `Ideal.preTiltEquivQuotient`.

For the Huber pair structure `(A, A⁺)`, the identification of `A♭⁺` and `PreTilt A⁺ p` with `R⁺`,
and Fontaine's `ker θ = (ξ)`, see `TauCeti.RingTheory.Perfectoid.PrimitiveUntilt.Pair`; for the
almost vanishing of `A° ⧸ A⁺`, apply
`TauCeti.Perfectoid.almostSetupPlus_isAlmostZero_powerBounded_quotient` in
`TauCeti.RingTheory.Perfectoid.AlmostSetup` to the ring of integral elements supplied by
`TauCeti.RingTheory.Perfectoid.PrimitiveUntilt.Pair`.

## Main definitions

* `TauCeti.Perfectoid.untilt.tiltEquiv`: the ring isomorphism `A♭ ≃+* R`.

## Main results

* `TauCeti.Perfectoid.untilt.isIntegralPerfectoid_quotient`,
  `TauCeti.Perfectoid.untilt.isIntegralPerfectoid_untiltPlus`: `𝕎 R⁺ ⧸ (ξ)` and `A⁺` are integral
  perfectoid rings.
* `TauCeti.Perfectoid.untilt.isUniform`: the untilt `A` is a uniform Tate ring.
* `TauCeti.Perfectoid.untilt.sharp_mem_untiltPlus_iff`: `sharp x ∈ A⁺ ↔ x ∈ R⁺`.
* `TauCeti.Perfectoid.untilt.instIsTateRingUniformTilt`,
  `TauCeti.Perfectoid.untilt.isHomeomorph_tiltEquiv`: `A♭` is Tate and `tiltEquiv : A♭ ≃+* R` is a
  homeomorphism.

## References

* P. Scholze, *Étale cohomology of diamonds*, Theorem 3.17.
* P. Scholze and J. Weinstein, *Berkeley lectures on `p`-adic geometry*, Theorem 6.2.11.
* K. S. Kedlaya, *Nonarchimedean geometry of Witt vectors and the tilting equivalence*,
  Arizona Winter School 2017, Lemmas 2.6.14 and 2.7.9.
* K. S. Kedlaya, *Sheaves, stacks, and shtukas*, Theorem 2.3.9.
* B. Bhatt, M. Morrow, P. Scholze, *Integral `p`-adic Hodge theory*, Lemma 3.21.
-/

public section

open Filter Ideal Topology TauCeti.Huber WittVector
open scoped nonZeroDivisors Pointwise

namespace TauCeti.Perfectoid.untilt

variable {p : ℕ} [hp : Fact p.Prime] {R : Type*} [CommRing R]

/-! ### Divisibility and relative Frobenius on `𝕎 R⁺ ⧸ (ξ)` -/

section Algebraic

variable [TopologicalSpace R] [IsTopologicalRing R] [IsTateRing R] [CharP R p] [PerfectRing R p]
  {P : Pair R} {ξ : WittVector p P.plus}

/-- A pseudouniformiser `ϖ ∈ R⁺` with `ϖ ^ p ∣ ξ₀` together with the regularity witness for
`mk [ϖ]` in `𝕎 R⁺ ⧸ (ξ)`. -/
private structure PrimitiveWitness (ξ : WittVector p P.plus) where
  varpi : P.plus
  isPseudoUniformizer : IsPseudoUniformizer (varpi : R)
  pow_dvd : varpi ^ p ∣ ξ.coeff 0
  nonZeroDivisor : Ideal.Quotient.mk (Ideal.span {ξ}) (teichmuller p varpi) ∈
    (WittVector p P.plus ⧸ Ideal.span {ξ})⁰

private noncomputable def primitiveWitness (hξ : ξ.IsPrimitive) : PrimitiveWitness ξ :=
  have h := hξ.exists_isPseudoUniformizer_pow_dvd_coeff_zero
  let ϖ := h.choose
  have hϖ := h.choose_spec.1
  have hξ₀p := h.choose_spec.2
  have hreg := mk_teichmuller_mem_nonZeroDivisors hξ hϖ
  ⟨ϖ, hϖ, hξ₀p, hreg⟩

-- Not `@[simp]`: `TauCeti.Perfectoid.mem_untiltPlus` already simplifies the LHS.
/-- **The sharp-membership criterion**: for a primitive element `ξ`, `sharp x ∈ A⁺` if and
only if `x ∈ R⁺`. -/
theorem sharp_mem_untiltPlus_iff (hξ : ξ.IsPrimitive) {x : R} :
    sharp p P (Ideal.span {ξ}) x ∈ untiltPlus p P (Ideal.span {ξ}) ↔ x ∈ P.plus := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ (sharp_coe (J := Ideal.span {ξ}) ⟨x, hx⟩).symm ▸
    sharpPlus_mem_untiltPlus (J := Ideal.span {ξ}) ⟨x, hx⟩⟩
  obtain ⟨ϖ, hϖ, hξ₀p, _⟩ := primitiveWitness hξ
  have hξ₀ : ϖ ∣ ξ.coeff 0 := (dvd_pow_self ϖ hp.out.ne_zero).trans hξ₀p
  set J := Ideal.span {ξ}
  obtain ⟨m, hm⟩ := exists_mul_pow_mem_of_isTopologicallyNilpotent
    hϖ.isTopologicallyNilpotent P.isRingOfIntegralElements.isOpen x
  suffices ∀ (k : ℕ) (y : R), sharp p P J y ∈ untiltPlus p P J → y * (ϖ : R) ^ k ∈ P.plus →
      y ∈ P.plus from this m x hx hm
  intro k
  induction k with
  | zero => intro y _ hy; simpa using hy
  | succ k ih =>
    intro y hy hyk
    let a : P.plus := ⟨y * (ϖ : R) ^ (k + 1), hyk⟩
    obtain ⟨b, hb⟩ := mem_untiltPlus.mp hy
    have heqA : algebraMap (WittVector p P.plus ⧸ J) (untilt p P J)
        (Ideal.Quotient.mk J (teichmuller p a)) =
        algebraMap (WittVector p P.plus ⧸ J) (untilt p P J)
          (b * Ideal.Quotient.mk J (teichmuller p ϖ) ^ (k + 1)) := by
      have ha' : algebraMap (WittVector p P.plus ⧸ J) (untilt p P J)
          (Ideal.Quotient.mk J (teichmuller p a)) = sharp p P J (a : R) :=
        (sharp_apply a).symm
      have hϖ' : algebraMap (WittVector p P.plus ⧸ J) (untilt p P J)
          (Ideal.Quotient.mk J (teichmuller p ϖ)) = sharp p P J (ϖ : R) :=
        (sharp_apply ϖ).symm
      rw [map_mul, map_pow, hb, ha', hϖ']
      dsimp only [a]
      rw [map_mul, map_pow]
    have heqQ : Ideal.Quotient.mk J (teichmuller p a) =
        Ideal.Quotient.mk J (teichmuller p ϖ) *
          (b * Ideal.Quotient.mk J (teichmuller p ϖ) ^ k) := by
      have h1 := algebraMap_injective hξ heqA
      rw [h1, pow_succ]
      ring
    have h0 : hξ.isDistinguished.quotientTeichmullerEquiv hξ₀
        (Ideal.Quotient.mk (span {Ideal.Quotient.mk J (teichmuller p ϖ)})
          (Ideal.Quotient.mk J (teichmuller p a))) = 0 := by
      have hmk : Ideal.Quotient.mk (span {Ideal.Quotient.mk J (teichmuller p ϖ)})
          (Ideal.Quotient.mk J (teichmuller p a)) = 0 := by
        rw [Ideal.Quotient.eq_zero_iff_mem, mem_span_singleton]
        exact ⟨b * Ideal.Quotient.mk J (teichmuller p ϖ) ^ k, heqQ⟩
      rw [hmk, map_zero]
    rw [IsDistinguished.quotientTeichmullerEquiv_mk_mk, teichmuller_coeff_zero,
      Ideal.Quotient.eq_zero_iff_mem, mem_span_singleton] at h0
    obtain ⟨c, hc⟩ := h0
    have hyc : y * (ϖ : R) ^ k = (c : R) := by
      apply hϖ.isUnit.mul_right_cancel
      have hca : (a : R) = (ϖ : R) * (c : R) := congrArg Subtype.val hc
      dsimp only [a] at hca
      rw [pow_succ] at hca
      rw [mul_assoc, hca, mul_comm]
    exact ih y hy (hyc.symm ▸ c.property)

/-- The untilt along a primitive element is uniform. -/
theorem isUniform (hξ : ξ.IsPrimitive) : IsUniform (untilt p P (Ideal.span {ξ})) := by
  obtain ⟨ϖ, hϖ, hξ₀p, hreg⟩ := primitiveWitness hξ
  have := isLocalizationAway (J := Ideal.span {ξ}) hϖ
  have hroot : ∀ a : WittVector p P.plus ⧸ Ideal.span {ξ},
      Ideal.Quotient.mk (Ideal.span {ξ}) (teichmuller p ϖ) ^ p ∣ a ^ p →
        Ideal.Quotient.mk (Ideal.span {ξ}) (teichmuller p ϖ) ∣ a :=
    (frobeniusModPow_injective_iff (hξ.isDistinguished.mk_teichmuller_pow_dvd_natCast hξ₀p)).mp
      (hξ.isDistinguished.bijective_frobeniusModPow_quotient hξ₀p).1
  exact isUniform_of_dvd_of_pow_dvd_pow (hasBasis_nhds_zero hϖ) hp.out.one_lt hreg hroot

/-- `IsUniform` instance on `untilt p P (Ideal.span {ξ})` when `[Fact ξ.IsPrimitive]`. -/
instance instIsUniform [hξ : Fact ξ.IsPrimitive] :
    IsUniform (untilt p P (Ideal.span {ξ})) :=
  isUniform hξ.out

end Algebraic

/-! ### Perfectoidness, tilt identification, and the untilt Huber pair -/

section Perfectoid

variable [UniformSpace R] [IsUniformAddGroup R] [IsTopologicalRing R] [IsTateRing R]
  [CompleteSpace R] [T2Space R] [CharP R p] [PerfectRing R p] {P : Pair R}
  {ξ : WittVector p P.plus}

/-- **`𝕎 R⁺ ⧸ (ξ)` is an integral perfectoid ring** for a primitive element `ξ`. -/
theorem isIntegralPerfectoid_quotient (hξ : ξ.IsPrimitive) :
    IsIntegralPerfectoid p (WittVector p P.plus ⧸ Ideal.span {ξ}) := by
  have := IsUniform.of_perfectRing (R := R) p
  have := P.isRingOfIntegralElements.isAdicComplete_span_singleton_of_isTopologicallyNilpotent
    (hξ.isTopologicallyNilpotent_coeff_zero.map (φ := P.plus.subtype) continuous_subtypeVal)
  exact hξ.isDistinguished.isIntegralPerfectoid_quotient

/-- **`A⁺` is an integral perfectoid ring** for the untilt along a primitive element `ξ`. -/
theorem isIntegralPerfectoid_untiltPlus (hξ : ξ.IsPrimitive) :
    IsIntegralPerfectoid p (untiltPlus p P (Ideal.span {ξ})) :=
  have := isIntegralPerfectoid_quotient hξ
  IsIntegralPerfectoid.of_ringEquiv (quotientEquivUntiltPlus hξ)

/-- The canonical map `R → uniformTilt p (untilt p P (Ideal.span {ξ}))`,
`x ↦ (sharp (x ^ (1 / p ^ n)))_n`. -/
private noncomputable def toTiltFun (ξ : WittVector p P.plus) (x : R) :
    uniformTilt p (untilt p P (Ideal.span {ξ})) :=
  uniformTilt.mk (fun n ↦ sharp p P (Ideal.span {ξ}) ((iterateFrobeniusEquiv R p n).symm x))
    fun n ↦ by
      rw [← map_pow, iterateFrobeniusEquiv_symm_succ_pow]

private theorem coeff_toTiltFun [Fact ξ.IsPrimitive] (x : R) (n : ℕ) :
    uniformTilt.coeff p (untilt p P (Ideal.span {ξ})) n (toTiltFun ξ x) =
      sharp p P (Ideal.span {ξ}) ((iterateFrobeniusEquiv R p n).symm x) :=
  uniformTilt.coeff_mk _ _ n

/-- `IsTateRing` instance on the tilt `uniformTilt p (untilt p P (Ideal.span {ξ}))` when
`[Fact ξ.IsPrimitive]`. -/
instance instIsTateRingUniformTilt [Fact ξ.IsPrimitive] :
    IsTateRing (uniformTilt p (untilt p P (Ideal.span {ξ}))) := by
  obtain ⟨ϖ, hϖ⟩ := P.isRingOfIntegralElements.exists_isPseudoUniformizer
  refine uniformTilt.isTateRing_of_sharp (ϖ := toTiltFun ξ ϖ) ?_
  rw [coeff_toTiltFun, iterateFrobeniusEquiv_symm_zero_apply]
  exact isPseudoUniformizer_sharp hϖ

private theorem toTiltFun_add_plus_diff [Fact ξ.IsPrimitive] (a b : P.plus) (i m : ℕ) :
    (uniformTilt.coeff p (untilt p P (Ideal.span {ξ})) (i + m) (toTiltFun ξ a) +
        uniformTilt.coeff p (untilt p P (Ideal.span {ξ})) (i + m) (toTiltFun ξ b)) ^ p ^ m -
      uniformTilt.coeff p (untilt p P (Ideal.span {ξ})) i (toTiltFun ξ (a + b)) ∈
      ((p : untilt p P (Ideal.span {ξ})) ^ (m + 1)) •
        (untiltPlus p P (Ideal.span {ξ}) : Set (untilt p P (Ideal.span {ξ}))) := by
  set J := Ideal.span {ξ}
  set A := untilt p P J
  let ai : P.plus := (iterateFrobeniusEquiv P.plus p (i + m)).symm a
  let bi : P.plus := (iterateFrobeniusEquiv P.plus p (i + m)).symm b
  have hsmod : teichmuller p ai + teichmuller p bi ≡ teichmuller p (ai + bi)
      [SMOD span {(p : WittVector p P.plus)}] :=
    SModEq.sub_mem.mpr (teichmuller_add_sub_teichmuller_mem_span_p ai bi)
  have hpow_smod := hsmod.pow_pow_add_one (mem_span_singleton_self (p : WittVector p P.plus)) m
  rw [SModEq.sub_mem, span_singleton_pow, mem_span_singleton] at hpow_smod
  obtain ⟨d, hd⟩ := hpow_smod
  have hsum_pow : (ai + bi) ^ p ^ m = (iterateFrobeniusEquiv P.plus p i).symm (a + b) := by
    rw [add_pow_char_pow, map_add, iterateFrobeniusEquiv_symm_add_pow,
      iterateFrobeniusEquiv_symm_add_pow]
  have hcoeff (x : P.plus) (k : ℕ) :
      uniformTilt.coeff p A k (toTiltFun ξ x) =
        algebraMap (WittVector p P.plus ⧸ J) A
          (Ideal.Quotient.mk J (teichmuller p ((iterateFrobeniusEquiv P.plus p k).symm x))) := by
    rw [coeff_toTiltFun, ← Subring.coe_iterateFrobeniusEquiv_symm, sharp_apply]
  refine ⟨algebraMap (WittVector p P.plus ⧸ J) A (Ideal.Quotient.mk J d),
    mem_untiltPlus.mpr ⟨_, rfl⟩, ?_⟩
  dsimp only
  rw [smul_eq_mul, hcoeff a (i + m), hcoeff b (i + m), ← P.plus.coe_add a b, hcoeff (a + b) i,
    ← hsum_pow, map_pow (teichmuller p) (ai + bi)]
  simpa only [Function.comp_apply, map_sub, map_pow, map_add, map_mul, map_natCast] using
    congrArg (algebraMap (WittVector p P.plus ⧸ J) A ∘ Ideal.Quotient.mk J) hd.symm

private theorem toTiltFun_add_plus [hξ : Fact ξ.IsPrimitive] (a b : P.plus) :
    toTiltFun ξ (a + b) = toTiltFun ξ a + toTiltFun ξ b := by
  set J := Ideal.span {ξ}
  set A := untilt p P J
  apply uniformTilt.ext
  intro i
  have hlim := uniformTilt.coeff_add (toTiltFun ξ a) (toTiltFun ξ b) i
  refine (tendsto_nhds_unique hlim ?_).symm
  rw [← tendsto_sub_nhds_zero_iff, Filter.tendsto_def]
  intro U hU
  obtain ⟨V, hV, hVU⟩ := isBounded_iff.mp isBounded_untiltPlus U hU
  have hev : ∀ᶠ m in atTop, (p : A) ^ (m + 1) ∈ V :=
    ((isTopologicallyNilpotent_natCast hξ.out).comp (tendsto_add_atTop_nat 1)).eventually_mem hV
  exact hev.mono fun m hm ↦ by
    obtain ⟨c, hc, hcm⟩ := toTiltFun_add_plus_diff (ξ := ξ) a b i m
    dsimp only
    rw [← hcm]
    exact hVU (Set.mul_mem_mul hm hc)

/-- `toTiltFun` is a ring homomorphism `R →+* uniformTilt p (untilt p P (Ideal.span {ξ}))`. -/
private noncomputable def toTiltHom [Fact ξ.IsPrimitive] :
    R →+* uniformTilt p (untilt p P (Ideal.span {ξ})) :=
  have hmul : ∀ x y : R, toTiltFun ξ (x * y) = toTiltFun ξ x * toTiltFun ξ y := fun x y ↦ by
    apply uniformTilt.ext
    intro n
    rw [map_mul, coeff_toTiltFun, coeff_toTiltFun, coeff_toTiltFun, map_mul, map_mul]
  { toFun := toTiltFun ξ
    map_one' := uniformTilt.ext fun n ↦ by rw [map_one, coeff_toTiltFun, map_one, map_one]
    map_mul' := hmul
    map_zero' := uniformTilt.ext fun n ↦ by
      rw [uniformTilt.coeff_zero, coeff_toTiltFun, map_zero, map_zero]
    map_add' := fun x y ↦ by
      -- Clear denominators with a power of a pseudouniformiser `ϖ` and reduce to `P.plus`.
      obtain ⟨ϖ, hϖ⟩ := P.isRingOfIntegralElements.exists_isPseudoUniformizer
      obtain ⟨kx, hkx⟩ := exists_mul_pow_mem_of_isTopologicallyNilpotent
        hϖ.isTopologicallyNilpotent P.isRingOfIntegralElements.isOpen x
      obtain ⟨ky, hky⟩ := exists_mul_pow_mem_of_isTopologicallyNilpotent
        hϖ.isTopologicallyNilpotent P.isRingOfIntegralElements.isOpen y
      set k := max kx ky
      have hpow_mem (z : R) (k₀ : ℕ) (hk₀ : z * (ϖ : R) ^ k₀ ∈ P.plus) (hle : k₀ ≤ k) :
          z * (ϖ : R) ^ k ∈ P.plus := by
        rw [← Nat.add_sub_of_le hle, pow_add, ← mul_assoc]
        exact P.plus.mul_mem hk₀ (P.plus.pow_mem ϖ.property _)
      have hu : IsUnit (toTiltFun ξ ((ϖ : R) ^ k)) := by
        rw [uniformTilt.isUnit_iff_coeff_zero, coeff_toTiltFun,
          iterateFrobeniusEquiv_symm_zero_apply, map_pow]
        exact (isPseudoUniformizer_sharp hϖ).isUnit.pow k
      refine hu.mul_right_cancel ?_
      rw [← hmul, add_mul, add_mul, ← hmul, ← hmul]
      exact toTiltFun_add_plus ⟨x * (ϖ : R) ^ k, hpow_mem x kx hkx (le_max_left _ _)⟩
        ⟨y * (ϖ : R) ^ k, hpow_mem y ky hky (le_max_right _ _)⟩ }

private theorem coeff_toTiltHom [Fact ξ.IsPrimitive] (x : R) (n : ℕ) :
    uniformTilt.coeff p (untilt p P (Ideal.span {ξ})) n (toTiltHom x) =
      sharp p P (Ideal.span {ξ}) ((iterateFrobeniusEquiv R p n).symm x) :=
  coeff_toTiltFun x n

/-- `toTiltHom` is injective. -/
private theorem toTiltHom_injective [hξ : Fact ξ.IsPrimitive] :
    Function.Injective (toTiltHom (p := p) (P := P) (ξ := ξ)) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hx0 : sharp p P (Ideal.span {ξ}) x = 0 := by
    have h0 := congrArg (uniformTilt.coeff p (untilt p P (Ideal.span {ξ})) 0) hx
    rw [uniformTilt.coeff_zero, coeff_toTiltHom, iterateFrobeniusEquiv_symm_zero_apply] at h0
    exact h0
  obtain ⟨ϖ, hϖ⟩ := P.isRingOfIntegralElements.exists_isPseudoUniformizer
  have := IsUniform.of_perfectRing (R := R) p
  let D : PairOfDefinition R := PairOfDefinition.ofIsPseudoUniformizer P.plus
    P.isRingOfIntegralElements.isOpen P.isRingOfIntegralElements.isBounded hϖ ϖ.property
  have hmem (n : ℕ) : x ∈ ((ϖ : R) ^ n) • (D.ringOfDefinition : Set R) := by
    let u := (hϖ.isUnit.pow n).unit
    have hsharp : sharp p P (Ideal.span {ξ}) (↑u⁻¹ * x) ∈ untiltPlus p P (Ideal.span {ξ}) := by
      rw [map_mul, hx0, mul_zero]
      exact zero_mem _
    have hplus : ↑u⁻¹ * x ∈ P.plus := (sharp_mem_untiltPlus_iff hξ.out).mp hsharp
    refine ⟨↑u⁻¹ * x, ?_, ?_⟩
    · rw [PairOfDefinition.ofIsPseudoUniformizer_ringOfDefinition]
      exact hplus
    · dsimp only
      rw [smul_eq_mul, ← (hϖ.isUnit.pow n).unit_spec, Units.mul_inv_cancel_left]
  have htend : Tendsto (fun _ : ℕ ↦ x) atTop (𝓝 (0 : R)) :=
    (hϖ.hasBasis_nhds_zero D).tendsto_right_iff.mpr fun n _ ↦ Eventually.of_forall fun _ ↦ hmem n
  exact tendsto_nhds_unique tendsto_const_nhds htend

omit [IsUniformAddGroup R] [CompleteSpace R] [T2Space R] in
private theorem untilt_iterate_frobeniusEquiv_symm_preTiltEquivQuotient
    [IsAdicComplete ((span {ξ}).map constantCoeff) P.plus]
    [IsAdicComplete (span {(p : WittVector p P.plus ⧸ Ideal.span {ξ})})
      (WittVector p P.plus ⧸ Ideal.span {ξ})]
    [Fact ¬IsUnit (p : WittVector p P.plus ⧸ Ideal.span {ξ})]
    (n : ℕ) (x : P.plus) :
    (((frobeniusEquiv (PreTilt (WittVector p P.plus ⧸ Ideal.span {ξ}) p) p).symm^[n])
      ((span {ξ}).preTiltEquivQuotient x)).untilt =
      Ideal.Quotient.mk (span {ξ}) (teichmuller p ((iterateFrobeniusEquiv P.plus p n).symm x)) := by
  rw [iterateFrobeniusEquiv_symm_apply_eq_iterate, ← (span {ξ}).untilt_preTiltEquivQuotient]
  simpa only [RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom] using
    congrArg (fun y : PreTilt _ p ↦ y.untilt)
      (RingHom.map_iterate_frobeniusEquiv_symm p (span {ξ}).preTiltEquivQuotient.toRingHom n x).symm

private theorem mem_range_toTiltHom_of_forall_mem_untiltPlus [hξ : Fact ξ.IsPrimitive]
    [IsAdicComplete ((span {ξ}).map constantCoeff) P.plus]
    [IsAdicComplete (span {(p : WittVector p P.plus ⧸ Ideal.span {ξ})})
      (WittVector p P.plus ⧸ Ideal.span {ξ})]
    [Fact ¬IsUnit (p : WittVector p P.plus ⧸ Ideal.span {ξ})]
    (y : uniformTilt p (untilt p P (Ideal.span {ξ})))
    (hy : ∀ n, uniformTilt.coeff p (untilt p P (Ideal.span {ξ})) n y ∈
      untiltPlus p P (Ideal.span {ξ})) :
    ∃ a : P.plus, toTiltHom (a : R) = y := by
  let J := Ideal.span {ξ}
  let A := untilt p P J
  let A₀ := WittVector p P.plus ⧸ J
  let u : ℕ → A₀ := fun n ↦ (quotientEquivUntiltPlus hξ.out).symm
    ⟨uniformTilt.coeff p A n y, hy n⟩
  have hu_map (n : ℕ) : algebraMap A₀ A (u n) = uniformTilt.coeff p A n y := by
    rw [← coe_quotientEquivUntiltPlus_apply hξ.out (u n),
      (quotientEquivUntiltPlus hξ.out).apply_symm_apply]
  have hu_pow (n : ℕ) : u (n + 1) ^ p = u n := by
    apply algebraMap_injective hξ.out
    rw [map_pow, hu_map, hu_map, uniformTilt.coeff_pow_p]
  let zPerf : Perfection (ModP A₀ p) p :=
    ⟨fun n ↦ Ideal.Quotient.mk (span {(p : A₀)}) (u n), fun n ↦ by
      rw [← map_pow, hu_pow]⟩
  let z : PreTilt A₀ p := PreTilt.equivPerfection.symm zPerf
  obtain ⟨a, ha⟩ := J.preTiltEquivQuotient.surjective z
  refine ⟨a, uniformTilt.ext fun n ↦ ?_⟩
  have hzn_untilt : (((frobeniusEquiv (PreTilt A₀ p) p).symm^[n]) z).untilt = u n := by
    rw [← PreTilt.teichmuller₀_equivPerfection]
    refine Perfection.teichmuller₀_spec fun m ↦ ⟨u (n + m), ?_, ?_⟩
    · rw [PreTilt.coeff_equivPerfection, PreTilt.coeff_iterate_frobeniusEquiv_symm, add_comm]
      exact (PreTilt.coeff_equivPerfection_symm zPerf (m + n)).symm
    · have hpow : ∀ m, u (n + m) ^ p ^ m = u n := fun m ↦ by
        induction m with
        | zero => simp
        | succ m ihm => rw [pow_succ', pow_mul, ← add_assoc, hu_pow, ihm]
      rw [hpow m]
      exact SModEq.rfl
  have hu_eq : Ideal.Quotient.mk J (teichmuller p ((iterateFrobeniusEquiv P.plus p n).symm a)) =
      u n := by
    rw [← untilt_iterate_frobeniusEquiv_symm_preTiltEquivQuotient, ha, hzn_untilt]
  rw [coeff_toTiltHom, ← Subring.coe_iterateFrobeniusEquiv_symm, sharp_apply, hu_eq, hu_map]

private theorem coeff_mul_toTiltHom_mem_untiltPlus [hξ : Fact ξ.IsPrimitive]
    (w : PrimitiveWitness ξ) [IsAdicComplete ((span {ξ}).map constantCoeff) P.plus]
    [IsAdicComplete (span {(p : WittVector p P.plus ⧸ Ideal.span {ξ})})
      (WittVector p P.plus ⧸ Ideal.span {ξ})]
    [Fact ¬IsUnit (p : WittVector p P.plus ⧸ Ideal.span {ξ})]
    (z : uniformTilt p (untilt p P (Ideal.span {ξ}))) (n : ℕ)
    (hz : IsPowerBounded (uniformTilt.coeff p (untilt p P (Ideal.span {ξ})) n z)) :
    uniformTilt.coeff p (untilt p P (Ideal.span {ξ})) n
      (toTiltHom (w.varpi : R) * z) ∈ untiltPlus p P (Ideal.span {ξ}) := by
  let J := Ideal.span {ξ}
  let A := untilt p P J
  let A₀ := WittVector p P.plus ⧸ J
  let π : A₀ := Ideal.Quotient.mk J (teichmuller p w.varpi)
  have := isLocalizationAway (J := J) w.isPseudoUniformizer
  have hdvd : π ^ p ∣ (p : A₀) := hξ.out.isDistinguished.mk_teichmuller_pow_dvd_natCast w.pow_dvd
  have hbij := hξ.out.isDistinguished.bijective_frobeniusModPow_quotient w.pow_dvd
  have hroot : ∀ a : A₀, π ^ p ∣ a ^ p → π ∣ a := (frobeniusModPow_injective_iff hdvd).mp hbij.1
  have hcoeff : uniformTilt.coeff p A n (toTiltHom (w.varpi : R)) =
      algebraMap A₀ A ((((frobeniusEquiv (PreTilt A₀ p) p).symm^[n])
        (J.preTiltEquivQuotient w.varpi)).untilt) := by
    rw [untilt_iterate_frobeniusEquiv_symm_preTiltEquivQuotient, coeff_toTiltHom,
      ← Subring.coe_iterateFrobeniusEquiv_symm, sharp_apply]
  rw [map_mul, hcoeff]
  obtain ⟨b, hb⟩ := (isPowerBounded_iff_forall_untilt_mul_mem_range
    (hasBasis_nhds_zero w.isPseudoUniformizer) w.nonZeroDivisor hroot
    (Associated.of_eq (J.untilt_preTiltEquivQuotient w.varpi).symm)).mp hz n
  exact mem_untiltPlus.mpr ⟨b, hb⟩

/-- `toTiltHom` is surjective. -/
private theorem toTiltHom_surjective [hξ : Fact ξ.IsPrimitive] :
    Function.Surjective (toTiltHom (p := p) (P := P) (ξ := ξ)) := by
  -- Scale by a power of the pseudouniformiser to put every coordinate in `untiltPlus`,
  -- then lift through the tilt equivalence of the distinguished Witt-vector quotient.
  set J := Ideal.span {ξ}
  set A := untilt p P J
  set A₀ := WittVector p P.plus ⧸ J
  rcases subsingleton_or_nontrivial A with _ | _
  · intro y
    exact ⟨0, uniformTilt.ext fun n ↦ Subsingleton.elim _ _⟩
  let w := primitiveWitness hξ.out
  set ϖ := w.varpi
  have : IsAdicComplete (span {(p : A₀)}) A₀ := isAdicComplete_quotient_natCast hξ.out
  have := IsUniform.of_perfectRing (R := R) p
  have hcomplete :=
    P.isRingOfIntegralElements.isAdicComplete_span_singleton_of_isTopologicallyNilpotent
      (hξ.out.isTopologicallyNilpotent_coeff_zero.map (φ := P.plus.subtype) continuous_subtypeVal)
  have : IsAdicComplete (J.map constantCoeff) P.plus := by
    simpa only [J, Ideal.map_span, Set.image_singleton, constantCoeff_apply] using hcomplete
  have : Nontrivial P.plus := CharP.nontrivial_of_char_ne_one hp.out.ne_one
  have hJ : J.map constantCoeff ≠ ⊤ := by
    have hξ₀ : ¬IsUnit (ξ.coeff 0) := IsAdicComplete.not_isUnit_of_mem (mem_span_singleton_self _)
    simpa only [J, Ideal.map_span, Set.image_singleton, constantCoeff_apply, ne_eq,
      span_singleton_eq_top] using hξ₀
  have : Fact ¬IsUnit (p : A₀) := ⟨J.not_isUnit_natCast_quotient hJ⟩
  intro y
  obtain ⟨k, hk⟩ := exists_mul_pow_mem_of_isTopologicallyNilpotent
    (isPseudoUniformizer_sharp (J := J) w.isPseudoUniformizer).isTopologicallyNilpotent
    isOpen_untiltPlus (uniformTilt.coeff p A 0 y)
  have hz_pb (n : ℕ) :
      IsPowerBounded (uniformTilt.coeff p A n (toTiltHom ((ϖ : R) ^ k) * y)) := by
    refine IsPowerBounded.of_pow (pow_ne_zero n hp.out.ne_zero) ?_
    have h0 := uniformTilt.coeff_pow_p_pow (toTiltHom ((ϖ : R) ^ k) * y) 0 n
    rw [zero_add] at h0
    rw [h0, map_mul, coeff_toTiltHom, iterateFrobeniusEquiv_symm_zero_apply, map_pow, mul_comm]
    exact isBounded_untiltPlus.isPowerBounded_of_mem hk
  have hy'_plus (n : ℕ) :
      uniformTilt.coeff p A n (toTiltHom ((ϖ : R) ^ (k + 1)) * y) ∈ untiltPlus p P J := by
    rw [pow_succ', map_mul (toTiltHom (p := p) (P := P) (ξ := ξ)), mul_assoc]
    exact coeff_mul_toTiltHom_mem_untiltPlus w _ n (hz_pb n)
  obtain ⟨a, ha⟩ := mem_range_toTiltHom_of_forall_mem_untiltPlus _ hy'_plus
  let u := (w.isPseudoUniformizer.isUnit.pow (k + 1)).unit
  refine ⟨↑u⁻¹ * (a : R), ?_⟩
  have hu_tilt : IsUnit (toTiltHom (p := p) (P := P) (ξ := ξ) (u : R)) :=
    u.isUnit.map toTiltHom
  refine hu_tilt.mul_left_cancel ?_
  rw [← map_mul, ← mul_assoc, Units.mul_inv, one_mul]
  dsimp only [u]
  rw [(w.isPseudoUniformizer.isUnit.pow (k + 1)).unit_spec]
  exact ha

/-- **The tilt of a primitive untilt is `R`** (Scholze, *Étale cohomology of diamonds*,
Theorem 3.17): `uniformTilt p (untilt p P (Ideal.span {ξ})) ≃+* R`, with inverse
`x ↦ (sharp (x ^ (1 / p ^ n)))_n`. -/
noncomputable def tiltEquiv [Fact ξ.IsPrimitive] :
    uniformTilt p (untilt p P (Ideal.span {ξ})) ≃+* R :=
  (RingEquiv.ofBijective (toTiltHom (p := p) (P := P) (ξ := ξ))
    ⟨toTiltHom_injective, toTiltHom_surjective⟩).symm

/-- The `n`-th coordinate of `tiltEquiv.symm x` is `sharp (x ^ (1 / p ^ n))`. -/
@[simp]
theorem coeff_tiltEquiv_symm [Fact ξ.IsPrimitive] (x : R) (n : ℕ) :
    uniformTilt.coeff p (untilt p P (Ideal.span {ξ})) n
        ((tiltEquiv (p := p) (P := P) (ξ := ξ)).symm x) =
      sharp p P (Ideal.span {ξ}) ((iterateFrobeniusEquiv R p n).symm x) :=
  coeff_toTiltFun x n

/-- Under `tiltEquiv`, `untilt.sharp` agrees with the zeroth coordinate of `uniformTilt`. -/
@[simp]
theorem sharp_tiltEquiv [Fact ξ.IsPrimitive]
    (y : uniformTilt p (untilt p P (Ideal.span {ξ}))) :
    sharp p P (Ideal.span {ξ}) (tiltEquiv y) =
      uniformTilt.coeff p (untilt p P (Ideal.span {ξ})) 0 y := by
  have h := coeff_tiltEquiv_symm (P := P) (ξ := ξ) (tiltEquiv y) 0
  rw [(tiltEquiv).symm_apply_apply, iterateFrobeniusEquiv_symm_zero_apply] at h
  exact h.symm

/-- **`tiltEquiv` is a homeomorphism** `A♭ ≃ₜ R`. -/
theorem isHomeomorph_tiltEquiv [hξ : Fact ξ.IsPrimitive] :
    IsHomeomorph (tiltEquiv (p := p) (P := P) (ξ := ξ)) := by
  set J := Ideal.span {ξ}
  set A := untilt p P J
  have hcont_symm : Continuous (tiltEquiv (p := p) (P := P) (ξ := ξ)).symm := by
    rw [uniformTilt.continuous_iff]
    intro n
    have heq :
        (fun x : R ↦ uniformTilt.coeff p A n ((tiltEquiv (p := p) (P := P) (ξ := ξ)).symm x)) =
          ⇑(sharp p P J) ∘ ⇑(iterateFrobeniusEquiv R p n).symm :=
      funext fun x ↦ coeff_tiltEquiv_symm x n
    rw [heq]
    exact (continuous_sharp hξ.out).comp (TauCeti.Huber.continuous_iterateFrobeniusEquiv_symm p n)
  have hcont : Continuous (tiltEquiv (p := p) (P := P) (ξ := ξ)) := by
    refine continuous_of_continuousAt_zero
      (tiltEquiv (p := p) (P := P) (ξ := ξ) : uniformTilt p A →+ R) ?_
    obtain ⟨ϖ, hϖ⟩ := P.isRingOfIntegralElements.exists_isPseudoUniformizer
    have := IsUniform.of_perfectRing (R := R) p
    let D : PairOfDefinition R := PairOfDefinition.ofIsPseudoUniformizer P.plus
      P.isRingOfIntegralElements.isOpen P.isRingOfIntegralElements.isBounded hϖ ϖ.property
    rw [ContinuousAt, map_zero, (hϖ.hasBasis_nhds_zero D).tendsto_right_iff]
    intro n _
    have hV : uniformTilt.coeff p A 0 ⁻¹'
        (awayNhd (Ideal.Quotient.mk J (teichmuller p ϖ)) A n : Set A) ∈
        𝓝 (0 : uniformTilt p A) := by
      have h0 : uniformTilt.coeff p A 0 0 = 0 := uniformTilt.coeff_zero 0
      exact (uniformTilt.continuous_coeff 0).continuousAt.preimage_mem_nhds
        (h0.symm ▸ (hasBasis_nhds_zero (J := J) hϖ).mem_of_mem (i := n) trivial)
    refine Filter.mem_of_superset hV fun y hy ↦ ?_
    obtain ⟨b, hb⟩ := mem_awayNhd.mp hy
    let u := (hϖ.isUnit.pow n).unit
    have hsharp : sharp p P J (↑u⁻¹ * tiltEquiv y) ∈ untiltPlus p P J := by
      rw [map_mul, sharp_tiltEquiv y, ← hb, map_mul, map_pow,
        ← sharp_apply ϖ, ← map_pow, ← mul_assoc, ← map_mul]
      have hu1 : (↑u⁻¹ : R) * (ϖ : R) ^ n = 1 := Units.inv_mul u
      rw [hu1, map_one, one_mul]
      exact mem_untiltPlus.mpr ⟨b, rfl⟩
    refine ⟨↑u⁻¹ * tiltEquiv y, ?_, ?_⟩
    · rw [PairOfDefinition.ofIsPseudoUniformizer_ringOfDefinition]
      exact (sharp_mem_untiltPlus_iff hξ.out).mp hsharp
    · dsimp only
      rw [AddMonoidHom.coe_ofClass, smul_eq_mul, ← (hϖ.isUnit.pow n).unit_spec,
        Units.mul_inv_cancel_left]
  exact (Homeomorph.mk (tiltEquiv (p := p) (P := P) (ξ := ξ)).toEquiv hcont hcont_symm).isHomeomorph

end Perfectoid

end TauCeti.Perfectoid.untilt
