/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
public import Mathlib.RingTheory.Valuation.ValuationRing

import TauCeti.RingTheory.Almost.ValuationRing

/-!
# Torsion-freeness of `𝔪 ⊗ S` for reduced algebras

Let `R` be a commutative ring, `I` a flat ideal of `R`, and `S` a reduced commutative `R`-algebra.
If every element `m ∈ I` factors as `m = s * k` with `k ∈ I` and `s` in the radical of `(t)` (that
is, `t ∣ s ^ n` for some `n`), then multiplication by `t` is injective on `I ⊗[R] S`
(`Ideal.isSMulRegular_tensorProduct_of_isReduced`): any `t`-torsion element `x ∈ S` makes `s • x`
nilpotent and hence zero, so `m ⊗ x = k ⊗ (s • x) = 0`, and flatness of `I` transfers this to the
kernel of `t` on `I ⊗[R] S`. When this factorization holds for every non-zero-divisor `t` of `R`,
the tensor product `I ⊗[R] S` is torsion-free over `R`
(`Ideal.isTorsionFree_tensorProduct_of_isReduced`).

The main application is to the maximal ideal `𝔪` of a rank-one valuation domain `V` whose maximal
ideal is not finitely generated (such as the tilt `O♭` of the ring of integers of `ℂ_p`). In any
nontrivial `PreValuationRing` whose maximal ideal is not finitely generated, every `m ∈ 𝔪` factors
as a single product `s * k` with `s, k ∈ 𝔪`
(`TauCeti.ValuationRing.exists_mul_eq_of_mem_maximalIdeal`), strengthening idempotence `𝔪² = 𝔪`.
When `V` is a valuation domain in which `𝔪` lies in the radical of `(t)` for every nonzero `t`,
`𝔪` is flat and `𝔪 ⊗[V] S` is therefore torsion-free over `V` for every reduced `V`-algebra `S`
(`TauCeti.ValuationRing.isTorsionFree_maximalIdeal_tensorProduct_of_isReduced`). This is used in
almost descent for perfect `O♭`-algebras, where `𝔪 ⊗[O♭] S` appears as an exact coefficient module.

## Main results

* `Ideal.isSMulRegular_tensorProduct_of_isReduced`: regularity of `t` on `I ⊗[R] S` for a flat
  ideal `I` and reduced `R`-algebra `S` when every element of `I` factors through `I` and the
  radical of `(t)`.
* `Ideal.isTorsionFree_tensorProduct_of_isReduced`: torsion-freeness of `I ⊗[R] S` when the same
  factorization holds for every non-zero-divisor `t`.
* `TauCeti.ValuationRing.exists_mul_eq_of_mem_maximalIdeal`: in a nontrivial `PreValuationRing`
  with non-finitely-generated maximal ideal `𝔪`, every element of `𝔪` is a product of two elements
  of `𝔪`.
* `TauCeti.ValuationRing.isSMulRegular_maximalIdeal_tensorProduct_of_isReduced` and
  `TauCeti.ValuationRing.isTorsionFree_maximalIdeal_tensorProduct_of_isReduced`: regularity and
  torsion-freeness of `𝔪 ⊗[V] S` for a valuation domain `V` with non-finitely-generated maximal
  ideal `𝔪` and a reduced `V`-algebra `S`.

## References

* P. Scholze, *Étale cohomology of diamonds*, arXiv:1709.07343 (2017), §8.
* `grh-lean`, https://github.com/lsernau/grh-lean (at commit `647eeedb4f0a`, Apache 2.0,
  Copyright 2026 Anthropic, PBC), file `src/Lib/PadicComparison/Descent/AlmostDescent.lean`
  (`New.Variety.MaxIdealFlat.exists_smul_eq`,
  `New.Variety.MaxIdealTensor.isTorsionFree_of_isReduced`).
-/

public section

open TensorProduct

section Ideal

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] [IsReduced S]

/-- For a flat ideal `I` of `R`, a reduced `R`-algebra `S`, and `t : R`, if every `m ∈ I` factors
as `s * k` with `k ∈ I` and `s ∈ √(t)`, then `t` is regular on `I ⊗[R] S`. -/
theorem Ideal.isSMulRegular_tensorProduct_of_isReduced (I : Ideal R) [Module.Flat R I] {t : R}
    (hI : ∀ m ∈ I, ∃ s ∈ (Ideal.span {t}).radical, ∃ k ∈ I, s * k = m) :
    IsSMulRegular (I ⊗[R] S) t := by
  -- Every `t`-torsion element `x ∈ S` is killed by `s`, since `s ^ n ∈ (t)` makes `s • x`
  -- nilpotent in the reduced ring `S`.
  have h_ker : LinearMap.lTensor I (LinearMap.ker (LinearMap.lsmul R S t)).subtype = 0 := by
    refine TensorProduct.ext' fun ⟨m, hm⟩ ⟨x, hx⟩ ↦ ?_
    obtain ⟨s, hs, k, hk, rfl⟩ := hI m hm
    obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hs
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp hn
    have htx : t • x = 0 := LinearMap.mem_ker.mp hx
    have hnil : (s • x) ^ (n + 1) = 0 := by
      rw [smul_pow, pow_succ, hd, mul_assoc, mul_comm t, mul_smul, pow_succ', ← smul_mul_assoc,
        htx, zero_mul, smul_zero]
    have hsx : s • x = 0 := IsReduced.eq_zero _ ⟨n + 1, hnil⟩
    have hm_eq : (⟨s * k, hm⟩ : I) = s • (⟨k, hk⟩ : I) := Subtype.ext rfl
    rw [LinearMap.lTensor_tmul, Submodule.subtype_apply, hm_eq, smul_tmul, hsx, tmul_zero,
      LinearMap.zero_apply]
  have h_inj : Function.Injective (LinearMap.lTensor I (DistribSMul.toLinearMap R S t)) :=
    (LinearMap.injective_iff_eq_zero_of_exact
      (Module.Flat.lTensor_exact I (LinearMap.lsmul R S t).exact_subtype_ker_map)).mpr h_ker
  rwa [LinearMap.lTensor_smul_action] at h_inj

/-- For a flat ideal `I` of `R` and a reduced `R`-algebra `S`, if for every regular element `t`
of `R` each `m ∈ I` factors as `s * k` with `k ∈ I` and `s ∈ √(t)`, then `I ⊗[R] S` is
torsion-free over `R`. -/
theorem Ideal.isTorsionFree_tensorProduct_of_isReduced (I : Ideal R) [Module.Flat R I]
    (hI : ∀ t : R, IsRegular t → ∀ m ∈ I,
      ∃ s ∈ (Ideal.span {t}).radical, ∃ k ∈ I, s * k = m) :
    Module.IsTorsionFree R (I ⊗[R] S) :=
  ⟨fun t ht ↦ I.isSMulRegular_tensorProduct_of_isReduced (hI t ht)⟩

end Ideal

namespace TauCeti.ValuationRing

open IsLocalRing

/-- In a nontrivial commutative ring in which any two elements are comparable by divisibility,
if the maximal ideal `𝔪` is not finitely generated then every element of `𝔪` factors as a single
product `s * k` with `s, k ∈ 𝔪`. -/
theorem exists_mul_eq_of_mem_maximalIdeal {V : Type*} [CommRing V] [Nontrivial V]
    [PreValuationRing V] (hfg : ¬ (maximalIdeal V).FG) {m : V} (hm : m ∈ maximalIdeal V) :
    ∃ s ∈ maximalIdeal V, ∃ k ∈ maximalIdeal V, s * k = m := by
  -- Some `k ∈ 𝔪` is not a multiple of `m`, since otherwise `𝔪 = (m)` would be finitely generated.
  obtain ⟨k, hk, hmk⟩ : ∃ k ∈ maximalIdeal V, ¬ m ∣ k := by
    by_contra! h
    have heq : Ideal.span {m} = maximalIdeal V := le_antisymm
      ((Ideal.span_singleton_le_iff_mem _).mpr hm)
      fun y hy ↦ Ideal.mem_span_singleton.mpr (h y hy)
    exact hfg (heq ▸ Submodule.fg_span_singleton m)
  obtain ⟨s, rfl⟩ := (_root_.ValuationRing.dvd_total m k).resolve_left hmk
  have hs_mem : s ∈ maximalIdeal V := by
    by_contra hs_unit
    exact hmk ((notMem_maximalIdeal.mp hs_unit).mul_right_dvd.mpr dvd_rfl)
  exact ⟨s, hs_mem, k, hk, mul_comm s k⟩

section ValuationDomain

variable {V S : Type*} [CommRing V] [IsDomain V] [ValuationRing V]
  [CommRing S] [Algebra V S] [IsReduced S]

/-- For a valuation domain `V` whose maximal ideal `𝔪` is not finitely generated and lies in the
radical of `(t)`, and any reduced `V`-algebra `S`, multiplication by `t` is injective on
`𝔪 ⊗[V] S`. -/
theorem isSMulRegular_maximalIdeal_tensorProduct_of_isReduced
    (hfg : ¬ (maximalIdeal V).FG) {t : V} (ht : maximalIdeal V ≤ (Ideal.span {t}).radical) :
    IsSMulRegular (maximalIdeal V ⊗[V] S) t := by
  have : Module.Flat V (maximalIdeal V) :=
    TauCeti.Almost.BasicSetup.ofValuationRing_ideal hfg ▸
      TauCeti.Almost.BasicSetup.flat_ofValuationRing_ideal hfg
  refine (maximalIdeal V).isSMulRegular_tensorProduct_of_isReduced fun m hm ↦ ?_
  obtain ⟨s, hs, k, hk, hsk⟩ := exists_mul_eq_of_mem_maximalIdeal hfg hm
  exact ⟨s, ht hs, k, hk, hsk⟩

/-- For a valuation domain `V` whose maximal ideal `𝔪` is not finitely generated and lies in the
radical of `(t)` for every nonzero `t : V` (for instance, a rank-one valuation domain with
non-finitely-generated maximal ideal), `𝔪 ⊗[V] S` is torsion-free over `V` for every reduced
`V`-algebra `S`. -/
theorem isTorsionFree_maximalIdeal_tensorProduct_of_isReduced
    (hfg : ¬ (maximalIdeal V).FG)
    (hV : ∀ t : V, t ≠ 0 → maximalIdeal V ≤ (Ideal.span {t}).radical) :
    Module.IsTorsionFree V (maximalIdeal V ⊗[V] S) :=
  ⟨fun t ht ↦ isSMulRegular_maximalIdeal_tensorProduct_of_isReduced hfg (hV t ht.ne_zero)⟩

end ValuationDomain

end TauCeti.ValuationRing
