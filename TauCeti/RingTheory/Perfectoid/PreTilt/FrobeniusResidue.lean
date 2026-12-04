/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Complex.GaloisAction
public import TauCeti.RingTheory.Perfectoid.PreTilt.Map
public import TauCeti.RingTheory.Perfectoid.PreTilt.Residue
public import TauCeti.RingTheory.Valuation.DecompGroup

import Mathlib.RingTheory.WittVector.Frobenius
import TauCeti.NumberTheory.Padics.Complex.Basic

/-!
# Triviality of `φ ^ n ∘ g` on the Witt residue specialization

Let `A` be a local ring in which the prime `p` is not a unit, and let `g : A ≃+* A` be a ring
automorphism whose inverse `g⁻¹` acts as `a ↦ a ^ p ^ n` modulo `maximalIdeal A`. Then `φ ^ n ∘ g`
acts trivially on `PreTilt.residue A p : PreTilt A p →+* ResidueField A`, and `φ ^ n ∘ W(g♭)` acts
trivially on `W(PreTilt A p) →+* W(ResidueField A)`.

In an ultrametric normed ring, the closed and open unit balls are clopen, so the Frobenius
congruence locus `{y | ‖y‖ ≤ 1 → ‖f y - y ^ q‖ < 1}` is closed for continuous `f`. A Frobenius
element `g⁻¹` for `p ^ n` on the valuation ring of `ℚ̄_p` therefore extends by continuity to
`𝓞_ℂ_[p]`, yielding triviality of `φ ^ n ∘ W(g♭)` on the image of `W(PreTilt 𝓞_ℂ_[p] p)` in
`W(ResidueField 𝓞_ℂ_[p])`.

## Main definitions

* `PadicComplexInt.galoisEquiv`: the ring automorphism of `𝓞_ℂ_[p]` induced by `Gal(ℚ̄_p / ℚ_p)`.

## Main results

* `PreTilt.residue_map_pow_prime_pow`, `PreTilt.residue_iterate_frobenius_map`: `φ ^ n ∘ g` acts
  trivially on `PreTilt.residue A p`.
* `TauCeti.WittVector.map_residue_iterate_frobenius_map`: `φ ^ n ∘ W(g♭)` acts trivially on
  `W(A♭) → W(ResidueField A)`.
* `TauCeti.isClosed_frobeniusCongruence`: the ultrametric Frobenius congruence locus is closed.
* `PadicComplexInt.galoisEquiv_coe`, `PadicComplexInt.galoisEquiv_symm_coe`,
  `PadicComplexInt.galoisEquiv_symm_sub_pow_mem_maximalIdeal`: Galois action on `𝓞_ℂ_[p]` and
  extension of a Frobenius congruence from `ℚ̄_p` to `𝓞_ℂ_[p]`.
* `PadicComplex.map_residue_iterate_frobenius_galoisEquiv`: triviality of `φ ^ n ∘ g` on the image
  of `W(PreTilt 𝓞_ℂ_[p] p)` in `W(ResidueField 𝓞_ℂ_[p])`.

## Provenance

`PadicComplex.map_residue_iterate_frobenius_galoisEquiv` adapts
`New.Period.toWittResidue_smul_of_isFrob` in `src/Lib/PadicHodge/PeriodRings/Ainf.lean` in
grh-lean (https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0,
Copyright 2026 Anthropic, PBC), working directly on zeroth coordinates of `PreTilt A p`.

## References

* J.-M. Fontaine, *Le corps des périodes `p`-adiques*, Astérisque 223 (1994), §2.
-/

public section

open Ideal IsLocalRing

namespace PreTilt

variable {A : Type*} [CommRing A] [IsLocalRing A] {p : ℕ} [Fact p.Prime] [Fact ¬IsUnit (p : A)]

/-- If `g⁻¹` acts as `a ↦ a ^ p ^ n` modulo `maximalIdeal A`, then
`PreTilt.residue A p (PreTilt.map p g x) ^ p ^ n = PreTilt.residue A p x`. -/
theorem residue_map_pow_prime_pow {g : A ≃+* A} {n : ℕ}
    (hg : ∀ a : A, g.symm a - a ^ p ^ n ∈ maximalIdeal A) (x : PreTilt A p) :
    PreTilt.residue A p (PreTilt.map p (g : A →+* A) x) ^ p ^ n = PreTilt.residue A p x := by
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (PreTilt.coeff 0 x)
  have hga : Ideal.Quotient.mk (span {(p : A)}) (g a) =
      PreTilt.coeff 0 (PreTilt.map p (g : A →+* A) x) := by
    rw [PreTilt.coeff_map, ← ha, ModP.map_mk]; rfl
  rw [PreTilt.residue_eq_of_mk_eq_coeff_zero hga, PreTilt.residue_eq_of_mk_eq_coeff_zero ha]
  have hsub := (IsLocalRing.residue_eq_zero_iff _).mpr (hg (g a))
  rw [g.symm_apply_apply, map_sub, map_pow, sub_eq_zero] at hsub
  exact hsub.symm

/-- If `g⁻¹` acts as `a ↦ a ^ p ^ n` modulo `maximalIdeal A`, then `φ ^ n ∘ g` acts trivially on
`PreTilt.residue A p`. -/
theorem residue_iterate_frobenius_map {g : A ≃+* A} {n : ℕ}
    (hg : ∀ a : A, g.symm a - a ^ p ^ n ∈ maximalIdeal A) (x : PreTilt A p) :
    PreTilt.residue A p ((frobenius (PreTilt A p) p)^[n] (PreTilt.map p (g : A →+* A) x)) =
      PreTilt.residue A p x := by
  rw [iterate_frobenius, map_pow]
  exact residue_map_pow_prime_pow hg x

end PreTilt

namespace TauCeti.WittVector

open _root_.WittVector

variable {A : Type*} [CommRing A] [IsLocalRing A] {p : ℕ} [Fact p.Prime] [Fact ¬IsUnit (p : A)]

/-- If `g⁻¹` acts as `a ↦ a ^ p ^ n` modulo `maximalIdeal A`, then `φ ^ n ∘ W(g♭)` acts trivially
on the Witt residue specialization `W(A♭) → W(ResidueField A)`. -/
theorem map_residue_iterate_frobenius_map {g : A ≃+* A} {n : ℕ}
    (hg : ∀ a : A, g.symm a - a ^ p ^ n ∈ maximalIdeal A) (w : WittVector p (PreTilt A p)) :
    map (PreTilt.residue A p)
        ((WittVector.frobenius (p := p))^[n] (map (PreTilt.map p (g : A →+* A)) w)) =
      map (PreTilt.residue A p) w := by
  ext i
  have hcoeff : ∀ (m : ℕ) (z : WittVector p (PreTilt A p)),
      (((WittVector.frobenius (p := p))^[m] z).coeff i) = (z.coeff i) ^ p ^ m := fun m ↦ by
    induction m with
    | zero => intro z; simp
    | succ m ih =>
      intro z
      rw [Function.iterate_succ_apply', coeff_frobenius_charP, ih, ← pow_mul, ← pow_succ]
  simp only [map_coeff, hcoeff, map_pow]
  exact PreTilt.residue_map_pow_prime_pow hg (w.coeff i)

end TauCeti.WittVector

namespace TauCeti

/-- In an ultrametric normed ring, `{y | ‖y‖ ≤ 1 → ‖f y - y ^ q‖ < 1}` is closed for continuous `f`.
-/
theorem isClosed_frobeniusCongruence {C : Type*} [NormedRing C] [IsUltrametricDist C]
    {f : C → C} (hf : Continuous f) (q : ℕ) :
    IsClosed {y : C | ‖y‖ ≤ 1 → ‖f y - y ^ q‖ < 1} := by
  have hset : {y : C | ‖y‖ ≤ 1 → ‖f y - y ^ q‖ < 1} =
      (Metric.closedBall (0 : C) 1)ᶜ ∪ (fun y : C ↦ f y - y ^ q) ⁻¹' Metric.ball (0 : C) 1 := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_compl_iff, Metric.mem_closedBall,
      dist_zero_right, Set.mem_preimage, Metric.mem_ball, imp_iff_not_or]
  rw [hset]
  exact (IsUltrametricDist.isOpen_closedBall (0 : C) one_ne_zero).isClosed_compl.union
    ((IsUltrametricDist.isClosed_ball (0 : C) 1).preimage (hf.sub (continuous_pow q)))

end TauCeti

namespace PadicComplexInt

variable {p : ℕ} [Fact p.Prime]

/-- The ring automorphism of `𝓞_ℂ_[p]` induced by `g ∈ Gal(ℚ̄_p / ℚ_p)` via isometries on `ℂ_[p]`.
-/
noncomputable def galoisEquiv (g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) :
    𝓞_ℂ_[p] ≃+* 𝓞_ℂ_[p] where
  toFun a := ⟨g • (a : ℂ_[p]), PadicComplexInt.mem_iff_norm_le_one.mpr (by
    rw [← dist_zero_right, ← PadicComplex.algEquiv_smul_zero g,
      (isometry_smul ℂ_[p] g).dist_eq, dist_zero_right]
    exact PadicComplexInt.mem_iff_norm_le_one.mp a.property)⟩
  invFun a := ⟨g⁻¹ • (a : ℂ_[p]), PadicComplexInt.mem_iff_norm_le_one.mpr (by
    rw [← dist_zero_right, ← PadicComplex.algEquiv_smul_zero g⁻¹,
      (isometry_smul ℂ_[p] g⁻¹).dist_eq, dist_zero_right]
    exact PadicComplexInt.mem_iff_norm_le_one.mp a.property)⟩
  left_inv a := Subtype.ext (PadicComplex.algEquiv_inv_smul_smul g (a : ℂ_[p]))
  right_inv a := Subtype.ext (PadicComplex.algEquiv_smul_inv_smul g (a : ℂ_[p]))
  map_mul' a b := Subtype.ext (PadicComplex.algEquiv_smul_mul g (a : ℂ_[p]) (b : ℂ_[p]))
  map_add' a b := Subtype.ext (PadicComplex.algEquiv_smul_add g (a : ℂ_[p]) (b : ℂ_[p]))

@[simp] theorem galoisEquiv_coe (g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (a : 𝓞_ℂ_[p]) :
    ((galoisEquiv g a : 𝓞_ℂ_[p]) : ℂ_[p]) = g • (a : ℂ_[p]) := by rfl

@[simp] theorem galoisEquiv_symm_coe (g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (a : 𝓞_ℂ_[p]) :
    (((galoisEquiv g).symm a : 𝓞_ℂ_[p]) : ℂ_[p]) = g⁻¹ • (a : ℂ_[p]) := by rfl

/-- If `g⁻¹` is a Frobenius for `p ^ n` on the valuation ring of `ℚ̄_p`, then
`g⁻¹(a) - a ^ p ^ n ∈ maximalIdeal 𝓞_ℂ_[p]` for every `a : 𝓞_ℂ_[p]`. -/
theorem galoisEquiv_symm_sub_pow_mem_maximalIdeal {g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p}
    {n : ℕ} (hg : (NormedField.valuation (K := PadicAlgCl p)).valuationSubring.IsFrob
      (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (p ^ n) g⁻¹) (a : 𝓞_ℂ_[p]) :
    (galoisEquiv g).symm a - a ^ p ^ n ∈ maximalIdeal 𝓞_ℂ_[p] := by
  have hclosed : ∀ y : ℂ_[p], ‖y‖ ≤ 1 → ‖g⁻¹ • y - y ^ p ^ n‖ < 1 := fun y ↦ by
    induction y using UniformSpace.Completion.induction_on with
    | hp => exact TauCeti.isClosed_frobeniusCongruence (continuous_const_smul g⁻¹) (p ^ n)
    | ih x =>
      intro hx
      have hx' : x ∈ (NormedField.valuation (K := PadicAlgCl p)).valuationSubring := by
        rw [Valuation.mem_valuationSubring_iff, ← NNReal.coe_le_coe, NormedField.valuation_apply,
          coe_nnNorm, NNReal.coe_one]
        rwa [UniformSpace.Completion.norm_coe] at hx
      obtain ⟨_, hmax⟩ := ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal.mp
        (ValuationSubring.IsFrob.sub_pow_mem_nonunits _ _ hg hx')
      have hv := (Valuation.mem_maximalIdeal_iff (PadicAlgCl p)
        (NormedField.valuation (K := PadicAlgCl p))).mp hmax
      rw [← NNReal.coe_lt_coe, NormedField.valuation_apply, coe_nnNorm, NNReal.coe_one] at hv
      simpa [↓UniformSpace.Completion.algEquiv_smul_coe, PadicComplex.coe_eq, ← map_pow,
        ← map_sub, PadicComplex.norm_extends] using hv
  have hnorm : ‖(((galoisEquiv g).symm a - a ^ p ^ n : 𝓞_ℂ_[p]) : ℂ_[p])‖ < 1 := by
    simpa [AddSubgroupClass.coe_sub, SubmonoidClass.coe_pow] using
      hclosed (a : ℂ_[p]) (PadicComplexInt.mem_iff_norm_le_one.mp a.property)
  refine (Valuation.mem_maximalIdeal_iff ℂ_[p] (PadicComplex.valued p).v).mpr ?_
  rwa [← NNReal.coe_lt_coe, PadicComplex.valuation_coe, NNReal.coe_one]

end PadicComplexInt

namespace PadicComplex

variable {p : ℕ} [Fact p.Prime] [Fact ¬IsUnit (p : 𝓞_ℂ_[p])]

/-- If `g⁻¹` is a Frobenius for `p ^ n` on the valuation ring of `ℚ̄_p`, then `φ ^ n ∘ g` acts
trivially on the image of `A_inf = W(PreTilt 𝓞_ℂ_[p] p)` in `W(ResidueField 𝓞_ℂ_[p])`. -/
theorem map_residue_iterate_frobenius_galoisEquiv {g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p}
    {n : ℕ} (hg : (NormedField.valuation (K := PadicAlgCl p)).valuationSubring.IsFrob
      (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (p ^ n) g⁻¹)
    (w : WittVector p (PreTilt 𝓞_ℂ_[p] p)) :
    WittVector.map (PreTilt.residue 𝓞_ℂ_[p] p) ((WittVector.frobenius (p := p))^[n]
        (WittVector.map (PreTilt.map p (PadicComplexInt.galoisEquiv g : 𝓞_ℂ_[p] →+* 𝓞_ℂ_[p]))
          w)) = WittVector.map (PreTilt.residue 𝓞_ℂ_[p] p) w :=
  TauCeti.WittVector.map_residue_iterate_frobenius_map
    (PadicComplexInt.galoisEquiv_symm_sub_pow_mem_maximalIdeal hg) w

end PadicComplex
