/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.BasisReduction
public import TauCeti.RingTheory.DeltaRing.Basic

/-!
# Testing a Frobenius lift on a topological basis

For a semilinear ring endomorphism preserving the ideal of definition, the
Frobenius congruence can be checked on the coefficients and basis vectors.
Only the reduction modulo `p` needs to be separated. In the crystalline case
this separation is automatic.
-/

public section

namespace TauCeti.AdicBasis

open Ideal DeltaRing

variable {κ A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
  {p : ℕ} [hp : Fact p.Prime] {I : Ideal A}
  (c : AdicBasis κ I B) {φ : A →+* A} (hφ : IsFrobeniusLift p φ) (ψ : B →+* B)
  (ha : ∀ a, ψ (algebraMap A B a) = algebraMap A B (φ a))
  (hb : ∀ i, (p : B) ∣ ψ (c.b i) - c.b i ^ p)

local notation "P" => span {(p : B)}
local notation "π" => Ideal.Quotient.mk P
local notation "J" => Ideal.map (algebraMap A B) I

include hφ ha hb in
/-- The congruence holds on every finite combination. -/
theorem mk_frobenius_sum (a : κ → A) (s : Finset κ) :
    π (ψ (∑ i ∈ s, a i • c.b i)) = π ((∑ i ∈ s, a i • c.b i) ^ p) := by
  classical
  have hsc (x : A) : π (ψ (algebraMap A B x)) = π (algebraMap A B x ^ p) := by
    rw [ha, Ideal.Quotient.eq, mem_span_singleton, ← map_pow, ← map_sub]
    simpa only [map_natCast] using map_dvd (algebraMap A B) (hφ.dvd_sub_pow x)
  have hadd (x y : B) : π (x ^ p) + π (y ^ p) = π ((x + y) ^ p) := by
    rw [← map_add, Ideal.Quotient.eq, mem_span_singleton]
    exact ⟨_, (DeltaRing.natCast_mul_addCorrection (p := p) x y).symm⟩
  induction s using Finset.induction_on with
  | empty => simp [zero_pow hp.out.ne_zero]
  | @insert i s hi ih =>
    have hi' : π (ψ (c.b i)) = π (c.b i ^ p) :=
      Ideal.Quotient.eq.mpr (mem_span_singleton.mpr (hb i))
    rw [Finset.sum_insert hi, map_add, map_add, ih, ← hadd, Algebra.smul_def, map_mul,
      map_mul, hsc, hi', mul_pow, map_mul]

include hφ ha hb in
/-- Test the lift on a basis without requiring the completion to be algebraically free. -/
theorem isFrobeniusLift_of_basis [IsHausdorff I (B ⧸ P)] (hI : I.map φ ≤ I) :
    IsFrobeniusLift p ψ := by
  classical
  have hJ : (J).map ψ ≤ J := by
    have he : ψ.comp (algebraMap A B) = (algebraMap A B).comp φ := RingHom.ext ha
    rw [Ideal.map_map, he, ← Ideal.map_map]
    exact Ideal.map_mono hI
  refine (isFrobeniusLift_iff_mk_eq ψ).mpr fun x ↦
    (IsHausdorff.eq_iff_smodEq (I := I)).mpr fun k ↦ SModEq.sub_mem.mpr ?_
  obtain ⟨s, hs⟩ := (c.eventually_sub_sum_mem x k).exists
  let z := ∑ i ∈ s, c.coord i x • c.b i
  have hz : π (ψ z) = π (z ^ p) := c.mk_frobenius_sum hφ ψ ha hb _ s
  have hx : x - z ∈ J ^ k := by
    rw [Ideal.smul_top_eq_map, Ideal.map_pow] at hs
    exact hs
  have h₁ : ψ x - ψ z ∈ J ^ k := by
    rw [← map_sub]
    have h := Ideal.mem_map_of_mem ψ hx
    rw [Ideal.map_pow] at h
    exact Ideal.pow_right_mono hJ k h
  have h₂ : x ^ p - z ^ p ∈ J ^ k := by
    rw [← Ideal.Quotient.eq, map_pow, map_pow, Ideal.Quotient.eq.mpr hx]
  have hred {t : B} (ht : t ∈ J ^ k) : π t ∈ I ^ k • (⊤ : Submodule A (B ⧸ P)) := by
    apply Submodule.smul_top_le_comap_smul_top _ (Ideal.Quotient.mkₐ A P).toLinearMap
    rw [Ideal.smul_top_eq_map, Ideal.map_pow]
    exact ht
  have h := sub_mem (hred h₁) (hred h₂)
  rw [map_sub, map_sub, hz, sub_sub_sub_cancel_right] at h
  exact h

include hφ ha in
/-- A denominator regular modulo `p` can be cleared before testing the Frobenius
congruence. This applies when the undivided monomials are sent to their p-th powers. -/
theorem isFrobeniusLift_of_scaled_basis [IsHausdorff I (B ⧸ P)] (hI : I.map φ ≤ I)
    (a : κ → A) (hr : ∀ i, IsLeftRegular (Ideal.Quotient.mk (span {(p : A)}) (a i)))
    (he : ∀ i, ψ (a i • c.b i) = (a i • c.b i) ^ p) : IsFrobeniusLift p ψ := by
  have hmap : (span {(p : A)}).map (algebraMap A B) = P := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  have : IsHausdorff I (B ⧸ (span {(p : A)}).map (algebraMap A B)) := by
    rw [hmap]
    infer_instance
  refine c.isFrobeniusLift_of_basis hφ ψ ha (fun i ↦ ?_) hI
  have hri := c.isLeftRegular_mk_algebraMap (hr i)
  rw [hmap] at hri
  have hs : π (ψ (algebraMap A B (a i))) = π (algebraMap A B (a i) ^ p) := by
    rw [ha, Ideal.Quotient.eq, mem_span_singleton, ← map_pow, ← map_sub]
    simpa only [map_natCast] using map_dvd (algebraMap A B) (hφ.dvd_sub_pow (a i))
  have h := congrArg (π) (he i)
  rw [Algebra.smul_def, map_mul, map_mul, hs, mul_pow, map_mul, map_pow] at h
  rw [← mem_span_singleton, ← Ideal.Quotient.eq]
  exact (hri.pow p) h

end TauCeti.AdicBasis
