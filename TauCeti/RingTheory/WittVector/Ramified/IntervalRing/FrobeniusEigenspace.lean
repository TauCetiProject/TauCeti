/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WittVector.Ramified.IntervalRing.Map

/-!
# Eigenspaces of the Frobenius on relative period annuli

Let `B_[r,s]` be the ring of functions on the relative period annulus with exponents in `[r, s]`
(`TauCeti.RamifiedWittVector.IntervalRing`). The Frobenius `φ` maps `B_[q r, q s]` to `B_[r,s]`, so
for a function `b` on the annulus with exponents in `[r, q s]` the equation `φ(b) = a b` makes sense
on the annulus with exponents in `[r, s]`. This file defines the eigenspace of these functions `b`
for an eigenvalue `a : O`, and shows that it is preserved by restriction to smaller annuli and by
maps of coefficient algebras. For `a = π` it is determined in
`TauCeti.RingTheory.WittVector.Ramified.IntervalRing.LubinTate.Eigenspace`.

## Main definitions

* `TauCeti.RamifiedWittVector.frobeniusEigenspace`: the functions `b` with `φ(b) = a b`.

## Main results

* `TauCeti.RamifiedWittVector.intervalRingRestrict_mem_frobeniusEigenspace`,
  `TauCeti.RamifiedWittVector.intervalRingMap_mem_frobeniusEigenspace`: restriction and maps of
  coefficient algebras preserve eigenvectors.
* `TauCeti.RamifiedWittVector.norm_intervalRingRestrict_of_mem_frobeniusEigenspace`: an eigenvector
  for the eigenvalue `π` attains its norm on the inner boundary circle.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*, §II.2, where
  the global sections of `O(1)` are the functions on the relative period domain with `φ(b) = π b`.
-/

public section

namespace TauCeti.RamifiedWittVector

open IsLocalRing

variable {O : Type*} [CommRing O] [IsLocalRing O] {π : O} {A : Type*}
  [Finite (ResidueField O)] [Fact (maximalIdeal O = Ideal.span {π})]
  [Fact (π ∈ nonZeroDivisors O)] [CommRing A] [Algebra O A]
  {F : Type*} [FunLike F A ℝ] [RingSeminormClass F A ℝ] {f : F} {c r s : ℝ}
  (hpow : IsPowMul f) (hπ : algebraMap O A π = 0) (hc : c ∈ Set.Ioo 0 1)
  (hr : 0 < r) (hrs : r ≤ s)

local notation "q" => Nat.card (ResidueField O)

/-- The interval ring of an interval. -/
local notation "B[" hr ", " hs "]" => IntervalRing hpow hπ hc hr hs

/-- Multiplication by `q` preserves positive exponents. -/
local notation "q*" hr:max => mul_pos (Iff.mpr Nat.cast_pos (Nat.card_pos (α := ResidueField O))) hr

/-- Multiplication by `q` increases positive exponents. -/
local notation "≤q*" hr:max => le_mul_of_one_le_left (le_of_lt hr)
  (Iff.mpr Nat.one_le_cast (Nat.card_pos (α := ResidueField O)))

/-- Multiplication by `q` preserves inequalities of exponents. -/
local notation "mono" hrs:max =>
  mul_le_mul_of_nonneg_left hrs (Nat.cast_nonneg (Nat.card (ResidueField O)))

/-- **The eigenspace of the Frobenius** `φ` on the functions on the annulus with exponents in
`[r, q s]`, for an eigenvalue `a : O`: the functions `b` with `φ(b) = a b` on the annulus with
exponents in `[r, s]`, where `φ(b)` is the image of the restriction of `b` to `[q r, q s]`. -/
noncomputable def frobeniusEigenspace (a : O) : Submodule O B[hr, q*(hr.trans_le hrs)] :=
  LinearMap.eqLocus
    ((intervalRingFrobenius hpow hπ hc hr (hr.trans_le hrs)).toLinearMap ∘ₗ
      ((intervalRingRestrict hpow hπ hc hr (q*(hr.trans_le hrs)) (≤q*hr) (mono hrs)
        le_rfl).restrictScalars O).toLinearMap)
    (a • ((intervalRingRestrict hpow hπ hc hr (q*(hr.trans_le hrs)) le_rfl hrs
      (≤q*(hr.trans_le hrs))).restrictScalars O).toLinearMap)

variable {hpow hπ hc hr hrs}

/-- The defining property of the eigenspace: `φ(b) = a b` on the annulus with exponents in
`[r, s]`. -/
theorem mem_frobeniusEigenspace {a : O} {b : B[hr, q*(hr.trans_le hrs)]} :
    b ∈ frobeniusEigenspace hpow hπ hc hr hrs a ↔
      intervalRingFrobenius hpow hπ hc hr (hr.trans_le hrs)
          (intervalRingRestrict hpow hπ hc hr _ (≤q*hr) (mono hrs) le_rfl b) =
        algebraMap O _ a *
          intervalRingRestrict hpow hπ hc hr _ le_rfl hrs (≤q*(hr.trans_le hrs)) b := by
  rw [← Algebra.smul_def]
  exact LinearMap.mem_eqLocus

/-- Restriction to a smaller annulus maps eigenvectors of the Frobenius to eigenvectors. -/
theorem intervalRingRestrict_mem_frobeniusEigenspace {a : O} {b : B[hr, q*(hr.trans_le hrs)]}
    (hb : b ∈ frobeniusEigenspace hpow hπ hc hr hrs a) {r' s' : ℝ} (h₁ : r ≤ r') (h₁₂ : r' ≤ s')
    (h₂ : s' ≤ s) :
    intervalRingRestrict hpow hπ hc hr _ h₁
        (h₁₂.trans (≤q*((hr.trans_le h₁).trans_le h₁₂))) (mono h₂) b ∈
      frobeniusEigenspace hpow hπ hc (hr.trans_le h₁) h₁₂ a := by
  have h := congrArg (intervalRingRestrict hpow hπ hc hr (hr.trans_le hrs) h₁ h₁₂ h₂)
    (mem_frobeniusEigenspace.1 hb)
  rw [intervalRingRestrict_intervalRingFrobenius, map_mul, AlgHom.map_algebraMap] at h
  rw [mem_frobeniusEigenspace]
  simpa only [intervalRingRestrict_intervalRingRestrict] using h

/-- A map of coefficient algebras maps eigenvectors of the Frobenius to eigenvectors. -/
theorem intervalRingMap_mem_frobeniusEigenspace {a : O} {b : B[hr, q*(hr.trans_le hrs)]}
    (hb : b ∈ frobeniusEigenspace hpow hπ hc hr hrs a) {A' : Type*} [CommRing A'] [Algebra O A']
    {F' : Type*} [FunLike F' A' ℝ] [RingSeminormClass F' A' ℝ] {f' : F'} {hpow' : IsPowMul f'}
    {hπ' : algebraMap O A' π = 0} {g : A →ₐ[O] A'} (hg : ∀ a, f' (g a) ≤ f a) :
    intervalRingMap hpow hπ hc hr _ hpow' hπ' g hg b ∈
      frobeniusEigenspace hpow' hπ' hc hr hrs a := by
  have h := congrArg (intervalRingMap hpow hπ hc hr (hr.trans_le hrs) hpow' hπ' g hg)
    (mem_frobeniusEigenspace.1 hb)
  rw [mem_frobeniusEigenspace, ← intervalRingMap_intervalRingRestrict,
    ← intervalRingMap_intervalRingRestrict, ← intervalRingMap_intervalRingFrobenius, h, map_mul,
    AlgHom.commutes]

/-- **An eigenvector of the Frobenius for the eigenvalue `π` attains its norm on the inner boundary
circle.** -/
theorem norm_intervalRingRestrict_of_mem_frobeniusEigenspace {b : B[hr, q*(hr.trans_le hrs)]}
    (hb : b ∈ frobeniusEigenspace hpow hπ hc hr hrs π) :
    ‖intervalRingRestrict hpow hπ hc hr _ le_rfl le_rfl
      (hrs.trans (≤q*(hr.trans_le hrs))) b‖ = ‖b‖ := by
  refine (norm_intervalRingRestrict_le ..).antisymm ?_
  by_contra! hlt
  -- The norm on the outer circle is at most `c * ‖b‖`.
  have h := congrArg norm (mem_frobeniusEigenspace.1 hb)
  rw [norm_intervalRingFrobenius, norm_algebraMap_self_mul_intervalRing] at h
  have houter := norm_intervalRingRestrict_le (hpow := hpow) (hπ := hπ) (hc := hc)
    (mono hrs) le_rfl le_rfl (intervalRingRestrict hpow hπ hc hr _ (≤q*hr) (mono hrs) le_rfl b)
  rw [intervalRingRestrict_intervalRingRestrict, h] at houter
  have hb0 : 0 < ‖b‖ := (norm_nonneg _).trans_lt hlt
  have hrqs := hrs.trans (≤q*(hr.trans_le hrs))
  refine (norm_eq_max_norm_intervalRingRestrict le_rfl hrqs hrqs le_rfl b).not_gt
    (max_lt hlt (houter.trans_lt ?_))
  exact (mul_le_mul_of_nonneg_left (norm_intervalRingRestrict_le ..) hc.1.le).trans_lt
    (mul_lt_of_lt_one_left hb0 hc.2)

end TauCeti.RamifiedWittVector
