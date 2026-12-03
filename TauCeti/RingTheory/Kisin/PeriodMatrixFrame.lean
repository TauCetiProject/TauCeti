/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.AdicCompletion.Basic

import TauCeti.RingTheory.AdicCompletion.Pi

/-!
# Commutative-algebraic matrix toolkit for Kisin period-matrix frames

This file proves the semilinear and `p`-adic matrix lemmas underlying the frame theorem for period
matrices over a chart:
- `Matrix.not_dvd_det_of_map_eq_mul`: over a `(p)`-adically Hausdorff commutative ring `A` with an
  endomorphism `φ` reflecting `p ^ n`-divisibility, `Q.det ≠ 0` and `Q.map φ = C * (Q * B)` force
  `¬ p ∣ B.det`.
- `Matrix.exists_dvd_pow_and_mulVec_mulVec_pow_eq_zero`: given `Q * B.map i = ρ * Q.map φA` and a
  reduction `π : A →+* F` intertwining `φA` with a `q`-th-power endomorphism `frob` of `F`, any
  kernel vector `a` of `Q.map π` and `n : ℕ` yield a matrix `C` over `S` with
  `(π (i B.det) * k) * π (i C.det) ∣ (π (i B.det) * k) ^ q ^ n` and
  `Q.map π *ᵥ (C.map (π.comp i) *ᵥ a ^ q ^ n) = 0`.
- `Matrix.mul_smul_mul_map_eq_smul_map_of_mul_eq`: over commutative semirings, the factorization
  `U * Z = f E ^ h • Q.map f` transports to
  `U * (w ^ h • (F * Z.map mB)) = f E ^ h • (r ^ h • (ρ * Q.map mA)).map f` along endomorphisms
  `mA`, `mB` intertwined by `f` (`mB ∘ f = f ∘ mA`).

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/PadicHodge/Kisin/PeriodMatrixFrame.lean` (`constantCoeff_det_ne_zero`,
`exists_dvd_pow_and_mulVec_pow_eq_zero`, and `mul_smul_mul_smul_eq_smul_map_of_mul_eq`).
-/

public section

namespace Matrix

section FrobeniusDeterminant

variable {d A : Type*} [Fintype d] [DecidableEq d] [CommRing A]

/-- If `A` is `(p)`-adically Hausdorff, `φ : A →+* A` reflects divisibility by powers of `p`,
`Q.det ≠ 0`, and `Q.map φ = C * (Q * B)`, then `p` does not divide `B.det`. -/
theorem not_dvd_det_of_map_eq_mul {φ : A →+* A} {p : A} [IsHausdorff (Ideal.span {p}) A]
    {Q B C : Matrix d d A}
    (hφ : ∀ (n : ℕ) (x : A), p ^ n ∣ φ x → p ^ n ∣ x)
    (hQ : Q.det ≠ 0) (hB : Q.map φ = C * (Q * B)) :
    ¬ p ∣ B.det := by
  intro hp
  refine hQ (IsHausdorff.eq_zero_of_forall_pow_dvd p fun n ↦ ?_)
  induction n with
  | zero => simp
  | succ n ih =>
    refine hφ (n + 1) Q.det ?_
    have hdet : φ Q.det = (Q.map φ).det := φ.map_det Q
    rw [hdet, hB, det_mul, det_mul, pow_succ]
    exact (mul_dvd_mul ih hp).mul_left C.det

/-- Given `Q * B.map i = ρ * Q.map φA` and a reduction `π : A →+* F` intertwining `φA` with a
`q`-th-power endomorphism `frob` of `F`, every kernel vector `a` of `Q.map π` and `n : ℕ` yield
`C` over `S` with `(π (i B.det) * k) * π (i C.det) ∣ (π (i B.det) * k) ^ q ^ n` and
`Q.map π *ᵥ (C.map (π.comp i) *ᵥ a ^ q ^ n) = 0`. -/
theorem exists_dvd_pow_and_mulVec_mulVec_pow_eq_zero {S F : Type*} [CommRing S] [CommRing F]
    {i : S →+* A} {π : A →+* F} {φA : A →+* A} {frob : F →+* F}
    {q : ℕ} (hfrob : ∀ x : F, frob x = x ^ q) (hπ : ∀ x : A, π (φA x) = frob (π x))
    {Q ρ : Matrix d d A} {B : Matrix d d S} {a : d → F}
    (hφ : Q * B.map i = ρ * Q.map φA) (ha : Q.map π *ᵥ a = 0) (k : F) (n : ℕ) :
    ∃ C : Matrix d d S,
      π (i B.det) * k * π (i C.det) ∣ (π (i B.det) * k) ^ q ^ n ∧
      Q.map π *ᵥ (C.map (π.comp i) *ᵥ a ^ q ^ n) = 0 := by
  rcases lt_trichotomy q 1 with hq0 | rfl | hq
  · have h01 : (0 : F) = 1 := by
      simpa [Nat.lt_one_iff.mp hq0] using (map_zero frob).symm.trans (hfrob 0)
    have : Subsingleton F := subsingleton_of_zero_eq_one h01
    exact ⟨1, ⟨0, Subsingleton.elim _ _⟩, Subsingleton.elim _ _⟩
  · exact ⟨1, by simp, by simpa using ha⟩
  set R : S →+* F := π.comp i
  set K : F := R B.det * k
  have hmap_mulVec (M : Matrix d d F) (v : d → F) :
      M.map frob *ᵥ (frob ∘ v) = frob ∘ (M *ᵥ v) :=
    funext fun r ↦ (frob.map_mulVec M v r).symm
  induction n with
  | zero => exact ⟨1, by simp, by simpa [pow_one] using ha⟩
  | succ n ih =>
    obtain ⟨C, hCK, hCa⟩ := ih
    let Cq : Matrix d d S := Matrix.of fun r c ↦ C r c ^ q
    have hmap : Cq.map R = (C.map R).map frob :=
      Matrix.ext fun r c ↦ by simp [Cq, map_pow, hfrob]
    have hmul : Q.map π *ᵥ ((B * Cq).map R *ᵥ a ^ q ^ (n + 1)) = 0 := by
      have hQB : Q.map π * B.map R = ρ.map π * (Q.map π).map frob := by
        have h := congrArg (Matrix.map · π) hφ
        simp only [Matrix.map_mul, Matrix.map_map] at h
        exact h.trans (by congr 1; ext r c; exact hπ (Q r c))
      have ha_pow : a ^ q ^ (n + 1) = frob ∘ (a ^ q ^ n) :=
        funext fun r ↦ by simp [hfrob, pow_succ, pow_mul]
      calc Q.map π *ᵥ ((B * Cq).map R *ᵥ a ^ q ^ (n + 1))
          = (Q.map π * B.map R) *ᵥ ((C.map R).map frob *ᵥ (frob ∘ (a ^ q ^ n))) := by
            rw [Matrix.map_mul, hmap, ha_pow, mulVec_mulVec, ← Matrix.mul_assoc, ← mulVec_mulVec]
        _ = ρ.map π *ᵥ ((Q.map π).map frob *ᵥ (frob ∘ (C.map R *ᵥ a ^ q ^ n))) := by
            rw [hQB, hmap_mulVec, ← mulVec_mulVec]
        _ = ρ.map π *ᵥ (frob ∘ (Q.map π *ᵥ (C.map R *ᵥ a ^ q ^ n))) := by rw [hmap_mulVec]
        _ = 0 := by rw [hCa]; simp [Function.comp_def, ← Pi.zero_def]
    refine ⟨B * Cq, ?_, hmul⟩
    have hdetC : π (i Cq.det) = (R C.det) ^ q := by
      rw [← RingHom.comp_apply, R.map_det, RingHom.mapMatrix_apply, hmap,
        ← RingHom.mapMatrix_apply, ← frob.map_det, hfrob, ← RingHom.mapMatrix_apply, ← R.map_det]
    rw [det_mul, map_mul, map_mul, hdetC, pow_succ, pow_mul, ← mul_assoc]
    have h1 : K * R B.det ∣ K ^ q :=
      (mul_dvd_mul_left K (dvd_mul_right (R B.det) k)).trans (by rw [← sq]; exact pow_dvd_pow K hq)
    exact (mul_dvd_mul h1 dvd_rfl).trans (by rw [← mul_pow]; exact pow_dvd_pow_of_dvd hCK q)

end FrobeniusDeterminant

section SemilinearTransport

/-- Transport of a matrix factorization `U * Z = f E ^ h • Q.map f` along ring endomorphisms `mA`,
`mB` intertwined by `f` (`mB ∘ f = f ∘ mA`): under `ρ.map f * U.map mB = U * F` and
`w * f (mA E) = f (E * r)`, we have
`U * (w ^ h • (F * Z.map mB)) = f E ^ h • (r ^ h • (ρ * Q.map mA)).map f`. -/
theorem mul_smul_mul_map_eq_smul_map_of_mul_eq {d A B : Type*} [Fintype d]
    [CommSemiring A] [CommSemiring B] (f : A →+* B) (mA : A →+* A) (mB : B →+* B)
    (hm : ∀ a : A, mB (f a) = f (mA a)) {U Z F : Matrix d d B} {Q ρ : Matrix d d A}
    {E r : A} {w : B} {h : ℕ} (hUZ : U * Z = f E ^ h • Q.map f)
    (hU : ρ.map f * U.map mB = U * F) (hE : w * f (mA E) = f (E * r)) :
    U * (w ^ h • (F * Z.map mB)) = f E ^ h • (r ^ h • (ρ * Q.map mA)).map f := by
  have hUZm : U.map mB * Z.map mB = (f E ^ h • Q.map f).map mB := by
    rw [← Matrix.map_mul (f := mB), hUZ]
  rw [mul_smul_comm, ← Matrix.mul_assoc, ← hU, Matrix.mul_assoc, hUZm]
  ext i j
  simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.map_apply, smul_eq_mul, Finset.mul_sum,
    map_sum, map_pow, map_mul, hm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  calc w ^ h * (f (ρ i k) * (f (mA E) ^ h * f (mA (Q k j))))
      = (w * f (mA E)) ^ h * (f (ρ i k) * f (mA (Q k j))) := by rw [mul_pow]; ring
    _ = f (E * r) ^ h * (f (ρ i k) * f (mA (Q k j))) := by rw [hE]
    _ = f E ^ h * (f r ^ h * (f (ρ i k) * f (mA (Q k j)))) := by rw [map_mul, mul_pow]; ring

end SemilinearTransport

end Matrix
