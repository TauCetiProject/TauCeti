/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.RingTheory.Ideal.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.LinearCombination

/-!
# Denominator-Clearing Power-Series Truncation and Matrix Congruence Spans

Given an S-algebra homomorphism ev : S⟦X⟧ →ₐ[S] B with
lgebraMap S B z = algebraMap S B q * ev X, repeated truncation writes q ^ D * ev G as an
element of S plus z ^ D * ev G' (TauCeti.PowerSeries.exists_pow_mul_eval_eq_add_pow_mul).
This yields fixed-point stability under S-linear endomorphisms fixing 1 and natural-congruent
spanning for invertible matrices approximated modulo an ideal by elements of S.

## Main definitions

* TauCeti.PowerSeries.natCongruentSet, TauCeti.PowerSeries.mem_natCongruentSet: vectors
  y : d → S with M *ᵥ y congruent modulo an ideal I of B to a vector in ℕ ^ d.

## Main results

* TauCeti.PowerSeries.exists_pow_mul_eval_eq_add_pow_mul: denominator-clearing truncation of
  ev G at lgebraMap S B z = algebraMap S B q * ev X.
* TauCeti.PowerSeries.map_eval_eq_of_isUnit_of_forall_pow_dvd: every S-linear endomorphism of
  B fixing 1 fixes ev G when q is a unit in B and B is z-adically separated.
* TauCeti.PowerSeries.sq_nsmul_mem_span_natCongruentSet: c ^ 2 • x lies in the S-span of
  
atCongruentSet S (V.val.map ev) I when c • ev of V and V⁻¹ are approximated in S.
* TauCeti.PowerSeries.pow_nsmul_mem_span_natCongruentSet_of_eval: specialization to
  V : (Matrix d d S⟦X⟧)ˣ at z = q * ev X, placing q ^ (2 * D) • x in the span.

## References

* M. Kisin, *Crystalline representations and F-crystals*, Progr. Math. 253 (2006), on Dwork-style
  Frobenius radius factorizations.
* Adapted from New.Lift.Chart.exists_p_pow_mul_ev_eq_add_z_pow_mul,
  New.Lift.Chart.extendedCoord_oneIndex_ev, New.Lift.Chart.natCongruentSet, and
  New.Lift.Chart.pow_smul_mem_span_of_unit of grh-lean (https://github.com/lsernau/grh-lean,
  src/Lib/PadicHodge/RadiusLemma.lean, Apache 2.0, Copyright 2026 Anthropic, PBC), generalized
  to arbitrary commutative rings, S-algebras, ideals, and power-series evaluations.
-/

public section

open Matrix PowerSeries

namespace TauCeti.PowerSeries

/-- Repeated denominator-clearing truncation of ev : S⟦X⟧ →ₐ[S] B when
lgebraMap S B z = algebraMap S B q * ev X: at order D, q ^ D * ev G equals an element of
S plus z ^ D * ev G'. -/
theorem exists_pow_mul_eval_eq_add_pow_mul {S B : Type*} [CommSemiring S] [CommSemiring B]
    [Algebra S B] {ev : S⟦X⟧ →ₐ[S] B} {q z : S} (hX : algebraMap S B z = algebraMap S B q * ev X)
    (D : ℕ) (G : S⟦X⟧) :
    ∃ (s : S) (G' : S⟦X⟧),
      algebraMap S B q ^ D * ev G = algebraMap S B s + algebraMap S B z ^ D * ev G' := by
  induction D with
  | zero => exact ⟨0, G, by simp⟩
  | succ D ih =>
    obtain ⟨s, G', hs⟩ := ih
    refine ⟨q * (s + constantCoeff G' * z ^ D), PowerSeries.mk fun i ↦ coeff (i + 1) G', ?_⟩
    have hsplit : ev G' = ev X * ev (PowerSeries.mk fun i ↦ coeff (i + 1) G') +
        algebraMap S B (constantCoeff G') := by
      simpa [map_add, map_mul, PowerSeries.C_eq_algebraMap] using
        congrArg ev G'.eq_X_mul_shift_add_const
    rw [pow_succ', mul_assoc, hs]
    simp only [hsplit, map_mul, map_add, map_pow, pow_succ', hX]
    ring

/-- If ev : S⟦X⟧ →ₐ[S] B satisfies lgebraMap S B z = algebraMap S B q * ev X, where
lgebraMap S B q is a unit in B and B is z-adically separated, then every S-linear
endomorphism π : B →ₗ[S] B with π 1 = 1 fixes ev G for all G : S⟦X⟧. -/
theorem map_eval_eq_of_isUnit_of_forall_pow_dvd {S B : Type*} [CommSemiring S] [CommRing B]
    [Algebra S B] {ev : S⟦X⟧ →ₐ[S] B} {q z : S} (hX : algebraMap S B z = algebraMap S B q * ev X)
    (hq : IsUnit (algebraMap S B q))
    (hsep : ∀ b : B, (∀ n : ℕ, algebraMap S B z ^ n ∣ b) → b = 0)
    (π : B →ₗ[S] B) (hπ1 : π 1 = 1) (G : S⟦X⟧) :
    π (ev G) = ev G := by
  refine sub_eq_zero.mp (hsep _ fun n ↦ ?_)
  obtain ⟨s, G', hs⟩ := exists_pow_mul_eval_eq_add_pow_mul hX n G
  have hπ_alg (a : S) : π (algebraMap S B a) = algebraMap S B a := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, hπ1]
  have hπ_mul (a : S) (b : B) : π (algebraMap S B a * b) = algebraMap S B a * π b := by
    rw [← Algebra.smul_def, map_smul, Algebra.smul_def]
  have hdiff : algebraMap S B q ^ n * (π (ev G) - ev G) =
      algebraMap S B z ^ n * (π (ev G') - ev G') := by
    rw [mul_sub, ← map_pow, ← hπ_mul, map_pow, hs, map_add, hπ_alg, ← map_pow, hπ_mul, map_pow]
    ring
  rw [← (hq.pow n).dvd_mul_left, hdiff]
  exact dvd_mul_right _ _

/-- Vectors y : d → S for which M *ᵥ (algebraMap S B ∘ y) is congruent modulo I : Ideal B to
a vector with entries in ℕ. -/
def natCongruentSet (S : Type*) {B : Type*} [CommSemiring S] [CommRing B] [Algebra S B]
    {d : Type*} [Fintype d] (M : Matrix d d B) (I : Ideal B) : Set (d → S) :=
  {y : d → S | ∃ r : d → ℕ, ∀ i : d, (M *ᵥ (algebraMap S B ∘ y)) i - (r i : B) ∈ I}

@[simp]
theorem mem_natCongruentSet {S B : Type*} [CommSemiring S] [CommRing B] [Algebra S B]
    {d : Type*} [Fintype d] {M : Matrix d d B} {I : Ideal B} {y : d → S} :
    y ∈ natCongruentSet S M I ↔
      ∃ r : d → ℕ, ∀ i : d, (M *ᵥ (algebraMap S B ∘ y)) i - (r i : B) ∈ I :=
  Iff.rfl

/-- If ev : R →ₐ[S] B, I : Ideal B, and V : (Matrix d d R)ˣ satisfy that every entry of
c • ev V and c • ev V⁻¹ is congruent modulo I to an element of S, then c ^ 2 • x lies in
Submodule.span S (natCongruentSet S (V.val.map ev) I) for every x : d → S. -/
theorem sq_nsmul_mem_span_natCongruentSet {S R B : Type*} [CommRing S] [Semiring R] [CommRing B]
    [Algebra S R] [Algebra S B] {d : Type*} [Fintype d] [DecidableEq d]
    (ev : R →ₐ[S] B) (I : Ideal B) (V : (Matrix d d R)ˣ) {c : ℕ}
    (hV : ∀ i j : d, ∃ s : S, algebraMap S B s - c • ev (V.val i j) ∈ I)
    (hVinv : ∀ i j : d, ∃ s : S, algebraMap S B s - c • ev (V⁻¹.val i j) ∈ I)
    (x : d → S) :
    c ^ 2 • x ∈ Submodule.span S (natCongruentSet S (V.val.map ev) I) := by
  choose sV hsV using hV
  choose sVinv hsVinv using hVinv
  refine Submodule.mem_span.mpr fun L hL ↦ ?_
  let q : B →+* B ⧸ I := Ideal.Quotient.mk I
  let f : Matrix d d R →+* Matrix d d (B ⧸ I) := (q.comp ev.toRingHom).mapMatrix (m := d)
  let g : Matrix d d S →+* Matrix d d (B ⧸ I) := (q.comp (algebraMap S B)).mapMatrix (m := d)
  have hmem_of_scalar (M : Matrix d d S) (r : ℕ) (hr : f V.val * g M = (r : Matrix d d (B ⧸ I)))
      (y : d → S) : M *ᵥ y ∈ L := by
    have hcols : Set.range M.col ⊆ (L : Set (d → S)) := by
      refine Set.range_subset_iff.mpr fun k ↦ hL ⟨col (r : Matrix d d ℕ) k, fun i ↦ ?_⟩
      rw [← Ideal.Quotient.eq]
      simpa [f, g, q, Matrix.mul_apply, mulVec, dotProduct, Matrix.natCast_apply, apply_ite]
        using congrFun₂ hr i k
    exact (Matrix.range_mulVecLin M).trans_le (L.span_le.mpr hcols) ⟨y, rfl⟩
  let M : Matrix d d S := Matrix.of sVinv
  let M' : Matrix d d S := Matrix.of sV
  have hgM : g M = c • f V⁻¹.val :=
    Matrix.ext fun i j ↦ by simpa [M, g, f, q] using Ideal.Quotient.eq.mpr (hsVinv i j)
  have hgM' : g M' = c • f V.val :=
    Matrix.ext fun i j ↦ by simpa [M', g, f, q] using Ideal.Quotient.eq.mpr (hsV i j)
  have hM : f V.val * g M = (c : Matrix d d (B ⧸ I)) := by
    simp [hgM, ← f.map_mul, -nsmul_eq_mul, ← nsmul_one]
  have hMM' : f V.val * g (c ^ 2 • (1 : Matrix d d S) - M * M') = (0 : ℕ) := by
    simp [hgM, hgM', ← f.map_mul, -nsmul_eq_mul, ← nsmul_one, smul_smul, ← sq]
  have hsplit : c ^ 2 • x = (c ^ 2 • (1 : Matrix d d S) - M * M') *ᵥ x + M *ᵥ (M' *ᵥ x) := by
    rw [sub_mulVec, smul_mulVec, one_mulVec, mulVec_mulVec, sub_add_cancel]
  rw [hsplit]
  exact add_mem (hmem_of_scalar _ 0 hMM' x) (hmem_of_scalar M c hM (M' *ᵥ x))

/-- Specialization of sq_nsmul_mem_span_natCongruentSet to V : (Matrix d d S⟦X⟧)ˣ evaluated
along ev : S⟦X⟧ →ₐ[S] B with lgebraMap S B z = (q : B) * ev X: if every D-th tail
z ^ D * ev G is congruent modulo I to an element of S, then q ^ (2 * D) • x lies in
Submodule.span S (natCongruentSet S (V.val.map ev) I). -/
theorem pow_nsmul_mem_span_natCongruentSet_of_eval {S B : Type*} [CommRing S] [CommRing B]
    [Algebra S B] {d : Type*} [Fintype d] [DecidableEq d]
    (ev : S⟦X⟧ →ₐ[S] B) (I : Ideal B) {z : S} {q D : ℕ}
    (hX : algebraMap S B z = (q : B) * ev X) (V : (Matrix d d S⟦X⟧)ˣ)
    (htail : ∀ G : S⟦X⟧, ∃ a : S, algebraMap S B a - algebraMap S B z ^ D * ev G ∈ I)
    (x : d → S) :
    q ^ (2 * D) • x ∈ Submodule.span S (natCongruentSet S (V.val.map ev) I) := by
  have happrox (G : S⟦X⟧) : ∃ s : S, algebraMap S B s - (q ^ D) • ev G ∈ I := by
    have hX' : algebraMap S B z = algebraMap S B (q : S) * ev X := by simpa using hX
    obtain ⟨s, G', hs⟩ := exists_pow_mul_eval_eq_add_pow_mul hX' D G
    obtain ⟨a, ha⟩ := htail G'
    refine ⟨s + a, ?_⟩
    have hs' : (q : B) ^ D * ev G = algebraMap S B s + algebraMap S B z ^ D * ev G' := by
      simpa using hs
    have heq : algebraMap S B (s + a) - (q ^ D) • ev G =
        algebraMap S B a - algebraMap S B z ^ D * ev G' := by
      rw [map_add, nsmul_eq_mul, Nat.cast_pow]; linear_combination -hs'
    rwa [heq]
  have hsq : q ^ (2 * D) = (q ^ D) ^ 2 := by rw [← pow_mul, mul_comm]
  rw [hsq]
  exact sq_nsmul_mem_span_natCongruentSet ev I V (fun i j ↦ happrox _) (fun i j ↦ happrox _) x

end TauCeti.PowerSeries
