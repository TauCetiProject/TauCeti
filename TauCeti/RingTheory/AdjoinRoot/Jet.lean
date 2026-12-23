/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdjoinRoot

/-!
# Jets of a split algebra with principal augmentation ideal

Evaluation identifies truncated polynomials with the finite quotients when the parameter
is regular. Surjectivity alone holds without regularity.
-/

public section

open Polynomial

namespace AdjoinRoot

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
  (ε : A →ₐ[R] R) {t : A} (h : RingHom.ker ε.toRingHom = Ideal.span {t})

include h in
/-- Every element has polynomial approximations in a generator of the kernel to all orders. -/
theorem exists_pow_dvd_sub_aeval_of_ker_eq_span (x : A) (n : ℕ) :
    ∃ p : R[X], t ^ n ∣ x - Polynomial.aeval t p := by
  induction n generalizing x with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨y, hy⟩ : t ∣ x - algebraMap R A (ε x) := by
      rw [← Ideal.mem_span_singleton, ← h, RingHom.mem_ker]
      simp
    obtain ⟨p, hp⟩ := ih y
    refine ⟨Polynomial.C (ε x) + Polynomial.X * p, ?_⟩
    rw [map_add, Polynomial.aeval_C, map_mul, Polynomial.aeval_X, ← sub_sub, hy,
      ← mul_sub, pow_succ']
    exact mul_dvd_mul_left t hp

include h in
/-- Evaluation at a regular generator reflects divisibility by powers of the variable. -/
theorem pow_dvd_aeval_iff_of_ker_eq_span (ht : IsLeftRegular t) (p : R[X]) (n : ℕ) :
    t ^ n ∣ Polynomial.aeval t p ↔ Polynomial.X ^ n ∣ p := by
  refine ⟨?_, fun hd ↦ by simpa using map_dvd (Polynomial.aeval t) hd⟩
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ']
    intro hd
    have hz : ε (Polynomial.aeval t p) = 0 := by
      apply (RingHom.mem_ker (f := ε.toRingHom)).mp
      rw [h, Ideal.mem_span_singleton]
      exact dvd_of_mul_right_dvd hd
    have he : ε t = 0 := by
      apply (RingHom.mem_ker (f := ε.toRingHom)).mp
      rw [h, Ideal.mem_span_singleton]
    rw [← Polynomial.aeval_algHom_apply ε, he, Polynomial.aeval_def, Polynomial.eval₂_at_zero] at hz
    obtain ⟨q, rfl⟩ := Polynomial.X_dvd_iff.mpr hz
    rw [map_mul, Polynomial.aeval_X] at hd
    exact mul_dvd_mul_left _ (ih _ (ht.dvd_cancel_left.mp hd))

/-- Evaluate a truncated polynomial at the class of `t` modulo its corresponding power. -/
noncomputable def evalJet (t : A) (n : ℕ) :
    AdjoinRoot (Polynomial.X ^ n : R[X]) →ₐ[R] A ⧸ Ideal.span ({t ^ n} : Set A) :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId R _) (Ideal.Quotient.mk _ t) (by
    rw [Polynomial.eval₂_pow, Polynomial.eval₂_X, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton _))

/-- Evaluation on polynomial representatives is ordinary evaluation followed by reduction. -/
theorem evalJet_mk (n : ℕ) (p : R[X]) :
    evalJet t n (AdjoinRoot.mk _ p) = Ideal.Quotient.mk _ (Polynomial.aeval t p) := by
  rw [evalJet, AdjoinRoot.liftAlgHom_mk]
  exact Polynomial.aeval_algHom_apply (Ideal.Quotient.mkₐ R _) t p

include h in
/-- Generation of the augmentation ideal suffices for surjectivity of evaluation at every order. -/
theorem evalJet_surjective (n : ℕ) : Function.Surjective (evalJet (R := R) t n) := by
  intro y
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨p, hp⟩ := exists_pow_dvd_sub_aeval_of_ker_eq_span ε h x n
  refine ⟨AdjoinRoot.mk _ p, ?_⟩
  rw [evalJet_mk, eq_comm, Ideal.Quotient.mk_eq_mk_iff_sub_mem, Ideal.mem_span_singleton]
  exact hp

include h in
/-- Regularity of the generator gives uniqueness modulo the corresponding power of `X`. -/
theorem evalJet_injective (ht : IsLeftRegular t) (n : ℕ) :
    Function.Injective (evalJet (R := R) t n) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro y
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective y
  rw [evalJet_mk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton,
    pow_dvd_aeval_iff_of_ker_eq_span ε h ht, AdjoinRoot.mk_eq_zero]
  exact id

/-- The order-`n` quotient at a regular generator is the truncated polynomial algebra. -/
noncomputable def jetEquivOfKer (h : RingHom.ker ε.toRingHom = Ideal.span {t})
    (ht : IsLeftRegular t) (n : ℕ) :
    AdjoinRoot (Polynomial.X ^ n : R[X]) ≃ₐ[R] A ⧸ Ideal.span ({t ^ n} : Set A) :=
  AlgEquiv.ofBijective (evalJet t n) ⟨evalJet_injective ε h ht n, evalJet_surjective ε h n⟩

/-- The jet equivalence evaluates polynomial representatives at the parameter. -/
@[simp]
theorem jetEquivOfKer_mk (ht : IsLeftRegular t) (n : ℕ) (p : R[X]) :
    jetEquivOfKer ε h ht n (AdjoinRoot.mk _ p) =
      Ideal.Quotient.mk _ (Polynomial.aeval t p) :=
  evalJet_mk n p

end AdjoinRoot
