/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdjoinRoot
public import TauCeti.RingTheory.Ideal.IsAugmentation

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

/-- Evaluate a truncated polynomial at the class of `t` modulo its corresponding power. -/
noncomputable def evalJet (t : A) (n : ℕ) :
    AdjoinRoot (Polynomial.X ^ n : R[X]) →ₐ[R] A ⧸ Ideal.span ({t ^ n} : Set A) :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId R _) (Ideal.Quotient.mk _ t) (by
    rw [Polynomial.eval₂_pow, Polynomial.eval₂_X, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton _))

/-- Evaluation on polynomial representatives is ordinary evaluation followed by reduction. -/
@[simp]
theorem evalJet_mk (n : ℕ) (p : R[X]) :
    evalJet t n (AdjoinRoot.mk _ p) = Ideal.Quotient.mk _ (Polynomial.aeval t p) := by
  rw [evalJet, AdjoinRoot.liftAlgHom_mk]
  -- The scalar map of Algebra.ofId is the algebra map used by polynomial evaluation.
  exact Polynomial.aeval_algHom_apply (Ideal.Quotient.mkₐ R _) t p

@[simp] theorem evalJet_root (n : ℕ) :
    evalJet (R := R) t n (AdjoinRoot.root _) = Ideal.Quotient.mk _ t := by
  simpa only [AdjoinRoot.mk_X, Polynomial.aeval_X] using evalJet_mk (t := t) n (Polynomial.X : R[X])

@[simp] theorem evalJet_of (n : ℕ) (x : R) :
    evalJet t n (AdjoinRoot.of _ x) = algebraMap R _ x :=
  (evalJet t n).commutes x

end AdjoinRoot

namespace AlgHom

open AdjoinRoot

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
  (ε : A →ₐ[R] R) {t : A} (h : RingHom.ker ε.toRingHom = Ideal.span {t})

include h in
/-- Generation of the augmentation ideal suffices for surjectivity of evaluation at every order. -/
theorem evalJet_surjective (n : ℕ) : Function.Surjective (evalJet (R := R) t n) := by
  intro y
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨p, hp⟩ := exists_pow_dvd_sub_aeval_of_ker_eq_span ε h x n
  refine ⟨AdjoinRoot.mk _ p, ?_⟩
  rw [evalJet_mk, eq_comm, Ideal.Quotient.mk_eq_mk_iff_sub_mem, Ideal.mem_span_singleton]
  exact hp

/-- Regularity of a parameter killed by the retraction gives uniqueness modulo powers of `X`. -/
theorem evalJet_injective (he : ε t = 0) (ht : IsLeftRegular t) (n : ℕ) :
    Function.Injective (evalJet (R := R) t n) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro y
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective y
  rw [evalJet_mk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton,
    ε.pow_dvd_aeval_iff he ht, AdjoinRoot.mk_eq_zero]
  exact id

/-- The order-`n` quotient at a regular generator is the truncated polynomial algebra. -/
noncomputable def jetEquivOfKer (h : RingHom.ker ε.toRingHom = Ideal.span {t})
    (ht : IsLeftRegular t) (n : ℕ) :
    AdjoinRoot (Polynomial.X ^ n : R[X]) ≃ₐ[R] A ⧸ Ideal.span ({t ^ n} : Set A) :=
  AlgEquiv.ofBijective (evalJet t n)
    ⟨ε.evalJet_injective (ε.apply_eq_zero_of_ker_eq_span h) ht n, ε.evalJet_surjective h n⟩

@[simp] theorem coe_jetEquivOfKer (ht : IsLeftRegular t) (n : ℕ) :
    ⇑(ε.jetEquivOfKer h ht n) = ⇑(evalJet (R := R) t n) := by
  exact AlgEquiv.coe_ofBijective _ _

/-- The jet equivalence evaluates polynomial representatives at the parameter. -/
@[simp]
theorem jetEquivOfKer_mk (ht : IsLeftRegular t) (n : ℕ) (p : R[X]) :
    jetEquivOfKer ε h ht n (AdjoinRoot.mk _ p) =
      Ideal.Quotient.mk _ (Polynomial.aeval t p) :=
  evalJet_mk n p

/-- The inverse jet equivalence recovers the polynomial class by congruence. -/
theorem jetEquivOfKer_symm_mk_eq_mk_iff (ht : IsLeftRegular t) (n : ℕ) (x : A) (p : R[X]) :
    (ε.jetEquivOfKer h ht n).symm (Ideal.Quotient.mk _ x) = AdjoinRoot.mk _ p ↔
      t ^ n ∣ x - Polynomial.aeval t p := by
  rw [AlgEquiv.symm_apply_eq, jetEquivOfKer_mk,
    Ideal.Quotient.mk_eq_mk_iff_sub_mem, Ideal.mem_span_singleton]

end AlgHom
