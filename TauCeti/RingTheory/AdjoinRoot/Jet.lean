/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdjoinRoot.Basic
import TauCeti.RingTheory.Ideal.Quotient.Defs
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
  (ε : A →ₐ[R] R) {t : A} (h : RingHom.ker (ε : A →+* R) = Ideal.span {t})

variable (R) in
/-- Evaluate a truncated polynomial at the class of `t` modulo its corresponding power. -/
noncomputable def evalJet (t : A) (n : ℕ) :
    AdjoinRoot (Polynomial.X ^ n : R[X]) →ₐ[R] A ⧸ Ideal.span ({t ^ n} : Set A) :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId R _) (Ideal.Quotient.mk _ t) (by
    rw [Polynomial.eval₂_pow, Polynomial.eval₂_X, ← map_pow, Ideal.Quotient.mk_singleton_self])

/-- Evaluation on polynomial representatives is ordinary evaluation followed by reduction. -/
@[simp]
theorem evalJet_mk (n : ℕ) (p : R[X]) :
    evalJet R t n (AdjoinRoot.mk _ p) = Ideal.Quotient.mk _ (Polynomial.aeval t p) := by
  rw [evalJet, AdjoinRoot.liftAlgHom_mk]
  -- The scalar map of Algebra.ofId is the algebra map used by polynomial evaluation.
  exact Polynomial.aeval_algHom_apply (Ideal.Quotient.mkₐ R _) t p

@[simp] theorem evalJet_root (n : ℕ) :
    evalJet R t n (AdjoinRoot.root _) = Ideal.Quotient.mk _ t := by
  simpa only [AdjoinRoot.mk_X, Polynomial.aeval_X] using evalJet_mk (t := t) n (Polynomial.X : R[X])

@[simp] theorem evalJet_of (n : ℕ) (x : R) :
    evalJet R t n (AdjoinRoot.of _ x) = algebraMap R _ x := by
  rw [← AdjoinRoot.algebraMap_eq, AlgHom.commutes]

/-- Evaluation commutes with truncating to any smaller jet length. -/
@[simp]
theorem factor_evalJet {m n : ℕ} (hm : n ≤ m)
    (x : AdjoinRoot (Polynomial.X ^ m : R[X])) :
    Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow t hm))
      (evalJet R t m x) =
    evalJet R t n (AdjoinRoot.algHomOfDvd R _ _ (pow_dvd_pow Polynomial.X hm) x) := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
  rw [evalJet_mk, Ideal.Quotient.factor_mk, AdjoinRoot.algHomOfDvd_mk, evalJet_mk]

end AdjoinRoot

namespace AlgHom

open AdjoinRoot

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
  (ε : A →ₐ[R] R) {t : A} (h : RingHom.ker (ε : A →+* R) = Ideal.span {t})

include h in
/-- Generation of the augmentation ideal suffices for surjectivity of evaluation at every order. -/
theorem evalJet_surjective (n : ℕ) : Function.Surjective (evalJet R t n) := by
  intro y
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨p, hp⟩ := exists_pow_dvd_sub_aeval_of_ker_eq_span ε h x n
  refine ⟨AdjoinRoot.mk _ p, ?_⟩
  rw [evalJet_mk, eq_comm, Ideal.Quotient.mk_span_singleton_eq_iff_dvd]
  exact hp

/-- Regularity of a parameter killed by the retraction gives uniqueness modulo powers of `X`. -/
theorem evalJet_injective (he : ε t = 0) (ht : IsLeftRegular t) (n : ℕ) :
    Function.Injective (evalJet R t n) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro y
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective y
  rw [evalJet_mk, Ideal.Quotient.eq_zero_iff_dvd,
    ε.pow_dvd_aeval_iff he ht, AdjoinRoot.mk_eq_zero]
  exact id

/-- The order-`n` quotient at a regular generator is the truncated polynomial algebra. -/
noncomputable def jetEquivOfKer (h : RingHom.ker (ε : A →+* R) = Ideal.span {t})
    (ht : IsLeftRegular t) (n : ℕ) :
    AdjoinRoot (Polynomial.X ^ n : R[X]) ≃ₐ[R] A ⧸ Ideal.span ({t ^ n} : Set A) :=
  AlgEquiv.ofBijective (evalJet R t n)
    ⟨ε.evalJet_injective ((ε.dvd_iff_of_ker_eq_span h t).mp dvd_rfl) ht n,
      ε.evalJet_surjective h n⟩

@[simp] theorem coe_jetEquivOfKer (ht : IsLeftRegular t) (n : ℕ) :
    ⇑(ε.jetEquivOfKer h ht n) = ⇑(evalJet R t n) := by
  exact AlgEquiv.coe_ofBijective _ _

/-- The inverse jet equivalence recovers the polynomial class by congruence. -/
theorem jetEquivOfKer_symm_mk_eq_mk_iff (ht : IsLeftRegular t) (n : ℕ) (x : A) (p : R[X]) :
    (ε.jetEquivOfKer h ht n).symm (Ideal.Quotient.mk _ x) = AdjoinRoot.mk _ p ↔
      t ^ n ∣ x - Polynomial.aeval t p := by
  rw [AlgEquiv.symm_apply_eq, coe_jetEquivOfKer, AdjoinRoot.evalJet_mk,
    Ideal.Quotient.mk_span_singleton_eq_iff_dvd]

end AlgHom
