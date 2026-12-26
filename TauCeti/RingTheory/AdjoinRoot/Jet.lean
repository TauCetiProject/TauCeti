/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdjoinRoot.Basic
public import TauCeti.RingTheory.AdicCompletion.PolynomialApproximation
public import TauCeti.RingTheory.Ideal.IsAugmentation
import TauCeti.Algebra.Polynomial.AlgebraMap
import TauCeti.RingTheory.Ideal.Quotient.Defs
import TauCeti.RingTheory.Ideal.Span.Basic

/-!
# Evaluation of jets along a principal ideal

Suppose the scalars represent every class in `A/(t)`.
Evaluation at `t` maps truncated polynomials onto the finite quotients by powers of `t`.
For regular `t`, injectivity of the scalar map to `A/(t)` implies injectivity at every order.
In particular, for a regular generator of the kernel of an augmentation both properties hold.
The compatible jets then give the expansion
and completion equivalence in `TauCeti.RingTheory.PowerSeries.Expansion`.

## Main declarations

* `AdjoinRoot.evalJet` evaluates truncated polynomials at the chosen parameter.
* `AlgHom.jetEquivOfKer` identifies jets with residues modulo powers of a regular
  generator of the kernel.
* `AdjoinRoot.evalJet_injective` only requires regularity and injectivity of the scalar map
  modulo the parameter, even when no retraction exists.
-/

public section

open Polynomial

namespace AdjoinRoot

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
  {t : A}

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
  rw [evalJet, AdjoinRoot.liftAlgHom_mk, Algebra.toRingHom_ofId, ← Polynomial.aeval_def,
    ← Ideal.Quotient.mkₐ_eq_mk R, Polynomial.aeval_algHom_apply]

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

/-- Scalar representatives modulo the parameter give surjective evaluation at every order. -/
theorem evalJet_surjective
    (hs : Function.Surjective ((Ideal.Quotient.mk (Ideal.span {t})).comp (algebraMap R A)))
    (n : ℕ) : Function.Surjective (evalJet R t n) := by
  intro y
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨p, hp⟩ := exists_pow_dvd_sub_aeval_of_surjective hs x n
  refine ⟨AdjoinRoot.mk _ p, ?_⟩
  rw [evalJet_mk, eq_comm, Ideal.Quotient.mk_span_singleton_eq_iff_dvd]
  exact hp

/-- Evaluation at a regular parameter is injective at every order if the scalar map
modulo the parameter is injective. -/
theorem evalJet_injective
    (hi : Function.Injective (algebraMap R (A ⧸ Ideal.span {t})))
    (ht : IsLeftRegular t) (n : ℕ) :
    Function.Injective (evalJet R t n) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro y
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective y
  have he : Ideal.Quotient.mkₐ R (Ideal.span {t}) t = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton t))
  rw [evalJet_mk, Ideal.Quotient.eq_zero_iff_dvd,
    AlgHom.pow_dvd_aeval_iff _ hi he ht, AdjoinRoot.mk_eq_zero]
  exact id

end AdjoinRoot

namespace AlgHom

open AdjoinRoot

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
  (ε : A →ₐ[R] R) {t : A} (h : RingHom.ker (ε : A →+* R) = Ideal.span {t})

/-- If `t` is a regular generator of the kernel of `ε : A →ₐ[R] R`, evaluation identifies
the truncated polynomial algebra of order `n` with the quotient of `A` by `(t ^ n)`. -/
noncomputable def jetEquivOfKer (h : RingHom.ker (ε : A →+* R) = Ideal.span {t})
    (ht : IsLeftRegular t) (n : ℕ) :
    AdjoinRoot (Polynomial.X ^ n : R[X]) ≃ₐ[R] A ⧸ Ideal.span ({t ^ n} : Set A) :=
  AlgEquiv.ofBijective (evalJet R t n)
    ⟨evalJet_injective (by rw [← h]; exact ε.mk_ker_comp_algebraMap_bijective.injective) ht n,
      evalJet_surjective (by rw [← h]; exact ε.mk_ker_comp_algebraMap_bijective.surjective) n⟩

@[simp] theorem coe_jetEquivOfKer (ht : IsLeftRegular t) (n : ℕ) :
    ⇑(ε.jetEquivOfKer h ht n) = ⇑(evalJet R t n) := by
  exact AlgEquiv.coe_ofBijective _ _

@[simp] theorem jetEquivOfKer_symm_evalJet (ht : IsLeftRegular t) (n : ℕ)
    (x : AdjoinRoot (Polynomial.X ^ n : R[X])) :
    (ε.jetEquivOfKer h ht n).symm (evalJet R t n x) = x :=
  (ε.jetEquivOfKer h ht n).symm_apply_apply x

@[simp] theorem evalJet_jetEquivOfKer_symm (ht : IsLeftRegular t) (n : ℕ)
    (y : A ⧸ Ideal.span ({t ^ n} : Set A)) :
    evalJet R t n ((ε.jetEquivOfKer h ht n).symm y) = y :=
  (ε.jetEquivOfKer h ht n).apply_symm_apply y

@[simp] theorem jetEquivOfKer_symm_mk_aeval (ht : IsLeftRegular t) (n : ℕ) (p : R[X]) :
    (ε.jetEquivOfKer h ht n).symm (Ideal.Quotient.mk _ (Polynomial.aeval t p)) =
      AdjoinRoot.mk _ p := by
  rw [← evalJet_mk, jetEquivOfKer_symm_evalJet]

@[simp] theorem jetEquivOfKer_symm_mk_parameter (ht : IsLeftRegular t) (n : ℕ) :
    (ε.jetEquivOfKer h ht n).symm (Ideal.Quotient.mk _ t) = AdjoinRoot.root _ := by
  rw [← evalJet_root (R := R), jetEquivOfKer_symm_evalJet]

/-- The inverse jet equivalences commute with truncation to any smaller order. -/
@[simp] theorem algHomOfDvd_jetEquivOfKer_symm (ht : IsLeftRegular t) {m n : ℕ}
    (hn : n ≤ m) (y : A ⧸ Ideal.span ({t ^ m} : Set A)) :
    AdjoinRoot.algHomOfDvd R _ _ (pow_dvd_pow Polynomial.X hn)
      ((ε.jetEquivOfKer h ht m).symm y) =
        (ε.jetEquivOfKer h ht n).symm
          (Ideal.Quotient.factor
            (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow t hn)) y) := by
  rw [AlgEquiv.eq_symm_apply, coe_jetEquivOfKer, ← AdjoinRoot.factor_evalJet hn,
    evalJet_jetEquivOfKer_symm]

/-- The inverse jet equivalence recovers the polynomial class by congruence. -/
theorem jetEquivOfKer_symm_mk_eq_mk_iff (ht : IsLeftRegular t) (n : ℕ) (x : A) (p : R[X]) :
    (ε.jetEquivOfKer h ht n).symm (Ideal.Quotient.mk _ x) = AdjoinRoot.mk _ p ↔
      t ^ n ∣ x - Polynomial.aeval t p := by
  rw [AlgEquiv.symm_apply_eq, coe_jetEquivOfKer, AdjoinRoot.evalJet_mk,
    Ideal.Quotient.mk_span_singleton_eq_iff_dvd]

end AlgHom
