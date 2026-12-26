/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdjoinRoot.Basic
public import TauCeti.RingTheory.AdicCompletion.RingHom
import TauCeti.RingTheory.Ideal.Quotient.Defs
import TauCeti.RingTheory.Ideal.Span.Basic
public import TauCeti.RingTheory.Ideal.IsAugmentation

public import Mathlib.Algebra.Polynomial.Eval.Algebra
import TauCeti.RingTheory.AdicCompletion.Surjective
import TauCeti.RingTheory.Ideal.Quotient.Operations
import TauCeti.Algebra.Divisibility.Hom

/-!
# Jets of a split algebra with principal augmentation ideal

Suppose the scalars represent every class in `A/(t)`.
Evaluation at `t` maps truncated polynomials onto the finite quotients by powers of `t`.
If `t` is regular and generates the kernel of an augmentation, these maps are bijective.
The compatible jets then give the expansion
and completion equivalence in `TauCeti.RingTheory.PowerSeries.Expansion`.

## Main declarations

* `AdjoinRoot.evalJet` evaluates truncated polynomials at the chosen parameter.
* `AlgHom.jetEquivOfKer` identifies jets with residues modulo powers of a regular
  generator of the kernel.
* `RingHom.ext_of_surjective_mk_comp` determines maps to separated adic rings by their values
  on the constants and `t` when scalars represent every class modulo `t` and the image of `t`
  belongs to the defining ideal.
* `Polynomial.exists_pow_dvd_sub_aeval_of_surjective` approximates any element by a polynomial
  in `t` to arbitrary order when scalars represent every class modulo `t`.
* `AlgHom.pow_dvd_aeval_iff` shows that evaluation at a regular parameter in the kernel
  reflects divisibility by powers of `X`.
-/

public section

open Polynomial

section
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {t : A}
  (hs : Function.Surjective ((Ideal.Quotient.mk (Ideal.span {t})).comp (algebraMap R A)))

include hs in
/-- Every element has polynomial approximations in the parameter to all orders. -/
theorem Polynomial.exists_pow_dvd_sub_aeval_of_surjective (x : A) (n : ℕ) :
    ∃ p : R[X], t ^ n ∣ x - Polynomial.aeval t p := by
  have hpoly : Function.Surjective ((Ideal.Quotient.mk (Ideal.span {t})).comp
      (Polynomial.aeval (R := R) t : R[X] →+* A)) := by
    intro z
    obtain ⟨r, hr⟩ := hs z
    refine ⟨Polynomial.C r, ?_⟩
    simpa only [RingHom.coe_comp, Function.comp_apply, AlgHom.coe_toRingHom,
      Polynomial.aeval_C] using hr
  have hmap : (Ideal.span {Polynomial.X}).map (Polynomial.aeval (R := R) t : R[X] →+* A) =
      Ideal.span {t} := by
    rw [Ideal.map_span, Set.image_singleton, AlgHom.coe_toRingHom,
      Polynomial.aeval_X]
  have hn := Ideal.mk_map_pow_comp_surjective (f := (Polynomial.aeval (R := R) t : R[X] →+* A))
    (J := Ideal.span {Polynomial.X}) (by rw [hmap]; exact hpoly) n
  rw [hmap, Ideal.span_singleton_pow, RingHom.coe_comp,
    AlgHom.coe_toRingHom] at hn
  obtain ⟨p, hp⟩ := Ideal.exists_sub_mem_of_surjective_quotient_mk_comp
    (J := Ideal.span {t ^ n}) (f := Polynomial.aeval t) hn x
  exact ⟨p, Ideal.mem_span_singleton.mp hp⟩

include hs in
/-- Suppose the scalars represent every class modulo `t`. Two maps to a separated adic
ring coincide if they agree on constants and on `t`, and the common image of `t` belongs
to the defining ideal. -/
theorem RingHom.ext_of_surjective_mk_comp {T : Type*} [CommRing T] {J : Ideal T}
    [IsHausdorff J T] {f g : A →+* T}
    (hc : f.comp (algebraMap R A) = g.comp (algebraMap R A))
    (he : f t = g t) (hd : g t ∈ J) : f = g := by
  refine IsHausdorff.ringHom_ext_of_forall_exists_sub_mem_pow
    (ι := (Polynomial.aeval (R := R) t : R[X] →+* A)) (I := Ideal.span {t})
    (J := J) ?_ ?_ ?_ ?_
  · intro n x
    rw [Ideal.span_singleton_pow]
    simpa only [Ideal.mem_span_singleton, AlgHom.coe_toRingHom] using
      exists_pow_dvd_sub_aeval_of_surjective hs x n
  · rwa [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, he]
  · rwa [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]
  · apply Polynomial.ringHom_ext
    · intro r
      simpa only [RingHom.comp_apply, AlgHom.coe_toRingHom, Polynomial.aeval_C] using
        DFunLike.congr_fun hc r
    · simpa only [RingHom.comp_apply, AlgHom.coe_toRingHom, Polynomial.aeval_X] using he

end

namespace AlgHom

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
  (ε : A →ₐ[R] R) {t : A} (h : RingHom.ker (ε : A →+* R) = Ideal.span {t})

/-- Evaluation at a regular element in the kernel reflects divisibility by powers of `X`. -/
theorem pow_dvd_aeval_iff (he : ε t = 0) (ht : IsLeftRegular t) (p : R[X]) (n : ℕ) :
    t ^ n ∣ Polynomial.aeval t p ↔ Polynomial.X ^ n ∣ p := by
  refine ⟨?_, fun hd ↦ by simpa using map_dvd (Polynomial.aeval t) hd⟩
  have hreg : IsRegular (Polynomial.aeval (R := R) t Polynomial.X) := by
    rw [Polynomial.aeval_X]
    exact (Commute.isRegular_iff (Commute.all _)).mpr ht
  intro hd
  refine TauCeti.pow_dvd_of_map_pow_dvd (Polynomial.aeval t) hreg ?_ (by simpa using hd)
  intro q hq
  rw [Polynomial.aeval_X] at hq
  obtain ⟨y, hy⟩ := hq
  have hz : ε (Polynomial.aeval t q) = 0 := by rw [hy, map_mul, he, zero_mul]
  rw [← Polynomial.aeval_algHom_apply ε, he, ← Polynomial.coeff_zero_eq_aeval_zero] at hz
  exact Polynomial.X_dvd_iff.mpr hz

end AlgHom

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

end AdjoinRoot

namespace AlgHom

open AdjoinRoot

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
  (ε : A →ₐ[R] R) {t : A} (h : RingHom.ker (ε : A →+* R) = Ideal.span {t})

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
    ⟨ε.evalJet_injective (((ε : A →+* R).dvd_iff_of_ker_eq_span h t).mp dvd_rfl) ht n,
      evalJet_surjective (by rw [← h]; exact ε.mk_ker_comp_algebraMap_surjective) n⟩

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
