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
* `AlgHom.jetBaseChangeEquiv` compares these quotients after scalar extension, compatibly with
  truncation and composition of scalar maps.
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
    Ideal.Quotient.mk_singleton_self t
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

open scoped TensorProduct

variable {S B : Type*} [CommRing S] [CommRing B] [Algebra S B] [Algebra R S]
  (ht : IsLeftRegular t)
  (δ : B →ₐ[S] S) {u : B} (k : RingHom.ker (δ : B →+* S) = Ideal.span {u})
  (hu : IsLeftRegular u)

/-- Extend coefficients of a finite jet, matching the two regular parameters. -/
noncomputable def jetBaseChangeEquiv (n : ℕ) :
    S ⊗[R] (A ⧸ Ideal.span {t ^ n}) ≃ₐ[S] B ⧸ Ideal.span {u ^ n} :=
  (Algebra.TensorProduct.congr (AlgEquiv.refl (R := S)) (ε.jetEquivOfKer h ht n).symm).trans
    ((AlgEquiv.ofCommutes (R := S) (tensorXPowAlgEquiv' R S n).toRingEquiv
      (fun s => tensorXPowAlgEquiv'_tmul_one s)).trans (δ.jetEquivOfKer k hu n))

/-- In truncated polynomial coordinates the comparison is ordinary scalar extension. -/
theorem jetEquivOfKer_symm_jetBaseChangeEquiv_tmul (n : ℕ) (s : S) (x : A ⧸ Ideal.span {t ^ n}) :
    (δ.jetEquivOfKer k hu n).symm (ε.jetBaseChangeEquiv h ht δ k hu n (s ⊗ₜ[R] x)) =
      tensorXPowAlgEquiv R S n ((ε.jetEquivOfKer h ht n).symm x ⊗ₜ[R] s) := by
  rw [AlgEquiv.symm_apply_eq]
  simp only [jetBaseChangeEquiv, AlgEquiv.trans_apply, Algebra.TensorProduct.congr_apply,
    Algebra.TensorProduct.map_tmul, AlgEquiv.coe_toAlgHom, AlgEquiv.coe_refl, id_eq]
  rw [← Algebra.TensorProduct.comm_tmul]
  -- Restricting the scalar structure with ofCommutes leaves the ring equivalence unchanged.
  exact congrArg (δ.jetEquivOfKer k hu n) (tensorXPowAlgEquiv'_comm _)

/-- The comparison applies the scalar map to polynomial coefficients. -/
@[simp] theorem jetBaseChangeEquiv_tmul_mk_aeval (n : ℕ) (s : S) (p : R[X]) :
    ε.jetBaseChangeEquiv h ht δ k hu n (s ⊗ₜ[R] Ideal.Quotient.mk _ (Polynomial.aeval t p)) =
      s • Ideal.Quotient.mk _ (Polynomial.aeval u (p.map (algebraMap R S))) := by
  rw [← evalJet_jetEquivOfKer_symm δ k hu n (ε.jetBaseChangeEquiv h ht δ k hu n _),
    jetEquivOfKer_symm_jetBaseChangeEquiv_tmul, jetEquivOfKer_symm_mk_aeval,
    tensorXPowAlgEquiv_mk_tmul]
  simp only [map_mul, mk_C, evalJet_of, evalJet_mk, Algebra.smul_def]

@[simp] theorem jetBaseChangeEquiv_tmul_mk_parameter (n : ℕ) (s : S) :
    ε.jetBaseChangeEquiv h ht δ k hu n (s ⊗ₜ[R] Ideal.Quotient.mk _ t) =
      s • Ideal.Quotient.mk _ u := by
  simpa only [Polynomial.aeval_X, Polynomial.map_X] using
    ε.jetBaseChangeEquiv_tmul_mk_aeval h ht δ k hu n s Polynomial.X

@[simp] theorem jetBaseChangeEquiv_symm_mk_parameter (n : ℕ) :
    (ε.jetBaseChangeEquiv h ht δ k hu n).symm (Ideal.Quotient.mk _ u) =
      1 ⊗ₜ[R] Ideal.Quotient.mk _ t := by
  rw [AlgEquiv.symm_apply_eq, jetBaseChangeEquiv_tmul_mk_parameter, one_smul]

/-- For a parameter-preserving map of ambient rings over the scalar map, the comparison
is induced by that map on representatives. -/
theorem jetBaseChangeEquiv_tmul_mk (f : A →+* B)
    (hc : f.comp (algebraMap R A) = (algebraMap S B).comp (algebraMap R S))
    (hf : f t = u) (n : ℕ) (s : S) (x : A) :
    ε.jetBaseChangeEquiv h ht δ k hu n (s ⊗ₜ[R] Ideal.Quotient.mk _ x) =
      s • Ideal.Quotient.mk _ (f x) := by
  obtain ⟨p, hp⟩ := AdjoinRoot.mk_surjective
    ((ε.jetEquivOfKer h ht n).symm (Ideal.Quotient.mk _ x))
  have hd := map_dvd f ((ε.jetEquivOfKer_symm_mk_eq_mk_iff h ht n x p).mp hp.symm)
  rw [map_pow, map_sub, Polynomial.map_aeval_eq_aeval_map hc.symm p t, hf] at hd
  rw [← evalJet_jetEquivOfKer_symm ε h ht n (Ideal.Quotient.mk _ x), ← hp, evalJet_mk,
    jetBaseChangeEquiv_tmul_mk_aeval]
  exact congrArg (s • ·) (Ideal.Quotient.mk_span_singleton_eq_iff_dvd.mpr hd).symm

/-- The comparisons intertwine the transition maps of the two systems of jets. -/
@[simp] theorem factor_jetBaseChangeEquiv {m n : ℕ} (hn : n ≤ m)
    (x : S ⊗[R] (A ⧸ Ideal.span {t ^ m})) :
    Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow u hn))
      (ε.jetBaseChangeEquiv h ht δ k hu m x) =
    ε.jetBaseChangeEquiv h ht δ k hu n (Algebra.TensorProduct.map (AlgHom.id S S)
      (Ideal.Quotient.factorₐ R (Ideal.span_singleton_le_span_singleton.mpr
        (pow_dvd_pow t hn))) x) := by
  rw [← Ideal.Quotient.factorₐ_apply S]
  induction x with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul s y =>
    obtain ⟨p, rfl⟩ := ((ε.jetEquivOfKer h ht m).surjective.comp AdjoinRoot.mk_surjective) y
    simp only [Function.comp_apply, coe_jetEquivOfKer, evalJet_mk, jetBaseChangeEquiv_tmul_mk_aeval,
      map_smul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Ideal.Quotient.factorₐ_apply_mk]

variable {T C : Type*} [CommRing T] [CommRing C] [Algebra T C]
  [Algebra S T] [Algebra R T] [IsScalarTower R S T]
  (γ : C →ₐ[T] T) {v : C} (l : RingHom.ker (γ : C →+* T) = Ideal.span {v})
  (hv : IsLeftRegular v)

/-- Over a tower, comparing twice gives the direct comparison after identifying the
iterated scalar extension with the single scalar extension. -/
@[simp] theorem jetBaseChangeEquiv_trans (n : ℕ)
    (x : T ⊗[R] (A ⧸ Ideal.span {t ^ n})) :
    δ.jetBaseChangeEquiv k hu γ l hv n (Algebra.TensorProduct.map (AlgHom.id T T)
      (ε.jetBaseChangeEquiv h ht δ k hu n).toAlgHom
      ((Algebra.TensorProduct.cancelBaseChange R S T T _).symm x)) =
    ε.jetBaseChangeEquiv h ht γ l hv n x := by
  induction x with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a y =>
    obtain ⟨p, rfl⟩ := ((ε.jetEquivOfKer h ht n).surjective.comp AdjoinRoot.mk_surjective) y
    simp only [Function.comp_apply, coe_jetEquivOfKer, evalJet_mk,
      Algebra.TensorProduct.cancelBaseChange_symm_tmul, Algebra.TensorProduct.map_tmul,
      AlgHom.id_apply, AlgEquiv.coe_toAlgHom, jetBaseChangeEquiv_tmul_mk_aeval, one_smul,
      Polynomial.map_map, ← IsScalarTower.algebraMap_eq R S T]

end AlgHom
