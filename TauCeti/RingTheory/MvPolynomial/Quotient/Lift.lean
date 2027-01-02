/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Lifting algebra maps out of quotients of polynomial rings

A tuple satisfying a family of polynomial equations induces an algebra map from the quotient
by those equations (`MvPolynomial.quotientLift`).

An `R`-algebra map `φ : R[X_i : i ∈ σ] ⧸ J → S ⧸ I` is determined by the images of the
variables. Choosing elements `P i` of `S` lifting these images, substituting `P` for the
variables lifts `φ` (`AlgHom.quotient_mk_aeval`), so it maps `J` into `I`
(`AlgHom.le_comap_aeval`). This is how a morphism of affine schemes of finite type, given by a
map of their coordinate rings, is realized by a polynomial map between the ambient affine spaces.
-/

public section

namespace MvPolynomial

variable {σ ι R A : Type*}

variable [CommSemiring R] [CommSemiring A] [Algebra R A] {p : ι → MvPolynomial σ R} in
/-- Evaluation at a point where every equation vanishes kills the ideal of the equations. -/
theorem aeval_eq_zero_of_mem_span {x : σ → A} (hx : ∀ i, aeval x (p i) = 0)
    (f : MvPolynomial σ R) (hf : f ∈ Ideal.span (Set.range p)) : aeval x f = 0 :=
  RingHom.mem_ker.mp <|
    Ideal.span_le.mpr (Set.range_subset_iff.mpr fun i ↦ RingHom.mem_ker.mpr (hx i)) hf

variable [CommRing R] [CommSemiring A] [Algebra R A] {p : ι → MvPolynomial σ R}

/-- Evaluation at a point where every equation vanishes, on the quotient by the equations. -/
noncomputable def quotientLift (x : σ → A) (hx : ∀ i, aeval x (p i) = 0) :
    MvPolynomial σ R ⧸ Ideal.span (Set.range p) →ₐ[R] A :=
  Ideal.Quotient.liftₐ _ (aeval x) (aeval_eq_zero_of_mem_span hx)

/-- Evaluation on the quotient sends the class of `f` to `f(x)`. -/
@[simp]
theorem quotientLift_mk (x : σ → A) (hx : ∀ i, aeval x (p i) = 0)
    (f : MvPolynomial σ R) :
    quotientLift x hx (Ideal.Quotient.mk (Ideal.span (Set.range p)) f) = aeval x f := by
  rw [quotientLift, ← Ideal.Quotient.mkₐ_eq_mk R, ← AlgHom.comp_apply, Ideal.Quotient.liftₐ_comp]

end MvPolynomial

namespace AlgHom

variable {σ R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
  {J : Ideal (MvPolynomial σ R)} {I : Ideal S} (φ : (MvPolynomial σ R ⧸ J) →ₐ[R] (S ⧸ I))
  {P : σ → S}

/-- If the elements `P i` lift the images under `φ` of the variables, then substituting `P` for the
variables lifts `φ`. -/
theorem quotient_mk_aeval
    (hP : ∀ i, Ideal.Quotient.mk I (P i) = φ (Ideal.Quotient.mk J (MvPolynomial.X i)))
    (q : MvPolynomial σ R) :
    Ideal.Quotient.mk I (MvPolynomial.aeval P q) = φ (Ideal.Quotient.mk J q) := by
  have : (Ideal.Quotient.mkₐ R I).comp (MvPolynomial.aeval P) =
      φ.comp (Ideal.Quotient.mkₐ R J) :=
    MvPolynomial.algHom_ext fun i ↦ by simpa using hP i
  exact DFunLike.congr_fun this q

/-- If the elements `P i` lift the images under `φ` of the variables, then substituting `P` for the
variables maps `J` into `I`. -/
theorem le_comap_aeval
    (hP : ∀ i, Ideal.Quotient.mk I (P i) = φ (Ideal.Quotient.mk J (MvPolynomial.X i))) :
    J ≤ I.comap (MvPolynomial.aeval P).toRingHom := fun q hq ↦ by
  rw [Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← Ideal.Quotient.eq_zero_iff_mem,
    φ.quotient_mk_aeval hP, Ideal.Quotient.eq_zero_iff_mem.mpr hq, map_zero]

end AlgHom
