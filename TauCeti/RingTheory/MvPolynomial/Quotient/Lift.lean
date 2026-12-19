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

An `R`-algebra map `φ : R[X_i : i ∈ σ] ⧸ J → S ⧸ I` is determined by the images of the
variables. Choosing elements `P i` of `S` lifting these images, substituting `P` for the
variables lifts `φ` (`AlgHom.quotient_mk_aeval`), so it maps `J` into `I`
(`AlgHom.le_comap_aeval`). This is how a morphism of affine schemes of finite type, given by a
map of their coordinate rings, is realized by a polynomial map between the ambient affine spaces.
-/

public section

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
