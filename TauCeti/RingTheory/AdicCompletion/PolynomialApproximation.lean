/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import TauCeti.RingTheory.AdicCompletion.RingHom
import TauCeti.RingTheory.AdicCompletion.Surjective
import TauCeti.RingTheory.Ideal.Quotient.Operations
import TauCeti.RingTheory.Ideal.Span.Basic

/-!
# Polynomial approximation along a principal ideal

When scalars represent every residue modulo `t`, polynomials in `t` approximate every element
to arbitrary order. Thus maps to separated adic rings taking `t` into the defining ideal are
determined by their values on the scalars and on `t`.
-/

public section

open Polynomial

section
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {t : A}
  (hs : Function.Surjective ((Ideal.Quotient.mk (Ideal.span {t})).comp (algebraMap R A)))

include hs in
/-- If scalars represent every class modulo `t`, then for any `x` and any `n` there is a
polynomial in `t` congruent to `x` modulo `t ^ n`. -/
theorem Polynomial.exists_pow_dvd_sub_aeval_of_surjective (x : A) (n : ℕ) :
    ∃ p : R[X], t ^ n ∣ x - Polynomial.aeval t p := by
  have hpoly : Function.Surjective ((Ideal.Quotient.mk (Ideal.span {t})).comp
      (Polynomial.aeval (R := R) t : R[X] →+* A)) := by
    rw [← (Polynomial.aeval (R := R) t).comp_algebraMap, ← RingHom.comp_assoc] at hs
    exact Function.Surjective.of_comp (g := algebraMap R R[X]) hs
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
