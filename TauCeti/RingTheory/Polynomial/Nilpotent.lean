/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Nilpotent
import Mathlib.RingTheory.Adjoin.Polynomial.Basic
import TauCeti.Algebra.Polynomial.Identities
import TauCeti.RingTheory.Ideal.Quotient.Nilpotent

/-!
# Nilpotent polynomials

Over any semiring, `IsNilpotent.C_mul_X` gives nilpotence of `C x * X` when
`x` is nilpotent. This gives the generator of a polynomial exponential path.

A polynomial over a commutative ring is nilpotent exactly when all of its coefficients are
(`Polynomial.isNilpotent_iff`). So the polynomial ring over a reduced commutative ring is reduced
(`Polynomial.instIsReduced`).

For a ring homomorphism `f : A →+* R[X]`, the elements of `A` whose image has no constant term form
an ideal that becomes nilpotent modulo the preimage of `(X ^ n)`
(`Polynomial.isNilpotent_map_ker_constantCoeff`).

A polynomial whose constant coefficient is a unit takes unit values at nilpotent elements of a
possibly noncommutative algebra (`Polynomial.isUnit_aeval_of_isNilpotent`).

For a polynomial `f` and commuting elements `a` and `b` of an algebra with `a - b` nilpotent,
`f(a) - f(b)` is nilpotent (`Commute.isNilpotent_aeval_sub_of_isNilpotent_sub`). In particular
`f(s u)` is nilpotent whenever `f(s) = 0` and `u` is unipotent and commutes with `s`
(`Commute.isNilpotent_aeval_mul`).

Let `s` be a simple root of `f` in an algebra, that is `f(s) = 0` and `f′(s)` is a unit, as at any
root of a separable polynomial. At a commuting nilpotent perturbation `s + n` of `s`,
`f(s + n) = w n` with `w` a unit commuting with `s` and `n`
(`Commute.exists_isUnit_aeval_add_eq_mul`), so for endomorphisms the kernel of `f(s + n)` is the
kernel of `n` (`Commute.ker_aeval_add_eq_ker`). In multiplicative form, if moreover `s` is
invertible and `u` is unipotent and commutes with `s`, then `f(s u) = w (u - 1)` with `w` a unit
commuting with `u - 1` (`Commute.exists_isUnit_aeval_mul_eq_mul_sub_one`), and for endomorphisms
the kernel of `f(s u)` is the fixed space of `u` (`Commute.ker_aeval_mul_eq_ker_sub_one`): at an
automorphism `s u` written through its Jordan decomposition, this is the fixed space of the
unipotent part.
-/

public section

namespace Polynomial

/-- **The polynomial ring over a reduced ring is reduced.** Every coefficient of a nilpotent
polynomial is nilpotent, hence zero. -/
instance instIsReduced {R : Type*} [CommRing R] [IsReduced R] : IsReduced R[X] :=
  ⟨fun _ hp ↦ by
    ext n
    simpa using (Polynomial.isNilpotent_iff.mp hp n).eq_zero⟩

/-- For a ring homomorphism `f : A →+* R[X]`, for instance the inclusion of a subring, the ideal
of the elements of `A` whose image has no constant term becomes nilpotent modulo `(X ^ n)`. -/
theorem isNilpotent_map_ker_constantCoeff {R A : Type*} [CommSemiring R] [CommRing A]
    (f : A →+* R[X]) (n : ℕ) :
    IsNilpotent ((RingHom.ker (constantCoeff.comp f)).map
      (Ideal.Quotient.mk ((Ideal.span {(X : R[X]) ^ n}).comap f))) := by
  -- Mathlib's `Polynomial.ker_constantCoeff` assumes that `R` is a ring.
  have hker : RingHom.ker (constantCoeff : R[X] →+* R) = Ideal.span {X} := by
    ext p
    rw [RingHom.mem_ker, constantCoeff_apply, Ideal.mem_span_singleton, X_dvd_iff]
  rw [← RingHom.comap_ker, hker, ← Ideal.span_singleton_pow]
  exact Ideal.isNilpotent_map_mk_comap_pow f _ n

/-- A polynomial with invertible constant coefficient takes invertible values at nilpotent
elements. -/
theorem isUnit_aeval_of_isNilpotent {R S : Type*} [CommSemiring R] [Ring S] [Algebra R S] {x : S}
    (hx : IsNilpotent x) {p : R[X]} (hp : IsUnit (p.coeff 0)) : IsUnit (aeval x p) := by
  have hcomm : Commute x (aeval x p.divX) := by
    simpa using (Commute.all (X : R[X]) p.divX).map (aeval x)
  have h : aeval x p = algebraMap R S (p.coeff 0) + x * aeval x p.divX := by
    have h := congrArg (aeval x) (X_mul_divX_add p).symm
    rwa [map_add, map_mul, aeval_X, aeval_C, add_comm] at h
  rw [h]
  exact (hcomm.isNilpotent_mul_right hx).isUnit_add_left_of_commute (hp.map _)
    (Algebra.commutes _ _).symm

end Polynomial

open Polynomial

/-- Multiplication by the indeterminate preserves nilpotence of a constant. -/
theorem IsNilpotent.C_mul_X {R : Type*} [Semiring R] {x : R} (hx : IsNilpotent x) :
    IsNilpotent (C x * X) := by
  simpa only [pow_one] using isNilpotent_C_mul_pow_X_of_isNilpotent 1 hx

/-- For commuting elements `a` and `b` of an algebra with `a - b` nilpotent, `f(a) - f(b)` is
nilpotent. This is `Polynomial.isNilpotent_aeval_sub_of_isNilpotent_sub` for an algebra that need
not be commutative. -/
theorem Commute.isNilpotent_aeval_sub_of_isNilpotent_sub {R A : Type*} [CommSemiring R] [Ring A]
    [Algebra R A] {a b : A} (h : Commute a b) (f : R[X]) (hab : IsNilpotent (a - b)) :
    IsNilpotent (aeval a f - aeval b f) := by
  have hb : Commute b (a - b) := h.symm.sub_right (Commute.refl b)
  obtain ⟨c, -, hc, hf⟩ := f.exists_aeval_add_eq_of_commute hb
  rw [add_sub_cancel] at hf
  rw [hf, add_sub_cancel_left]
  -- The cofactor `f′(b) + c (a - b)` commutes with the nilpotent element `a - b`.
  refine Commute.isNilpotent_mul_left (.add_left ?_ (hc.mul_left (.refl _))) hab
  exact (Algebra.commute_of_mem_adjoin_singleton_of_commute
    (aeval_mem_adjoin_singleton R b) hb.symm).symm

/-- If `s` is a root of a polynomial `f` and `u` is a unipotent element commuting with `s`, then
`f(s u)` is nilpotent. -/
theorem Commute.isNilpotent_aeval_mul {R A : Type*} [CommSemiring R] [Ring A] [Algebra R A]
    {f : R[X]} {s u : A} (hsu : Commute s u) (hfs : aeval s f = 0) (hu : IsNilpotent (u - 1)) :
    IsNilpotent (aeval (s * u) f) := by
  have h := ((Commute.refl s).mul_left hsu.symm).isNilpotent_aeval_sub_of_isNilpotent_sub f <| by
    rw [← mul_sub_one]
    exact (hsu.sub_right (.one_right s)).isNilpotent_mul_left hu
  rwa [hfs, sub_zero] at h

/-- **A polynomial at a simple root plus a commuting nilpotent.** Let `s` be a root of a
polynomial `f` in an `R`-algebra `A` with `f′(s)` a unit, and let `n` be nilpotent and commute with
`s`. Then `f(s + n) = w n` for a unit `w` commuting with `s` and `n`. -/
theorem Commute.exists_isUnit_aeval_add_eq_mul {R A : Type*} [CommSemiring R] [Ring A]
    [Algebra R A] {f : R[X]} {s n : A} (hsn : Commute s n) (hfs : aeval s f = 0)
    (hd : IsUnit (aeval s (derivative f))) (hn : IsNilpotent n) :
    ∃ w : A, IsUnit w ∧ Commute w s ∧ Commute w n ∧ aeval (s + n) f = w * n := by
  obtain ⟨c, hcs, hcn, hc⟩ := f.exists_aeval_add_eq_of_commute hsn
  -- `f′(s)` commutes with whatever commutes with `s`.
  have hcomm {x : A} (hx : Commute x s) : Commute x (aeval s (derivative f)) :=
    Algebra.commute_of_mem_adjoin_singleton_of_commute (aeval_mem_adjoin_singleton R s) hx
  refine ⟨aeval s (derivative f) + c * n, ?_, ?_, ?_, by rw [hc, hfs, zero_add]⟩
  · exact (hcn.isNilpotent_mul_left hn).isUnit_add_left_of_commute hd
      ((hcomm hcs).mul_left (hcomm hsn.symm))
  · exact (hcomm (.refl s)).symm.add_left (hcs.mul_left hsn.symm)
  · exact (hcomm hsn.symm).symm.add_left (hcn.mul_left (.refl n))

/-- Let `s` be a root of a polynomial `f` among the endomorphisms of a module with `f′(s)` a unit,
and `n` a nilpotent endomorphism commuting with `s`. Then the kernel of `f(s + n)` is the kernel
of `n`. -/
theorem Commute.ker_aeval_add_eq_ker {R M : Type*} [CommSemiring R] [AddCommGroup M] [Module R M]
    {f : R[X]} {s n : Module.End R M} (hsn : Commute s n) (hfs : aeval s f = 0)
    (hd : IsUnit (aeval s (derivative f))) (hn : IsNilpotent n) :
    LinearMap.ker (aeval (s + n) f) = LinearMap.ker n := by
  obtain ⟨w, hw, -, -, h⟩ := hsn.exists_isUnit_aeval_add_eq_mul hfs hd hn
  rw [h, Module.End.mul_eq_comp, LinearMap.ker_comp_of_ker_eq_bot _
    (LinearMap.ker_eq_bot_of_injective ((Module.End.isUnit_iff w).1 hw).injective)]

/-- **A polynomial at a simple root times a commuting unipotent.** Let `s` be an invertible root
of a polynomial `f` in an `R`-algebra `A` with `f′(s)` a unit, and let `u` commute with `s` and be
unipotent, that is `u - 1` is nilpotent. Then `f(s u) = w (u - 1)` for a unit `w` commuting with
`u - 1`. -/
theorem Commute.exists_isUnit_aeval_mul_eq_mul_sub_one {R A : Type*} [CommSemiring R] [Ring A]
    [Algebra R A] {f : R[X]} {s u : A} (hsu : Commute s u) (hs : IsUnit s) (hfs : aeval s f = 0)
    (hd : IsUnit (aeval s (derivative f))) (hu : IsNilpotent (u - 1)) :
    ∃ w : A, IsUnit w ∧ Commute w (u - 1) ∧ aeval (s * u) f = w * (u - 1) := by
  -- Apply the additive statement to `s u = s + s (u - 1)`.
  obtain ⟨s, rfl⟩ := hs
  have hsu' : Commute (s : A) (u - 1) := hsu.sub_right (.one_right _)
  obtain ⟨w, hw, hws, hwn, h⟩ :=
    ((Commute.refl (s : A)).mul_right hsu').exists_isUnit_aeval_add_eq_mul hfs hd
      (hsu'.isNilpotent_mul_left hu)
  have hsum : (s : A) + s * (u - 1) = s * u := by rw [mul_sub_one, add_sub_cancel]
  rw [hsum, ← mul_assoc] at h
  have hwu : Commute w (u - 1) := by
    have := hws.units_inv_right.mul_right hwn
    rwa [Units.inv_mul_cancel_left] at this
  exact ⟨w * s, hw.mul s.isUnit, hwu.mul_left hsu', h⟩

/-- Let `s` be an invertible root of a polynomial `f` among the endomorphisms of a module with
`f′(s)` a unit, and `u` a unipotent endomorphism commuting with `s`. Then the kernel of `f(s u)` is
the space of fixed vectors of `u`. For `s u` the Jordan decomposition of an automorphism with
semisimple part `s`, this reads the fixed space of the unipotent part off `s u`. -/
theorem Commute.ker_aeval_mul_eq_ker_sub_one {R M : Type*} [CommSemiring R] [AddCommGroup M]
    [Module R M] {f : R[X]} {s u : Module.End R M} (hsu : Commute s u) (hs : IsUnit s)
    (hfs : aeval s f = 0) (hd : IsUnit (aeval s (derivative f))) (hu : IsNilpotent (u - 1)) :
    LinearMap.ker (aeval (s * u) f) = LinearMap.ker (u - 1) := by
  obtain ⟨w, hw, -, h⟩ := hsu.exists_isUnit_aeval_mul_eq_mul_sub_one hs hfs hd hu
  rw [h, Module.End.mul_eq_comp, LinearMap.ker_comp_of_ker_eq_bot _
    (LinearMap.ker_eq_bot_of_injective ((Module.End.isUnit_iff w).1 hw).injective)]
