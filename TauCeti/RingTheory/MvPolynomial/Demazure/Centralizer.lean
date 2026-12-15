/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Demazure.Basic
public import TauCeti.RingTheory.MvPolynomial.End
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Adjacent

/-!
# The centralizer of polynomial nilHecke operators

The endomorphisms of a polynomial module commuting with multiplication by every variable
and with every adjacent divided difference are exactly multiplication by symmetric
polynomials. The multiplying polynomial is uniquely the value of the endomorphism at one.
This computes the commutant of the nilHecke polynomial action over arbitrary commutative
rings, including rings with zero divisors.

We first characterize symmetry by vanishing of adjacent divided differences. Commuting
with a divided difference forces a multiplication operator's coefficient to be invariant
under its transposition, already by evaluation at one.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.2, for the polynomial nilHecke action and its symmetric-polynomial centre.
-/

public section

open TauCeti

namespace MvPolynomial

variable {R : Type*} [CommRing R] {n : ℕ}

/-- A polynomial is symmetric if and only if all its adjacent divided differences vanish. -/
theorem isSymmetric_iff_adjDemazure_eq_zero (p : MvPolynomial (Fin n) R) :
    p.IsSymmetric ↔ ∀ i : Fin (n - 1), adjDemazure R n i p = 0 := by
  simp only [isSymmetric_iff_rename_adjacent_swap_eq, adjDemazure_def, demazure_eq_zero_iff]

end MvPolynomial

namespace MvPolynomial

variable {R σ : Type*} [CommRing R] [DecidableEq σ] {i j : σ}

/-- Multiplication commutes with a divided difference precisely when the multiplying
polynomial is fixed by the corresponding transposition. -/
@[simp]
theorem commute_mulLeft_demazure_iff (p : MvPolynomial σ R) (h : i ≠ j) :
    Commute (LinearMap.mulLeft R p) (demazure R h) ↔ rename (Equiv.swap i j) p = p := by
  constructor
  · intro hp
    have he := congrArg (fun g : Module.End R (MvPolynomial σ R) => g 1) hp.eq
    have hz : demazure R h p = 0 := by
      simpa only [mul_apply_eq_comp, LinearMap.mulLeft_apply, demazure_one, mul_zero, mul_one]
        using he.symm
    exact (demazure_eq_zero_iff h).mp hz
  · intro hp
    apply LinearMap.ext
    intro q
    simpa only [mul_apply_eq_comp, LinearMap.mulLeft_apply] using
      (demazure_mul_of_rename_eq h hp q).symm

end MvPolynomial

namespace LinearMap

open MvPolynomial

variable {R : Type*} [CommRing R]

variable {n : ℕ}

/-- The commutant of the dots and adjacent divided differences consists exactly of
multiplication by symmetric polynomials. The coefficient is the value at one. -/
theorem commute_mulLeft_X_and_adjDemazure_iff (f : Module.End R (MvPolynomial (Fin n) R)) :
    ((∀ i, Commute f (mulLeft R (X i))) ∧
      ∀ i : Fin (n - 1), Commute f (adjDemazure R n i)) ↔
    f = mulLeft R (f 1) ∧ (f 1).IsSymmetric := by
  constructor
  · rintro ⟨hX, hD⟩
    have hf := (commute_mulLeft_X_iff f).mp hX
    refine ⟨hf, (isSymmetric_iff_adjDemazure_eq_zero _).mpr fun i => ?_⟩
    have hi := hf ▸ hD i
    rw [adjDemazure_def] at hi ⊢
    exact (demazure_eq_zero_iff _).mpr ((commute_mulLeft_demazure_iff _ _).mp hi)
  · rintro ⟨hf, hp⟩
    refine ⟨(commute_mulLeft_X_iff f).mpr hf, fun i => ?_⟩
    rw [hf, adjDemazure_def]
    exact (commute_mulLeft_demazure_iff _ _).mpr (hp _)

end LinearMap

namespace TauCeti

open MvPolynomial

/-- The centralizer of the polynomial nilHecke generators is the algebra of multiplication
operators coming from symmetric polynomials. -/
theorem centralizer_mulLeft_X_union_adjDemazure (R : Type*) [CommRing R] (n : ℕ) :
    Subalgebra.centralizer R
      (Set.range (fun i : Fin n => LinearMap.mulLeft R (X i : MvPolynomial (Fin n) R)) ∪
        Set.range (adjDemazure R n)) =
    (symmetricSubalgebra (Fin n) R).map (Algebra.lsmul R R (MvPolynomial (Fin n) R)) := by
  ext f
  rw [Subalgebra.mem_map]
  constructor
  · intro hf
    have hg := (Subalgebra.mem_centralizer_iff R).mp hf
    have hX : ∀ i, Commute f (LinearMap.mulLeft R (X i)) :=
      fun i => ((commute_iff_eq _ _).mpr (hg _ (Or.inl ⟨i, rfl⟩))).symm
    have hD := fun i => ((commute_iff_eq _ _).mpr (hg _ (Or.inr ⟨i, rfl⟩))).symm
    obtain ⟨he, hs⟩ := (LinearMap.commute_mulLeft_X_and_adjDemazure_iff f).mp ⟨hX, hD⟩
    exact ⟨f 1, (mem_symmetricSubalgebra _).mpr hs,
      (Algebra.lsmul_eq_mulLeft _).trans he.symm⟩
  · rintro ⟨p, hp, rfl⟩
    rw [Algebra.lsmul_eq_mulLeft]
    have hs := (mem_symmetricSubalgebra _).mp hp
    have hcomm := (LinearMap.commute_mulLeft_X_and_adjDemazure_iff
      (LinearMap.mulLeft R p)).mpr (by
        simpa only [LinearMap.mulLeft_apply, mul_one] using
          (And.intro (Eq.refl (LinearMap.mulLeft R p)) hs))
    apply (Subalgebra.mem_centralizer_iff R).mpr
    rintro g (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact (hcomm.1 i).symm.eq
    · exact (hcomm.2 i).symm.eq

end TauCeti
