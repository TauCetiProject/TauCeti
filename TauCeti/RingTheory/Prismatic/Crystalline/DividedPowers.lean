/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DividedPowers.FactorialDvdPowIdeal.DividedPowers
public import TauCeti.RingTheory.Prismatic.Crystalline
import TauCeti.RingTheory.DividedPowers.FactorialDvdPowIdeal.Prime

/-!
# The maximal divided power ideal of a crystalline prism

For a crystalline prism the largest divided power ideal is exactly the preimage
of the prism ideal under the Frobenius lift. Equivalently it consists of the
elements whose `p`-th power vanishes modulo `p`. This is a single congruence test
for a priori infinitely many factorial divisibilities.
-/

public section

namespace TauCeti

open scoped Nat

variable {p : ℕ} [hp : Fact p.Prime] {A : Type*} [CommRing A] [DeltaRing p A]

namespace DeltaRing

/-- The elementary Frobenius congruence in divisibility form. -/
theorem natCast_dvd_frobenius_iff {x : A} :
    (p : A) ∣ frobenius p A x ↔ (p : A) ∣ x ^ p := by
  rw [frobenius_apply, dvd_add_left (dvd_mul_right _ _)]

/-- The inverse image of `(p)` under Frobenius is closed under `x ↦ x^p / p`.
After applying Frobenius, the numerator is divisible by `p^p`. -/
theorem natCast_dvd_frobenius_of_pow_eq_mul (hreg : IsSMulRegular A (p : A))
    {x y : A} (hx : (p : A) ∣ frobenius p A x) (hy : x ^ p = (p : A) * y) :
    (p : A) ∣ frobenius p A y := by
  have h : (p : A) ^ 2 ∣ frobenius p A x ^ p :=
    (pow_dvd_pow _ hp.out.two_le).trans (pow_dvd_pow_of_dvd hx p)
  rw [← map_pow, hy, map_mul, map_natCast, sq] at h
  obtain ⟨z, hz⟩ := h
  exact ⟨z, hreg (hz.trans (mul_assoc _ _ _))⟩

/-- A single Frobenius congruence detects factorial divisibility in all degrees
in any `p`-torsion-free `δ`-ring with `p` in the Jacobson radical. -/
theorem factorialDvdPowIdeal_eq_comap_frobenius (hreg : IsSMulRegular A (p : A))
    (hjac : (p : A) ∈ Ring.jacobson A) :
    factorialDvdPowIdeal A = (Ideal.span {(p : A)}).comap (frobenius p A) := by
  apply le_antisymm
  · intro x hx
    rw [Ideal.mem_comap, Ideal.mem_span_singleton, natCast_dvd_frobenius_iff]
    exact Ideal.mem_span_singleton.mp
      (pow_mem_span_natCast_of_mem_factorialDvdPowIdeal hx hp.out.ne_zero)
  · apply le_factorialDvdPowIdeal_of_pow_mem hjac
    intro x hx
    rw [Ideal.mem_comap, Ideal.mem_span_singleton] at hx
    obtain ⟨y, hy⟩ := natCast_dvd_frobenius_iff.mp hx
    exact ⟨y, Ideal.mem_span_singleton.mpr (natCast_dvd_frobenius_of_pow_eq_mul hreg hx hy), hy⟩

end DeltaRing

namespace Prism.IsCrystalline

variable {P : Prism p A} (h : P.IsCrystalline)

include h

/-- The maximal divided power ideal is the Frobenius preimage of the prism ideal. -/
theorem factorialDvdPowIdeal_eq_comap :
    factorialDvdPowIdeal A = P.ideal.comap (DeltaRing.frobenius p A) := by
  let := h.isAdicComplete
  rw [P.isCrystalline_iff.mp h]
  exact DeltaRing.factorialDvdPowIdeal_eq_comap_frobenius h.isRegular_natCast.left
    (IsAdicComplete.le_jacobson _ (Ideal.mem_span_singleton_self _))

/-- The maximal divided power ideal consists of elements whose `p`-th powers
vanish modulo the prism ideal. -/
theorem mem_factorialDvdPowIdeal_iff {x : A} :
    x ∈ factorialDvdPowIdeal A ↔ x ^ p ∈ P.ideal := by
  rw [h.factorialDvdPowIdeal_eq_comap, P.isCrystalline_iff.mp h, Ideal.mem_comap,
    Ideal.mem_span_singleton, Ideal.mem_span_singleton, DeltaRing.natCast_dvd_frobenius_iff]

/-- All factorials are regular in a crystalline prism. -/
theorem isSMulRegular_factorial (n : ℕ) : IsSMulRegular A (n ! : A) := by
  let := h.isAdicComplete
  have hr : IsSMulRegular A (p : A) := h.isRegular_natCast.left
  exact hr.factorial_of_mem_factorialDvdPowIdeal
    (span_natCast_le_factorialDvdPowIdeal A p (Ideal.mem_span_singleton_self _)) n

omit h in
/-- The maximal divided power structure on the underlying ring. -/
noncomputable def maximalDividedPowers (h : P.IsCrystalline) :
    DividedPowers (factorialDvdPowIdeal A) :=
  dividedPowersFactorialDvdPowIdeal h.isSMulRegular_factorial

/-- Maps into a crystalline prism preserve divided powers with the maximal ideal
on the target. -/
theorem isDPMorphism_maximalDividedPowers {B : Type*} [CommRing B] {J : Ideal B}
    (d : DividedPowers J) (f : B →+* A) :
    d.IsDPMorphism h.maximalDividedPowers f :=
  d.isDPMorphism_dividedPowersFactorialDvdPowIdeal h.isSMulRegular_factorial f

end Prism.IsCrystalline

end TauCeti
