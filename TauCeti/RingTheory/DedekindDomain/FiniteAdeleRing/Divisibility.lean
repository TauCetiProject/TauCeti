/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Place
import Mathlib.Algebra.Divisibility.Prod

/-!
# Divisibility in the integral finite adeles

The integral finite adeles form a product of local integer rings, so divisibility there
is checked at every finite place, with no restriction on the support of the local quotients.

In particular a finite adele `c` is a unit as soon as `c z ∈ Ô ↔ z ∈ Ô` for every finite adele
`z` (`IsDedekindDomain.FiniteAdeleRing.isUnit_of_forall_mul_mem_integralAdeles_iff`): a local
component `c_v` that is not a unit of `O_v` gives the non-integral `z` supported at `v` with
component `c_v⁻¹`, or any `z` supported at `v` when `c_v = 0`.
-/

public section

namespace IsDedekindDomain.FiniteAdeleRing

variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K]

/-- An integral adele divides another if and only if it does so at each place. -/
theorem dvd_iff_forall_integralProj_dvd (a b : integralAdeles R K) :
    a ∣ b ↔ ∀ v : HeightOneSpectrum R, integralProj K v a ∣ integralProj K v b := by
  rw [← map_dvd_iff (integralAdelesEquivPi K), pi_dvd_iff]
  simp only [integralAdelesEquivPi_apply]

/-- **A finite adele that preserves `Ô` under multiplication is a unit**: if `c z ∈ Ô` exactly
when `z ∈ Ô`, then `c` is a unit of the finite adeles. -/
theorem isUnit_of_forall_mul_mem_integralAdeles_iff {c : FiniteAdeleRing R K}
    (h : ∀ z, c * z ∈ integralAdeles R K ↔ z ∈ integralAdeles R K) : IsUnit c := by
  lift c to integralAdeles R K using by simpa using (h 1).2 (one_mem _)
  refine IsUnit.map (integralAdeles R K).val ?_
  rw [← isUnit_map_iff (integralAdelesEquivPi K), Pi.isUnit_iff]
  intro v
  by_contra hv
  rw [integralAdelesEquivPi_apply] at hv
  rcases eq_or_ne ((c : FiniteAdeleRing R K) v) 0 with h0 | h0
  · -- every `K`-multiple of the adele supported at `v` with component `1` would be integral
    have h1 : single K v 1 = 0 := eq_zero_of_forall_algebraMap_mul_mem_integralAdeles fun x ↦
      (h _).1 (by
        rw [mul_left_comm, ← mul_single v 1 (c : FiniteAdeleRing R K), h0, zero_mul, map_zero,
          mul_zero]
        exact zero_mem _)
    simpa using congr($h1 v)
  · have hz := (h (single K v ((c : FiniteAdeleRing R K) v)⁻¹)).1 (by
      rw [← mul_single, mul_inv_cancel₀ h0]
      exact single_mem_integralAdeles v (one_mem _))
    have hmem := (single_mem_integralAdeles_iff v).1 (mem_integralAdeles.1 hz)
    exact hv (.of_mul_eq_one ⟨_, hmem⟩ (Subtype.ext (by simp [mul_inv_cancel₀ h0])))

end IsDedekindDomain.FiniteAdeleRing
