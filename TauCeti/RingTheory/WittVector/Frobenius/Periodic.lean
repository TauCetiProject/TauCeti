/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.RingTheory.WittVector.Frobenius
public import TauCeti.RingTheory.Localization.Away.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.WittVector.Domain
import Mathlib.RingTheory.WittVector.Identities
import TauCeti.RingTheory.WittVector.Ideal.Basic

/-!
# Periodic points of the Frobenius on Witt vectors

Let `k → K` be a homomorphism from a separably closed field `k` to a domain `K` of characteristic
`p`. The Frobenius of `W(K)` raises every Witt coordinate to its `p`-th power, so the coordinates of
a Witt vector which is fixed by the `N`-th iterate of the Frobenius, `N ≥ 1`, are roots of the
separable polynomial `X ^ (p ^ N) - X`. This polynomial splits over `k`. So the Witt vectors over
`K` which are periodic under the Frobenius come from `W(k)`, and the periodic elements of
`W(K)[1/p]` come from `W(k)[1/p]`.

This is used to compare isocrystals over `k` and over `K`: a homomorphism between isocrystals is
determined by its values on vectors which are fixed by a power of the Frobenius, up to a twist.

## Main results

* `WittVector.periodicPts_frobenius_subset_range_map`: the periodic points of the Frobenius of
  `W(K)` lie in `W(k)`.
* `WittVector.periodicPts_awayNatCastMap_frobenius_pow_subset_range`: the periodic points of a
  nontrivial power of the Frobenius of `W(K)[1/p]` lie in `W(k)[1/p]`.
-/

public section

open Function Polynomial

namespace WittVector

variable {p : ℕ} [Fact p.Prime] {k K : Type*} [Field k] [IsSepClosed k] [CommRing K] [IsDomain K]
  [CharP K p] (i : k →+* K)

/-- Let `k → K` be a homomorphism from a separably closed field to a domain of characteristic `p`.
Every Witt vector over `K` which is periodic under the Frobenius comes from `W(k)`. -/
theorem periodicPts_frobenius_subset_range_map :
    periodicPts (frobenius : WittVector p K → WittVector p K) ⊆ Set.range (map i) := by
  rintro y ⟨N, hN, hy⟩
  have : CharP k p := (i.charP_iff i.injective p).2 ‹_›
  refine (mem_range_map_iff i y).2 fun j ↦
    (IsSepClosed.splits_of_separable (X ^ p ^ N - X : k[X])
      (galois_poly_separable p _ (dvd_pow_self p hN.ne'))).mem_range_of_isRoot
      (X_pow_sub_X_ne_zero (Nat.one_lt_pow hN.ne' (Fact.out : p.Prime).one_lt)) ?_
  simpa [iterate_frobenius_coeff, sub_eq_zero] using congrArg (coeff · j) hy

/-- Let `k → K` be a homomorphism from a separably closed field to a domain of characteristic `p`.
Every element of `W(K)[1/p]` which is periodic under the `r`-th power of the Frobenius, `r ≠ 0`,
comes from `W(k)[1/p]`. -/
theorem periodicPts_awayNatCastMap_frobenius_pow_subset_range {r : ℕ} (hr : r ≠ 0) :
    periodicPts (Localization.awayNatCastMap p ((frobenius : WittVector p K →+* _) ^ r)) ⊆
      Set.range (Localization.awayNatCastMap p (map i)) := by
  rintro x ⟨m, hm, hx⟩
  set φ := (frobenius : WittVector p K →+* _) ^ r
  obtain ⟨n, y, hy⟩ := IsLocalization.Away.surj (p : WittVector p K) x
  -- `y = x p ^ n` is periodic as well
  have hsemi : Semiconj (algebraMap (WittVector p K) (Localization.Away (p : WittVector p K))) φ
      (Localization.awayNatCastMap p φ) := fun z ↦
    (Localization.awayNatCastMap_algebraMap p φ z).symm
  have hpy : φ^[m] y = y := by
    have hinj : Injective (algebraMap (WittVector p K) (Localization.Away (p : WittVector p K))) :=
      IsLocalization.injective _ <| powers_le_nonZeroDivisors_of_noZeroDivisors
        (WittVector.p_ne_zero p K)
    apply hinj
    rw [hsemi.iterate_right m y, ← hy, iterate_map_mul, hx.eq, iterate_map_pow, map_natCast,
      iterate_fixed (map_natCast _ p)]
  obtain ⟨z, rfl⟩ := periodicPts_frobenius_subset_range_map (p := p) i <|
    mk_mem_periodicPts (x := y) (n := r * m) (by positivity) <| by
      rw [IsPeriodicPt, IsFixedPt, iterate_mul, ← RingHom.coe_pow, hpy]
  have hu := (IsLocalization.Away.algebraMap_isUnit
    (S := Localization.Away (p : WittVector p k)) (p : WittVector p k)).pow n
  obtain ⟨c, hc⟩ := hu.dvd (a := algebraMap _ _ z)
  refine ⟨c, (((IsLocalization.Away.algebraMap_isUnit
    (S := Localization.Away (p : WittVector p K)) (p : WittVector p K)).pow n).mul_right_cancel ?_)⟩
  rw [hy, ← Localization.awayNatCastMap_algebraMap, hc]
  simp [mul_comm]

end WittVector
