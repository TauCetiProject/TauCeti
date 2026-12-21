/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Order.Fin.Basic
public import Mathlib.Order.Monotone.Defs
import Mathlib.Data.List.Sort
import TauCeti.RingTheory.Polynomial.PrescribedPowerSums

/-!
# The power-sum map on tuples

The *power-sum map* `TauCeti.powerSum M` sends a tuple `x : Fin M → R` to its first `M` power
sums, `(∑ i, x i, ∑ i, x i ^ 2, …, ∑ i, x i ^ M)`, the values at `x` of the power-sum symmetric
polynomials `MvPolynomial.psum` of degrees `1, …, M`. It is invariant under permuting the
coordinates of `x`, and in characteristic zero it separates the orbits: two tuples have the same
power sums exactly when they have the same multiset of coordinates, by Newton's identities
(`Multiset.eq_of_sum_map_pow_eq`).

## Main definitions

* `TauCeti.powerSum M x`: the power sums `∑ i, x i ^ (q + 1)` of `x : Fin M → R`, `q : Fin M`.

## Main results

* `TauCeti.powerSum_comp_perm`: the power sums are invariant under permuting the coordinates.
* `TauCeti.powerSum_eq_powerSum_iff`: over a domain of characteristic zero, two tuples have the
  same power sums if and only if they have the same multiset of coordinates.
* `TauCeti.injOn_powerSum_monotone`: hence the power-sum map is injective on nondecreasing tuples.
-/

public section

namespace TauCeti

section CommSemiring

variable {R : Type*} [CommSemiring R] {M : ℕ}

/-- The **power-sum map** on `M`-tuples: coordinate `q : Fin M` of `powerSum M x` is the power sum
`∑ i, x i ^ (q + 1)`, so `powerSum M x = (∑ i, x i, ∑ i, x i ^ 2, …, ∑ i, x i ^ M)`. -/
def powerSum (M : ℕ) (x : Fin M → R) : Fin M → R :=
  fun q => ∑ i, x i ^ ((q : ℕ) + 1)

@[simp]
theorem powerSum_apply (x : Fin M → R) (q : Fin M) :
    powerSum M x q = ∑ i, x i ^ ((q : ℕ) + 1) :=
  (rfl)

/-- Each power sum of a tuple is the power sum of its multiset of coordinates. -/
theorem powerSum_apply_eq_sum_map (x : Fin M → R) (q : Fin M) :
    powerSum M x q = ((Finset.univ.val.map x).map (· ^ ((q : ℕ) + 1))).sum := by
  simp only [powerSum_apply, Finset.sum_eq_multiset_sum, Multiset.map_map, Function.comp_def]

/-- The power sums of a tuple are invariant under permuting its coordinates. -/
@[simp]
theorem powerSum_comp_perm (x : Fin M → R) (σ : Equiv.Perm (Fin M)) :
    powerSum M (x ∘ σ) = powerSum M x :=
  funext fun q => Equiv.sum_comp σ fun i => x i ^ ((q : ℕ) + 1)

end CommSemiring

section Domain

variable {K : Type*} [CommRing K] [IsDomain K] [CharZero K] {M : ℕ}

/-- Over a domain of characteristic zero, two `M`-tuples have the same power sums if and only if
they have the same multiset of coordinates. -/
theorem powerSum_eq_powerSum_iff {x y : Fin M → K} :
    powerSum M x = powerSum M y ↔ Finset.univ.val.map x = Finset.univ.val.map y := by
  refine ⟨fun h => Multiset.eq_of_sum_map_pow_eq (by simp) fun k hk hkM => ?_,
    fun h => funext fun q => by rw [powerSum_apply_eq_sum_map, powerSum_apply_eq_sum_map, h]⟩
  simp only [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin] at hkM
  have hq := congrFun h ⟨k - 1, by omega⟩
  rwa [powerSum_apply_eq_sum_map, powerSum_apply_eq_sum_map, Nat.sub_add_cancel hk] at hq

/-- Over a domain of characteristic zero with any partial order, the power-sum map is injective
on the nondecreasing tuples. -/
theorem injOn_powerSum_monotone [PartialOrder K] :
    Set.InjOn (powerSum M) {x : Fin M → K | Monotone x} := by
  intro x hx y hy h
  rw [powerSum_eq_powerSum_iff, Fin.univ_val_map, Fin.univ_val_map, Multiset.coe_eq_coe] at h
  exact List.ofFn_injective (h.eq_of_sortedLE hx.sortedLE_ofFn hy.sortedLE_ofFn)

end Domain

end TauCeti
