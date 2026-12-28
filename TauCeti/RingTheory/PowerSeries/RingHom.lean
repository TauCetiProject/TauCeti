/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.Jacobson.Ideal
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.RingTheory.PowerSeries.Inverse
import TauCeti.RingTheory.Jacobson.Basic

/-!
# Ring homomorphisms out of a power series ring

Let `ψ : R⟦X⟧ →+* S` be a ring homomorphism between commutative rings, not assumed continuous for
any topology. Two properties of `ψ` are read off from its restriction to the constants and from the
element `ψ X`: which elements lie in its range, by successive approximation modulo the powers of
`ψ X`, and whether it is local.

## Main results

* `PowerSeries.subset_range_of_forall_exists_eq_add_mul`: if `S` is Hausdorff for the `ψ X`-adic
  filtration and every element of `s ⊆ S` is the image of a constant up to `ψ X` times an element of
  `s`, then `s` lies in the range of `ψ`.
* `PowerSeries.isLocalHom_of_comp_C`: `ψ` is local if it is local on the constants and `ψ X` lies in
  the Jacobson radical.
-/

public section

namespace PowerSeries

variable {R S : Type*} [CommRing R] [CommRing S]

/-- **Successive approximation by power series.** Let `ψ : R⟦X⟧ →+* S` be a ring homomorphism with
`S` Hausdorff for the `ψ X`-adic filtration. If every element of a subset `s ⊆ S` is, up to
`ψ X` times an element of `s`, the image of a constant, then `s` lies in the range of `ψ`. Neither
completeness of `S` nor continuity of `ψ` is assumed. -/
theorem subset_range_of_forall_exists_eq_add_mul (ψ : R⟦X⟧ →+* S)
    [IsHausdorff (Ideal.span {ψ X}) S] {s : Set S}
    (h : ∀ x ∈ s, ∃ r, ∃ y ∈ s, x = ψ (C r) + ψ X * y) : s ⊆ Set.range ψ := by
  choose! r y hy hx using h
  intro x hxs
  have hmem (n : ℕ) : y^[n] x ∈ s := (Set.MapsTo.iterate hy n) hxs
  -- `g m` is the expansion of the `m`-th remainder `y^[m] x`.
  let g (m : ℕ) : R⟦X⟧ := mk fun n ↦ r (y^[m + n] x)
  have hg (m : ℕ) : g m = C (r (y^[m] x)) + X * g (m + 1) := by
    ext (_ | n) <;> simp [g, coeff_succ_X_mul, add_assoc, add_comm 1]
  have hsub (n m : ℕ) : y^[m] x - ψ (g m) ∈ Ideal.span {ψ X} ^ n := by
    induction n generalizing m with
    | zero => simp
    | succ n ih =>
      have hstep : y^[m] x - ψ (g m) = ψ X * (y^[m + 1] x - ψ (g (m + 1))) := by
        rw [hg m, map_add, map_mul, Function.iterate_succ_apply']
        linear_combination hx _ (hmem m)
      rw [hstep, pow_succ']
      exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) (ih (m + 1))
  refine ⟨g 0, (sub_eq_zero.mp (IsHausdorff.haus ‹_› _ fun n ↦ ?_)).symm⟩
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
  exact hsub n 0

/-- A ring homomorphism out of `R⟦X⟧` is local when it is local on the constants and sends `X` into
the Jacobson radical. No continuity is assumed. -/
theorem isLocalHom_of_comp_C (ψ : R⟦X⟧ →+* S) [IsLocalHom (ψ.comp C)]
    (hX : ψ X ∈ Ring.jacobson S) : IsLocalHom ψ where
  map_nonunit g hg := by
    rw [eq_X_mul_shift_add_const g, map_add, map_mul, add_comm,
      TauCeti.Ring.isUnit_add_iff_of_mem_jacobson (Ideal.mul_mem_right _ _ hX)] at hg
    exact isUnit_iff_constantCoeff.mpr (isUnit_of_map_unit (ψ.comp C) _ hg)

end PowerSeries
