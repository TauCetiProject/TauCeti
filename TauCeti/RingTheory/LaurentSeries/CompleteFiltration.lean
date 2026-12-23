/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Submodule.CompleteFiltration
public import TauCeti.RingTheory.LaurentSeries.Lattice

/-!
# Solving equations in Laurent series term by term

The lattices `U_a(V) ⊇ U_(a+1)(V) ⊇ ⋯` of Laurent series whose coefficients vanish below `a`,
`a + 1`, … form a complete separated filtration: a sequence of series whose consecutive
differences have higher and higher order converges coefficientwise. So a linear operator `T`
that shifts the order by a fixed amount and hits every leading coefficient is surjective between
the corresponding lattices: `T f = g` is solved one coefficient at a time. Over a field of
characteristic zero, nonzero linear differential operators with Laurent series coefficients, acting
on series of large order, are of this kind; in characteristic `p` the derivative is not, since its
image has no `Xᵖ⁻¹` terms.

## Main statements

* `TauCeti.LaurentSeries.isCompleteFiltration_lattice`: the filtration `n ↦ U_(a+n)(V)` is complete
  and separated.
* `TauCeti.LaurentSeries.surjOn_lattice`: an operator which maps `U_(a+n)` to `U_(b+n)` and
  reaches every coefficient at `b + n` from a monomial at `a + n` maps `U_a` onto `U_b`.
-/

public section

open HahnSeries

namespace TauCeti.LaurentSeries

variable {R V W : Type*} [Ring R] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

variable (R V) in
/-- The lattices `U_a(V) ⊇ U_(a+1)(V) ⊇ ⋯` form a complete separated filtration of the Laurent
series with coefficients in `V`. -/
theorem isCompleteFiltration_lattice (a : ℤ) :
    IsCompleteFiltration fun n : ℕ ↦ lattice R V (a + n) where
  antitone _ _ h := lattice_antitone (by lia)
  eq_zero_of_forall_mem f hf := by
    ext n
    exact coeff_eq_zero_of_mem_lattice (hf (n + 1 - a).toNat) (by lia)
  exists_limit x hx := by
    -- The coefficient at `m` no longer changes from the step `(m + 1 - a).toNat` on.
    have hstep {n : ℕ} {m : ℤ} (hm : m < a + n) (l : ℕ) (hl : n ≤ l) :
        (x l).coeff m = (x n).coeff m := by
      induction l, hl using Nat.le_induction with
      | base => rfl
      | succ l hl ih =>
        rw [← ih, ← sub_eq_zero, ← coeff_sub]
        exact coeff_eq_zero_of_mem_lattice (hx l) (by lia)
    let L : HahnSeries ℤ V := ofSuppBddBelow (fun m ↦ (x (m + 1 - a).toNat).coeff m) <| by
      refine ⟨min a (x 0).order, fun m hm ↦ ?_⟩
      contrapose! hm
      rw [Function.notMem_support, hstep (n := 0) (by lia) _ (Nat.zero_le _)]
      exact coeff_eq_zero_of_lt_order (by lia)
    refine ⟨L, fun n ↦ mem_lattice_iff.2 fun m hm ↦ ?_⟩
    have hL : L.coeff m = (x (m + 1 - a).toNat).coeff m :=
      congr_fun coeff_ofSuppBddBelow m
    rw [coeff_sub, hL, sub_eq_zero]
    exact (hstep (by lia) n (by lia)).symm

/-- **Solving an equation term by term.** Let `T` be a linear operator on Laurent series which maps
`U_(a+n)(V)` to `U_(b+n)(W)` for every `n`, such that every `w` is the coefficient at `b + n` of
the image of some monomial at `a + n`. Then `T` maps `U_a(V)` onto `U_b(W)`. -/
theorem surjOn_lattice {a b : ℤ} (T : HahnSeries ℤ V →ₗ[R] HahnSeries ℤ W)
    (hT : ∀ n : ℕ, ∀ f ∈ lattice R V (a + n), T f ∈ lattice R W (b + n))
    (hcoeff : ∀ (n : ℕ) (w : W), ∃ v : V, (T (single (a + n) v)).coeff (b + n) = w) :
    Set.SurjOn T (lattice R V a) (lattice R W b) := by
  have h := (isCompleteFiltration_lattice R V a).surjOn
    (isCompleteFiltration_lattice R W b).eq_zero_of_forall_mem T
    (fun n ↦ Submodule.map_le_iff_le_comap.2 (hT n)) fun n z hz ↦ by
      obtain ⟨v, hv⟩ := hcoeff n (z.coeff (b + n))
      have hv' := single_mem_lattice (R := R) (le_refl (a + (n : ℤ))) v
      refine ⟨single (a + n) v, hv', ?_⟩
      rw [Nat.cast_add_one, ← add_assoc,
        mem_lattice_add_one_iff (Submodule.sub_mem _ hz (hT n _ hv')), coeff_sub, hv, sub_self]
  simpa using h

end TauCeti.LaurentSeries
