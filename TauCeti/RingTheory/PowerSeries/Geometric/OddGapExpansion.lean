/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.RingTheory.PowerSeries.PiTopology
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.UniformSpace.DiscreteUniformity
import TauCeti.Data.Nat.OddGap

/-!
# Odd gap expansion of a Frobenius power series

`PowerSeries.hasSum_odd_frobenius_couplings` expands the `(p + 1)`-st power of
`X + X^(p^2) + X^(p^4) + ⋯` in characteristic `p`. Each term is indexed by the
smaller of two Frobenius indices and their odd difference. This is the monomial
expansion used for the exponent of a CM theta function at an inert prime.

The expansion follows the mathematical identity used in
`New.CMLattice.exists_eq_exponentSeries_dvd_sub_tsum_of_inert` in
`grh/src/New/Derivatives/FormalGroup/Exponent.lean` of
[lsernau/grh-lean][reference] (Apache 2.0, Copyright 2026 Anthropic, PBC).
We use Mathlib's coefficientwise summation and binomial identity in prime characteristic
and Tau Ceti's `Nat.oddGapEquiv`.

[reference]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open scoped PowerSeries.WithPiTopology

namespace PowerSeries

/-- Monomials whose degrees have finite fibres form a summable family in the
coefficientwise topology. -/
theorem summable_X_pow_of_finite_fibers {R ι : Type*} [Semiring R] [TopologicalSpace R]
    {d : ι → ℕ} (hd : ∀ n, {i | d i = n}.Finite) :
    Summable fun i ↦ (X : R⟦X⟧) ^ d i := by
  rw [WithPiTopology.summable_iff_summable_coeff]
  intro n
  apply summable_of_hasFiniteSupport
  refine (hd n).subset fun i hi ↦ ?_
  by_contra h
  exact hi ((coeff_X_pow n (d i)).trans (ite_eq_right (Ne.symm h)))

open Classical in
/-- If degrees are distinct, the sum of the corresponding monomials has coefficient
one at each of those degrees and zero elsewhere. -/
theorem hasSum_X_pow_mk_range {R ι : Type*} [Semiring R] [TopologicalSpace R]
    {d : ι → ℕ} (hd : Function.Injective d) :
    HasSum (fun i ↦ (X : R⟦X⟧) ^ d i) (mk fun n ↦ if n ∈ Set.range d then 1 else 0) := by
  rw [WithPiTopology.hasSum_iff_hasSum_coeff]
  intro n
  simp only [coeff_mk, coeff_X_pow]
  by_cases hn : n ∈ Set.range d
  · obtain ⟨i, rfl⟩ := hn
    rw [ite_eq_left (Set.mem_range_self i)]
    convert hasSum_ite_eq i (1 : R) using 1
    ext j
    simp only [hd.eq_iff, eq_comm]
  · rw [ite_eq_right hn]
    convert hasSum_zero using 1
    ext i
    exact ite_eq_right (fun h ↦ hn ⟨i, h.symm⟩)

open Classical in
/-- Over a semiring of prime characteristic `p`, the `(p + 1)`-st power
of the series with monomials `X ^ (p ^ (2 * j))` is the sum of
`(X ^ (p ^ e) * X) ^ (p ^ j)` over odd `e` and all `j`. -/
theorem hasSum_odd_frobenius_couplings {R : Type*} [Semiring R] [TopologicalSpace R]
    {p : ℕ} [Fact p.Prime] [CharP R p] :
    HasSum (fun x : {e : ℕ // Odd e} × ℕ ↦ ((X : R⟦X⟧) ^ p ^ x.1.val * X) ^ p ^ x.2)
      (mk (fun n ↦ if n ∈ Set.range (fun j : ℕ ↦ p ^ (2 * j)) then 1 else 0) ^ (p + 1)) := by
  let Y : R⟦X⟧ := mk fun n ↦ if n ∈ Set.range (fun j : ℕ ↦ p ^ (2 * j)) then 1 else 0
  let term (x : {e : ℕ // Odd e} × ℕ) : R⟦X⟧ := (X ^ p ^ x.1.val * X) ^ p ^ x.2
  -- Prove coefficientwise convergence first with discrete coefficients, where we can
  -- multiply the sums, and then pass to the given topology.
  suffices h : @HasSum _ _ _ (@WithPiTopology.instTopologicalSpace R ⊥)
      term (Y ^ (p + 1)) (SummationFilter.unconditional _) by
    refine (WithPiTopology.hasSum_iff_hasSum_coeff R).mpr fun n ↦ ?_
    have hn := (@WithPiTopology.hasSum_iff_hasSum_coeff R ⊥ _ _ _ _).mp h n
    simpa only [AddMonoidHom.coe_id, Function.id_comp, id_eq] using
      @HasSum.map R _ R _ ⊥ _ _ _ _ ‹TopologicalSpace R› hn _ _ _
        (AddMonoidHom.id R) (continuous_id_of_le bot_le)
  let : UniformSpace R := ⊥
  let : TopologicalSpace R := (inferInstance : UniformSpace R).toTopologicalSpace
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have heven : HasSum (fun j : ℕ ↦ (X : R⟦X⟧) ^ p ^ (2 * j)) Y := by
    apply hasSum_X_pow_mk_range
    exact (Nat.pow_right_injective hp).comp (fun a b h ↦ by lia)
  have : CharP R⟦X⟧ p := charP_of_injective_ringHom C_injective p
  have hodd : HasSum (fun j : ℕ ↦ (X : R⟦X⟧) ^ p ^ (2 * j + 1)) (Y ^ p) := by
    have hfin (s : Finset ℕ) :
        (∑ j ∈ s, (X : R⟦X⟧) ^ p ^ (2 * j)) ^ p =
          ∑ j ∈ s, (X : R⟦X⟧) ^ p ^ (2 * j + 1) := by
      induction s using Finset.induction_on with
      | empty => simp only [Finset.sum_empty, zero_pow (by lia : p ≠ 0)]
      | insert i s hi ih =>
        have hcomm := Commute.sum_right s (fun j ↦ (X : R⟦X⟧) ^ p ^ (2 * j))
          (X ^ p ^ (2 * i)) fun j _ ↦ (Commute.refl (X : R⟦X⟧)).pow_pow _ _
        rw [Finset.sum_insert hi, add_pow_char_of_commute p hcomm, ih, Finset.sum_insert hi]
        rw [← pow_mul, ← pow_succ]
    -- Pass the finite-sum identity to the limit; the power map is not additive on all series.
    simpa only [HasSum, Function.comp_def, hfin] using ((continuous_pow p).tendsto Y).comp heven
  have hpair (n : ℕ) :
      {x : ℕ × ℕ | p ^ (2 * x.1 + 1) + p ^ (2 * x.2) = n}.Finite := by
    refine ((Set.finite_Iic n).prod (Set.finite_Iic n)).subset ?_
    rintro ⟨i, j⟩ h
    have hi := Nat.lt_pow_self (n := 2 * i + 1) hp
    have hj := Nat.lt_pow_self (n := 2 * j) hp
    have heq : p ^ (2 * i + 1) + p ^ (2 * j) = n := h
    refine ⟨Set.mem_Iic.mpr ?_, Set.mem_Iic.mpr ?_⟩ <;> lia
  have hprod := hodd.mul heven (by
    simpa only [← pow_add] using summable_X_pow_of_finite_fibers (R := R) hpair)
  have hgap := (Nat.oddGapEquiv.hasSum_iff).mpr hprod
  simpa only [Function.comp_def, term, ← pow_add, Nat.oddGapEquiv_pow_add, ← pow_succ,
    ← pow_mul] using hgap

end PowerSeries
