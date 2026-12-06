/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.MulChar.Basic
public import TauCeti.RepresentationTheory.GroupAlgebra.CharIdempotent

/-!
# Determinant-weighted hyperplane sums in rank one

The invertible rank-one updates `1 + u * r` at a residue field are all the units when `r ≠ 0`
and just the identity when `r = 0`. On the trivial-character projection the update matrices
act trivially, so only their character weights remain. In a product of residue fields, one active
coordinate with a nontrivial character suffices for cancellation.

This is the rank-one vanishing of `New.Rows.hyperplaneSum_apply_eq_zero_of_rank_one` in
`New/OneLift/FalseLifts/PeriodsOfFalseLifts.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh).
-/

public section

open MonoidAlgebra

namespace TauCeti

variable {ι R : Type*} [Fintype ι] [CommRing R]
variable {k : ι → Type*} [∀ i, Field (k i)] [∀ i, Fintype (k i)]

open Classical in
/-- The product of the rank-one weighted hyperplane sums acts on the trivial-character
projection by the product of its scalar character sums. At a zero row the scalar is `1`,
because only the identity matrix occurs, counted once. -/
theorem prod_rankOneHyperplaneSum_mul_charIdempotent_one
    (χ : ∀ i, MulChar (k i) R) (row : ∀ i, k i) :
    (∏ i : ι, ∑ a : (k i)ˣ with ∃ u : k i, a.val = 1 + u * row i,
      (χ i)⁻¹ (a : k i) • of R (∀ j, (k j)ˣ) (Pi.mulSingle i a)) *
      charIdempotent (1 : (∀ j, (k j)ˣ) →* Rˣ) =
    (∏ i : ι, if row i = 0 then 1 else ∑ a : k i, (χ i)⁻¹ a) •
      charIdempotent (1 : (∀ j, (k j)ˣ) →* Rˣ) := by
  let e := charIdempotent (1 : (∀ j, (k j)ˣ) →* Rˣ)
  let A (i : ι) := ∑ a : (k i)ˣ with ∃ u : k i, a.val = 1 + u * row i,
    (χ i)⁻¹ (a : k i) • of R (∀ j, (k j)ˣ) (Pi.mulSingle i a)
  let c (i : ι) := if row i = 0 then 1 else ∑ a : k i, (χ i)⁻¹ a
  have hlocal (i : ι) : A i * e = c i • e := by
    dsimp only [A]
    rw [Finset.sum_mul]
    simp only [smul_mul_assoc, of_apply, e, single_mul_charIdempotent, MonoidHom.one_apply,
      Units.val_one, one_smul, ← Finset.sum_smul]
    congr 1
    by_cases h : row i = 0
    · simp [c, h, Finset.filter_eq']
    · have hmem (a : (k i)ˣ) : ∃ u : k i, (a : k i) = 1 + u * row i := by
        refine ⟨((a : k i) - 1) / row i, ?_⟩
        rw [div_mul_cancel₀ _ h]
        ring
      simp only [c, h, ite_false, Finset.filter_true_of_mem fun a _ ↦ hmem a]
      simpa only [mul_one] using (((χ i)⁻¹).sum_mul_eq_sum_units (fun _ ↦ 1)).symm
  suffices ∀ s : Finset ι, (∏ i ∈ s, A i) * e = (∏ i ∈ s, c i) • e from this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, mul_assoc, ih,
      mul_smul_comm, hlocal, smul_smul, mul_comm (c i)]

open Classical in
/-- A nonzero rank-one row at a coordinate with nontrivial determinant character makes the
product of the weighted hyperplane sums annihilate the trivial-character projection. Other
coordinates can have zero rows or trivial characters. -/
theorem prod_rankOneHyperplaneSum_mul_charIdempotent_one_eq_zero [IsDomain R]
    (χ : ∀ i, MulChar (k i) R) (row : ∀ i, k i) {i : ι} (hrow : row i ≠ 0) (hχ : χ i ≠ 1) :
    (∏ j : ι, ∑ a : (k j)ˣ with ∃ u : k j, a.val = 1 + u * row j,
      (χ j)⁻¹ (a : k j) • of R (∀ l, (k l)ˣ) (Pi.mulSingle j a)) *
      charIdempotent (1 : (∀ j, (k j)ˣ) →* Rˣ) = 0 := by
  rw [prod_rankOneHyperplaneSum_mul_charIdempotent_one]
  have hzero : (if row i = 0 then 1 else ∑ a : k i, (χ i)⁻¹ a) = 0 := by
    rw [ite_eq_right hrow]
    exact MulChar.sum_eq_zero_of_ne_one (by simpa using hχ)
  rw [Finset.prod_eq_zero (Finset.mem_univ i) hzero, zero_smul]

end TauCeti
