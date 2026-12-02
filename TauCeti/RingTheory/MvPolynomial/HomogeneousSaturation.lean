/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Noetherian.Defs

import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Noetherian.Basic
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Cancellation and saturation for homogeneous spans in high degree

For any commutative semiring `k`, commutative `k`-algebra `F`, and family `x : ι → F`, the `m`-th
power `Submodule.span k (Set.range x) ^ m` is the image of the degree-`m` homogeneous polynomials in
`MvPolynomial ι k` under `MvPolynomial.aeval x`
(`TauCeti.map_homogeneousSubmodule_aeval_eq_span_range_pow`).

When `k` is a Noetherian commutative ring, `ι` is finite, and
`(1 : F) ∈ Submodule.span k (Set.range x)`, we prove that for all sufficiently large degrees
`D : ℕ`:
* **Cancellation** (`TauCeti.eventually_mem_span_range_pow_of_mul`): if `f * x j` lies in
  `span k (Set.range x) ^ (D + 1)` for every `j : ι`, then `f` lies in `span k (Set.range x) ^ D`.
* **Saturation** (`TauCeti.eventually_mem_span_range_pow_of_mul_pow`): if for each `i : ι` there
  exists `N : ℕ` with `f * x i ^ N ∈ span k (Set.range x) ^ (D + N)`, then `f` lies in
  `span k (Set.range x) ^ D`.

This is the algebraic saturation lemma underlying Serre's theorem on global sections of high tensor
powers of a very ample line bundle.

## Main results

* `TauCeti.map_homogeneousSubmodule_aeval_eq_span_range_pow`: the image of
  `MvPolynomial.homogeneousSubmodule ι k m` under `MvPolynomial.aeval x` equals
  `Submodule.span k (Set.range x) ^ m`.
* `TauCeti.eventually_mem_span_range_pow_of_mul`: degree-`1` cancellation for
  `Submodule.span k (Set.range x) ^ D` for all sufficiently large `D`.
* `TauCeti.eventually_mem_span_range_pow_of_mul_pow`: arbitrary-power saturation for
  `Submodule.span k (Set.range x) ^ D` for all sufficiently large `D`.

## Provenance

Adapted from `eventually_mem_formSpan_of_mul` and `eventually_mem_formSpan_of_mul_pow` in
`src/Lib/General/Geometry/SerreTheorem.lean` (and
`New.ThetaTori.map_homogeneousSubmodule_eq_formSpan` in
`src/Lib/Shimura/ThetaNormality/NormalGeneration.lean`) of
[grh-lean](https://github.com/lsernau/grh-lean) (commit `72fead1`, Apache 2.0, Copyright 2026
Anthropic, PBC), generalized to independent universes `{k F ι : Type*}`, commutative semirings `F`,
restated directly in terms of `Submodule.span k (Set.range x) ^ D`, and weakened from `x r = 1` to
`(1 : F) ∈ Submodule.span k (Set.range x)`.
-/

public section

open Filter MvPolynomial

namespace TauCeti

/-- The image of the degree-`m` homogeneous polynomials under `MvPolynomial.aeval x` is the `m`-th
power of the submodule spanned by `Set.range x`. -/
theorem map_homogeneousSubmodule_aeval_eq_span_range_pow {k F ι : Type*} [CommSemiring k]
    [CommSemiring F] [Algebra k F] (x : ι → F) (m : ℕ) :
    (MvPolynomial.homogeneousSubmodule ι k m).map (MvPolynomial.aeval x).toLinearMap =
      Submodule.span k (Set.range x) ^ m := by
  induction m with
  | zero =>
    simp [MvPolynomial.homogeneousSubmodule_zero, Submodule.one_eq_span, Submodule.map_span]
  | succ m ih =>
    have h1 : (MvPolynomial.homogeneousSubmodule ι k 1).map (MvPolynomial.aeval x).toLinearMap =
        Submodule.span k (Set.range x) := by
      refine le_antisymm ?_ (Submodule.span_le.2 fun _ ⟨i, hi⟩ ↦
        ⟨X i, isHomogeneous_X k i, by simp [hi]⟩)
      rw [Submodule.map_le_iff_le_comap, MvPolynomial.homogeneousSubmodule_le_iff]
      intro d hd
      obtain ⟨i, rfl⟩ := (Finsupp.sum_eq_one_iff d).1 hd
      exact Submodule.subset_span ⟨i, by simp [aeval_monomial]⟩
    rw [pow_succ, ← ih, ← h1]
    rw [← MvPolynomial.homogeneousSubmodule_one_pow, pow_succ,
      MvPolynomial.homogeneousSubmodule_one_pow, ← Submodule.map_mul]

/-- **High-degree cancellation for homogeneous spans.** Let `k` be a Noetherian commutative ring,
`F` a commutative `k`-algebra (commutative semiring), and `x : ι → F` a finite family whose
`k`-span contains `1`. For all sufficiently large `D : ℕ`, if
`f * x j ∈ span k (Set.range x) ^ (D + 1)` for every `j : ι`, then
`f ∈ span k (Set.range x) ^ D`. -/
theorem eventually_mem_span_range_pow_of_mul {k F ι : Type*} [CommRing k] [IsNoetherianRing k]
    [Finite ι] [CommSemiring F] [Algebra k F] (x : ι → F)
    (h1 : (1 : F) ∈ Submodule.span k (Set.range x)) :
    ∀ᶠ D : ℕ in atTop, ∀ f : F,
      (∀ j : ι, f * x j ∈ Submodule.span k (Set.range x) ^ (D + 1)) →
        f ∈ Submodule.span k (Set.range x) ^ D := by
  let T (n : ℕ) : Submodule k F := Submodule.span k (Set.range x) ^ n
  let φ : MvPolynomial ι k →ₐ[k] Polynomial F := aeval fun i ↦ Polynomial.C (x i) * Polynomial.X
  have hmul {m : ℕ} {g : F} (hg : g ∈ T m) (j : ι) : g * x j ∈ T (m + 1) := by
    dsimp only [T]; rw [pow_succ]; exact Submodule.mul_mem_mul hg (Submodule.subset_span ⟨j, rfl⟩)
  -- `I c` is the ideal of polynomials whose degree-`n` homogeneous value `g` satisfies
  -- `g * x i ∈ T n` for all `i`, and `g ∈ T (n - 1)` whenever `c < n`.
  let I (c : ℕ) : Ideal (MvPolynomial ι k) :=
    { carrier := {p | ∀ n : ℕ,
        (∀ i : ι, (φ p).coeff n * x i ∈ T n) ∧ (c < n → (φ p).coeff n ∈ T (n - 1))}
      add_mem' := by simp_all [add_mul, add_mem]
      zero_mem' := by simp
      smul_mem' q p hp := by
        induction q using MvPolynomial.induction_on with
        | C a => simp_all [Submodule.smul_mem, p.C_mul']
        | add q q' hq hq' => simp_all [add_mul, add_mem]
        | mul_X q j hq =>
          intro n
          have hφ : φ (q * X j * p) = φ (q * p) * Polynomial.C (x j) * Polynomial.X := by
            simp [φ]; ring
          rw [smul_eq_mul, hφ]
          rcases n with _ | n
          · simp
          · rw [Polynomial.coeff_mul_X, Polynomial.coeff_mul_C]
            exact ⟨fun i ↦ hmul ((hq n).1 j) i, fun _ ↦ (hq n).1 j⟩ }
  have hmono : Monotone I := fun c c' hcc' p hp n ↦ ⟨(hp n).1, fun hn ↦ (hp n).2 (hcc'.trans_lt hn)⟩
  obtain ⟨c, hc : ∀ m, c ≤ m → I c = I m⟩ := WellFoundedGT.monotone_chain_condition ⟨I, hmono⟩
  filter_upwards [eventually_ge_atTop c] with D hD f hf
  have hf_mem : f ∈ T (D + 1) := by
    have hmul_span : ∀ y ∈ Submodule.span k (Set.range x), f * y ∈ T (D + 1) := fun y hy ↦ by
      induction hy using Submodule.span_induction with
      | mem _ hy => obtain ⟨j, rfl⟩ := hy; exact hf j
      | zero => simp
      | add y z _ _ hy hz => simpa [mul_add] using add_mem hy hz
      | smul a y _ hy => simpa [mul_smul_comm] using Submodule.smul_mem _ a hy
    simpa using hmul_span 1 h1
  obtain ⟨p, hp_homog, hp_val⟩ :
      ∃ p : MvPolynomial ι k, p.IsHomogeneous (D + 1) ∧ aeval x p = f := by
    simpa [T, ← map_homogeneousSubmodule_aeval_eq_span_range_pow] using hf_mem
  have hp : φ p = Polynomial.C f * Polynomial.X ^ (D + 1) := by
    simpa [φ, hp_val] using hp_homog.aeval_C_mul_X x
  have hp_mem : p ∈ I (D + 1) := fun n ↦ by
    obtain rfl | hn := eq_or_ne n (D + 1) <;> simp [T, *]
  rw [← hc (D + 1) (by omega)] at hp_mem
  simpa [hp, Polynomial.coeff_C_mul_X_pow] using (hp_mem (D + 1)).2 (by omega)

/-- **High-degree saturation for homogeneous spans.** Let `k` be a Noetherian commutative ring,
`F` a commutative `k`-algebra (commutative semiring), and `x : ι → F` a finite family whose
`k`-span contains `1`. For all sufficiently large `D : ℕ`, if for each `i : ι` there exists `N : ℕ`
such that `f * x i ^ N ∈ span k (Set.range x) ^ (D + N)`, then `f ∈ span k (Set.range x) ^ D`. -/
theorem eventually_mem_span_range_pow_of_mul_pow {k F ι : Type*} [CommRing k] [IsNoetherianRing k]
    [Finite ι] [CommSemiring F] [Algebra k F] (x : ι → F)
    (h1 : (1 : F) ∈ Submodule.span k (Set.range x)) :
    ∀ᶠ D : ℕ in atTop, ∀ f : F,
      (∀ i : ι, ∃ N : ℕ, f * x i ^ N ∈ Submodule.span k (Set.range x) ^ (D + N)) →
        f ∈ Submodule.span k (Set.range x) ^ D := by
  classical
  cases nonempty_fintype ι
  have hmul {m : ℕ} {g : F} (hg : g ∈ Submodule.span k (Set.range x) ^ m) (j : ι) :
      g * x j ∈ Submodule.span k (Set.range x) ^ (m + 1) := by
    rw [pow_succ]
    exact Submodule.mul_mem_mul hg (Submodule.subset_span ⟨j, rfl⟩)
  obtain ⟨c, cancel⟩ := eventually_atTop.1 (eventually_mem_span_range_pow_of_mul x h1)
  refine eventually_atTop.2 ⟨c, fun D hD f hf ↦ ?_⟩
  choose N hN using hf
  generalize hM : ∑ i : ι, N i = M
  induction M generalizing D f N with
  | zero =>
    refine cancel D hD f fun j ↦ ?_
    have hj : N j = 0 := by
      have hle : N j ≤ ∑ i : ι, N i :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
      omega
    simpa [hj] using hmul (hN j) j
  | succ M ih =>
    refine cancel D hD f fun j ↦ ?_
    rcases h_exp : N j with _ | n
    · simpa [h_exp] using hmul (hN j) j
    · refine ih (D + 1) (by omega) (f * x j) (Function.update N j n) (fun i ↦ ?_) ?_
      · obtain rfl | hij := eq_or_ne i j
        · rw [Function.update_self, mul_assoc, ← pow_succ']
          rw [add_right_comm, add_assoc, ← h_exp]
          exact hN i
        · rw [Function.update_of_ne hij, mul_right_comm, add_right_comm]
          exact hmul (hN i) j
      · have hsum := Finset.add_sum_erase Finset.univ (Function.update N j n) (Finset.mem_univ j)
        have hsum' := Finset.add_sum_erase Finset.univ N (Finset.mem_univ j)
        have herase : ∑ i ∈ Finset.univ.erase j, Function.update N j n i =
            ∑ i ∈ Finset.univ.erase j, N i :=
          Finset.sum_congr rfl fun i hi ↦ Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
        rw [Function.update_self, herase] at hsum
        omega

end TauCeti
