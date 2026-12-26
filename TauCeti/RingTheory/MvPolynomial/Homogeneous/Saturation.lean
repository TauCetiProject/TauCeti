/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Noetherian.Defs

import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Polynomial.Basic
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic

/-!
# Cancellation and saturation for homogeneous spans in high degree

Let `k` be a Noetherian commutative ring, `F` a commutative `k`-algebra (commutative semiring),
and `x : ι → F` a finite family whose `k`-linear span contains `1`. By
`TauCeti.map_homogeneousSubmodule_aeval_eq_span_range_pow` in
`TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic`, the `m`-th power
`Submodule.span k (Set.range x) ^ m` is the image of the degree-`m` homogeneous polynomials in
`MvPolynomial ι k` under `MvPolynomial.aeval x`.

We prove that for all sufficiently large degrees `D : ℕ`:
* **Cancellation** (`TauCeti.eventually_mem_span_range_pow_of_mul`): if `f * x j` lies in
  `span k (Set.range x) ^ (D + 1)` for every `j : ι`, then `f` lies in `span k (Set.range x) ^ D`.
* **Saturation** (`TauCeti.eventually_mem_span_range_pow_of_mul_pow`): if for each `i : ι` there
  exists `N : ℕ` with `f * x i ^ N ∈ span k (Set.range x) ^ (D + N)`, then `f` lies in
  `span k (Set.range x) ^ D`.

This is the algebraic saturation lemma underlying Serre's theorem on global sections of high tensor
powers of a very ample line bundle. For a finitely generated homogeneous ideal,
`Ideal.exists_forall_le_iff_homogeneous_mem_of_coordinate_power` also reduces containment in an
ideal closed under coordinate-power cancellation to its forms in one sufficiently large degree.

## Main results

* `TauCeti.eventually_mem_span_range_pow_of_mul`: degree-`1` cancellation for
  `Submodule.span k (Set.range x) ^ D` for all sufficiently large `D`.
* `TauCeti.eventually_mem_span_range_pow_of_mul_pow`: arbitrary-power saturation for
  `Submodule.span k (Set.range x) ^ D` for all sufficiently large `D`.

## Provenance

Adapted from `eventually_mem_formSpan_of_mul` and `eventually_mem_formSpan_of_mul_pow` in
`src/Lib/General/Geometry/SerreTheorem.lean` of [grh-lean](https://github.com/lsernau/grh-lean)
(commit `72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC), generalized to independent universes
`{k F ι : Type*}`, commutative semirings `F`, restated directly in terms of
`Submodule.span k (Set.range x) ^ D`, and weakened from `x r = 1` to
`(1 : F) ∈ Submodule.span k (Set.range x)`.
-/

public section

open Filter MvPolynomial

namespace TauCeti

private theorem mul_mem_span_range_pow_succ {k F ι : Type*} [CommSemiring k] [CommSemiring F]
    [Algebra k F] {x : ι → F} {m : ℕ} {g : F}
    (hg : g ∈ Submodule.span k (Set.range x) ^ m) (j : ι) :
    g * x j ∈ Submodule.span k (Set.range x) ^ (m + 1) := by
  rw [pow_succ]
  exact Submodule.mul_mem_mul hg (Submodule.subset_span ⟨j, rfl⟩)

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
            exact ⟨fun i ↦ mul_mem_span_range_pow_succ ((hq n).1 j) i, fun _ ↦ (hq n).1 j⟩ }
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
    obtain rfl | hn := eq_or_ne n (D + 1)
    · simp [T, hp, hf]
    · simp [hp, hn]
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
    simpa [hj] using mul_mem_span_range_pow_succ (hN j) j
  | succ M ih =>
    refine cancel D hD f fun j ↦ ?_
    rcases h_exp : N j with _ | n
    · simpa [h_exp] using mul_mem_span_range_pow_succ (hN j) j
    · refine ih (D + 1) (by omega) (f * x j) (Function.update N j n) (fun i ↦ ?_) ?_
      · obtain rfl | hij := eq_or_ne i j
        · rw [Function.update_self, mul_assoc, ← pow_succ']
          rw [add_right_comm, add_assoc, ← h_exp]
          exact hN i
        · rw [Function.update_of_ne hij, mul_right_comm, add_right_comm]
          exact mul_mem_span_range_pow_succ (hN i) j
      · have h1 := Finset.sum_update_of_mem (Finset.mem_univ j) N n
        have h2 := Finset.add_sum_erase Finset.univ N (Finset.mem_univ j)
        rw [← Finset.sdiff_singleton_eq_erase] at h2
        omega

end TauCeti

namespace Ideal

attribute [local instance] MvPolynomial.gradedAlgebra

variable {R σ : Type*} [CommRing R]

/-- Containment of a finitely generated homogeneous ideal in an ideal closed under
cancelling powers of the coordinate `X i` can be checked in one sufficiently large degree.
The bound is independent of the chosen coordinate and target ideal. -/
theorem exists_forall_le_iff_homogeneous_mem_of_coordinate_power
    (I : Ideal (MvPolynomial σ R))
    (hI : I.IsHomogeneous (homogeneousSubmodule σ R)) (hfg : I.FG) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (i : σ) (J : Ideal (MvPolynomial σ R)),
      (∀ k (f : MvPolynomial σ R), X i ^ k * f ∈ J → f ∈ J) →
      (I ≤ J ↔ ∀ f ∈ I, f.IsHomogeneous n → f ∈ J) := by
  classical
  obtain ⟨S, hS⟩ := (Ideal.IsHomogeneous.iff_exists _ _).mp hI
  obtain ⟨s, hs, hspan⟩ := Submodule.fg_span_iff_fg_span_finset_subset _ |>.mp (hS ▸ hfg)
  simp only [Ideal.submodule_span_eq] at hspan
  have hhom : ∀ f ∈ s, ∃ d, f.IsHomogeneous d := by
    intro f hf
    obtain ⟨g, _, rfl⟩ := hs hf
    exact g.property
  choose d hd using hhom
  refine ⟨Finset.univ.sup fun f : s ↦ d f f.property, fun n hn i J hJ ↦ ⟨?_, ?_⟩⟩
  · exact fun h f hf _ ↦ h hf
  · intro h
    rw [hS, hspan, Ideal.span_le]
    intro f hf
    have hdn : d f hf ≤ n :=
      (Finset.le_sup (f := fun g : s ↦ d g g.property) (Finset.mem_univ ⟨f, hf⟩)).trans hn
    have hfI : f ∈ I := by
      rw [hS, hspan]
      exact Ideal.subset_span hf
    have hmul := h (X i ^ (n - d f hf) * f) (I.mul_mem_left _ hfI)
      (by simpa only [one_mul, Nat.sub_add_cancel hdn] using
        (isHomogeneous_X R i).pow (n - d f hf) |>.mul (hd f hf))
    exact hJ _ _ hmul

end Ideal
