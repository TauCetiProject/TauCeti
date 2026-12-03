/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import TauCeti.LinearAlgebra.Matrix.Charpoly.Reverse
public import TauCeti.Topology.Algebra.ApproximatingMonoid

import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Topology.Algebra.UniformMulAction
import TauCeti.LinearAlgebra.Matrix.Charpoly.Newton

/-!
# Characteristic polynomial approximation along approximating monoids

Let `N` be an approximating submonoid of `K × ((Σ η, ι η) → K)` along a filter `l` with
coefficients `c η i` (`Submonoid.IsApproximating`), and let `R : G →* Matrix n n K` and
`r : (Σ η, ι η) → G →* Matrix n n K` be matrix-valued monoid homomorphisms whose trace pairs
`((R g).trace, fun i ↦ (r i g).trace)` lie in `N` for all `g : G`.

By Newton's identities (`Matrix.eval_integralNewtonPolynomial_trace_pow`), the scaled coefficients
`(-1) ^ j * j! * (R g).charpolyRev.coeff j` are uniformly approximated by those of `r` over any
uniform commutative ring `K`. Whenever the relevant factorials are units in `K` (for instance, over
any field of characteristic zero or characteristic `> Fintype.card n`), the coefficients of
`charpolyRev` and `charpoly` themselves are uniformly approximated, and polynomial approximation
along an arbitrary filter `ℱ` (such as `mostFrobenii`) passes from `r` to `R`.

## Main results

* `Submonoid.IsApproximating.tendstoUniformly_factorial_mul_charpolyRev_coeff`: uniform
  approximation of `(-1) ^ j * j! * (R g).charpolyRev.coeff j`.
* `Submonoid.IsApproximating.tendstoUniformly_charpolyRev_coeff_of_isUnit`,
  `Submonoid.IsApproximating.tendstoUniformly_charpoly_coeff_of_isUnit`: uniform approximation of
  coefficients of `charpolyRev` and `charpoly` when the corresponding factorial is a unit.
* `Submonoid.IsApproximating.eventually_charpoly_sub_coeff_mem_of_tendstoUniformlyOn`,
  `Submonoid.IsApproximating.eventually_charpoly_sub_coeff_mem_of_isUnit`,
  `Submonoid.IsApproximating.eventually_charpoly_sub_coeff_mem_of_neg`: coefficientwise
  approximation of `(R (f y)).charpoly` by `P y` along a filter `ℱ`.

## Provenance

Adapted and generalized from the characteristic-polynomial approximation step of
`New.GaloisRep.exists_attached_of_isApproximatingMonoid` in
`src/Lib/GaloisRep/Main/SplitCase.lean` of [grh-lean](https://github.com/lsernau/grh-lean)
(commit `cf8d57980d503952316f62ee86a46790e7d60e8c`, Apache 2.0, Copyright 2026 Anthropic, PBC),
generalized from `ℚ̄_ℓ`-valued Galois representations along `mostFrobenii` to matrix-valued monoid
homomorphisms over any uniform commutative ring with invertible factorials and any filter.
-/

public section

open Filter Polynomial Topology

namespace Submonoid.IsApproximating

variable {K Λ G n : Type*} {ι : Λ → Type*} [∀ η, Fintype (ι η)]
  [CommRing K] [UniformSpace K] [IsUniformAddGroup K] [IsTopologicalRing K]
  [Monoid G] [Fintype n] [DecidableEq n]
  {N : Submonoid (K × ((Σ η, ι η) → K))} {l : Filter Λ} {c : ∀ η, ι η → K}
  {R : G →* Matrix n n K} {r : (Σ η, ι η) → G →* Matrix n n K}

/-- Uniform approximation of `(-1) ^ j * j! * (R g).charpolyRev.coeff j` when trace pairs
`((R g).trace, fun i ↦ (r i g).trace)` lie in an approximating monoid `N`. -/
theorem tendstoUniformly_factorial_mul_charpolyRev_coeff (hN : N.IsApproximating l c)
    (hmem : ∀ g : G, ((R g).trace, fun i ↦ (r i g).trace) ∈ N) (j : ℕ) :
    TendstoUniformly
      (fun η g ↦
        ∑ i, c η i * ((-1 : K) ^ j * (j.factorial : K) * (r ⟨η, i⟩ g).charpolyRev.coeff j))
      (fun g ↦ (-1 : K) ^ j * (j.factorial : K) * (R g).charpolyRev.coeff j) l := by
  let v : G → ℕ → K × ((Σ η, ι η) → K) := fun g m ↦ ((R (g ^ m)).trace, fun i ↦ (r i (g ^ m)).trace)
  have hv : Set.MapsTo v Set.univ (Set.univ.pi fun _ ↦ (N : Set _)) :=
    fun g _ m _ ↦ hmem (g ^ m)
  have h := ((hN.tendstoUniformlyOn_eval (TauCeti.integralNewtonPolynomial j 1)).comp v).mono hv
  rw [tendstoUniformlyOn_univ] at h
  convert h using 1
  · ext η g
    simp only [Function.comp_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [v, map_pow, Matrix.eval_integralNewtonPolynomial_trace_pow]
  · ext g
    simp only [v, Function.comp_apply, map_pow, Matrix.eval_integralNewtonPolynomial_trace_pow]

/-- Uniform approximation of `(R g).charpolyRev.coeff j` when `j!` is a unit in `K`. -/
theorem tendstoUniformly_charpolyRev_coeff_of_isUnit (hN : N.IsApproximating l c)
    (hmem : ∀ g : G, ((R g).trace, fun i ↦ (r i g).trace) ∈ N)
    {j : ℕ} (hj : IsUnit (j.factorial : K)) :
    TendstoUniformly (fun η g ↦ ∑ i, c η i * (r ⟨η, i⟩ g).charpolyRev.coeff j)
      (fun g ↦ (R g).charpolyRev.coeff j) l := by
  obtain ⟨u, hu⟩ := hj
  have h := (uniformContinuous_mul_left' ((-1 : K) ^ j * (↑u⁻¹ : K))).comp_tendstoUniformly
    (hN.tendstoUniformly_factorial_mul_charpolyRev_coeff hmem j)
  have hcancel (a : K) :
      (-1 : K) ^ j * (↑u⁻¹ : K) * ((-1 : K) ^ j * (j.factorial : K) * a) = a := by
    rw [← hu]
    calc (-1 : K) ^ j * (↑u⁻¹ : K) * ((-1 : K) ^ j * (u : K) * a)
        = ((-1 : K) ^ j * (-1 : K) ^ j) * ((↑u⁻¹ : K) * (u : K)) * a := by ring
      _ = a := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow, Units.inv_mul, one_mul, one_mul]
  convert h using 1
  · ext η g
    simp only [Function.comp_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_left_comm, hcancel]
  · ext g
    exact (hcancel _).symm

/-- Uniform approximation of `(R g).charpoly.coeff j` when `(Fintype.card n - j)!` is a unit. -/
theorem tendstoUniformly_charpoly_coeff_of_isUnit (hN : N.IsApproximating l c)
    (hmem : ∀ g : G, ((R g).trace, fun i ↦ (r i g).trace) ∈ N)
    {j : ℕ} (hj : IsUnit ((Fintype.card n - j).factorial : K)) :
    TendstoUniformly (fun η g ↦ ∑ i, c η i * (r ⟨η, i⟩ g).charpoly.coeff j)
      (fun g ↦ (R g).charpoly.coeff j) l := by
  by_cases hle : j ≤ Fintype.card n
  · simpa only [Matrix.coeff_charpolyRev_card_sub _ hle] using
      hN.tendstoUniformly_charpolyRev_coeff_of_isUnit hmem hj
  · have hzero (A : Matrix n n K) : A.charpoly.coeff j = 0 := by
      nontriviality K
      exact Polynomial.coeff_eq_zero_of_natDegree_lt
        ((Matrix.charpoly_natDegree_eq_dim A).trans_lt (not_le.mp hle))
    exact fun u hu ↦ Eventually.of_forall fun η g ↦ by
      simpa only [hzero, mul_zero, Finset.sum_const_zero] using refl_mem_uniformity hu

/-- Coefficientwise approximation of `(R (f y)).charpoly` by `P y` along a filter `ℱ`, given
uniform approximation of `(P y).coeff j` by the `c`-combinations of `(Q ⟨η, i⟩ y).coeff j` on a
set `S ∈ ℱ` for `j ≤ Fintype.card n`. -/
theorem eventually_charpoly_sub_coeff_mem_of_tendstoUniformlyOn [l.NeBot]
    (hN : N.IsApproximating l c) (hmem : ∀ g : G, ((R g).trace, fun i ↦ (r i g).trace) ∈ N)
    (hunit : ∀ k ≤ Fintype.card n, IsUnit (k.factorial : K))
    {Y : Type*} {ℱ : Filter Y} {f : Y → G} {P : Y → K[X]} {Q : (Σ η, ι η) → Y → K[X]}
    (hr_char : ∀ i, ∀ᶠ y in ℱ, (r i (f y)).charpoly = Q i y)
    (hP_deg : ∀ᶠ y in ℱ, (P y).natDegree ≤ Fintype.card n) {S : Set Y} (hS : S ∈ ℱ)
    (hPQ : ∀ j ≤ Fintype.card n,
      TendstoUniformlyOn (fun η y ↦ ∑ i, c η i * (Q ⟨η, i⟩ y).coeff j)
        (fun y ↦ (P y).coeff j) l S)
    {U : Set K} (hU : U ∈ 𝓝 (0 : K)) :
    ∀ᶠ y in ℱ, ∀ j : ℕ, ((R (f y)).charpoly - P y).coeff j ∈ U := by
  have hU_ent : {p : K × K | p.fst - p.snd ∈ U} ∈ uniformity K := by
    rw [uniformity_eq_comap_nhds_zero_swapped]
    exact preimage_mem_comap hU
  have h_ev (j : ℕ) (hj : j ≤ Fintype.card n) :
      ∀ᶠ η in l, ∀ y ∈ S,
        ((R (f y)).charpoly.coeff j - (P y).coeff j) -
          ∑ i, c η i * ((r ⟨η, i⟩ (f y)).charpoly.coeff j - (Q ⟨η, i⟩ y).coeff j) ∈ U := by
    have hR := ((hN.tendstoUniformly_charpoly_coeff_of_isUnit hmem (j := j)
      (hunit _ (Nat.sub_le _ _))).comp f).tendstoUniformlyOn (s := S)
    filter_upwards [(hR.sub (hPQ j hj)) _ hU_ent] with η hη y hy
    simpa only [Pi.sub_apply, Function.comp_apply, Finset.sum_sub_distrib, mul_sub,
      Set.mem_ofPred_eq] using hη y hy
  obtain ⟨η, hη⟩ := ((Set.finite_Iic (Fintype.card n)).eventually_all.mpr h_ev).exists
  filter_upwards [hS, hP_deg, eventually_all.mpr fun i : ι η ↦ hr_char ⟨η, i⟩]
    with y hyS hydeg hychar j
  rw [Polynomial.coeff_sub]
  by_cases hj : j ≤ Fintype.card n
  · have hzero : ∑ i : ι η, c η i * ((r ⟨η, i⟩ (f y)).charpoly.coeff j - (Q ⟨η, i⟩ y).coeff j) =
        0 := Finset.sum_eq_zero fun i _ ↦ by simp [hychar i]
    simpa only [hzero, sub_zero] using hη j hj y hyS
  · rcases subsingleton_or_nontrivial K with _ | _
    · rw [Subsingleton.elim ((R (f y)).charpoly.coeff j - (P y).coeff j) 0]
      exact mem_of_mem_nhds hU
    · have hlt : Fintype.card n < j := not_le.mp hj
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt
            ((Matrix.charpoly_natDegree_eq_dim _).trans_lt hlt),
        Polynomial.coeff_eq_zero_of_natDegree_lt (hydeg.trans_lt hlt), sub_self]
      exact mem_of_mem_nhds hU

/-- Coefficientwise approximation of `(R (f y)).charpoly` by `P y` along `ℱ` when the coefficient
pairs `((P y).coeff j, fun i ↦ (Q i y).coeff j)` eventually lie in `N`. -/
theorem eventually_charpoly_sub_coeff_mem_of_isUnit [l.NeBot]
    (hN : N.IsApproximating l c) (hmem : ∀ g : G, ((R g).trace, fun i ↦ (r i g).trace) ∈ N)
    (hunit : ∀ k ≤ Fintype.card n, IsUnit (k.factorial : K))
    {Y : Type*} {ℱ : Filter Y} {f : Y → G} {P : Y → K[X]} {Q : (Σ η, ι η) → Y → K[X]}
    (hr_char : ∀ i, ∀ᶠ y in ℱ, (r i (f y)).charpoly = Q i y)
    (hP_deg : ∀ᶠ y in ℱ, (P y).natDegree ≤ Fintype.card n)
    (hPQ_mem : ∀ j ≤ Fintype.card n, ∀ᶠ y in ℱ, ((P y).coeff j, fun i ↦ (Q i y).coeff j) ∈ N)
    {U : Set K} (hU : U ∈ 𝓝 (0 : K)) :
    ∀ᶠ y in ℱ, ∀ j : ℕ, ((R (f y)).charpoly - P y).coeff j ∈ U :=
  hN.eventually_charpoly_sub_coeff_mem_of_tendstoUniformlyOn hmem hunit hr_char hP_deg
    ((Set.finite_Iic (Fintype.card n)).eventually_all.mpr hPQ_mem)
    (fun j hj ↦ (hN.tendstoUniformlyOn.comp fun y ↦ ((P y).coeff j, fun i ↦ (Q i y).coeff j)).mono
      fun _ hy ↦ hy j hj) hU

/-- Sign-negated variant of `eventually_charpoly_sub_coeff_mem_of_isUnit`, for negated coefficient
pairs `(-(P y).coeff j, fun i ↦ -(Q i y).coeff j)` in `N`. -/
theorem eventually_charpoly_sub_coeff_mem_of_neg [l.NeBot]
    (hN : N.IsApproximating l c) (hmem : ∀ g : G, ((R g).trace, fun i ↦ (r i g).trace) ∈ N)
    (hunit : ∀ k ≤ Fintype.card n, IsUnit (k.factorial : K))
    {Y : Type*} {ℱ : Filter Y} {f : Y → G} {P : Y → K[X]} {Q : (Σ η, ι η) → Y → K[X]}
    (hr_char : ∀ i, ∀ᶠ y in ℱ, (r i (f y)).charpoly = Q i y)
    (hP_deg : ∀ᶠ y in ℱ, (P y).natDegree ≤ Fintype.card n)
    (hPQ_mem : ∀ j ≤ Fintype.card n, ∀ᶠ y in ℱ, (-(P y).coeff j, fun i ↦ -(Q i y).coeff j) ∈ N)
    {U : Set K} (hU : U ∈ 𝓝 (0 : K)) :
    ∀ᶠ y in ℱ, ∀ j : ℕ, ((R (f y)).charpoly - P y).coeff j ∈ U := by
  let S : Set Y := {y | ∀ j ≤ Fintype.card n, (-(P y).coeff j, fun i ↦ -(Q i y).coeff j) ∈ N}
  refine hN.eventually_charpoly_sub_coeff_mem_of_tendstoUniformlyOn hmem hunit hr_char hP_deg
    (S := S) ((Set.finite_Iic (Fintype.card n)).eventually_all.mpr hPQ_mem) (fun j hj ↦ ?_) hU
  have hneg := uniformContinuous_neg.comp_tendstoUniformlyOn
    ((hN.tendstoUniformlyOn.comp fun y ↦ (-(P y).coeff j, fun i ↦ -(Q i y).coeff j)).mono
      fun (_ : Y) (hy : _ ∈ S) ↦ hy j hj)
  convert hneg using 1
  · ext η y
    simp only [Function.comp_apply, ← Finset.sum_neg_distrib, mul_neg, neg_neg]
  · ext y
    simp only [Function.comp_apply, neg_neg]

end Submonoid.IsApproximating
