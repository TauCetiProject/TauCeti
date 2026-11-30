/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.Separable
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.RingTheory.PowerSeries.Order
public import TauCeti.RingTheory.LaurentSeries.CoefficientFrobenius

/-!
# Homogeneous difference equations over equal-characteristic series rings

This file provides two tools for solving homogeneous difference equations in positive
`p ^ f`-Frobenius over an algebraically closed field `k` of characteristic `p`:

* `TauCeti.LaurentSeries.exists_constantCoeff_ne_zero_powerSeries_eq_zero`: an integral
  twisted equation `z + ∑ j, c j * σ ^ (j + 1) (z) = 0` with power-series coefficients `c j`
  (at least one having nonzero constant term) admits a power-series solution `z` with nonzero
  constant term. Its coefficients are constructed recursively: the constant term solves a
  non-constant polynomial `1 + ∑ j, c j(0) T ^ (q ^ (j + 1) - 1) = 0`, and each higher
  coefficient solves a polynomial with unit linear term.
* `TauCeti.LaurentSeries.exists_ne_zero_fixed_of_iterate_eq`: for a `coefficientFrobenius p m`-
  semilinear map `Ψ` on a `k((X))`-vector space (`m > 0`), any nonzero vector `w` fixed by
  `Ψ^[g]` (`g > 0`) produces a nonzero vector `u` fixed by `Ψ`, using linear combinations
  weighted by constants in `𝔽_{p ^ (m * g)} ⊆ k`.

Together with slope normalization on cyclic relations, these supply the eigenvector construction
for the equal-characteristic Dieudonné–Manin classification.

## References

* K. S. Kedlaya, *A p-adic local monodromy theorem*, Ann. of Math. 160 (2004), §4.5.
* J. Lurie, *Rationality of Frobenius slopes* (Dieudonné–Manin notes), Theorem 6.
-/

public section

open scoped PowerSeries LaurentSeries
open Finset Function Polynomial

namespace TauCeti.LaurentSeries

section PowerSeries

variable {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p]

private theorem pow_one_lt_of_pos {q : ℕ} (hq : 1 < q) (j : ℕ) : 1 < q ^ (j + 1) :=
  one_lt_pow₀ hq (Nat.succ_ne_zero j)

private theorem homZeroPoly_degree_ne_zero {r : ℕ} {q : ℕ} (hq : 1 < q)
    (c0 : Fin r → k) (hc : ∃ j : Fin r, c0 j ≠ 0) :
    (1 + ∑ j : Fin r, C (c0 j) * X ^ (q ^ (j.val + 1) - 1)).degree ≠ 0 := by
  classical
  obtain ⟨j₀, hj₀⟩ := hc
  have hinj : Function.Injective (fun j : Fin r => q ^ (j.val + 1) - 1) := by
    intro a b hab
    dsimp only at hab
    have ha : 1 ≤ q ^ (a.val + 1) := (pow_one_lt_of_pos hq a.val).le
    have hb : 1 ≤ q ^ (b.val + 1) := (pow_one_lt_of_pos hq b.val).le
    have hab' : q ^ (a.val + 1) = q ^ (b.val + 1) := by omega
    exact Fin.ext (Nat.succ_inj.mp (Nat.pow_right_injective hq hab'))
  have hne0 : q ^ (j₀.val + 1) - 1 ≠ 0 := by
    have := pow_one_lt_of_pos hq j₀.val
    omega
  have hcoeff : (1 + ∑ j : Fin r, C (c0 j) * X ^ (q ^ (j.val + 1) - 1)).coeff
      (q ^ (j₀.val + 1) - 1) = c0 j₀ := by
    simp only [coeff_add, coeff_one, hne0, ↓reduceIte, zero_add, finsetSum_coeff,
      coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single j₀]
    · simp
    · intro j _ hj
      exact ite_eq_right (hinj.ne hj).symm
    · simp
  exact ne_of_gt <| (Nat.cast_pos.mpr (Nat.sub_pos_of_lt (pow_one_lt_of_pos hq j₀.val))).trans_le
    (Polynomial.le_degree_of_ne_zero (hcoeff.trans_ne hj₀))

private theorem homSuccPoly_degree_ne_zero {r : ℕ} {q : ℕ} (hq : 1 < q)
    (c0 : Fin r → k) (rem : k) :
    (C rem + X + ∑ j : Fin r, C (c0 j) * X ^ (q ^ (j.val + 1))).degree ≠ 0 := by
  have h1 (j : Fin r) : (1 : ℕ) ≠ q ^ (j.val + 1) := (pow_one_lt_of_pos hq j.val).ne
  have hcoeff : (C rem + X + ∑ j : Fin r, C (c0 j) * X ^ (q ^ (j.val + 1))).coeff 1 = 1 := by
    simp [coeff_X, h1]
  exact ne_of_gt <| (by norm_num : (0 : WithBot ℕ) < 1).trans_le
    (Polynomial.le_degree_of_ne_zero (hcoeff.trans_ne one_ne_zero))

private theorem coeff_mul_succ (n : ℕ) (φ ψ : k⟦X⟧) :
    PowerSeries.coeff (n + 1) (φ * ψ) =
      PowerSeries.constantCoeff φ * PowerSeries.coeff (n + 1) ψ +
        ∑ i : Fin (n + 1), PowerSeries.coeff (n + 1 - i.val) φ * PowerSeries.coeff i.val ψ := by
  rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_eq_image',
    Finset.sum_image (fun _ _ _ _ h => (Prod.ext_iff.mp h).2), Finset.sum_range_succ,
    Nat.sub_self, ← PowerSeries.coeff_zero_eq_constantCoeff, add_comm,
    ← Fin.sum_univ_eq_sum_range]

/-- A homogeneous twisted equation `z + ∑ j : Fin r, c j * σ ^ (j + 1) (z) = 0` over `k⟦X⟧`
(where `σ` is the coefficientwise `p ^ f`-Frobenius, `f > 0`, and some `c j` has nonzero
constant coefficient) has a solution `z : k⟦X⟧` with nonzero constant coefficient. -/
theorem exists_constantCoeff_ne_zero_powerSeries_eq_zero [IsAlgClosed k] {f r : ℕ} (hf : 0 < f)
    (c : Fin r → k⟦X⟧) (hc : ∃ j : Fin r, PowerSeries.constantCoeff (c j) ≠ 0) :
    ∃ z : k⟦X⟧, PowerSeries.constantCoeff z ≠ 0 ∧
      z + ∑ j : Fin r, c j * PowerSeries.map (iterateFrobenius k p (f * (j.val + 1))) z = 0 := by
  classical
  let q : ℕ := p ^ f
  have hq : 1 < q := one_lt_pow₀ (Fact.out : p.Prime).one_lt hf.ne'
  let c0 (j : Fin r) : k := PowerSeries.constantCoeff (c j)
  let σ (j : Fin r) : k →+* k := iterateFrobenius k p (f * (j.val + 1))
  have hσ_apply (j : Fin r) (x : k) : σ j x = x ^ q ^ (j.val + 1) := by
    simp [σ, iterateFrobenius_def, q, pow_mul]
  let P0 : k[X] := 1 + ∑ j : Fin r, C (c0 j) * X ^ (q ^ (j.val + 1) - 1)
  have hP0_deg : P0.degree ≠ 0 := homZeroPoly_degree_ne_zero hq c0 hc
  let step : ∀ n : ℕ, (∀ m < n, k) → k
    | 0, _ => Classical.choose (IsAlgClosed.exists_root P0 hP0_deg)
    | n + 1, prev =>
      let rem : k := ∑ j : Fin r, ∑ i : Fin (n + 1),
        PowerSeries.coeff (n + 1 - i.val) (c j) * σ j (prev i.val i.isLt)
      let PN : k[X] := C rem + X + ∑ j : Fin r, C (c0 j) * X ^ (q ^ (j.val + 1))
      Classical.choose (IsAlgClosed.exists_root PN (homSuccPoly_degree_ne_zero hq c0 rem))
  let a : ℕ → k := WellFounded.fix Nat.lt_wfRel.wf step
  let z : k⟦X⟧ := PowerSeries.mk a
  have ha0_eq : a 0 = step 0 (fun m _ => a m) := WellFounded.fix_eq Nat.lt_wfRel.wf step 0
  have ha0_root : P0.eval (a 0) = 0 := by
    rw [ha0_eq]
    exact Classical.choose_spec (IsAlgClosed.exists_root P0 hP0_deg)
  have ha0_ne : a 0 ≠ 0 := by
    intro hz
    rw [hz, eval_add, eval_one, eval_finsetSum] at ha0_root
    have hsum0 : ∑ j : Fin r, (C (c0 j) * X ^ (q ^ (j.val + 1) - 1)).eval (0 : k) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have hpos : q ^ (j.val + 1) - 1 ≠ 0 := by
        have := pow_one_lt_of_pos hq j.val
        omega
      simp [hpos]
    rw [hsum0, add_zero] at ha0_root
    exact one_ne_zero ha0_root
  refine ⟨z, by simpa [z] using ha0_ne, ?_⟩
  ext n
  rw [map_add, map_zero, map_sum]
  rcases n with _ | n
  · simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_mul]
    have hcz : PowerSeries.constantCoeff z = a 0 := by simp [z]
    have hsum0 : (∑ j : Fin r,
        PowerSeries.constantCoeff (c j) *
          PowerSeries.constantCoeff (PowerSeries.map (σ j) z)) =
        ∑ j : Fin r, c0 j * σ j (a 0) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff, hcz]
    rw [hcz, hsum0]
    calc a 0 + ∑ j : Fin r, c0 j * σ j (a 0)
        = a 0 * (1 + ∑ j : Fin r, c0 j * (a 0) ^ (q ^ (j.val + 1) - 1)) := by
          rw [mul_add, mul_one, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hσ_apply j (a 0), mul_left_comm, ← pow_succ',
            Nat.sub_add_cancel (pow_one_lt_of_pos hq j.val).le]
      _ = 0 := by
          simpa [P0, eval_add, eval_one, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X] using
            congrArg (a 0 * ·) ha0_root
  · have haN_eq : a (n + 1) = step (n + 1) (fun m _ => a m) :=
      WellFounded.fix_eq Nat.lt_wfRel.wf step (n + 1)
    let rem : k := ∑ j : Fin r, ∑ i : Fin (n + 1),
      PowerSeries.coeff (n + 1 - i.val) (c j) * σ j (a i.val)
    have haN_root :
        (C rem + X + ∑ j : Fin r, C (c0 j) * X ^ (q ^ (j.val + 1))).eval (a (n + 1)) = 0 := by
      rw [haN_eq]
      exact Classical.choose_spec (IsAlgClosed.exists_root
        (C rem + X + ∑ j : Fin r, C (c0 j) * X ^ (q ^ (j.val + 1)))
        (homSuccPoly_degree_ne_zero hq c0 rem))
    have hcoeff_mul (j : Fin r) :
        PowerSeries.coeff (n + 1) (c j * PowerSeries.map (σ j) z) =
          c0 j * σ j (a (n + 1)) +
            ∑ i : Fin (n + 1), PowerSeries.coeff (n + 1 - i.val) (c j) * σ j (a i.val) := by
      rw [coeff_mul_succ]
      simp [c0, z, PowerSeries.coeff_map, PowerSeries.coeff_mk]
    have hsum : (∑ j : Fin r, PowerSeries.coeff (n + 1) (c j * PowerSeries.map (σ j) z)) =
        (∑ j : Fin r, c0 j * σ j (a (n + 1))) + rem := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => hcoeff_mul j
    have hcz : PowerSeries.coeff (n + 1) z = a (n + 1) := by simp [z]
    rw [hcz, hsum, add_comm (∑ j : Fin r, c0 j * σ j (a (n + 1))) rem, ← add_assoc,
      add_comm (a (n + 1)) rem, add_assoc]
    simpa [eval_add, eval_C, eval_X, eval_finsetSum, eval_mul, eval_pow, hσ_apply, add_assoc]
      using haN_root

end PowerSeries

section Descent

/-- If `Ψ` is semilinear with respect to positive coefficient Frobenius `coefficientFrobenius p m`
on a `k⸨X⸩`-vector space `V` (with `k` algebraically closed of characteristic `p`) and `w ≠ 0`
satisfies `Ψ^[g] w = w` (`g > 0`), then there exists a nonzero `u : V` with `Ψ u = u`. -/
theorem exists_ne_zero_fixed_of_iterate_eq {p : ℕ} [Fact p.Prime] {k : Type*} [Field k]
    [CharP k p] [IsAlgClosed k] {V : Type*} [AddCommGroup V] [Module k⸨X⸩ V]
    {m g : ℕ} (hm : 0 < m) (hg : 0 < g)
    (Ψ : V →ₛₗ[(coefficientFrobenius (k := k) p m : k⸨X⸩ →+* k⸨X⸩)] V)
    {w : V} (hw : w ≠ 0) (hfix : Ψ^[g] w = w) :
    ∃ u : V, u ≠ 0 ∧ Ψ u = u := by
  classical
  rcases eq_or_ne g 1 with rfl | hg1
  · exact ⟨w, hw, by simpa using hfix⟩
  have hg2 : 2 ≤ g := by omega
  let σ : k⸨X⸩ ≃+* k⸨X⸩ := coefficientFrobenius (k := k) p m
  let q : ℕ := p ^ (m * g)
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hmg : 0 < m * g := Nat.mul_pos hm hg
  have hq : 1 < q := one_lt_pow₀ hp hmg.ne'
  -- The polynomial `X ^ (q - 1) - 1` is separable over `k` (`p ∤ q - 1`), so it has `q - 1`
  -- distinct roots in `k`.
  have hndvd : ¬ p ∣ q - 1 := by
    have hdvd : p ∣ q := dvd_pow_self p hmg.ne'
    intro h
    have : p ∣ q - (q - 1) := Nat.dvd_sub hdvd h
    rw [Nat.sub_sub_self hq.le] at this
    exact (Fact.out : p.Prime).not_dvd_one this
  let F : k[X] := X ^ (q - 1) - C 1
  have hF_sep : F.Separable := by
    simpa [F] using separable_X_pow_sub_C' p (q - 1) (1 : k) hndvd one_ne_zero
  have hF_splits : F.Splits := IsAlgClosed.splits F
  have hF_card : F.roots.toFinset.card = q - 1 := by
    rw [Multiset.toFinset_card_of_nodup (nodup_roots hF_sep), ← hF_splits.natDegree_eq_card_roots,
      natDegree_X_pow_sub_C]
  -- Pick a linear functional nonzero on `w` and build the evaluation polynomial of `< q - 1` deg.
  obtain ⟨ℓ, hℓ⟩ := Module.Projective.exists_dual_ne_zero k⸨X⸩ hw
  let P : k⸨X⸩[X] := ∑ t ∈ Finset.range g, C (ℓ (Ψ^[t] w)) * X ^ (p ^ (m * t))
  have hpow_strictMono : StrictMono (fun t : ℕ => p ^ (m * t)) := fun a b hab =>
    Nat.pow_lt_pow_right hp (Nat.mul_lt_mul_of_pos_left hab hm)
  have hP_coeff1 : P.coeff 1 = ℓ w := by
    have hp0 : (p ^ (m * 0)) = 1 := by simp
    simp only [P, finsetSum_coeff, coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro t _ ht
      have hne : (1 : ℕ) ≠ p ^ (m * t) := by
        rw [← hp0]
        exact (hpow_strictMono.injective.ne ht).symm
      simp [hne]
    · intro h0
      exact (h0 (Finset.mem_range.mpr hg)).elim
  have hP_ne : P ≠ 0 := by
    intro hP
    rw [hP, coeff_zero] at hP_coeff1
    exact hℓ hP_coeff1.symm
  have hP_deg_le : P.natDegree ≤ p ^ (m * (g - 1)) := by
    refine natDegree_sum_le_of_forall_le _ _ fun t ht => ?_
    refine (natDegree_C_mul_X_pow_le _ _).trans ?_
    have ht' : t ≤ g - 1 := Nat.le_pred_of_lt (Finset.mem_range.mp ht)
    exact Nat.pow_le_pow_right hp.le (Nat.mul_le_mul_left m ht')
  have hP_deg_lt : P.natDegree < q - 1 := by
    refine hP_deg_le.trans_lt ?_
    have hge2 : 2 ≤ p ^ (m * (g - 1)) := by
      calc 2 ≤ p := (Fact.out : p.Prime).two_le
        _ ≤ p ^ (m * (g - 1)) := Nat.le_self_pow (Nat.mul_pos hm (Nat.sub_pos_of_lt hg2)).ne' p
    have hmul : p ^ (m * (g - 1)) * 2 ≤ q := by
      calc p ^ (m * (g - 1)) * 2 ≤ p ^ (m * (g - 1)) * p ^ m :=
            Nat.mul_le_mul_left _ ((Fact.out : p.Prime).two_le.trans (Nat.le_self_pow hm.ne' p))
        _ = q := by
            rw [← pow_add, ← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hg]
    omega
  -- Embed the `q - 1` roots of `F` into `k⸨X⸩` via `HahnSeries.C`; `P` cannot vanish on all.
  let rootsImg : Finset k⸨X⸩ := F.roots.toFinset.image HahnSeries.C
  have hcard : P.natDegree < rootsImg.card := by
    rw [Finset.card_image_of_injective _ HahnSeries.C_injective, hF_card]
    exact hP_deg_lt
  have hex : ∃ x ∈ rootsImg, P.eval x ≠ 0 := by
    by_contra hnone
    push Not at hnone
    have hsub : rootsImg ⊆ P.roots.toFinset := fun x hx =>
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP_ne).mpr (hnone x hx))
    have hle := (Finset.card_le_card hsub).trans
      ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' P))
    omega
  obtain ⟨_, hx_mem, hPx⟩ := hex
  obtain ⟨a, ha_mem, rfl⟩ := Finset.mem_image.mp hx_mem
  have ha_pow : a ^ q = a := by
    have ha_root : F.eval a = 0 := (Polynomial.mem_roots (X_pow_sub_C_ne_zero
      (Nat.sub_pos_of_lt hq) 1)).mp (Multiset.mem_toFinset.mp ha_mem)
    simp only [F, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at ha_root
    calc a ^ q = a ^ (q - 1 + 1) := by rw [Nat.sub_add_cancel hq.le]
      _ = a ^ (q - 1) * a := pow_succ a (q - 1)
      _ = a := by rw [ha_root, one_mul]
  have hfixC : σ^[g] (HahnSeries.C a) = HahnSeries.C a := by
    have ha_pow' : a ^ p ^ (m * g) = a := ha_pow
    simp only [σ, HahnSeries.C_apply, coefficientFrobenius_iterate, coefficientFrobenius_single]
    rw [ha_pow']
  -- Form the `Ψ`-fixed combination `u` and check `ℓ u = P.eval (HahnSeries.C a) ≠ 0`.
  let u : V := ∑ t ∈ Finset.range g, σ^[t] (HahnSeries.C a) • Ψ^[t] w
  have hℓu : ℓ u = P.eval (HahnSeries.C a) := by
    simp only [u, map_sum, LinearMap.map_smul, smul_eq_mul, P, eval_finsetSum, eval_mul,
      eval_C, eval_pow, eval_X]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hσC : σ^[t] (HahnSeries.C a) = (HahnSeries.C a) ^ (p ^ (m * t)) := by
      simp only [σ, HahnSeries.C_apply, coefficientFrobenius_iterate, coefficientFrobenius_single,
        HahnSeries.single_pow, nsmul_zero]
    rw [hσC, mul_comm]
  refine ⟨u, fun hu => hPx (by rw [← hℓu, hu, map_zero]), ?_⟩
  have hstep : ∀ t, Ψ (σ^[t] (HahnSeries.C a) • Ψ^[t] w) =
      σ^[t + 1] (HahnSeries.C a) • Ψ^[t + 1] w := fun t => by
    rw [map_smulₛₗ, RingHom.coe_coe, ← iterate_succ_apply' σ, ← iterate_succ_apply' Ψ]
  rw [map_sum]
  simp_rw [hstep]
  obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero hg.ne'
  have hwrap : σ^[k' + 1] (HahnSeries.C a) • Ψ^[k' + 1] w =
      σ^[0] (HahnSeries.C a) • Ψ^[0] w := by
    have hk1 : k' + 1 = g := hk'.symm
    rw [hk1, hfixC, hfix, iterate_zero_apply, iterate_zero_apply]
  rw [hk', Finset.sum_range_succ, hwrap,
    ← Finset.sum_range_succ' (fun t => σ^[t] (HahnSeries.C a) • Ψ^[t] w)]
  simp only [u, hk']

end Descent

end TauCeti.LaurentSeries
