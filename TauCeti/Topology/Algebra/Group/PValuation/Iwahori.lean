/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IwahoriFiltration
public import TauCeti.Topology.Algebra.Group.PValuation
public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.RingTheory.AdicCompletion.Topology
import Mathlib.Topology.LocalAtTarget
import Mathlib.Topology.UniformSpace.Matrix
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Topology
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugation
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map

/-!
# The `p`-valuation of the pro-`p` Iwahori subgroup

Let `R` be a commutative ring which is complete and separated for the `p`-adic topology and in
which `p` is not a zero divisor, for instance the ring of integers of a finite unramified extension
of `ℚ_p`. Let `U` be the group of matrices in `GL_m(R)` which are upper unitriangular modulo `p`;
if `R` is the ring of integers of an unramified extension of `ℚ_p`, this is the pro-`p` Iwahori
subgroup. If `p > m + 1`, then

`ω(g) = min_{i, j} (v_p((g - 1)_{i j}) + (j - i) / m)`

is a saturated `p`-valuation on `U`, which defines its topology. It restricts to a saturated
`p`-valuation on the matrices of determinant one in `U`. For `SL₂` its value is

`ω((1 + pa, b; pc, 1 + pd)) = min (1 + v(a), 1/2 + v(b), 1/2 + v(c), 1 + v(d))`.

Unlike the canonical valuation of a uniform group, `ω` takes values which are not integers, and the
bound `p > m + 1` cannot be relaxed: for `m = 2` and `p = 3` the least value `1/2` is not greater
than `1 / (p - 1)`.

## Main definitions

* `TauCeti.iwahoriPValuation`: the `p`-valuation on the pro-`p` Iwahori subgroup of `GL_m(R)`.
* `TauCeti.iwahoriPValuationSL`: its restriction to `SL_m(R)`.

## Main results

* `TauCeti.isSaturated_iwahoriPValuation`, `TauCeti.isSaturated_iwahoriPValuationSL`: both are
  saturated.
* `TauCeti.natCast_div_le_iwahoriPValuation_iff`: the filtration of `ω` is the filtration by the
  subgroups `U ∩ (1 + J_k)`, for `J_k` the radical filtration of the Iwahori order.
* `TauCeti.iwahoriPValuation_conj`: `ω` is invariant under conjugation by the Iwahori subgroup, in
  particular by the diagonal torus.
* `TauCeti.iwahoriPValuation_fin_two_apply`, `TauCeti.iwahoriPValuationSL_fin_two_apply`: the
  formula for `2 × 2` matrices.

## References

* M. Lazard, *Groupes analytiques p-adiques*, III.3.2.7.
* P. Schneider, *p-Adic Lie Groups*, §23.
* C. Breuil, F. Herzig, Y. Hu, S. Morra, B. Schraen, *Gelfand–Kirillov dimension and mod p
  cohomology for GL₂*, §5.3.
-/

public section

open Filter Ideal Matrix Topology
open scoped ENNReal commutatorElement

namespace TauCeti

variable {R : Type*} [CommRing R] {I : Ideal R} {p m : ℕ}

/-! ### The order of a product, a commutator and a `p`-th power -/

section Order

variable {g h : GL (Fin m) R}

private theorem coe_mem_zero (hg : g ∈ upperUnitriangularCongruenceSubgroup (Fin m)
    (span {(p : R)})) : (g : Matrix (Fin m) (Fin m) R) ∈ iwahoriFiltration (p : R) m 0 :=
  coe_mem_iwahoriFiltration_zero_iff.mpr
    (upperUnitriangularCongruenceSubgroup_le_upperTriangularCongruenceSubgroup hg)

/-- Conjugation by the Iwahori subgroup preserves the order of `g - 1`. -/
private theorem iwahoriOrder_conj_le (hh : h ∈ upperTriangularCongruenceSubgroup (Fin m)
    (span {(p : R)})) :
    iwahoriOrder (p : R) ((g : Matrix (Fin m) (Fin m) R) - 1) ≤
      iwahoriOrder (p : R) (((h * g * h⁻¹ : GL (Fin m) R) : Matrix (Fin m) (Fin m) R) - 1) := by
  refine ENat.forall_natCast_le_iff_le.mp fun k hk ↦ ?_
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  rw [natCast_le_iwahoriOrder_iff hk0] at hk ⊢
  have h1 := mul_mem_iwahoriFiltration (mul_mem_iwahoriFiltration
    (coe_mem_iwahoriFiltration_zero_iff.mpr hh) hk)
    (coe_mem_iwahoriFiltration_zero_iff.mpr (inv_mem hh))
  rw [zero_add, add_zero] at h1
  convert h1 using 1
  rw [mul_sub, sub_mul, mul_one, Units.mul_inv, Units.val_mul, Units.val_mul]

private theorem one_le_order (hg : g ∈ upperUnitriangularCongruenceSubgroup (Fin m)
    (span {(p : R)})) : 1 ≤ iwahoriOrder (p : R) ((g : Matrix (Fin m) (Fin m) R) - 1) := by
  exact_mod_cast (natCast_le_iwahoriOrder_iff one_ne_zero).mpr
    (by simpa using coe_sub_one_mem_iwahoriFiltration_one_iff.mpr hg)

private theorem mul_inv_sub_one_mem {k : ℤ} (hh : h ∈ upperUnitriangularCongruenceSubgroup (Fin m)
    (span {(p : R)})) :
    ((g * h⁻¹ : GL (Fin m) R) : Matrix (Fin m) (Fin m) R) - 1 ∈ iwahoriFiltration (p : R) m k ↔
      (g : Matrix (Fin m) (Fin m) R) - h ∈ iwahoriFiltration (p : R) m k := by
  constructor <;> intro H
  · have := mul_mem_iwahoriFiltration H (coe_mem_zero hh)
    rwa [add_zero, Units.val_mul, sub_mul, one_mul, mul_assoc, Units.inv_mul, mul_one] at this
  · have := mul_mem_iwahoriFiltration H (coe_mem_zero (inv_mem hh))
    rwa [add_zero, sub_mul, Units.mul_inv, ← Units.val_mul] at this

private theorem min_le_order_mul_inv (hh : h ∈ upperUnitriangularCongruenceSubgroup (Fin m)
    (span {(p : R)})) :
    min (iwahoriOrder (p : R) ((g : Matrix (Fin m) (Fin m) R) - 1))
        (iwahoriOrder (p : R) ((h : Matrix (Fin m) (Fin m) R) - 1)) ≤
      iwahoriOrder (p : R) (((g * h⁻¹ : GL (Fin m) R) : Matrix (Fin m) (Fin m) R) - 1) := by
  refine ENat.forall_natCast_le_iff_le.mp fun k hk ↦ ?_
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  rw [le_min_iff, natCast_le_iwahoriOrder_iff hk0, natCast_le_iwahoriOrder_iff hk0] at hk
  rw [natCast_le_iwahoriOrder_iff hk0, mul_inv_sub_one_mem hh]
  simpa using sub_mem hk.1 hk.2

private theorem add_le_of_forall_natCast {a b c : ℕ∞} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (H : ∀ k l : ℕ, k ≠ 0 → l ≠ 0 → (k : ℕ∞) ≤ a → (l : ℕ∞) ≤ b → ((k + l : ℕ) : ℕ∞) ≤ c) :
    a + b ≤ c := by
  cases a with
  | top =>
    rw [top_add, top_le_iff, ENat.eq_top_iff_forall_ge]
    exact fun k ↦ (Nat.cast_le.mpr (by omega)).trans
      (H (k + 1) 1 k.succ_ne_zero one_ne_zero le_top (by exact_mod_cast hb))
  | coe a =>
    cases b with
    | top =>
      rw [add_top, top_le_iff, ENat.eq_top_iff_forall_ge]
      exact fun k ↦ (Nat.cast_le.mpr (by omega)).trans
        (H 1 (k + 1) one_ne_zero k.succ_ne_zero (by exact_mod_cast ha) le_top)
    | coe b =>
      have ha' : a ≠ 0 := by rintro rfl; simp at ha
      have hb' : b ≠ 0 := by rintro rfl; simp at hb
      exact_mod_cast H a b ha' hb' le_rfl le_rfl

private theorem add_le_order_commutator (hg : g ∈ upperUnitriangularCongruenceSubgroup (Fin m)
    (span {(p : R)})) (hh : h ∈ upperUnitriangularCongruenceSubgroup (Fin m) (span {(p : R)})) :
    iwahoriOrder (p : R) ((g : Matrix (Fin m) (Fin m) R) - 1) +
        iwahoriOrder (p : R) ((h : Matrix (Fin m) (Fin m) R) - 1) ≤
      iwahoriOrder (p : R) (((⁅g, h⁆ : GL (Fin m) R) : Matrix (Fin m) (Fin m) R) - 1) := by
  refine add_le_of_forall_natCast (one_le_order hg) (one_le_order hh) fun k l hk hl hgk hhl ↦ ?_
  rw [natCast_le_iwahoriOrder_iff hk] at hgk
  rw [natCast_le_iwahoriOrder_iff hl] at hhl
  rw [natCast_le_iwahoriOrder_iff (by omega)]
  -- `[g, h] - 1 = ((g - 1)(h - 1) - (h - 1)(g - 1)) (h g)⁻¹`
  have hcomm : ⁅g, h⁆ = g * h * (h * g)⁻¹ := by
    rw [commutatorElement_def, _root_.mul_inv_rev, ← mul_assoc]
  rw [hcomm, mul_inv_sub_one_mem (mul_mem hh hg)]
  have H := sub_mem (mul_mem_iwahoriFiltration hgk hhl)
    (add_comm (l : ℤ) k ▸ mul_mem_iwahoriFiltration hhl hgk)
  rw [Nat.cast_add]
  convert H using 1
  rw [Units.val_mul, Units.val_mul]
  noncomm_ring

/-- If `n` has level `k ≥ 1` and `p > m + 1`, then `(1 + n) ^ p = 1 + p n` up to level
`k + m + 1`. -/
private theorem one_add_pow_sub_mem [Fact p.Prime] (hmp : m + 1 < p) {k : ℕ} (hk : k ≠ 0)
    {n : Matrix (Fin m) (Fin m) R} (hn : n ∈ iwahoriFiltration (p : R) m k) :
    (1 + n) ^ p - 1 - (p : R) • n ∈ iwahoriFiltration (p : R) m (k + m + 1 : ℕ) := by
  have hp : p.Prime := Fact.out
  have hsum : (1 + n) ^ p - 1 - (p : R) • n =
      ∑ i ∈ Finset.Ico 2 p, (p.choose i : R) • n ^ i + n ^ p := by
    rw [add_comm (1 : Matrix (Fin m) (Fin m) R), (Commute.one_right n).add_pow,
      Finset.range_eq_Ico, Finset.sum_Ico_succ_top (Nat.zero_le _),
      Finset.sum_eq_sum_Ico_succ_bot hp.pos, Finset.sum_eq_sum_Ico_succ_bot hp.one_lt]
    simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one, pow_one,
      Nat.choose_one_right, Nat.choose_self, Nat.reduceAdd]
    rw [show (p : R) • n = n * (p : Matrix (Fin m) (Fin m) R) by
      rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul, Nat.cast_comm]]
    simp only [Nat.cast_smul_eq_nsmul, nsmul_eq_mul, Nat.cast_comm]
    abel
  rw [hsum]
  refine add_mem (sum_mem fun i hi ↦ ?_) ?_
  · -- the binomial coefficient is divisible by `p`, and `n ^ i` has level at least `2 k`
    obtain ⟨hi2, hip⟩ := Finset.mem_Ico.mp hi
    obtain ⟨c, hc⟩ := Nat.Prime.dvd_choose_self hp (by omega) hip
    have hle : k + 1 ≤ i * k := by nlinarith [Nat.pos_of_ne_zero hk]
    have hpow : c • n ^ i ∈ iwahoriFiltration (p : R) m (k + 1 : ℕ) :=
      nsmul_mem (iwahoriFiltration_antitone _ _ (by exact_mod_cast hle)
        (pow_mem_iwahoriFiltration hn i)) c
    have := smul_mem_iwahoriFiltration_add hpow
    rw [show k + 1 + m = k + m + 1 by ring] at this
    convert this using 1
    rw [hc, Nat.cast_mul, mul_smul, Nat.cast_smul_eq_nsmul R c]
  · have hle : k + m + 1 ≤ p * k := by nlinarith [Nat.pos_of_ne_zero hk]
    exact iwahoriFiltration_antitone _ _ (by exact_mod_cast hle) (pow_mem_iwahoriFiltration hn p)

private theorem pow_sub_one_mem_iff [Fact p.Prime] (hp0 : (p : R) ∈ nonZeroDivisors R)
    (hmp : m + 1 < p) (hg : g ∈ upperUnitriangularCongruenceSubgroup (Fin m) (span {(p : R)}))
    {k : ℕ} (hk : k ≠ 0) :
    ((g ^ p : GL (Fin m) R) : Matrix (Fin m) (Fin m) R) - 1 ∈
        iwahoriFiltration (p : R) m (k + m : ℕ) ↔
      (g : Matrix (Fin m) (Fin m) R) - 1 ∈ iwahoriFiltration (p : R) m k := by
  have key {l : ℕ} (hl : l ≠ 0)
      (hgl : (g : Matrix (Fin m) (Fin m) R) - 1 ∈ iwahoriFiltration (p : R) m l) :
      ((g ^ p : GL (Fin m) R) : Matrix (Fin m) (Fin m) R) - 1 -
        (p : R) • ((g : Matrix (Fin m) (Fin m) R) - 1) ∈
          iwahoriFiltration (p : R) m (l + m + 1 : ℕ) := by
    simpa using one_add_pow_sub_mem hmp hl hgl
  constructor
  · intro H
    -- climb the filtration one step at a time
    suffices ∀ l, l ≤ k → l ≠ 0 →
        (g : Matrix (Fin m) (Fin m) R) - 1 ∈ iwahoriFiltration (p : R) m l from this k le_rfl hk
    intro l
    induction l with
    | zero => simp
    | succ l ih =>
      intro hlk _
      rcases eq_or_ne l 0 with rfl | hl
      · simpa using coe_sub_one_mem_iwahoriFiltration_one_iff.mpr hg
      rw [← smul_mem_iwahoriFiltration_add_iff hp0]
      have H' := iwahoriFiltration_antitone (p : R) m
        (show ((l + m + 1 : ℕ) : ℤ) ≤ (k + m : ℕ) by exact_mod_cast (by omega)) H
      have := sub_mem H' (key hl (ih (by omega) hl))
      rwa [sub_sub_cancel, show l + m + 1 = l + 1 + m by ring] at this
  · intro H
    have := add_mem (iwahoriFiltration_antitone (p : R) m
      (show ((k + m : ℕ) : ℤ) ≤ (k + m + 1 : ℕ) by exact_mod_cast Nat.le_succ _) (key hk H))
      (smul_mem_iwahoriFiltration_add H)
    rwa [sub_add_cancel] at this

private theorem order_pow [Fact p.Prime] (hp0 : (p : R) ∈ nonZeroDivisors R)
    (hmp : m + 1 < p) (hg : g ∈ upperUnitriangularCongruenceSubgroup (Fin m) (span {(p : R)})) :
    iwahoriOrder (p : R) (((g ^ p : GL (Fin m) R) : Matrix (Fin m) (Fin m) R) - 1) =
      iwahoriOrder (p : R) ((g : Matrix (Fin m) (Fin m) R) - 1) + m := by
  have hone := one_le_order hg
  refine ENat.eq_of_forall_natCast_le_iff fun a ↦ ?_
  rcases le_or_gt a (m + 1) with ha | ha
  · -- both orders are at least `m + 1`
    have h1 : ((m + 1 : ℕ) : ℕ∞) ≤
        iwahoriOrder (p : R) (((g ^ p : GL (Fin m) R) : Matrix (Fin m) (Fin m) R) - 1) := by
      rw [natCast_le_iwahoriOrder_iff (Nat.add_one_ne_zero m), add_comm m 1,
        pow_sub_one_mem_iff hp0 hmp hg one_ne_zero]
      simpa using coe_sub_one_mem_iwahoriFiltration_one_iff.mpr hg
    have h2 : ((m + 1 : ℕ) : ℕ∞) ≤
        iwahoriOrder (p : R) ((g : Matrix (Fin m) (Fin m) R) - 1) + m := by
      rw [add_comm m 1, Nat.cast_add, Nat.cast_one]
      gcongr
    exact iff_of_true ((Nat.cast_le.mpr ha).trans h1) ((Nat.cast_le.mpr ha).trans h2)
  · obtain ⟨k, rfl⟩ : ∃ k, a = k + m := ⟨a - m, by omega⟩
    rw [natCast_le_iwahoriOrder_iff (by omega), pow_sub_one_mem_iff hp0 hmp hg (by omega),
      ← natCast_le_iwahoriOrder_iff (by omega), Nat.cast_add,
      ENat.add_le_add_iff_right (ENat.natCast_ne_top m)]

/-- For `m = 0` the order of every matrix is infinite, so the division by `m` is harmless. -/
private theorem iwahoriOrder_eq_top_of_eq_zero (hm : m = 0) (x : Matrix (Fin m) (Fin m) R) :
    iwahoriOrder (p : R) x = ⊤ := by
  subst hm
  simp [iwahoriOrder_def]

private theorem natCast_div_le_order_div_iff {k : ℕ} (x : Matrix (Fin m) (Fin m) R) :
    (k : ℝ≥0∞) / m ≤ (iwahoriOrder (p : R) x : ℝ≥0∞) / m ↔ (k : ℕ∞) ≤ iwahoriOrder (p : R) x := by
  rcases eq_or_ne m 0 with hm | hm
  · rw [iwahoriOrder_eq_top_of_eq_zero hm, ENat.toENNReal_top,
      ENNReal.top_div_of_ne_top (ENNReal.natCast_ne_top m)]
    simp
  · have hm' : (m : ℝ≥0∞) ≠ 0 := by exact_mod_cast hm
    rw [ENNReal.div_le_iff hm' (ENNReal.natCast_ne_top m),
      ENNReal.div_mul_cancel hm' (ENNReal.natCast_ne_top m), ← ENat.toENNReal_coe,
      ENat.toENNReal_le]

private theorem order_div_eq_top_iff (x : Matrix (Fin m) (Fin m) R) :
    (iwahoriOrder (p : R) x : ℝ≥0∞) / m = ⊤ ↔ iwahoriOrder (p : R) x = ⊤ := by
  rcases eq_or_ne m 0 with hm | hm
  · simp [iwahoriOrder_eq_top_of_eq_zero hm, ENNReal.top_div_of_ne_top (ENNReal.natCast_ne_top m)]
  · simp [ENNReal.div_eq_top_iff, hm]

private theorem order_add_div (x : Matrix (Fin m) (Fin m) R) :
    ((iwahoriOrder (p : R) x + m : ℕ∞) : ℝ≥0∞) / m = (iwahoriOrder (p : R) x : ℝ≥0∞) / m + 1 := by
  rw [ENat.toENNReal_add, ENat.toENNReal_coe]
  rcases eq_or_ne m 0 with hm | hm
  · simp [iwahoriOrder_eq_top_of_eq_zero hm, ENNReal.top_div_of_ne_top (ENNReal.natCast_ne_top m)]
  · rw [ENNReal.add_div, ENNReal.div_self (by exact_mod_cast hm) (ENNReal.natCast_ne_top m)]

/-- A matrix whose order divided by `m` is at least `k` lies in the `k`-th level. -/
private theorem mem_of_natCast_le_order_div {k : ℕ} (hk : k ≠ 0) {x : Matrix (Fin m) (Fin m) R}
    (h : (k : ℝ≥0∞) ≤ (iwahoriOrder (p : R) x : ℝ≥0∞) / m) :
    x ∈ iwahoriFiltration (p : R) m k := by
  rw [← natCast_le_iwahoriOrder_iff hk]
  rcases eq_or_ne m 0 with hm | hm
  · simp [iwahoriOrder_eq_top_of_eq_zero hm]
  · rw [← ENat.toENNReal_le, ENat.toENNReal_coe]
    refine h.trans (ENNReal.div_le_of_le_mul (le_mul_of_one_le_right' ?_))
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm

/-- A matrix of level `m k + 1` has order at least `k` after division by `m`. -/
private theorem natCast_le_order_div_of_mem {k : ℕ} {x : Matrix (Fin m) (Fin m) R}
    (h : x ∈ iwahoriFiltration (p : R) m (m * k + 1 : ℕ)) :
    (k : ℝ≥0∞) ≤ (iwahoriOrder (p : R) x : ℝ≥0∞) / m := by
  have hle := (Nat.cast_le.mpr (m * k).le_succ).trans
    ((natCast_le_iwahoriOrder_iff (Nat.succ_ne_zero _)).mpr h)
  rcases eq_or_ne m 0 with hm | hm
  · simp [iwahoriOrder_eq_top_of_eq_zero hm, ENNReal.top_div_of_ne_top (ENNReal.natCast_ne_top m)]
  · refine le_trans (le_of_eq ?_) ((natCast_div_le_order_div_iff _).mpr hle)
    rw [Nat.cast_mul, ENNReal.mul_div_right_comm,
      ENNReal.div_self (by exact_mod_cast hm) (ENNReal.natCast_ne_top m), one_mul]

/-- If `z = 1 + p n` centralizes `C`, then so does `u = 1 + n`. -/
private theorem mem_centralizer_of_smul_eq (hp0 : (p : R) ∈ nonZeroDivisors R)
    {C : Subgroup (upperUnitriangularCongruenceSubgroup (Fin m) (span {(p : R)}))}
    {z u : upperUnitriangularCongruenceSubgroup (Fin m) (span {(p : R)})}
    (hz : z ∈ Subgroup.centralizer (C : Set _)) {n : Matrix (Fin m) (Fin m) R}
    (hpn : (p : R) • n = ((z : GL (Fin m) R) : Matrix (Fin m) (Fin m) R) - 1)
    (hu : ((u : GL (Fin m) R) : Matrix (Fin m) (Fin m) R) = 1 + n) :
    u ∈ Subgroup.centralizer (C : Set _) := by
  refine Subgroup.mem_centralizer_iff.mpr fun c hc ↦ ?_
  have hcz := congrArg (fun a : upperUnitriangularCongruenceSubgroup (Fin m) _ ↦
    ((a : GL (Fin m) R) : Matrix (Fin m) (Fin m) R)) (Subgroup.mem_centralizer_iff.mp hz c hc)
  refine Subtype.ext (Units.ext ?_)
  simp only [Subgroup.coe_mul, Units.val_mul, hu] at hcz ⊢
  rw [← sub_add_cancel ((z : GL (Fin m) R) : Matrix (Fin m) (Fin m) R) 1, ← hpn, mul_add,
    add_mul, mul_one, one_mul, add_left_inj, mul_smul_comm, smul_mul_assoc] at hcz
  have hcn : ((c : GL (Fin m) R) : Matrix (Fin m) (Fin m) R) * n =
      n * ((c : GL (Fin m) R) : Matrix (Fin m) (Fin m) R) := by
    ext i j
    exact (isRegular_iff_mem_nonZeroDivisors.mpr hp0).left (congr_fun₂ hcz i j)
  rw [mul_add, add_mul, mul_one, one_mul, hcn]

/-- An element `g` of level greater than `m` is approximated to any level by the `p`-th powers of
elements which commute with everything that commutes with `g`. -/
private theorem exists_mem_centralizer_sub_mem [Fact p.Prime]
    [IsAdicComplete (span {(p : R)}) R] (hp0 : (p : R) ∈ nonZeroDivisors R) (hmp : m + 1 < p)
    {x : upperUnitriangularCongruenceSubgroup (Fin m) (span {(p : R)})}
    (hx : ((x : GL (Fin m) R) : Matrix (Fin m) (Fin m) R) - 1 ∈
      iwahoriFiltration (p : R) m (1 + m : ℕ)) (k : ℕ) :
    ∃ y ∈ Subgroup.centralizer (Subgroup.centralizer {x} : Set _),
      (((x * (y ^ p)⁻¹ : upperUnitriangularCongruenceSubgroup (Fin m) (span {(p : R)})) :
        GL (Fin m) R) : Matrix (Fin m) (Fin m) R) - 1 ∈
          iwahoriFiltration (p : R) m (k + 1 + m : ℕ) := by
  induction k with
  | zero => exact ⟨1, one_mem _, by simpa using hx⟩
  | succ k ih =>
    obtain ⟨y, hy, hxy⟩ := ih
    set z := x * (y ^ p)⁻¹ with hz
    -- Write `z = 1 + p n`; then `y (1 + n)` is a better approximation.
    obtain ⟨n, hn, hpn⟩ := exists_smul_eq_of_mem_iwahoriFiltration hxy
    have hn1 : (1 + n) - 1 ∈ iwahoriFiltration (p : R) m 1 := by
      rw [add_sub_cancel_left]
      exact iwahoriFiltration_antitone _ _ (by exact_mod_cast Nat.le_add_left 1 k) hn
    obtain ⟨hlow, hdiag⟩ := sub_one_mem_iwahoriFiltration_one_iff.mp hn1
    obtain ⟨u, hu, hun⟩ := exists_mem_upperUnitriangularCongruenceSubgroup_coe_eq
      (IsAdicComplete.le_jacobson _) hlow hdiag
    let u' : upperUnitriangularCongruenceSubgroup (Fin m) (span {(p : R)}) := ⟨u, hu⟩
    have hxC : x ∈ Subgroup.centralizer (Subgroup.centralizer {x} : Set _) :=
      Subgroup.closure_le_centralizer_centralizer _ (Subgroup.subset_closure rfl)
    have hzC : z ∈ Subgroup.centralizer (Subgroup.centralizer {x} : Set _) :=
      mul_mem hxC (inv_mem (pow_mem hy p))
    have hu'C : u' ∈ Subgroup.centralizer (Subgroup.centralizer {x} : Set _) :=
      mem_centralizer_of_smul_eq hp0 hzC hpn (by simpa [u'] using hun)
    refine ⟨y * u', mul_mem hy hu'C, ?_⟩
    have hcomm : Commute y u' := by
      have hyx : y ∈ Subgroup.centralizer {x} :=
        Subgroup.centralizer_le (Set.singleton_subset_iff.mpr
          (Subgroup.mem_centralizer_singleton_iff.mpr rfl)) hy
      exact Subgroup.mem_centralizer_iff.mp hu'C y hyx
    have hprod : x * ((y * u') ^ p)⁻¹ = z * (u' ^ p)⁻¹ := by
      rw [hcomm.mul_pow, hz, (hcomm.pow_pow p p).eq, _root_.mul_inv_rev, mul_assoc]
    rw [hprod, Subgroup.coe_mul, Subgroup.coe_inv,
      mul_inv_sub_one_mem (u' ^ p).property]
    have happrox := neg_mem (one_add_pow_sub_mem hmp k.succ_ne_zero hn)
    rw [show k + 1 + m + 1 = k + 1 + 1 + m by ring] at happrox
    convert happrox using 1
    rw [hpn, Subgroup.coe_pow, Units.val_pow_eq_pow_val, hun]
    abel

end Order

/-- The determinant of an element of the pro-`p` Iwahori subgroup is congruent to `1`. -/
private theorem det_sub_one_mem {J : Ideal R} {g : GL (Fin m) R}
    (hg : g ∈ upperUnitriangularCongruenceSubgroup (Fin m) J) :
    (GeneralLinearGroup.det g : R) - 1 ∈ J := by
  have h := UpperUnitriangularGroup.mem_iff.mp (map_mem_upperUnitriangularGroup_iff.mpr hg)
  rw [← Ideal.Quotient.mk_eq_one_iff_sub_mem, ← GeneralLinearGroup.val_det_map]
  exact h.det_eq_one

/-! ### The topology and completeness -/

section Topology

variable [TopologicalSpace R]

/-- The Iwahori filtration is a basis of neighbourhoods of `0` in the matrices. -/
private theorem hasBasis_nhds_zero_iwahoriFiltration (hadic : IsAdic (span {(p : R)})) :
    (𝓝 (0 : Matrix (Fin m) (Fin m) R)).HasBasis (fun _ : ℕ ↦ True)
      fun k ↦ (iwahoriFiltration (p : R) m k : Set (Matrix (Fin m) (Fin m) R)) := by
  have hentry : (𝓝 (0 : Matrix (Fin m) (Fin m) R)).HasBasis (fun _ : ℕ ↦ True)
      fun n ↦ {x | ∀ i j, (p : R) ^ n ∣ x i j} := by
    have hnhds : 𝓝 (0 : Matrix (Fin m) (Fin m) R) =
        Filter.pi fun _ : Fin m ↦ Filter.pi fun _ : Fin m ↦ 𝓝 (0 : R) := by
      refine nhds_pi.trans (congrArg Filter.pi (funext fun i ↦ ?_))
      exact nhds_pi
    rw [hnhds]
    refine hadic.hasBasis_nhds_zero.pi_self.pi_self.to_hasBasis (fun q _ ↦ ⟨q.2.2, trivial,
      fun x hx i _ j _ ↦ ?_⟩) fun n _ ↦ ⟨(Set.univ, Set.univ, n), ⟨Set.finite_univ,
        Set.finite_univ, trivial⟩, fun x hx i j ↦ ?_⟩
    · rw [SetLike.mem_coe, span_singleton_pow, mem_span_singleton]
      exact hx i j
    · have := hx i trivial j trivial
      rwa [SetLike.mem_coe, span_singleton_pow, mem_span_singleton] at this
  refine hentry.to_hasBasis (fun n _ ↦ ⟨m * n, trivial, fun x hx i j ↦
    pow_dvd_apply_of_mem_iwahoriFiltration hx i j⟩) fun k _ ↦ ⟨k + 1, trivial, fun x hx ↦
      mem_iwahoriFiltration_of_forall_pow_succ_dvd hx⟩

private theorem hasBasis_nhds_one_iwahori [IsTopologicalRing R] (hadic : IsAdic (span {(p : R)})) :
    (𝓝 (1 : upperUnitriangularCongruenceSubgroup (Fin m) (span {(p : R)}))).HasBasis
      (fun _ : ℕ ↦ True) fun k ↦
        {g | ((g : GL (Fin m) R) : Matrix (Fin m) (Fin m) R) - 1 ∈
          iwahoriFiltration (p : R) m k} := by
  rw [nhds_subtype_eq_comap]
  refine ((GeneralLinear.hasBasis_nhds_one_ker_map_quotientMk (Fin m)
    hadic.hasBasis_nhds_zero).comap _).to_hasBasis (fun n _ ↦ ⟨m * n, trivial, fun g hg ↦ ?_⟩)
      fun k _ ↦ ⟨k + 1, trivial, fun g hg ↦ ?_⟩
  · refine (GeneralLinearGroup.mem_ker_map_quotientMk_iff _).mpr fun i j ↦ ?_
    rw [span_singleton_pow, mem_span_singleton]
    exact pow_dvd_apply_of_mem_iwahoriFiltration hg i j
  · refine mem_iwahoriFiltration_of_forall_pow_succ_dvd fun i j ↦ ?_
    have := (GeneralLinearGroup.mem_ker_map_quotientMk_iff _).mp hg i j
    rwa [span_singleton_pow, mem_span_singleton] at this

private theorem completeSpace_iwahori [IsTopologicalRing R] (hadic : IsAdic (span {(p : R)}))
    [IsAdicComplete (span {(p : R)}) R] :
    @CompleteSpace (upperUnitriangularCongruenceSubgroup (Fin m) (span {(p : R)}))
      (IsTopologicalGroup.rightUniformSpace _) := by
  let _ : UniformSpace R := IsTopologicalAddGroup.rightUniformSpace R
  have : IsUniformAddGroup R := isUniformAddGroup_of_addCommGroup
  have : CompleteSpace R := (hadic.isAdicComplete_iff.mp inferInstance).1
  let _ := IsTopologicalGroup.rightUniformSpace
    (upperUnitriangularCongruenceSubgroup (Fin m) (span {(p : R)}))
  let f : upperUnitriangularCongruenceSubgroup (Fin m) (span {(p : R)}) →
    Matrix (Fin m) (Fin m) R := fun g ↦ ((g : GL (Fin m) R) : Matrix (Fin m) (Fin m) R)
  -- `h g⁻¹ - 1` and `h - g` have the same level, so the inclusion into matrices is uniform.
  have hf : IsUniformInducing f := by
    refine ⟨?_⟩
    rw [uniformity_eq_comap_nhds_zero, uniformity_eq_comap_nhds_one', comap_comap]
    refine ((hasBasis_nhds_zero_iwahoriFiltration hadic).comap _).eq_of_same_basis
      (((hasBasis_nhds_one_iwahori hadic).comap _).congr (fun _ ↦ Iff.rfl) fun k _ ↦ ?_)
    ext q
    exact mul_inv_sub_one_mem q.1.property
  -- Its image is the closed set `1 + J_1`.
  have hrange : Set.range f = (fun x ↦ x - 1) ⁻¹' (iwahoriFiltration (p : R) m 1 : Set _) := by
    ext x
    constructor
    · rintro ⟨g, rfl⟩
      exact coe_sub_one_mem_iwahoriFiltration_one_iff.mpr g.property
    · intro hx
      obtain ⟨hlow, hdiag⟩ := sub_one_mem_iwahoriFiltration_one_iff.mp hx
      obtain ⟨g, hg, rfl⟩ := exists_mem_upperUnitriangularCongruenceSubgroup_coe_eq
        (IsAdicComplete.le_jacobson _) hlow hdiag
      exact ⟨⟨g, hg⟩, rfl⟩
  refine hf.completeSpace (IsClosed.isComplete ?_)
  rw [hrange]
  refine IsClosed.preimage (continuous_id.sub continuous_const)
    (AddSubgroup.isClosed_of_isOpen _ (AddSubgroup.isOpen_of_mem_nhds _ (g := 0) ?_))
  exact_mod_cast (hasBasis_nhds_zero_iwahoriFiltration hadic).mem_of_mem (i := 1) trivial

end Topology

/-! ### The valuation on the pro-`p` Iwahori subgroup of `GL_m` -/

variable [Fact p.Prime] [TopologicalSpace R] [IsTopologicalRing R]

/-- **The `p`-valuation of the pro-`p` Iwahori subgroup.** Let `R` be complete for the topology of
the ideal `I = pR`, let `p` not be a zero divisor in `R`, and let `p > m + 1`. On the matrices in
`GL_m(R)` which are upper unitriangular modulo `I`, the function
`ω(g) = min_{i, j} (v_p((g - 1)_{i j}) + (j - i) / m)` is a `p`-valuation. The ideal is a separate
argument so that the definition applies to `TauCeti.iwahoriOne (Fin m) R` when `p` generates the
maximal ideal of a local ring `R`. -/
noncomputable def iwahoriPValuation (hI : I = span {(p : R)}) (hadic : IsAdic I)
    [IsAdicComplete I R] (hp0 : (p : R) ∈ nonZeroDivisors R) (hmp : m + 1 < p) :
    PValuation p (upperUnitriangularCongruenceSubgroup (Fin m) I) where
  toFun g := (iwahoriOrder (p : R) (((g : GL (Fin m) R) : Matrix (Fin m) (Fin m) R) - 1) : ℝ≥0∞) / m
  eq_top_iff' g := by
    subst hI
    rw [order_div_eq_top_iff, iwahoriOrder_eq_top_iff, sub_eq_zero, Units.val_eq_one,
      OneMemClass.coe_eq_one]
  inv_lt' g := by
    subst hI
    have hlt : (↑(p - 1 : ℕ) : ℝ≥0∞)⁻¹ < (m : ℝ≥0∞)⁻¹ :=
      ENNReal.inv_lt_inv.mpr (Nat.cast_lt.mpr (by omega))
    refine hlt.trans_le ?_
    rw [← one_div, ← Nat.cast_one, natCast_div_le_order_div_iff, Nat.cast_one]
    exact one_le_order g.property
  min_le_mul_inv' g h := by
    subst hI
    have hmono : Monotone fun a : ℕ∞ ↦ (a : ℝ≥0∞) / m := fun _ _ hab ↦
      ENNReal.div_le_div_right (ENat.toENNReal_le.mpr hab) _
    rw [← hmono.map_min]
    exact hmono (min_le_order_mul_inv h.property)
  add_le_commutator' g h := by
    subst hI
    rw [ENNReal.div_add_div_same, ← ENat.toENNReal_add]
    gcongr
    exact add_le_order_commutator g.property h.property
  map_pow' g := by
    subst hI
    rw [Subgroup.coe_pow, order_pow hp0 hmp g.property, order_add_div]
  hasBasis_nhds_one' := by
    subst hI
    refine (hasBasis_nhds_one_iwahori hadic).to_hasBasis (fun k _ ↦ ?_) fun r hr ↦ ?_
    · exact ⟨(k + 1 : ℕ), ENNReal.natCast_ne_top _, fun g hg ↦
        iwahoriFiltration_antitone _ _ (by exact_mod_cast k.le_succ)
          (mem_of_natCast_le_order_div k.succ_ne_zero hg)⟩
    · obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt hr
      exact ⟨m * N + 1, trivial, fun g hg ↦ hN.le.trans (natCast_le_order_div_of_mem hg)⟩
  completeSpace := by
    subst hI
    exact completeSpace_iwahori hadic

section Valuation

variable (hI : I = span {(p : R)}) (hadic : IsAdic I) [IsAdicComplete I R]
  (hp0 : (p : R) ∈ nonZeroDivisors R) (hmp : m + 1 < p)

theorem iwahoriPValuation_apply (g : upperUnitriangularCongruenceSubgroup (Fin m) I) :
    iwahoriPValuation hI hadic hp0 hmp g =
      (iwahoriOrder (p : R) (((g : GL (Fin m) R) : Matrix (Fin m) (Fin m) R) - 1) : ℝ≥0∞) / m :=
  (rfl)

/-- The filtration of the `p`-valuation is the filtration of the pro-`p` Iwahori subgroup by its
intersections with the subsets `1 + J_k`, for `J_k` the Iwahori filtration of the matrices. -/
theorem natCast_div_le_iwahoriPValuation_iff {k : ℕ} (hk : k ≠ 0)
    (g : upperUnitriangularCongruenceSubgroup (Fin m) I) :
    (k : ℝ≥0∞) / m ≤ iwahoriPValuation hI hadic hp0 hmp g ↔
      ((g : GL (Fin m) R) : Matrix (Fin m) (Fin m) R) - 1 ∈ iwahoriFiltration (p : R) m k := by
  rw [iwahoriPValuation_apply, natCast_div_le_order_div_iff, natCast_le_iwahoriOrder_iff hk]

/-- The `p`-valuation is invariant under conjugation by the Iwahori subgroup, in particular by
diagonal matrices with unit entries. -/
theorem iwahoriPValuation_conj {t : GL (Fin m) R}
    (ht : t ∈ upperTriangularCongruenceSubgroup (Fin m) I)
    {g g' : upperUnitriangularCongruenceSubgroup (Fin m) I}
    (h : (g' : GL (Fin m) R) = t * g * t⁻¹) :
    iwahoriPValuation hI hadic hp0 hmp g' = iwahoriPValuation hI hadic hp0 hmp g := by
  have h' : (g : GL (Fin m) R) = t⁻¹ * g' * t⁻¹⁻¹ := by rw [h]; group
  subst hI
  simp only [iwahoriPValuation_apply]
  congr 2
  refine le_antisymm ?_ ?_
  · rw [h']
    exact iwahoriOrder_conj_le (inv_mem ht)
  · rw [h]
    exact iwahoriOrder_conj_le ht

/-- **Lazard's theorem**: the `p`-valuation of the pro-`p` Iwahori subgroup is saturated. -/
theorem isSaturated_iwahoriPValuation :
    (iwahoriPValuation hI hadic hp0 hmp : PValuation p _).IsSaturated := by
  subst hI
  rw [PValuation.isSaturated_iff]
  intro x hx
  -- the order of `x - 1` is greater than `m`
  have hmx : ((1 + m : ℕ) : ℕ∞) ≤
      iwahoriOrder (p : R) (((x : GL (Fin m) R) : Matrix (Fin m) (Fin m) R) - 1) := by
    rw [add_comm, Nat.cast_add, Nat.cast_one, ENat.add_one_le_iff (ENat.natCast_ne_top m)]
    by_contra! hle
    refine hx.not_ge (le_trans (b := 1) ?_ ?_)
    · rw [iwahoriPValuation_apply]
      refine ENNReal.div_le_of_le_mul ?_
      rw [one_mul, ← ENat.toENNReal_coe]
      exact ENat.toENNReal_le.mpr hle
    · rw [ENNReal.le_div_iff_mul_le (.inl (by exact_mod_cast (by omega : p - 1 ≠ 0)))
        (.inl (ENNReal.natCast_ne_top _)), one_mul]
      exact_mod_cast Nat.sub_le p 1
  rw [natCast_le_iwahoriOrder_iff (by omega)] at hmx
  refine (iwahoriPValuation rfl hadic hp0 hmp).exists_pow_eq_of_forall_exists_le
    (S := {y | y ∈ Subgroup.centralizer (Subgroup.centralizer {x} : Set _)}) ?_ fun r hr ↦ ?_
  · intro a ha b hb
    have hax : a ∈ Subgroup.centralizer {x} := Subgroup.centralizer_le
      (Set.singleton_subset_iff.mpr (Subgroup.mem_centralizer_singleton_iff.mpr rfl)) ha
    exact Subgroup.mem_centralizer_iff.mp hb a hax
  · -- a weight bound is a bound on the level
    obtain ⟨k, -, hk⟩ := ((hasBasis_nhds_one_iwahori hadic).mem_iff).mp
      ((iwahoriPValuation rfl hadic hp0 hmp).hasBasis_nhds_one.mem_of_mem hr)
    obtain ⟨y, hy, hxy⟩ := exists_mem_centralizer_sub_mem hp0 hmp hmx k
    exact ⟨y, hy, (PValuation.mem_filtration _ _ _).mp
      (hk (iwahoriFiltration_antitone _ _ (by exact_mod_cast (by omega)) hxy))⟩

end Valuation

/-! ### The matrices of determinant one -/

section SpecialLinear

variable (hI : I = span {(p : R)}) (hadic : IsAdic I) [IsAdicComplete I R]
  (hp0 : (p : R) ∈ nonZeroDivisors R) (hmp : m + 1 < p)

omit [Fact p.Prime] in
/-- The matrices of determinant one in the pro-`p` Iwahori subgroup form a closed subgroup. -/
private theorem isClosedEmbedding_subgroupComap_toGL [T0Space R] (J : Ideal R) :
    IsClosedEmbedding ((SpecialLinearGroup.toGL (n := Fin m) (R := R)).subgroupComap
      (upperUnitriangularCongruenceSubgroup (Fin m) J)) :=
  SpecialLinearGroup.isClosedEmbedding_toGL.restrictPreimage
    (upperUnitriangularCongruenceSubgroup (Fin m) J : Set (GL (Fin m) R))

/-- The `p`-valuation on the group of matrices in `SL_m(R)` which are upper unitriangular modulo
the ideal `I = pR`, the restriction of `TauCeti.iwahoriPValuation`. For `m = 2` its value is
computed in `TauCeti.iwahoriPValuationSL_fin_two_apply`. -/
noncomputable def iwahoriPValuationSL :
    PValuation p ((upperUnitriangularCongruenceSubgroup (Fin m) I).comap
      SpecialLinearGroup.toGL) :=
  have : T2Space R := hadic.isHausdorff_iff.mp inferInstance
  (iwahoriPValuation hI hadic hp0 hmp).comap _ (isClosedEmbedding_subgroupComap_toGL I)

theorem iwahoriPValuationSL_apply
    (g : (upperUnitriangularCongruenceSubgroup (Fin m) I).comap SpecialLinearGroup.toGL) :
    iwahoriPValuationSL hI hadic hp0 hmp g =
      iwahoriPValuation hI hadic hp0 hmp
        ⟨SpecialLinearGroup.toGL (g : SpecialLinearGroup (Fin m) R), g.property⟩ :=
  PValuation.comap_apply _ _ _ _

/-- The `p`-valuation on the matrices of determinant one is saturated. -/
theorem isSaturated_iwahoriPValuationSL :
    (iwahoriPValuationSL hI hadic hp0 hmp : PValuation p _).IsSaturated := by
  have : T2Space R := hadic.isHausdorff_iff.mp inferInstance
  refine (isSaturated_iwahoriPValuation hI hadic hp0 hmp).comap
    (isClosedEmbedding_subgroupComap_toGL I) ?_
  rintro y ⟨x, hx⟩
  -- The determinant of `y` is a `p`-th root of unity congruent to `1`, hence is `1`: the scalar
  -- matrix with this entry is in the pro-`p` Iwahori subgroup, which has no `p`-torsion.
  have hdet : GeneralLinearGroup.det (y : GL (Fin m) R) ^ p = 1 := by
    have hx' := congrArg (fun z : upperUnitriangularCongruenceSubgroup (Fin m) I ↦
      GeneralLinearGroup.det (z : GL (Fin m) R)) hx
    simp only [Subgroup.coe_pow, _root_.map_pow] at hx'
    rw [← hx']
    exact Units.ext (x : SpecialLinearGroup (Fin m) R).det_coe
  have hdet1 : GeneralLinearGroup.det (y : GL (Fin m) R) = 1 := by
    rcases m.eq_zero_or_pos with rfl | hm
    · exact Units.ext Matrix.det_isEmpty
    have hmem : GeneralLinearGroup.scalar (Fin m) (GeneralLinearGroup.det (y : GL (Fin m) R)) ∈
        upperUnitriangularCongruenceSubgroup (Fin m) I := by
      refine mem_upperUnitriangularCongruenceSubgroup_iff.mpr ⟨fun i j hji ↦ ?_, fun i ↦ ?_⟩
      · simp [Matrix.scalar_apply, Matrix.diagonal_apply_ne _ hji.ne']
      · simpa [Matrix.scalar_apply] using det_sub_one_mem y.property
    have hone := ((iwahoriPValuation hI hadic hp0 hmp).pow_eq_one_iff ⟨_, hmem⟩).mp
      (Subtype.ext (by
        rw [Subgroup.coe_pow, ← _root_.map_pow, hdet, _root_.map_one, Subgroup.coe_one]))
    have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    exact GeneralLinearGroup.scalar_injective (by simpa using congrArg Subtype.val hone)
  have hdet' : ((y : GL (Fin m) R) : Matrix (Fin m) (Fin m) R).det = 1 := by
    simpa using congrArg Units.val hdet1
  have hy : SpecialLinearGroup.toGL ⟨_, hdet'⟩ = (y : GL (Fin m) R) := Units.ext rfl
  exact ⟨⟨⟨_, hdet'⟩, Subgroup.mem_comap.mpr (hy.symm.subst y.property)⟩, Subtype.ext hy⟩

end SpecialLinear

/-! ### The case of `2 × 2` matrices -/

section FinTwo

omit [Fact p.Prime] [TopologicalSpace R] [IsTopologicalRing R] in
private theorem emultiplicity_mul_self_left (hp0 : (p : R) ∈ nonZeroDivisors R) (a : R) :
    emultiplicity (p : R) (p * a) = emultiplicity (p : R) a + 1 := by
  refine ENat.eq_of_forall_natCast_le_iff fun k ↦ ?_
  cases k with
  | zero => simp
  | succ k =>
    rw [Nat.cast_add, Nat.cast_one, ENat.add_le_add_iff_right ENat.one_ne_top,
      ← Nat.cast_one, ← Nat.cast_add, ← pow_dvd_iff_le_emultiplicity,
      ← pow_dvd_iff_le_emultiplicity, pow_succ',
      (isRegular_iff_mem_nonZeroDivisors.mpr hp0).left.dvd_cancel_left]

omit [Fact p.Prime] [TopologicalSpace R] [IsTopologicalRing R] in
private theorem iwahoriOrder_fin_two (hp0 : (p : R) ∈ nonZeroDivisors R) (a b c d : R) :
    iwahoriOrder (p : R) !![p * a, b; p * c, p * d] =
      min (min (2 * (1 + emultiplicity (p : R) a)) (2 * emultiplicity (p : R) b + 1))
        (min (2 * emultiplicity (p : R) c + 1) (2 * (1 + emultiplicity (p : R) d))) := by
  have hinf (f : Fin 2 → ℕ∞) : ⨅ i, f i = min (f 0) (f 1) :=
    le_antisymm (le_min (iInf_le _ _) (iInf_le _ _))
      (le_iInf (Fin.forall_fin_two.mpr ⟨min_le_left _ _, min_le_right _ _⟩))
  have hc (e : ℕ∞) : 2 * (e + 1) - 1 = 2 * e + 1 := by
    cases e with
    | top => simp
    | coe n => norm_cast
  have hd (e : ℕ∞) : 2 * (e + 1) + 1 - 1 = 2 * (e + 1) := by
    cases e with
    | top => simp
    | coe n => norm_cast
  simp only [iwahoriOrder_def, hinf]
  simp [emultiplicity_mul_self_left hp0, hc, hd, add_comm (1 : ℕ∞)]

variable (hI : I = span {(p : R)}) (hadic : IsAdic I) [IsAdicComplete I R]
  (hp0 : (p : R) ∈ nonZeroDivisors R) (hmp : 2 + 1 < p) {a b c d : R}

/-- **The `p`-valuation of the pro-`p` Iwahori subgroup of `GL₂(R)`** at the matrix
`(1 + pa, b; pc, 1 + pd)` is the minimum of `1 + v(a)`, `1/2 + v(b)`, `1/2 + v(c)` and
`1 + v(d)`, for `v` the `p`-adic valuation of `R`. -/
theorem iwahoriPValuation_fin_two_apply {g : upperUnitriangularCongruenceSubgroup (Fin 2) I}
    (hg : ((g : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) = !![1 + p * a, b; p * c, 1 + p * d]) :
    iwahoriPValuation hI hadic hp0 hmp g =
      min (min (1 + (emultiplicity (p : R) a : ℝ≥0∞)) (2⁻¹ + (emultiplicity (p : R) b : ℝ≥0∞)))
        (min (2⁻¹ + (emultiplicity (p : R) c : ℝ≥0∞))
          (1 + (emultiplicity (p : R) d : ℝ≥0∞))) := by
  have hsub : !![1 + p * a, b; p * c, 1 + p * d] - 1 = !![(p : R) * a, b; p * c, p * d] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hmono : Monotone fun e : ℕ∞ ↦ (e : ℝ≥0∞) / 2 := fun _ _ h ↦
    ENNReal.div_le_div_right (ENat.toENNReal_le.mpr h) _
  have hdiag (e : ℕ∞) : ((2 * (1 + e) : ℕ∞) : ℝ≥0∞) / 2 = 1 + e := by
    rw [ENat.toENNReal_mul, ENat.toENNReal_add]
    simp [ENNReal.mul_div_right_comm, ENNReal.div_self]
  have hoff (e : ℕ∞) : ((2 * e + 1 : ℕ∞) : ℝ≥0∞) / 2 = 2⁻¹ + e := by
    rw [ENat.toENNReal_add, ENat.toENNReal_mul, ENNReal.add_div]
    simp [ENNReal.mul_div_right_comm, ENNReal.div_self, add_comm]
  rw [iwahoriPValuation_apply, hg, hsub, iwahoriOrder_fin_two hp0, Nat.cast_ofNat,
    hmono.map_min, hmono.map_min, hmono.map_min, hdiag, hdiag, hoff, hoff]

/-- **The `p`-valuation of the pro-`p` Iwahori subgroup of `SL₂(R)`** at the matrix
`(1 + pa, b; pc, 1 + pd)` is the minimum of `1 + v(a)`, `1/2 + v(b)`, `1/2 + v(c)` and
`1 + v(d)`, for `v` the `p`-adic valuation of `R`. -/
theorem iwahoriPValuationSL_fin_two_apply
    {g : (upperUnitriangularCongruenceSubgroup (Fin 2) I).comap SpecialLinearGroup.toGL}
    (hg : ((g : SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) =
      !![1 + p * a, b; p * c, 1 + p * d]) :
    iwahoriPValuationSL hI hadic hp0 hmp g =
      min (min (1 + (emultiplicity (p : R) a : ℝ≥0∞)) (2⁻¹ + (emultiplicity (p : R) b : ℝ≥0∞)))
        (min (2⁻¹ + (emultiplicity (p : R) c : ℝ≥0∞))
          (1 + (emultiplicity (p : R) d : ℝ≥0∞))) := by
  rw [iwahoriPValuationSL_apply]
  exact iwahoriPValuation_fin_two_apply hI hadic hp0 hmp hg

end FinTwo

end TauCeti
