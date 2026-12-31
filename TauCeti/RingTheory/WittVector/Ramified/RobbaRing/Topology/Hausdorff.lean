/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WittVector.Ramified.RobbaRing.Topology.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import TauCeti.Analysis.Normed.Group.Ultra
import TauCeti.Topology.MetricSpace.Ultra.Completion

/-!
# The relative Robba ring is Hausdorff

The relative Robba ring `ℛ` (`TauCeti.RamifiedWittVector.ExtendedRobbaRing`) is the increasing union
of the Fréchet rings `B_(0,r]`, for `r → 0`, with the inductive limit topology. An inductive limit
of Hausdorff locally convex spaces need not be Hausdorff. This file proves that `ℛ` is Hausdorff,
for every power-multiplicative seminorm on the coefficient algebra `A`; neither perfectness nor
completeness of `A` is needed.

The proof constructs enough open subgroups. Let `t_n(w) = f(w_n) ^ (1 / qⁿ)` for a bounded ramified
Witt vector `w`. The fractions `w / πᵐ` with `t_n(w) ≤ cⁱ` for all `n ≤ m + i` form a subgroup
`H_i` of `ℛ`. The condition does not mention an exponent, and it bounds only finitely many
coordinates. Every fraction that is small enough on the circle with exponent `r` satisfies it, with
a bound that depends on `r`. So `H_i` and the small balls of the rings `B_(0,r]` together generate
an open subgroup that contains no other fractions than those of `H_i`. On the other hand, on an
annulus with exponents in `[s, 4 s]` a fraction of bounded norm in `H_i` is small on the circle with
exponent `2 s` if `i` is large: the coordinates with `n ≤ m + i` are small by the definition of
`H_i`, and the others by comparison with the exponent `4 s`. Hence no nonzero element lies in all
these open subgroups.

## Main results

* `TauCeti.RamifiedWittVector.ExtendedRobbaRing.instT2Space`: `ℛ` is Hausdorff.

## References

* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  Definition 5.1.1.
* P. Schneider, *Nonarchimedean functional analysis*, Springer Monographs in Mathematics (2002),
  §5.E.
-/

public section

namespace TauCeti.RamifiedWittVector

open Filter IsLocalRing MvPolynomial Set Topology

variable {O : Type*} [CommRing O] [IsLocalRing O] {π : O} {A : Type*}
  [Finite (ResidueField O)] [Fact (maximalIdeal O = Ideal.span {π})]
  [Fact (π ∈ nonZeroDivisors O)] [CommRing A] [Algebra O A]
  {F : Type*} [FunLike F A ℝ] [RingSeminormClass F A ℝ] {f : F} {c : ℝ}
  {hpow : IsPowMul f} {hπ : algebraMap O A π = 0} {hc : c ∈ Set.Ioo 0 1} {r : ℝ}

/-- The ramified Witt vectors. -/
local notation "W" => RamifiedWittVector π

/-- The bounded ramified Witt vectors. -/
local notation "Wᵇ" => boundedSubalgebra (π := π) (f := f)
  (hpow.isNonarchimedean_of_algebraMap_eq_zero (le_of_eq Fact.out) hπ)
  (hpow.apply_algebraMap_le_one_of_algebraMap_eq_zero (le_of_eq Fact.out) hπ) hπ

/-- The ring of functions on the punctured disc. -/
local notation "D" => PuncturedPeriodDiscRing hpow hπ hc

/-- The relative Robba ring. -/
local notation "R" => ExtendedRobbaRing hpow hπ hc

namespace ExtendedRobbaRing

/-! ### Fractions with small initial coordinates -/

/-- The difference of two fractions `v / πᵐ` and `w / πⁿ`, over the common denominator. -/
private theorem pow_mul_sub_eq_algebraMap {x y : R} {m n : ℕ} {v w : Wᵇ}
    (hx : algebraMap O R π ^ m * x = algebraMap Wᵇ R v)
    (hy : algebraMap O R π ^ n * y = algebraMap Wᵇ R w) :
    algebraMap O R π ^ (m + n) * (x - y) =
      algebraMap Wᵇ R (algebraMap O Wᵇ π ^ n * v - algebraMap O Wᵇ π ^ m * w) := by
  simp only [map_sub, map_mul, map_pow, ← IsScalarTower.algebraMap_apply, ← hx, ← hy]
  ring

variable (hpow hπ hc) in
/-- The subgroup `H_i` of the fractions `w / πᵐ` with `f(w_n) ^ (1 / qⁿ) ≤ cⁱ` for all
`n ≤ m + i`. -/
private noncomputable def smallFractions (i : ℕ) : AddSubgroup R :=
  .ofSub {x | ∃ (m : ℕ) (w : Wᵇ), algebraMap O R π ^ m * x = algebraMap Wᵇ R w ∧
      ∀ n ≤ m + i, gaussTerm f 1 1 (w : W A) n ≤ c ^ i}
    ⟨0, 0, 0, by simp, fun n _ ↦ by
      simpa [gaussTerm_def, Real.zero_rpow, Nat.card_pos.ne'] using pow_nonneg hc.1.le i⟩ <| by
    rintro x ⟨m, v, hv, hvt⟩ y ⟨n, w, hw, hwt⟩
    have hci := pow_nonneg hc.1.le i
    -- Multiplication by a power of `π` shifts the coordinates.
    have key {k l : ℕ} {u : Wᵇ} (hu : ∀ j ≤ k + i, gaussTerm f 1 1 (u : W A) j ≤ c ^ i) (j : ℕ)
        (hj : j ≤ k + l + i) :
        gaussTerm f 1 1 (algebraMap O (W A) π ^ l * (u : W A)) j ≤ c ^ i := by
      rw [gaussTerm_algebraMap_self_pow_mul hpow hπ one_ne_zero, one_pow, one_mul]
      split_ifs with hjl
      exacts [hci, hu _ (by omega)]
    refine ⟨m + n, _, by simpa only [← sub_eq_add_neg] using pow_mul_sub_eq_algebraMap hv hw,
      fun j hj ↦ ?_⟩
    have h := gaussTerm_aeval_le (f := f) (π := π) (c := 1) (ρ := 1) (n := j)
      (hpow.isNonarchimedean_of_algebraMap_eq_zero (le_of_eq Fact.out) hπ)
      (hpow.apply_algebraMap_le_one_of_algebraMap_eq_zero (le_of_eq Fact.out) hπ) zero_le_one
      le_rfl one_pos (Φ := X 0 - X 1) ((isHomogeneous_X _ _).sub (isHomogeneous_X _ _))
      (x := ![algebraMap O (W A) π ^ n * (v : W A), algebraMap O (W A) π ^ m * (w : W A)])
      hci (Fin.forall_fin_two.2 ⟨fun k hk ↦ key hvt k (by omega), fun k hk ↦ key hwt k (by omega)⟩)
    simpa using h

private theorem mem_smallFractions_iff {i : ℕ} {x : R} : x ∈ smallFractions hpow hπ hc i ↔
    ∃ (m : ℕ) (w : Wᵇ), algebraMap O R π ^ m * x = algebraMap Wᵇ R w ∧
      ∀ n ≤ m + i, gaussTerm f 1 1 (w : W A) n ≤ c ^ i := Iff.rfl

/-- An element of `B_(0,r]` is the fraction `w / πᵐ` if and only if its image in `ℛ` is. -/
private theorem pow_mul_of_eq_algebraMap_iff (hr : 0 < r) {m : ℕ} {w : Wᵇ} {z : D r} :
    algebraMap O R π ^ m * of hpow hπ hc hr z = algebraMap Wᵇ R w ↔
      algebraMap O (D r) π ^ m * z = algebraMap Wᵇ (D r) w := by
  rw [← (of_injective hr).eq_iff, map_mul, map_pow, AlgHom.map_algebraMap, AlgHom.commutes]

/-- The norm of a fraction on a circle is a Gauss norm. -/
private theorem gaussNorm_eq_of_pow_mul_eq {s : ℝ} (hs : 0 < s) (hsr : s ≤ r) {m : ℕ} {w : Wᵇ}
    {z : D r} (hz : algebraMap O (D r) π ^ m * z = algebraMap Wᵇ (D r) w) :
    gaussNorm f c s (w : W A) = c ^ m * ‖puncturedDiscToInterval hs le_rfl hsr z‖ := by
  have h := congr(puncturedDiscToInterval hs le_rfl hsr $hz)
  rw [map_mul, map_pow, AlgHom.map_algebraMap, AlgHom.commutes] at h
  rw [← norm_algebraMap_self_pow_mul_intervalRing, h, norm_algebraMap_intervalRing, max_self]

/-- **Fractions that are small on a circle lie in `H_i`.** -/
private theorem of_mem_smallFractions (hr : 0 < r) {i m : ℕ} {w : Wᵇ} {z : D r}
    (hz : algebraMap O (D r) π ^ m * z = algebraMap Wᵇ (D r) w)
    (h : ‖puncturedDiscToInterval hr le_rfl le_rfl z‖ < c ^ i * (c ^ i) ^ r) :
    of hpow hπ hc hr z ∈ smallFractions hpow hπ hc i := by
  refine mem_smallFractions_iff.2 ⟨m, w, (pow_mul_of_eq_algebraMap_iff hr).2 hz, fun n hn ↦ ?_⟩
  have hci : 0 < c ^ i := pow_pos hc.1 i
  have hle := (hasGaussNorm_of_mem_boundedSubalgebra _ _ hπ w.property hc.1.le hc.2.le
    hr.le).gaussTerm_le n
  rw [gaussNorm_eq_of_pow_mul_eq hr le_rfl hz, gaussTerm_eq_rpow_mul_pow (apply_nonneg f)] at hle
  refine (Real.rpow_le_rpow_iff (gaussTerm_nonneg (apply_nonneg f) zero_le_one _ n) hci.le hr).1 <|
    le_of_mul_le_mul_right (hle.trans ?_) (pow_pos hc.1 n)
  calc c ^ m * ‖puncturedDiscToInterval hr le_rfl le_rfl z‖
      ≤ c ^ m * (c ^ i * (c ^ i) ^ r) :=
      mul_le_mul_of_nonneg_left h.le (pow_nonneg hc.1.le m)
    _ = (c ^ i) ^ r * c ^ (m + i) := by ring
    _ ≤ (c ^ i) ^ r * c ^ n :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hc.1.le hc.2.le hn) (by positivity)

/-- Fractions approximate the elements of `B_(0,r]` on every annulus. -/
private theorem exists_pow_mul_eq_norm_sub_lt {s δ : ℝ} (hs : 0 < s) (hsr : s ≤ r) (hδ : 0 < δ)
    (y : D r) : ∃ (z : D r) (m : ℕ) (w : Wᵇ), algebraMap O (D r) π ^ m * z = algebraMap Wᵇ (D r) w ∧
      ‖puncturedDiscToInterval hs hsr le_rfl (y - z)‖ < δ := by
  obtain ⟨z, ⟨m, w, hz⟩, h⟩ :=
    (dense_setOf_pow_mul_eq_algebraMap_puncturedPeriodDiscRing (hpow := hpow) (hπ := hπ)
      (hc := hc) (r := r)).exists_mem_open
      (U := {z | ‖puncturedDiscToInterval hs hsr le_rfl (y - z)‖ < δ})
      (isOpen_lt (by fun_prop) continuous_const) ⟨y, by simpa using hδ⟩
  exact ⟨z, m, w, hz, h⟩

/-! ### The open subgroups -/

variable (hpow hπ hc) in
/-- The subgroup of `ℛ` of the elements of `B_(0,r]` of norm less than `δ` on the circle with
exponent `r`. -/
private noncomputable def circleBall (hr : 0 < r) {δ : ℝ} (hδ : 0 < δ) : AddSubgroup R :=
  ((IsUltrametricDist.ball_openAddSubgroup (IntervalRing hpow hπ hc hr hr) hδ).toAddSubgroup.comap
    ((puncturedDiscToInterval hr le_rfl le_rfl : D r →ₐ[Wᵇ] IntervalRing hpow hπ hc hr hr) :
      D r →+ IntervalRing hpow hπ hc hr hr)).map
      (of hpow hπ hc hr : D r →+ R)

private theorem mem_circleBall_iff (hr : 0 < r) {δ : ℝ} (hδ : 0 < δ) {x : R} :
    x ∈ circleBall hpow hπ hc hr hδ ↔ ∃ z : D r,
      ‖puncturedDiscToInterval hr le_rfl le_rfl z‖ < δ ∧ of hpow hπ hc hr z = x := by
  simp [circleBall, IsUltrametricDist.ball_openAddSubgroup, AddSubgroup.mem_map]

private theorem radius_pos (hc : 0 < c) (i : ℕ) (r : ℝ) : 0 < c ^ i * (c ^ i) ^ r :=
  mul_pos (pow_pos hc i) (Real.rpow_pos_of_pos (pow_pos hc i) r)

variable (hpow hπ hc) in
/-- The subgroup generated by `H_i` and a small ball of `B_(0,r]`. -/
private noncomputable def stageSubgroup (i : ℕ) (r : Ioi (0 : ℝ)) : AddSubgroup R :=
  smallFractions hpow hπ hc i ⊔ circleBall hpow hπ hc r.property (radius_pos hc.1 i r.val)

/-- The subgroups for smaller exponents are larger. -/
private theorem antitone_stageSubgroup (i : ℕ) : Antitone (stageSubgroup hpow hπ hc i) := by
  intro r' r (h : r'.val ≤ r.val)
  refine sup_le le_sup_left fun x hx ↦ ?_
  obtain ⟨y, hy, rfl⟩ := (mem_circleBall_iff ..).1 hx
  -- Write `y` as a small fraction and a function that is small on both circles.
  obtain ⟨z, m, w, hz, hyz⟩ := exists_pow_mul_eq_norm_sub_lt r'.property h
    (lt_min (radius_pos hc.1 i r'.val) (radius_pos hc.1 i r.val)) y
  have hr' := (norm_puncturedDiscToInterval_le r'.property h le_rfl le_rfl le_rfl h _).trans_lt hyz
  have hr := (norm_puncturedDiscToInterval_le r'.property h le_rfl h le_rfl le_rfl _).trans_lt hyz
  rw [← add_sub_cancel z y, map_add]
  refine AddSubgroup.add_mem_sup (of_mem_smallFractions r.property hz ?_) ?_
  · rw [← sub_sub_self y z, map_sub]
    exact (IsUltrametricDist.norm_sub_le_max _ _).trans_lt
      (max_lt hy (hr.trans_le (min_le_right _ _)))
  · refine (mem_circleBall_iff ..).2 ⟨puncturedDiscRestrict hpow hπ hc h (y - z), ?_, by simp⟩
    rw [puncturedDiscToInterval_puncturedDiscRestrict]
    exact hr'.trans_le (min_le_left _ _)

variable (hpow hπ hc) in
/-- The union of the subgroups generated by `H_i` and small balls. -/
private noncomputable def smallSubgroup (i : ℕ) : AddSubgroup R :=
  ⨆ r, stageSubgroup hpow hπ hc i r

/-- The open subgroup contains a ball of every `B_(0,r]`. -/
private theorem of_mem_smallSubgroup (hr : 0 < r) {i : ℕ} {z : D r}
    (hz : ‖puncturedDiscToInterval hr le_rfl le_rfl z‖ < c ^ i * (c ^ i) ^ r) :
    of hpow hπ hc hr z ∈ smallSubgroup hpow hπ hc i := by
  have h : of hpow hπ hc hr z ∈ stageSubgroup hpow hπ hc i ⟨r, hr⟩ :=
    AddSubgroup.mem_sup_right ((mem_circleBall_iff hr (radius_pos hc.1 i r)).2 ⟨z, hz, rfl⟩)
  exact AddSubgroup.mem_iSup_of_mem _ h

private theorem isOpen_smallSubgroup (i : ℕ) :
    IsOpen (smallSubgroup hpow hπ hc i : Set R) := by
  refine isOpen_addSubgroup_iff.2 fun r hr ↦ ?_
  have hball : {z : D r | ‖puncturedDiscToInterval hr le_rfl le_rfl z‖ < c ^ i * (c ^ i) ^ r} ∈
      𝓝 0 :=
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simpa using radius_pos hc.1 i r)
  have h := AddSubgroup.isOpen_of_mem_nhds
    ((smallSubgroup hpow hπ hc i).comap (of hpow hπ hc hr : D r →+ R))
    (mem_of_superset hball fun z hz ↦ of_mem_smallSubgroup hr hz)
  simpa only [AddSubgroup.coe_comap, AddMonoidHom.coe_ofClass] using h

/-- **The only fractions in the open subgroup are those of `H_i`.** -/
private theorem mem_smallFractions_of_mem_smallSubgroup {i m : ℕ} {w : Wᵇ} {x : R}
    (hx : algebraMap O R π ^ m * x = algebraMap Wᵇ R w) (h : x ∈ smallSubgroup hpow hπ hc i) :
    x ∈ smallFractions hpow hπ hc i := by
  obtain ⟨⟨r, hr⟩, h⟩ := (AddSubgroup.mem_iSup_of_directed
    (antitone_stageSubgroup i).directed_le).1 h
  obtain ⟨y, hy, b, hb, rfl⟩ := AddSubgroup.mem_sup.1 h
  obtain ⟨z, hz, rfl⟩ := (mem_circleBall_iff ..).1 hb
  refine add_mem hy ?_
  -- The summand in `B_(0,r]` is a difference of fractions.
  obtain ⟨n, v, hv, -⟩ := mem_smallFractions_iff.1 hy
  have hzw := pow_mul_sub_eq_algebraMap hx hv
  rw [add_sub_cancel_left] at hzw
  exact of_mem_smallFractions hr ((pow_mul_of_eq_algebraMap_iff hr).1 hzw) hz

/-! ### Separation -/

omit [Finite (ResidueField O)] [Fact (maximalIdeal O = Ideal.span {π})]
  [Fact (π ∈ nonZeroDivisors O)] [Algebra O A] in
/-- If the coordinates of `w` with `n ≤ m + i` are small, the Gauss norm for the exponent `2 s` is
small in comparison with those for the exponents `s` and `4 s`. -/
private theorem gaussNorm_two_mul_le (hc : c ∈ Set.Ioo 0 1) {s K M : ℝ} (hs : 0 ≤ s) {m i : ℕ}
    {w : W A} (h₁ : ∀ n, gaussTerm f c s w n ≤ c ^ m * K)
    (h₄ : ∀ n, gaussTerm f c (4 * s) w n ≤ c ^ m * K)
    (ht : ∀ n ≤ m + i, gaussTerm f 1 1 w n ≤ c ^ i) (hKM : K * (c ^ i) ^ s ≤ M)
    (hKM' : K * c ^ i ≤ M ^ 2) : gaussNorm f c (2 * s) w ≤ c ^ m * M := by
  refine gaussNorm_le fun n ↦ ?_
  have hc0 := hc.1
  have hK : 0 ≤ K := nonneg_of_mul_nonneg_right
    ((gaussTerm_nonneg (apply_nonneg f) hc0.le w 0).trans (h₁ 0)) (pow_pos hc0 m)
  have hM : 0 ≤ M := le_trans (by positivity) hKM
  have ht0 : 0 ≤ gaussTerm f 1 1 w n := gaussTerm_nonneg (apply_nonneg f) zero_le_one w n
  replace h₁ := h₁ n
  replace h₄ := h₄ n
  rw [gaussTerm_eq_rpow_mul_pow (apply_nonneg f)] at h₁ h₄ ⊢
  set t := gaussTerm f 1 1 w n
  rcases le_or_gt n (m + i) with hn | hn
  · calc t ^ (2 * s) * c ^ n = t ^ s * c ^ n * t ^ s := by
          rw [two_mul, Real.rpow_add_of_nonneg ht0 hs hs]; ring
      _ ≤ c ^ m * K * (c ^ i) ^ s := by
          have := Real.rpow_le_rpow ht0 (ht n hn) hs
          have h0 : 0 ≤ t ^ s * c ^ n := by positivity
          exact mul_le_mul h₁ this (by positivity) (h0.trans h₁)
      _ ≤ c ^ m * M := by rw [mul_assoc]; gcongr
  · refine (sq_le_sq₀ (by positivity) (by positivity)).1 ?_
    calc (t ^ (2 * s) * c ^ n) ^ 2 = t ^ (4 * s) * c ^ n * c ^ n := by
          rw [show 4 * s = 2 * s + 2 * s by ring,
            Real.rpow_add_of_nonneg ht0 (by positivity) (by positivity)]
          ring
      _ ≤ c ^ m * K * c ^ (m + i) := by
          have h0 : 0 ≤ t ^ (4 * s) * c ^ n := by positivity
          exact mul_le_mul h₄ (pow_le_pow_of_le_one hc.1.le hc.2.le hn.le) (by positivity)
            (h0.trans h₄)
      _ = (c ^ m) ^ 2 * (K * c ^ i) := by ring
      _ ≤ (c ^ m * M) ^ 2 := by rw [mul_pow]; gcongr

/-- An element of `B_(0,4 s]` that lies in all the open subgroups vanishes on the circle with
exponent `2 s`. -/
private theorem puncturedDiscToInterval_eq_zero_of_forall_mem {s : ℝ} (hs : 0 < s) {y : D (4 * s)}
    (hy : ∀ i, of hpow hπ hc (mul_pos four_pos hs) y ∈ smallSubgroup hpow hπ hc i) :
    puncturedDiscToInterval (mul_pos two_pos hs) le_rfl (by linarith) y = 0 := by
  refine norm_le_zero_iff.1 (le_of_forall_gt_imp_ge_of_dense fun ε hε ↦ ?_)
  have h4 : 0 < 4 * s := by positivity
  have h14 : s ≤ 4 * s := by linarith
  have h12 : s ≤ 2 * s := by linarith
  have h24 : 2 * s ≤ 4 * s := by linarith
  let K := max ‖puncturedDiscToInterval hs h14 le_rfl y‖ 1
  have htend : Tendsto (fun i : ℕ ↦ c ^ i) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hc.1.le hc.2
  obtain ⟨i, hi, hi'⟩ : ∃ i : ℕ, K * (c ^ i) ^ s ≤ ε ∧ K * c ^ i ≤ ε ^ 2 := by
    refine (((((htend.rpow_const (.inr hs.le)).const_mul K).eventually_le_const ?_)).and
      ((htend.const_mul K).eventually_le_const ?_)).exists
    · simpa [Real.zero_rpow hs.ne'] using hε
    · simpa using pow_pos hε 2
  -- Approximate `y` by a fraction `z`, which lies in `H_i`.
  obtain ⟨z, n, v, hz, hyz⟩ := exists_pow_mul_eq_norm_sub_lt hs h14
    (lt_min (radius_pos hc.1 i (4 * s)) (lt_min hε one_pos)) y
  have hzU : of hpow hπ hc h4 z ∈ smallSubgroup hpow hπ hc i := by
    rw [← sub_sub_self y z, map_sub]
    exact sub_mem (hy i) <| of_mem_smallSubgroup h4 <| (norm_puncturedDiscToInterval_le hs h14
      le_rfl h14 le_rfl le_rfl _).trans_lt (hyz.trans_le (min_le_left _ _))
  obtain ⟨m, w, hw, hwt⟩ := mem_smallFractions_iff.1 <| mem_smallFractions_of_mem_smallSubgroup
    ((pow_mul_of_eq_algebraMap_iff h4).2 hz) hzU
  rw [pow_mul_of_eq_algebraMap_iff h4] at hw
  have hzK : ‖puncturedDiscToInterval hs h14 le_rfl z‖ ≤ K := by
    rw [← sub_sub_self y z, map_sub]
    exact (IsUltrametricDist.norm_sub_le_max _ _).trans
      (max_le_max le_rfl (hyz.le.trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hterm {ρ : ℝ} (hρ : 0 < ρ) (hsρ : s ≤ ρ) (hρ4 : ρ ≤ 4 * s) (n : ℕ) :
      gaussTerm f c ρ (w : W A) n ≤ c ^ m * K := by
    refine ((hasGaussNorm_of_mem_boundedSubalgebra _ _ hπ w.property hc.1.le hc.2.le
      hρ.le).gaussTerm_le n).trans ?_
    rw [gaussNorm_eq_of_pow_mul_eq hρ hρ4 hw]
    exact mul_le_mul_of_nonneg_left
      ((norm_puncturedDiscToInterval_le hs h14 le_rfl hsρ le_rfl hρ4 z).trans hzK)
      (pow_nonneg hc.1.le m)
  have hz2 :=
    gaussNorm_two_mul_le hc hs.le (hterm hs le_rfl h14) (hterm h4 h14 le_rfl) hwt hi hi'
  rw [gaussNorm_eq_of_pow_mul_eq (by positivity) h24 hw] at hz2
  rw [← sub_add_cancel y z, map_add]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
    ((norm_puncturedDiscToInterval_le hs h14 le_rfl h12 le_rfl h24 _).trans
      (hyz.le.trans ((min_le_right _ _).trans (min_le_left _ _))))
    (le_of_mul_le_mul_left hz2 (pow_pos hc.1 m)))

/-- **The relative Robba ring is Hausdorff** for the inductive limit topology. -/
instance instT2Space : T2Space R := by
  refine IsTopologicalAddGroup.t2Space_of_zero_sep fun x hx ↦ ?_
  by_contra! h
  refine hx (induction_on x (p := fun x ↦ (∀ U ∈ 𝓝 0, x ∈ U) → x = 0) (fun r hr y hy ↦ ?_) h)
  obtain ⟨s, rfl⟩ : ∃ s, r = 4 * s := ⟨r / 4, by ring⟩
  have hs : 0 < s := by linarith
  have h0 := puncturedDiscToInterval_eq_zero_of_forall_mem hs fun i ↦
    hy _ ((isOpen_smallSubgroup i).mem_nhds (zero_mem _))
  rw [(map_eq_zero_iff _ (puncturedDiscToInterval_injective ..)).1 h0, map_zero]

end ExtendedRobbaRing

end TauCeti.RamifiedWittVector
