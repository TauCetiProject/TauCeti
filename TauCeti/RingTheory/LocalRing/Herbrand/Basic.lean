/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.RingTheory.LocalRing.RamificationGroup.Basic
import Mathlib.Analysis.Convex.Slope
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.IntermediateValue

/-!
# The Herbrand function of a group acting on a local ring

Let a group `G` act by ring automorphisms on a local ring `S`, with lower ramification groups
`G_t = TauCeti.IsLocalRing.ramificationGroupReal G S t`, the groups `G_{⌈t⌉}` of the elements
acting trivially on `S ⧸ 𝔪 ^ (⌈t⌉ + 1)`. The **Herbrand function** of the action is

`φ(u) = ∫_0^u #G_t / #G_0 dt`,

its **inverse Herbrand function** `ψ(v)` is the infimum of the `u` with `v ≤ φ(u)` (the least
such `u` when `G` is finite), and the **upper numbering** of the ramification groups is
`G^v = G_{ψ(v)}`. For a finite Galois extension `L/K` of fields complete for a discrete
valuation, with `G = Gal(L/K)` acting on the integer ring of `L`, these are the classical
`φ_{L/K}`, `ψ_{L/K}` and `Gal(L/K)^v`; nothing here uses completeness, a discrete valuation, or
finiteness of the residue field.

For finite `G` the integrand is an antitone step function, constant on each interval `(i - 1, i]`
with `i : ℤ`, equal to `#G / #G_0` on `(-∞, -1]` and to `1` on `(-1, 0]`, and bounded below by
`1 / #G_0`. Hence `φ` is a continuous, strictly increasing, concave, piecewise linear bijection of
`ℝ`, the identity on `[-1, 0]`, with the finite-sum formula `φ(m) = (#G_1 + ⋯ + #G_m) / #G_0` at
every natural number `m`. It is packaged as the order automorphism `herbrandOrderIso G S` of `ℝ`,
whose inverse is `ψ`. Only values on `[-1, ∞)` carry arithmetic meaning, and `φ` and `ψ` preserve
that half-line. Although `φ(m)` need not be an integer, `ψ(n)` is a natural number for every
natural number `n`, since `#G_{m+1}` divides `#G_i` for `i ≤ m + 1`.

The upper numbering is related to the lower one by `G^{φ(u)} = G_u`, and its trace on a subgroup
`H` is `H ∩ G^v = H^{φ_H(ψ_G(v))}`. Its point, the compatibility `(G / H)^v = G^v H / H` with
quotients, needs a discrete valuation ring and a separable residue extension; it is
`TauCeti.IsLocalRing.map_mk'_upperRamificationGroup`.

## Main definitions

* `TauCeti.IsLocalRing.herbrandFun G S`: the Herbrand function `φ`.
* `TauCeti.IsLocalRing.inverseHerbrandFun G S`: the inverse Herbrand function `ψ`.
* `TauCeti.IsLocalRing.upperRamificationGroup G S v`: the upper ramification group `G^v`.
* `TauCeti.IsLocalRing.herbrandOrderIso G S`: `φ` as an order automorphism of `ℝ`, for finite `G`.
* `TauCeti.IsLocalRing.psiNat G S`: the integral inverse Herbrand function `ψℕ : ℕ → ℕ`.

## Main results

* `TauCeti.IsLocalRing.herbrandFun_strictMono`, `TauCeti.IsLocalRing.continuous_herbrandFun`,
  `TauCeti.IsLocalRing.concaveOn_herbrandFun`: `φ` is strictly increasing, continuous and
  concave.
* `TauCeti.IsLocalRing.herbrandFun_sub_herbrandFun_of_forall_eq`: `φ` is affine of slope
  `#H / #G_0` on an interval where the filtration is constantly `H`.
* `TauCeti.IsLocalRing.herbrandFun_eq_self_of_mem_Icc`,
  `TauCeti.IsLocalRing.inverseHerbrandFun_eq_self_of_mem_Icc`: `φ` and `ψ` are the identity on
  `[-1, 0]`.
* `TauCeti.IsLocalRing.herbrandFun_of_mem_Icc`, `TauCeti.IsLocalRing.herbrandFun_natCast`,
  `TauCeti.IsLocalRing.herbrandFun_natCast_sub_one`,
  `TauCeti.IsLocalRing.herbrandFun_sub_one_of_card_mul_eq_sum`: the finite-sum formula and
  Serre's arithmetic relation.
* `TauCeti.IsLocalRing.herbrandFun_inverseHerbrandFun`,
  `TauCeti.IsLocalRing.inverseHerbrandFun_herbrandFun`: `φ ∘ ψ = id` and `ψ ∘ φ = id`.
* `TauCeti.IsLocalRing.inverseHerbrandFun_natCast_eq_natCast_iff`,
  `TauCeti.IsLocalRing.exists_inverseHerbrandFun_natCast_eq_natCast`,
  `TauCeti.IsLocalRing.coe_psiNat`, `TauCeti.IsLocalRing.psiNat_eq_iff`: `ψ(n) = m` exactly when
  `#G_1 + ⋯ + #G_m = n · #G_0`, and `ψ(n)` is the natural number `ψℕ(n)`.
* `TauCeti.IsLocalRing.upperRamificationGroup_herbrandFun`: `G^{φ(u)} = G_u`.
* `TauCeti.IsLocalRing.subgroupOf_upperRamificationGroup`: `H ∩ G^v = H^{φ_H(ψ_G(v))}`.
* `TauCeti.IsLocalRing.upperRamificationGroup_eq_of_herbrandFun_lt_of_le`: `G^v = G_i` for
  `φ(i - 1) < v ≤ φ(i)`.
* `TauCeti.IsLocalRing.upperRamificationGroup_le_ramificationGroup_one`: `G^v ≤ G_1` for `v > 0`.
* `TauCeti.IsLocalRing.iInf_upperRamificationGroup_eq_ker`,
  `TauCeti.IsLocalRing.exists_forall_upperRamificationGroup_eq_ker`,
  `TauCeti.IsLocalRing.exists_forall_upperRamificationGroup_eq_bot`: stabilization at the action
  kernel (and at `⊥` when the action is faithful) on a Noetherian local ring.
* `TauCeti.IsLocalRing.herbrandFun_eq_of_ramificationGroup_eq_comap`,
  `TauCeti.IsLocalRing.inverseHerbrandFun_eq_of_ramificationGroup_eq_comap`,
  `TauCeti.IsLocalRing.upperRamificationGroup_eq_comap_of_ramificationGroup_eq_comap`: transport
  along bijective homomorphisms preserving the lower filtration or compatible with the action.

## References

* [J.-P. Serre, *Corps Locaux*][serre1968], Chapter IV, §3.
* J.-P. Serre, *Sur les corps locaux à corps résiduel algébriquement clos*, Bull. Soc. Math.
  France 89 (1961), n° 3.1, formula (5) and the properties of `φ` and `ψ`, for totally ramified
  extensions with algebraically closed residue field.

The integral inverse `psiNat` API and Herbrand transport results are generalized from
`TauCeti.NumberTheory.LocalField.Herbrand.Basic`.
-/

public section
noncomputable section

open MeasureTheory Set intervalIntegral Filter

namespace TauCeti.IsLocalRing

variable (G : Type*) [Group G] (S : Type*) [CommRing S] [IsLocalRing S] [MulSemiringAction G S]

/-! ### Definitions -/

/-- The **Herbrand function** `φ(u) = ∫_0^u #G_t / #G_0 dt` of a group `G` acting on a local ring
`S`, where `G_t = ramificationGroupReal G S t` is the lower ramification group `G_{⌈t⌉}`. For
`t > -1` the group `G_t` lies in `G_0`, so the integrand is `1 / [G_0 : G_t]` there. Only the
values on `[-1, ∞)` carry arithmetic meaning; for finite `G` the function is an order
automorphism of `ℝ` (`herbrandOrderIso`). -/
def herbrandFun (u : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..u,
    (Nat.card (ramificationGroupReal G S t) : ℝ) / Nat.card (ramificationGroup G S 0)

/-- The integral formula defining the Herbrand function. -/
theorem herbrandFun_def (u : ℝ) :
    herbrandFun G S u = ∫ t in (0 : ℝ)..u,
      (Nat.card (ramificationGroupReal G S t) : ℝ) / Nat.card (ramificationGroup G S 0) :=
  (rfl)

/-- The **inverse Herbrand function** `ψ(v)`, the infimum of the `u` with `v ≤ φ(u)`. For finite
`G` this infimum is attained and `ψ` is the inverse of the Herbrand function
(`herbrandOrderIso_symm_apply`). -/
def inverseHerbrandFun (v : ℝ) : ℝ :=
  sInf {u : ℝ | v ≤ herbrandFun G S u}

/-- The defining formula of the inverse Herbrand function. -/
theorem inverseHerbrandFun_def (v : ℝ) :
    inverseHerbrandFun G S v = sInf {u : ℝ | v ≤ herbrandFun G S u} :=
  (rfl)

/-- The **upper ramification group** `G^v = G_{ψ(v)}` of a group `G` acting on a local ring `S`,
the numbering under which `G^{φ(u)} = G_u` (`upperRamificationGroup_herbrandFun`). -/
def upperRamificationGroup (v : ℝ) : Subgroup G :=
  ramificationGroupReal G S (inverseHerbrandFun G S v)

/-- The upper ramification group at `v` is the lower one at `ψ(v)`. -/
theorem upperRamificationGroup_def (v : ℝ) :
    upperRamificationGroup G S v = ramificationGroupReal G S (inverseHerbrandFun G S v) :=
  (rfl)

variable {G S} in
/-- Membership in the upper ramification groups: `σ ∈ G^v ↔ σ ∈ G_{ψ(v)}`. -/
@[simp]
theorem mem_upperRamificationGroup_iff {v : ℝ} {σ : G} :
    σ ∈ upperRamificationGroup G S v ↔
      σ ∈ ramificationGroupReal G S (inverseHerbrandFun G S v) := by
  rw [upperRamificationGroup_def]

/-- Every upper ramification group is normal. -/
instance instNormalUpperRamificationGroup (v : ℝ) : (upperRamificationGroup G S v).Normal := by
  rw [upperRamificationGroup_def]
  infer_instance

/-- The **integral inverse Herbrand function** `ψℕ : ℕ → ℕ` (`coe_psiNat`) for a finite group
`G`. -/
def psiNat (n : ℕ) : ℕ := ⌊inverseHerbrandFun G S n⌋₊

theorem psiNat_def (n : ℕ) : psiNat G S n = ⌊inverseHerbrandFun G S n⌋₊ := (rfl)

/-- The Herbrand function vanishes at `0`. -/
@[simp]
theorem herbrandFun_zero : herbrandFun G S 0 = 0 :=
  integral_same

/-! ### The integrand -/

section Finite

variable [Finite G]

/-- The integrand `#G_t / #G_0` of the Herbrand function. -/
private def herbrandDensity (t : ℝ) : ℝ :=
  Nat.card (ramificationGroupReal G S t) / Nat.card (ramificationGroup G S 0)

private theorem natCard_ramificationGroup_zero_pos :
    (0 : ℝ) < Nat.card (ramificationGroup G S 0) := by
  exact_mod_cast Nat.card_pos

private theorem herbrandDensity_antitone : Antitone (herbrandDensity G S) := fun s t hst ↦ by
  unfold herbrandDensity
  gcongr
  exact Subgroup.card_le_of_le (ramificationGroupReal_antitone G S hst)

private theorem intervalIntegrable_herbrandDensity (a b : ℝ) :
    IntervalIntegrable (herbrandDensity G S) volume a b :=
  (herbrandDensity_antitone G S).intervalIntegrable

private theorem inv_le_herbrandDensity (t : ℝ) :
    (Nat.card (ramificationGroup G S 0) : ℝ)⁻¹ ≤ herbrandDensity G S t := by
  rw [herbrandDensity, div_eq_mul_inv]
  refine le_mul_of_one_le_left (by positivity) ?_
  exact_mod_cast Nat.card_pos

/-! ### The Herbrand function -/

/-- The increment of the Herbrand function over `[a, b]` is the integral of `#G_t / #G_0`. -/
theorem herbrandFun_sub_herbrandFun (a b : ℝ) :
    herbrandFun G S b - herbrandFun G S a = ∫ t in a..b,
      (Nat.card (ramificationGroupReal G S t) : ℝ) / Nat.card (ramificationGroup G S 0) :=
  integral_interval_sub_left (intervalIntegrable_herbrandDensity G S 0 b)
    (intervalIntegrable_herbrandDensity G S 0 a)

/-- On an interval `[a, b]` over which the lower ramification filtration is constantly `H`, that
is `G_t = H` for every `a < t ≤ b`, the Herbrand function is affine of slope `#H / #G_0`. -/
theorem herbrandFun_sub_herbrandFun_of_forall_eq {a b : ℝ} (hab : a ≤ b) {H : Subgroup G}
    (h : ∀ t : ℝ, a < t → t ≤ b → ramificationGroupReal G S t = H) :
    herbrandFun G S b - herbrandFun G S a =
      (b - a) * (Nat.card H / Nat.card (ramificationGroup G S 0)) := by
  rw [herbrandFun_sub_herbrandFun, ← smul_eq_mul, ← intervalIntegral.integral_const]
  refine integral_congr_ae (Eventually.of_forall fun t ht ↦ ?_)
  rw [uIoc_of_le hab] at ht
  rw [h t ht.1 ht.2]

/-- On an interval `[a, b] ⊆ [i - 1, i]` with `i : ℤ` the Herbrand function is affine of slope
`#G_i / #G_0`. -/
theorem herbrandFun_sub_herbrandFun_of_le {i : ℤ} {a b : ℝ} (ha : (i : ℝ) - 1 ≤ a) (hab : a ≤ b)
    (hb : b ≤ i) :
    herbrandFun G S b - herbrandFun G S a =
      (b - a) * (Nat.card (ramificationGroup G S i) / Nat.card (ramificationGroup G S 0)) :=
  herbrandFun_sub_herbrandFun_of_forall_eq G S hab fun _ ht₁ ht₂ ↦
    ramificationGroupReal_eq_of_sub_one_lt_of_le G S (ha.trans_lt ht₁) (ht₂.trans hb)

private theorem div_le_herbrandFun_sub {a b : ℝ} (hab : a ≤ b) :
    (b - a) / Nat.card (ramificationGroup G S 0) ≤ herbrandFun G S b - herbrandFun G S a := by
  rw [herbrandFun_sub_herbrandFun, div_eq_mul_inv, ← smul_eq_mul,
    ← intervalIntegral.integral_const]
  exact integral_mono_on hab intervalIntegrable_const (intervalIntegrable_herbrandDensity G S a b)
    fun t _ ↦ inv_le_herbrandDensity G S t

private theorem herbrandFun_sub_le_mul {a b : ℝ} (hab : a ≤ b) :
    herbrandFun G S b - herbrandFun G S a ≤ (b - a) * herbrandDensity G S a := by
  rw [herbrandFun_sub_herbrandFun, ← smul_eq_mul, ← intervalIntegral.integral_const]
  exact integral_mono_on hab (intervalIntegrable_herbrandDensity G S a b) intervalIntegrable_const
    fun t ht ↦ herbrandDensity_antitone G S ht.1

private theorem mul_le_herbrandFun_sub {a b : ℝ} (hab : a ≤ b) :
    (b - a) * herbrandDensity G S b ≤ herbrandFun G S b - herbrandFun G S a := by
  rw [herbrandFun_sub_herbrandFun, ← smul_eq_mul, ← intervalIntegral.integral_const]
  exact integral_mono_on hab intervalIntegrable_const (intervalIntegrable_herbrandDensity G S a b)
    fun t ht ↦ herbrandDensity_antitone G S ht.2

/-- The Herbrand function of a finite group is strictly increasing. -/
theorem herbrandFun_strictMono : StrictMono (herbrandFun G S) := fun a b hab ↦ by
  have h := div_le_herbrandFun_sub G S hab.le
  have : 0 < (b - a) / Nat.card (ramificationGroup G S 0) :=
    div_pos (sub_pos.2 hab) (natCard_ramificationGroup_zero_pos G S)
  linarith

@[simp] theorem herbrandFun_le_herbrandFun_iff {u v : ℝ} :
    herbrandFun G S u ≤ herbrandFun G S v ↔ u ≤ v := (herbrandFun_strictMono G S).le_iff_le

@[simp] theorem herbrandFun_lt_herbrandFun_iff {u v : ℝ} :
    herbrandFun G S u < herbrandFun G S v ↔ u < v := (herbrandFun_strictMono G S).lt_iff_lt

@[simp] theorem herbrandFun_inj {u v : ℝ} :
    herbrandFun G S u = herbrandFun G S v ↔ u = v := (herbrandFun_strictMono G S).injective.eq_iff

/-- The Herbrand function of a finite group is continuous. -/
@[fun_prop]
theorem continuous_herbrandFun : Continuous (herbrandFun G S) :=
  continuous_primitive (intervalIntegrable_herbrandDensity G S) 0

/-- The Herbrand function of a finite group is **concave**: the integrand `#G_t / #G_0` is
antitone. -/
theorem concaveOn_herbrandFun : ConcaveOn ℝ univ (herbrandFun G S) :=
  concaveOn_of_slope_anti_adjacent convex_univ fun {u v w} _ _ huv hvw ↦
    calc (herbrandFun G S w - herbrandFun G S v) / (w - v)
        ≤ herbrandDensity G S v :=
          (div_le_iff₀' (sub_pos.2 hvw)).2 (herbrandFun_sub_le_mul G S hvw.le)
      _ ≤ (herbrandFun G S v - herbrandFun G S u) / (v - u) :=
          (le_div_iff₀' (sub_pos.2 huv)).2 (mul_le_herbrandFun_sub G S huv.le)

/-- The Herbrand function is the identity on `[-1, 0]`. -/
theorem herbrandFun_eq_self_of_mem_Icc {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 0) :
    herbrandFun G S u = u := by
  have h := herbrandFun_sub_herbrandFun_of_le G S (i := 0) (by simpa using hu.1) hu.2 (by simp)
  rw [div_self (natCard_ramificationGroup_zero_pos G S).ne', herbrandFun_zero] at h
  linarith

/-- The Herbrand function fixes `-1`. -/
@[simp]
theorem herbrandFun_neg_one : herbrandFun G S (-1) = -1 :=
  herbrandFun_eq_self_of_mem_Icc G S ⟨le_rfl, by norm_num⟩

/-- Below `-1`, `herbrandFun` is affine of slope `#G / #G_0` passing through `(-1, -1)`. -/
theorem herbrandFun_of_le_neg_one {u : ℝ} (hu : u ≤ -1) :
    herbrandFun G S u = -1 + (u + 1) * (Nat.card G / Nat.card (ramificationGroup G S 0)) := by
  have h := herbrandFun_sub_herbrandFun_of_forall_eq G S hu (H := ⊤) fun _ _ ht ↦
    ramificationGroupReal_eq_top_of_le_neg_one G S ht
  rw [herbrandFun_neg_one, Nat.card_congr Subgroup.topEquiv.toEquiv] at h
  linarith

/-- The Herbrand function is the identity on `[-1, u]` as long as the lower ramification
filtration is constant from `0` through `u`. For `u ≤ 0` the hypothesis `h` is vacuous and the
conclusion is `herbrandFun_eq_self_of_mem_Icc`. -/
theorem herbrandFun_eq_self_of_forall_eq {u : ℝ} (hu : -1 ≤ u)
    (h : ∀ t : ℝ, 0 < t → t ≤ u → ramificationGroupReal G S t = ramificationGroup G S 0) :
    herbrandFun G S u = u := by
  rcases le_total u 0 with hu₀ | hu₀
  · exact herbrandFun_eq_self_of_mem_Icc G S ⟨hu, hu₀⟩
  have h' := herbrandFun_sub_herbrandFun_of_forall_eq G S hu₀ h
  rw [div_self (natCard_ramificationGroup_zero_pos G S).ne', herbrandFun_zero] at h'
  linarith

/-- The **finite-sum formula** for the Herbrand function: for `m : ℕ` and `m ≤ u ≤ m + 1`,
`φ(u) = (#G_1 + ⋯ + #G_m + (u - m) #G_{m+1}) / #G_0`. -/
theorem herbrandFun_of_mem_Icc (m : ℕ) {u : ℝ} (h₁ : (m : ℝ) ≤ u) (h₂ : u ≤ m + 1) :
    herbrandFun G S u =
      (∑ i ∈ Finset.Icc 1 m, (Nat.card (ramificationGroup G S i) : ℝ) +
        (u - m) * Nat.card (ramificationGroup G S (m + 1 : ℕ))) /
        Nat.card (ramificationGroup G S 0) := by
  have hstep := herbrandFun_sub_herbrandFun_of_le G S (i := (m + 1 : ℕ)) (by push_cast; linarith)
    h₁ (by push_cast; linarith)
  induction m generalizing u with
  | zero =>
    rw [Nat.cast_zero, herbrandFun_zero] at hstep
    rw [Finset.Icc_eq_empty (by norm_num), Finset.sum_empty]
    linear_combination hstep
  | succ m ih =>
    have hm := ih (u := (m + 1 : ℕ)) (by push_cast; linarith) (by push_cast; linarith)
      (herbrandFun_sub_herbrandFun_of_le G S (i := (m + 1 : ℕ)) (by push_cast; linarith)
        (by push_cast; linarith) (by push_cast; linarith))
    rw [Finset.sum_Icc_succ_top (by omega)]
    rw [hm] at hstep
    push_cast at hstep ⊢
    linear_combination hstep

/-- The Herbrand function at a natural number `m`: `φ(m) = (#G_1 + ⋯ + #G_m) / #G_0`. -/
theorem herbrandFun_natCast (m : ℕ) :
    herbrandFun G S m =
      (∑ i ∈ Finset.Icc 1 m, (Nat.card (ramificationGroup G S i) : ℝ)) /
        Nat.card (ramificationGroup G S 0) := by
  rw [herbrandFun_of_mem_Icc G S m le_rfl (by linarith), sub_self, zero_mul, add_zero]

/-- The value `φ(j - 1) + 1` is the sum of the orders of the lower ramification groups at
indices `0` to `j - 1` divided by the order of the inertia group. -/
theorem herbrandFun_natCast_sub_one (j : ℕ) :
    herbrandFun G S ((j : ℝ) - 1) =
      (∑ k ∈ Finset.range j, (Nat.card (ramificationGroup G S k) : ℝ)) /
        Nat.card (ramificationGroup G S 0) - 1 := by
  cases j with
  | zero =>
    simp [herbrandFun_neg_one]
  | succ m =>
    have hsum : (∑ k ∈ Finset.range (m + 1), (Nat.card (ramificationGroup G S k) : ℝ)) =
        Nat.card (ramificationGroup G S 0) +
          ∑ i ∈ Finset.Icc 1 m, (Nat.card (ramificationGroup G S i) : ℝ) := by
      rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos m), Nat.succ_eq_add_one m,
        Finset.Ico_add_one_right_eq_Icc]
      simp only [Nat.cast_zero]
    rw [Nat.cast_succ, add_sub_cancel_right, herbrandFun_natCast, hsum, add_div,
      div_self (Nat.cast_ne_zero.2 Nat.card_pos.ne')]
    ring

/-- Arithmetic core of Serre's lemma: if `#G_0 · n = ∑ k ∈ range j, #G_k` in `ℕ∞` with `n ≠ ⊤`,
then `φ_G(j - 1) = n.toNat - 1`. -/
theorem herbrandFun_sub_one_of_card_mul_eq_sum {j : ℕ} {n : ℕ∞} (hn : n ≠ ⊤)
    (hsum : (Nat.card (ramificationGroup G S 0) : ℕ∞) * n =
      ∑ k ∈ Finset.range j, (Nat.card (ramificationGroup G S k) : ℕ∞)) :
    herbrandFun G S ((j : ℝ) - 1) = (n.toNat : ℝ) - 1 := by
  obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.1 hn
  have hsumReal : (Nat.card (ramificationGroup G S 0) : ℝ) * n =
      ∑ k ∈ Finset.range j, (Nat.card (ramificationGroup G S k) : ℝ) := by
    exact_mod_cast hsum
  rw [herbrandFun_natCast_sub_one, ENat.toNat_natCast, ← hsumReal,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 Nat.card_pos.ne')]

/-- The Herbrand function of a finite group is a bijection of `ℝ`: its slope is at least
`1 / #G_0` everywhere. -/
theorem herbrandFun_surjective : Function.Surjective (herbrandFun G S) := by
  have hg := natCard_ramificationGroup_zero_pos G S
  -- The linear bounds `φ(u) ≥ u / #G_0` for `u ≥ 0` and `φ(u) ≤ u / #G_0` for `u ≤ 0`.
  have htop : Tendsto (herbrandFun G S) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (tendsto_id.atTop_div_const hg)
    filter_upwards [eventually_ge_atTop 0] with u hu
    simpa only [id, herbrandFun_zero, sub_zero] using div_le_herbrandFun_sub G S hu
  have hbot : Tendsto (herbrandFun G S) atBot atBot := by
    refine tendsto_atBot_mono' atBot ?_ (tendsto_id.atBot_div_const hg)
    filter_upwards [eventually_le_atBot 0] with u hu
    have h := div_le_herbrandFun_sub G S hu
    rw [herbrandFun_zero, zero_sub, zero_sub, neg_div, neg_le_neg_iff] at h
    exact h
  exact (continuous_herbrandFun G S).surjective htop hbot

/-- The Herbrand function of a finite group as an order automorphism of `ℝ`. Its forward map is
`herbrandFun G S` and its inverse is `inverseHerbrandFun G S`. -/
def herbrandOrderIso : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective (herbrandFun G S) (herbrandFun_strictMono G S)
    (herbrandFun_surjective G S)

@[simp]
theorem herbrandOrderIso_apply (u : ℝ) : herbrandOrderIso G S u = herbrandFun G S u :=
  (rfl)
@[simp]
theorem herbrandOrderIso_symm_apply (v : ℝ) :
    (herbrandOrderIso G S).symm v = inverseHerbrandFun G S v := by
  have hset : {u : ℝ | v ≤ herbrandFun G S u} = Ici ((herbrandOrderIso G S).symm v) := by
    ext u
    rw [mem_ofPred_eq, mem_Ici, ← herbrandOrderIso_apply, OrderIso.symm_apply_le]
  rw [inverseHerbrandFun_def, hset, csInf_Ici]

/-- The inverse of `herbrandOrderIso G S` is the inverse Herbrand function. -/
theorem coe_herbrandOrderIso_symm : ⇑(herbrandOrderIso G S).symm = inverseHerbrandFun G S :=
  funext (herbrandOrderIso_symm_apply G S)

/-! ### The inverse Herbrand function -/

/-- The Herbrand function undoes its inverse: `φ(ψ(v)) = v`. -/
@[simp]
theorem herbrandFun_inverseHerbrandFun (v : ℝ) :
    herbrandFun G S (inverseHerbrandFun G S v) = v := by
  rw [← herbrandOrderIso_symm_apply, ← herbrandOrderIso_apply, OrderIso.apply_symm_apply]

/-- The inverse Herbrand function undoes the Herbrand function: `ψ(φ(u)) = u`. -/
@[simp]
theorem inverseHerbrandFun_herbrandFun (u : ℝ) :
    inverseHerbrandFun G S (herbrandFun G S u) = u := by
  rw [← herbrandOrderIso_symm_apply, ← herbrandOrderIso_apply, OrderIso.symm_apply_apply]

variable {G S} in
/-- `ψ(v) ≤ u` exactly when `v ≤ φ(u)`. -/
theorem inverseHerbrandFun_le_iff {u v : ℝ} :
    inverseHerbrandFun G S v ≤ u ↔ v ≤ herbrandFun G S u := by
  rw [← herbrandOrderIso_symm_apply, OrderIso.symm_apply_le, herbrandOrderIso_apply]

variable {G S} in
/-- `u ≤ ψ(v)` exactly when `φ(u) ≤ v`. -/
theorem le_inverseHerbrandFun_iff {u v : ℝ} :
    u ≤ inverseHerbrandFun G S v ↔ herbrandFun G S u ≤ v := by
  rw [← herbrandOrderIso_symm_apply, OrderIso.le_symm_apply, herbrandOrderIso_apply]

variable {G S} in
/-- `u < ψ(v)` exactly when `φ(u) < v`. -/
theorem lt_inverseHerbrandFun_iff {u v : ℝ} :
    u < inverseHerbrandFun G S v ↔ herbrandFun G S u < v := by
  rw [← herbrandOrderIso_symm_apply, OrderIso.lt_symm_apply, herbrandOrderIso_apply]

variable {G S} in
/-- `ψ(v) < u` exactly when `v < φ(u)`. -/
theorem inverseHerbrandFun_lt_iff {u v : ℝ} :
    inverseHerbrandFun G S v < u ↔ v < herbrandFun G S u := by
  rw [← herbrandOrderIso_symm_apply, OrderIso.symm_apply_lt, herbrandOrderIso_apply]

/-- The inverse Herbrand function of a finite group is strictly increasing. -/
theorem inverseHerbrandFun_strictMono : StrictMono (inverseHerbrandFun G S) :=
  coe_herbrandOrderIso_symm G S ▸ (herbrandOrderIso G S).symm.strictMono

@[simp] theorem inverseHerbrandFun_le_inverseHerbrandFun_iff {u v : ℝ} :
    inverseHerbrandFun G S u ≤ inverseHerbrandFun G S v ↔ u ≤ v :=
  (inverseHerbrandFun_strictMono G S).le_iff_le

@[simp] theorem inverseHerbrandFun_lt_inverseHerbrandFun_iff {u v : ℝ} :
    inverseHerbrandFun G S u < inverseHerbrandFun G S v ↔ u < v :=
  (inverseHerbrandFun_strictMono G S).lt_iff_lt

@[simp] theorem inverseHerbrandFun_inj {u v : ℝ} :
    inverseHerbrandFun G S u = inverseHerbrandFun G S v ↔ u = v :=
  (inverseHerbrandFun_strictMono G S).injective.eq_iff

/-- For finite `G`, `ψ(v)` is the least `u : ℝ` satisfying `v ≤ φ(u)`. -/
theorem isLeast_inverseHerbrandFun (v : ℝ) :
    IsLeast {u : ℝ | v ≤ herbrandFun G S u} (inverseHerbrandFun G S v) :=
  ⟨(herbrandFun_inverseHerbrandFun G S v).ge, fun _ hu ↦ inverseHerbrandFun_le_iff.2 hu⟩

/-- The inverse Herbrand function of a finite group is continuous. -/
@[fun_prop]
theorem continuous_inverseHerbrandFun : Continuous (inverseHerbrandFun G S) :=
  coe_herbrandOrderIso_symm G S ▸ (herbrandOrderIso G S).symm.continuous

/-- The inverse Herbrand function is the identity on `[-1, 0]`. -/
theorem inverseHerbrandFun_eq_self_of_mem_Icc {v : ℝ} (hv : v ∈ Icc (-1 : ℝ) 0) :
    inverseHerbrandFun G S v = v := by
  conv_lhs => rw [← herbrandFun_eq_self_of_mem_Icc G S hv]
  exact inverseHerbrandFun_herbrandFun G S v

/-- The inverse Herbrand function fixes `-1`. -/
@[simp]
theorem inverseHerbrandFun_neg_one : inverseHerbrandFun G S (-1) = -1 :=
  inverseHerbrandFun_eq_self_of_mem_Icc G S ⟨le_rfl, by norm_num⟩

/-- The inverse Herbrand function vanishes at `0`. -/
@[simp]
theorem inverseHerbrandFun_zero : inverseHerbrandFun G S 0 = 0 :=
  inverseHerbrandFun_eq_self_of_mem_Icc G S ⟨by norm_num, le_rfl⟩

variable {G S} in
/-- The Herbrand function preserves the half-line `[-1, ∞)`: `-1 ≤ φ(u) ↔ -1 ≤ u`. -/
@[simp]
theorem neg_one_le_herbrandFun_iff {u : ℝ} : -1 ≤ herbrandFun G S u ↔ -1 ≤ u := by
  conv_lhs => rw [← herbrandFun_neg_one G S]
  exact (herbrandFun_strictMono G S).le_iff_le

variable {G S} in
/-- The inverse Herbrand function preserves the half-line `[-1, ∞)`: `-1 ≤ ψ(v) ↔ -1 ≤ v`. -/
@[simp]
theorem neg_one_le_inverseHerbrandFun_iff {v : ℝ} : -1 ≤ inverseHerbrandFun G S v ↔ -1 ≤ v := by
  conv_lhs => rw [← inverseHerbrandFun_neg_one G S]
  exact (inverseHerbrandFun_strictMono G S).le_iff_le

@[simp] theorem herbrandFun_le_neg_one_iff {u : ℝ} : herbrandFun G S u ≤ -1 ↔ u ≤ -1 := by
  rw [← le_inverseHerbrandFun_iff, inverseHerbrandFun_neg_one]

@[simp] theorem neg_one_lt_herbrandFun_iff {u : ℝ} : -1 < herbrandFun G S u ↔ -1 < u :=
  lt_iff_lt_of_le_iff_le (herbrandFun_le_neg_one_iff G S)

@[simp] theorem herbrandFun_lt_neg_one_iff {u : ℝ} : herbrandFun G S u < -1 ↔ u < -1 :=
  lt_iff_lt_of_le_iff_le neg_one_le_herbrandFun_iff

@[simp] theorem herbrandFun_eq_neg_one_iff {u : ℝ} : herbrandFun G S u = -1 ↔ u = -1 :=
  (herbrandFun_strictMono G S).injective.eq_iff' (herbrandFun_neg_one G S)

@[simp] theorem herbrandFun_nonneg_iff {u : ℝ} : 0 ≤ herbrandFun G S u ↔ 0 ≤ u := by
  rw [← inverseHerbrandFun_le_iff, inverseHerbrandFun_zero]

@[simp] theorem herbrandFun_nonpos_iff {u : ℝ} : herbrandFun G S u ≤ 0 ↔ u ≤ 0 := by
  rw [← le_inverseHerbrandFun_iff, inverseHerbrandFun_zero]

@[simp] theorem herbrandFun_pos_iff {u : ℝ} : 0 < herbrandFun G S u ↔ 0 < u :=
  lt_iff_lt_of_le_iff_le (herbrandFun_nonpos_iff G S)

@[simp] theorem herbrandFun_neg_iff {u : ℝ} : herbrandFun G S u < 0 ↔ u < 0 :=
  lt_iff_lt_of_le_iff_le (herbrandFun_nonneg_iff G S)

@[simp] theorem herbrandFun_eq_zero_iff {u : ℝ} : herbrandFun G S u = 0 ↔ u = 0 :=
  (herbrandFun_strictMono G S).injective.eq_iff' (herbrandFun_zero G S)

@[simp] theorem inverseHerbrandFun_le_neg_one_iff {v : ℝ} :
    inverseHerbrandFun G S v ≤ -1 ↔ v ≤ -1 := inverseHerbrandFun_le_iff.trans (by simp)

@[simp] theorem neg_one_lt_inverseHerbrandFun_iff {v : ℝ} :
    -1 < inverseHerbrandFun G S v ↔ -1 < v := lt_inverseHerbrandFun_iff.trans (by simp)

@[simp] theorem inverseHerbrandFun_lt_neg_one_iff {v : ℝ} :
    inverseHerbrandFun G S v < -1 ↔ v < -1 := inverseHerbrandFun_lt_iff.trans (by simp)

@[simp] theorem inverseHerbrandFun_eq_neg_one_iff {v : ℝ} :
    inverseHerbrandFun G S v = -1 ↔ v = -1 := by rw [← herbrandFun_inj G S]; simp

@[simp] theorem inverseHerbrandFun_nonneg_iff {v : ℝ} : 0 ≤ inverseHerbrandFun G S v ↔ 0 ≤ v := by
  rw [le_inverseHerbrandFun_iff, herbrandFun_zero]

@[simp] theorem inverseHerbrandFun_nonpos_iff {v : ℝ} : inverseHerbrandFun G S v ≤ 0 ↔ v ≤ 0 := by
  rw [inverseHerbrandFun_le_iff, herbrandFun_zero]

@[simp] theorem inverseHerbrandFun_pos_iff {v : ℝ} : 0 < inverseHerbrandFun G S v ↔ 0 < v :=
  lt_iff_lt_of_le_iff_le (inverseHerbrandFun_nonpos_iff G S)

@[simp] theorem inverseHerbrandFun_neg_iff {v : ℝ} : inverseHerbrandFun G S v < 0 ↔ v < 0 :=
  lt_iff_lt_of_le_iff_le (inverseHerbrandFun_nonneg_iff G S)

@[simp] theorem inverseHerbrandFun_eq_zero_iff {v : ℝ} : inverseHerbrandFun G S v = 0 ↔ v = 0 :=
  (inverseHerbrandFun_strictMono G S).injective.eq_iff' (inverseHerbrandFun_zero G S)

/-- When inertia is trivial (`G_0 = ⊥`), `herbrandFun` is the identity on `[-1, ∞)`. -/
theorem herbrandFun_eq_self_of_ramificationGroup_zero_eq_bot (h0 : ramificationGroup G S 0 = ⊥)
    {u : ℝ} (hu : -1 ≤ u) : herbrandFun G S u = u :=
  herbrandFun_eq_self_of_forall_eq G S hu fun _ ht _ ↦ by
    rw [h0, eq_bot_iff]
    exact (ramificationGroupReal_antitone G S ht.le).trans
      (by rw [← Int.cast_zero, ramificationGroupReal_intCast, h0])

/-- When inertia is trivial (`G_0 = ⊥`), `inverseHerbrandFun` is the identity on `[-1, ∞)`. -/
theorem inverseHerbrandFun_eq_self_of_ramificationGroup_zero_eq_bot
    (h0 : ramificationGroup G S 0 = ⊥) {v : ℝ} (hv : -1 ≤ v) : inverseHerbrandFun G S v = v := by
  rw [← herbrandFun_inj G S, herbrandFun_inverseHerbrandFun,
    herbrandFun_eq_self_of_ramificationGroup_zero_eq_bot G S h0 hv]

variable {G S} in
/-- At natural numbers, `ψ(n) = m` exactly when `#G_1 + ⋯ + #G_m = n · #G_0`, that is when
`φ(m) = n`. -/
theorem inverseHerbrandFun_natCast_eq_natCast_iff {n m : ℕ} :
    inverseHerbrandFun G S n = m ↔
      ∑ i ∈ Finset.Icc 1 m, Nat.card (ramificationGroup G S i) =
        n * Nat.card (ramificationGroup G S 0) := by
  rw [← herbrandOrderIso_symm_apply, OrderIso.symm_apply_eq, herbrandOrderIso_apply,
    herbrandFun_natCast, eq_comm, div_eq_iff (natCard_ramificationGroup_zero_pos G S).ne']
  norm_cast

/-- The inverse Herbrand function takes natural numbers to natural numbers, although the Herbrand
function need not: `#G_{m+1}` divides `#G_i` for `i ≤ m + 1`. -/
theorem exists_inverseHerbrandFun_natCast_eq_natCast (n : ℕ) :
    ∃ m : ℕ, inverseHerbrandFun G S n = m := by
  set u : ℝ := inverseHerbrandFun G S n
  have hu : 0 ≤ u := by
    rw [← inverseHerbrandFun_zero G S]
    exact (inverseHerbrandFun_strictMono G S).monotone (Nat.cast_nonneg n)
  set m := ⌊u⌋₊
  have hm₁ : (m : ℝ) ≤ u := Nat.floor_le hu
  have hm₂ : u < m + 1 := Nat.lt_floor_add_one u
  refine ⟨m, ?_⟩
  -- The finite-sum formula at `u = ψ(n)`, with `φ(u) = n` and denominators cleared.
  have hφ := herbrandFun_of_mem_Icc G S m hm₁ hm₂.le
  rw [herbrandFun_inverseHerbrandFun,
    eq_div_iff (natCard_ramificationGroup_zero_pos G S).ne'] at hφ
  set g : ℤ → ℕ := fun i ↦ Nat.card (ramificationGroup G S i)
  -- `#G_{m+1}` divides `n #G_0 - (#G_1 + ⋯ + #G_m)`.
  have hdvd : ∀ i : ℤ, i ≤ (m + 1 : ℕ) → g (m + 1 : ℕ) ∣ g i := fun i hi ↦
    Subgroup.card_dvd_of_le (ramificationGroup_antitone G S hi)
  have h₁ : g (m + 1 : ℕ) ∣ n * g 0 := dvd_mul_of_dvd_right (hdvd 0 (by omega)) _
  have h₂ : g (m + 1 : ℕ) ∣ ∑ i ∈ Finset.Icc 1 m, g i := Finset.dvd_sum fun i hi ↦
    hdvd i (by have := (Finset.mem_Icc.1 hi).2; omega)
  obtain ⟨c, hc⟩ := (Int.natCast_dvd_natCast.2 h₁).sub (Int.natCast_dvd_natCast.2 h₂)
  have hcR : (n : ℝ) * g 0 - ∑ i ∈ Finset.Icc 1 m, (g i : ℝ) = g (m + 1 : ℕ) * c := by
    exact_mod_cast hc
  -- Hence `u - m` is an integer `c` with `0 ≤ c < 1`.
  have hg : (g (m + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have hcu : u - m = c := mul_right_cancel₀ hg <|
    (by rw [← hcR]; linarith : (u - m) * g (m + 1 : ℕ) = g (m + 1 : ℕ) * c).trans (mul_comm _ _)
  have hc0 : 0 ≤ c := by exact_mod_cast (hcu ▸ sub_nonneg.2 hm₁ : (0 : ℝ) ≤ c)
  have hc1 : c < 1 := by exact_mod_cast (hcu ▸ by linarith : (c : ℝ) < 1)
  have hc_zero : c = 0 := by omega
  rw [hc_zero, Int.cast_zero, sub_eq_zero] at hcu
  exact hcu

/-! ### The integral inverse Herbrand function -/

/-- For every `n : ℕ`, `inverseHerbrandFun G S n` is the natural number `psiNat G S n`. -/
@[simp] theorem coe_psiNat (n : ℕ) : (psiNat G S n : ℝ) = inverseHerbrandFun G S n := by
  obtain ⟨m, hm⟩ := exists_inverseHerbrandFun_natCast_eq_natCast G S n
  rw [psiNat_def, hm, Nat.floor_natCast]

/-- Arithmetic characterization: `ψℕ(n) = m ↔ #G_1 + ⋯ + #G_m = n · #G_0`. -/
theorem psiNat_eq_iff {n m : ℕ} : psiNat G S n = m ↔
    ∑ i ∈ Finset.Icc 1 m, Nat.card (ramificationGroup G S i) =
      n * Nat.card (ramificationGroup G S 0) := by
  rw [← Nat.cast_inj (R := ℝ), coe_psiNat, inverseHerbrandFun_natCast_eq_natCast_iff]

/-- Upper-bound characterization `ψℕ(n) ≤ m ↔ (n : ℝ) ≤ φ(m)`. -/
theorem psiNat_le_iff {n m : ℕ} : psiNat G S n ≤ m ↔ (n : ℝ) ≤ herbrandFun G S m := by
  rw [← Nat.cast_le (α := ℝ), coe_psiNat, inverseHerbrandFun_le_iff]

@[simp] theorem psiNat_zero : psiNat G S 0 = 0 := (psiNat_eq_iff G S).2 (by simp)

/-- The integral inverse Herbrand function `ψℕ` is strictly increasing. -/
theorem psiNat_strictMono : StrictMono (psiNat G S) := fun _ _ h ↦ by
  rw [← Nat.cast_lt (α := ℝ)]; simp [h]

/-- For every `n : ℕ`, `n ≤ ψℕ(n)`. -/
theorem self_le_psiNat (n : ℕ) : n ≤ psiNat G S n := (psiNat_strictMono G S).id_le n

/-- `psiNat G S n = n` if and only if the lower filtration is constant through `n` (`G_n = G_0`). -/
@[simp] theorem psiNat_eq_self_iff {n : ℕ} :
    psiNat G S n = n ↔ ramificationGroup G S n = ramificationGroup G S 0 := by
  have hle (i : ℕ) := ramificationGroup_antitone G S (Int.natCast_nonneg i)
  rw [psiNat_eq_iff]
  refine ⟨fun h ↦ ?_, fun hn ↦ ?_⟩
  · rcases n with _ | k
    · simp
    have hk := Finset.sum_le_card_nsmul (Finset.Icc 1 k)
      (fun i : ℕ ↦ Nat.card (ramificationGroup G S i)) _ fun i _ ↦ Subgroup.card_le_of_le (hle i)
    rw [Finset.sum_Icc_succ_top (by omega), add_mul] at h
    simp only [Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul] at hk
    exact Subgroup.eq_of_le_of_card_ge (hle _) (by omega)
  · rw [Finset.sum_congr rfl fun i hi ↦ by rw [le_antisymm (hle i) (hn.symm.le.trans
      (ramificationGroup_antitone G S (by have := (Finset.mem_Icc.1 hi).2; omega)))]]
    simp

/-! ### The upper numbering -/

/-- The upper and lower numberings are related by `G^{φ(u)} = G_u`. -/
@[simp]
theorem upperRamificationGroup_herbrandFun (u : ℝ) :
    upperRamificationGroup G S (herbrandFun G S u) = ramificationGroupReal G S u := by
  rw [upperRamificationGroup_def, inverseHerbrandFun_herbrandFun]

/-- At an integer `i`, the upper ramification group `G^{φ(i)}` is the lower group `G_i`. -/
theorem upperRamificationGroup_herbrandFun_intCast (i : ℤ) :
    upperRamificationGroup G S (herbrandFun G S i) = ramificationGroup G S i := by
  rw [upperRamificationGroup_herbrandFun, ramificationGroupReal_intCast]

/-- The first lower ramification group is an upper one: `G^{φ(1)} = G_1`. -/
theorem upperRamificationGroup_herbrandFun_one :
    upperRamificationGroup G S (herbrandFun G S 1) = ramificationGroup G S 1 := by
  simpa using upperRamificationGroup_herbrandFun_intCast G S 1

/-- The trace of the upper filtration on a subgroup `H`: `H ∩ G^v = H^{φ_H(ψ_G(v))}`. For
`G = Gal(M/K)` acting on the integer ring of `M` and `H = Gal(M/L)`, the composite `φ_H ∘ ψ_G` is
the transition function `ψ_{L/K}`; `H` need not be normal. -/
theorem subgroupOf_upperRamificationGroup (H : Subgroup G) (v : ℝ) :
    (upperRamificationGroup G S v).subgroupOf H =
      upperRamificationGroup H S (herbrandFun H S (inverseHerbrandFun G S v)) := by
  rw [upperRamificationGroup_def, subgroupOf_ramificationGroupReal,
    upperRamificationGroup_herbrandFun]

/-- The upper ramification filtration is decreasing. -/
theorem upperRamificationGroup_antitone : Antitone (upperRamificationGroup G S) :=
  fun _ _ h ↦
    ramificationGroupReal_antitone G S ((inverseHerbrandFun_strictMono G S).monotone h)

/-- Up to `0` the upper and lower numberings agree. Below `-1` both are all of `G`. -/
theorem upperRamificationGroup_of_le_zero {v : ℝ} (hv : v ≤ 0) :
    upperRamificationGroup G S v = ramificationGroupReal G S v := by
  rcases le_total (-1) v with hv₁ | hv₁
  · rw [upperRamificationGroup_def, inverseHerbrandFun_eq_self_of_mem_Icc G S ⟨hv₁, hv⟩]
  have htop {w : ℝ} (hw : w ≤ -1) : ramificationGroupReal G S w = ⊤ := by
    rw [ramificationGroupReal_def]
    exact ramificationGroup_eq_top_of_le_neg_one G S (Int.ceil_le.2 (by simpa using hw))
  rw [upperRamificationGroup_def, htop hv₁, htop ?_]
  rw [← inverseHerbrandFun_neg_one G S]
  exact (inverseHerbrandFun_strictMono G S).monotone hv₁

/-- Below `-1`, the upper ramification group is the full group `⊤`. -/
theorem upperRamificationGroup_eq_top_of_le_neg_one {v : ℝ} (hv : v ≤ -1) :
    upperRamificationGroup G S v = ⊤ := by
  rw [upperRamificationGroup_def]
  exact ramificationGroupReal_eq_top_of_le_neg_one G S
    ((inverseHerbrandFun_le_neg_one_iff G S).2 hv)

@[simp] theorem upperRamificationGroup_neg_one : upperRamificationGroup G S (-1) = ⊤ :=
  upperRamificationGroup_eq_top_of_le_neg_one G S le_rfl

/-- At `n : ℕ`, the upper ramification group `G^n` equals the lower group `G_{ψℕ(n)}`. -/
@[simp] theorem upperRamificationGroup_natCast (n : ℕ) :
    upperRamificationGroup G S n = ramificationGroup G S (psiNat G S n) := by
  rw [upperRamificationGroup_def, ← coe_psiNat, ← Int.cast_natCast, ramificationGroupReal_intCast]

/-- At an integral upper depth, the inverse Herbrand value is bounded by the depth
times the index of the upper ramification group in the acting group. -/
theorem psiNat_le_mul_index_upperRamificationGroup (n : ℕ) :
    psiNat G S n ≤ n * (upperRamificationGroup G S n).index := by
  let m := psiNat G S n
  let U := upperRamificationGroup G S n
  have hsub (i : ℕ) (hi : i ∈ Finset.Icc 1 m) :
      U ≤ ramificationGroup G S i := by
    dsimp only [U]
    rw [upperRamificationGroup_natCast]
    exact ramificationGroup_antitone G S (by exact_mod_cast (Finset.mem_Icc.mp hi).2)
  have hc (i : ℕ) (hi : i ∈ Finset.Icc 1 m) :
      Nat.card U ≤ Nat.card (ramificationGroup G S i) :=
    Nat.card_le_card_of_injective (Subgroup.inclusion (hsub i hi)) (Subgroup.inclusion_injective _)
  have hsum : (∑ i ∈ Finset.Icc 1 m, Nat.card (ramificationGroup G S i)) =
      n * Nat.card (ramificationGroup G S 0) := (psiNat_eq_iff G S).1 rfl
  have h₁ : m * Nat.card U ≤ n * Nat.card (ramificationGroup G S 0) := by
    calc
      _ = ∑ _i ∈ Finset.Icc 1 m, Nat.card U := by simp [Nat.card_Icc]
      _ ≤ _ := hsum ▸ (Finset.sum_le_sum fun i hi ↦ hc i hi)
  have h₂ : Nat.card (ramificationGroup G S 0) ≤ Nat.card G :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  have h₃ : m * Nat.card U ≤ (n * U.index) * Nat.card U := by
    calc
      _ ≤ n * Nat.card G := h₁.trans (Nat.mul_le_mul_left n h₂)
      _ = _ := by rw [← U.index_mul_card, Nat.mul_assoc]
  exact Nat.le_of_mul_le_mul_right h₃ Nat.card_pos


@[simp] theorem upperRamificationGroup_zero :
    upperRamificationGroup G S 0 = ramificationGroup G S 0 := by
  simpa using upperRamificationGroup_natCast G S 0

/-- When inertia is trivial (`G_0 = ⊥`), `G^v = ⊥` for every `v > -1`. -/
theorem upperRamificationGroup_eq_bot_of_ramificationGroup_zero_eq_bot
    (h0 : ramificationGroup G S 0 = ⊥) {v : ℝ} (hv : -1 < v) :
    upperRamificationGroup G S v = ⊥ := by
  rw [upperRamificationGroup_def, ramificationGroupReal_def,
    inverseHerbrandFun_eq_self_of_ramificationGroup_zero_eq_bot G S h0 hv.le]
  exact eq_bot_iff.2 ((ramificationGroup_antitone G S (Int.le_ceil_iff.2 (by simpa))).trans h0.le)

/-- Above `0` the upper ramification groups lie in the first lower ramification group: `G^v ≤ G_1`
for every `v > 0`, since then `ψ(v) > 0`. -/
theorem upperRamificationGroup_le_ramificationGroup_one {v : ℝ} (hv : 0 < v) :
    upperRamificationGroup G S v ≤ ramificationGroup G S 1 := by
  rw [upperRamificationGroup_def, ramificationGroupReal_def]
  exact ramificationGroup_antitone G S
    (Int.one_le_ceil_iff.2 ((inverseHerbrandFun_pos_iff G S).2 hv))

/-- For `φ(i - 1) < v ≤ φ(i)` with `i : ℤ`, the upper ramification group `G^v` is the lower
ramification group `G_i`. -/
theorem upperRamificationGroup_eq_of_herbrandFun_lt_of_le {i : ℤ} {v : ℝ}
    (hv₁ : herbrandFun G S (i - 1) < v) (hv₂ : v ≤ herbrandFun G S i) :
    upperRamificationGroup G S v = ramificationGroup G S i := by
  rw [upperRamificationGroup_def]
  exact ramificationGroupReal_eq_of_sub_one_lt_of_le G S (lt_inverseHerbrandFun_iff.2 hv₁)
    (inverseHerbrandFun_le_iff.2 hv₂)

/-- For a finite group `G` and Noetherian `S`, `⨅ v, G^v` is the kernel of the action. -/
theorem iInf_upperRamificationGroup_eq_ker [IsNoetherianRing S] :
    ⨅ v : ℝ, upperRamificationGroup G S v = MonoidHom.ker (MulSemiringAction.toRingAut G S) := by
  rw [← iInf_ramificationGroup_eq_ker G S]
  exact le_antisymm (le_iInf fun i ↦ (iInf_le _ (herbrandFun G S i)).trans_eq (by simp))
    (le_iInf fun _ ↦ by
      rw [upperRamificationGroup_def, ramificationGroupReal_def]; exact iInf_le _ _)

/-- For a finite group `G` acting faithfully on Noetherian `S`, `⨅ v, G^v = ⊥`. -/
theorem iInf_upperRamificationGroup_eq_bot [IsNoetherianRing S] [FaithfulSMul G S] :
    ⨅ v : ℝ, upperRamificationGroup G S v = ⊥ := by
  rw [iInf_upperRamificationGroup_eq_ker, TauCeti.MulSemiringAction.ker_toRingAut_eq_bot]

/-- For a finite group `G` and Noetherian `S`, `G^v` stabilizes at the kernel for large `v`. -/
theorem exists_forall_upperRamificationGroup_eq_ker [IsNoetherianRing S] :
    ∃ V : ℝ, ∀ v : ℝ, V ≤ v →
      upperRamificationGroup G S v = MonoidHom.ker (MulSemiringAction.toRingAut G S) := by
  obtain ⟨N, hN⟩ := exists_forall_ramificationGroup_eq_ker G S
  refine ⟨herbrandFun G S N, fun _ hv ↦ ?_⟩
  rw [upperRamificationGroup_def, ramificationGroupReal_def]
  exact hN _ (Int.le_ceil_iff.2 (by linarith [le_inverseHerbrandFun_iff.2 hv]))

/-- For a faithful action of a finite group on a Noetherian local ring, the upper ramification
groups are trivial from some index on. -/
theorem exists_forall_upperRamificationGroup_eq_bot [IsNoetherianRing S] [FaithfulSMul G S] :
    ∃ v : ℝ, ∀ w : ℝ, v ≤ w → upperRamificationGroup G S w = ⊥ := by
  simpa only [TauCeti.MulSemiringAction.ker_toRingAut_eq_bot] using
    exists_forall_upperRamificationGroup_eq_ker G S

end Finite

section Transport
section Actions
variable {G : Type*} [Group G] {S : Type*} [CommRing S] [IsLocalRing S] [MulSemiringAction G S]
  {H : Type*} [Group H]

section Comap
variable {T : Type*} [CommRing T] [IsLocalRing T] [MulSemiringAction H T] {φ : G →* H}
  (hφ : Function.Bijective φ)
  (he : ∀ i : ℤ, ramificationGroup G S i = (ramificationGroup H T i).comap φ)
include hφ he

/-- A bijective `φ : G →* H` pulling back all lower ramification groups preserves `herbrandFun`. -/
theorem herbrandFun_eq_of_ramificationGroup_eq_comap (u : ℝ) :
    herbrandFun G S u = herbrandFun H T u := by
  have hcard (i : ℤ) : Nat.card (ramificationGroup G S i) = Nat.card (ramificationGroup H T i) :=
    Nat.card_congr ((Equiv.ofBijective φ hφ).subtypeEquiv fun _ ↦ by
      simp only [he i, Subgroup.mem_comap, Equiv.ofBijective_apply])
  simp only [herbrandFun_def, ramificationGroupReal_def, hcard]

/-- A bijective `φ : G →* H` pulling back lower groups preserves `inverseHerbrandFun`. -/
theorem inverseHerbrandFun_eq_of_ramificationGroup_eq_comap (v : ℝ) :
    inverseHerbrandFun G S v = inverseHerbrandFun H T v := by
  simp only [inverseHerbrandFun_def, herbrandFun_eq_of_ramificationGroup_eq_comap hφ he]

/-- A bijective `φ : G →* H` pulling back lower groups pulls back `upperRamificationGroup`. -/
theorem upperRamificationGroup_eq_comap_of_ramificationGroup_eq_comap (v : ℝ) :
    upperRamificationGroup G S v = (upperRamificationGroup H T v).comap φ := by
  simp only [upperRamificationGroup_def,
    inverseHerbrandFun_eq_of_ramificationGroup_eq_comap hφ he, ramificationGroupReal_def, he]

end Comap

section SMul
variable {φ : G →* H} (hφ : Function.Bijective φ) [MulSemiringAction H S]
  (he : ∀ (g : G) (x : S), g • x = φ g • x)
include hφ he

/-- Two groups linked by a bijective action-compatible homomorphism share `herbrandFun`. -/
theorem herbrandFun_eq_of_smul_eq (u : ℝ) : herbrandFun G S u = herbrandFun H S u :=
  herbrandFun_eq_of_ramificationGroup_eq_comap hφ (ramificationGroup_eq_comap_of_smul_eq he) u

/-- Two groups linked by a bijective action-compatible homomorphism share `inverseHerbrandFun`. -/
theorem inverseHerbrandFun_eq_of_smul_eq (v : ℝ) :
    inverseHerbrandFun G S v = inverseHerbrandFun H S v :=
  inverseHerbrandFun_eq_of_ramificationGroup_eq_comap hφ
    (ramificationGroup_eq_comap_of_smul_eq he) v

/-- A bijective action-compatible map pulls back `upperRamificationGroup`. -/
theorem upperRamificationGroup_eq_comap_of_smul_eq (v : ℝ) :
    upperRamificationGroup G S v = (upperRamificationGroup H S v).comap φ :=
  upperRamificationGroup_eq_comap_of_ramificationGroup_eq_comap hφ
    (ramificationGroup_eq_comap_of_smul_eq he) v

end SMul
end Actions
end Transport

section Subsingleton
variable (G : Type*) [Group G] (S : Type*) [CommRing S] [IsLocalRing S] [MulSemiringAction G S]
  [Subsingleton G]

@[simp] theorem herbrandFun_of_subsingleton (u : ℝ) : herbrandFun G S u = u := by
  rcases le_total (-1) u with hu | hu
  · exact herbrandFun_eq_self_of_ramificationGroup_zero_eq_bot G S (Subsingleton.elim _ _) hu
  · rw [herbrandFun_of_le_neg_one G S hu, Nat.card_eq_one_iff_unique.2 ⟨inferInstance, ⟨1⟩⟩,
      Nat.card_eq_one_iff_unique.2 ⟨inferInstance, ⟨1⟩⟩]
    norm_num

@[simp] theorem inverseHerbrandFun_of_subsingleton (v : ℝ) :
    inverseHerbrandFun G S v = v := by simpa using inverseHerbrandFun_herbrandFun G S v

end Subsingleton

end TauCeti.IsLocalRing
