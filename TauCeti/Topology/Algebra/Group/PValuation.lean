/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.IsUniformGroup.Basic
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.Group
import TauCeti.Topology.Algebra.IsUniformGroup.Defs

/-!
# p-valuations on topological groups

A `p`-valuation is an extended real weight on a group. Its finite superlevel sets
are a neighbourhood basis at the identity, and the group is complete for its group uniformity.
Saturation says that elements of weight strictly greater than `p / (p - 1)` have `p`-th roots.
By completeness it suffices to find pairwise commuting approximate roots, up to elements of
arbitrarily large weight (`TauCeti.PValuation.exists_pow_eq_of_forall_exists_le`). A `p`-valuation
restricts to every closed subgroup (`TauCeti.PValuation.comap`).

## References

* M. Lazard, *Groupes analytiques p-adiques*, III.2.1.2.
* P. Schneider, *p-Adic Lie Groups*, §§23–26.
-/

public section

open Filter Topology
open scoped ENNReal commutatorElement

namespace TauCeti

/-- A `p`-valuation inducing the given complete group topology. Its value increases by one
under the `p`-th power map, and the value of a commutator is at least the sum of the values. -/
structure PValuation (p : ℕ) [Fact p.Prime] (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] where
  /-- The weight, with infinite value at the identity. -/
  toFun : G → ℝ≥0∞
  /-- The identity is the only element of infinite weight. -/
  eq_top_iff' : ∀ x, toFun x = ⊤ ↔ x = 1
  /-- Every weight is strictly greater than `1 / (p - 1)`. -/
  inv_lt' : ∀ x, ((↑(p - 1 : ℕ) : ℝ≥0∞)⁻¹) < toFun x
  /-- The valuation inequality for right division. -/
  min_le_mul_inv' : ∀ x y, min (toFun x) (toFun y) ≤ toFun (x * y⁻¹)
  /-- The commutator raises weights additively. -/
  add_le_commutator' : ∀ x y, toFun x + toFun y ≤ toFun ⁅x, y⁆
  /-- The exact change in weight under the `p`-th power map. -/
  map_pow' : ∀ x, toFun (x ^ p) = toFun x + 1
  /-- Finite weight superlevel sets determine the topology at the identity. -/
  hasBasis_nhds_one' : (𝓝 (1 : G)).HasBasis (fun r : ℝ≥0∞ ↦ r ≠ ⊤)
    fun r ↦ {x | r ≤ toFun x}
  /-- Completeness for the right uniformity of the given group topology. -/
  completeSpace : @CompleteSpace G (IsTopologicalGroup.rightUniformSpace G)

namespace PValuation

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G]

instance : FunLike (PValuation p G) G ℝ≥0∞ where
  coe := toFun
  coe_injective := by
    rintro ⟨_, _, _, _, _, _, _, _⟩ ⟨_, _, _, _, _, _, _, _⟩ h
    cases h
    rfl

/-- Coercing a constructed valuation to a function gives its weight function. -/
@[simp]
theorem coe_mk (f : G → ℝ≥0∞) (h_top h_inv h_mul_inv h_comm h_pow h_basis h_complete) :
    ⇑(⟨f, h_top, h_inv, h_mul_inv, h_comm, h_pow, h_basis, h_complete⟩ : PValuation p G) =
      f :=
  (rfl)

@[ext]
theorem ext {v w : PValuation p G} (h : ∀ x, v x = w x) : v = w :=
  DFunLike.ext _ _ h

variable (v : PValuation p G)

/-- The weight function agrees with the function coercion. -/
@[simp]
theorem toFun_eq_coe : v.toFun = ⇑v :=
  (rfl)

/-- Infinite weight characterizes the identity. -/
@[simp]
theorem eq_top_iff (x : G) : v x = ⊤ ↔ x = 1 :=
  v.eq_top_iff' x

@[simp]
theorem map_one : v (1 : G) = ⊤ :=
  (v.eq_top_iff 1).2 rfl

/-- The lower bound on weights of a `p`-valuation. -/
theorem inv_lt (x : G) : (↑(p - 1 : ℕ) : ℝ≥0∞)⁻¹ < v x :=
  v.inv_lt' x

/-- The weight of a right quotient is at least the smaller of the two weights. -/
theorem min_le_mul_inv (x y : G) : min (v x) (v y) ≤ v (x * y⁻¹) :=
  v.min_le_mul_inv' x y

/-- The weight of a commutator is at least the sum of the two weights. -/
theorem add_le_commutator (x y : G) : v x + v y ≤ v ⁅x, y⁆ :=
  v.add_le_commutator' x y

/-- The `p`-th power increases the weight by one. -/
@[simp]
theorem map_pow (x : G) : v (x ^ p) = v x + 1 :=
  v.map_pow' x

@[simp]
theorem map_inv (x : G) : v x⁻¹ = v x := by
  have h (y : G) : v y ≤ v y⁻¹ := by simpa using v.min_le_mul_inv 1 y
  exact le_antisymm (by simpa using h x⁻¹) (h x)

theorem min_le_mul (x y : G) : min (v x) (v y) ≤ v (x * y) := by
  simpa using v.min_le_mul_inv x y⁻¹

include v in
/-- A group carrying a `p`-valuation has no element of order `p`. -/
theorem pow_eq_one_iff (x : G) : x ^ p = 1 ↔ x = 1 := by
  rw [← v.eq_top_iff (x ^ p), v.map_pow]
  simp [ENNReal.add_eq_top]

/-- The terms of the decreasing filtration defined by the valuation. -/
def filtration (r : ℝ≥0∞) : Subgroup G where
  carrier := {x | r ≤ v x}
  one_mem' := by simp
  mul_mem' hx hy := (le_min hx hy).trans (v.min_le_mul _ _)
  inv_mem' hx := by simpa using hx

@[simp]
theorem mem_filtration (r : ℝ≥0∞) (x : G) : x ∈ v.filtration r ↔ r ≤ v x :=
  (Iff.rfl)

/-- A right quotient lies in the filtration term at the smaller of the two thresholds. -/
theorem mul_inv_mem_filtration_min {r s : ℝ≥0∞} {x y : G}
    (hx : x ∈ v.filtration r) (hy : y ∈ v.filtration s) :
    x * y⁻¹ ∈ v.filtration (min r s) := by
  simp only [mem_filtration] at hx hy ⊢
  exact (min_le_min hx hy).trans (v.min_le_mul_inv x y)

theorem filtration_antitone : Antitone v.filtration := fun _ _ h _ hx ↦ h.trans hx

instance (r : ℝ≥0∞) : (v.filtration r).Normal where
  conj_mem x hx y := by
    rw [← MulAut.conj_apply, conj_eq_commutatorElement_mul, mem_filtration] at ⊢
    have hx' := (v.mem_filtration r x).mp hx
    have hcomm : r ≤ v ⁅y, x⁆ :=
      hx'.trans ((le_add_of_nonneg_left zero_le).trans (v.add_le_commutator y x))
    exact (le_min hcomm hx').trans (v.min_le_mul ⁅y, x⁆ x)

section Strict

open scoped NNReal

variable {r : ℝ≥0} {x y : G}

/-- The strict filtration subgroup at a finite weight. -/
def filtrationGT (r : ℝ≥0) : Subgroup G where
  carrier := {x | ↑r < v x}
  one_mem' := by simp
  mul_mem' hx hy := (lt_min hx hy).trans_le (v.min_le_mul _ _)
  inv_mem' hx := by simpa using hx

@[simp]
theorem mem_filtrationGT : x ∈ v.filtrationGT r ↔ ↑r < v x :=
  (Iff.rfl)

theorem filtrationGT_le (r : ℝ≥0) : v.filtrationGT r ≤ v.filtration r :=
  fun _ hx => (v.mem_filtration _ _).mpr (v.mem_filtrationGT.mp hx).le

/-- Commuting with an arbitrary group element strictly raises any finite lower bound. -/
theorem commutator_mem_filtrationGT (x : G) (hy : y ∈ v.filtration r) :
    ⁅x, y⁆ ∈ v.filtrationGT r := by
  have hx : 0 < v x := zero_le.trans_lt (v.inv_lt x)
  rw [mem_filtrationGT]
  simpa only [zero_add] using
    (ENNReal.add_lt_add_of_lt_of_le ENNReal.coe_ne_top hx
      ((v.mem_filtration _ _).mp hy)).trans_le (v.add_le_commutator x y)

instance (r : ℝ≥0) : (v.filtrationGT r).Normal :=
  Subgroup.commutator_top_left_le_iff.mp <| Subgroup.commutator_le.mpr fun x _ _ hy =>
    v.commutator_mem_filtrationGT x (v.filtrationGT_le r hy)

end Strict

variable {r s : ℝ≥0∞} {x y : G} in
theorem commutator_mem_filtration (hx : x ∈ v.filtration r) (hy : y ∈ v.filtration s) :
    ⁅x, y⁆ ∈ v.filtration (r + s) := by
  simp only [mem_filtration] at hx hy ⊢
  exact (add_le_add hx hy).trans (v.add_le_commutator x y)

variable {r s : ℝ≥0∞} in
/-- The commutator of representatives in the filtration at the sum of the weights. -/
def filteredCommutator (a : v.filtration r) (b : v.filtration s) :
    v.filtration (r + s) :=
  ⟨⁅(a : G), (b : G)⁆, v.commutator_mem_filtration a.property b.property⟩

variable {r s : ℝ≥0∞} in
@[simp]
theorem coe_filteredCommutator (a : v.filtration r) (b : v.filtration s) :
    (v.filteredCommutator a b : G) = ⁅(a : G), (b : G)⁆ :=
  (rfl)

/-- Filtration terms at finite thresholds are a neighbourhood basis at the identity. -/
theorem hasBasis_nhds_one : (𝓝 (1 : G)).HasBasis (fun r : ℝ≥0∞ ↦ r ≠ ⊤)
    fun r ↦ (v.filtration r : Set G) :=
  v.hasBasis_nhds_one'

include v in
/-- A group carrying a `p`-valuation is Hausdorff. -/
theorem t2Space : T2Space G := by
  refine IsTopologicalGroup.t2Space_of_one_sep fun x hx ↦ ?_
  have hx' : v x ≠ ⊤ := mt (v.eq_top_iff x).mp hx
  refine ⟨v.filtration (v x + 1),
    v.hasBasis_nhds_one.mem_of_mem (ENNReal.add_ne_top.mpr ⟨hx', ENNReal.one_ne_top⟩), ?_⟩
  rw [SetLike.mem_coe, mem_filtration, not_le]
  exact ENNReal.lt_add_right hx' one_ne_zero

/-- The valuation is saturated if every element above the Lazard threshold admits a
`p`-th root. The weight of such a root is determined by `PValuation.map_pow`. -/
def IsSaturated : Prop :=
  ∀ x, (p : ℝ≥0∞) / (↑(p - 1 : ℕ) : ℝ≥0∞) < v x → ∃ y, y ^ p = x

theorem isSaturated_iff :
    v.IsSaturated ↔ ∀ x, (p : ℝ≥0∞) / (↑(p - 1 : ℕ) : ℝ≥0∞) < v x → ∃ y, y ^ p = x :=
  (Iff.rfl)

/-- In a saturated group an element above the Lazard threshold has a `p`-th root of
weight one less. -/
theorem IsSaturated.exists_pow_eq_and_apply_eq_sub_one (hv : v.IsSaturated) {x : G}
    (hx : (p : ℝ≥0∞) / (↑(p - 1 : ℕ) : ℝ≥0∞) < v x) :
    ∃ y, y ^ p = x ∧ v y = v x - 1 := by
  obtain ⟨y, rfl⟩ := hv x hx
  exact ⟨y, rfl, by rw [v.map_pow, ENNReal.add_sub_cancel_right ENNReal.one_ne_top]⟩

/-- An element which is approximated to any finite weight by the `p`-th powers of pairwise commuting
elements is itself a `p`-th power. -/
theorem exists_pow_eq_of_forall_exists_le {S : Set G} (hS : ∀ a ∈ S, ∀ b ∈ S, Commute a b) {x : G}
    (h : ∀ r : ℝ≥0∞, r ≠ ⊤ → ∃ y ∈ S, r ≤ v (x * (y ^ p)⁻¹)) : ∃ y, y ^ p = x := by
  choose y hyS hy using fun n : ℕ ↦ h (n + 1 : ℕ) (ENNReal.natCast_ne_top _)
  -- The approximate roots commute, so `y l / y n` has a `p`-th power of large weight.
  have hdiv {n l : ℕ} (hnl : n ≤ l) : (n : ℝ≥0∞) ≤ v (y l * (y n)⁻¹) := by
    have hpow : (y l * (y n)⁻¹) ^ p = (x * (y l ^ p)⁻¹)⁻¹ * (x * (y n ^ p)⁻¹) := by
      rw [(hS _ (hyS l) _ (hyS n)).inv_right.mul_pow]
      group
    have hle : ((n + 1 : ℕ) : ℝ≥0∞) ≤ v (y l * (y n)⁻¹) + 1 := by
      rw [← v.map_pow, hpow]
      refine (le_min ?_ (hy n)).trans (v.min_le_mul _ _)
      rw [v.map_inv]
      exact (Nat.cast_le.mpr (Nat.succ_le_succ hnl)).trans (hy l)
    rw [Nat.cast_add, Nat.cast_one] at hle
    exact (ENNReal.add_le_add_iff_right ENNReal.one_ne_top).mp hle
  let _ : UniformSpace G := IsTopologicalGroup.rightUniformSpace G
  have := IsTopologicalGroup.isRightUniformGroup G
  have := v.completeSpace
  have hbasis : (uniformity G).HasBasis (fun r : ℝ≥0∞ ↦ r ≠ ⊤)
      fun r ↦ (fun q : G × G ↦ q.2 * q.1⁻¹) ⁻¹' (v.filtration r : Set G) := by
    rw [uniformity_eq_comap_mul_inv_nhds_one G]
    exact v.hasBasis_nhds_one.comap _
  have hcauchy : CauchySeq y := by
    refine hbasis.cauchySeq_iff'.mpr fun r hr ↦ ?_
    obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt hr
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Set.mem_preimage, SetLike.mem_coe, mem_filtration, ← v.map_inv]
    simpa using hN.le.trans (hdiv hn)
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨z, ?_⟩
  -- Both `z ^ p` and `x` are the limit of the `p`-th powers of the approximate roots.
  have hone : Tendsto (fun n ↦ x * (y n ^ p)⁻¹) atTop (𝓝 1) := by
    refine v.hasBasis_nhds_one.tendsto_right_iff.mpr fun r hr ↦ ?_
    obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt hr
    filter_upwards [eventually_ge_atTop N] with n hn
    exact hN.le.trans ((Nat.cast_le.mpr (hn.trans n.le_succ)).trans (hy n))
  have hlim : Tendsto (fun n ↦ x * (y n ^ p)⁻¹) atTop (𝓝 (x * (z ^ p)⁻¹)) :=
    ((hz.pow p).inv).const_mul x
  have : T2Space G := v.t2Space
  exact (mul_inv_eq_one.mp (tendsto_nhds_unique hlim hone)).symm

/-! ### Restriction to a closed subgroup -/

section Comap

variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

/-- The pullback of a `p`-valuation along the embedding of a closed subgroup. -/
def comap (f : H →* G) (hf : IsClosedEmbedding f) : PValuation p H where
  toFun x := v (f x)
  eq_top_iff' x := by rw [v.eq_top_iff, map_eq_one_iff f hf.injective]
  inv_lt' x := v.inv_lt (f x)
  min_le_mul_inv' x y := by simpa using v.min_le_mul_inv (f x) (f y)
  add_le_commutator' x y := by
    rw [map_commutatorElement]
    exact v.add_le_commutator (f x) (f y)
  map_pow' x := by rw [_root_.map_pow, v.map_pow]
  hasBasis_nhds_one' := by
    rw [hf.isInducing.nhds_eq_comap, _root_.map_one]
    exact v.hasBasis_nhds_one.comap f
  completeSpace := by
    let _ := IsTopologicalGroup.rightUniformSpace G
    let _ := IsTopologicalGroup.rightUniformSpace H
    have := v.completeSpace
    have := IsTopologicalGroup.isRightUniformGroup G
    have := IsTopologicalGroup.isRightUniformGroup H
    exact (MonoidHom.isUniformInducing_of_isInducing_right hf.isInducing).completeSpace
      hf.isClosed_range.isComplete

@[simp]
theorem comap_apply (f : H →* G) (hf : IsClosedEmbedding f) (x : H) : v.comap f hf x = v (f x) :=
  (rfl)

/-- Saturation passes to a closed subgroup which contains all `p`-th roots of its elements. -/
theorem IsSaturated.comap {v : PValuation p G} (hv : v.IsSaturated) {f : H →* G}
    (hf : IsClosedEmbedding f) (hroot : ∀ y : G, y ^ p ∈ f.range → y ∈ f.range) :
    (v.comap f hf).IsSaturated := by
  intro x hx
  obtain ⟨y, hy⟩ := hv (f x) hx
  obtain ⟨z, rfl⟩ := hroot y ⟨x, hy.symm⟩
  exact ⟨z, hf.injective (by rw [_root_.map_pow, hy])⟩

end Comap

end PValuation

end TauCeti
