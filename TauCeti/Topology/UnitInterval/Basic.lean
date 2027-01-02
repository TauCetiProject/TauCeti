/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Order.Lattice
public import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.Normed.Affine.AddTorsor
import TauCeti.Order.Interval.Set.Inclusion
import TauCeti.Topology.Order.Interval.Basic

/-!
# Basic constructions on the unit interval

Elementary maps and lemmas for the unit interval `I = Set.Icc (0 : ℝ) 1` and, more generally, for
the unit intervals `Set.Icc (0 : R) 1`, `Set.Ioc (0 : R) 1` and `Set.Ioo (0 : R) 1` of an ordered
ring `R`, whose algebraic structure Mathlib provides in
`Mathlib.Algebra.Order.Interval.Set.Instances`:

* The tent map `TauCeti.iccTent : Icc 0 1 → Icc 0 1`, `t ↦ min (2 t) (2 - 2 t)`, which is `2 t`
  where `2 t ≤ 1` and `2 - 2 t` where `1 ≤ 2 t`, together with its value formula, continuity, and
  vanishing at both endpoints. For `R = ℝ` it rises linearly from `0` to `1` on `[0, 1 / 2]` and
  falls back to `0` on `[1 / 2, 1]`; for `R = ℤ`, where `Icc 0 1 = {0, 1}`, it is constantly `0`.
* The endpoint `1` of `(0, 1]` maps to the endpoint `1` of `[0, 1]`.
* The inclusions `(0, 1] → [0, 1]` and `(0, 1) → (0, 1]` are open embeddings omitting exactly
  the endpoints `0` and `1` respectively, and a continuous map on `[0, 1]` is determined by its
  endpoint values and its values on `(0, 1)`.
* The orientation-reversing involution `t ↦ 1 - t` on `(0, 1)`, counterpart to
  `unitInterval.symmHomeomorph`, and its compatibility with `unitInterval.symm` for `R = ℝ`.

## Main declarations

* `Set.Icc.convexComb_injective`: convex interpolation between distinct points of a real
  closed interval is injective in its unit-interval parameter.
* `Set.OrdConnected.convexComb_mem`: an order-connected subset of a real closed interval contains
  the convex combinations of its points.
* `unitInterval.coe_mul_mem_Icc`: for `t` in the unit interval and `0 ≤ d`, `t d ∈ [0, d]`.
* `unitInterval.mul_coe_pow_mem_Icc` bounds `a * t ^ n` in `[0, a]` for `0 ≤ a`, `t ∈ I` and
  `n : ℕ`.
* `unitInterval.eq_or_of_sub_eq_intCast`: two points of the unit interval differing by an integer
  are equal or are its two endpoints.
* `unitInterval.dense_Ioo`: the open interval `(0, 1)` is dense in the unit interval.
* `unitInterval.isClosed_and_zero_mem_and_one_mem_compl_biUnion_Ioo`: the complement of a union of
  open intervals is closed and contains `0` and `1`.
* `Set.Icc.dist_convexComb_left`: the convex combination of `x` and `y` with parameter `s` lies
  at distance `s * dist x y` from `x`.

* `TauCeti.iccTent`: the tent map `t ↦ min (2 t) (2 - 2 t)` on `Set.Icc (0 : R) 1`.
* `TauCeti.coe_iccTent`, `TauCeti.continuous_iccTent`, `TauCeti.iccTent_zero`,
  `TauCeti.iccTent_one`: the coercion formula, continuity, and vanishing at `0` and `1` of
  `TauCeti.iccTent`.
* `TauCeti.surjective_iccTent`: when `2` is invertible, `TauCeti.iccTent` is onto.
* `TauCeti.inclusion_Ioc_Icc_one`: the endpoint `1` of `(0, 1]` maps to `1 : Set.Icc (0 : R) 1`.
* `TauCeti.isOpenEmbedding_inclusion_Ioc_Icc_unitInterval`,
  `TauCeti.notMem_range_inclusion_Ioc_Icc_unitInterval_iff`: the open embedding `(0, 1] → [0, 1]`
  omits exactly `0`.
* `TauCeti.isOpenEmbedding_inclusion_Ioo_Ioc_zero_one`,
  `TauCeti.notMem_range_inclusion_Ioo_Ioc_zero_one_iff`: the open embedding `(0, 1) → (0, 1]`
  omits exactly `1`.
* `TauCeti.unitInterval_continuousMap_ext_of_eqOn_Ioo`: maps in `C(unitInterval, X)` agreeing at
  `0`, at `1` and on `(0, 1)` are equal.
* `TauCeti.iooSymmHomeomorph`, `TauCeti.coe_iooSymmHomeomorph`,
  `TauCeti.iooSymmHomeomorph_iooSymmHomeomorph`, `TauCeti.iooSymmHomeomorph_symm`: the
  orientation-reversing involutive homeomorphism `t ↦ 1 - t` on `Set.Ioo (0 : R) 1`, for a
  preordered additive group with one `R` in which subtraction is continuous.
* `TauCeti.inclusion_Ioo_Icc_iooSymmHomeomorph`: for `R = ℝ`, `TauCeti.iooSymmHomeomorph` agrees
  with `unitInterval.symm` under the inclusion `(0, 1) ↪ [0, 1]`.
-/

public section

open Set Topology
open scoped unitInterval

/-- For distinct points `x` and `y` of a real closed interval, `Set.Icc.convexComb x y` is injective
in its unit-interval parameter. -/
theorem Set.Icc.convexComb_injective {a b : ℝ} {x y : Icc a b} (h : x ≠ y) :
    Function.Injective (Icc.convexComb x y) := by
  have hxy : (x : ℝ) ≠ (y : ℝ) := fun hxy => h (Subtype.ext hxy)
  intro u v huv
  apply Subtype.ext
  apply AffineMap.lineMap_injective ℝ hxy
  simpa only [AffineMap.lineMap_apply_ring, Icc.coe_convexComb] using
    congrArg (fun z : Icc a b => (z : ℝ)) huv

/-- An order-connected subset of a real closed interval contains the convex combinations of its
points. -/
theorem Set.OrdConnected.convexComb_mem {a b : ℝ} {J : Set (Icc a b)} (hJ : J.OrdConnected)
    {x y : Icc a b} (hx : x ∈ J) (hy : y ∈ J) (t : I) : Icc.convexComb x y t ∈ J := by
  rcases le_total x y with h | h
  · exact hJ.out hx hy ⟨Icc.le_convexComb h t, Icc.convexComb_le h t⟩
  · rw [← Icc.convexComb_symm]
    exact hJ.out hy hx ⟨Icc.le_convexComb h _, Icc.convexComb_le h _⟩

/-- Scaling a nonnegative length `d` by a point `t` of the unit interval stays in `[0, d]`. -/
theorem unitInterval.coe_mul_mem_Icc (t : I) {d : ℝ} (hd : 0 ≤ d) : (t : ℝ) * d ∈ Icc 0 d :=
  ⟨mul_nonneg t.property.1 hd, mul_le_of_le_one_left hd t.property.2⟩

/-- Multiplying a nonnegative real number by any natural power of a unit interval parameter
keeps it between zero and its original value. -/
theorem unitInterval.mul_coe_pow_mem_Icc (t : I) {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    a * (t : ℝ) ^ n ∈ Icc 0 a := by
  rw [mul_comm, ← Set.Icc.coe_pow]
  exact unitInterval.coe_mul_mem_Icc (t ^ n) ha

/-- Two points of the unit interval whose difference is an integer are equal, or they are the two
endpoints `0` and `1`, in either order. -/
theorem unitInterval.eq_or_of_sub_eq_intCast {a a' : I} {n : ℤ} (h : (a' : ℝ) - a = n) :
    a' = a ∨ a = 0 ∧ a' = 1 ∨ a = 1 ∧ a' = 0 := by
  obtain ⟨ha₀, ha₁⟩ := a.property
  obtain ⟨ha₀', ha₁'⟩ := a'.property
  have hn₁ : n ≤ 1 := by exact_mod_cast (show (n : ℝ) ≤ 1 by linarith)
  have hn₂ : -1 ≤ n := by exact_mod_cast (show (-1 : ℝ) ≤ n by linarith)
  obtain rfl | rfl | rfl : n = -1 ∨ n = 0 ∨ n = 1 := by omega
  all_goals push_cast at h
  · exact Or.inr <| Or.inr ⟨Subtype.ext (by rw [Icc.coe_one]; linarith),
      Subtype.ext (by rw [Icc.coe_zero]; linarith)⟩
  · exact Or.inl (Subtype.ext (by linarith))
  · exact Or.inr <| Or.inl ⟨Subtype.ext (by rw [Icc.coe_zero]; linarith),
      Subtype.ext (by rw [Icc.coe_one]; linarith)⟩

/-- The open interval `(0, 1)` is dense in the unit interval. -/
theorem unitInterval.dense_Ioo : Dense (Ioo (0 : I) 1) := by
  rw [dense_iff_closure_eq, closure_Ioo zero_ne_one, univ_eq_Icc]

/-- The complement of the union of a family of open intervals is closed and contains `0` and `1`. -/
theorem unitInterval.isClosed_and_zero_mem_and_one_mem_compl_biUnion_Ioo (S : Set (I × I)) :
    IsClosed (⋃ q ∈ S, Ioo q.1 q.2)ᶜ ∧ 0 ∈ (⋃ q ∈ S, Ioo q.1 q.2)ᶜ ∧
      1 ∈ (⋃ q ∈ S, Ioo q.1 q.2)ᶜ :=
  ⟨(isOpen_biUnion fun _ _ ↦ isOpen_Ioo).isClosed_compl, by simp, by simp [not_lt_of_ge le_one']⟩

/-- The convex combination of points `x` and `y` of a real closed interval with parameter `s` lies
at distance `s * dist x y` from `x`. -/
theorem Set.Icc.dist_convexComb_left {a b : ℝ} (x y : Icc a b) (s : I) :
    dist (Icc.convexComb x y s) x = s * dist x y := by
  rw [Subtype.dist_eq, Subtype.dist_eq, Icc.coe_convexComb, ← AffineMap.lineMap_apply_ring,
    dist_lineMap_left, Real.norm_eq_abs, abs_of_nonneg s.property.1]

namespace TauCeti

section Tent

variable {R : Type*} [Ring R] [LinearOrder R] [IsOrderedRing R]

/-- The tent map `t ↦ min (2 t) (2 - 2 t)` on the unit interval `Set.Icc (0 : R) 1`: it is `2 t`
where `2 t ≤ 1` and `2 - 2 t` where `1 ≤ 2 t`. For `R = ℝ` it rises linearly from `0` to `1` on
`[0, 1 / 2]` and falls back to `0` on `[1 / 2, 1]`. -/
def iccTent (t : Icc (0 : R) 1) : Icc (0 : R) 1 :=
  ⟨min (2 * t) (2 - 2 * t),
    le_min (mul_nonneg zero_le_two t.property.1)
      (sub_nonneg.2 (mul_le_of_le_one_right zero_le_two t.property.2)),
    min_le_iff.2 <| (le_total (2 * t : R) 1).imp id fun h ↦
      sub_le_iff_le_add'.2 <| one_add_one_eq_two.symm.trans_le <| add_le_add_left h 1⟩

/-- The value of `TauCeti.iccTent t` is `min (2 t) (2 - 2 t)`. -/
@[simp]
theorem coe_iccTent (t : Icc (0 : R) 1) : (iccTent t : R) = min (2 * (t : R)) (2 - 2 * t) := (rfl)

/-- The tent map on the unit interval is continuous when subtraction and `min` are continuous
on `R`. -/
@[fun_prop]
theorem continuous_iccTent [TopologicalSpace R] [ContinuousSub R] [ContinuousInf R] :
    Continuous (iccTent (R := R)) := by
  -- `2 * x = x - (0 - x)`, so doubling is continuous without assuming `ContinuousMul R`.
  have h2 : Continuous fun x : R ↦ 2 * x :=
    (continuous_id.sub (continuous_const (y := (0 : R)) |>.sub continuous_id)).congr fun x ↦ by
      simp [two_mul]
  have hv : Continuous fun t : Icc (0 : R) 1 ↦ 2 * (t : R) := h2.comp continuous_subtypeVal
  unfold iccTent
  exact (hv.inf (continuous_const.sub hv)).subtype_mk _

/-- The tent map vanishes at `0`. -/
@[simp]
theorem iccTent_zero : iccTent (0 : Icc (0 : R) 1) = 0 := by
  ext
  simp

/-- The tent map vanishes at `1`. -/
@[simp]
theorem iccTent_one : iccTent (1 : Icc (0 : R) 1) = 0 := by
  ext
  norm_num

/-- When `2` is invertible, the tent map on the unit interval is onto: `x` is the value at
`⅟2 * x`. -/
theorem surjective_iccTent [Invertible (2 : R)] :
    Function.Surjective (iccTent : Icc (0 : R) 1 → Icc (0 : R) 1) := fun x ↦ by
  have h : 2 * (⅟2 * (x : R)) = x := mul_invOf_cancel_left' 2 _
  have h0 : 0 ≤ ⅟2 * (x : R) := le_of_not_gt fun hn ↦
    x.property.1.not_gt (by simpa only [← two_mul, h] using add_neg hn hn)
  have h1 : ⅟2 * (x : R) ≤ x := by
    simpa only [← two_mul, h] using le_add_of_nonneg_left (a := ⅟2 * (x : R)) h0
  refine ⟨⟨⅟2 * x, h0, h1.trans x.property.2⟩, Subtype.ext ?_⟩
  rw [coe_iccTent, h, min_eq_left]
  exact le_sub_iff_add_le.2 (one_add_one_eq_two (R := R) ▸ add_le_add x.property.2 x.property.2)

end Tent

/-- The endpoint `1` of `(0, 1]` maps to `1` under the canonical inclusion `(0, 1] ↪ [0, 1]`. -/
@[simp]
theorem inclusion_Ioc_Icc_one {R : Type*} [Zero R] [One R] [PartialOrder R] [ZeroLEOneClass R]
    [NeZero (1 : R)] :
    Set.inclusion Ioc_subset_Icc_self (1 : Ioc (0 : R) 1) = (1 : Icc (0 : R) 1) :=
  Subtype.ext Set.Ioc.coe_one

/-- The open embedding `(0, 1] → [0, 1]`. -/
theorem isOpenEmbedding_inclusion_Ioc_Icc_unitInterval :
    IsOpenEmbedding (Set.inclusion (Ioc_subset_Icc_self : Ioc (0 : ℝ) 1 ⊆ I)) :=
  isOpenEmbedding_inclusion_Ioc_Icc isOpen_Ioi

/-- The open embedding `(0, 1] → [0, 1]` omits exactly the endpoint `0`. -/
theorem notMem_range_inclusion_Ioc_Icc_unitInterval_iff (t : I) :
    t ∉ range (Set.inclusion (Ioc_subset_Icc_self : Ioc (0 : ℝ) 1 ⊆ I)) ↔ t = 0 := by
  rw [notMem_range_inclusion_Ioc_Icc_iff, ← Subtype.coe_inj, Icc.coe_zero]

/-- The open embedding `(0, 1) → (0, 1]`. -/
theorem isOpenEmbedding_inclusion_Ioo_Ioc_zero_one :
    IsOpenEmbedding (Set.inclusion (Ioo_subset_Ioc_self : Ioo (0 : ℝ) 1 ⊆ Ioc 0 1)) :=
  isOpenEmbedding_inclusion_Ioo_Ioc isOpen_Iio

/-- The open embedding `(0, 1) → (0, 1]` omits exactly the endpoint `1`. -/
theorem notMem_range_inclusion_Ioo_Ioc_zero_one_iff (t : Ioc (0 : ℝ) 1) :
    t ∉ range (Set.inclusion (Ioo_subset_Ioc_self : Ioo (0 : ℝ) 1 ⊆ Ioc 0 1)) ↔ t = 1 := by
  rw [notMem_range_inclusion_Ioo_Ioc_iff, ← Subtype.coe_inj, Ioc.coe_one]

/-- Two maps in `C(unitInterval, X)` are equal if they agree at `0`, at `1` and at every point of
`(0, 1)`. -/
theorem unitInterval_continuousMap_ext_of_eqOn_Ioo {X : Type*} [TopologicalSpace X]
    {g₁ g₂ : C(I, X)} (h₀ : g₁ 0 = g₂ 0) (h₁ : g₁ 1 = g₂ 1)
    (h : ∀ x : Ioo (0 : ℝ) 1, g₁ (Set.inclusion Ioo_subset_Icc_self x) =
      g₂ (Set.inclusion Ioo_subset_Icc_self x)) : g₁ = g₂ := by
  ext t
  rcases eq_or_ne t 0 with rfl | ht0
  · exact h₀
  rcases eq_or_ne t 1 with rfl | ht1
  · exact h₁
  exact h ⟨t, lt_of_le_of_ne t.property.1 (fun h => ht0 (Subtype.ext h.symm)),
    lt_of_le_of_ne t.property.2 (fun h => ht1 (Subtype.ext h))⟩

section IooSymm

variable {R : Type*} [AddCommGroupWithOne R] [Preorder R] [IsOrderedAddMonoid R]
  [TopologicalSpace R] [ContinuousSub R]

/-- Orientation-reversing homeomorphism `t ↦ 1 - t` on `(0, 1)`. -/
def iooSymmHomeomorph : Ioo (0 : R) 1 ≃ₜ Ioo (0 : R) 1 :=
  -- Mathlib's `Set.Ioo.one_sub_mem` needs a partial order; here strictness is checked by hand.
  have h (x : Ioo (0 : R) 1) : 1 - (x : R) ∈ Ioo (0 : R) 1 :=
    ⟨lt_of_le_not_ge (sub_nonneg.2 x.property.2.le) fun hle ↦
        x.property.2.not_ge (sub_nonpos.1 hle),
      lt_of_le_not_ge (sub_le_self 1 x.property.1.le) fun hle ↦
        x.property.1.not_ge (le_sub_self_iff 1 |>.1 hle)⟩
  { toFun x := ⟨1 - x, h x⟩
    invFun x := ⟨1 - x, h x⟩
    left_inv x := Subtype.ext (sub_sub_cancel 1 (x : R))
    right_inv x := Subtype.ext (sub_sub_cancel 1 (x : R))
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }

/-- The value of `TauCeti.iooSymmHomeomorph x` is `1 - x`. -/
@[simp]
theorem coe_iooSymmHomeomorph (x : Ioo (0 : R) 1) :
    (iooSymmHomeomorph x : R) = 1 - (x : R) :=
  (rfl)

/-- `iooSymmHomeomorph` is an involution. -/
@[simp]
theorem iooSymmHomeomorph_iooSymmHomeomorph (x : Ioo (0 : R) 1) :
    iooSymmHomeomorph (iooSymmHomeomorph x) = x :=
  Subtype.ext <| by simp

/-- `iooSymmHomeomorph` is its own inverse. -/
@[simp]
theorem iooSymmHomeomorph_symm : (iooSymmHomeomorph (R := R)).symm = iooSymmHomeomorph :=
  Homeomorph.ext fun x ↦
    iooSymmHomeomorph.symm_apply_eq.2 (iooSymmHomeomorph_iooSymmHomeomorph x).symm

end IooSymm

/-- `iooSymmHomeomorph` agrees with `unitInterval.symm` (`σ`) under the canonical inclusion
`(0, 1) ↪ [0, 1]`. -/
@[simp]
theorem inclusion_Ioo_Icc_iooSymmHomeomorph (x : Ioo (0 : ℝ) 1) :
    Set.inclusion Ioo_subset_Icc_self (iooSymmHomeomorph x) =
      σ (Set.inclusion Ioo_subset_Icc_self x) := by
  ext
  simp [unitInterval.coe_symm_eq]

end TauCeti
