/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.Group.Basic
public import TauCeti.Analysis.Asymptotics.RapidDecay
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.Compact
import TauCeti.Topology.UrysohnsLemma

/-!
# Heights on a topological group

A *height* on a topological group `G` is a continuous function `H : G → ℝ` with `1 ≤ H` which is
submultiplicative up to a constant, `H (x * y) ≤ C * (H x * H y)`, and polynomially bounded under
inversion, `H x⁻¹ ≤ C * H x ^ N`. Heights measure growth and decay of functions on `G`: a
function has moderate growth (`TauCeti.HasModerateGrowth`) if it is bounded by a power of `H`, and
it has rapid decay (`TauCeti.HasRapidDecay`) if its product with every power of `H` is bounded.

The main source of heights is `TauCeti.GroupHeight.ofMonoidHom`: a continuous homomorphism
`ρ : G → R` into the multiplicative monoid of a seminormed ring gives the height
`1 + ‖ρ x‖ + ‖ρ x⁻¹‖`. For a matrix representation this is the *dual-augmented* matrix height: the
summand `‖ρ x⁻¹‖` accounts for the entries of the dual representation, and makes the height
symmetric under inversion.

Growth conditions that allow every exponent see a height only up to polynomial equivalence:
`H'` is *polynomially dominated* by `H` if `H' ≤ C * H ^ N` for some `C` and `N`, that is, if `H'`
has moderate growth relative to `H` (`TauCeti.HasModerateGrowth H H'`). On a compact group all
heights are equivalent (`TauCeti.GroupHeight.hasModerateGrowth_of_compactSpace`).

## Main definitions

* `TauCeti.GroupHeight G`: heights on a topological group `G`.
* `TauCeti.GroupHeight.instCommMonoid`: heights form a commutative monoid under pointwise
  multiplication.
* `TauCeti.GroupHeight.ofMonoidHom`: the height of a continuous homomorphism into a seminormed
  ring.
* `TauCeti.GroupHeight.comp`: the pullback of a height along a continuous homomorphism.
* `TauCeti.GroupHeight.restrictFst`: the restriction of a height on a product to the first factor.

## Main results

* `TauCeti.GroupHeight.hasModerateGrowth_comp_mul_right`,
  `TauCeti.GroupHeight.hasModerateGrowth_comp_mul_left`,
  `TauCeti.GroupHeight.hasModerateGrowth_comp_inv`: a height is polynomially dominated by its
  translates and by its composition with inversion. By `TauCeti.HasRapidDecay.comp`, translations
  and inversion therefore preserve the functions of rapid decay with respect to a height.
* `TauCeti.GroupHeight.hasModerateGrowth_self_comp_mul_right`,
  `TauCeti.GroupHeight.hasModerateGrowth_self_comp_mul_left`: the translates of a height are
  polynomially dominated by the height.
* `TauCeti.GroupHeight.hasModerateGrowth_self_comp_inv`: conversely, the composition with inversion
  is polynomially dominated by the height.
* `TauCeti.GroupHeight.exists_mul_rpow_le`: `H (x * y) ^ N ≤ C * (H x ^ N * H y ^ M)` for every real
  exponent `N`, with `M` depending on `N`.
* `TauCeti.GroupHeight.exists_forall_mem_mul_le`: multiplication by a compact set changes a height
  by a bounded factor.
* `TauCeti.GroupHeight.exists_forall_mem_mul_rpow_le`: left multiplication by a compact set raises
  a real power of a height, also a negative one, by at most a bounded factor.
* `TauCeti.GroupHeight.exists_forall_mem_pow_le`: the height of `x ^ m` is at most `C ^ (m + 1)`,
  for `x` in a compact set.
* `TauCeti.GroupHeight.exists_forall_mem_le_restrictFst`: on `G × S` with `S` compact, a height on a
  product is comparable to its restriction to the first factor.
* `TauCeti.GroupHeight.exists_forall_mem_mk_one_le`: in particular `K (x, 1) ≤ C * K (x, y)` for
  `y ∈ S`.
* `TauCeti.GroupHeight.exists_forall_isCompact_setOf_le`: a locally compact σ-compact group has a
  height with compact sublevel sets.
-/

public section

open Asymptotics Filter Set Topology
open scoped Pointwise

namespace TauCeti

/-- A **height** on a topological group: a continuous function `H ≥ 1` which is submultiplicative
up to a constant and polynomially bounded under inversion. -/
structure GroupHeight (G : Type*) [TopologicalSpace G] [Group G] where
  /-- The underlying function. Use the coercion instead. -/
  protected toFun : G → ℝ
  protected continuous' : Continuous toFun
  protected one_le' : ∀ x, 1 ≤ toFun x
  protected exists_mul_le' : ∃ C : ℝ, ∀ x y, toFun (x * y) ≤ C * (toFun x * toFun y)
  protected exists_inv_le' : ∃ (C : ℝ) (N : ℕ), ∀ x, toFun x⁻¹ ≤ C * toFun x ^ N

namespace GroupHeight

variable {G : Type*} [TopologicalSpace G] [Group G]

instance instFunLike : FunLike (GroupHeight G) G ℝ where
  coe H := H.toFun
  coe_injective H H' h := by cases H; cases H'; congr

@[simp]
theorem coe_mk (f : G → ℝ) (h₁ h₂ h₃ h₄) : ⇑(⟨f, h₁, h₂, h₃, h₄⟩ : GroupHeight G) = f :=
  (rfl)

@[ext]
theorem ext {H H' : GroupHeight G} (h : ∀ x, H x = H' x) : H = H' :=
  DFunLike.ext _ _ h

variable (H : GroupHeight G)

@[fun_prop]
protected theorem continuous : Continuous H :=
  H.continuous'

theorem one_le (x : G) : 1 ≤ H x :=
  H.one_le' x

theorem pos (x : G) : 0 < H x :=
  zero_lt_one.trans_le (H.one_le x)

theorem nonneg (x : G) : 0 ≤ H x :=
  (H.pos x).le

/-- A bound for a nonnegative number by a power of a height remains true with a larger exponent. The
constant `C` need not be assumed nonnegative. -/
theorem le_mul_rpow_of_le {a C M N : ℝ} {x : G} (ha : 0 ≤ a) (h : a ≤ C * H x ^ M) (hMN : M ≤ N) :
    a ≤ C * H x ^ N :=
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left (ha.trans h) (Real.rpow_pos_of_pos (H.pos x) M)
  h.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (H.one_le x) hMN) hC)

/-- A height is submultiplicative up to a positive constant. -/
theorem exists_mul_le : ∃ C : ℝ, 0 < C ∧ ∀ x y, H (x * y) ≤ C * (H x * H y) := by
  obtain ⟨C, hC⟩ := H.exists_mul_le'
  exact ⟨max C 1, by positivity, fun x y ↦ (hC x y).trans <|
    mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg (H.nonneg x) (H.nonneg y))⟩

/-- A height is polynomially bounded under inversion, with a positive constant. -/
theorem exists_inv_le : ∃ (C : ℝ) (N : ℕ), 0 < C ∧ ∀ x, H x⁻¹ ≤ C * H x ^ N := by
  obtain ⟨C, N, hC⟩ := H.exists_inv_le'
  exact ⟨max C 1, N, by positivity, fun x ↦ (hC x).trans <|
    mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (H.nonneg x) N)⟩

/-- Right translation by a fixed element changes every real power of a height, also a negative one,
by at most a constant factor: the translate is `O` of that power, on the whole group. -/
theorem isBigO_rpow_comp_mul_right (N : ℝ) (y : G) :
    (fun x ↦ H (x * y) ^ N) =O[⊤] fun x ↦ H x ^ N := by
  obtain ⟨C, -, h⟩ := H.exists_mul_le
  have hle (z : G) : (fun x ↦ H (x * z)) =O[⊤] H := isBigO_of_le' ⊤ (c := C * H z) fun x ↦ by
    rw [Real.norm_of_nonneg (H.nonneg _), Real.norm_of_nonneg (H.nonneg _)]
    exact (h x z).trans_eq (by ring)
  have hge : H =O[⊤] fun x ↦ H (x * y) := by
    simpa [Function.comp_def] using
      (hle y⁻¹).comp_tendsto (tendsto_top (f := fun x ↦ x * y) (l := ⊤))
  exact (IsTheta.rpow (.of_forall fun x ↦ H.nonneg _) (.of_forall H.nonneg) ⟨hle y, hge⟩).isBigO

/-- **Real powers of a height at a product.** For every real exponent `N`, also a negative one, the
function `H (x * y) ^ N` is bounded by `H x ^ N`, with the same exponent, times a power of `H y`. -/
theorem exists_mul_rpow_le (N : ℝ) :
    ∃ (C : ℝ) (M : ℕ), 0 < C ∧ ∀ x y, H (x * y) ^ N ≤ C * (H x ^ N * H y ^ M) := by
  obtain ⟨C, hC, hmul⟩ := H.exists_mul_le
  obtain ⟨C', k, hC', hinv⟩ := H.exists_inv_le
  have hle {t : ℝ} {n : ℕ} (h : t ≤ n) (y : G) : H y ^ t ≤ H y ^ n := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (H.one_le y) h
  rcases le_total 0 N with hN | hN
  · refine ⟨C ^ N, ⌈N⌉₊, by positivity, fun x y ↦ ?_⟩
    refine (Real.rpow_le_rpow (H.nonneg _) (hmul x y) hN).trans ?_
    rw [Real.mul_rpow hC.le (mul_nonneg (H.nonneg x) (H.nonneg y)),
      Real.mul_rpow (H.nonneg x) (H.nonneg y)]
    have := Real.rpow_nonneg (H.nonneg x) N
    gcongr
    exact hle (Nat.le_ceil N) y
  · -- For a negative exponent use `H x ≤ C * H (x * y) * H y⁻¹`.
    have hx (x y : G) : H x ≤ C * C' * H y ^ k * H (x * y) := calc
      H x ≤ C * (H (x * y) * H y⁻¹) := by simpa using hmul (x * y) y⁻¹
      _ ≤ C * (H (x * y) * (C' * H y ^ k)) := by
        have := H.nonneg (x * y)
        gcongr
        exact hinv y
      _ = _ := by ring
    refine ⟨(C * C') ^ (-N), ⌈k * -N⌉₊, by positivity, fun x y ↦ ?_⟩
    have hxy := H.pos (x * y)
    have hy := H.pos y
    have h := Real.rpow_le_rpow_of_nonpos (H.pos x) (hx x y) hN
    rw [Real.mul_rpow (by positivity) hxy.le, Real.mul_rpow (by positivity) (by positivity)] at h
    calc H (x * y) ^ N
        = (C * C') ^ (-N) *
            (((C * C') ^ N * (H y ^ k) ^ N * H (x * y) ^ N) * (H y ^ k) ^ (-N)) := by
          rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
          field_simp
      _ ≤ (C * C') ^ (-N) * (H x ^ N * H y ^ ⌈k * -N⌉₊) := by
        have := Real.rpow_nonneg (H.nonneg x) N
        gcongr
        rw [← Real.rpow_natCast, ← Real.rpow_mul hy.le]
        exact hle (Nat.le_ceil _) y

/-! ### Examples -/

/-- The constant height `1`. -/
instance instOne : One (GroupHeight G) where
  one := ⟨1, continuous_const, fun _ ↦ le_rfl, ⟨1, fun _ _ ↦ by simp⟩, ⟨1, 0, fun _ ↦ by simp⟩⟩

@[simp]
theorem one_apply (x : G) : (1 : GroupHeight G) x = 1 :=
  (rfl)

instance instInhabited : Inhabited (GroupHeight G) :=
  ⟨1⟩

/-- The pointwise product of two heights. It is at least as large as each factor. -/
instance instMul : Mul (GroupHeight G) where
  mul H H' :=
    { toFun := fun x ↦ H x * H' x
      continuous' := H.continuous.mul H'.continuous
      one_le' := fun x ↦ one_le_mul_of_one_le_of_one_le (H.one_le x) (H'.one_le x)
      exists_mul_le' := by
        obtain ⟨C, hC, h⟩ := H.exists_mul_le
        obtain ⟨C', -, h'⟩ := H'.exists_mul_le
        refine ⟨C * C', fun x y ↦ (mul_le_mul (h x y) (h' x y) (H'.nonneg _) (mul_nonneg hC.le
          (mul_nonneg (H.nonneg x) (H.nonneg y)))).trans_eq (by ring)⟩
      exists_inv_le' := by
        obtain ⟨C, N, hC, h⟩ := H.exists_inv_le
        obtain ⟨C', N', hC', h'⟩ := H'.exists_inv_le
        refine ⟨C * C', max N N', fun x ↦ (mul_le_mul
          ((h x).trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ (H.one_le x) (le_max_left N N')) hC.le))
          ((h' x).trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ (H'.one_le x) (le_max_right N N')) hC'.le))
          (H'.nonneg _) (mul_nonneg hC.le (pow_nonneg (H.nonneg x) _))).trans_eq
            (by rw [mul_pow]; ring)⟩ }

@[simp]
theorem mul_apply (H H' : GroupHeight G) (x : G) : (H * H') x = H x * H' x :=
  (rfl)

instance instCommMonoid : CommMonoid (GroupHeight G) where
  mul_assoc _ _ _ := ext fun _ ↦ by simp [mul_assoc]
  one_mul _ := ext fun _ ↦ by simp
  mul_one _ := ext fun _ ↦ by simp
  mul_comm _ _ := ext fun _ ↦ by simp [mul_comm]

/-- A height is at most its product with another height on the left. -/
theorem le_mul_left (H H' : GroupHeight G) (x : G) : H x ≤ (H' * H) x :=
  le_mul_of_one_le_left (H.nonneg x) (H'.one_le x)

/-- A height is at most its product with another height on the right. -/
theorem le_mul_right (H H' : GroupHeight G) (x : G) : H x ≤ (H * H') x :=
  le_mul_of_one_le_right (H.nonneg x) (H'.one_le x)

/-- **The height of a continuous homomorphism** `ρ : G → R` into the multiplicative monoid of a
seminormed ring, `x ↦ 1 + ‖ρ x‖ + ‖ρ x⁻¹‖`. For a matrix representation of `G` this is its
dual-augmented matrix height. -/
def ofMonoidHom [ContinuousInv G] {R : Type*} [SeminormedRing R] (ρ : G →* R)
    (hρ : Continuous ρ) : GroupHeight G where
  toFun x := 1 + ‖ρ x‖ + ‖ρ x⁻¹‖
  continuous' := (continuous_const.add hρ.norm).add (hρ.comp continuous_inv).norm
  one_le' x := by linarith [norm_nonneg (ρ x), norm_nonneg (ρ x⁻¹)]
  exists_mul_le' := by
    refine ⟨1, fun x y ↦ ?_⟩
    have h₁ : ‖ρ (x * y)‖ ≤ ‖ρ x‖ * ‖ρ y‖ := by simpa using norm_mul_le (ρ x) (ρ y)
    have h₂ : ‖ρ (x * y)⁻¹‖ ≤ ‖ρ x⁻¹‖ * ‖ρ y⁻¹‖ := by
      simpa [mul_comm] using norm_mul_le (ρ y⁻¹) (ρ x⁻¹)
    nlinarith [norm_nonneg (ρ x), norm_nonneg (ρ y), norm_nonneg (ρ x⁻¹), norm_nonneg (ρ y⁻¹),
      mul_nonneg (norm_nonneg (ρ x)) (norm_nonneg (ρ y⁻¹)),
      mul_nonneg (norm_nonneg (ρ x⁻¹)) (norm_nonneg (ρ y))]
  exists_inv_le' := ⟨1, 1, fun x ↦ by rw [inv_inv, one_mul, pow_one, add_right_comm]⟩

@[simp]
theorem ofMonoidHom_apply [ContinuousInv G] {R : Type*} [SeminormedRing R] (ρ : G →* R)
    (hρ : Continuous ρ) (x : G) : ofMonoidHom ρ hρ x = 1 + ‖ρ x‖ + ‖ρ x⁻¹‖ :=
  (rfl)

/-- **The pullback of a height** along a continuous homomorphism. For the inclusion of a subgroup
or of a factor of a product it is the restriction of the height. -/
def comp {G' : Type*} [TopologicalSpace G'] [Group G'] (φ : G' →* G) (hφ : Continuous φ) :
    GroupHeight G' where
  toFun x := H (φ x)
  continuous' := H.continuous.comp hφ
  one_le' x := H.one_le (φ x)
  exists_mul_le' := H.exists_mul_le'.imp fun _ h x y ↦ by rw [map_mul]; exact h _ _
  exists_inv_le' :=
    let ⟨C, N, h⟩ := H.exists_inv_le'
    ⟨C, N, fun x ↦ by rw [map_inv]; exact h _⟩

@[simp]
theorem comp_apply {G' : Type*} [TopologicalSpace G'] [Group G'] (φ : G' →* G)
    (hφ : Continuous φ) (x : G') : H.comp φ hφ x = H (φ x) :=
  (rfl)

/-- **The restriction of a height on a product** `G × G'` to the first factor, `x ↦ K (x, 1)`. -/
def restrictFst {G' : Type*} [TopologicalSpace G'] [Group G'] (K : GroupHeight (G × G')) :
    GroupHeight G :=
  K.comp (.inl G G') (continuous_id.prodMk continuous_const)

@[simp]
theorem restrictFst_apply {G' : Type*} [TopologicalSpace G'] [Group G'] (K : GroupHeight (G × G'))
    (x : G) : K.restrictFst x = K (x, 1) :=
  (rfl)

/-! ### Multiplication by a compact set -/

/-- **Multiplication by a compact set changes a height by a bounded factor**, on either side. -/
theorem exists_forall_mem_mul_le {K : Set G} (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ k ∈ K, ∀ x, (H (k * x) ≤ C * H x ∧ H x ≤ C * H (k * x)) ∧
      H (x * k) ≤ C * H x ∧ H x ≤ C * H (x * k) := by
  obtain ⟨C, hC, hmul⟩ := H.exists_mul_le
  obtain ⟨C', N, hC', hinv⟩ := H.exists_inv_le
  obtain ⟨b, hb⟩ := hK.bddAbove_image H.continuous.continuousOn
  let B := max b 1
  let A := max B (C' * B ^ N)
  have hA : 0 < A := lt_max_of_lt_left (lt_max_of_lt_right one_pos)
  have hB {k : G} (hk : k ∈ K) : H k ≤ B := (hb (Set.mem_image_of_mem H hk)).trans (le_max_left _ _)
  have h₁ {k : G} (hk : k ∈ K) : H k ≤ A := (hB hk).trans (le_max_left _ _)
  have h₂ {k : G} (hk : k ∈ K) : H k⁻¹ ≤ A := (hinv k).trans <| (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (H.nonneg k) (hB hk) N) hC'.le).trans (le_max_right _ _)
  have hl {k : G} (hk : H k ≤ A) (x : G) : H (k * x) ≤ C * A * H x := (hmul k x).trans <| by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk (H.nonneg x)) hC.le
  have hr {k : G} (hk : H k ≤ A) (x : G) : H (x * k) ≤ C * A * H x := (hmul x k).trans <| by
    rw [mul_assoc, mul_comm (H x)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk (H.nonneg x)) hC.le
  exact ⟨C * A, mul_pos hC hA, fun k hk x ↦ ⟨⟨hl (h₁ hk) x, by simpa using hl (h₂ hk) (k * x)⟩,
    hr (h₁ hk) x, by simpa using hr (h₂ hk) (x * k)⟩⟩

/-- **Left multiplication by a compact set raises every real power of a height**, also a negative
one, by at most a bounded factor. -/
theorem exists_forall_mem_mul_rpow_le {K : Set G} (hK : IsCompact K) (N : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ k ∈ K, ∀ x, H (k * x) ^ N ≤ C * H x ^ N := by
  obtain ⟨C, hC, h⟩ := H.exists_forall_mem_mul_le hK
  refine ⟨C ^ |N|, by positivity, fun k hk x ↦ ?_⟩
  obtain ⟨hle, hge⟩ := (h k hk x).1
  rcases le_total 0 N with hN | hN
  · rw [abs_of_nonneg hN, ← Real.mul_rpow hC.le (H.nonneg x)]
    exact Real.rpow_le_rpow (H.nonneg _) hle hN
  · calc H (k * x) ^ N = C ^ (-N) * (C * H (k * x)) ^ N := by
          rw [Real.mul_rpow hC.le (H.nonneg _), ← mul_assoc, ← Real.rpow_add hC]
          simp
      _ ≤ C ^ |N| * H x ^ N := by
          rw [abs_of_nonpos hN]
          gcongr ?_ * ?_
          exact Real.rpow_le_rpow_of_nonpos (H.pos x) hge hN

/-- **The height of a power** grows at most exponentially in the exponent, uniformly on a compact
set. -/
theorem exists_forall_mem_pow_le {K : Set G} (hK : IsCompact K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x ∈ K, ∀ m : ℕ, H (x ^ m) ≤ C ^ (m + 1) := by
  obtain ⟨C, -, h⟩ := H.exists_forall_mem_mul_le hK
  refine ⟨max C (H 1), le_max_of_le_right (H.one_le 1), fun x hx m ↦ ?_⟩
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ' x, pow_succ' _ (m + 1)]
    exact (h x hx _).1.1.trans (mul_le_mul (le_max_left _ _) ih (H.nonneg _)
      (le_max_of_le_right (H.nonneg 1)))

/-- **A height on a product is comparable to its restriction to the first factor** as long as the
second variable stays in a compact set. -/
theorem exists_forall_mem_le_restrictFst {G' : Type*} [TopologicalSpace G'] [Group G']
    (K : GroupHeight (G × G')) {S : Set G'} (hS : IsCompact S) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, ∀ y ∈ S,
      K (x, y) ≤ C * K.restrictFst x ∧ K.restrictFst x ≤ C * K (x, y) := by
  obtain ⟨C, hC, h⟩ := K.exists_forall_mem_mul_le ((isCompact_singleton (x := (1 : G))).prod hS)
  exact ⟨C, hC, fun x y hy ↦ by simpa using (h (1, y) ⟨rfl, hy⟩ (x, 1)).2⟩

/-- For a height on a product, the height of `(x, y)` bounds that of `(x, 1)` up to a constant, as
long as `y` stays in a compact set. -/
theorem exists_forall_mem_mk_one_le {G' : Type*} [TopologicalSpace G'] [Group G']
    (K : GroupHeight (G × G')) {S : Set G'} (hS : IsCompact S) :
    ∃ C : ℝ, ∀ x, ∀ y ∈ S, K (x, 1) ≤ C * K (x, y) := by
  obtain ⟨C, -, h⟩ := K.exists_forall_mem_le_restrictFst hS
  exact ⟨C, fun x y hy ↦ by simpa using (h x y hy).2⟩

/-! ### Polynomial domination -/

/-- A height is polynomially dominated by its right translates. -/
theorem hasModerateGrowth_comp_mul_right (y : G) : HasModerateGrowth (fun x ↦ H (x * y)) H := by
  obtain ⟨C, -, hC⟩ := H.exists_mul_le
  refine (HasModerateGrowth.iff_nat fun x ↦ H.one_le (x * y)).2 ⟨C * H y⁻¹, 1, fun x ↦ ?_⟩
  rw [Real.norm_of_nonneg (H.nonneg x)]
  simpa [mul_assoc, mul_comm (H y⁻¹)] using hC (x * y) y⁻¹

/-- The right translates of a height are polynomially dominated by the height. -/
theorem hasModerateGrowth_self_comp_mul_right (y : G) : HasModerateGrowth H fun x ↦ H (x * y) :=
  (HasModerateGrowth.iff_isBigO H.nonneg).2
    ⟨1, zero_le_one, by simpa using H.isBigO_rpow_comp_mul_right 1 y⟩

/-- A height is polynomially dominated by its left translates. -/
theorem hasModerateGrowth_comp_mul_left (y : G) : HasModerateGrowth (fun x ↦ H (y * x)) H := by
  obtain ⟨C, -, hC⟩ := H.exists_mul_le
  refine (HasModerateGrowth.iff_nat fun x ↦ H.one_le (y * x)).2 ⟨C * H y⁻¹, 1, fun x ↦ ?_⟩
  rw [Real.norm_of_nonneg (H.nonneg x)]
  simpa [mul_assoc] using hC y⁻¹ (y * x)

/-- The left translates of a height are polynomially dominated by the height. -/
theorem hasModerateGrowth_self_comp_mul_left (y : G) : HasModerateGrowth H fun x ↦ H (y * x) := by
  obtain ⟨C, -, hC⟩ := H.exists_mul_le
  refine (HasModerateGrowth.iff_nat H.one_le).2 ⟨C * H y, 1, fun x ↦ ?_⟩
  rw [Real.norm_of_nonneg (H.nonneg _)]
  simpa [mul_assoc] using hC y x

/-- A height is polynomially dominated by its composition with inversion. -/
theorem hasModerateGrowth_comp_inv : HasModerateGrowth (fun x ↦ H x⁻¹) H := by
  obtain ⟨C, N, -, hC⟩ := H.exists_inv_le
  refine (HasModerateGrowth.iff_nat fun x ↦ H.one_le x⁻¹).2 ⟨C, N, fun x ↦ ?_⟩
  rw [Real.norm_of_nonneg (H.nonneg x)]
  simpa using hC x⁻¹

/-- The composition of a height with inversion is polynomially dominated by the height. -/
theorem hasModerateGrowth_self_comp_inv : HasModerateGrowth H fun x ↦ H x⁻¹ := by
  obtain ⟨C, N, -, hC⟩ := H.exists_inv_le
  exact (HasModerateGrowth.iff_nat H.one_le).2 ⟨C, N, fun x ↦ by
    simpa only [Real.norm_of_nonneg (H.nonneg x⁻¹)] using hC x⟩

/-- Polynomial domination of heights on a product passes to their restrictions to the first
factor. -/
theorem hasModerateGrowth_restrictFst {G' : Type*} [TopologicalSpace G'] [Group G']
    {K K' : GroupHeight (G × G')} (h : HasModerateGrowth ⇑K ⇑K') :
    HasModerateGrowth ⇑K.restrictFst ⇑K'.restrictFst := by
  obtain ⟨n, hn, C, hC, h⟩ := hasModerateGrowth_iff.1 h
  exact hasModerateGrowth_iff.2 ⟨n, hn, C, hC, fun x ↦ by simpa using h (x, 1)⟩

/-- On a compact group every height is polynomially dominated by every other: heights on a compact
group are bounded. -/
theorem hasModerateGrowth_of_compactSpace [CompactSpace G] (H H' : GroupHeight G) :
    HasModerateGrowth ⇑H ⇑H' := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn H'.continuous.continuousOn
  exact .of_bounded fun x ↦ hC x (Set.mem_univ x)

/-! ### Heights with compact sublevel sets -/

section Exhaustion

variable [IsTopologicalGroup G]

/-- The function `x ↦ K.find x` of a compact exhaustion `K` is at distance at most one from a
continuous function. -/
private theorem exists_continuousMap_find_le (K : CompactExhaustion G) :
    ∃ l : C(G, ℝ), ∀ x, (K.find x : ℝ) ≤ l x + 1 ∧ l x ≤ K.find x := by
  obtain ⟨ψ, -, hsupp, h01, hone, -⟩ := K.exists_monotone_cutoff
  have hzero {n : ℕ} {x : G} (h : K.find x ≤ n) : 1 - ψ n x = 0 := by
    rw [hone n (K.mem_iff_find_le.2 h), Pi.one_apply, sub_self]
  have hsum (x : G) : ∑ᶠ n, (1 - ψ n x) = ∑ n ∈ Finset.range (K.find x), (1 - ψ n x) :=
    finsum_eq_sum_of_support_subset _ fun n hn ↦ by
      simpa using lt_of_not_ge fun h ↦ hn (hzero h)
  refine ⟨⟨fun x ↦ ∑ᶠ n, (1 - ψ n x), continuous_finsum (fun n ↦ by fun_prop) fun x ↦
    ⟨interior (K (K.find x + 1)),
      isOpen_interior.mem_nhds (K.subset_interior_succ _ (K.mem_find x)),
      (finite_Iic (K.find x)).subset ?_⟩⟩, fun x ↦ ?_⟩
  · rintro n ⟨y, hy, hyx⟩
    by_contra h
    exact hy (hzero ((K.mem_iff_find_le.1 (interior_subset hyx)).trans (by simpa using h)))
  · rw [ContinuousMap.coe_mk, hsum]
    constructor
    · rcases Nat.eq_zero_or_pos (K.find x) with h | h
      · simp [h]
      · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
        have h1 (n) (hn : n ∈ Finset.range m) : 1 - ψ n x = 1 := by
          have hx : x ∉ tsupport (ψ n) := fun hx ↦ by
            have := K.mem_iff_find_le.1 (interior_subset (hsupp n hx))
            have := Finset.mem_range.1 hn
            omega
          rw [image_eq_zero_of_notMem_tsupport hx, sub_zero]
        rw [hm, Finset.sum_range_succ, Finset.sum_congr rfl h1]
        simpa using (h01 m x).2
    · exact (Finset.sum_le_card_nsmul _ _ 1 fun n _ ↦ by linarith [(h01 n x).1]).trans (by simp)

variable [WeaklyLocallyCompactSpace G] [SigmaCompactSpace G]

variable (G) in
/-- A compact exhaustion of a group in which each set contains the products and the inverses of the
elements of the previous one. -/
private theorem exists_compactExhaustion_mul_subset : ∃ K : CompactExhaustion G,
    ∀ n, K n * K n ⊆ K (n + 1) ∧ (K n)⁻¹ ⊆ K (n + 1) := by
  let E : CompactExhaustion G := default
  have hnext (n : ℕ) (S : {S : Set G // IsCompact S}) : ∃ T : {T : Set G // IsCompact T},
      S.val ∪ S.val * S.val ∪ S.val⁻¹ ∪ E n ⊆ interior T.val := by
    obtain ⟨T, hT, h⟩ := exists_compact_superset
      (((S.property.union (S.property.mul S.property)).union S.property.inv).union (E.isCompact n))
    exact ⟨⟨T, hT⟩, h⟩
  choose next h using hnext
  let K (n : ℕ) : {S : Set G // IsCompact S} := Nat.rec ⟨∅, isCompact_empty⟩ next n
  have hK (n : ℕ) : (K n).val ∪ (K n).val * (K n).val ∪ (K n).val⁻¹ ∪ E n ⊆
      interior (K (n + 1)).val := h n (K n)
  refine ⟨⟨fun n ↦ (K n).val, fun n ↦ (K n).property, fun n x hx ↦ hK n (by simp [hx]),
    iUnion_eq_univ_iff.2 fun x ↦ ?_⟩, fun n ↦ ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩⟩
  · obtain ⟨n, hn⟩ := E.exists_mem x
    exact ⟨n + 1, interior_subset (hK n (.inr hn))⟩
  · exact interior_subset (hK n (.inl (.inl (.inr hx))))
  · exact interior_subset (hK n (.inl (.inr hx)))

variable (G) in
/-- **A locally compact σ-compact group has a height with compact sublevel sets.** It is the
exponential of a continuous function that is subadditive up to a constant and is obtained from a
compact exhaustion `K` with `K n * K n ⊆ K (n + 1)`. -/
theorem exists_forall_isCompact_setOf_le :
    ∃ H : GroupHeight G, ∀ R : ℝ, IsCompact {x | H x ≤ R} := by
  obtain ⟨K, hK⟩ := exists_compactExhaustion_mul_subset G
  obtain ⟨l, hl⟩ := exists_continuousMap_find_le K
  have hmul (x y : G) : K.find (x * y) ≤ max (K.find x) (K.find y) + 1 :=
    K.mem_iff_find_le.1 <| (hK _).1 <| mul_mem_mul (K.mem_iff_find_le.2 (le_max_left _ _))
      (K.mem_iff_find_le.2 (le_max_right _ _))
  have hinv (x : G) : K.find x⁻¹ ≤ K.find x + 1 :=
    K.mem_iff_find_le.1 <| (hK _).2 <| Set.inv_mem_inv.2 (K.mem_find x)
  have h0 (x : G) : 0 ≤ l x + 1 := (Nat.cast_nonneg _).trans (hl x).1
  let H : GroupHeight G :=
    { toFun := fun x ↦ Real.exp (l x + 1)
      continuous' := by fun_prop
      one_le' := fun x ↦ Real.one_le_exp (h0 x)
      exists_mul_le' := ⟨Real.exp 2, fun x y ↦ by
        rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
        have h : (K.find (x * y) : ℝ) ≤ K.find x + K.find y + 1 := by
          exact_mod_cast (hmul x y).trans (by omega)
        linarith [(hl (x * y)).2, (hl x).1, (hl y).1]⟩
      exists_inv_le' := ⟨Real.exp 2, 1, fun x ↦ by
        rw [pow_one, ← Real.exp_add, Real.exp_le_exp]
        have h : (K.find x⁻¹ : ℝ) ≤ K.find x + 1 := by exact_mod_cast hinv x
        linarith [(hl x⁻¹).2, (hl x).1]⟩ }
  refine ⟨H, fun R ↦ (K.isCompact ⌈Real.log R⌉₊).of_isClosed_subset
    (isClosed_le H.continuous continuous_const) fun x hx ↦ K.mem_iff_find_le.2 ?_⟩
  have hx' : Real.exp (l x + 1) ≤ R := hx
  have h := (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le hx')).2 hx'
  exact_mod_cast ((hl x).1.trans h).trans (Nat.le_ceil _)

end Exhaustion

end GroupHeight

end TauCeti
