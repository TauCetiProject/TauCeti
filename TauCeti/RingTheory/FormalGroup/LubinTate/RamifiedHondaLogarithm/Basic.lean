/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.FormalGroup.LubinTate.RamifiedHondaLogarithm.Series
public import TauCeti.RingTheory.FormalGroup.Module.Point
public import Mathlib.Analysis.Normed.Ring.Ultra
import TauCeti.Algebra.Group.Basic
import TauCeti.Analysis.Normed.Group.Ultra
import TauCeti.Analysis.Normed.Monoid.MulUnit
import TauCeti.Analysis.Normed.Ring.Basic
import TauCeti.Analysis.Normed.Ring.IteratedPower
import TauCeti.Analysis.Normed.Ring.Scaling
import TauCeti.Analysis.SpecificLimits.DoublingGrowth
import TauCeti.RingTheory.FormalGroup.Module.Norm
import TauCeti.RingTheory.FormalGroup.TopNilpotentPoint.Norm

/-!
# The logarithm `∑ x ^ qⁿ / πⁿ` on the points of a formal module

Let `q > 1` be a natural number and let `B` be a complete normed `O`-algebra, not necessarily
commutative, in which `π` becomes a unit `ϖ`. The series `ℓ(b) = ∑ₙ ϖ⁻ⁿ b ^ qⁿ`
(`Units.ramifiedHondaLog`) converges for `‖b‖ < 1`.

Suppose that `B` is ultrametric and that `ϖ` scales the norm by a constant `c < 1`. Let `ρ` be a
formal `O`-module such that the series `[π]` satisfies `ℓ([π](X)) = π ℓ(X)`
(`TauCeti.HasRamifiedHondaLog`), and let `ι : S → B` be a homomorphism of `O`-algebras with values
in the closed unit ball, and in the open unit ball on topologically nilpotent elements. Then `ℓ` is
an `O`-linear map from the points of `ρ` in `S` to `B`
(`TauCeti.FormalModule.ramifiedHondaLogPointHom`): it turns the addition of the formal group law
into the addition of `B`.

No identity between power series over a ring containing `1 / π` is used. Since `[π]` contracts the
points, `[πᵐ](x)` has norm at most a constant times `cᵐ`, while `ℓ(b) - b` and the difference
between the formal and the ordinary sum of two points are of second order. So the defect
`d = ℓ(x +_F y) - ℓ(x) - ℓ(y)` satisfies `‖ϖᵐ d‖ = O(c²ᵐ)`, whence `d = 0`.

## Main definitions

* `Units.ramifiedHondaLog ϖ q b`: the sum `∑ₙ ϖ⁻ⁿ b ^ qⁿ`.
* `TauCeti.FormalModule.ramifiedHondaLogPointHom`: the logarithm as an `O`-linear map on points.

## Main results

* `Units.summable_ramifiedHondaLog`: the logarithm series converges for `‖b‖ < 1` and `q > 1`.
* `Units.ramifiedHondaLog_eq_add`: the recursion `ℓ(b) = b + ϖ⁻¹ ℓ(b ^ q)`.
* `Units.map_ramifiedHondaLog`: continuous ring homomorphisms commute with the logarithm.
* `Units.norm_ramifiedHondaLog_sub_ramifiedHondaLog_le`: if `‖q‖ ≤ c`, then
  `‖ℓ(a) - ℓ(b)‖ ≤ ‖a - b‖` for commuting `a` and `b` in the open unit ball with `‖a - b‖ ≤ c`.
* `Units.exists_units_mul_eq_ramifiedHondaLog`: `ℓ(b)` is a unit times `b` for `‖b‖ < c`.
* `TauCeti.HasRamifiedHondaLog.ramifiedHondaLog_algHom_apply`: if `ℓ(g(X)) = π ℓ(X)`, then
  `ℓ(κ(g)) = ϖ ℓ(κ(X))` for every homomorphism `κ` from `O⟦X⟧` to the closed unit ball with
  `‖κ(X)‖ < 1`.
* `TauCeti.HasRamifiedHondaLog.ramifiedHondaLog_toTopNilpotentPointHom`: if the series of a
  homomorphism `f` of formal groups satisfies `ℓ(f(X)) = π ℓ(X)`, then `ℓ(f(x)) = ϖ ℓ(x)` at
  every point `x` with `‖ι(x)‖ < 1`.
* `Units.norm_ramifiedHondaLog_sub_le`: `‖ℓ(b) - b‖ ≤ c⁻¹ ‖b‖²` for `‖b‖ ≤ c`.
* `TauCeti.FormalModule.norm_ramifiedHondaLogPointHom_sub_le`: points whose coordinates are
  congruent modulo the ball of radius `c` have logarithms congruent modulo this ball.

## References

* J.-P. Serre, *Local class field theory*, in J. W. S. Cassels and A. Fröhlich (eds.),
  *Algebraic Number Theory*, Academic Press (1967), §3.
* P. Scholze and J. Weinstein, *Moduli of `p`-divisible groups*, Camb. J. Math. 1 (2013), §3.2.
-/

public section

open Filter IsUltrametricDist TauCeti Topology

namespace Units

section Topological

variable {B : Type*} [Semiring B] [TopologicalSpace B]

/-- The sum `∑ₙ ϖ⁻ⁿ b ^ qⁿ`, the value at `b` of the series `∑ X ^ qⁿ / ϖⁿ`. -/
noncomputable def ramifiedHondaLog (ϖ : Bˣ) (q : ℕ) (b : B) : B :=
  ∑' n : ℕ, ((ϖ⁻¹ ^ n : Bˣ) : B) * b ^ q ^ n

variable {ϖ : Bˣ} {q : ℕ} {b : B}

/-- The defining equation of `Units.ramifiedHondaLog`. -/
theorem ramifiedHondaLog_def (ϖ : Bˣ) (q : ℕ) (b : B) :
    ϖ.ramifiedHondaLog q b = ∑' n : ℕ, ((ϖ⁻¹ ^ n : Bˣ) : B) * b ^ q ^ n :=
  (rfl)

@[simp]
theorem ramifiedHondaLog_zero (hq : q ≠ 0) : ϖ.ramifiedHondaLog q 0 = 0 := by
  simp [ramifiedHondaLog_def, hq]

omit [TopologicalSpace B] in
/-- The terms of `ℓ(b)` after the first are `ϖ⁻¹` times the terms of `ℓ(b ^ q)`. -/
private theorem inv_pow_succ_mul_pow_pow_succ (n : ℕ) :
    ((ϖ⁻¹ ^ (n + 1) : Bˣ) : B) * b ^ q ^ (n + 1) =
      ((ϖ⁻¹ : Bˣ) : B) * (((ϖ⁻¹ ^ n : Bˣ) : B) * (b ^ q) ^ q ^ n) := by
  rw [pow_succ' ϖ⁻¹, Units.val_mul, mul_assoc, ← pow_mul, ← pow_succ']

/-- **The recursion for the logarithm**, `ℓ(b) = b + ϖ⁻¹ ℓ(b ^ q)`, if the series `ℓ(b ^ q)`
converges. In a complete normed ring this holds for `q > 1` and `‖b‖ < 1`
(`Units.ramifiedHondaLog_eq_add`). -/
theorem ramifiedHondaLog_eq_add_of_summable [T2Space B] [ContinuousAdd B]
    [SeparatelyContinuousMul B]
    (h : Summable fun n : ℕ ↦ ((ϖ⁻¹ ^ n : Bˣ) : B) * (b ^ q) ^ q ^ n) :
    ϖ.ramifiedHondaLog q b = b + ((ϖ⁻¹ : Bˣ) : B) * ϖ.ramifiedHondaLog q (b ^ q) := by
  -- Multiplication by `ϖ⁻¹` is continuous, although multiplication need not be jointly continuous.
  have hs := h.hasSum.map (AddMonoidHom.mulLeft ((ϖ⁻¹ : Bˣ) : B)) (continuous_const_mul _)
  simp only [Function.comp_def, AddMonoidHom.coe_mulLeft] at hs
  simp only [ramifiedHondaLog_def]
  rw [tsum_eq_zero_add' (by simpa only [inv_pow_succ_mul_pow_pow_succ] using hs.summable)]
  simp only [inv_pow_succ_mul_pow_pow_succ, hs.tsum_eq, pow_zero, Units.val_one, one_mul, pow_one]

/-- Continuous ring homomorphisms commute with the logarithm where its series converges, for example
for `q > 1` and `‖b‖ < 1` in a complete normed ring (`Units.summable_ramifiedHondaLog`). -/
theorem map_ramifiedHondaLog {C : Type*} [Semiring C] [TopologicalSpace C] [T2Space C]
    {φ : B →+* C} (hφ : Continuous φ)
    (h : Summable fun n : ℕ ↦ ((ϖ⁻¹ ^ n : Bˣ) : B) * b ^ q ^ n) :
    φ (ϖ.ramifiedHondaLog q b) = (Units.map (φ : B →* C) ϖ).ramifiedHondaLog q (φ b) := by
  rw [ramifiedHondaLog_def, ramifiedHondaLog_def, h.map_tsum φ hφ]
  simp [← map_inv]

end Topological

variable {B : Type*} [NormedRing B] {ϖ : Bˣ} {q : ℕ} {b : B}

/-- For `q > 1` the logarithm series `∑ₙ ϖ⁻ⁿ b ^ qⁿ` converges for `‖b‖ < 1`. -/
theorem summable_ramifiedHondaLog {B : Type*} [SeminormedRing B] [CompleteSpace B] (ϖ : Bˣ) {b : B}
    (hq : 1 < q) (hb : ‖b‖ < 1) :
    Summable fun n : ℕ ↦ ((ϖ⁻¹ ^ n : Bˣ) : B) * b ^ q ^ n := by
  refine .of_norm_bounded (g := fun n ↦ ‖((ϖ⁻¹ : Bˣ) : B)‖ ^ n * ‖b‖ ^ q ^ n)
    (Real.summable_pow_mul_pow_pow _ (by rwa [abs_norm]) hq) fun n ↦ ?_
  rcases n with _ | n
  · simp
  · rw [val_pow_eq_pow_val]
    exact (norm_mul_le _ _).trans <| mul_le_mul (norm_pow_le' _ n.succ_pos)
      (norm_pow_le' b (pow_pos (by omega) _)) (norm_nonneg _) (by positivity)

/-- **The recursion for the logarithm**: `ℓ(b) = b + ϖ⁻¹ ℓ(b ^ q)` for `q > 1` and `‖b‖ < 1`. -/
theorem ramifiedHondaLog_eq_add [CompleteSpace B] (hq : 1 < q) (hb : ‖b‖ < 1) :
    ϖ.ramifiedHondaLog q b = b + ((ϖ⁻¹ : Bˣ) : B) * ϖ.ramifiedHondaLog q (b ^ q) :=
  ramifiedHondaLog_eq_add_of_summable <| summable_ramifiedHondaLog ϖ hq <|
    (norm_pow_le' b (by omega)).trans_lt (pow_lt_one₀ (norm_nonneg b) hb (by omega))

section Seminormed

variable {B : Type*} [SeminormedRing B] {ϖ : Bˣ} {q : ℕ} {c : ℝ} {b : B}

/-- If left multiplication by `ϖ` multiplies all norms by at least `c`, with `c ≤ 1`, then the terms
of `ℓ(b)` have norm at most `c` for `‖b‖ ≤ c`. -/
private theorem norm_inv_pow_mul_pow_pow_le (hc : c ≤ 1) (hϖ : ∀ b : B, c * ‖b‖ ≤ ‖(ϖ : B) * b‖)
    (hq : 1 < q) (hb : ‖b‖ ≤ c) (n : ℕ) : ‖((ϖ⁻¹ ^ n : Bˣ) : B) * b ^ q ^ n‖ ≤ c := by
  have hbn : ‖b ^ q ^ n‖ ≤ c ^ q ^ n :=
    (norm_pow_le' b (pow_pos (by omega) n)).trans (pow_le_pow_left₀ (norm_nonneg b) hb _)
  rcases ((norm_nonneg b).trans hb).eq_or_lt with rfl | hc₀
  · rw [zero_pow (pow_ne_zero n (by omega))] at hbn
    exact (norm_mul_le _ _).trans (mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) hbn)
  calc ‖((ϖ⁻¹ ^ n : Bˣ) : B) * b ^ q ^ n‖
      ≤ c⁻¹ ^ n * ‖b ^ q ^ n‖ := NormedRing.norm_units_inv_pow_mul_le hc₀ hϖ n _
    _ ≤ c⁻¹ ^ n * c ^ (n + 1) := by
        gcongr
        exact hbn.trans (pow_le_pow_of_le_one hc₀.le hc (Nat.lt_pow_self hq))
    _ = c := by rw [pow_succ, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hc₀.ne', one_pow, one_mul]

/-- The logarithm maps the ball of radius `c` to itself, if left multiplication by `ϖ` multiplies
all norms by at least `c`, with `c ≤ 1`. -/
theorem norm_ramifiedHondaLog_le [IsUltrametricDist B] (hc : c ≤ 1)
    (hϖ : ∀ b : B, c * ‖b‖ ≤ ‖(ϖ : B) * b‖) (hq : 1 < q) (hb : ‖b‖ ≤ c) :
    ‖ϖ.ramifiedHondaLog q b‖ ≤ c := by
  rw [ramifiedHondaLog_def]
  exact norm_tsum_le_of_forall_le_of_nonneg ((norm_nonneg b).trans hb)
    (norm_inv_pow_mul_pow_pow_le hc hϖ hq hb)

/-- The logarithm is the identity to first order: `‖ℓ(b) - b‖ ≤ c⁻¹ ‖b‖²` for `‖b‖ ≤ c`, if left
multiplication by `ϖ` multiplies all norms by at least `c`, with `c < 1`. -/
theorem norm_ramifiedHondaLog_sub_le [IsUltrametricDist B] [CompleteSpace B] (hc : c < 1)
    (hϖ : ∀ b : B, c * ‖b‖ ≤ ‖(ϖ : B) * b‖) (hq : 1 < q) (hb : ‖b‖ ≤ c) :
    ‖ϖ.ramifiedHondaLog q b - b‖ ≤ c⁻¹ * ‖b‖ ^ 2 := by
  have hc₀ := (norm_nonneg b).trans hb
  have hb₁ := hb.trans hc.le
  -- The terms of `ℓ(b) - b` are `ϖ⁻¹` times those of `ℓ(b ^ q)`, and `‖b ^ q‖ ≤ ‖b‖²`.
  have hsq : ‖b‖ ^ 2 ≤ c := (pow_le_of_le_one (norm_nonneg b) hb₁ two_ne_zero).trans hb
  have hterm (n : ℕ) : ‖((ϖ⁻¹ ^ (n + 1) : Bˣ) : B) * b ^ q ^ (n + 1)‖ ≤ c⁻¹ * ‖b‖ ^ 2 := by
    have h := norm_inv_pow_mul_pow_pow_le (hsq.trans hc.le)
      (fun b ↦ (mul_le_mul_of_nonneg_right hsq (norm_nonneg b)).trans (hϖ b)) hq
      ((norm_pow_le' b (by omega)).trans (pow_le_pow_of_le_one (norm_nonneg b) hb₁ hq)) n
    rw [inv_pow_succ_mul_pow_pow_succ]
    rcases hc₀.eq_or_lt with rfl | hc₀
    · rw [hb.antisymm (norm_nonneg b), zero_pow two_ne_zero] at h ⊢
      rw [mul_zero]
      exact (norm_mul_le _ _).trans (mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) h)
    · have h' := NormedRing.norm_units_inv_pow_mul_le hc₀ hϖ 1
        (((ϖ⁻¹ ^ n : Bˣ) : B) * (b ^ q) ^ q ^ n)
      rw [pow_one, pow_one] at h'
      exact h'.trans (by gcongr)
  have hs := (hasSum_nat_add_iff' 1).2 (summable_ramifiedHondaLog ϖ hq (hb.trans_lt hc)).hasSum
  simp only [Finset.sum_range_one, pow_zero, Units.val_one, one_mul, pow_one,
    ← ramifiedHondaLog_def] at hs
  exact le_of_tendsto' hs.norm fun s ↦
    norm_sum_le_of_forall_le_of_nonneg (by positivity) fun n _ ↦ hterm n

/-- **The logarithm does not increase distances of at most `c`**, if left multiplication by `ϖ`
multiplies all norms by at least `c`, and the norm of `q` is at most `c`: commuting elements `a` and
`b` of the open unit ball with `‖a - b‖ ≤ c` satisfy `‖ℓ(a) - ℓ(b)‖ ≤ ‖a - b‖`. -/
theorem norm_ramifiedHondaLog_sub_ramifiedHondaLog_le [IsUltrametricDist B] [CompleteSpace B]
    (hϖ : ∀ b : B, c * ‖b‖ ≤ ‖(ϖ : B) * b‖) (hq : 1 < q) (hqc : ‖(q : B)‖ ≤ c)
    {a b : B} (hab : Commute a b) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (h : ‖a - b‖ ≤ c) :
    ‖ϖ.ramifiedHondaLog q a - ϖ.ramifiedHondaLog q b‖ ≤ ‖a - b‖ := by
  have hc₀ := (norm_nonneg _).trans h
  have hs := (summable_ramifiedHondaLog ϖ hq ha).hasSum.sub
    (summable_ramifiedHondaLog ϖ hq hb).hasSum
  simp only [← ramifiedHondaLog_def] at hs
  refine le_of_tendsto' hs.norm fun s ↦
    norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun n _ ↦ ?_
  have hn : ‖a ^ q ^ n - b ^ q ^ n‖ ≤ c ^ n * ‖a - b‖ :=
    (norm_pow_pow_sub_pow_pow_le hab ha.le hb.le q n).trans (by gcongr; exact max_le h hqc)
  rw [← mul_sub]
  rcases hc₀.eq_or_lt with rfl | hc
  · rw [h.antisymm (norm_nonneg _), mul_zero] at hn
    rw [h.antisymm (norm_nonneg _)]
    exact (norm_mul_le _ _).trans (mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) hn)
  refine (NormedRing.norm_units_inv_pow_mul_le hc hϖ n _).trans ?_
  rwa [inv_pow, inv_mul_le_iff₀ (pow_pos hc n)]

end Seminormed

/-- **The logarithm does not change the divisor of a small element**: `ℓ(b)` is a unit times `b` for
`‖b‖ < c`, if left multiplication by `ϖ` multiplies all norms by at least `c ≤ 1`. In a commutative
ring this means that `ℓ(b)` and `b` are associated. -/
theorem exists_units_mul_eq_ramifiedHondaLog [IsUltrametricDist B] [CompleteSpace B] {c : ℝ}
    (hc : c ≤ 1) (hϖ : ∀ b : B, c * ‖b‖ ≤ ‖(ϖ : B) * b‖) (hq : 1 < q) (hb : ‖b‖ < c) :
    ∃ v : Bˣ, v * b = ϖ.ramifiedHondaLog q b := by
  have hc₀ := (norm_nonneg b).trans_lt hb
  have hlt : c⁻¹ * ‖b‖ < 1 := (inv_mul_lt_one₀ hc₀).2 hb
  -- `ℓ(b) = (1 + w) b` for `w = ∑ₙ ϖ⁻⁽ⁿ⁺¹⁾ b ^ (qⁿ⁺¹ - 1)`.
  let w (n : ℕ) : B := ((ϖ⁻¹ ^ (n + 1) : Bˣ) : B) * b ^ (q ^ (n + 1) - 1)
  have hw (n : ℕ) : ‖w n‖ ≤ (c⁻¹ * ‖b‖) ^ (n + 1) := by
    have hn : n + 1 ≤ q ^ (n + 1) - 1 := Nat.le_sub_one_of_lt (Nat.lt_pow_self hq)
    refine (NormedRing.norm_units_inv_pow_mul_le hc₀ hϖ _ _).trans ?_
    rw [mul_pow]
    gcongr
    exact (norm_pow_le' b (by omega)).trans
      (pow_le_pow_of_le_one (norm_nonneg b) (hb.le.trans hc) hn)
  have hsum : Summable w := .of_norm_bounded ((summable_nat_add_iff 1).2
    (summable_geometric_of_lt_one (by positivity) hlt)) hw
  have hw₁ : ‖∑' n, w n‖ < 1 :=
    (norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun n ↦
      (hw n).trans (pow_le_of_le_one (by positivity) hlt.le n.succ_ne_zero)).trans_lt hlt
  have hunit : IsUnit (1 + ∑' n, w n) := by
    simpa using isUnit_one_sub_of_norm_lt_one (x := -∑' n, w n) (by rwa [norm_neg])
  refine ⟨hunit.unit, ?_⟩
  rw [hunit.unit_spec, ramifiedHondaLog_def,
    (summable_ramifiedHondaLog ϖ hq (hb.trans_le hc)).tsum_eq_zero_add, add_mul,
    ← hsum.tsum_mul_right]
  simp only [pow_zero, Units.val_one, one_mul, pow_one, w]
  congr 1
  exact tsum_congr fun n ↦ by rw [mul_assoc, pow_sub_one_mul (pow_ne_zero _ (by omega))]

end Units

namespace TauCeti

open FormalGroup Units

variable {B : Type*} [NormedRing B] {ϖ : Bˣ} {q : ℕ} {c : ℝ}
  {O : Type*} [CommRing O] [Algebra O B] {π : O}
  {S : Type*} [CommRing S] [Algebra O S] [UniformSpace S] [IsUniformAddGroup S]
  [CompleteSpace S] [T2Space S] [IsTopologicalRing S] [IsLinearTopology S S]
  {F G : FormalGroup O} {ι : S →ₐ[O] B}
  (hπ : algebraMap O B π = ϖ) (hι : ∀ s, ‖ι s‖ ≤ 1) (hq : 1 < q)

include hπ in
/-- If `g` satisfies the congruences of `TauCeti.HasRamifiedHondaLog`, then the partial sums of
`ℓ(κ(g))` and `ϖ ℓ(κ(X))` differ by a multiple of `ϖ⁻ᴺ κ(X) ^ q ^ (N + 1)`: this is the image under
`κ` of the congruence for `N`, multiplied by `ϖ⁻ᴺ`. -/
private theorem exists_sum_sub_mul_sum_eq {g : PowerSeries O} (hg : HasRamifiedHondaLog π q g)
    (κ : PowerSeries O →ₐ[O] B) (N : ℕ) :
    ∃ e : PowerSeries O, (∑ k ∈ Finset.range (N + 1), ((ϖ⁻¹ ^ k : Bˣ) : B) * κ g ^ q ^ k) -
        ϖ * ∑ k ∈ Finset.range (N + 2), ((ϖ⁻¹ ^ k : Bˣ) : B) * κ PowerSeries.X ^ q ^ k =
      ((ϖ⁻¹ ^ N : Bˣ) : B) * (κ PowerSeries.X ^ q ^ (N + 1) * κ e) := by
  obtain ⟨e, he⟩ := hasRamifiedHondaLog_iff.1 hg N
  refine ⟨e, ?_⟩
  replace he := congrArg κ he
  simp only [map_sub, map_add, map_sum, map_mul, map_pow, ← PowerSeries.algebraMap_eq,
    AlgHom.commutes, hπ] at he
  rw [← he, Units.inv_pow_mul_sum_sub_eq]

include hπ hq in
/-- **The logarithm of the value of a series with `ℓ(g(X)) = π ℓ(X)`.** Let `κ` be a homomorphism of
`O`-algebras from `O⟦X⟧` to the closed unit ball of `B`, with `‖κ(X)‖ < 1`, and let `q > 1`. Then
`ℓ(κ(g)) = ϖ ℓ(κ(X))`. No separate continuity hypothesis is needed: the two bounds imply that `κ` is
the evaluation at `κ(X)`. -/
theorem HasRamifiedHondaLog.ramifiedHondaLog_algHom_apply [CompleteSpace B] {g : PowerSeries O}
    (hg : HasRamifiedHondaLog π q g) {κ : PowerSeries O →ₐ[O] B} (hκ : ∀ p, ‖κ p‖ ≤ 1)
    (hX : ‖κ PowerSeries.X‖ < 1) :
    ϖ.ramifiedHondaLog q (κ g) = ϖ * ϖ.ramifiedHondaLog q (κ PowerSeries.X) := by
  have hgX : ‖κ g‖ < 1 := by
    obtain ⟨k, rfl⟩ := PowerSeries.X_dvd_iff.2 (hg.constantCoeff_eq_zero (by omega))
    rw [map_mul]
    exact (norm_mul_le_of_norm_le_one_right (hκ k) _).trans_lt hX
  have hs := (summable_ramifiedHondaLog ϖ hq hX).hasSum.tendsto_sum_nat
  have hs' := (summable_ramifiedHondaLog ϖ hq hgX).hasSum.tendsto_sum_nat
  rw [← ramifiedHondaLog_def] at hs hs'
  rw [← sub_eq_zero]
  -- The differences of the partial sums converge to the difference of the sums and to zero.
  refine tendsto_nhds_unique (((tendsto_add_atTop_iff_nat 1).2 hs').sub
    (((tendsto_add_atTop_iff_nat 2).2 hs).const_mul (ϖ : B))) ?_
  refine squeeze_zero_norm
    (a := fun N ↦ ‖((ϖ⁻¹ : Bˣ) : B)‖ ^ N * ‖κ PowerSeries.X‖ ^ q ^ N) (fun N ↦ ?_)
    (tendsto_pow_mul_pow_pow_atTop_nhds_zero _ (by rwa [abs_norm]) hq)
  obtain ⟨e, he⟩ := exists_sum_sub_mul_sum_eq hπ hg κ N
  -- The image `ϖ` of `π` is central.
  have hcomm (b : B) : Commute (((ϖ⁻¹ : Bˣ) : B) ^ N) b :=
    (Commute.units_inv_left (hπ ▸ Algebra.commutes π b)).pow_left N
  rw [he, val_pow_eq_pow_val, (hcomm _).eq, mul_comm (_ ^ N)]
  refine (norm_mul_pow_le _ _ N).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  refine (norm_mul_le_of_norm_le_one_right (hκ _) _).trans ?_
  refine (norm_pow_le' _ (pow_pos (by omega) _)).trans ?_
  exact pow_le_pow_of_le_one (norm_nonneg _) hX.le (Nat.pow_le_pow_right (by omega) (by omega))

include hπ hq hι in
/-- If the series of a homomorphism `f` of formal groups satisfies `ℓ(f(X)) = π ℓ(X)`, and `q > 1`,
then `ℓ(f(x)) = ϖ ℓ(x)` at every point `x` with `‖ι(x)‖ < 1`. -/
theorem HasRamifiedHondaLog.ramifiedHondaLog_toTopNilpotentPointHom [CompleteSpace B]
    (f : FormalGroupHom F G)
    (hf : HasRamifiedHondaLog π q f.toPowerSeries) (x : F.TopNilpotentPoint S)
    (hx : ‖ι x.val‖ < 1) :
    ϖ.ramifiedHondaLog q (ι (f.toTopNilpotentPointHom S x).val) =
      ϖ * ϖ.ramifiedHondaLog q (ι x.val) := by
  let _ : UniformSpace O := ⊥
  let _ : ContinuousSMul O S := DiscreteTopology.instContinuousSMul O S
  have h := hf.ramifiedHondaLog_algHom_apply hπ hq (κ := ι.comp (PowerSeries.aeval x.hasEval))
    (fun p ↦ by rw [AlgHom.comp_apply]; exact hι _) (by simpa using hx)
  simpa [FormalGroupHom.val_toTopNilpotentPointHom, PowerSeries.coe_aeval] using h

namespace FormalModule

variable [IsUltrametricDist B] [CompleteSpace B] (hc : c ∈ Set.Ioo 0 1)
  (hϖ : ∀ b : B, ‖(ϖ : B) * b‖ = c * ‖b‖) (ρ : FormalModule O F)

include hc hϖ hq hι in
/-- The logarithm of a sum of points agrees to second order with the sum of the logarithms. -/
private theorem norm_ramifiedHondaLog_add_sub_le {δ : ℝ} (hδ : δ ≤ c) {x y : F.TopNilpotentPoint S}
    (hx : ‖ι x.val‖ ≤ δ) (hy : ‖ι y.val‖ ≤ δ) :
    ‖ϖ.ramifiedHondaLog q (ι (x + y).val) -
      (ϖ.ramifiedHondaLog q (ι x.val) + ϖ.ramifiedHondaLog q (ι y.val))‖ ≤ c⁻¹ * δ ^ 2 := by
  have hc₀ := hc.1
  have hδ₀ : 0 ≤ δ := (norm_nonneg _).trans hx
  have hlog {b : B} (hb : ‖b‖ ≤ δ) : ‖ϖ.ramifiedHondaLog q b - b‖ ≤ c⁻¹ * δ ^ 2 :=
    (norm_ramifiedHondaLog_sub_le hc.2 (fun b ↦ (hϖ b).ge) hq (hb.trans hδ)).trans (by gcongr)
  obtain ⟨e, he⟩ := TopNilpotentPoint.exists_val_add_eq F x y
  have hxy : ‖ι x.val * ι y.val * ι e‖ ≤ δ ^ 2 :=
    (norm_mul_le_of_norm_le_one_right (hι e) _).trans <|
      (norm_mul_le _ _).trans <| by rw [pow_two]; gcongr
  have hsum : ‖ι (x + y).val‖ ≤ δ := by
    rw [he, map_add, map_add, map_mul, map_mul]
    exact (norm_add_le_max _ _).trans (max_le ((norm_add_le_max _ _).trans (max_le hx hy))
      (hxy.trans (pow_le_of_le_one hδ₀ (hδ.trans hc.2.le) two_ne_zero)))
  have hle : δ ^ 2 ≤ c⁻¹ * δ ^ 2 :=
    le_mul_of_one_le_left (sq_nonneg δ) ((one_le_inv₀ hc₀).2 hc.2.le)
  have hsplit : ϖ.ramifiedHondaLog q (ι (x + y).val) -
      (ϖ.ramifiedHondaLog q (ι x.val) + ϖ.ramifiedHondaLog q (ι y.val)) =
        (ϖ.ramifiedHondaLog q (ι (x + y).val) - ι (x + y).val) + ι x.val * ι y.val * ι e -
          ((ϖ.ramifiedHondaLog q (ι x.val) - ι x.val) +
            (ϖ.ramifiedHondaLog q (ι y.val) - ι y.val)) := by
    rw [he, map_add, map_add, map_mul, map_mul]
    abel
  rw [hsplit]
  exact (norm_sub_le_max _ _).trans <| max_le
    ((norm_add_le_max _ _).trans (max_le (hlog hsum) (hxy.trans hle)))
    ((norm_add_le_max _ _).trans (max_le (hlog hx) (hlog hy)))

include hc hϖ hq hι in
/-- The logarithm of `[a](x)` agrees to second order with `a ℓ(x)`. -/
private theorem norm_ramifiedHondaLog_smul_sub_le {δ : ℝ} (hδ : δ ≤ c) (a : O)
    {x : F.TopNilpotentPoint S} (hx : ‖ι x.val‖ ≤ δ) :
    ‖ϖ.ramifiedHondaLog q (ι ((ρ.act a).toTopNilpotentPointHom S x).val) -
      algebraMap O B a * ϖ.ramifiedHondaLog q (ι x.val)‖ ≤ c⁻¹ * δ ^ 2 := by
  have hc₀ := hc.1
  have hlog {b : B} (hb : ‖b‖ ≤ δ) : ‖ϖ.ramifiedHondaLog q b - b‖ ≤ c⁻¹ * δ ^ 2 :=
    (norm_ramifiedHondaLog_sub_le hc.2 (fun b ↦ (hϖ b).ge) hq (hb.trans hδ)).trans (by gcongr)
  have ha : ‖algebraMap O B a‖ ≤ 1 := ι.commutes a ▸ hι _
  obtain ⟨e, he⟩ := (ρ.act a).exists_val_toTopNilpotentPointHom_eq x
  rw [ρ.coeff_one_act, Algebra.algebraMap_self_apply] at he
  have hle : δ ^ 2 ≤ c⁻¹ * δ ^ 2 :=
    le_mul_of_one_le_left (sq_nonneg δ) ((one_le_inv₀ hc₀).2 hc.2.le)
  have hxe : ‖ι x.val ^ 2 * ι e‖ ≤ δ ^ 2 :=
    (norm_mul_le_of_norm_le_one_right (hι e) _).trans <|
      (norm_pow_le' _ two_pos).trans (by gcongr)
  have hsplit : ϖ.ramifiedHondaLog q (ι ((ρ.act a).toTopNilpotentPointHom S x).val) -
      algebraMap O B a * ϖ.ramifiedHondaLog q (ι x.val) =
        (ϖ.ramifiedHondaLog q (ι ((ρ.act a).toTopNilpotentPointHom S x).val) -
          ι ((ρ.act a).toTopNilpotentPointHom S x).val) + ι x.val ^ 2 * ι e -
          algebraMap O B a * (ϖ.ramifiedHondaLog q (ι x.val) - ι x.val) := by
    rw [he, map_add, map_mul, map_mul, map_pow, AlgHom.commutes, mul_sub]
    abel
  rw [hsplit]
  exact (norm_sub_le_max _ _).trans <| max_le ((norm_add_le_max _ _).trans (max_le
    (hlog (((ρ.act _).norm_map_val_toTopNilpotentPointHom_le hι x).trans hx)) (hxe.trans hle)))
    ((norm_mul_le_of_norm_le_one_left ha _).trans (hlog hx))

variable (hρ : HasRamifiedHondaLog π q (ρ.act π).toPowerSeries)
  (hB : ∀ s : S, IsTopologicallyNilpotent s → ‖ι s‖ < 1)

omit [IsUltrametricDist B] in
include hπ hι hq hρ hB in
/-- The logarithm carries the action of `πᵐ` on points to multiplication by `ϖᵐ`. -/
private theorem ramifiedHondaLog_pow_smul (x : F.TopNilpotentPoint S) (m : ℕ) :
    letI := ρ.isComm
    letI := ρ.topNilpotentPointModule S
    ϖ.ramifiedHondaLog q (ι (π ^ m • x).val) = (ϖ : B) ^ m * ϖ.ramifiedHondaLog q (ι x.val) := by
  let _ := ρ.isComm
  let _ := ρ.topNilpotentPointModule S
  rw [← smul_iterate_apply]
  refine apply_iterate_eq_pow_mul (φ := fun x : F.TopNilpotentPoint S ↦ π • x)
    (h := fun x ↦ ϖ.ramifiedHondaLog q (ι x.val)) (fun y ↦ ?_) m x
  simp only [smul_topNilpotentPoint]
  exact hρ.ramifiedHondaLog_toTopNilpotentPointHom hπ hι hq _ _ (hB _ y.hasEval)

omit [CompleteSpace B] in
include hc hϖ hπ hι hB in
/-- Some power of `π` moves a point into the ball of radius `c`, and further powers contract it. -/
private theorem exists_norm_map_val_uniformizer_pow_smul_le (x : F.TopNilpotentPoint S) :
    letI := ρ.isComm
    letI := ρ.topNilpotentPointModule S
    ∃ M : ℕ, ∀ N, M ≤ N → ∀ j, ‖ι (π ^ (N + j) • x).val‖ ≤ c ^ (j + 1) := by
  refine ρ.exists_norm_map_val_pow_smul_le hι hc.1 ?_ x (hB _ x.hasEval)
  have h₁ : ‖(1 : B)‖ ≤ 1 := map_one ι ▸ hι 1
  rw [Algebra.algebraMap_self_apply, AlgHom.commutes, hπ, ← mul_one (ϖ : B), hϖ]
  exact mul_le_of_le_one_right hc.1.le h₁

/-- **The logarithm on points.** Let `ρ` be a formal `O`-module with `ℓ([π](X)) = π ℓ(X)` for
`ℓ = ∑ X ^ qⁿ / πⁿ` and `q > 1`, and let `ι : S → B` be a homomorphism of `O`-algebras with values
in the closed unit ball and sending topologically nilpotent elements into the open unit ball. Here
`B` is complete and ultrametric, and `π` becomes a unit `ϖ` of `B` with `‖ϖ b‖ = c ‖b‖` for some
`0 < c < 1`. Then `x ↦ ∑ₙ ϖ⁻ⁿ ι(x) ^ qⁿ` is `O`-linear for the module structure of `ρ` on its
points in `S`. -/
noncomputable def ramifiedHondaLogPointHom :
    letI := ρ.isComm
    letI := ρ.topNilpotentPointModule S
    F.TopNilpotentPoint S →ₗ[O] B :=
  letI := ρ.isComm
  letI := ρ.topNilpotentPointModule S
  { toFun x := ϖ.ramifiedHondaLog q (ι x.val)
    map_add' x y := by
      obtain ⟨M, hM⟩ := ρ.exists_norm_map_val_uniformizer_pow_smul_le hπ hι hc hϖ hB x
      obtain ⟨M', hM'⟩ := ρ.exists_norm_map_val_uniformizer_pow_smul_le hπ hι hc hϖ hB y
      rw [← sub_eq_zero]
      refine NormedRing.eq_zero_of_norm_pow_mul_le_sq (C := c) hc (fun b ↦ (hϖ b).ge)
        (M := max M M') fun j ↦ ?_
      rw [mul_sub, mul_add, ← ρ.ramifiedHondaLog_pow_smul hπ hι hq hρ hB,
        ← ρ.ramifiedHondaLog_pow_smul hπ hι hq hρ hB, ← ρ.ramifiedHondaLog_pow_smul hπ hι hq hρ hB,
        smul_add]
      refine (norm_ramifiedHondaLog_add_sub_le hι hq hc hϖ
        (pow_le_of_le_one hc.1.le hc.2.le j.succ_ne_zero) (hM _ (le_max_left _ _) j)
        (hM' _ (le_max_right _ _) j)).trans_eq ?_
      rw [pow_succ' c j, mul_pow, pow_two c, mul_assoc, inv_mul_cancel_left₀ hc.1.ne']
    map_smul' a x := by
      obtain ⟨M, hM⟩ := ρ.exists_norm_map_val_uniformizer_pow_smul_le hπ hι hc hϖ hB x
      rw [← sub_eq_zero]
      refine NormedRing.eq_zero_of_norm_pow_mul_le_sq (C := c) hc (fun b ↦ (hϖ b).ge)
        (M := M) fun j ↦ ?_
      rw [mul_sub, ← ρ.ramifiedHondaLog_pow_smul hπ hι hq hρ hB, smul_comm, RingHom.id_apply,
        Algebra.smul_def, Algebra.left_comm, ← ρ.ramifiedHondaLog_pow_smul hπ hι hq hρ hB,
        smul_topNilpotentPoint _ a]
      refine (ρ.norm_ramifiedHondaLog_smul_sub_le hι hq hc hϖ
        (pow_le_of_le_one hc.1.le hc.2.le j.succ_ne_zero) a (hM _ le_rfl j)).trans_eq ?_
      rw [pow_succ' c j, mul_pow, pow_two c, mul_assoc, inv_mul_cancel_left₀ hc.1.ne'] }

@[simp]
theorem ramifiedHondaLogPointHom_apply (x : F.TopNilpotentPoint S) :
    ρ.ramifiedHondaLogPointHom hπ hι hq hc hϖ hρ hB x = ϖ.ramifiedHondaLog q (ι x.val) :=
  (rfl)

/-- If the coordinates of two points agree under `ι` modulo the ball of radius `c`, then so do their
logarithms. -/
theorem norm_ramifiedHondaLogPointHom_sub_le {x y : F.TopNilpotentPoint S}
    (hxy : ‖ι x.val - ι y.val‖ ≤ c) :
    ‖ρ.ramifiedHondaLogPointHom hπ hι hq hc hϖ hρ hB x -
      ρ.ramifiedHondaLogPointHom hπ hι hq hc hϖ hρ hB y‖ ≤ c := by
  let _ := ρ.isComm
  let _ := ρ.topNilpotentPointModule S
  rw [← map_sub, ramifiedHondaLogPointHom_apply]
  refine Units.norm_ramifiedHondaLog_le hc.2.le (fun b ↦ (hϖ b).ge) hq ?_
  rwa [FormalGroup.TopNilpotentPoint.norm_map_val_sub hι, map_sub]

end FormalModule

end TauCeti
