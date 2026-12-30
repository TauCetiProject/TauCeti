/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WittVector.Ramified.IntervalRing.Boundary

import Mathlib.Topology.MetricSpace.Ultra.Pi
import TauCeti.Analysis.Matrix.Ultra.Mul
import TauCeti.Analysis.Normed.Operator.Banach
import TauCeti.Topology.MetricSpace.Ultra.Completion

/-!
# The Frobenius equation on the fundamental annulus after a positive twist

Let `B_[r,s]` be the interval ring of an `O`-algebra `A` with `π = 0` and a power-multiplicative
ring seminorm `f` (`TauCeti.RamifiedWittVector.IntervalRing`), that is, the ring of functions on the
relative period annulus with exponents in `[r, s]`. The closed annulus with exponents in `[r, q r]`
is a fundamental domain for the Frobenius, where `q` is the cardinality of the residue field of `O`.
Let `ρ, φ : B_[r,q r] → B_[r,r]` be the restriction to the inner boundary circle and the Frobenius
on the outer one (`TauCeti.RamifiedWittVector.boundaryRestrict`,
`TauCeti.RamifiedWittVector.boundaryFrobenius`).

Let `U` be a matrix over `B_[r,q r]` such that `ρ(U)` is invertible. It defines a Frobenius
`F x = ρ(U) φ(x)` on vectors, and the twist by `n` replaces `F` by `π ^ (-n) F`. This file shows
that for all sufficiently large `n`, depending on `U`, the map `x ↦ π ^ (-n) ρ(U) φ(x) - ρ(x)` from
vectors over `B_[r,q r]` to vectors over `B_[r,r]` is surjective, with preimages of norm at most a
multiple of the norm.

For the proof, let `y` be a vector over `B_[r,r]` and split `ρ(U)⁻¹ y = φ a + ρ b`
(`TauCeti.RamifiedWittVector.exists_forall_boundaryFrobenius_add_boundaryRestrict_eq_norm_le`). The
vector `x = π ^ n a - U b` solves the equation up to `π ^ (-n) ρ(U) φ(U) φ(b) + π ^ n ρ(a)`. For a
suitable splitting, the norm of this error is at most `K ^ 3 θ ^ n ‖y‖`, where `θ < 1` and `K` is a
bound for the entries of `U` and `ρ(U)⁻¹`. So for large `n`, successive approximation gives a
solution.

## Main results

* `TauCeti.RamifiedWittVector.exists_forall_mulVec_boundaryFrobenius_sub_eq_norm_le`: the
  surjectivity for large `n`, with a bound for the preimages.

## References

* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  Proposition 6.2.2, for the vanishing of the first cohomology after a positive twist.
* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021), Theorem II.2.6, for the corresponding statement on the relative curve.
-/

public section

namespace TauCeti.RamifiedWittVector

open IsLocalRing
open scoped Matrix

variable {O : Type*} [CommRing O] [IsLocalRing O] {π : O} {A : Type*}
  [Finite (ResidueField O)] [Fact (maximalIdeal O = Ideal.span {π})]
  [Fact (π ∈ nonZeroDivisors O)] [CommRing A] [Algebra O A]
  {F : Type*} [FunLike F A ℝ] [RingSeminormClass F A ℝ] {f : F} {c r : ℝ}
  {hpow : IsPowMul f} {hπ : algebraMap O A π = 0} {hc : c ∈ Set.Ioo 0 1} {hr : 0 < r}

local notation "q" => Nat.card (ResidueField O)

/-- The functions on the circle with exponent `r`. -/
local notation "B₀" => IntervalRing hpow hπ hc hr hr

/-- The functions on the fundamental annulus with exponents in `[r, q r]`. -/
local notation "B₁" => IntervalRing hpow hπ hc hr
  (mul_pos (Iff.mpr Nat.cast_pos Nat.card_pos) hr : 0 < (q : ℝ) * r)

/-- The restriction to the inner boundary circle. -/
local notation "ρ" => boundaryRestrict hpow hπ hc hr

/-- The Frobenius from the outer to the inner boundary circle. -/
local notation "φ" => boundaryFrobenius hpow hπ hc hr

/-- The uniformizer `π` on the boundary circle. -/
local notation "u₀" => intervalRingUniformizer hpow hπ hc hr hr

/-- The uniformizer `π` on the fundamental annulus. -/
local notation "u₁" => intervalRingUniformizer hpow hπ hc hr
  (mul_pos (Iff.mpr Nat.cast_pos Nat.card_pos) hr : 0 < (q : ℝ) * r)

variable {κ : Type*} [Fintype κ]

/-- The value of the twisted difference at the approximate solution `π ^ n a - U b`. -/
private theorem zpow_smul_mulVec_sub_eq (U : Matrix κ κ B₁) (n : ℤ) (a b : κ → B₁) :
    u₀ ^ (-n) • U.map ρ *ᵥ (φ ∘ (u₁ ^ n • a - U *ᵥ b)) - ρ ∘ (u₁ ^ n • a - U *ᵥ b) =
      U.map ρ *ᵥ (φ ∘ a + ρ ∘ b) -
        (u₀ ^ (-n) • U.map ρ *ᵥ (U.map φ *ᵥ (φ ∘ b)) + u₀ ^ n • (ρ ∘ a)) := by
  have h (g : B₁ →ₐ[O] B₀) :
      g ∘ (u₁ ^ n • a - U *ᵥ b) = u₀ ^ n • g ∘ a - U.map g *ᵥ (g ∘ b) := by
    ext i
    simp only [Function.comp_apply, Pi.sub_apply, Pi.smul_apply, Units.smul_def, smul_eq_mul,
      map_sub, map_mul, map_intervalRingUniformizer_zpow]
    exact congrArg _ (RingHom.map_mulVec (g : B₁ →+* B₀) U b i)
  rw [h, h, Matrix.mulVec_sub, Matrix.mulVec_smul, smul_sub, smul_smul, ← zpow_add,
    neg_add_cancel, zpow_zero, one_smul, Matrix.mulVec_add]
  abel

open scoped Matrix.Norms.Elementwise in
/-- **Approximate solutions.** If functions on the circle can be split with error `ε` at the scale
`c ^ n`, then the twisted equation for `U` has approximate solutions with relative error
`K ^ 3 * ε`, for a bound `K ≥ 1` of the entries of `U` and of the inverse `G` of `ρ(U)`. -/
private theorem exists_norm_sub_le [DecidableEq κ] {U : Matrix κ κ B₁} {G : Matrix κ κ B₀}
    (hUG : U.map ρ * G = 1) {K : ℝ} (hK : 1 ≤ K) (hU : ‖U‖ ≤ K) (hG : ‖G‖ ≤ K) (n : ℕ)
    {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (h : ∀ y : B₀, ∃ a b : B₁, φ a + ρ b = y ∧ c ^ n * ‖ρ a‖ ≤ ε * ‖y‖ ∧
      ‖φ b‖ ≤ ε * c ^ n * ‖y‖ ∧ ‖a‖ ≤ C * ‖y‖ ∧ ‖b‖ ≤ C * ‖y‖) (y : κ → B₀) :
    ∃ x : κ → B₁, ‖u₀ ^ (-n : ℤ) • U.map ρ *ᵥ (φ ∘ x) - ρ ∘ x - y‖ ≤ K * K * K * ε * ‖y‖ ∧
      ‖x‖ ≤ K * (C * (K * ‖y‖)) := by
  have hc0 := hc.1
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hmul {g : B₁ → B₀} (hg : ∀ x, ‖g x‖ ≤ ‖x‖) {V : Matrix κ κ B₁} (hV : ‖V‖ ≤ K)
      (v : κ → B₀) : ‖V.map g *ᵥ v‖ ≤ K * ‖v‖ :=
    Matrix.norm_mulVec_le_of_norm_le hK0
      (fun i j ↦ (hg _).trans (V.norm_apply_le_norm.trans hV)) v
  -- Split the vector `z = ρ(U)⁻¹ y`.
  set z := G *ᵥ y with hz
  have hzy : ‖z‖ ≤ K * ‖y‖ :=
    Matrix.norm_mulVec_le_of_norm_le hK0 (fun i j ↦ G.norm_apply_le_norm.trans hG) y
  have hUz : U.map ρ *ᵥ z = y := by rw [hz, Matrix.mulVec_mulVec, hUG, Matrix.one_mulVec]
  choose a b hab ha hb ha' hb' using fun i ↦ h (z i)
  have hpi {E : Type _} [NormedAddCommGroup E] {g : κ → E} {D : ℝ} (hD : 0 ≤ D)
      (hg : ∀ i, ‖g i‖ ≤ D * ‖z i‖) : ‖g‖ ≤ D * (K * ‖y‖) :=
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ (hg i).trans <| by
      gcongr; exact (norm_le_pi_norm z i).trans hzy
  refine ⟨u₁ ^ (n : ℤ) • a - U *ᵥ b, ?_, ?_⟩
  · -- The error consists of the contributions of `φ b` and `ρ a`.
    rw [zpow_smul_mulVec_sub_eq, show φ ∘ a + ρ ∘ b = z from funext hab, hUz, sub_sub_cancel_left,
      norm_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_intervalRingUniformizer_zpow_smul]
      calc _ ≤ c ^ (-n : ℤ) * (K * (K * (ε * c ^ n * (K * ‖y‖)))) := by
            gcongr
            refine (hmul norm_boundaryRestrict_le hU _).trans ?_
            gcongr
            refine (hmul norm_boundaryFrobenius_le hU _).trans ?_
            gcongr
            exact hpi (by positivity) hb
        _ = K * K * K * ε * ‖y‖ := by rw [zpow_neg, zpow_natCast]; field_simp
    · refine (hpi hε fun i ↦ ?_).trans ?_
      · rw [Pi.smul_apply, Units.smul_def, smul_eq_mul, norm_intervalRingUniformizer_zpow_mul,
          zpow_natCast]
        exact ha i
      · calc _ = 1 * 1 * K * ε * ‖y‖ := by ring
          _ ≤ _ := by gcongr
  · rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ((norm_neg _).trans_le ?_))
    · rw [norm_intervalRingUniformizer_zpow_smul, zpow_natCast]
      exact mul_le_mul ((pow_le_one₀ hc0.le hc.2.le).trans hK) (hpi hC ha') (norm_nonneg _) hK0
    · refine (Matrix.elementwise_norm_mulVec_le_of_isUltrametricDist _ _).trans ?_
      gcongr
      exact hpi hC hb'

open scoped Matrix.Norms.Elementwise in
/-- **The Frobenius equation on the fundamental annulus after a positive twist.** Let `U` be a
matrix over the ring of functions on the fundamental annulus, such that its restriction `ρ(U)` to
the boundary circle is invertible, for instance an invertible matrix. For all sufficiently large
`n`, every vector `y` over the boundary circle is `π ^ (-n) ρ(U) φ(x) - ρ(x)` for a vector `x` over
the fundamental annulus, whose norm is at most a fixed multiple of the norm of `y`. -/
theorem exists_forall_mulVec_boundaryFrobenius_sub_eq_norm_le [DecidableEq κ] {U : Matrix κ κ B₁}
    (hU : IsUnit (U.map ρ)) :
    ∃ N : ℕ, ∀ n : ℤ, N ≤ n → ∃ C : ℝ, ∀ y : κ → B₀, ∃ x : κ → B₁,
      u₀ ^ (-n) • U.map ρ *ᵥ (φ ∘ x) - ρ ∘ x = y ∧ ‖x‖ ≤ C * ‖y‖ := by
  obtain ⟨θ, hθ0, hθ, h⟩ :=
    exists_forall_boundaryFrobenius_add_boundaryRestrict_eq_norm_le hpow hπ hc hr hc.1 hc.2
  obtain ⟨G, hG⟩ := hU.exists_right_inv
  obtain ⟨K, hK, hUK, hGK⟩ : ∃ K : ℝ, 1 ≤ K ∧ ‖U‖ ≤ K ∧ ‖G‖ ≤ K :=
    ⟨max 1 (max ‖U‖ ‖G‖), by simp⟩
  have : 0 < K := one_pos.trans_le hK
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show 0 < (2 * (K * K * K))⁻¹ by positivity) hθ
  refine ⟨N, fun n hn ↦ ?_⟩
  lift n to ℕ using N.cast_nonneg.trans hn
  obtain ⟨C, hC, h⟩ := h n
  -- The left-hand side is additive and continuous in `x`, so approximate solutions suffice.
  let T (x : κ → B₁) : κ → B₀ := u₀ ^ (-n : ℤ) • U.map ρ *ᵥ (φ ∘ x) - ρ ∘ x
  have hT : Continuous T := by fun_prop
  have hadd (x y : κ → B₁) : T (x + y) = T x + T y := by
    simp only [T, map_comp_add, Matrix.mulVec_add, smul_add, add_sub_add_comm]
  refine ⟨_, (ContinuousLinearMap.mk (AddMonoidHom.mk' T hadd).toIntLinearMap
    hT).exists_preimage_norm_le_of_approx (C := K * (C * K)) one_half_lt_one fun y ↦ ?_⟩
  obtain ⟨x, hx, hxy⟩ := exists_norm_sub_le hG hK hUK hGK n hC (pow_nonneg hθ0.le n)
    (by simpa only [mul_pow] using h) y
  refine ⟨x, (dist_eq_norm _ _).trans_le (hx.trans ?_), hxy.trans_eq (by ring)⟩
  gcongr
  have : θ ^ n ≤ (2 * (K * K * K))⁻¹ :=
    (pow_le_pow_of_le_one hθ0.le hθ.le (by exact_mod_cast hn)).trans hN.le
  calc K * K * K * θ ^ n ≤ K * K * K * (2 * (K * K * K))⁻¹ := by gcongr
    _ = 1 / 2 := by field_simp

end TauCeti.RamifiedWittVector
