/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WittVector.Ramified.IntervalRing.Boundary

import Mathlib.Topology.MetricSpace.Ultra.Pi
import TauCeti.Algebra.Order.Archimedean.Basic
import TauCeti.Analysis.Matrix.Ultra.Mul
import TauCeti.Analysis.Normed.Group.TwistedDifference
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
(`TauCeti.RamifiedWittVector.exists_forall_boundaryFrobenius_add_boundaryRestrict_eq_norm_le`), so
that `y = ρ(U) φ(a) + ρ(U b)`. The vector `x = π ^ n a - U b` solves the equation up to
`π ^ (-n) ρ(U) φ(U b) + π ^ n ρ(a)`. For a suitable splitting, the norm of this error is at most
`K ^ 3 θ ^ n ‖y‖`, where `θ < 1` and `K` is a bound for the entries of `U` and `ρ(U)⁻¹`. So for
large `n`, successive approximation gives a solution. This last step is the case of one component of
`AddMonoidHom.exists_forall_apply_eq_norm_le_of_cyclic`.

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

open scoped Matrix.Norms.Elementwise in
/-- **Splitting a vector for the Frobenius `ρ(U) φ`.** If functions on the circle can be split with
error `ε` at the scale `w`, then a vector `y` is `ρ(U) φ(a) + ρ(b)` for vectors `a` and `b` that
satisfy the same bounds up to a factor `K`, which depends only on `U`. -/
private theorem exists_forall_mulVec_boundaryFrobenius_add_eq_norm_le_mul [DecidableEq κ]
    {U : Matrix κ κ B₁} (hU : IsUnit (U.map ρ)) :
    ∃ K : NNReal, ∀ C ε w : NNReal,
      (∀ y : B₀, ∃ a b : B₁, φ a + ρ b = y ∧ ‖ρ a‖ ≤ ε * w⁻¹ * ‖y‖ ∧
        ‖φ b‖ ≤ ε * w * ‖y‖ ∧ ‖a‖ ≤ C * ‖y‖ ∧ ‖b‖ ≤ C * ‖y‖) →
      ∀ y : κ → B₀, ∃ a b : κ → B₁, U.map ρ *ᵥ (φ ∘ a) + ρ ∘ b = y ∧
        ‖ρ ∘ a‖ ≤ K * ε * w⁻¹ * ‖y‖ ∧ ‖U.map ρ *ᵥ (φ ∘ b)‖ ≤ K * ε * w * ‖y‖ ∧
          ‖a‖ ≤ K * C * ‖y‖ ∧ ‖b‖ ≤ K * C * ‖y‖ := by
  obtain ⟨G, hUG⟩ := hU.exists_right_inv
  obtain ⟨K, hK, hU, hG⟩ : ∃ K : NNReal, 1 ≤ K ∧ ‖U‖ ≤ K ∧ ‖G‖ ≤ K :=
    ⟨max 1 (max ‖U‖₊ ‖G‖₊), by simp⟩
  have hmul {g : B₁ → B₀} (hg : ∀ x, ‖g x‖ ≤ ‖x‖) (v : κ → B₀) : ‖U.map g *ᵥ v‖ ≤ K * ‖v‖ :=
    Matrix.norm_mulVec_le_of_norm_le K.coe_nonneg
      (fun i j ↦ (hg _).trans (U.norm_apply_le_norm.trans hU)) v
  refine ⟨K ^ 3, fun C ε w h y ↦ ?_⟩
  -- Split the entries of the vector `z = ρ(U)⁻¹ y`.
  set z := G *ᵥ y with hz
  have hzy : ‖z‖ ≤ K * ‖y‖ :=
    Matrix.norm_mulVec_le_of_norm_le K.coe_nonneg (fun i j ↦ G.norm_apply_le_norm.trans hG) y
  choose a b hab ha hb ha' hb' using fun i ↦ h (z i)
  -- The bound for `z` contributes one factor `K`, and each matrix at most one more.
  have hpi {E : Type _} [NormedAddCommGroup E] {g : κ → E} {D : ℝ} (hD : 0 ≤ D)
      (hg : ∀ i, ‖g i‖ ≤ D * ‖z i‖) : ‖g‖ ≤ D * (K * ‖y‖) :=
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ (hg i).trans <| by
      gcongr; exact (norm_le_pi_norm z i).trans hzy
  have hpow {j : ℕ} (hj : j ≤ 2) {D : ℝ} (hD : 0 ≤ D) :
      K ^ j * (D * (K * ‖y‖)) ≤ K ^ 3 * D * ‖y‖ := by
    calc _ ≤ (K : ℝ) ^ 2 * (D * (K * ‖y‖)) := by gcongr
      _ = _ := by ring
  have hmap (g : B₁ →ₐ[O] B₀) : g ∘ (U *ᵥ b) = U.map g *ᵥ (g ∘ b) :=
    funext (RingHom.map_mulVec (g : B₁ →+* B₀) U b)
  push_cast
  refine ⟨a, U *ᵥ b, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hmap, ← Matrix.mulVec_add, show φ ∘ a + ρ ∘ b = z from funext hab, hz,
      Matrix.mulVec_mulVec, hUG, Matrix.one_mulVec]
  · rw [mul_assoc (_ ^ 3), ← NNReal.coe_inv]
    refine (hpi (by positivity) ha).trans ?_
    simpa only [pow_zero, one_mul] using hpow (j := 0) (by simp) (by positivity)
  · rw [hmap, mul_assoc (_ ^ 3)]
    refine .trans ?_ (hpow (j := 2) le_rfl (by positivity))
    rw [pow_two, mul_assoc]
    refine (hmul norm_boundaryRestrict_le _).trans ?_
    gcongr
    refine (hmul norm_boundaryFrobenius_le _).trans ?_
    gcongr
    exact hpi (by positivity) hb
  · refine (hpi C.coe_nonneg ha').trans ?_
    simpa only [pow_zero, one_mul] using hpow (j := 0) (by simp) C.coe_nonneg
  · refine (Matrix.elementwise_norm_mulVec_le_of_isUltrametricDist _ _).trans
      (.trans ?_ (hpow (j := 1) (by simp) C.coe_nonneg))
    rw [pow_one]
    gcongr
    exact hpi C.coe_nonneg hb'

/-- For large `n`, every vector `y` splits as `ρ(U) φ(a) + ρ(b)`, where `ρ a` and `ρ(U) φ(b)` are
smaller than `‖y‖` by a factor `η < 1` on the scales `w⁻¹` and `w`, for `w = c ^ n`. -/
private theorem exists_forall_mulVec_boundaryFrobenius_add_eq_norm_le [DecidableEq κ]
    {U : Matrix κ κ B₁} (hU : IsUnit (U.map ρ)) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ η D w : NNReal, η < 1 ∧ (w : ℝ) = c ^ n ∧
      ∀ y : κ → B₀, ∃ a b : κ → B₁, U.map ρ *ᵥ (φ ∘ a) + ρ ∘ b = y ∧
        ‖ρ ∘ a‖ ≤ η * w⁻¹ * ‖y‖ ∧ ‖U.map ρ *ᵥ (φ ∘ b)‖ ≤ η * w * ‖y‖ ∧
          ‖a‖ ≤ D * ‖y‖ ∧ ‖b‖ ≤ D * ‖y‖ := by
  obtain ⟨θ, hθ0, hθ, h⟩ :=
    exists_forall_boundaryFrobenius_add_boundaryRestrict_eq_norm_le hpow hπ hc hr hc.1 hc.2
  obtain ⟨K, hK⟩ := exists_forall_mulVec_boundaryFrobenius_add_eq_norm_le_mul hU
  obtain ⟨N, hN⟩ := exists_mul_pow_lt (K : ℝ) hθ one_pos
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨C, hC, h⟩ := h n
  have hθn : K * θ ^ n < 1 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hθ0.le hθ.le hn) K.coe_nonneg).trans_lt hN
  lift θ to NNReal using hθ0.le
  lift C to NNReal using hC
  obtain ⟨w, hw⟩ : ∃ w : NNReal, (w : ℝ) = c ^ n := CanLift.prf _ (pow_nonneg hc.1.le n)
  refine ⟨K * θ ^ n, K * C, w, by exact_mod_cast hθn, hw, fun y ↦ ?_⟩
  push_cast
  refine mod_cast hK C (θ ^ n) w (fun y ↦ ?_) y
  obtain ⟨a, b, hab, ha, hb, h⟩ := h y
  refine ⟨a, b, hab, ?_, ?_, h⟩
  · rwa [mul_right_comm, NNReal.coe_inv, hw, ← div_eq_mul_inv, NNReal.coe_pow,
      le_div_iff₀' (pow_pos hc.1 n)]
  · rwa [NNReal.coe_pow, hw, ← mul_pow]

/-- **The Frobenius equation on the fundamental annulus after a positive twist.** Let `U` be a
matrix over the ring of functions on the fundamental annulus, such that its restriction `ρ(U)` to
the boundary circle is invertible, for instance an invertible matrix. For all sufficiently large
`n`, every vector `y` over the boundary circle is `π ^ (-n) ρ(U) φ(x) - ρ(x)` for a vector `x` over
the fundamental annulus, whose norm is at most a fixed multiple of the norm of `y`. -/
theorem exists_forall_mulVec_boundaryFrobenius_sub_eq_norm_le [DecidableEq κ] {U : Matrix κ κ B₁}
    (hU : IsUnit (U.map ρ)) :
    ∃ N : ℕ, ∀ n : ℤ, N ≤ n → ∃ C : ℝ, ∀ y : κ → B₀, ∃ x : κ → B₁,
      u₀ ^ (-n) • U.map ρ *ᵥ (φ ∘ x) - ρ ∘ x = y ∧ ‖x‖ ≤ C * ‖y‖ := by
  obtain ⟨N, hN⟩ := exists_forall_mulVec_boundaryFrobenius_add_eq_norm_le hU
  refine ⟨N, fun n hn ↦ ?_⟩
  lift n to ℕ using N.cast_nonneg.trans hn
  obtain ⟨η, D, w, hη, hw, h⟩ := hN n (by exact_mod_cast hn)
  -- The equation is a system of twisted differences with one component.
  let Φ : (κ → B₁) →+ (κ → B₀) :=
    (U.map ρ).mulVecLin.toAddMonoidHom.comp ((φ : B₁ →+ B₀).compLeft κ)
  let P : (κ → B₁) →+ (κ → B₀) := (ρ : B₁ →+ B₀).compLeft κ
  let ν : (κ → B₀) →+ (κ → B₀) := DistribSMul.toAddMonoidHom _ (u₀ ^ (-n : ℤ))
  let T : (Fin 1 → κ → B₁) →+ (Fin 1 → κ → B₀) :=
    (Pi.constAddMonoidHom (Fin 1) _).comp ((ν.comp Φ - P).comp (Pi.evalAddMonoidHom _ 0))
  have hΦ (x : κ → B₁) : Φ x = U.map ρ *ᵥ (φ ∘ x) := rfl
  have hP (x : κ → B₁) : P x = ρ ∘ x := rfl
  have hν (y : κ → B₀) : ν y = u₀ ^ (-n : ℤ) • y := rfl
  have hT0 (x : Fin 1 → κ → B₁) : T x 0 = ν (Φ (x (Fin.last 0))) - P (x 0) := rfl
  have hT : Continuous T := by
    refine continuous_pi fun i ↦ ?_
    simp only [Fin.fin_one_eq_zero i, hT0, hΦ, hP, hν]
    fun_prop
  have hu (g : B₁ →ₐ[O] B₀) (x : κ → B₁) : g ∘ (u₁ ^ (n : ℤ) • x) = u₀ ^ (n : ℤ) • g ∘ x := by
    ext i
    simp only [Function.comp_apply, Pi.smul_apply, Units.smul_def, smul_eq_mul, map_mul,
      map_intervalRingUniformizer_zpow]
  obtain ⟨C, hC⟩ := AddMonoidHom.exists_forall_apply_eq_norm_le_of_cyclic
    (μ := (u₁ ^ (n : ℤ) • ·)) (w := w) (D := D) (K := w) hT hT0 (fun _ i ↦ i.elim0) hη
    (fun x ↦ by rw [hν, hΦ, hΦ, hu, Matrix.mulVec_smul, zpow_neg, inv_smul_smul])
    (fun y ↦ by simp [hν, hw]) (fun x ↦ by rw [hP, hu]; simp [hP, hw])
    (fun x ↦ by simp [hw]) fun y ↦ by
      obtain ⟨a, b, hab, h⟩ := h y
      refine ⟨a, b, ?_, h⟩
      rw [sub_sub, hΦ, hP, hab, sub_self, norm_zero]
      positivity
  refine ⟨C, fun y ↦ ?_⟩
  obtain ⟨x, hx, hxy⟩ := hC fun _ ↦ y
  exact ⟨x 0, congrFun hx 0, (norm_le_pi_norm x 0).trans (by simpa using hxy)⟩

end TauCeti.RamifiedWittVector
