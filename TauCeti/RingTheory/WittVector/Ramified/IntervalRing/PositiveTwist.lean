/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Normed
public import TauCeti.RingTheory.WittVector.Ramified.IntervalRing.Boundary

import Mathlib.Topology.MetricSpace.Ultra.Pi
import TauCeti.Algebra.Order.Archimedean.Basic
import TauCeti.Analysis.Matrix.Ultra.Mul
import TauCeti.Analysis.Normed.Group.Ultra
import TauCeti.Analysis.Normed.Operator.Banach
import TauCeti.LinearAlgebra.Matrix.MulVec.Solution
import TauCeti.Topology.Algebra.Module.Matrix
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

Let `U` be a matrix over `B_[r,q r]` such that `ρ(U)` is invertible. It defines the boundary
operator `x ↦ ρ(U) φ(x)` from vectors over `B_[r,q r]` to vectors over `B_[r,r]`, and the twist by
`n` multiplies this operator by `π ^ (-n)`. This file shows that for all sufficiently large `n`,
depending on `U`, the map `x ↦ π ^ (-n) ρ(U) φ(x) - ρ(x)` is surjective, with preimages of norm at
most a multiple of the norm. The multiple does not depend on `n`.

For the proof, let `y` be a vector over `B_[r,r]` and split `ρ(U)⁻¹ y = φ a + ρ b`
(`TauCeti.RamifiedWittVector.exists_forall_boundaryFrobenius_add_boundaryRestrict_eq_norm_le`), so
that `y = ρ(U) φ(a) + ρ(U b)`. The vector `x = π ^ n a - U b` solves the equation up to
`π ^ (-n) ρ(U) φ(U b) + π ^ n ρ(a)`. For a suitable splitting, the norm of this error is at most
`K ^ 3 θ ^ n ‖y‖`, where `θ < 1` and `K` is a bound for the entries of `U` and `ρ(U)⁻¹`, and the
norm of `x` is at most `K ^ 3 ‖y‖`. So for large `n`, successive approximation
(`ContinuousLinearMap.exists_preimage_norm_le_of_approx`) gives a solution.

## Main results

* `TauCeti.RamifiedWittVector.exists_forall_mulVec_boundaryFrobenius_sub_eq_norm_le`: the
  surjectivity for large `n`, with a bound for the preimages that is uniform in `n`;
  `TauCeti.RamifiedWittVector.exists_forall_mul_map_boundaryFrobenius_sub_eq_norm_le`: the same for
  matrices instead of vectors.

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
/-- **Splitting a vector for the Frobenius `ρ(U) φ`.** If every function on the circle is a sum
`φ a + ρ b` with bounds for `ρ a`, `φ b`, `a` and `b`, then every vector is `ρ(U) φ(a) + ρ(b)` for
vectors `a` and `b` that satisfy the same bounds up to a factor `K`, which depends only on `U`. -/
private theorem exists_forall_mulVec_boundaryFrobenius_add_eq_norm_le_mul [DecidableEq κ]
    {U : Matrix κ κ B₁} (hU : IsUnit (U.map ρ)) :
    ∃ K : NNReal, ∀ C₁ C₂ C₃ C₄ : NNReal,
      (∀ y : B₀, ∃ a b : B₁, φ a + ρ b = y ∧ ‖ρ a‖ ≤ C₁ * ‖y‖ ∧ ‖φ b‖ ≤ C₂ * ‖y‖ ∧
        ‖a‖ ≤ C₃ * ‖y‖ ∧ ‖b‖ ≤ C₄ * ‖y‖) →
      ∀ y : κ → B₀, ∃ a b : κ → B₁, U.map ρ *ᵥ (φ ∘ a) + ρ ∘ b = y ∧
        ‖ρ ∘ a‖ ≤ K * C₁ * ‖y‖ ∧ ‖U.map ρ *ᵥ (φ ∘ b)‖ ≤ K * C₂ * ‖y‖ ∧
          ‖a‖ ≤ K * C₃ * ‖y‖ ∧ ‖b‖ ≤ K * C₄ * ‖y‖ := by
  obtain ⟨G, hUG⟩ := hU.exists_right_inv
  obtain ⟨K, hK, hU, hG⟩ : ∃ K : NNReal, 1 ≤ K ∧ ‖U‖ ≤ K ∧ ‖G‖ ≤ K :=
    ⟨max 1 (max ‖U‖₊ ‖G‖₊), by simp⟩
  have hmul {g : B₁ → B₀} (hg : ∀ x, ‖g x‖ ≤ ‖x‖) (v : κ → B₀) : ‖U.map g *ᵥ v‖ ≤ K * ‖v‖ :=
    Matrix.norm_mulVec_le_of_norm_le K.coe_nonneg
      (fun i j ↦ (hg _).trans (U.norm_apply_le_norm.trans hU)) v
  refine ⟨K ^ 3, fun C₁ C₂ C₃ C₄ h y ↦ ?_⟩
  -- Split the entries of the vector `z = ρ(U)⁻¹ y`.
  set z := G *ᵥ y with hz
  have hzy : ‖z‖ ≤ K * ‖y‖ :=
    Matrix.norm_mulVec_le_of_norm_le K.coe_nonneg (fun i j ↦ G.norm_apply_le_norm.trans hG) y
  choose a b hab ha hb ha' hb' using fun i ↦ h (z i)
  -- The bound for `z` contributes one factor `K`, and each matrix at most one more.
  have hpi {E : Type _} [NormedAddCommGroup E] {g : κ → E} {D : NNReal}
      (hg : ∀ i, ‖g i‖ ≤ D * ‖z i‖) : ‖g‖ ≤ D * (K * ‖y‖) :=
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ (hg i).trans <| by
      gcongr; exact (norm_le_pi_norm z i).trans hzy
  have hpow {j : ℕ} (hj : j ≤ 2) (D : NNReal) :
      K ^ j * (D * (K * ‖y‖)) ≤ K ^ 3 * D * ‖y‖ := by
    calc _ ≤ (K : ℝ) ^ 2 * (D * (K * ‖y‖)) := by gcongr
      _ = _ := by ring
  have hmap (g : B₁ →ₐ[O] B₀) : g ∘ (U *ᵥ b) = U.map g *ᵥ (g ∘ b) :=
    funext (RingHom.map_mulVec (g : B₁ →+* B₀) U b)
  push_cast
  refine ⟨a, U *ᵥ b, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hmap, ← Matrix.mulVec_add, show φ ∘ a + ρ ∘ b = z from funext hab, hz,
      Matrix.mulVec_mulVec, hUG, Matrix.one_mulVec]
  · exact (hpi ha).trans (by simpa only [pow_zero, one_mul] using hpow zero_le_two C₁)
  · rw [hmap]
    refine .trans ?_ (hpow le_rfl C₂)
    rw [pow_two, mul_assoc]
    refine (hmul norm_boundaryRestrict_le _).trans ?_
    gcongr
    refine (hmul norm_boundaryFrobenius_le _).trans ?_
    gcongr
    exact hpi hb
  · exact (hpi ha').trans (by simpa only [pow_zero, one_mul] using hpow zero_le_two C₃)
  · refine (Matrix.elementwise_norm_mulVec_le_of_isUltrametricDist _ _).trans
      (.trans ?_ (hpow one_le_two C₄))
    rw [pow_one]
    gcongr
    exact hpi hb'

/-- If `y = ρ(U) φ(a) + ρ(b)`, then `π ^ n a - b` is a solution of the Frobenius equation for `y`
up to the error `-π ^ n ρ(a) - π ^ (-n) ρ(U) φ(b)`. -/
private theorem mulVec_boundaryFrobenius_zpow_smul_sub_sub_eq {U : Matrix κ κ B₁} {a b : κ → B₁}
    {y : κ → B₀} (hab : U.map ρ *ᵥ (φ ∘ a) + ρ ∘ b = y) (n : ℤ) :
    u₀ ^ (-n) • U.map ρ *ᵥ (φ ∘ (u₁ ^ n • a - b)) - ρ ∘ (u₁ ^ n • a - b) - y =
      -(u₀ ^ n • ρ ∘ a) - u₀ ^ (-n) • U.map ρ *ᵥ (φ ∘ b) := by
  have hu (g : B₁ →ₐ[O] B₀) : g ∘ (u₁ ^ n • a - b) = u₀ ^ n • g ∘ a - g ∘ b := by
    ext i
    simp only [Function.comp_apply, Pi.sub_apply, Pi.smul_apply, Units.smul_def, smul_eq_mul,
      map_sub, map_mul, map_intervalRingUniformizer_zpow]
  simp only [← hab, hu, Matrix.mulVec_sub, Matrix.mulVec_smul, smul_sub, zpow_neg, inv_smul_smul]
  abel

/-- The left side `π ^ (-n) ρ(U) φ(x) - ρ(x)` of the Frobenius equation is a continuous additive map
of `x`. -/
private theorem exists_continuousLinearMap_apply_eq (U : Matrix κ κ B₁) (n : ℤ) :
    ∃ L : (κ → B₁) →L[ℤ] (κ → B₀),
      ∀ x, L x = u₀ ^ (-n) • U.map ρ *ᵥ (φ ∘ x) - ρ ∘ x := by
  have hmap (g : B₁ →ₐ[O] B₀) (hg : Continuous g) :
      ∃ G : (κ → B₁) →L[O] κ → B₀, ∀ x, G x = g ∘ x :=
    ⟨.piMap fun _ ↦ ⟨g.toLinearMap, hg⟩, fun x ↦ funext fun i ↦
      congrFun (ContinuousLinearMap.coe_mk' g.toLinearMap hg) (x i)⟩
  obtain ⟨Φ, hΦ⟩ := hmap φ continuous_boundaryFrobenius
  obtain ⟨P, hP⟩ := hmap ρ continuous_boundaryRestrict
  refine ⟨(((u₀ ^ (-n) • U.map ρ).mulVecCLM.restrictScalars O).comp Φ - P).restrictScalars ℤ,
    fun x ↦ ?_⟩
  simp [hΦ, hP, Matrix.smul_mulVec]

/-- **The Frobenius equation on the fundamental annulus after a positive twist.** Let `U` be a
matrix over the ring of functions on the fundamental annulus, such that its restriction `ρ(U)` to
the boundary circle is invertible, for instance an invertible matrix. For all sufficiently large
`n`, every vector `y` over the boundary circle is `π ^ (-n) ρ(U) φ(x) - ρ(x)` for a vector `x` over
the fundamental annulus, whose norm is at most a fixed multiple of the norm of `y`. The multiple
does not depend on `n`. -/
theorem exists_forall_mulVec_boundaryFrobenius_sub_eq_norm_le [DecidableEq κ] {U : Matrix κ κ B₁}
    (hU : IsUnit (U.map ρ)) :
    ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ n : ℤ, N ≤ n → ∀ y : κ → B₀, ∃ x : κ → B₁,
      u₀ ^ (-n) • U.map ρ *ᵥ (φ ∘ x) - ρ ∘ x = y ∧ ‖x‖ ≤ C * ‖y‖ := by
  obtain ⟨θ, hθ0, hθ, h⟩ :=
    exists_forall_boundaryFrobenius_add_boundaryRestrict_eq_norm_le hpow hπ hc hr hc.1 hc.2
  obtain ⟨K, hK⟩ := exists_forall_mulVec_boundaryFrobenius_add_eq_norm_le_mul hU
  obtain ⟨N, hN⟩ := exists_mul_pow_lt (K : ℝ) hθ one_pos
  refine ⟨N, K / (1 - K * θ ^ N), div_nonneg K.coe_nonneg (sub_nonneg.2 hN.le), fun n hn ↦ ?_⟩
  lift n to ℕ using N.cast_nonneg.trans hn
  lift θ to NNReal using hθ0.le
  obtain ⟨w, hw⟩ : ∃ w : NNReal, (w : ℝ) = c ^ n := CanLift.prf _ (pow_nonneg hc.1.le n)
  have hw0 : (0 : ℝ) < w := hw ▸ pow_pos hc.1 n
  have hKθ : (K * θ ^ n : ℝ) ≤ K * θ ^ N := by
    gcongr ?_ * ?_
    exact pow_le_pow_of_le_one hθ0.le hθ.le (by exact_mod_cast hn)
  obtain ⟨L, hL⟩ := exists_continuousLinearMap_apply_eq U n
  simp only [← hL]
  refine L.exists_preimage_norm_le_of_approx hN fun y ↦ ?_
  -- Split `y = ρ(U) φ(a) + ρ(b)`. Then `π ^ n a - b` is an approximate solution.
  obtain ⟨a, b, hab, ha, hb, ha', hb'⟩ := hK (θ ^ n * w⁻¹) (θ ^ n * w) w⁻¹ 1 (fun y ↦ by
    obtain ⟨a, b, hab, ha, hb, ha', hb'⟩ := h n y
    rw [← hw] at ha ha'
    refine ⟨a, b, hab, ?_, by simpa [mul_pow, hw] using hb, ?_, by simpa using hb'⟩ <;> push_cast
    · rwa [mul_right_comm, ← div_eq_mul_inv, le_div_iff₀' hw0]
    · rwa [le_inv_mul_iff₀ hw0]) y
  refine ⟨u₁ ^ (n : ℤ) • a - b, ?_, ?_⟩
  · rw [dist_eq_norm, hL, mulVec_boundaryFrobenius_zpow_smul_sub_sub_eq hab]
    refine (IsUltrametricDist.norm_sub_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_neg, norm_intervalRingUniformizer_zpow_smul, zpow_natCast, ← hw]
      refine (mul_le_mul_of_nonneg_left ha hw0.le).trans (le_of_eq_of_le ?_
        (mul_le_mul_of_nonneg_right hKθ (norm_nonneg y)))
      push_cast
      field_simp
    · rw [norm_intervalRingUniformizer_zpow_smul, zpow_neg, zpow_natCast, ← hw]
      refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans (le_of_eq_of_le ?_
        (mul_le_mul_of_nonneg_right hKθ (norm_nonneg y)))
      push_cast
      field_simp
  · refine (IsUltrametricDist.norm_sub_le_max _ _).trans (max_le ?_ (by simpa using hb'))
    rw [norm_intervalRingUniformizer_zpow_smul, zpow_natCast, ← hw]
    refine (mul_le_mul_of_nonneg_left ha' hw0.le).trans_eq ?_
    push_cast
    field_simp

open scoped Matrix.Norms.Elementwise in
/-- **The Frobenius equation on the fundamental annulus after a positive twist, for matrices.** Let
`U` be a square matrix over the ring of functions on the fundamental annulus whose restriction
`ρ(U)` to the boundary circle is invertible. For all sufficiently large `n`, every matrix `Y` over
the boundary circle is `π ^ (-n) ρ(U) φ(X) - ρ(X)` for a matrix `X` over the fundamental annulus.
The largest norm of an entry of `X` is at most a multiple of that of `Y`, and the multiple depends
neither on `n` nor on `Y`. -/
theorem exists_forall_mul_map_boundaryFrobenius_sub_eq_norm_le [DecidableEq κ] {J : Type*}
    [Fintype J] {U : Matrix κ κ B₁} (hU : IsUnit (U.map ρ)) :
    ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ n : ℤ, N ≤ n → ∀ Y : Matrix κ J B₀, ∃ X : Matrix κ J B₁,
      u₀ ^ (-n) • (U.map ρ * X.map φ) - X.map ρ = Y ∧ ‖X‖ ≤ C * ‖Y‖ := by
  obtain ⟨N, C, hC, h⟩ := exists_forall_mulVec_boundaryFrobenius_sub_eq_norm_le hU
  refine ⟨N, C, hC, fun n hn Y ↦ ?_⟩
  choose x hx hxY using fun j ↦ h n hn (Y.col j)
  obtain ⟨X, rfl⟩ := (Matrix.colEquiv κ J B₁).surjective x
  simp only [Matrix.coe_colEquiv, ← Matrix.smul_mulVec] at hx hxY
  refine ⟨X, by rw [← Matrix.smul_mul, Matrix.mul_map_sub_map_eq_iff]; exact hx, ?_⟩
  refine (Matrix.norm_le_iff (by positivity)).2 fun i j ↦ (norm_le_pi_norm (X.col j) i).trans ?_
  refine (hxY j).trans (mul_le_mul_of_nonneg_left ?_ hC)
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦ Y.norm_apply_le_norm

end TauCeti.RamifiedWittVector
