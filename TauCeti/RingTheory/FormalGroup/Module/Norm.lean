/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Analysis.Normed.Ring.Basic
public import TauCeti.RingTheory.FormalGroup.Module.Point
import TauCeti.Analysis.Normed.Ring.Basic

/-!
# Contraction of the points of a formal module

Let `ρ` be a formal `A`-module over `R`, let `S` be a complete Hausdorff linearly topologized
`R`-algebra, and let `φ` be a ring homomorphism from `S` into the closed unit ball of an ultrametric
ring. A scalar `a` acts on points by `x ↦ a x + x² c`. So, if the image of `a` under `φ` has norm at
most `r` and `‖φ x‖ ≤ r`, then the coordinate of `aᵐ • x` has norm at most `r ^ (m + 1)`
(`TauCeti.FormalModule.norm_map_val_pow_smul_le`). If the image of `a` has norm at most `c`, with
`0 < c`, then every point `x` with `‖φ x‖ < 1` is eventually contracted at the rate `c`
(`TauCeti.FormalModule.exists_norm_map_val_pow_smul_le`).
-/

public section

namespace TauCeti.FormalModule

variable {A R : Type*} [CommRing A] [CommRing R] [Algebra A R] {F : FormalGroup R}
  (ρ : FormalModule A F) {S : Type*} [CommRing S] [Algebra R S] [UniformSpace S]
  [IsUniformAddGroup S] [CompleteSpace S] [T2Space S] [IsTopologicalRing S] [IsLinearTopology S S]
  {B E : Type*} [SeminormedRing B] [IsUltrametricDist B] [FunLike E S B] [RingHomClass E S B]
  {φ : E} (hφ : ∀ s, ‖φ s‖ ≤ 1) {a : A}

include hφ in
/-- If the scalar `a` and the coordinate of the point `x` have norm at most `r`, then the coordinate
of `aᵐ • x` has norm at most `r ^ (m + 1)`. -/
theorem norm_map_val_pow_smul_le {r : ℝ} (ha : ‖φ (algebraMap R S (algebraMap A R a))‖ ≤ r)
    {x : F.TopNilpotentPoint S} (hx : ‖φ x.val‖ ≤ r) (m : ℕ) :
    letI := ρ.isComm
    letI := ρ.topNilpotentPointModule S
    ‖φ (a ^ m • x).val‖ ≤ r ^ (m + 1) := by
  let _ := ρ.isComm
  let _ := ρ.topNilpotentPointModule S
  rcases le_total 1 r with hr | hr
  · exact (hφ _).trans (one_le_pow₀ hr)
  have hr₀ : 0 ≤ r := (norm_nonneg _).trans hx
  induction m with
  | zero => simpa using hx
  | succ m ih =>
    set y := a ^ m • x
    rw [pow_succ', mul_smul, smul_topNilpotentPoint]
    obtain ⟨e, he⟩ := (ρ.act a).exists_val_toTopNilpotentPointHom_eq y
    have hyr : ‖φ y.val‖ ≤ r := ih.trans (pow_le_of_le_one hr₀ hr m.succ_ne_zero)
    rw [he, ρ.coeff_one_act, map_add, map_mul, map_mul, map_pow, pow_succ' r]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · exact (norm_mul_le _ _).trans (by gcongr)
    · refine (norm_mul_le_of_norm_le_one_right (hφ _) _).trans ?_
      rw [pow_two]
      exact (norm_mul_le _ _).trans (by gcongr)

include hφ in
/-- If the scalar `a` has norm at most `c`, for some `c > 0`, then some power `aᴹ` moves a given
point with coordinate of norm less than one into the ball of radius `c`, and further powers `aʲ`
contract it by `cʲ`. -/
theorem exists_norm_map_val_pow_smul_le {c : ℝ} (hc : 0 < c)
    (ha : ‖φ (algebraMap R S (algebraMap A R a))‖ ≤ c) (x : F.TopNilpotentPoint S)
    (hx : ‖φ x.val‖ < 1) :
    letI := ρ.isComm
    letI := ρ.topNilpotentPointModule S
    ∃ M : ℕ, ∀ N, M ≤ N → ∀ j, ‖φ (a ^ (N + j) • x).val‖ ≤ c ^ (j + 1) := by
  let _ := ρ.isComm
  let _ := ρ.topNilpotentPointModule S
  rcases le_or_gt 1 c with hc₁ | hc₁
  · exact ⟨0, fun _ _ _ ↦ (hφ _).trans (one_le_pow₀ hc₁)⟩
  have hr : max c ‖φ x.val‖ < 1 := max_lt hc₁ hx
  have hr₀ : 0 ≤ max c ‖φ x.val‖ := hc.le.trans (le_max_left _ _)
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hc hr
  refine ⟨M, fun N hN j ↦ ?_⟩
  rw [add_comm, pow_add, mul_smul]
  refine ρ.norm_map_val_pow_smul_le hφ ha ?_ j
  refine (ρ.norm_map_val_pow_smul_le hφ (ha.trans (le_max_left _ _)) (le_max_right _ _) N).trans
    (le_trans ?_ hM.le)
  exact pow_le_pow_of_le_one hr₀ hr.le (hN.trans N.le_succ)

end TauCeti.FormalModule
