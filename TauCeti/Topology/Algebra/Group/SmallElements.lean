/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Algebra.Group.Commutator
import TauCeti.Analysis.Normed.Ring.Units
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Tactic.Linarith

/-!
# Small elements of discrete linear groups

A commutator of two sufficiently small elements has at most half the distance
of the second element to the identity. Repeated commutators would give nonidentity
elements arbitrarily close to the identity unless some small element commutes
with all the others. This argument works in seminormed rings without compact balls.

The Zassenhaus argument uses `MonoidHom.norm_commutator_sub_one_le_half`.
The two bounds in that lemma are different. The first element must be close
enough to give contraction. For the second element it suffices to control
right multiplication by the inverse.

## References

* The Zassenhaus lemma on small elements of discrete subgroups of Lie groups.
* N. A. Shah, *Unipotent flows on homogeneous spaces*, Theorem 1.12, pp. 8–9,
  for the application to nondivergence.
-/

public section

open Set Topology
open scoped commutatorElement

namespace MonoidHom

variable {G R : Type*} [Group G] [SeminormedRing R] (ρ : G →* R)

/-- The Zassenhaus commutator bound in a seminormed ring. Both elements
may be anywhere in the open ball of radius `1 / 2` around `1`. -/
theorem norm_commutator_sub_one_le {g h : G} (hg : ‖ρ g - 1‖ < 2⁻¹)
    (hh : ‖ρ h - 1‖ < 2⁻¹) :
    ‖ρ ⁅g, h⁆ - 1‖ ≤ 8 * ‖ρ g - 1‖ * ‖ρ h - 1‖ := by
  let a := ρ g - 1
  let b := ρ h - 1
  have hc : a * b - b * a = ρ g * ρ h - ρ h * ρ g := by
    simp only [a, b, sub_one_mul, mul_sub_one]
    abel
  have he : ρ ⁅g, h⁆ - 1 = (a * b - b * a) * ρ g⁻¹ * ρ h⁻¹ := by
    rw [hc]
    simp only [sub_mul, ← map_mul, mul_inv_cancel_right, mul_inv_cancel, map_one,
      commutatorElement_def]
  have hab := (norm_sub_le (a * b) (b * a)).trans
    (add_le_add (norm_mul_le a b) (norm_mul_le b a))
  rw [mul_comm ‖b‖ ‖a‖] at hab
  have hg' := (ρ.toHomUnits g).norm_mul_inv_le_two_mul
    (by rw [MonoidHom.coe_toHomUnits]; exact hg) (a * b - b * a)
  have hh' := (ρ.toHomUnits h).norm_mul_inv_le_two_mul
    (by rw [MonoidHom.coe_toHomUnits]; exact hh) ((a * b - b * a) * ρ g⁻¹)
  rw [← map_inv, MonoidHom.coe_toHomUnits] at hg' hh'
  rw [he]
  change _ ≤ 8 * ‖a‖ * ‖b‖
  linarith only [hh', hg', hab]

/-- A commutator with a first element within distance `1 / 16` of `1` contracts
the distance of the second element to `1` by a factor of at least two. -/
theorem norm_commutator_sub_one_le_half {g h : G} (hg : ‖ρ g - 1‖ < 1 / 16)
    (hh : ‖ρ h - 1‖ < 2⁻¹) :
    ‖ρ ⁅g, h⁆ - 1‖ ≤ ‖ρ h - 1‖ / 2 := by
  refine (ρ.norm_commutator_sub_one_le (hg.trans (by norm_num)) hh).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hg.le (norm_nonneg (ρ h - 1))]

variable {Γ : Subgroup G}

/-- Suppose only the identity of `Γ` maps into some ball about `1`.
For any small nonidentity element of `Γ`, there is a nonidentity element of `Γ`
at most as far from `1` that commutes with every small member of `Γ`. -/
theorem exists_commute_of_isolated_one
    {δ : ℝ} (hδ : 0 < δ) (hi : ∀ k ∈ Γ, ‖ρ k - 1‖ < δ → k = 1)
    {g : G} (hg : g ∈ Γ) (hne : g ≠ 1) (hsmall : ‖ρ g - 1‖ < 1 / 16) :
    ∃ k ∈ Γ, k ≠ 1 ∧ ‖ρ k - 1‖ ≤ ‖ρ g - 1‖ ∧
      ∀ h ∈ Γ, ‖ρ h - 1‖ < 1 / 16 → Commute h k := by
  by_contra! hn
  have step (n : ℕ) : ∃ k ∈ Γ, k ≠ 1 ∧ ‖ρ k - 1‖ ≤ ‖ρ g - 1‖ ∧
      ‖ρ k - 1‖ ≤ (1 / 2 : ℝ) ^ n := by
    induction n with
    | zero =>
      exact ⟨g, hg, hne, le_rfl, by rw [pow_zero]; linarith⟩
    | succ n ih =>
      obtain ⟨k, hk, hk1, hkg, hkn⟩ := ih
      obtain ⟨h, hh, hs, hnc⟩ := hn k hk hk1 hkg
      have hc := ρ.norm_commutator_sub_one_le_half hs ((hkg.trans_lt hsmall).trans (by norm_num))
      refine ⟨⁅h, k⁆, Γ.commutator_le_self (Subgroup.commutator_mem_commutator hh hk),
        fun e ↦ hnc (commutatorElement_eq_one_iff_commute.mp e), hc.trans ?_, hc.trans ?_⟩
      · exact (half_le_self (norm_nonneg _)).trans hkg
      · rw [pow_succ]
        linarith
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ one_half_lt_one
  obtain ⟨k, hk, hne, -, hk'⟩ := step n
  exact hne (hi k hk (hk'.trans_lt hn))

/-- Suppose `ρ` induces the topology on the discrete subgroup `Γ`. Given a small
nonidentity member of `Γ`, there is a nonidentity member at most as far from `1`
that commutes with every small member of `Γ`. -/
theorem exists_commute_of_discrete [TopologicalSpace G] [DiscreteTopology Γ]
    (hρ : IsInducing (fun k : Γ ↦ ρ k)) {g : G} (hg : g ∈ Γ) (hne : g ≠ 1)
    (hsmall : ‖ρ g - 1‖ < 1 / 16) :
    ∃ k ∈ Γ, k ≠ 1 ∧ ‖ρ k - 1‖ ≤ ‖ρ g - 1‖ ∧
      ∀ h ∈ Γ, ‖ρ h - 1‖ < 1 / 16 → Commute h k := by
  have h : ({1} : Set Γ) ∈ 𝓝 (1 : Γ) := by simp [nhds_discrete]
  obtain ⟨δ, hδ, hd⟩ := (hρ.basis_nhds Metric.nhds_basis_ball).mem_iff.mp h
  refine ρ.exists_commute_of_isolated_one hδ ?_ hg hne hsmall
  intro k hk hsmall'
  have hmem : (⟨k, hk⟩ : Γ) ∈ ({1} : Set Γ) := by
    apply hd
    simpa only [Function.comp_apply, Set.mem_preimage, Subgroup.coe_one, map_one,
      mem_ball_iff_norm] using hsmall'
  exact congrArg Subtype.val (Set.mem_singleton_iff.mp hmem)

end MonoidHom
