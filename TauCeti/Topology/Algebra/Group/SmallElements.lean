/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
# Small elements of discrete linear groups

A commutator of two sufficiently small elements is closer to the identity
than either nonidentity factor. Repeated commutators would therefore give nonidentity
elements arbitrarily close to the identity unless some small element commutes
with all the others. This argument works in normed rings without compact balls.

The norm estimate uses `norm_commutator_units_sub_one_le`.
-/

public section

open Set Topology Metric

namespace MonoidHom

variable {G R : Type*} [Group G] [NormedRing R] [NormOneClass R]
  (ρ : G →* R)

private theorem norm_inv_le_two {g : G} (hg : ‖ρ g - 1‖ < 1 / 16) :
    ‖ρ g⁻¹‖ ≤ 2 := by
  have he : 1 - (ρ g - 1) * ρ g⁻¹ = ρ g⁻¹ := by
    rw [sub_mul, ← map_mul, mul_inv_cancel, map_one, one_mul, sub_sub_cancel]
  have h := (norm_sub_le (1 : R) ((ρ g - 1) * ρ g⁻¹)).trans
    (add_le_add le_rfl (norm_mul_le _ _))
  rw [he, norm_one] at h
  nlinarith [norm_nonneg (ρ g⁻¹)]

/-- A bound for the distance of a commutator from the identity in a normed ring. -/
theorem norm_commutator_sub_one_le_half {g h : G} (hg : ‖ρ g - 1‖ < 1 / 16)
    (hh : ‖ρ h - 1‖ < 1 / 16) :
    ‖ρ (g * h * g⁻¹ * h⁻¹) - 1‖ ≤ ‖ρ h - 1‖ / 2 := by
  have hc := norm_commutator_units_sub_one_le (ρ.toHomUnits g) (ρ.toHomUnits h)
  rw [map_mul, map_mul, map_mul]
  refine hc.trans ?_
  change 2 * ‖ρ g⁻¹‖ * ‖ρ h⁻¹‖ * ‖ρ g - 1‖ * ‖ρ h - 1‖ ≤ _
  calc
    _ ≤ 2 * 2 * 2 * (1 / 16) * ‖ρ h - 1‖ := by
      gcongr
      · exact norm_inv_le_two ρ hg
      · exact norm_inv_le_two ρ hh
    _ = _ := by ring

variable {ρ} {Γ : Subgroup G}

/-- If the identity is isolated in the representation of a subgroup, every small
nonidentity element bounds the size of a nonidentity element of the subgroup that
commutes with all its small elements. -/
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
      have hc := ρ.norm_commutator_sub_one_le_half hs (hkg.trans_lt hsmall)
      refine ⟨h * k * h⁻¹ * k⁻¹, Γ.mul_mem (Γ.mul_mem (Γ.mul_mem hh hk)
        (Γ.inv_mem hh)) (Γ.inv_mem hk), ?_, hc.trans ?_, hc.trans ?_⟩
      · exact fun e ↦ hnc (mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp e))
      · exact (half_le_self (norm_nonneg _)).trans hkg
      · rw [pow_succ]
        linarith
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ (show (1 / 2 : ℝ) < 1 by norm_num)
  obtain ⟨k, hk, hne, -, hk'⟩ := step n
  exact hne (hi k hk (hk'.trans_lt hn))

/-- A discrete subgroup in a faithful topological representation has a common
centralizer element as small as any given small nonidentity element. -/
theorem exists_commute_of_discrete [TopologicalSpace G] [DiscreteTopology Γ]
    (hρ : IsInducing ρ) {g : G} (hg : g ∈ Γ) (hne : g ≠ 1)
    (hsmall : ‖ρ g - 1‖ < 1 / 16) :
    ∃ k ∈ Γ, k ≠ 1 ∧ ‖ρ k - 1‖ ≤ ‖ρ g - 1‖ ∧
      ∀ h ∈ Γ, ‖ρ h - 1‖ < 1 / 16 → Commute h k := by
  have he := hρ.comp
    (show IsInducing (fun k : Γ ↦ (k : G)) from IsInducing.subtypeVal)
  have h : ({1} : Set Γ) ∈ 𝓝 (1 : Γ) := by simp [nhds_discrete]
  rw [he.nhds_eq_comap] at h
  obtain ⟨S, hS, hs⟩ := h
  change S ∈ 𝓝 (ρ 1) at hS
  rw [map_one] at hS
  obtain ⟨δ, hδ, hd⟩ := Metric.mem_nhds_iff.mp hS
  refine exists_commute_of_isolated_one hδ ?_ hg hne hsmall
  intro k hk hsmall'
  have hmem : (⟨k, hk⟩ : Γ) ∈ ({1} : Set Γ) :=
    hs (hd (show ρ k ∈ ball 1 δ by rwa [mem_ball, dist_eq_norm]))
  exact congrArg Subtype.val (show (⟨k, hk⟩ : Γ) = 1 from hmem)

end MonoidHom
