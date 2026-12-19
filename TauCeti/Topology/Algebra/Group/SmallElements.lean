/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Ring.Basic
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Tactic.Linarith

/-!
# Small elements of discrete linear groups

A commutator of two sufficiently small elements has at most half the distance
of the second element to the identity. Repeated commutators would give nonidentity
elements arbitrarily close to the identity unless some small element commutes
with all the others. This argument works in seminormed rings without compact balls.

The contraction estimate is `MonoidHom.norm_commutator_sub_one_le_half`.
-/

public section

open Set Topology
open scoped commutatorElement

namespace MonoidHom

variable {G R : Type*} [Group G] [SeminormedRing R] {ρ : G →* R} {Γ : Subgroup G}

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
      have hc := ρ.norm_commutator_sub_one_le_half hs (hkg.trans_lt hsmall)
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
  refine exists_commute_of_isolated_one hδ ?_ hg hne hsmall
  intro k hk hsmall'
  have hmem : (⟨k, hk⟩ : Γ) ∈ ({1} : Set Γ) := by
    apply hd
    simpa only [Function.comp_apply, Set.mem_preimage, Subgroup.coe_one, map_one,
      mem_ball_iff_norm] using hsmall'
  exact congrArg Subtype.val (Set.mem_singleton_iff.mp hmem)

end MonoidHom
