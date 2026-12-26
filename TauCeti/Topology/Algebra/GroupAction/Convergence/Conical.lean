/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Topology.Separation.Basic

/-!
# Conical points

We use the sequential definition of Bowditch, *Relatively hyperbolic groups* (2012), §6.
It makes sense without compactness, metrizability or continuity of the action. Conical points
form an invariant set. For a finite group acting on a T₁ space they occur exactly on two-point
spaces, where the constant identity sequence suffices.
-/

public section

open Filter Topology

namespace TauCeti

/-- A point is conical if some sequence of group elements sends it and every other point
to distinct limits, with the same limit for all the other points. -/
def IsConicalPoint (G : Type*) {Y : Type*} [SMul G Y] [TopologicalSpace Y] (p : Y) : Prop :=
  ∃ (γ : ℕ → G) (a b : Y), a ≠ b ∧ Tendsto (fun n ↦ γ n • p) atTop (𝓝 a) ∧
    ∀ y ≠ p, Tendsto (fun n ↦ γ n • y) atTop (𝓝 b)

variable {Y : Type*} [TopologicalSpace Y] {p : Y}

/-- Right translation of the witnessing sequence transports conical points along an orbit. -/
theorem IsConicalPoint.smul {G : Type*} [Group G] [MulAction G Y]
    (hp : IsConicalPoint G p) (g : G) : IsConicalPoint G (g • p) := by
  obtain ⟨γ, a, b, hab, ha, hb⟩ := hp
  refine ⟨fun n ↦ γ n * g⁻¹, a, b, hab, ?_, fun y hy ↦ ?_⟩
  · simpa only [mul_smul, inv_smul_smul] using ha
  · simpa only [mul_smul] using hb (g⁻¹ • y) (mt inv_smul_eq_iff.mp hy)

/-- On a two-point space the identity sequence witnesses conicality at either point. -/
theorem isConicalPoint_of_card_eq_two (G : Type*) [Monoid G] [MulAction G Y]
    (h : Nat.card Y = 2) : IsConicalPoint G p := by
  obtain ⟨q, hq, hu⟩ := (Nat.card_eq_two_iff' p).mp h
  refine ⟨fun _ ↦ 1, p, q, hq.symm, ?_, fun y hy ↦ ?_⟩
  · simp only [one_smul]
    exact tendsto_const_nhds
  · simp only [one_smul, hu y hy]
    exact tendsto_const_nhds

/-- For a finite monoid acting by injections, two points outside the exceptional point
cannot both converge to the common limit. In a T₁ space each finite orbit is discrete. -/
theorem isConicalPoint_iff_card_eq_two {G : Type*} [Monoid G] [MulAction G Y]
    [IsLeftCancelSMul G Y] [Finite G] [T1Space Y] :
    IsConicalPoint G p ↔ Nat.card Y = 2 := by
  refine ⟨?_, isConicalPoint_of_card_eq_two G⟩
  rintro ⟨γ, a, b, hab, -, hb⟩
  have h : ∀ y ≠ p, ∀ᶠ n in atTop, γ n • y = b := by
    intro y hy
    have hf := (Set.finite_range (fun g : G ↦ g • y)).sdiff (t := {b})
    have hn := hf.isClosed.isOpen_compl.mem_nhds (x := b) (by simp)
    filter_upwards [(hb y hy) hn] with n hne
    exact Classical.byContradiction fun hnb ↦ hne ⟨⟨γ n, rfl⟩, hnb⟩
  have : Nontrivial Y := ⟨a, b, hab⟩
  obtain ⟨q, hq⟩ := exists_ne p
  refine (Nat.card_eq_two_iff' p).mpr ⟨q, hq, fun y hy ↦ ?_⟩
  obtain ⟨n, hn, hn'⟩ := ((h y hy).and (h q hq)).exists
  exact IsLeftCancelSMul.left_cancel (γ n) y q (hn.trans hn'.symm)

end TauCeti
