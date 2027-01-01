/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.CantorSet
import Mathlib.Topology.Algebra.GroupWithZero

/-!
# Stages, endpoints and ternary expansions of the middle-thirds Cantor set

Elementary facts about Mathlib's middle-thirds construction `preCantorSet` and its intersection
`cantorSet`, complementing `Mathlib.Topology.Instances.CantorSet`.

* A point `x` lies in a stage exactly when `3 * x` or `3 * x - 2` lies in the previous stage
  (`TauCeti.mem_preCantorSet_succ_iff`).
* The right endpoint `1` of the unit interval lies in every stage and in the Cantor set
  (`TauCeti.one_mem_preCantorSet`, `TauCeti.one_mem_cantorSet`), the counterparts of Mathlib's
  `zero_mem_preCantorSet` and `zero_mem_cantorSet`.
* The endpoints of the closed intervals of each stage, `frontier (preCantorSet n)`, satisfy the
  recursion `TauCeti.frontier_preCantorSet_succ_subset`, so they form a finite set
  (`TauCeti.finite_frontier_preCantorSet`) lying in the Cantor set
  (`TauCeti.frontier_preCantorSet_subset_cantorSet`).
* Mathlib's bijection `cantorSetEquivNatToBool.symm` from Boolean sequences to the Cantor set is the
  ternary expansion with digits `2` and `0` (`TauCeti.coe_cantorSetEquivNatToBool_symm`).
-/

public section

open Set

namespace TauCeti

/-- A point lies in a stage of the middle-thirds construction exactly when the map of the left or of
the right third onto the unit interval sends it to the previous stage. This is Mathlib's recursion
`preCantorSet_succ`, with preimages instead of images. -/
theorem mem_preCantorSet_succ_iff {n : ℕ} {x : ℝ} : x ∈ preCantorSet (n + 1) ↔
    3 * x ∈ preCantorSet n ∨ 3 * x - 2 ∈ preCantorSet n := by
  rw [preCantorSet_succ, mem_union]
  refine or_congr ⟨?_, fun h ↦ ⟨_, h, by ring⟩⟩ ⟨?_, fun h ↦ ⟨_, h, by ring⟩⟩ <;>
  · rintro ⟨y, hy, rfl⟩
    convert hy using 1
    ring

/-- The right endpoint `1` of the unit interval lies in every stage of the middle-thirds
construction. -/
theorem one_mem_preCantorSet (n : ℕ) : (1 : ℝ) ∈ preCantorSet n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [preCantorSet_succ]
    exact Or.inr ⟨1, ih, by norm_num⟩

/-- The right endpoint `1` of the unit interval lies in the middle-thirds Cantor set. -/
theorem one_mem_cantorSet : (1 : ℝ) ∈ cantorSet := by
  simp [cantorSet, one_mem_preCantorSet]

/-- Each stage of the middle-thirds construction is the union of two copies of the previous stage,
shrunk by the homeomorphisms `x ↦ x / 3` and `x ↦ (2 + x) / 3` of `ℝ`, so its frontier lies in the
images of the previous frontier. -/
theorem frontier_preCantorSet_succ_subset (n : ℕ) :
    frontier (preCantorSet (n + 1)) ⊆
      (· / 3) '' frontier (preCantorSet n) ∪
        (fun x ↦ (2 + x) / 3) '' frontier (preCantorSet n) := by
  let h₀ : ℝ ≃ₜ ℝ := Homeomorph.mulRight₀ 3⁻¹ (by norm_num)
  let h₂ : ℝ ≃ₜ ℝ := (Homeomorph.addLeft 2).trans h₀
  have e₀ : (· / 3 : ℝ → ℝ) = ⇑h₀ := funext fun x ↦ by
    simp [h₀, Homeomorph.coe_mulRight₀, div_eq_mul_inv]
  have e₂ : (fun x : ℝ ↦ (2 + x) / 3) = ⇑h₂ := funext fun x ↦ by
    simp [h₀, h₂, Homeomorph.coe_mulRight₀, div_eq_mul_inv]
  rw [preCantorSet_succ, e₀, e₂, h₀.image_frontier, h₂.image_frontier]
  exact (frontier_union_subset _ _).trans (union_subset_union inter_subset_left inter_subset_right)

/-- Each stage of the middle-thirds construction has finitely many endpoints. -/
theorem finite_frontier_preCantorSet (n : ℕ) : (frontier (preCantorSet n)).Finite := by
  induction n with
  | zero => simp [frontier_Icc zero_le_one]
  | succ n ih =>
    exact ((ih.image _).union (ih.image _)).subset (frontier_preCantorSet_succ_subset n)

/-- The endpoints of each stage of the middle-thirds construction lie in the Cantor set. -/
theorem frontier_preCantorSet_subset_cantorSet (n : ℕ) :
    frontier (preCantorSet n) ⊆ cantorSet := by
  induction n with
  | zero =>
    rw [preCantorSet_zero, frontier_Icc zero_le_one, insert_subset_iff, singleton_subset_iff]
    exact ⟨zero_mem_cantorSet, one_mem_cantorSet⟩
  | succ n ih =>
    refine (frontier_preCantorSet_succ_subset n).trans ?_
    rw [cantorSet_eq_union_halves]
    exact union_subset_union (image_mono ih) (image_mono ih)

/-- Mathlib's bijection from Boolean sequences to the Cantor set, as a ternary expansion: `true` is
read as the digit `2` and `false` as the digit `0`. -/
theorem coe_cantorSetEquivNatToBool_symm (ω : ℕ → Bool) :
    (cantorSetEquivNatToBool.symm ω : ℝ) = Real.ofDigits fun i ↦ cond (ω i) (2 : Fin 3) 0 :=
  (rfl)

end TauCeti
