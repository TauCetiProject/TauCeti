/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SecondOrderArithmetic.OmegaModels.Arith
public import TauCeti.SecondOrderArithmetic.OmegaModels.ScottSet

/-!
# Jump ideals and minimality of `ARITH`

A **jump ideal** is a Turing ideal `S : Set (Set ℕ)` that is closed under the Turing jump:
whenever `X ∈ S`, we also have `X.jump ∈ S`. Classically, the `ω`-models of arithmetical
comprehension `ACA₀` are precisely those whose second-order part is a jump ideal.

This file defines `IsJumpIdeal`, proves closure under finite iterated jumps and under sets in the
relativized arithmetical hierarchy (via Post's theorem), and shows that every jump ideal is a Scott
set (via the relativized Kleene basis theorem). It also establishes closure under arbitrary
intersections and directed unions, proves that `ARITH` is the least jump ideal (and hence a Scott
set), and rules out the empty collection, principal Turing ideals, and `REC`.

## Main definitions

* `TauCeti.SecondOrderArithmetic.IsJumpIdeal`: a Turing ideal closed under the Turing jump.

## Main results

* `TauCeti.SecondOrderArithmetic.isJumpIdeal_iff`: explicit conjunction characterization of
  `IsJumpIdeal`.
* `TauCeti.SecondOrderArithmetic.IsJumpIdeal.jump_mem_iff`,
  `TauCeti.SecondOrderArithmetic.IsJumpIdeal.iterate_jump_mem_iff`,
  `TauCeti.SecondOrderArithmetic.IsJumpIdeal.iterate_jump_mem`,
  `TauCeti.SecondOrderArithmetic.IsJumpIdeal.iterate_jump_empty_mem`: closure under the Turing
  jump and its finite iterates.
* `TauCeti.SecondOrderArithmetic.IsJumpIdeal.mem_of_isSigma`,
  `TauCeti.SecondOrderArithmetic.IsJumpIdeal.mem_of_isPi`: closure under `Σ⁰ₙ` and `Π⁰ₙ` sets
  relative to members of the jump ideal.
* `TauCeti.SecondOrderArithmetic.IsJumpIdeal.isScottSet`: every jump ideal is a Scott set.
* `TauCeti.SecondOrderArithmetic.IsJumpIdeal.ARITH_subset`,
  `TauCeti.SecondOrderArithmetic.isJumpIdeal_ARITH`,
  `TauCeti.SecondOrderArithmetic.isLeast_ARITH`,
  `TauCeti.SecondOrderArithmetic.isScottSet_ARITH`: `ARITH` is the least jump ideal, and in
  particular is a Scott set.
* `TauCeti.SecondOrderArithmetic.isJumpIdeal_sInter`,
  `TauCeti.SecondOrderArithmetic.isJumpIdeal_iInter`,
  `TauCeti.SecondOrderArithmetic.isJumpIdeal_inter`,
  `TauCeti.SecondOrderArithmetic.isJumpIdeal_sUnion_of_directedOn`,
  `TauCeti.SecondOrderArithmetic.isJumpIdeal_iUnion_of_directed`: closure under intersections and
  directed unions.
* `TauCeti.SecondOrderArithmetic.not_isJumpIdeal_empty`,
  `TauCeti.SecondOrderArithmetic.not_isJumpIdeal_setOf_turingReducible`,
  `TauCeti.SecondOrderArithmetic.not_isJumpIdeal_REC`: non-examples.

## References

* S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Perspectives in Logic,
  Cambridge University Press, 2009, §§III.1, VIII.1.
* D. D. Dzhafarov and C. Mummert, *Reverse Mathematics: Problems, Reductions, and Proofs*,
  Theory and Applications of Computability, Springer, 2022, §§2.8, 5.6.
-/

public section

open scoped Computability

namespace TauCeti.SecondOrderArithmetic

/-- A **jump ideal** is a Turing ideal `S` of sets of naturals that is closed under the Turing
jump. -/
structure IsJumpIdeal (S : Set (Set ℕ)) : Prop extends IsTuringIdeal S where
  /-- A jump ideal is closed under the Turing jump. -/
  jump_mem {X : Set ℕ} : X ∈ S → X.jump ∈ S

/-- Explicit characterization of `IsJumpIdeal`. -/
theorem isJumpIdeal_iff {S : Set (Set ℕ)} :
    IsJumpIdeal S ↔ IsTuringIdeal S ∧ ∀ ⦃X : Set ℕ⦄, X ∈ S → X.jump ∈ S :=
  ⟨fun h => ⟨h.toIsTuringIdeal, fun _ => h.jump_mem⟩, fun ⟨hI, hJ⟩ => ⟨hI, fun hX => hJ hX⟩⟩

namespace IsJumpIdeal

variable {S : Set (Set ℕ)} {X Y : Set ℕ}

/-- A set belongs to a jump ideal if and only if its Turing jump does. -/
@[simp]
theorem jump_mem_iff (hS : IsJumpIdeal S) : X.jump ∈ S ↔ X ∈ S :=
  ⟨fun h => hS.mem_of_turingReducible h (Set.turingReducible_jump X), hS.jump_mem⟩

/-- A set belongs to a jump ideal if and only if its `k`-th iterated jump does. -/
@[simp]
theorem iterate_jump_mem_iff (hS : IsJumpIdeal S) (k : ℕ) : Set.jump^[k] X ∈ S ↔ X ∈ S :=
  Function.iterate_iff (f := Set.jump) (P := (· ∈ S)) (fun _ => hS.jump_mem_iff) k X

/-- Every jump ideal is closed under all finite iterated Turing jumps. -/
theorem iterate_jump_mem (hS : IsJumpIdeal S) (hX : X ∈ S) (k : ℕ) : Set.jump^[k] X ∈ S :=
  (hS.iterate_jump_mem_iff k).2 hX

/-- Every jump ideal contains `∅⁽ᵏ⁾` for every `k : ℕ`. -/
theorem iterate_jump_empty_mem (hS : IsJumpIdeal S) (k : ℕ) : Set.jump^[k] (∅ : Set ℕ) ∈ S :=
  hS.iterate_jump_mem hS.empty_mem k

/-- Every jump ideal contains `ARITH`. -/
theorem ARITH_subset (hS : IsJumpIdeal S) : ARITH ⊆ S :=
  ARITH_subset_of_closed hS.nonempty (fun _ _ => hS.mem_of_turingReducible) (fun _ => hS.jump_mem)

/-- Every jump ideal containing `Y` contains every set that is `Σ⁰ₙ` relative to `Y`. -/
theorem mem_of_isSigma (hS : IsJumpIdeal S) {n : ℕ} (hY : Y ∈ S)
    (hX : TauCeti.ArithmeticalHierarchy.IsSigma Y n (· ∈ X)) : X ∈ S :=
  hS.mem_of_turingReducible (hS.iterate_jump_mem hY n)
    (TauCeti.ArithmeticalHierarchy.isDelta_succ_mem_iff_turingReducible_iterate_jump.1
      hX.delta_succ)

/-- Every jump ideal containing `Y` contains every set that is `Π⁰ₙ` relative to `Y`. -/
theorem mem_of_isPi (hS : IsJumpIdeal S) {n : ℕ} (hY : Y ∈ S)
    (hX : TauCeti.ArithmeticalHierarchy.IsPi Y n (· ∈ X)) : X ∈ S :=
  hS.mem_of_turingReducible (hS.iterate_jump_mem hY n)
    (TauCeti.ArithmeticalHierarchy.isDelta_succ_mem_iff_turingReducible_iterate_jump.1
      hX.delta_succ)

/-- **Every jump ideal is a Scott set**, by the relativized Kleene basis theorem. -/
theorem isScottSet (hS : IsJumpIdeal S) : IsScottSet S where
  toIsTuringIdeal := hS.toIsTuringIdeal
  has_path hT hTS :=
    let ⟨f, hf, hred⟩ := hT.exists_isPath_turingReducible_jump (X := encodeTree _) .rfl
    ⟨f, hf, hS.mem_of_turingReducible (hS.jump_mem hTS) hred⟩

end IsJumpIdeal

/-! ### Examples, closure, minimality, and non-examples -/

/-- The full powerset of `ℕ` is a jump ideal. -/
@[simp]
theorem isJumpIdeal_univ : IsJumpIdeal (Set.univ : Set (Set ℕ)) where
  toIsTuringIdeal := isTuringIdeal_univ
  jump_mem _ := Set.mem_univ _

/-- The intersection of any family of jump ideals is a jump ideal. The empty family has
intersection `Set.univ`, which is a jump ideal too. -/
theorem isJumpIdeal_sInter {𝒮 : Set (Set (Set ℕ))} (h𝒮 : ∀ S ∈ 𝒮, IsJumpIdeal S) :
    IsJumpIdeal (⋂₀ 𝒮) where
  toIsTuringIdeal := isTuringIdeal_sInter fun S hS => (h𝒮 S hS).toIsTuringIdeal
  jump_mem hX := Set.mem_sInter.2 fun S hS => (h𝒮 S hS).jump_mem (Set.mem_sInter.1 hX S hS)

/-- The intersection of an indexed family of jump ideals is a jump ideal. -/
theorem isJumpIdeal_iInter {ι : Sort*} {S : ι → Set (Set ℕ)} (hS : ∀ i, IsJumpIdeal (S i)) :
    IsJumpIdeal (⋂ i, S i) :=
  isJumpIdeal_sInter <| Set.forall_mem_range.2 hS

/-- The intersection of two jump ideals is a jump ideal. -/
theorem isJumpIdeal_inter {S T : Set (Set ℕ)} (hS : IsJumpIdeal S) (hT : IsJumpIdeal T) :
    IsJumpIdeal (S ∩ T) := by
  rw [← Set.sInter_pair]
  refine isJumpIdeal_sInter ?_
  rintro _ (rfl | rfl) <;> assumption

/-- The union of a nonempty collection of jump ideals, directed under inclusion, is a jump
ideal. -/
theorem isJumpIdeal_sUnion_of_directedOn {C : Set (Set (Set ℕ))} (hC : C.Nonempty)
    (hJ : ∀ S ∈ C, IsJumpIdeal S) (hdir : DirectedOn (· ⊆ ·) C) :
    IsJumpIdeal (⋃₀ C) where
  toIsTuringIdeal := isTuringIdeal_sUnion_of_directedOn hC (fun S hSC => (hJ S hSC).toIsTuringIdeal)
    hdir
  jump_mem := by
    rintro X ⟨S, hSC, hXS⟩
    exact ⟨S, hSC, (hJ S hSC).jump_mem hXS⟩

/-- The union of a nonempty directed family of jump ideals is a jump ideal. -/
theorem isJumpIdeal_iUnion_of_directed {ι : Sort*} [Nonempty ι] {S : ι → Set (Set ℕ)}
    (hS : ∀ i, IsJumpIdeal (S i)) (hd : Directed (· ⊆ ·) S) : IsJumpIdeal (⋃ i, S i) where
  toIsTuringIdeal := isTuringIdeal_iUnion_of_directed (fun i => (hS i).toIsTuringIdeal) hd
  jump_mem hX := by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hX
    exact Set.mem_iUnion.2 ⟨i, (hS i).jump_mem hi⟩

/-- The empty collection is not a jump ideal. -/
@[simp]
theorem not_isJumpIdeal_empty : ¬ IsJumpIdeal ∅ :=
  fun h => not_isTuringIdeal_empty h.toIsTuringIdeal

/-- No principal Turing ideal `{Y | Y ≤ᵀ X}` is a jump ideal, since `X' ≰ᵀ X`. -/
theorem not_isJumpIdeal_setOf_turingReducible (X : Set ℕ) :
    ¬ IsJumpIdeal {Y : Set ℕ | Y.oracle ≤ᵀ X.oracle} :=
  fun hS => Set.not_jump_turingReducible X (hS.jump_mem .rfl)

/-- The computable sets `REC` do not form a jump ideal. -/
@[simp]
theorem not_isJumpIdeal_REC : ¬ IsJumpIdeal REC :=
  REC_eq_setOf_turingReducible_empty ▸ not_isJumpIdeal_setOf_turingReducible ∅

/-- The arithmetical sets `ARITH` form a jump ideal. -/
@[simp]
theorem isJumpIdeal_ARITH : IsJumpIdeal ARITH where
  nonempty := nonempty_ARITH
  join_mem := join_mem_ARITH
  mem_of_turingReducible := mem_ARITH_of_turingReducible
  jump_mem := jump_mem_ARITH

/-- `ARITH` is the least jump ideal. -/
theorem isLeast_ARITH : IsLeast {S : Set (Set ℕ) | IsJumpIdeal S} ARITH :=
  ⟨isJumpIdeal_ARITH, fun _ hS => hS.ARITH_subset⟩

/-- The arithmetical sets `ARITH` form a Scott set. -/
@[simp]
theorem isScottSet_ARITH : IsScottSet ARITH :=
  isJumpIdeal_ARITH.isScottSet

end TauCeti.SecondOrderArithmetic
