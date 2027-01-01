/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SecondOrderArithmetic.OmegaModels.Arith
public import TauCeti.SecondOrderArithmetic.OmegaModels.ScottSet

/-!
# Jump ideals

A **jump ideal** is a Turing ideal `S : Set (Set ℕ)` that is closed under the Turing jump:
`X ∈ S → X.jump ∈ S`. Classically, jump ideals are precisely the second-order parts of `ω`-models
of arithmetical comprehension `ACA₀`.

This file defines `TauCeti.SecondOrderArithmetic.IsJumpIdeal` and develops its basic theory:
every jump ideal is closed under finite iterated jumps and relative arithmetical definability, is
a Scott set (by relativized Kleene's basis theorem), and contains `ARITH`. The collection `ARITH`
itself is the least jump ideal, the full powerset `Set.univ` is a jump ideal, and arbitrary
intersections and directed unions of jump ideals are jump ideals, whereas no principal ideal—and in
particular not `REC`—is a jump ideal.

## Main definitions

* `TauCeti.SecondOrderArithmetic.IsJumpIdeal`: a Turing ideal closed under the Turing jump.

## Main results

* `TauCeti.SecondOrderArithmetic.isJumpIdeal_iff`: characterization as a Turing ideal closed
  under `Set.jump`.
* `TauCeti.ReverseMathematics.isJumpIdeal_iff_modelsProblem_tj`: `ω`-model characterization of
  `Problem.tj`.
* `TauCeti.ReverseMathematics.Problem.CodesJump.isJumpIdeal`: every Turing ideal satisfying a
  problem that codes the jump is a jump ideal.
* `TauCeti.ReverseMathematics.modelsProblem_kl_iff_isJumpIdeal`,
  `TauCeti.ReverseMathematics.isJumpIdeal_iff_modelsProblem_kl`: `ω`-model characterization of
  `Problem.kl`.
* `TauCeti.SecondOrderArithmetic.IsJumpIdeal.iterate_jump_mem`,
  `TauCeti.SecondOrderArithmetic.IsJumpIdeal.iterate_jump_mem_iff`: closure under finite iterated
  jumps.
* `TauCeti.SecondOrderArithmetic.IsJumpIdeal.isScottSet`: every jump ideal is a Scott set.
* `TauCeti.SecondOrderArithmetic.IsJumpIdeal.mem_of_isDelta`,
  `TauCeti.SecondOrderArithmetic.IsJumpIdeal.mem_of_isSigma`,
  `TauCeti.SecondOrderArithmetic.IsJumpIdeal.mem_of_isPi`: closure under `Δ⁰ₙ`, `Σ⁰ₙ`, and `Π⁰ₙ`
  definability relative to members.
* `TauCeti.SecondOrderArithmetic.IsJumpIdeal.ARITH_subset`,
  `TauCeti.SecondOrderArithmetic.isJumpIdeal_ARITH`,
  `TauCeti.SecondOrderArithmetic.isLeast_ARITH`,
  `TauCeti.SecondOrderArithmetic.isScottSet_ARITH`: `ARITH` is the least jump ideal, and in
  particular is a Scott set.
* `TauCeti.SecondOrderArithmetic.isJumpIdeal_setOf_exists_turingReducible_iterate_jump`: the
  arithmetical closure of any oracle is a jump ideal.
* `TauCeti.SecondOrderArithmetic.isJumpIdeal_sInter`,
  `TauCeti.SecondOrderArithmetic.isJumpIdeal_iInter`,
  `TauCeti.SecondOrderArithmetic.isJumpIdeal_inter`,
  `TauCeti.SecondOrderArithmetic.isJumpIdeal_sUnion_of_directedOn`,
  `TauCeti.SecondOrderArithmetic.isJumpIdeal_iUnion_of_directed`: closure under intersections and
  directed unions.
* `TauCeti.SecondOrderArithmetic.not_isJumpIdeal_empty`,
  `TauCeti.SecondOrderArithmetic.not_isJumpIdeal_setOf_turingReducible`,
  `TauCeti.SecondOrderArithmetic.not_isJumpIdeal_REC`: negative examples.

## References

* S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Perspectives in Logic,
  Cambridge University Press, 2009, §§III.1, VIII.1.
* D. D. Dzhafarov and C. Mummert, *Reverse Mathematics: Problems, Reductions, and Proofs*,
  Theory and Applications of Computability, Springer, 2022, §§2.8, 5.6.3–5.6.4.
-/

public section

open scoped Computability

namespace TauCeti.SecondOrderArithmetic

/-- A **jump ideal** is a Turing ideal closed under the Turing jump. -/
structure IsJumpIdeal (S : Set (Set ℕ)) : Prop extends IsTuringIdeal S where
  /-- A jump ideal is closed under the Turing jump. -/
  jump_mem {X : Set ℕ} : X ∈ S → X.jump ∈ S

/-- Characterization of `IsJumpIdeal` as a Turing ideal closed under the Turing jump. -/
theorem isJumpIdeal_iff {S : Set (Set ℕ)} :
    IsJumpIdeal S ↔ IsTuringIdeal S ∧ ∀ {X : Set ℕ}, X ∈ S → X.jump ∈ S :=
  ⟨fun h => ⟨h.toIsTuringIdeal, @h.jump_mem⟩, fun ⟨h1, h2⟩ => ⟨h1, @h2⟩⟩

namespace IsJumpIdeal

variable {S : Set (Set ℕ)}

/-- A set belongs to a jump ideal iff its Turing jump does. -/
@[simp]
theorem jump_mem_iff (hS : IsJumpIdeal S) {X : Set ℕ} : X.jump ∈ S ↔ X ∈ S :=
  ⟨fun h => hS.mem_of_turingReducible h (Set.turingReducible_jump X), hS.jump_mem⟩

/-- A jump ideal is closed under every finite iterate of the Turing jump. -/
theorem iterate_jump_mem (hS : IsJumpIdeal S) {X : Set ℕ} (hX : X ∈ S) (n : ℕ) :
    Set.jump^[n] X ∈ S :=
  Set.MapsTo.iterate (fun _ h => hS.jump_mem h) n hX

/-- A set belongs to a jump ideal iff any finite iterate of its Turing jump does. -/
@[simp]
theorem iterate_jump_mem_iff (hS : IsJumpIdeal S) {X : Set ℕ} (n : ℕ) :
    Set.jump^[n] X ∈ S ↔ X ∈ S :=
  Function.iterate_iff (f := Set.jump) (P := (· ∈ S)) (fun _ => hS.jump_mem_iff) n X

/-- Every jump ideal is a Scott set, by relativized Kleene's basis theorem. -/
theorem isScottSet (hS : IsJumpIdeal S) : IsScottSet S where
  toIsTuringIdeal := hS.toIsTuringIdeal
  has_path hT hTS :=
    let ⟨f, hf, hred⟩ := hT.exists_isPath_turingReducible_jump .rfl
    ⟨f, hf, hS.mem_of_turingReducible (hS.jump_mem hTS) hred⟩

/-- A jump ideal containing `Y` contains every set that is `Δ⁰ₙ` relative to `Y`. -/
theorem mem_of_isDelta (hS : IsJumpIdeal S) {X Y : Set ℕ} (hY : Y ∈ S) {n : ℕ}
    (hX : TauCeti.ArithmeticalHierarchy.IsDelta Y n (· ∈ X)) : X ∈ S :=
  hS.mem_of_turingReducible (hS.iterate_jump_mem hY n)
    (TauCeti.ArithmeticalHierarchy.isDelta_succ_mem_iff_turingReducible_iterate_jump.1
      (hX.of_le n.le_succ))

/-- A jump ideal containing `Y` contains every set that is `Σ⁰ₙ` relative to `Y`. -/
theorem mem_of_isSigma (hS : IsJumpIdeal S) {X Y : Set ℕ} (hY : Y ∈ S) {n : ℕ}
    (hX : TauCeti.ArithmeticalHierarchy.IsSigma Y n (· ∈ X)) : X ∈ S :=
  hS.mem_of_isDelta hY hX.delta_succ

/-- A jump ideal containing `Y` contains every set that is `Π⁰ₙ` relative to `Y`. -/
theorem mem_of_isPi (hS : IsJumpIdeal S) {X Y : Set ℕ} (hY : Y ∈ S) {n : ℕ}
    (hX : TauCeti.ArithmeticalHierarchy.IsPi Y n (· ∈ X)) : X ∈ S :=
  hS.mem_of_isDelta hY hX.delta_succ

/-- Every jump ideal contains all arithmetical sets `ARITH`. -/
theorem ARITH_subset (hS : IsJumpIdeal S) : ARITH ⊆ S :=
  ARITH_subset_of_closed hS.nonempty (fun _ _ => hS.mem_of_turingReducible) (fun _ => hS.jump_mem)

end IsJumpIdeal

/-! ### Examples and constructions -/

/-- The full powerset of `ℕ` is a jump ideal. -/
@[simp]
theorem isJumpIdeal_univ : IsJumpIdeal (Set.univ : Set (Set ℕ)) where
  toIsTuringIdeal := isTuringIdeal_univ
  jump_mem _ := Set.mem_univ _

/-- For any oracle `X`, the sets Turing reducible to some finite iterated jump `X⁽ⁿ⁾` form a
jump ideal. -/
theorem isJumpIdeal_setOf_exists_turingReducible_iterate_jump (X : Set ℕ) :
    IsJumpIdeal {Y : Set ℕ | ∃ n : ℕ, Y.oracle ≤ᵀ (Set.jump^[n] X).oracle} where
  toIsTuringIdeal := isTuringIdeal_setOf_exists_turingReducible
    (g := fun n => (Set.jump^[n] X).oracle)
    fun n => Set.turingReducible_iterate_jump_of_le X (Nat.le_succ n)
  jump_mem := by
    rintro Y ⟨n, hn⟩
    exact ⟨n + 1, by
      simpa only [Function.iterate_succ_apply'] using Set.turingReducible_jump_jump hn⟩

/-- The arithmetical sets `ARITH` form a jump ideal. -/
@[simp]
theorem isJumpIdeal_ARITH : IsJumpIdeal ARITH := by
  have h : ARITH = {Y : Set ℕ | ∃ n : ℕ, Y.oracle ≤ᵀ (Set.jump^[n] (∅ : Set ℕ)).oracle} :=
    Set.ext fun _ => mem_ARITH_iff
  exact h ▸ isJumpIdeal_setOf_exists_turingReducible_iterate_jump ∅

/-- `ARITH` is the least jump ideal. -/
theorem isLeast_ARITH : IsLeast {S : Set (Set ℕ) | IsJumpIdeal S} ARITH :=
  ⟨isJumpIdeal_ARITH, fun _ hS => hS.ARITH_subset⟩

/-- The arithmetical sets `ARITH` form a Scott set. -/
@[simp]
theorem isScottSet_ARITH : IsScottSet ARITH :=
  isJumpIdeal_ARITH.isScottSet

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
  toIsTuringIdeal := isTuringIdeal_sUnion_of_directedOn hC
    (fun S h => (hJ S h).toIsTuringIdeal) hdir
  jump_mem := by
    rintro X ⟨S, hSC, hX⟩
    exact ⟨S, hSC, (hJ S hSC).jump_mem hX⟩

/-- The union of a nonempty directed family of jump ideals is a jump ideal. -/
theorem isJumpIdeal_iUnion_of_directed {ι : Sort*} [Nonempty ι] {S : ι → Set (Set ℕ)}
    (hS : ∀ i, IsJumpIdeal (S i)) (hd : Directed (· ⊆ ·) S) :
    IsJumpIdeal (⋃ i, S i) :=
  isJumpIdeal_sUnion_of_directedOn (Set.range_nonempty S) (Set.forall_mem_range.2 hS)
    hd.directedOn_range

/-- The empty collection is not a jump ideal. -/
@[simp]
theorem not_isJumpIdeal_empty : ¬ IsJumpIdeal ∅ := fun h =>
  not_isTuringIdeal_empty h.toIsTuringIdeal

/-- No principal Turing ideal `{Y | Y ≤ᵀ X}` is a jump ideal, since `X' ≰ᵀ X`. -/
@[simp]
theorem not_isJumpIdeal_setOf_turingReducible (X : Set ℕ) :
    ¬ IsJumpIdeal {Y : Set ℕ | Y.oracle ≤ᵀ X.oracle} := fun h =>
  Set.not_jump_turingReducible X (h.jump_mem (TuringReducible.refl _))

/-- The collection `REC` of computable sets is not a jump ideal. -/
@[simp]
theorem not_isJumpIdeal_REC : ¬ IsJumpIdeal REC := by
  rw [REC_eq_setOf_turingReducible_empty]
  exact not_isJumpIdeal_setOf_turingReducible ∅

end TauCeti.SecondOrderArithmetic

namespace TauCeti.ReverseMathematics

open TauCeti.SecondOrderArithmetic

/-- A collection of sets is a jump ideal iff it is a Turing ideal satisfying `Problem.tj`. -/
theorem isJumpIdeal_iff_modelsProblem_tj {S : Set (Set ℕ)} :
    IsJumpIdeal S ↔ IsTuringIdeal S ∧ ModelsProblem S Problem.tj := by
  rw [isJumpIdeal_iff, modelsProblem_tj_iff]

/-- Every Turing ideal satisfying a problem that codes the jump is a jump ideal. -/
theorem Problem.CodesJump.isJumpIdeal {P : Problem} (hP : P.CodesJump) {S : Set (Set ℕ)}
    (hS : IsTuringIdeal S) (h : ModelsProblem S P) : IsJumpIdeal S := by
  refine isJumpIdeal_iff.2 ⟨hS, fun {A} hA => ?_⟩
  obtain ⟨X, hX, hXA, hsol⟩ := Problem.codesJump_iff.1 hP A
  obtain ⟨Y, hY, hYS⟩ := modelsProblem_iff.1 h X hX (hS.mem_of_turingReducible hA hXA)
  exact hS.mem_of_turingReducible (hS.join_mem hYS hA) (hsol Y hY)

/-- A Turing ideal satisfies `Problem.kl` iff it is a jump ideal. -/
theorem modelsProblem_kl_iff_isJumpIdeal {S : Set (Set ℕ)} (hS : IsTuringIdeal S) :
    ModelsProblem S Problem.kl ↔ IsJumpIdeal S := by
  refine ⟨Problem.kl_codesJump.isJumpIdeal hS, fun hJ => modelsProblem_iff.2 fun X hX hXS => ?_⟩
  obtain ⟨T, hT, hfin, rfl⟩ := Problem.mem_instances_kl.1 hX
  obtain ⟨f, hf, hred⟩ :=
    hT.exists_isNatPath_turingReducible_jump_jump hfin (TuringReducible.refl _)
  exact ⟨encodeNatPath f, Problem.encodeNatPath_mem_solutions_kl.2 ⟨hT, hfin, hf⟩,
    hJ.mem_of_turingReducible (hJ.jump_mem (hJ.jump_mem hXS)) hred⟩

/-- A collection of sets is a jump ideal iff it is a Turing ideal satisfying `Problem.kl`. -/
theorem isJumpIdeal_iff_modelsProblem_kl {S : Set (Set ℕ)} :
    IsJumpIdeal S ↔ IsTuringIdeal S ∧ ModelsProblem S Problem.kl :=
  ⟨fun h => ⟨h.toIsTuringIdeal, (modelsProblem_kl_iff_isJumpIdeal h.toIsTuringIdeal).2 h⟩,
   fun ⟨hT, hK⟩ => (modelsProblem_kl_iff_isJumpIdeal hT).1 hK⟩

end TauCeti.ReverseMathematics
