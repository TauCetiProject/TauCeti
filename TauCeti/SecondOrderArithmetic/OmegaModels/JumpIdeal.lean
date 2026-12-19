/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.Hierarchy.Basic
public import TauCeti.Computability.Jump.Iterate
public import TauCeti.SecondOrderArithmetic.OmegaModels.ScottSet
import TauCeti.Computability.Hierarchy.Post
import TauCeti.Computability.KleeneBasis

/-!
# Jump ideals and the minimum `ω`-model `ARITH`

This file defines **jump ideals** (`TauCeti.SecondOrderArithmetic.IsJumpIdeal`) as Turing ideals
closed under the Turing jump, proves that every jump ideal is a Scott set (via Kleene's basis
theorem for the leftmost branch of an infinite binary tree) and that arbitrary intersections of
jump ideals are jump ideals, defines the collection `ARITH` of arithmetical sets (and
`arithModel`), shows that `ARITH` is the least jump ideal, characterizes `ARITH` via Post's theorem
(`IsDelta`, `IsSigma`, `IsPi`), and proves the standard separations `REC ⊂ ARITH ⊂ Set.univ` (via
`(∅ : Set ℕ).omegaJump`) and `¬IsJumpIdeal A.principalTuringIdeal`.

## Main definitions

* `TauCeti.SecondOrderArithmetic.IsJumpIdeal`: a Turing ideal closed under `Set.jump`.
* `TauCeti.SecondOrderArithmetic.ARITH`: the collection of sets Turing reducible to some finite
  iterated jump `(Set.jump^[n] ∅)`.
* `TauCeti.SecondOrderArithmetic.arithModel`: the `ω`-model `(ℕ, ARITH)`.

## Main results

* `TauCeti.SecondOrderArithmetic.IsJumpIdeal.isScottSet`: every jump ideal is a Scott set.
* `Set.not_isJumpIdeal_principalTuringIdeal`: no principal Turing ideal is a jump ideal.
* `TauCeti.SecondOrderArithmetic.isJumpIdeal_ARITH`,
  `TauCeti.SecondOrderArithmetic.ARITH_subset_of_isJumpIdeal`,
  `TauCeti.SecondOrderArithmetic.isLeast_ARITH_isJumpIdeal`: `ARITH` is the least jump ideal.
* `TauCeti.SecondOrderArithmetic.mem_ARITH_iff_exists_isDelta`,
  `TauCeti.SecondOrderArithmetic.mem_ARITH_iff_exists_isSigma`,
  `TauCeti.SecondOrderArithmetic.mem_ARITH_iff_exists_isPi`: characterization of `ARITH` as the
  arithmetical subsets of `ℕ` via Post's theorem.
* `TauCeti.SecondOrderArithmetic.omegaJump_empty_notMem_ARITH`,
  `TauCeti.SecondOrderArithmetic.REC_ssubset_ARITH`,
  `TauCeti.SecondOrderArithmetic.ARITH_ssubset_univ`: strict inclusions `REC ⊂ ARITH ⊂ Set.univ`.

## References

* S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Perspectives in Logic,
  Cambridge University Press, 2009, §§III.1, VIII.1.
* D. D. Dzhafarov and C. Mummert, *Reverse Mathematics: Problems, Reductions, and Proofs*,
  Springer, 2022, §§5.6.3–5.6.4, 5.6.9.
-/

public section

namespace TauCeti.SecondOrderArithmetic

/-- A **jump ideal**: a Turing ideal closed under the Turing jump [S, VIII.1; DM, 5.6.3]. -/
structure IsJumpIdeal (S : Set (Set ℕ)) : Prop extends IsTuringIdeal S where
  /-- A jump ideal is closed under the Turing jump. -/
  jump_mem : ∀ {X : Set ℕ}, X ∈ S → X.jump ∈ S

/-- Unfolding `IsJumpIdeal`. -/
theorem isJumpIdeal_iff {S : Set (Set ℕ)} :
    IsJumpIdeal S ↔ IsTuringIdeal S ∧ ∀ {X : Set ℕ}, X ∈ S → X.jump ∈ S :=
  ⟨fun h => ⟨h.toIsTuringIdeal, h.jump_mem⟩, fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩

namespace IsJumpIdeal

variable {S : Set (Set ℕ)} (hS : IsJumpIdeal S)

include hS

/-- Every jump ideal is closed under all finite iterated jumps `Set.jump^[n] X`. -/
theorem iterate_jump_mem {X : Set ℕ} (hX : X ∈ S) (n : ℕ) : Set.jump^[n] X ∈ S := by
  induction n with
  | zero => simpa using hX
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact hS.jump_mem ih

/-- Every jump ideal is a Scott set, by Kleene's basis theorem for the leftmost branch of an
infinite binary tree [DM, 2.8.17, 5.6.3]. -/
theorem isScottSet : IsScottSet S :=
  ⟨hS.toIsTuringIdeal, fun T hT hTS =>
    ⟨Descriptive.Tree.leftmostBranch T, Descriptive.Tree.isBranch_leftmostBranch hT,
      hS.downward (hS.jump_mem hTS) (Descriptive.Tree.turingReducible_leftmostBranch_jump T)⟩⟩

end IsJumpIdeal

/-- `Set.univ` is a jump ideal. -/
theorem isJumpIdeal_univ : IsJumpIdeal Set.univ :=
  ⟨isTuringIdeal_univ, fun _ => Set.mem_univ _⟩

/-- The intersection of any family of jump ideals is a jump ideal. -/
theorem isJumpIdeal_sInter {ℱ : Set (Set (Set ℕ))} (hℱ : ∀ S ∈ ℱ, IsJumpIdeal S) :
    IsJumpIdeal (⋂₀ ℱ) :=
  ⟨isTuringIdeal_sInter fun S hS => (hℱ S hS).toIsTuringIdeal,
    fun hX => Set.mem_sInter.2 fun S hS =>
      (hℱ S hS).jump_mem (Set.mem_sInter.1 hX S hS)⟩

/-- The indexed intersection of any family of jump ideals is a jump ideal. -/
theorem isJumpIdeal_iInter {ι : Type*} {S : ι → Set (Set ℕ)}
    (hS : ∀ i, IsJumpIdeal (S i)) : IsJumpIdeal (⋂ i, S i) :=
  Set.sInter_range S ▸ isJumpIdeal_sInter (Set.forall_mem_range.2 hS)

end TauCeti.SecondOrderArithmetic

namespace Set

open TauCeti.SecondOrderArithmetic

/-- No principal Turing ideal `{Y | Y ≤_T A}` is a jump ideal. -/
theorem not_isJumpIdeal_principalTuringIdeal (A : Set ℕ) :
    ¬IsJumpIdeal A.principalTuringIdeal := fun h =>
  Set.not_jump_turingReducible A
    (Set.mem_principalTuringIdeal.1 (h.jump_mem A.self_mem_principalTuringIdeal))

end Set

namespace TauCeti.SecondOrderArithmetic

/-! ### The minimum jump ideal `ARITH` and `arithModel` -/

/-- The collection `ARITH` of all arithmetical sets of natural numbers [S, VIII.1.11; DM, 5.6.4]. -/
def ARITH : Set (Set ℕ) :=
  {X : Set ℕ | ∃ n : ℕ, TuringReducible X.oracle (Set.jump^[n] ∅).oracle}

/-- Membership in `ARITH` is Turing reducibility to some finite iterated jump of `∅`. -/
@[simp]
theorem mem_ARITH {X : Set ℕ} :
    X ∈ ARITH ↔ ∃ n : ℕ, TuringReducible X.oracle (Set.jump^[n] ∅).oracle :=
  Iff.rfl

/-- `ARITH` is the union of the principal Turing ideals of finite iterated jumps of `∅`. -/
theorem ARITH_eq_iUnion_principalTuringIdeal :
    ARITH = ⋃ n : ℕ, (Set.jump^[n] ∅).principalTuringIdeal := by
  ext X
  simp

/-- Every finite iterated jump of `∅` belongs to `ARITH`. -/
theorem iterate_jump_empty_mem_ARITH (n : ℕ) : Set.jump^[n] ∅ ∈ ARITH :=
  ⟨n, TuringReducible.refl _⟩

/-- The arithmetical sets `ARITH` form a jump ideal [S, VIII.1.11; DM, 5.6.4]. -/
theorem isJumpIdeal_ARITH : IsJumpIdeal ARITH := by
  refine ⟨?_, ?_⟩
  · rw [ARITH_eq_iUnion_principalTuringIdeal]
    exact isTuringIdeal_iUnion_principalTuringIdeal_of_step fun n =>
      Set.turingReducible_iterate_jump_of_le ∅ n.le_succ
  · rintro X ⟨n, hn⟩
    refine ⟨n + 1, ?_⟩
    rw [Function.iterate_succ_apply']
    exact Set.turingReducible_jump_jump hn

/-- `ARITH` is contained in every jump ideal [S, VIII.1.11; DM, 5.6.4]. -/
theorem ARITH_subset_of_isJumpIdeal {S : Set (Set ℕ)} (hS : IsJumpIdeal S) : ARITH ⊆ S := by
  rintro X ⟨n, hn⟩
  exact hS.downward (hS.iterate_jump_mem hS.empty_mem n) hn

/-- `ARITH` is the unique minimum jump ideal. -/
theorem isLeast_ARITH_isJumpIdeal : IsLeast {S : Set (Set ℕ) | IsJumpIdeal S} ARITH :=
  ⟨isJumpIdeal_ARITH, fun _ hS => ARITH_subset_of_isJumpIdeal hS⟩

/-- Every computable set is arithmetical. -/
theorem REC_subset_ARITH : REC ⊆ ARITH :=
  REC_subset_of_isTuringIdeal isJumpIdeal_ARITH.toIsTuringIdeal

/-- `REC` is strictly contained in `ARITH`. -/
theorem REC_ssubset_ARITH : REC ⊂ ARITH :=
  ⟨REC_subset_ARITH, fun h => Set.not_computablePred_mem_jump ∅
    (mem_REC.1 (h (by simpa using iterate_jump_empty_mem_ARITH 1)))⟩

/-- `X ∈ ARITH` iff `X` is `Δ⁰ₙ` for some `n` [S, III.1; DM, 5.6.4]. -/
theorem mem_ARITH_iff_exists_isDelta {X : Set ℕ} :
    X ∈ ARITH ↔ ∃ n : ℕ, ArithmeticalHierarchy.IsDelta ∅ n (· ∈ X) := by
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n + 1, ArithmeticalHierarchy.isDelta_succ_mem_iff_turingReducible_iterate_jump.2 hn⟩
  · rintro ⟨_ | n, hn⟩
    · refine ⟨0, ?_⟩
      simpa [ArithmeticalHierarchy.isSigma_zero_mem_iff_turingReducible] using hn
    · exact ⟨n, ArithmeticalHierarchy.isDelta_succ_mem_iff_turingReducible_iterate_jump.1 hn⟩

/-- `X ∈ ARITH` iff `X` is `Σ⁰ₙ` for some `n` (Post's theorem) [S, III.1; DM, 5.6.4]. -/
theorem mem_ARITH_iff_exists_isSigma {X : Set ℕ} :
    X ∈ ARITH ↔ ∃ n : ℕ, ArithmeticalHierarchy.IsSigma ∅ n (· ∈ X) :=
  mem_ARITH_iff_exists_isDelta.trans
    ⟨fun ⟨n, hn⟩ => ⟨n, (ArithmeticalHierarchy.isDelta_iff.1 hn).1⟩,
      fun ⟨n, hn⟩ => ⟨n + 1, hn.delta_succ⟩⟩

/-- `X ∈ ARITH` iff `X` is `Π⁰ₙ` for some `n` [S, III.1; DM, 5.6.4]. -/
theorem mem_ARITH_iff_exists_isPi {X : Set ℕ} :
    X ∈ ARITH ↔ ∃ n : ℕ, ArithmeticalHierarchy.IsPi ∅ n (· ∈ X) :=
  mem_ARITH_iff_exists_isDelta.trans
    ⟨fun ⟨n, hn⟩ => ⟨n, (ArithmeticalHierarchy.isDelta_iff.1 hn).2⟩,
      fun ⟨n, hn⟩ => ⟨n + 1, hn.delta_succ⟩⟩

/-- The `ω`-jump of `∅` is not arithmetical [DM, 5.6.9]. -/
theorem omegaJump_empty_notMem_ARITH : (∅ : Set ℕ).omegaJump ∉ ARITH := by
  rintro ⟨n, hn⟩
  exact Set.not_omegaJump_turingReducible_iterate_jump ∅ n hn

/-- `ARITH` is strictly contained in `Set.univ`. -/
theorem ARITH_ssubset_univ : ARITH ⊂ Set.univ :=
  ⟨Set.subset_univ _, fun h => omegaJump_empty_notMem_ARITH (h (Set.mem_univ _))⟩

/-- The minimum `ω`-model `(ℕ, ARITH)` of `ACA₀` [S, VIII.1.11]. -/
def arithModel : SecondOrder.Model ℕ :=
  omegaModel ARITH isJumpIdeal_ARITH.nonempty

/-- Unfolding lemma for `arithModel`. -/
theorem arithModel_def : arithModel = omegaModel ARITH isJumpIdeal_ARITH.nonempty :=
  (rfl)

/-- The second-order universe of `arithModel` is `ARITH`. -/
@[simp]
theorem sets_arithModel : arithModel.sets = ARITH :=
  sets_omegaModel ARITH isJumpIdeal_ARITH.nonempty

end TauCeti.SecondOrderArithmetic
