/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.Hierarchy.Basic
public import TauCeti.Computability.Jump.Basic
public import TauCeti.SecondOrderArithmetic.OmegaModels.ScottSet
import TauCeti.Computability.Hierarchy.Post
import TauCeti.Computability.Tree.KleeneBasis

/-!
# Jump ideals and the arithmetical sets

A **jump ideal** is a Turing ideal `S : Set (Set ℕ)` closed under the Turing jump `Set.jump`.
Equivalently, jump ideals are the second-order parts of `ω`-models of `ACA₀`.

By Kleene's basis theorem relative to `X`
(`TauCeti.Computability.exists_leftmost_isBranch_turingReducible_jump` in
`TauCeti.Computability.Tree.KleeneBasis`), every infinite `X`-computable binary tree admits an
`X.jump`-computable leftmost infinite branch, so every jump ideal is a Scott set. The collection
`ARITH` of sets Turing reducible to some finite iterate `Set.jump^[n] ∅` coincides with the
arithmetical sets (`∃ n, IsSigma ∅ n (· ∈ X)`) by Post's theorem and is the unique minimum jump
ideal. We also record the standard non-closure checks: the `ω`-jump lies outside `ARITH`, and no
principal Turing ideal `{Y | Y ≤_T X}` is a jump ideal.

## Main definitions

* `TauCeti.SecondOrderArithmetic.IsJumpIdeal`: Turing ideals closed under `Set.jump`.
* `TauCeti.SecondOrderArithmetic.ARITH`: the collection of arithmetical subsets of `ℕ`.

## Main results

* `TauCeti.SecondOrderArithmetic.IsJumpIdeal.iterate_jump_mem`: closure under finite iterated
  jumps.
* `TauCeti.SecondOrderArithmetic.isScottSet_of_isJumpIdeal`: every jump ideal is a Scott set.
* `TauCeti.SecondOrderArithmetic.mem_ARITH_iff_exists_isSigma`: Post's characterization of `ARITH`.
* `TauCeti.SecondOrderArithmetic.isJumpIdeal_ARITH`,
  `TauCeti.SecondOrderArithmetic.ARITH_subset_of_isJumpIdeal`: `ARITH` is the unique minimum
  jump ideal.
* `TauCeti.SecondOrderArithmetic.omegaJump_empty_notMem_ARITH`,
  `TauCeti.SecondOrderArithmetic.not_isJumpIdeal_turingReducible`: separation witnesses.

## References

* S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Cambridge University Press,
  2009, §§III.1, VIII.1.
* D. D. Dzhafarov and C. Mummert, *Reverse Mathematics: Problems, Reductions, and Proofs*,
  Springer, 2022, §§2.8.17, 5.6.3–5.6.4, 5.6.9.
-/

public section

namespace TauCeti.SecondOrderArithmetic

open TauCeti.ArithmeticalHierarchy

/-- A **jump ideal**: a Turing ideal closed under the Turing jump [S, VIII.1; DM, 5.6.3]. -/
structure IsJumpIdeal (S : Set (Set ℕ)) : Prop extends IsTuringIdeal S where
  /-- A jump ideal is closed under the Turing jump. -/
  jump_mem : ∀ {X}, X ∈ S → X.jump ∈ S

/-- Every jump ideal is closed under all finite iterates of the Turing jump. -/
theorem IsJumpIdeal.iterate_jump_mem {S : Set (Set ℕ)} (hS : IsJumpIdeal S) {X : Set ℕ}
    (hX : X ∈ S) (n : ℕ) : Set.jump^[n] X ∈ S := by
  have hmaps : Set.MapsTo Set.jump S S := fun _ h => hS.jump_mem h
  exact hmaps.iterate n hX

/-- Every jump ideal is a Scott set [DM, 5.6.3]. -/
theorem isScottSet_of_isJumpIdeal {S : Set (Set ℕ)} (hS : IsJumpIdeal S) : IsScottSet S where
  toIsTuringIdeal := hS.toIsTuringIdeal
  has_path _ hT hTS :=
    let ⟨f, hfT, _, hfJ⟩ :=
      TauCeti.Computability.exists_leftmost_isBranch_turingReducible_jump hT .rfl
    ⟨f, hfT, hS.downward (hS.jump_mem hTS) hfJ⟩

/-! ### Constructions and the arithmetical sets `ARITH` -/

/-- The intersection of any family of jump ideals is a jump ideal. -/
theorem isJumpIdeal_sInter {ℱ : Set (Set (Set ℕ))} (h : ∀ S ∈ ℱ, IsJumpIdeal S) :
    IsJumpIdeal (⋂₀ ℱ) where
  toIsTuringIdeal := isTuringIdeal_sInter fun S hS => (h S hS).toIsTuringIdeal
  jump_mem hX S hS := (h S hS).jump_mem (hX S hS)

/-- The full powerset `Set.univ` of `ℕ` is a jump ideal. -/
theorem isJumpIdeal_univ : IsJumpIdeal Set.univ where
  toIsTuringIdeal := isTuringIdeal_univ
  jump_mem _ := Set.mem_univ _

/-- The collection `ARITH` of all arithmetical subsets of `ℕ` [S, VIII.1.11; DM, 5.6.4]. -/
def ARITH : Set (Set ℕ) :=
  {X : Set ℕ | ∃ n : ℕ, TuringReducible X.oracle (Set.jump^[n] ∅).oracle}

/-- Membership in `ARITH` means Turing reducibility to some finite jump of `∅`. -/
@[simp]
theorem mem_ARITH {X : Set ℕ} :
    X ∈ ARITH ↔ ∃ n : ℕ, TuringReducible X.oracle (Set.jump^[n] ∅).oracle :=
  Iff.rfl

/-- By Post's theorem, `ARITH` consists precisely of the sets in the arithmetical hierarchy over
`∅` [S, III.1, VIII.1.11; DM, 5.6.4]. -/
theorem mem_ARITH_iff_exists_isSigma {X : Set ℕ} :
    X ∈ ARITH ↔ ∃ n : ℕ, IsSigma ∅ n (· ∈ X) := by
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n + 1, (isDelta_iff.1 (isDelta_succ_mem_iff_turingReducible_iterate_jump.2 hn)).1⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, isDelta_succ_mem_iff_turingReducible_iterate_jump.1 hn.delta_succ⟩

/-- `ARITH` equals `{X | ∃ n, IsSigma ∅ n (· ∈ X)}` [S, VIII.1.11; DM, 5.6.4]. -/
theorem ARITH_eq_setOf_exists_isSigma :
    ARITH = {X : Set ℕ | ∃ n : ℕ, IsSigma ∅ n (· ∈ X)} :=
  Set.ext fun _ => mem_ARITH_iff_exists_isSigma

/-- The arithmetical sets `ARITH` form a jump ideal [S, VIII.1.11; DM, 5.6.4]. -/
theorem isJumpIdeal_ARITH : IsJumpIdeal ARITH where
  toIsTuringIdeal := isTuringIdeal_setOf_exists_turingReducible fun i =>
    Set.turingReducible_iterate_jump_of_le ∅ i.le_succ
  jump_mem := by
    rintro X ⟨n, hn⟩
    refine ⟨n + 1, ?_⟩
    rw [Function.iterate_succ_apply']
    exact Set.turingReducible_jump_jump hn

/-- `ARITH` is contained in every jump ideal [S, VIII.1.11; DM, 5.6.4]. -/
theorem ARITH_subset_of_isJumpIdeal {S : Set (Set ℕ)} (hS : IsJumpIdeal S) : ARITH ⊆ S := by
  rintro X ⟨n, hn⟩
  exact hS.downward (hS.iterate_jump_mem hS.empty_mem n) hn

/-- The arithmetical sets `ARITH` form a Scott set. -/
theorem isScottSet_ARITH : IsScottSet ARITH :=
  isScottSet_of_isJumpIdeal isJumpIdeal_ARITH

/-! ### Separation checks -/

/-- Every finite jump of `∅` belongs to `ARITH` [DM, 5.6.9]. -/
theorem iterate_jump_empty_mem_ARITH (n : ℕ) : Set.jump^[n] (∅ : Set ℕ) ∈ ARITH :=
  ⟨n, .rfl⟩

/-- The `ω`-jump `{⟨n, x⟩ | x ∈ ∅⁽ⁿ⁾}` is not arithmetical [DM, 5.6.9]. -/
theorem omegaJump_empty_notMem_ARITH :
    {p : ℕ | p.unpair.2 ∈ Set.jump^[p.unpair.1] (∅ : Set ℕ)} ∉ ARITH := by
  rintro ⟨n, hn⟩
  have hred : TuringReducible (Set.jump^[n + 1] (∅ : Set ℕ)).oracle
      {p : ℕ | p.unpair.2 ∈ Set.jump^[p.unpair.1] (∅ : Set ℕ)}.oracle :=
    ManyOneReducible.turingReducible_oracle
      ⟨fun x => Nat.pair (n + 1) x,
        (Primrec₂.natPair.comp (Primrec.const (n + 1)) Primrec.id).to_comp,
        fun x => by simp⟩
  exact Set.not_iterate_jump_turingReducible_of_lt ∅ n.lt_succ_self (hred.trans hn)

/-- No principal Turing ideal `{Y | Y ≤_T X}` is a jump ideal. -/
theorem not_isJumpIdeal_turingReducible (X : Set ℕ) :
    ¬IsJumpIdeal {Y : Set ℕ | TuringReducible Y.oracle X.oracle} :=
  fun h => Set.not_jump_turingReducible X (h.jump_mem .rfl)

end TauCeti.SecondOrderArithmetic
