/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.Hierarchy.Post
public import TauCeti.Computability.Join
public import TauCeti.Computability.Jump.Omega
public import TauCeti.SecondOrderArithmetic.OmegaModels.Basic

/-!
# The arithmetical sets `ARITH`

This file defines `ARITH`, the collection of all arithmetical subsets of `ℕ` (those Turing
reducible to some finite iterated jump `∅⁽ⁿ⁾`), together with its `ω`-model `arithModel`.

Using relativized Post's theorem (`TauCeti.Computability.Hierarchy.Post`), `ARITH` is identified
with the union of the unrelativized arithmetical pointclasses `Δ⁰ₙ`, `Σ⁰ₙ`, and `Π⁰ₙ`. It is
closed downward under Turing reducibility and under parity joins, Turing jumps, finite iterated
jumps, and Boolean operations; it is contained in every nonempty collection closed downward under
Turing reducibility and under the Turing jump. Finally, `ARITH` is countable, not principal in the
Turing order, and strictly contained in `Set.univ` because no `ω`-jump `Z.omegaJump` belongs to
`ARITH`.

## Main definitions

* `TauCeti.SecondOrderArithmetic.ARITH`: the collection of arithmetical subsets of `ℕ`.
* `TauCeti.SecondOrderArithmetic.arithModel`: the `ω`-model `(ℕ, ARITH)`.

## Main results

* `TauCeti.SecondOrderArithmetic.mem_ARITH_iff_exists_isDelta`,
  `mem_ARITH_iff_exists_isSigma`, `mem_ARITH_iff_exists_isPi` (and their `ARITH = {…}` forms):
  identifications with the arithmetical hierarchy via Post's theorem.
* `TauCeti.SecondOrderArithmetic.join_mem_ARITH_iff`, `jump_mem_ARITH_iff`,
  `iterate_jump_mem_ARITH_iff`, `compl_mem_ARITH_iff`: closure properties.
* `TauCeti.SecondOrderArithmetic.ARITH_subset_of_closed`: minimality among nonempty families
  closed downward under Turing reducibility and under the Turing jump.
* `TauCeti.SecondOrderArithmetic.turingReducible_omegaJump_empty_of_mem_ARITH`,
  `omegaJump_not_mem_ARITH`, `ARITH_ssubset_univ`, `ARITH_ne_setOf_turingReducible`,
  `countable_ARITH`: upper bound by `∅⁽ω⁾`, exclusion of every `ω`-jump, non-principality, and
  countability.

## References

* S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Perspectives in Logic,
  Cambridge University Press, 2009, §§III.1, VIII.1.11.
* D. D. Dzhafarov and C. Mummert, *Reverse Mathematics: Problems, Reductions, and Proofs*,
  Springer, 2022, §§5.6.4, 5.6.9.
-/

public section

namespace TauCeti.SecondOrderArithmetic

open TauCeti.ArithmeticalHierarchy

/-- The collection `ARITH` of all arithmetical subsets of `ℕ`: sets Turing reducible to some
finite iterated jump `∅⁽ⁿ⁾` [S, III.1, VIII.1.11; DM, 5.6.4]. -/
def ARITH : Set (Set ℕ) :=
  {X : Set ℕ | ∃ n : ℕ, TuringReducible X.oracle (Set.jump^[n] (∅ : Set ℕ)).oracle}

/-- `X ∈ ARITH` iff `X ≤_T ∅⁽ⁿ⁾` for some `n : ℕ`. -/
theorem mem_ARITH_iff {X : Set ℕ} :
    X ∈ ARITH ↔ ∃ n : ℕ, TuringReducible X.oracle (Set.jump^[n] (∅ : Set ℕ)).oracle :=
  Iff.rfl

/-- `∅` belongs to `ARITH`. -/
@[simp]
theorem empty_mem_ARITH : (∅ : Set ℕ) ∈ ARITH :=
  ⟨0, .rfl⟩

/-- `ARITH` is nonempty. -/
theorem nonempty_ARITH : ARITH.Nonempty :=
  ⟨∅, empty_mem_ARITH⟩

/-- The `ω`-model `(ℕ, ARITH)` of all arithmetical subsets of `ℕ`. -/
def arithModel : SecondOrder.Model ℕ :=
  omegaModel ARITH nonempty_ARITH

theorem arithModel_def : arithModel = omegaModel ARITH nonempty_ARITH :=
  (rfl)

@[simp]
theorem sets_arithModel : arithModel.sets = ARITH :=
  sets_omegaModel ARITH nonempty_ARITH

theorem mem_sets_arithModel {X : Set ℕ} : X ∈ arithModel.sets ↔ X ∈ ARITH :=
  mem_sets_omegaModel ARITH nonempty_ARITH

/-- Every finite iterated jump `∅⁽ⁿ⁾` belongs to `ARITH`. -/
theorem iterate_jump_empty_mem_ARITH (n : ℕ) : Set.jump^[n] (∅ : Set ℕ) ∈ ARITH :=
  ⟨n, .rfl⟩

/-- Every computable set belongs to `ARITH`. -/
theorem mem_ARITH_of_computablePred {X : Set ℕ} (hX : ComputablePred (· ∈ X)) : X ∈ ARITH :=
  ⟨0, (Set.turingReducible_empty_iff X).2 hX⟩

/-- `ARITH` is closed downward under Turing reducibility. -/
theorem mem_ARITH_of_turingReducible {X Y : Set ℕ} (hY : Y ∈ ARITH)
    (hXY : TuringReducible X.oracle Y.oracle) : X ∈ ARITH :=
  let ⟨n, hn⟩ := hY
  ⟨n, hXY.trans hn⟩

/-- Membership in `ARITH` is invariant under Turing equivalence. -/
theorem mem_ARITH_iff_of_turingEquivalent {X Y : Set ℕ}
    (hXY : TuringEquivalent X.oracle Y.oracle) : X ∈ ARITH ↔ Y ∈ ARITH :=
  ⟨fun h => mem_ARITH_of_turingReducible h hXY.2, fun h => mem_ARITH_of_turingReducible h hXY.1⟩

/-- `ARITH` is closed under parity joins. -/
theorem join_mem_ARITH {X Y : Set ℕ} (hX : X ∈ ARITH) (hY : Y ∈ ARITH) : X.join Y ∈ ARITH := by
  obtain ⟨m, hm⟩ := hX
  obtain ⟨n, hn⟩ := hY
  refine ⟨max m n, Set.join_turingReducible ?_ ?_⟩
  · exact hm.trans (Set.turingReducible_iterate_jump_of_le ∅ (le_max_left m n))
  · exact hn.trans (Set.turingReducible_iterate_jump_of_le ∅ (le_max_right m n))

/-- A parity join belongs to `ARITH` iff both components do. -/
@[simp]
theorem join_mem_ARITH_iff {X Y : Set ℕ} : X.join Y ∈ ARITH ↔ X ∈ ARITH ∧ Y ∈ ARITH :=
  ⟨fun h => ⟨mem_ARITH_of_turingReducible h Set.turingReducible_join_left,
      mem_ARITH_of_turingReducible h Set.turingReducible_join_right⟩,
    fun h => join_mem_ARITH h.1 h.2⟩

/-- `ARITH` is closed under the Turing jump. -/
theorem jump_mem_ARITH {X : Set ℕ} (hX : X ∈ ARITH) : X.jump ∈ ARITH := by
  obtain ⟨n, hn⟩ := hX
  exact ⟨n + 1, by
    rw [Function.iterate_succ_apply']
    exact Set.turingReducible_jump_jump hn⟩

/-- `X.jump ∈ ARITH` iff `X ∈ ARITH`. -/
@[simp]
theorem jump_mem_ARITH_iff {X : Set ℕ} : X.jump ∈ ARITH ↔ X ∈ ARITH :=
  ⟨fun h => mem_ARITH_of_turingReducible h (Set.turingReducible_jump X), jump_mem_ARITH⟩

/-- `X⁽ᵏ⁾ ∈ ARITH` iff `X ∈ ARITH`. -/
@[simp]
theorem iterate_jump_mem_ARITH_iff {X : Set ℕ} (k : ℕ) : Set.jump^[k] X ∈ ARITH ↔ X ∈ ARITH := by
  constructor
  · intro h
    exact mem_ARITH_of_turingReducible h (Set.turingReducible_iterate_jump_of_le X (Nat.zero_le k))
  · rintro ⟨n, hn⟩
    refine ⟨k + n, ?_⟩
    rw [Function.iterate_add_apply]
    exact Set.turingReducible_iterate_jump_iterate_jump hn k

/-- `Xᶜ ∈ ARITH` iff `X ∈ ARITH`. -/
@[simp]
theorem compl_mem_ARITH_iff {X : Set ℕ} : Xᶜ ∈ ARITH ↔ X ∈ ARITH :=
  mem_ARITH_iff_of_turingEquivalent (Set.oracle_compl_turingEquivalent X)

/-- `Set.univ` belongs to `ARITH`. -/
@[simp]
theorem univ_mem_ARITH : (Set.univ : Set ℕ) ∈ ARITH := by
  simpa using compl_mem_ARITH_iff.2 empty_mem_ARITH

/-- `ARITH` is closed under binary union. -/
theorem union_mem_ARITH {X Y : Set ℕ} (hX : X ∈ ARITH) (hY : Y ∈ ARITH) : X ∪ Y ∈ ARITH :=
  mem_ARITH_of_turingReducible (join_mem_ARITH hX hY) Set.union_turingReducible_join

/-- `ARITH` is closed under binary intersection. -/
theorem inter_mem_ARITH {X Y : Set ℕ} (hX : X ∈ ARITH) (hY : Y ∈ ARITH) : X ∩ Y ∈ ARITH := by
  simpa [Set.compl_union] using
    compl_mem_ARITH_iff.2 (union_mem_ARITH (compl_mem_ARITH_iff.2 hX) (compl_mem_ARITH_iff.2 hY))

/-- By Post's theorem, `X ∈ ARITH` iff `X` is `Δ⁰ₙ` for some `n : ℕ`. -/
theorem mem_ARITH_iff_exists_isDelta {X : Set ℕ} :
    X ∈ ARITH ↔ ∃ n : ℕ, IsDelta ∅ n (· ∈ X) := by
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n + 1, isDelta_succ_mem_iff_turingReducible_iterate_jump.2 hn⟩
  · rintro ⟨n, hn⟩
    cases n with
    | zero =>
      exact ⟨0, isSigma_zero_mem_iff_turingReducible.1 (isDelta_zero_iff.1 hn)⟩
    | succ k =>
      exact ⟨k, isDelta_succ_mem_iff_turingReducible_iterate_jump.1 hn⟩

/-- By Post's theorem, `X ∈ ARITH` iff `X` is `Σ⁰ₙ` for some `n : ℕ`. -/
theorem mem_ARITH_iff_exists_isSigma {X : Set ℕ} :
    X ∈ ARITH ↔ ∃ n : ℕ, IsSigma ∅ n (· ∈ X) :=
  mem_ARITH_iff_exists_isDelta.trans
    ⟨fun ⟨n, hn⟩ => ⟨n, (isDelta_iff.1 hn).1⟩, fun ⟨n, hn⟩ => ⟨n + 1, hn.delta_succ⟩⟩

/-- By Post's theorem, `X ∈ ARITH` iff `X` is `Π⁰ₙ` for some `n : ℕ`. -/
theorem mem_ARITH_iff_exists_isPi {X : Set ℕ} :
    X ∈ ARITH ↔ ∃ n : ℕ, IsPi ∅ n (· ∈ X) :=
  mem_ARITH_iff_exists_isDelta.trans
    ⟨fun ⟨n, hn⟩ => ⟨n, (isDelta_iff.1 hn).2⟩, fun ⟨n, hn⟩ => ⟨n + 1, hn.delta_succ⟩⟩

/-- `ARITH` equals the collection of all `Δ⁰ₙ` sets across all `n : ℕ`. -/
theorem ARITH_eq_setOf_exists_isDelta :
    ARITH = {X : Set ℕ | ∃ n : ℕ, IsDelta ∅ n (· ∈ X)} :=
  Set.ext fun _ => mem_ARITH_iff_exists_isDelta

/-- `ARITH` equals the collection of all `Σ⁰ₙ` sets across all `n : ℕ`. -/
theorem ARITH_eq_setOf_exists_isSigma :
    ARITH = {X : Set ℕ | ∃ n : ℕ, IsSigma ∅ n (· ∈ X)} :=
  Set.ext fun _ => mem_ARITH_iff_exists_isSigma

/-- `ARITH` equals the collection of all `Π⁰ₙ` sets across all `n : ℕ`. -/
theorem ARITH_eq_setOf_exists_isPi :
    ARITH = {X : Set ℕ | ∃ n : ℕ, IsPi ∅ n (· ∈ X)} :=
  Set.ext fun _ => mem_ARITH_iff_exists_isPi

/-- `ARITH` is contained in every nonempty collection of subsets of `ℕ` closed downward under
Turing reducibility and under the Turing jump. -/
theorem ARITH_subset_of_closed {S : Set (Set ℕ)} (hS : S.Nonempty)
    (hdown : ∀ ⦃X Y : Set ℕ⦄, Y ∈ S → TuringReducible X.oracle Y.oracle → X ∈ S)
    (hjump : ∀ ⦃X : Set ℕ⦄, X ∈ S → X.jump ∈ S) : ARITH ⊆ S := by
  obtain ⟨Y, hY⟩ := hS
  have hempty : (∅ : Set ℕ) ∈ S := hdown hY (Set.empty_turingReducible Y.oracle)
  have hmap : Set.MapsTo Set.jump S S := fun _ hx => hjump hx
  rintro X ⟨n, hn⟩
  exact hdown (hmap.iterate n hempty) hn

/-- Every set in `ARITH` is Turing reducible to the `ω`-jump `∅⁽ω⁾`. -/
theorem turingReducible_omegaJump_empty_of_mem_ARITH {X : Set ℕ} (hX : X ∈ ARITH) :
    TuringReducible X.oracle (∅ : Set ℕ).omegaJump.oracle :=
  let ⟨n, hn⟩ := hX
  hn.trans (Set.turingReducible_iterate_jump_omegaJump ∅ n)

/-- No `ω`-jump `Z⁽ω⁾` belongs to `ARITH` [DM, 5.6.9]. -/
theorem omegaJump_not_mem_ARITH (Z : Set ℕ) : Z.omegaJump ∉ ARITH := by
  rintro ⟨n, hn⟩
  have h0 := (Set.turingReducible_omegaJump_omegaJump
    (Set.empty_turingReducible Z.oracle)).trans hn
  exact Set.not_omegaJump_turingReducible_iterate_jump ∅ n h0

/-- `ARITH` is a proper subset of `Set.univ`. -/
theorem ARITH_ssubset_univ : ARITH ⊂ Set.univ :=
  Set.ssubset_univ_iff.2 fun h =>
    omegaJump_not_mem_ARITH ∅ (h ▸ Set.mem_univ _)

/-- `ARITH` is not a principal Turing ideal `{Y | Y ≤_T X}`. -/
theorem ARITH_ne_setOf_turingReducible (X : Set ℕ) :
    ARITH ≠ {Y : Set ℕ | TuringReducible Y.oracle X.oracle} := by
  intro h
  have hX : X ∈ ARITH := by
    rw [h]
    exact .rfl
  have hXj : X.jump ∈ {Y : Set ℕ | TuringReducible Y.oracle X.oracle} := h ▸ jump_mem_ARITH hX
  exact Set.not_jump_turingReducible X hXj

/-- There are only countably many arithmetical sets. -/
theorem countable_ARITH : ARITH.Countable := by
  have hU :
      (⋃ n : ℕ, {f : ℕ →. ℕ | TuringReducible f (Set.jump^[n] (∅ : Set ℕ)).oracle}).Countable :=
    Set.countable_iUnion fun n => PFun.countable_setOf_turingReducible _
  have hpre := hU.preimage Set.oracle_injective
  refine hpre.mono fun X hX => ?_
  obtain ⟨n, hn⟩ := hX
  exact Set.mem_iUnion.2 ⟨n, hn⟩

end TauCeti.SecondOrderArithmetic
