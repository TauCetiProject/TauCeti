/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.Join
public import TauCeti.SecondOrderArithmetic.OmegaModels.Basic
import Mathlib.Data.Finset.Order
import TauCeti.Computability.RE

/-!
# Turing ideals and the minimum `ω`-model `REC`

This file defines **Turing ideals** (`TauCeti.SecondOrderArithmetic.IsTuringIdeal`) as nonempty
collections of subsets of `ℕ` closed under parity join and downward under Turing reducibility,
develops their closure properties (computable sets, complements, Boolean operations, finite
modifications, computable preimages, finite joins, and finite upper bounds), constructs principal
ideals, directed unions, and arbitrary intersections, and shows that the collection `REC` of
computable sets is the least Turing ideal (`recModel`).

## Main definitions

* `TauCeti.SecondOrderArithmetic.IsTuringIdeal`: Turing ideal on `Set (Set ℕ)`.
* `Set.principalTuringIdeal`: the principal ideal `{Y | Y ≤_T A}`.
* `TauCeti.SecondOrderArithmetic.REC`: the collection `{X : Set ℕ | ComputablePred (· ∈ X)}`.
* `TauCeti.SecondOrderArithmetic.recModel`: the `ω`-model `(ℕ, REC)`.

## Main results

* `TauCeti.SecondOrderArithmetic.IsTuringIdeal.join_mem_iff`, `compl_mem_iff`, `union_mem`,
  `inter_mem`, `sdiff_mem`, `symmDiff_mem`, `mem_iff_of_finite_symmDiff`, `preimage_mem`,
  `foldr_join_mem_iff`, `exists_upperBound_finset`, `principalTuringIdeal_subset_iff`: closure
  properties and universal property of principal ideals in Turing ideals.
* `Set.isTuringIdeal_principalTuringIdeal`,
  `TauCeti.SecondOrderArithmetic.isTuringIdeal_iUnion_principalTuringIdeal`,
  `TauCeti.SecondOrderArithmetic.isTuringIdeal_sInter`,
  `TauCeti.SecondOrderArithmetic.isTuringIdeal_iInter`: constructions of Turing ideals.
* `TauCeti.SecondOrderArithmetic.isTuringIdeal_REC`,
  `TauCeti.SecondOrderArithmetic.REC_subset_of_isTuringIdeal`,
  `TauCeti.SecondOrderArithmetic.isLeast_REC_isTuringIdeal`,
  `TauCeti.SecondOrderArithmetic.recModel_def`: `REC` is the least Turing ideal.

## References

* S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Perspectives in Logic,
  Cambridge University Press, 2009, §§II.1.7–II.1.8.
* D. D. Dzhafarov and C. Mummert, *Reverse Mathematics: Problems, Reductions, and Proofs*,
  Springer, 2022, §§4.6.1, 4.6.5–4.6.6.
-/

public section

namespace TauCeti.SecondOrderArithmetic

open scoped symmDiff

/-- A **Turing ideal**: a nonempty collection of subsets of `ℕ` closed under parity join and
downward under Turing reducibility [S, II.1.7; DM, 4.6.1]. -/
structure IsTuringIdeal (S : Set (Set ℕ)) : Prop where
  /-- A Turing ideal is nonempty. -/
  nonempty : S.Nonempty
  /-- A Turing ideal is closed under parity join. -/
  join_mem : ∀ {X Y : Set ℕ}, X ∈ S → Y ∈ S → X.join Y ∈ S
  /-- A Turing ideal is closed downward under Turing reducibility. -/
  downward : ∀ {X Y : Set ℕ}, Y ∈ S → TuringReducible X.oracle Y.oracle → X ∈ S

/-- Unfolding `IsTuringIdeal`. -/
theorem isTuringIdeal_iff {S : Set (Set ℕ)} :
    IsTuringIdeal S ↔
      S.Nonempty ∧
        (∀ {X Y : Set ℕ}, X ∈ S → Y ∈ S → X.join Y ∈ S) ∧
        (∀ {X Y : Set ℕ}, Y ∈ S → TuringReducible X.oracle Y.oracle → X ∈ S) :=
  ⟨fun h => ⟨h.nonempty, h.join_mem, h.downward⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩⟩

namespace IsTuringIdeal

variable {S : Set (Set ℕ)} (hS : IsTuringIdeal S) {X Y : Set ℕ}

include hS

/-- Every computable set belongs to every Turing ideal. -/
theorem mem_of_computablePred (hX : ComputablePred (· ∈ X)) : X ∈ S :=
  let ⟨_, hY⟩ := hS.nonempty
  hS.downward hY (hX.oracle_turingReducible _)

/-- `∅` belongs to every Turing ideal. -/
theorem empty_mem : ∅ ∈ S :=
  let ⟨_, hY⟩ := hS.nonempty
  hS.downward hY (Set.empty_turingReducible _)

/-- Every finite set of natural numbers belongs to every Turing ideal. -/
theorem mem_of_finite (hX : X.Finite) : X ∈ S :=
  hS.mem_of_computablePred hX.computablePred

/-- Membership in a Turing ideal is invariant under Turing equivalence. -/
theorem mem_iff_of_turingEquivalent (hXY : TuringEquivalent X.oracle Y.oracle) :
    X ∈ S ↔ Y ∈ S :=
  ⟨fun hX => hS.downward hX hXY.2, fun hY => hS.downward hY hXY.1⟩

/-- `X.join Y ∈ S` iff both `X ∈ S` and `Y ∈ S`. -/
@[simp]
theorem join_mem_iff : X.join Y ∈ S ↔ X ∈ S ∧ Y ∈ S :=
  ⟨fun hXY => ⟨hS.downward hXY Set.turingReducible_join_left,
    hS.downward hXY Set.turingReducible_join_right⟩, fun ⟨hX, hY⟩ => hS.join_mem hX hY⟩

/-- Every Turing ideal is closed under complements. -/
theorem compl_mem (hX : X ∈ S) : Xᶜ ∈ S :=
  hS.downward hX X.oracle_compl_turingReducible

/-- `Xᶜ ∈ S` iff `X ∈ S`. -/
@[simp]
theorem compl_mem_iff : Xᶜ ∈ S ↔ X ∈ S :=
  ⟨fun hXc => by simpa using hS.compl_mem hXc, hS.compl_mem⟩

/-- `Set.univ` belongs to every Turing ideal. -/
theorem univ_mem : Set.univ ∈ S := by
  simpa using hS.compl_mem hS.empty_mem

/-- Every Turing ideal is closed under unions. -/
theorem union_mem (hX : X ∈ S) (hY : Y ∈ S) : X ∪ Y ∈ S :=
  hS.downward (hS.join_mem hX hY) Set.union_turingReducible_join

/-- Every Turing ideal is closed under intersections. -/
theorem inter_mem (hX : X ∈ S) (hY : Y ∈ S) : X ∩ Y ∈ S := by
  rw [← compl_compl (X ∩ Y), Set.compl_inter]
  exact hS.compl_mem (hS.union_mem (hS.compl_mem hX) (hS.compl_mem hY))

/-- Every Turing ideal is closed under set differences. -/
theorem sdiff_mem (hX : X ∈ S) (hY : Y ∈ S) : X \ Y ∈ S := by
  rw [Set.sdiff_eq]
  exact hS.inter_mem hX (hS.compl_mem hY)

/-- Every Turing ideal is closed under symmetric differences. -/
theorem symmDiff_mem (hX : X ∈ S) (hY : Y ∈ S) : symmDiff X Y ∈ S := by
  rw [Set.symmDiff_def]
  exact hS.union_mem (hS.sdiff_mem hX hY) (hS.sdiff_mem hY hX)

/-- Membership in a Turing ideal is preserved by finite modifications. -/
theorem mem_iff_of_finite_symmDiff (hfin : (symmDiff X Y).Finite) : X ∈ S ↔ Y ∈ S :=
  ⟨fun hX => by simpa using hS.symmDiff_mem hX (hS.mem_of_finite hfin),
    fun hY => by
      simpa [symmDiff_comm X Y] using hS.symmDiff_mem hY (hS.mem_of_finite hfin)⟩

/-- Every Turing ideal is closed under preimages by computable functions `ℕ → ℕ`. -/
theorem preimage_mem (hX : X ∈ S) {f : ℕ → ℕ} (hf : Computable f) : f ⁻¹' X ∈ S :=
  hS.downward hX (X.oracle_preimage_turingReducible hf)

/-- A finite iterated join `L.foldr Set.join ∅` lies in `S` iff every member of `L` lies in `S`. -/
@[simp]
theorem foldr_join_mem_iff {L : List (Set ℕ)} :
    L.foldr Set.join ∅ ∈ S ↔ ∀ X ∈ L, X ∈ S := by
  induction L with
  | nil => simp [hS.empty_mem]
  | cons X L ih => simp [hS.join_mem_iff, ih]

/-- A Turing ideal is directed under Turing reducibility. -/
theorem directedOn : DirectedOn (fun X Y : Set ℕ => TuringReducible X.oracle Y.oracle) S :=
  fun X hX Y hY =>
    ⟨X.join Y, hS.join_mem hX hY, Set.turingReducible_join_left, Set.turingReducible_join_right⟩

/-- Any finite family of sets in a Turing ideal `S` has a common Turing upper bound in `S`. -/
theorem exists_upperBound_finset {ι : Type*} (s : Finset ι) {A : ι → Set ℕ}
    (hA : ∀ i ∈ s, A i ∈ S) :
    ∃ U ∈ S, ∀ i ∈ s, TuringReducible (A i).oracle U.oracle := by
  classical
  let _ : IsTrans (Set ℕ) (fun X Y : Set ℕ => TuringReducible X.oracle Y.oracle) :=
    ⟨fun _ _ _ h₁ h₂ => h₁.trans h₂⟩
  have : Nonempty S := hS.nonempty.coe_sort
  let t : Finset S := s.attach.image fun i => ⟨A i.val, hA i.val i.property⟩
  obtain ⟨U, hU⟩ := hS.directedOn.directed_val.finset_le t
  exact ⟨U.val, U.property, fun i hi =>
    hU ⟨A i, hA i hi⟩ (Finset.mem_image.2 ⟨⟨i, hi⟩, Finset.mem_attach _ _, rfl⟩)⟩

end IsTuringIdeal

/-! ### Constructions of Turing ideals -/

/-- `Set.univ` is a Turing ideal. -/
theorem isTuringIdeal_univ : IsTuringIdeal Set.univ :=
  ⟨⟨∅, Set.mem_univ _⟩, fun _ _ => Set.mem_univ _, fun _ _ => Set.mem_univ _⟩

end TauCeti.SecondOrderArithmetic

namespace Set

open TauCeti.SecondOrderArithmetic

/-- The **principal Turing ideal** `{Y | Y ≤_T A}` below a set `A : Set ℕ` [DM, 4.6.5(2)]. -/
def principalTuringIdeal (A : Set ℕ) : Set (Set ℕ) :=
  {Y : Set ℕ | TuringReducible Y.oracle A.oracle}

/-- Membership in `A.principalTuringIdeal` is Turing reducibility to `A`. -/
@[simp]
theorem mem_principalTuringIdeal {A Y : Set ℕ} :
    Y ∈ A.principalTuringIdeal ↔ TuringReducible Y.oracle A.oracle :=
  Iff.rfl

/-- Every set belongs to its own principal Turing ideal. -/
theorem self_mem_principalTuringIdeal (A : Set ℕ) : A ∈ A.principalTuringIdeal :=
  TuringReducible.refl _

/-- For any `A : Set ℕ`, `{Y | Y ≤_T A}` is a Turing ideal [DM, 4.6.5(2)]. -/
theorem isTuringIdeal_principalTuringIdeal (A : Set ℕ) :
    IsTuringIdeal A.principalTuringIdeal :=
  ⟨⟨A, A.self_mem_principalTuringIdeal⟩, fun hX hY => Set.join_turingReducible hX hY,
    fun hY hXY => hXY.trans hY⟩

end Set

namespace TauCeti.SecondOrderArithmetic

/-- A Turing ideal contains `A.principalTuringIdeal` iff it contains `A`. -/
@[simp]
theorem IsTuringIdeal.principalTuringIdeal_subset_iff {S : Set (Set ℕ)} (hS : IsTuringIdeal S)
    {A : Set ℕ} : A.principalTuringIdeal ⊆ S ↔ A ∈ S :=
  ⟨fun h => h A.self_mem_principalTuringIdeal,
    fun hA _ hY => hS.downward hA (Set.mem_principalTuringIdeal.1 hY)⟩

/-- The union of a nonempty directed family of principal Turing ideals is a Turing ideal. -/
theorem isTuringIdeal_iUnion_principalTuringIdeal {ι : Type*} [Nonempty ι] {A : ι → Set ℕ}
    (hdir : Directed (fun X Y : Set ℕ => TuringReducible X.oracle Y.oracle) A) :
    IsTuringIdeal (⋃ i, (A i).principalTuringIdeal) := by
  refine ⟨?_, ?_, ?_⟩
  · let ⟨i₀⟩ := ‹Nonempty ι›
    exact ⟨A i₀, Set.mem_iUnion.2 ⟨i₀, (A i₀).self_mem_principalTuringIdeal⟩⟩
  · rintro X Y hX hY
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hX
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hY
    obtain ⟨k, hik, hjk⟩ := hdir i j
    exact Set.mem_iUnion.2 ⟨k, Set.join_turingReducible (hi.trans hik) (hj.trans hjk)⟩
  · rintro X Y hY hXY
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hY
    exact Set.mem_iUnion.2 ⟨i, hXY.trans hi⟩

/-- The union of the principal Turing ideals along a Turing-increasing `ℕ`-indexed chain
`A 0 ≤_T A 1 ≤_T ⋯` is a Turing ideal [DM, 4.6.5(3)]. -/
theorem isTuringIdeal_iUnion_principalTuringIdeal_of_step {A : ℕ → Set ℕ}
    (hstep : ∀ i, TuringReducible (A i).oracle (A (i + 1)).oracle) :
    IsTuringIdeal (⋃ i, (A i).principalTuringIdeal) := by
  have hmono : Monotone fun i => toAntisymmetrization TuringReducible (A i).oracle :=
    monotone_nat_of_le_succ fun i => TauCeti.turingDegree_le_iff.2 (hstep i)
  exact isTuringIdeal_iUnion_principalTuringIdeal
    (directed_of_isDirected_le fun _ _ hij => TauCeti.turingDegree_le_iff.1 (hmono hij))

/-- The intersection of any family of Turing ideals is a Turing ideal. -/
theorem isTuringIdeal_sInter {ℱ : Set (Set (Set ℕ))} (hℱ : ∀ S ∈ ℱ, IsTuringIdeal S) :
    IsTuringIdeal (⋂₀ ℱ) :=
  ⟨⟨∅, Set.mem_sInter.2 fun S hS => (hℱ S hS).empty_mem⟩,
    fun hX hY => Set.mem_sInter.2 fun S hS =>
      (hℱ S hS).join_mem (Set.mem_sInter.1 hX S hS) (Set.mem_sInter.1 hY S hS),
    fun hY hXY => Set.mem_sInter.2 fun S hS =>
      (hℱ S hS).downward (Set.mem_sInter.1 hY S hS) hXY⟩

/-- The indexed intersection of any family of Turing ideals is a Turing ideal. -/
theorem isTuringIdeal_iInter {ι : Type*} {S : ι → Set (Set ℕ)}
    (hS : ∀ i, IsTuringIdeal (S i)) : IsTuringIdeal (⋂ i, S i) :=
  Set.sInter_range S ▸ isTuringIdeal_sInter (Set.forall_mem_range.2 hS)

/-! ### The minimum Turing ideal `REC` and `recModel` -/

/-- The collection `REC` of all computable sets of natural numbers [S, II.1.8; DM, 4.6.6]. -/
def REC : Set (Set ℕ) :=
  {X : Set ℕ | ComputablePred (· ∈ X)}

/-- Membership in `REC` is computability of the membership predicate. -/
@[simp]
theorem mem_REC {X : Set ℕ} : X ∈ REC ↔ ComputablePred (· ∈ X) :=
  Iff.rfl

/-- `REC` coincides with the principal Turing ideal below `∅`. -/
theorem REC_eq_principalTuringIdeal_empty : REC = (∅ : Set ℕ).principalTuringIdeal :=
  Set.ext fun X => (Set.turingReducible_empty_iff X).symm

/-- The computable sets `REC` form a Turing ideal [S, II.1.8; DM, 4.6.6]. -/
theorem isTuringIdeal_REC : IsTuringIdeal REC :=
  REC_eq_principalTuringIdeal_empty ▸ (∅ : Set ℕ).isTuringIdeal_principalTuringIdeal

/-- `REC` is contained in every Turing ideal [S, II.1.8; DM, 4.6.6]. -/
theorem REC_subset_of_isTuringIdeal {S : Set (Set ℕ)} (hS : IsTuringIdeal S) : REC ⊆ S :=
  fun _ hX => hS.mem_of_computablePred hX

/-- `REC` is the unique minimum Turing ideal. -/
theorem isLeast_REC_isTuringIdeal : IsLeast {S : Set (Set ℕ) | IsTuringIdeal S} REC :=
  ⟨isTuringIdeal_REC, fun _ hS => REC_subset_of_isTuringIdeal hS⟩

/-- The minimum `ω`-model `(ℕ, REC)` of `RCA₀` [S, II.1.8]. -/
def recModel : SecondOrder.Model ℕ :=
  omegaModel REC isTuringIdeal_REC.nonempty

/-- Unfolding lemma for `recModel`. -/
theorem recModel_def : recModel = omegaModel REC isTuringIdeal_REC.nonempty :=
  (rfl)

/-- The second-order universe of `recModel` is `REC`. -/
@[simp]
theorem sets_recModel : recModel.sets = REC :=
  sets_omegaModel REC isTuringIdeal_REC.nonempty

end TauCeti.SecondOrderArithmetic
