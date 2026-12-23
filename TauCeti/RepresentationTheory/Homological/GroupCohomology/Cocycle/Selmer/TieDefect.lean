/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Length
public import TauCeti.Algebra.Module.ScalarDifference
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle.Selmer.Basic
public import TauCeti.RingTheory.DiscreteValuationRing.KernelLength
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Tie relations and kernel-length bounds for cocycle Selmer modules

Let `G` be a topological space with multiplication, `O` a commutative ring, `A` an `O`-algebra,
`ρ : G → A`, and `V` an `A`-module (hence an `O`-module via `O → A`). Given elements `γ, φ : G`
and a slope `s : O`, the **tie relation** `c(γ) = s • c(φ)` is encoded by the finitely supported
relation `TauCeti.cocycleTieRelation A γ φ s = single γ 1 - single φ (algebraMap O A s)`.

When a cocycle `c` satisfies the commutation identity `(ρ φ - 1) • c γ = (ρ γ - 1) • c φ`
(which arises at a tame auxiliary prime from `c(φ * γ) = c(γ * φ)`), and `ρ γ` acts on `c φ` by
`1 + s * y` while either `s = 0` or `ρ φ` acts on `c φ` by `1 + y`, the tie defect
`c γ - s • c φ` is killed by `ρ φ - 1` (`TauCeti.sub_one_smul_sub_smul_eq_zero`).

More generally, if a finite family of tie defects `c (γ i) - s i • c (φ i)` of every cocycle `c`
in `TauCeti.cocycleSelmerModule O V ρ X L` is annihilated by `O`-linear maps `T i : V →ₗ[O] V`,
then the quotient of the Selmer module by the submodule obeying all those tie relations embeds
into `∏ i, LinearMap.ker (T i)`, bounding its length by `∑ i, Module.length O (LinearMap.ker (T i))`
(`TauCeti.length_quotient_cocycleSelmerModule_tie_le`). Over a discrete valuation ring `O` with
coefficients `(O ⧸ (a)) ^ n` and `T i` given by square matrices `M i`, combining with
`Matrix.length_ker_le_addVal_det` bounds this colength by `∑ i, addVal O (M i).det`.

For a group `G` with an endomorphism `c` (conjugation by a complex conjugation in the arithmetic
application), families `γ, φ : I → G` and slopes `s : I → ι → O`, the **tie relations**
`TauCeti.tieRelations A c J' γ φ s i` of the index `i` at a finite set `J' ⊆ I` are the relations
`z (γ v) = s v i • z (φ v)` and `z (c (γ v))⁻¹ = s v i • z (c (φ v))⁻¹` for `v ∈ J'`.

## Main definitions

* `TauCeti.cocycleTieRelation`: the relation `single γ 1 - single φ (algebraMap O A s) : G →₀ A`
  encoding `c γ = s • c φ`.
* `TauCeti.tieRelations`: the tie relations at a finite set of indices and at their conjugates.

## Main results

* `TauCeti.cocycleTieRelation_def` and `TauCeti.cocycleTieRelation_zero`: defining formula and
  evaluation at slope `0`.
* `TauCeti.linearCombination_cocycleTieRelation`: evaluating `cocycleTieRelation` on `c` gives
  `c γ - s • c φ`.
* `TauCeti.sub_one_smul_eq_of_cocycle_comm`: `c φ + ρ φ • c γ = c γ + ρ γ • c φ` gives
  `(ρ φ - 1) • c γ = (ρ γ - 1) • c φ`.
* `TauCeti.inv_sub_one_smul_eq_of_commute`: passes `(ρ φ - 1) • c γ = (ρ γ - 1) • c φ` from `φ`
  to `φ⁻¹` when `ρ φ⁻¹` commutes with `ρ γ`.
* `TauCeti.sub_one_smul_sub_smul_eq_zero`: annihilates the tie defect `u - s • v` by `Φ - 1`.
* `TauCeti.mem_cocycleSelmerModule_union_range_cocycleTieRelation_iff`: characterizes membership in
  a cocycle Selmer module with tie relations adjoined.
* `TauCeti.mem_cocycleSelmerModule_union_tieRelations_iff`: the same for `TauCeti.tieRelations`.
* `TauCeti.tieRelations_empty`, `TauCeti.tieRelations_insert`, `TauCeti.tieRelations_congr` and
  `TauCeti.tieRelations_mono`: the dependence of the tie relations on the set and the families.
* `TauCeti.length_quotient_cocycleSelmerModule_tie_le`: bounds the colength of imposing a finite
  family of tie relations by the sum of the kernel lengths of the annihilating operators.
* `TauCeti.length_quotient_cocycleSelmerModule_tie_le_sum_addVal_det`: discrete valuation ring
  matrix specialization over `(O ⧸ Ideal.span {a}) ^ n`.

## Provenance

Adapted from `src/New/Congruences/Selmer/Untied.lean` of https://github.com/lsernau/grh-lean
(commit `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC):
`New.Selmer.sub_one_smul_eq_of_commute`, `New.Selmer.inv_sub_one_smul_eq`,
`New.Selmer.IsTiedPrimes.frob_sub_one_smul_tie_eq_zero_of_selmerOnLine`,
`New.Selmer.IsTiedPrimes.relLength_tied_le_sum_ker`, and
`New.Selmer.IsTiedPrimes.relLength_tied_le`. Generalized here to an arbitrary ring `A`, `O`-algebra
structure, and `TauCeti.cocycleSelmerModule`.

`TauCeti.tieRelations` and `TauCeti.mem_cocycleSelmerModule_union_tieRelations_iff` are adapted from
leanprover-community/riemann-hypothesis at `bc0e48a9c6` (Apache 2.0; descends from
lsernau/grh-lean, Copyright 2026 Anthropic, PBC): `New.Selmer.tieRelations` in
`src/New/Congruences/Selmer/AuxiliaryPrimes.lean` and `mem_obeying_tieRelations_iff` in
`src/New/Congruences/Selmer/Count.lean`, there for matrix coefficients and a Galois group.
-/

public section

noncomputable section

open Finset IsDiscreteValuationRing LinearMap Matrix Module Submodule

namespace TauCeti

section Relations

variable {G O : Type*} (A : Type*) [CommSemiring O] [Ring A] [Algebra O A]

/-- The finitely supported relation `single γ 1 - single φ (algebraMap O A s)` encoding the tie
equation `c γ = s • c φ` on cocycles `c : G → V`. -/
def cocycleTieRelation (γ φ : G) (s : O) : G →₀ A :=
  Finsupp.single γ 1 - Finsupp.single φ (algebraMap O A s)

/-- Defining formula for `TauCeti.cocycleTieRelation`. -/
theorem cocycleTieRelation_def (γ φ : G) (s : O) :
    cocycleTieRelation A γ φ s = Finsupp.single γ 1 - Finsupp.single φ (algebraMap O A s) :=
  (rfl)

/-- At slope `0`, `TauCeti.cocycleTieRelation` reduces to the single-element vanishing relation
`Finsupp.single γ 1`. -/
@[simp]
theorem cocycleTieRelation_zero (γ φ : G) :
    cocycleTieRelation A γ φ (0 : O) = Finsupp.single γ 1 := by
  simp [cocycleTieRelation]

/-- Evaluating `cocycleTieRelation A γ φ s` on a function `c : G → V` yields `c γ - s • c φ`. -/
@[simp]
theorem linearCombination_cocycleTieRelation {V : Type*} [AddCommGroup V] [Module O V] [Module A V]
    [IsScalarTower O A V] (c : G → V) (γ φ : G) (s : O) :
    Finsupp.linearCombination A c (cocycleTieRelation A γ φ s) = c γ - s • c φ := by
  simp [cocycleTieRelation, algebraMap_smul]

end Relations

section SelmerMembership

variable {G O A V : Type*} [TopologicalSpace G] [Mul G] [CommSemiring O] [Ring A] [Algebra O A]
  [AddCommMonoid V] [Module O V] [Module A V] [IsScalarTower O A V]

/-- A function `c : G → V` lies in the cocycle Selmer module obtained by adjoining the tie
relations `cocycleTieRelation A (γ i) (φ i) (s i)` if and only if it lies in the original
cocycle Selmer module and satisfies `c (γ i) = s i • c (φ i)` for every `i`. -/
theorem mem_cocycleSelmerModule_union_range_cocycleTieRelation_iff {I : Type*}
    (ρ : G → A) (X : Set G) (L : Set (G →₀ A)) (γ φ : I → G) (s : I → O) (c : G → V) :
    c ∈ cocycleSelmerModule O V ρ X
        (L ∪ Set.range fun i : I ↦ cocycleTieRelation A (γ i) (φ i) (s i)) ↔
      c ∈ cocycleSelmerModule O V ρ X L ∧ ∀ i : I, c (γ i) = s i • c (φ i) := by
  let : AddCommGroup V := Module.addCommMonoidToAddCommGroup A
  simp only [mem_cocycleSelmerModule_iff, Set.mem_union, Set.mem_range]
  constructor
  · rintro ⟨hloc, hmul, hX, hrel⟩
    refine ⟨⟨hloc, hmul, hX, fun R hR ↦ hrel R (Or.inl hR)⟩, fun i ↦ ?_⟩
    exact sub_eq_zero.1 (by
      simpa only [linearCombination_cocycleTieRelation] using hrel _ (Or.inr ⟨i, rfl⟩))
  · rintro ⟨⟨hloc, hmul, hX, hrel⟩, htie⟩
    refine ⟨hloc, hmul, hX, ?_⟩
    rintro R (hR | ⟨i, rfl⟩)
    · exact hrel R hR
    · rw [linearCombination_cocycleTieRelation, htie i, sub_self]

end SelmerMembership

section TieRelations

variable {ι G I O : Type*} [Group G] [CommSemiring O]

/-- The **tie relations** of the index `i` at the members of `J'`: for `v ∈ J'` the relations
`z (γ v) = s v i • z (φ v)` and `z (c (γ v))⁻¹ = s v i • z (c (φ v))⁻¹` on cocycles `z`, as
`TauCeti.cocycleTieRelation`s with coefficients in `A`. -/
def tieRelations (A : Type*) [Ring A] [Algebra O A] (c : G →* G) (J' : Finset I) (γ φ : I → G)
    (s : I → ι → O) (i : ι) : Set (G →₀ A) :=
  {R | ∃ v ∈ J', R = cocycleTieRelation A (γ v) (φ v) (s v i) ∨
    R = cocycleTieRelation A (c (γ v))⁻¹ (c (φ v))⁻¹ (s v i)}

variable {A : Type*} [Ring A] [Algebra O A] {c : G →* G} {J' : Finset I} {γ φ : I → G}
  {s : I → ι → O} {i : ι}

/-- Membership in the tie relations: a tie relation at `v ∈ J'` or at its conjugate. -/
theorem mem_tieRelations_iff {R : G →₀ A} :
    R ∈ tieRelations A c J' γ φ s i ↔ ∃ v ∈ J', R = cocycleTieRelation A (γ v) (φ v) (s v i) ∨
      R = cocycleTieRelation A (c (γ v))⁻¹ (c (φ v))⁻¹ (s v i) :=
  Iff.rfl

/-- The tie relation at `v ∈ J'` is a tie relation. -/
theorem cocycleTieRelation_mem_tieRelations {v : I} (hv : v ∈ J') :
    cocycleTieRelation A (γ v) (φ v) (s v i) ∈ tieRelations A c J' γ φ s i :=
  ⟨v, hv, .inl rfl⟩

/-- The tie relation at the conjugate of `v ∈ J'` is a tie relation. -/
theorem cocycleTieRelation_inv_mem_tieRelations {v : I} (hv : v ∈ J') :
    cocycleTieRelation A (c (γ v))⁻¹ (c (φ v))⁻¹ (s v i) ∈ tieRelations A c J' γ φ s i :=
  ⟨v, hv, .inr rfl⟩

/-- The tie relations grow with the set of indices. -/
theorem tieRelations_mono {J'' : Finset I} (h : J' ⊆ J'') :
    tieRelations A c J' γ φ s i ⊆ tieRelations A c J'' γ φ s i :=
  fun _ ⟨v, hv, hR⟩ ↦ ⟨v, h hv, hR⟩

/-- There are no tie relations at the empty set. -/
@[simp]
theorem tieRelations_empty : tieRelations A c ∅ γ φ s i = ∅ := by
  ext R
  simp [mem_tieRelations_iff]

/-- The tie relations at `insert v J'` are the two relations at `v` and those at `J'`. -/
theorem tieRelations_insert [DecidableEq I] (v : I) :
    tieRelations A c (insert v J') γ φ s i =
      {cocycleTieRelation A (γ v) (φ v) (s v i),
        cocycleTieRelation A (c (γ v))⁻¹ (c (φ v))⁻¹ (s v i)} ∪ tieRelations A c J' γ φ s i := by
  ext R
  simp [mem_tieRelations_iff]

/-- The tie relations at `J'` depend only on the elements and the slopes of the index `i` at the
members of `J'`. -/
theorem tieRelations_congr {γ' φ' : I → G} {s' : I → ι → O} (hγ : ∀ v ∈ J', γ v = γ' v)
    (hφ : ∀ v ∈ J', φ v = φ' v) (hs : ∀ v ∈ J', s v i = s' v i) :
    tieRelations A c J' γ φ s i = tieRelations A c J' γ' φ' s' i := by
  ext R
  simp only [mem_tieRelations_iff]
  exact exists_congr fun v ↦ and_congr_right fun hv ↦ by rw [hγ v hv, hφ v hv, hs v hv]

/-- A function `z : G → V` lies in the cocycle Selmer module with the tie relations at `J'` adjoined
if and only if it lies in the original cocycle Selmer module and satisfies
`z (γ v) = s v i • z (φ v)` and `z (c (γ v))⁻¹ = s v i • z (c (φ v))⁻¹` for every `v ∈ J'`. -/
theorem mem_cocycleSelmerModule_union_tieRelations_iff {V : Type*} [TopologicalSpace G]
    [AddCommMonoid V] [Module O V] [Module A V] [IsScalarTower O A V] {ρ : G → A} {X : Set G}
    {L : Set (G →₀ A)} {z : G → V} :
    z ∈ cocycleSelmerModule O V ρ X (L ∪ tieRelations A c J' γ φ s i) ↔
      z ∈ cocycleSelmerModule O V ρ X L ∧ ∀ v ∈ J', z (γ v) = s v i • z (φ v) ∧
        z (c (γ v))⁻¹ = s v i • z (c (φ v))⁻¹ := by
  have h : tieRelations A c J' γ φ s i =
      (Set.range fun v : J' ↦ cocycleTieRelation A (γ v) (φ v) (s v i)) ∪
        Set.range fun v : J' ↦ cocycleTieRelation A (c (γ v))⁻¹ (c (φ v))⁻¹ (s v i) := by
    ext R
    simp [mem_tieRelations_iff, and_or_left, exists_or, eq_comm]
  rw [h, ← Set.union_assoc, mem_cocycleSelmerModule_union_range_cocycleTieRelation_iff,
    mem_cocycleSelmerModule_union_range_cocycleTieRelation_iff, and_assoc, ← forall_and,
    Subtype.forall]

end TieRelations

section SelmerLength

variable {G O A V : Type*} [TopologicalSpace G] [Mul G] [CommRing O] [Ring A] [Algebra O A]
  [AddCommGroup V] [Module O V] [Module A V] [IsScalarTower O A V]

/-- **Tie-defect colength bound for cocycle Selmer modules.** Let `I` be a finite index set,
`γ φ : I → G`, `s : I → O`, and `T : I → V →ₗ[O] V`. If every cocycle `c` in
`cocycleSelmerModule O V ρ X L` has `T i (c (γ i) - s i • c (φ i)) = 0` for all `i : I`, then
imposing the tie relations `c (γ i) = s i • c (φ i)` lowers the length by at most
`∑ i, Module.length O (LinearMap.ker (T i))`. -/
theorem length_quotient_cocycleSelmerModule_tie_le {I : Type*} [Fintype I]
    (ρ : G → A) (X : Set G) (L : Set (G →₀ A)) (γ φ : I → G) (s : I → O) (T : I → V →ₗ[O] V)
    (hT : ∀ c ∈ cocycleSelmerModule O V ρ X L, ∀ i : I, T i (c (γ i) - s i • c (φ i)) = 0) :
    Module.length O (cocycleSelmerModule O V ρ X L ⧸
      (cocycleSelmerModule O V ρ X
        (L ∪ Set.range fun i : I ↦ cocycleTieRelation A (γ i) (φ i) (s i))).comap
          (cocycleSelmerModule O V ρ X L).subtype) ≤
      ∑ i : I, Module.length O (LinearMap.ker (T i)) := by
  let Sel := cocycleSelmerModule O V ρ X L
  let L' := L ∪ Set.range fun i : I ↦ cocycleTieRelation A (γ i) (φ i) (s i)
  let evalTie : Sel →ₗ[O] (i : I) → LinearMap.ker (T i) :=
    { toFun c i := ⟨c.val (γ i) - s i • c.val (φ i), hT c.val c.property i⟩
      map_add' c₁ c₂ := by ext i; simp [smul_add, sub_add_sub_comm]
      map_smul' a c := by ext i; simp [smul_sub, smul_comm a] }
  have hker : LinearMap.ker evalTie = (cocycleSelmerModule O V ρ X L').comap Sel.subtype := by
    ext c
    simp only [LinearMap.mem_ker, funext_iff, Subtype.ext_iff, Pi.zero_apply, ZeroMemClass.coe_zero,
      Submodule.mem_comap, Submodule.coe_subtype, L', evalTie, LinearMap.coe_mk, AddHom.coe_mk,
      sub_eq_zero]
    rw [mem_cocycleSelmerModule_union_range_cocycleTieRelation_iff]
    exact (and_iff_right c.property).symm
  calc Module.length O (Sel ⧸ (cocycleSelmerModule O V ρ X L').comap Sel.subtype)
      = Module.length O (Sel ⧸ LinearMap.ker evalTie) :=
        (Submodule.quotEquivOfEq _ _ hker.symm).length_eq
    _ = Module.length O (LinearMap.range evalTie) := evalTie.quotKerEquivRange.length_eq
    _ ≤ Module.length O ((i : I) → LinearMap.ker (T i)) :=
        Module.length_le_of_injective (LinearMap.range evalTie).subtype Subtype.val_injective
    _ = ∑ i : I, Module.length O (LinearMap.ker (T i)) := Module.length_pi_of_fintype O _

end SelmerLength

section DVR

variable {G O n I : Type*} [TopologicalSpace G] [Mul G] [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] [Fintype n] [DecidableEq n] [Fintype I]

/-- **Discrete valuation ring specialization of `length_quotient_cocycleSelmerModule_tie_le`.**
For coefficients `(O ⧸ Ideal.span {a}) ^ n` and square matrices `M : I → Matrix n n O`
annihilating the tie defects `c (γ i) - s i • c (φ i)`, the colength of imposing the tie relations
is at most `∑ i, addVal O (M i).det`. -/
theorem length_quotient_cocycleSelmerModule_tie_le_sum_addVal_det
    (a : O) (ρ : G → Matrix n n O) (X : Set G) (L : Set (G →₀ Matrix n n O))
    (γ φ : I → G) (s : I → O) (M : I → Matrix n n O)
    (hM : ∀ c ∈ cocycleSelmerModule O (n → O ⧸ Ideal.span {a}) ρ X L, ∀ i : I,
      M i • (c (γ i) - s i • c (φ i)) = 0) :
    Module.length O (cocycleSelmerModule O (n → O ⧸ Ideal.span {a}) ρ X L ⧸
      (cocycleSelmerModule O (n → O ⧸ Ideal.span {a}) ρ X
        (L ∪ Set.range fun i : I ↦ cocycleTieRelation (Matrix n n O) (γ i) (φ i) (s i))).comap
          (cocycleSelmerModule O (n → O ⧸ Ideal.span {a}) ρ X L).subtype) ≤
      ∑ i : I, addVal O (M i).det := by
  let B := O ⧸ Ideal.span {a}
  let T (i : I) : (n → B) →ₗ[O] (n → B) := Algebra.lsmul O O (n → B) (M i)
  refine (length_quotient_cocycleSelmerModule_tie_le ρ X L γ φ s T hM).trans ?_
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hker_eq : LinearMap.ker (T i) = (M i).ker B := by
    ext u
    simp [T, funext_iff, Matrix.Module.smul_apply]
  rw [hker_eq]
  exact (M i).length_ker_le_addVal_det a

end DVR

end TauCeti
