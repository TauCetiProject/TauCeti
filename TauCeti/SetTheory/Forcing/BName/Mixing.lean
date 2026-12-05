/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Logic.Small.Set
public import TauCeti.Order.CompleteBooleanAlgebra
public import TauCeti.SetTheory.Forcing.BName

/-!
# Mixtures of Boolean-weighted names and the maximum principle

Given a family of Boolean-weighted names `x i` and coefficients `b i`, the *mixture*
`TauCeti.Forcing.BName.mix b x` is the name whose children are the children of all the `x i`,
the weights of the children of `x i` being cut down by `b i`. Membership in the mixture is the
mixture of the memberships, `⟦y ∈ mix b x⟧ = ⨆ i, b i ⊓ ⟦y ∈ x i⟧`.

The *mixing lemma* says that the mixture agrees with each `x i` to at least `b i`, as soon as the
coefficients are compatible with the names, `b i ⊓ b j ≤ ⟦x i = x j⟧`; this holds in particular
for pairwise disjoint coefficients. A mixture is unique at the correct truth value: two names
agreeing with every `x i` to at least `b i` agree with each other to at least `⨆ i, b i`, hence
to `⊤` along a partition of unity.

Over a complete Boolean algebra whose size is at most the child-index universe, the *maximum
principle* follows: for every predicate `φ` on names that respects Boolean equality, some name `x`
attains `φ x = ⨆ y, φ y`. The witness is constructed, as the mixture of witnesses along a disjoint
refinement of the values of `φ`. The same holds over any domain of names closed under mixtures
along disjoint coefficients. The smallness hypothesis is needed to index that refinement by
children: in the universe of names, child indices live in the universe `w`, and coefficients in
the universe of `B`.

The maximum principle is what makes the Boolean-valued universe *full*: Boolean values of
existential statements are attained by witnesses.

## Main declarations

* `TauCeti.Forcing.BName.mix`: the mixture of a family of names along coefficients.
* `TauCeti.Forcing.BName.memVal_mix`: membership in a mixture.
* `TauCeti.Forcing.BName.le_eqVal_mix`: the mixing lemma, for compatible coefficients, and
  `TauCeti.Forcing.BName.le_eqVal_mix_of_pairwise_disjoint`, for disjoint coefficients.
* `TauCeti.Forcing.BName.iSup_le_eqVal_of_forall_le`: uniqueness of mixtures, and
  `TauCeti.Forcing.BName.eqVal_mix_eq_top`, uniqueness along a partition of unity.
* `TauCeti.Forcing.BName.exists_mem_eq_biSup`, `TauCeti.Forcing.BName.exists_eq_iSup`: the
  maximum principle for extensional predicates, over a domain closed under disjoint mixtures and
  over all names.
* `TauCeti.Forcing.BName.exists_memVal_eq_iSup`: the Boolean value of the statement that a name
  has an element is attained.

## References

* John L. Bell, *Set Theory: Boolean-Valued Models and Independence Proofs*, third edition,
  Oxford Logic Guides 47, Oxford University Press (2005), Chapter 1: the mixing lemma and the
  maximum principle.
* Joel David Hamkins and Daniel Evan Seabold, *Well-founded Boolean ultrapowers as large cardinal
  embeddings*, arXiv:1206.6075 (2012), Section 1, Lemmas 1 and 2.
* Jesse Michael Han and Floris van Doorn, *A formal proof of the independence of the continuum
  hypothesis*, CPP 2020: the Flypitch project formalizes the mixing lemma and the maximum
  principle for `bSet` in Lean 3.
-/

public section

universe v w

open Function Set

namespace TauCeti.Forcing.BName

variable {B : Type v}

/-- The mixture of a family of names `x i` along coefficients `b i`: its children are the
children of all the `x i`, and the weight of a child of `x i` is cut down by `b i`. -/
def mix [Min B] {ι : Type w} (b : ι → B) (x : ι → BName.{v, w} B) : BName.{v, w} B :=
  mk (Σ i, (x i).Index) (fun k ↦ (x k.1).child k.2) fun k ↦ b k.1 ⊓ (x k.1).weight k.2

theorem mix_def [Min B] {ι : Type w} (b : ι → B) (x : ι → BName.{v, w} B) :
    mix b x = mk (Σ i, (x i).Index) (fun k ↦ (x k.1).child k.2)
      fun k ↦ b k.1 ⊓ (x k.1).weight k.2 :=
  (rfl)

section Frame

variable [Order.Frame B] {ι : Type w} {b : ι → B} {x : ι → BName.{v, w} B}

/-- Membership in a mixture is the mixture of the memberships. -/
@[simp]
theorem memVal_mix (y : BName.{v, w} B) (b : ι → B) (x : ι → BName.{v, w} B) :
    memVal y (mix b x) = ⨆ i, b i ⊓ memVal y (x i) := by
  rw [mix_def, memVal_mk, iSup_sigma]
  refine iSup_congr fun i ↦ ?_
  rw [memVal_def, inf_iSup_eq]
  simp only [inf_assoc]

/-- **Mixing lemma.** If the coefficients are compatible with the names, `b i ⊓ b j ≤ ⟦x i = x j⟧`,
then the mixture agrees with each `x i` to at least `b i`. -/
theorem le_eqVal_mix (h : ∀ i j, b i ⊓ b j ≤ eqVal (x i) (x j)) (i : ι) :
    b i ≤ eqVal (mix b x) (x i) := by
  have hmem (j : (x i).Index) : b i ⊓ (x i).weight j ≤ memVal ((x i).child j) (mix b x) := by
    rw [memVal_mix]
    exact le_iSup_of_le i (inf_le_inf_left _ (weight_le_memVal_child _ j))
  rw [mix_def] at hmem ⊢
  refine le_eqVal_iff.2 ⟨fun k ↦ ?_, hmem⟩
  -- A child of `x k.1`, cut down by `b i ⊓ b k.1 ≤ ⟦x k.1 = x i⟧`, belongs to `x i`.
  simp only [weight_mk, child_mk]
  calc b i ⊓ (b k.1 ⊓ (x k.1).weight k.2)
      _ = (b i ⊓ b k.1) ⊓ (x k.1).weight k.2 := (inf_assoc _ _ _).symm
      _ ≤ eqVal (x k.1) (x i) ⊓ (x k.1).weight k.2 :=
        inf_le_inf_right _ ((h i k.1).trans_eq (eqVal_comm _ _))
      _ ≤ memVal ((x k.1).child k.2) (x i) := eqVal_inf_weight_le_memVal _ _ _

/-- **Mixing lemma** for pairwise disjoint coefficients: the mixture agrees with each `x i` to at
least `b i`. -/
theorem le_eqVal_mix_of_pairwise_disjoint (hb : Pairwise (Disjoint on b)) (i : ι) :
    b i ≤ eqVal (mix b x) (x i) := by
  refine le_eqVal_mix (fun j k ↦ ?_) i
  rcases eq_or_ne j k with rfl | hjk
  · simp
  · simp [(hb hjk).eq_bot]

/-- **Uniqueness of mixtures.** Two names that agree with every `x i` to at least `b i` agree with
each other to at least `⨆ i, b i`. -/
theorem iSup_le_eqVal_of_forall_le {y z : BName.{v, w} B} (hy : ∀ i, b i ≤ eqVal y (x i))
    (hz : ∀ i, b i ≤ eqVal z (x i)) : ⨆ i, b i ≤ eqVal y z :=
  iSup_le fun i ↦ (le_inf (hy i) ((hz i).trans_eq (eqVal_comm _ _))).trans (eqVal_trans _ _ _)

/-- **Uniqueness of mixtures along a partition of unity.** If the coefficients are compatible with
the names and have supremum `⊤`, then every name agreeing with each `x i` to at least `b i` is
Boolean-equal to the mixture. -/
theorem eqVal_mix_eq_top (h : ∀ i j, b i ⊓ b j ≤ eqVal (x i) (x j)) (htop : ⨆ i, b i = ⊤)
    {y : BName.{v, w} B} (hy : ∀ i, b i ≤ eqVal y (x i)) : eqVal y (mix b x) = ⊤ :=
  top_le_iff.1 (htop ▸ iSup_le_eqVal_of_forall_le hy (le_eqVal_mix h))

end Frame

/-! ### The maximum principle -/

section Maximum

variable [CompleteBooleanAlgebra B] [Small.{w} B]

/-- **Maximum principle** over a domain of names. Let `D` be a set of names containing the
mixtures of its members along pairwise disjoint coefficients, and let `φ` be a predicate on names
that respects Boolean equality on `D`. If the coefficients are no larger than the child-index
universe, some member `x` of `D` attains `φ x = ⨆ y ∈ D, φ y`. -/
theorem exists_mem_eq_biSup {D : Set (BName.{v, w} B)}
    (hD : ∀ (ι : Type w) (b : ι → B) (x : ι → BName.{v, w} B),
      Pairwise (Disjoint on b) → (∀ i, x i ∈ D) → mix b x ∈ D)
    {φ : BName.{v, w} B → B} (hφ : ∀ x ∈ D, ∀ y ∈ D, eqVal x y ⊓ φ x ≤ φ y) :
    ∃ x ∈ D, φ x = ⨆ y ∈ D, φ y := by
  -- Refine the values of `φ` on `D` to a disjoint family `t` with the same supremum, and choose
  -- for each member of `t` a name in `D` whose value lies above it.
  obtain ⟨t, htd, hts, htsup⟩ := exists_pairwiseDisjoint_isCofinalFor_sSup_eq (φ '' D)
  have hw (a : t) : ∃ y ∈ D, (a : B) ≤ φ y := by
    obtain ⟨_, ⟨y, hy, rfl⟩, hay⟩ := hts a.property
    exact ⟨y, hy, hay⟩
  choose y hyD hay using hw
  -- Index the family by the child-index universe, and mix the chosen names along it.
  let e := (equivShrink.{w} t).symm
  have hb : Pairwise (Disjoint on fun i ↦ (e i : B)) := fun i j hij ↦
    htd (e i).property (e j).property fun h ↦ hij (e.injective (Subtype.ext h))
  have hmix : mix (fun i ↦ (e i : B)) (fun i ↦ y (e i)) ∈ D := hD _ _ _ hb fun i ↦ hyD _
  refine ⟨_, hmix, le_antisymm (le_biSup φ hmix) ?_⟩
  rw [← sSup_image, ← htsup, sSup_eq_iSup', ← e.iSup_comp]
  -- Each coefficient lies below the value of `φ` at its chosen name, and below the Boolean
  -- equality of that name with the mixture.
  exact iSup_le fun i ↦ (le_inf ((le_eqVal_mix_of_pairwise_disjoint (x := fun i ↦ y (e i)) hb
    i).trans_eq (eqVal_comm _ _)) (hay (e i))).trans (hφ _ (hyD _) _ hmix)

/-- **Maximum principle.** If the coefficients are no larger than the child-index universe, every
predicate `φ` on names that respects Boolean equality attains its supremum: some name `x` has
`φ x = ⨆ y, φ y`. -/
theorem exists_eq_iSup {φ : BName.{v, w} B → B} (hφ : ∀ x y, eqVal x y ⊓ φ x ≤ φ y) :
    ∃ x, φ x = ⨆ y, φ y := by
  simpa using exists_mem_eq_biSup (D := univ) (fun _ _ _ _ _ ↦ mem_univ _)
    fun x _ y _ ↦ hφ x y

/-- Every name `z` has a name of maximal membership value in it: the Boolean value
`⨆ y, ⟦y ∈ z⟧` of the statement that `z` is nonempty is attained. -/
theorem exists_memVal_eq_iSup (z : BName.{v, w} B) : ∃ x, memVal x z = ⨆ y, memVal y z :=
  exists_eq_iSup fun x y ↦ memVal_congr_left x y z

end Maximum

end TauCeti.Forcing.BName
