/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Finsupp
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import TauCeti.RepresentationTheory.Crystal.Basis.WordLattice
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.RingTheory.Nakayama
import TauCeti.Data.Finsupp.Multiset
import TauCeti.LinearAlgebra.LinearIndependent.NonnegCombination
import TauCeti.RingTheory.Ideal.Operations.LinearMap

/-!
# Words of given content in a family of operators, and the lattices they span

Let `Fᵢ` be endomorphisms of a `K`-module `V` and let `u ∈ V`. A word is a vector
`F_(i₁) ⋯ F_(iₙ) u`, and its content counts how often each index occurs. For a ring `A` that acts on
`V`, this file studies the `A`-span of the words of given content, and, if `A` is local, the vectors
congruent to such a word modulo the maximal ideal.

If the `Fᵢ` are Kashiwara's lowering operators and `A` is the ring of rational functions regular at
`q = 0`, then the spans are the homogeneous parts of his crystal lattices `L(∞)`, for the negative
half of a quantized enveloping algebra with `u = 1`, and `L(λ)`, for a highest-weight module with
highest-weight vector `u`. For the negative half, the vectors congruent to a word form the preimage
of the crystal basis `B(∞)`. In a highest-weight module a word can be zero modulo the maximal ideal.
There these vectors form the preimage of the classes of the words, which lie in `B(λ) ∪ {0}`, and
the class zero has to be removed to obtain `B(λ)`. The content plays the role of a grading, so no
grading of `V` is assumed. The sum of the spans over all contents is the `A`-span of all words,
`TauCeti.wordLattice`.

## Main definitions

* `TauCeti.IsOperatorWord`: the words in a family of operators, with their content.
* `TauCeti.contentWordLattice`: the span of the words of given content.
* `TauCeti.contentWordClasses`: the vectors congruent to a word of given content.
* `TauCeti.ContentWordClassIndex`, `TauCeti.contentWordClassRep`: the classes of the words of given
  content modulo the maximal ideal, and a word chosen in every class, for all contents.

## Main results

* `TauCeti.finite_setOf_isOperatorWord`, `TauCeti.fg_contentWordLattice`: there are finitely many
  words of given content, so their span is finitely generated.
* `TauCeti.iSup_contentWordLattice`: the sum of the lattices is `TauCeti.wordLattice`, the span of
  all words.
* `TauCeti.mem_smul_contentWordLattice_of_sub_mem`: if the words of different content lie in
  independent submodules, then congruences modulo an ideal multiple of `TauCeti.wordLattice` can be
  checked in each content separately.
* `TauCeti.contentWordLattice_le_restrictScalars`,
  `TauCeti.mem_smul_contentWordLattice_of_forall_smul_one_mem`: the lattices over two semirings.
* `TauCeti.apply_mem_contentWordLattice`, `TauCeti.apply_mem_contentWordClasses`: the operators map
  the lattices and the classes into those of the next content.
* `TauCeti.span_range_contentWordClassRep`: for a commutative local ring, the chosen words span
  `TauCeti.wordLattice`.

## References

* M. Kashiwara, *On crystal bases of the q-analogue of universal enveloping algebras*, Duke
  Math. J. 63 (1991), for crystal lattices and crystal bases.
-/

public section

noncomputable section

namespace TauCeti

open Finsupp _root_.IsLocalRing

variable {I K V : Type*}

section AddCommMonoid

variable [Semiring K] [AddCommMonoid V] [Module K V] {F : I → Module.End K V} {u : V}

/-! ### Words -/

variable (F u) in
/-- `IsOperatorWord F u β x`: the vector `x` is obtained from `u` by operators `Fᵢ` whose indices
have content `β`. -/
inductive IsOperatorWord : (I →₀ ℕ) → V → Prop
  /-- The empty word is `u`. -/
  | nil : IsOperatorWord 0 u
  /-- A word is extended on the left by an operator `Fᵢ`. -/
  | cons (i : I) {β : I →₀ ℕ} {x : V} :
    IsOperatorWord β x → IsOperatorWord (β + single i 1) (F i x)

/-- A word is `u`, or it is `Fᵢ y` for a word `y`. -/
theorem isOperatorWord_iff_eq_or_exists {β : I →₀ ℕ} {x : V} : IsOperatorWord F u β x ↔
    β = 0 ∧ x = u ∨ ∃ i γ y, β = γ + single i 1 ∧ IsOperatorWord F u γ y ∧ x = F i y := by
  constructor
  · rintro (_ | ⟨i, h⟩)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨i, _, _, rfl, h, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨i, γ, y, rfl, h, rfl⟩)
    exacts [.nil, h.cons i]

/-- The words are the vectors `F_(i₁) ⋯ F_(iₙ) u`, and the content of such a word is the number of
occurrences of each index. -/
theorem isOperatorWord_iff_exists_list {β : I →₀ ℕ} {x : V} : IsOperatorWord F u β x ↔
    ∃ w : List I, (w.map fun i => single i 1).sum = β ∧ (w.map F).prod u = x := by
  constructor
  · intro h
    induction h with
    | nil => exact ⟨[], by simp, by simp⟩
    | cons i _ ih =>
      obtain ⟨w, rfl, rfl⟩ := ih
      exact ⟨i :: w, by simp [add_comm], by simp⟩
  · rintro ⟨w, rfl, rfl⟩
    induction w with
    | nil => simpa using IsOperatorWord.nil
    | cons i w ih => simpa [add_comm] using ih.cons i

/-- The only word of content zero is `u`. -/
@[simp] theorem isOperatorWord_zero {x : V} : IsOperatorWord F u 0 x ↔ x = u := by
  refine ⟨fun h => ?_, fun h => h ▸ .nil⟩
  rcases isOperatorWord_iff_eq_or_exists.1 h with ⟨-, h⟩ | ⟨i, γ, y, h, -⟩
  · exact h
  · simpa using DFunLike.congr_fun h i

/-- There is a word of every content. -/
theorem exists_isOperatorWord (β : I →₀ ℕ) : ∃ x, IsOperatorWord F u β x := by
  induction β using Finsupp.induction_add_single_one with
  | zero => exact ⟨u, .nil⟩
  | add_single_one i _ ih => exact ih.imp' _ fun _ h => h.cons i

/-- There are finitely many words of given content. -/
theorem finite_setOf_isOperatorWord (β : I →₀ ℕ) : {x | IsOperatorWord F u β x}.Finite :=
  (((Finsupp.linearIndependent_single_one ℕ I).finite_setOf_sum_map_eq β).image
    fun w => (w.map F).prod u).subset fun _ hx => by
      obtain ⟨w, hw, rfl⟩ := isOperatorWord_iff_exists_list.1 hx
      exact ⟨w, hw, rfl⟩

/-! ### The lattices -/

section Lattice

variable {A : Type*} [Semiring A] [Module A V]

/-- The `A`-span of the words of content `β`. The span `wordLattice A F u` of all words is the
sum of these lattices over all `β` (`TauCeti.iSup_contentWordLattice`). -/
def contentWordLattice (A : Type*) [Semiring A] [Module A V] (F : I → Module.End K V) (u : V)
    (β : I →₀ ℕ) : Submodule A V := Submodule.span A {x | IsOperatorWord F u β x}

/-- The lattice of the words of content `β` as a span. -/
theorem contentWordLattice_def (β : I →₀ ℕ) :
    contentWordLattice A F u β = Submodule.span A {x | IsOperatorWord F u β x} := (rfl)

/-- The lattice of the words of content zero is spanned by `u`. -/
@[simp] theorem contentWordLattice_zero : contentWordLattice A F u 0 = Submodule.span A {u} := by
  simp only [contentWordLattice_def, isOperatorWord_zero, Set.ofPred_eq_eq_singleton]

/-- The lattices are finitely generated. -/
theorem fg_contentWordLattice (β : I →₀ ℕ) : (contentWordLattice A F u β).FG :=
  Submodule.fg_span (finite_setOf_isOperatorWord β)

/-- The sum of the lattices of all contents is the lattice of all words. -/
theorem iSup_contentWordLattice : ⨆ β, contentWordLattice A F u β = wordLattice A F u := by
  simp only [contentWordLattice_def, wordLattice_def, ← Submodule.span_iUnion,
    isOperatorWord_iff_exists_list]
  congr 1
  ext x
  simp

/-- The lattice of content `β` is contained in the lattice of all words. -/
theorem contentWordLattice_le_wordLattice (β : I →₀ ℕ) :
    contentWordLattice A F u β ≤ wordLattice A F u :=
  (le_iSup (contentWordLattice A F u) β).trans_eq iSup_contentWordLattice

/-- A submodule contains the lattice of content `β` exactly when it contains the words of content
`β`. -/
theorem contentWordLattice_le_iff {β : I →₀ ℕ} {N : Submodule A V} :
    contentWordLattice A F u β ≤ N ↔ ∀ x, IsOperatorWord F u β x → x ∈ N := Submodule.span_le

/-- The words that start from the zero vector span the zero module. -/
@[simp] theorem contentWordLattice_zero_vector (β : I →₀ ℕ) : contentWordLattice A F 0 β = ⊥ := by
  refine eq_bot_iff.2 (contentWordLattice_le_iff.2 fun x hx => ?_)
  obtain ⟨w, -, rfl⟩ := isOperatorWord_iff_exists_list.1 hx
  simp

/-- The words are in the lattices. -/
theorem IsOperatorWord.mem_contentWordLattice {β : I →₀ ℕ} {x : V} (h : IsOperatorWord F u β x) :
    x ∈ contentWordLattice A F u β := Submodule.subset_span h

/-- Let the action of `A` on `V` factor through the action of `B`. Then the `A`-span of the words of
content `β` is contained in their `B`-span. -/
theorem contentWordLattice_le_restrictScalars (A B : Type*) [Semiring A] [Semiring B] [SMul A B]
    [Module A V] [Module B V] [IsScalarTower A B V] (β : I →₀ ℕ) :
    contentWordLattice A F u β ≤ (contentWordLattice B F u β).restrictScalars A :=
  Submodule.span_le_restrictScalars A B _

/-- Let the action of `A` on `V` factor through the action of `B`, and let `J` and `J'` be left
ideals of `A` and `B` with `a • 1 ∈ J'` for all `a ∈ J`. Then `J` times the `A`-span of the words
of content `β` is contained in `J'` times their `B`-span. -/
theorem mem_smul_contentWordLattice_of_forall_smul_one_mem {B : Type*} [Semiring B] [SMul A B]
    [Module B V] [IsScalarTower A B V] {J : Ideal A} {J' : Ideal B}
    (hJ : ∀ a ∈ J, a • (1 : B) ∈ J') {β : I →₀ ℕ} {x : V}
    (hx : x ∈ J • contentWordLattice A F u β) : x ∈ J' • contentWordLattice B F u β := by
  refine Submodule.smul_induction_on hx (fun a ha y hy => ?_) fun _ _ => add_mem
  rw [← smul_one_smul B a y]
  exact Submodule.smul_mem_smul (hJ a ha) ((Submodule.restrictScalars_mem A _ _).1
    (contentWordLattice_le_restrictScalars A B β hy))

variable [LinearMap.CompatibleSMul V V A K]

/-- `Fᵢ` maps the lattice of content `β` into that of content `β + αᵢ`. -/
theorem apply_mem_contentWordLattice {β : I →₀ ℕ} {x : V} (i : I)
    (h : x ∈ contentWordLattice A F u β) : F i x ∈ contentWordLattice A F u (β + single i 1) := by
  have hle : contentWordLattice A F u β ≤
      (contentWordLattice A F u (β + single i 1)).comap ((F i).restrictScalars A) :=
    contentWordLattice_le_iff.2 fun y hy => by
      rw [Submodule.mem_comap, LinearMap.restrictScalars_apply]
      exact (hy.cons i).mem_contentWordLattice
  simpa only [Submodule.mem_comap, LinearMap.restrictScalars_apply] using hle h

/-- `Fᵢ` maps an ideal multiple of the lattice of content `β` into that of content `β + αᵢ`. -/
theorem apply_mem_smul_contentWordLattice {J : Ideal A} {β : I →₀ ℕ} {x : V} (i : I)
    (h : x ∈ J • contentWordLattice A F u β) :
    F i x ∈ J • contentWordLattice A F u (β + single i 1) :=
  Submodule.map_mem_smul (fun _ => apply_mem_contentWordLattice i) h

end Lattice

end AddCommMonoid

section Independent

variable [Semiring K] [AddCommGroup V] [Module K V] {F : I → Module.End K V} {u : V}
  {R : Type*} [Ring R] [Module R V] {A : Type*} [Semiring A] [Module A V]

/-- Let `P_γ` be independent submodules of `V`, over any ring `R`, such that `P_γ` contains the
lattice of content `γ`. Let `x ∈ P_β`, and let `y` be in the sum of the `P_γ` with `γ ≠ β`. If `x`
and `y` are congruent modulo `J` times the lattice of all words, then `x` is in `J` times the
lattice of content `β`. For `y = 0` this says that `J • wordLattice A F u` meets `P_β` in
`J • contentWordLattice A F u β`. For `R = A` it is enough that `P_γ` contains the words of content
`γ` (`TauCeti.contentWordLattice_le_iff`). -/
theorem mem_smul_contentWordLattice_of_sub_mem {P : (I →₀ ℕ) → Submodule R V} (hP : iSupIndep P)
    (hL : ∀ γ, ∀ z ∈ contentWordLattice A F u γ, z ∈ P γ) {J : Ideal A} {β : I →₀ ℕ} {x y : V}
    (hx : x ∈ P β) (hy : y ∈ ⨆ γ ≠ β, P γ) (h : x - y ∈ J • wordLattice A F u) :
    x ∈ J • contentWordLattice A F u β := by
  -- `x - y = z + w`, where `z` has content `β` and `w` is a sum of parts of other contents
  rw [← iSup_contentWordLattice, Submodule.smul_iSup, iSup_split_single _ β] at h
  obtain ⟨z, hz, w, hw, hzw⟩ := Submodule.mem_sup.1 h
  have hw' : w ∈ ⨆ γ ≠ β, P γ := by
    rw [iSup_subtype'] at hw
    exact Submodule.iSup_induction _ (motive := (· ∈ ⨆ γ ≠ β, P γ)) hw
      (fun γ v hv => Submodule.mem_iSup_of_mem γ.val (Submodule.mem_iSup_of_mem γ.property
        (hL _ v (Submodule.smul_le_right hv)))) (zero_mem _) fun _ _ => add_mem
  -- `x - z = w + y` is in `P β` and in the sum of the others, so it is zero
  have hxz : x - z = w + y :=
    sub_eq_of_eq_add' ((sub_eq_iff_eq_add.1 hzw.symm).trans (add_assoc z w y))
  have h0 := Submodule.disjoint_def.1 (hP β) (x - z)
    (sub_mem hx (hL β z (Submodule.smul_le_right hz))) (by rw [hxz]; exact add_mem hw' hy)
  rwa [sub_eq_zero.1 h0]

end Independent

/-! ### The classes of the words -/

section Classes

variable [Semiring K] [AddCommGroup V] [Module K V] {F : I → Module.End K V} {u : V}
  {A : Type*} [CommSemiring A] [IsLocalRing A] [Module A V]

/-- The vectors congruent to a word of content `β` modulo the maximal ideal. If such a word is
itself zero modulo the maximal ideal, then these include all of
`maximalIdeal A • contentWordLattice A F u β`. -/
def contentWordClasses (A : Type*) [CommSemiring A] [IsLocalRing A] [Module A V]
    (F : I → Module.End K V) (u : V) (β : I →₀ ℕ) : Set V :=
  {x | ∃ w, IsOperatorWord F u β w ∧ x - w ∈ maximalIdeal A • contentWordLattice A F u β}

/-- Membership in `contentWordClasses A F u β`. -/
theorem mem_contentWordClasses {β : I →₀ ℕ} {x : V} : x ∈ contentWordClasses A F u β ↔
    ∃ w, IsOperatorWord F u β w ∧ x - w ∈ maximalIdeal A • contentWordLattice A F u β := Iff.rfl

/-- A word is a member of its class. -/
theorem IsOperatorWord.mem_contentWordClasses {β : I →₀ ℕ} {x : V} (h : IsOperatorWord F u β x) :
    x ∈ contentWordClasses A F u β := TauCeti.mem_contentWordClasses.2 ⟨x, h, by simp⟩

/-- The members of the classes are in the lattices. -/
theorem mem_contentWordLattice_of_mem_contentWordClasses {β : I →₀ ℕ} {x : V}
    (h : x ∈ contentWordClasses A F u β) : x ∈ contentWordLattice A F u β := by
  obtain ⟨w, hw, h⟩ := mem_contentWordClasses.1 h
  simpa using add_mem (Submodule.smul_le_right h) hw.mem_contentWordLattice

/-- A vector congruent to a member of `contentWordClasses A F u β` is a member. -/
theorem mem_contentWordClasses_of_sub_mem {β : I →₀ ℕ} {x y : V}
    (h : x ∈ contentWordClasses A F u β)
    (hxy : y - x ∈ maximalIdeal A • contentWordLattice A F u β) :
    y ∈ contentWordClasses A F u β := by
  obtain ⟨w, hw, h⟩ := mem_contentWordClasses.1 h
  exact mem_contentWordClasses.2 ⟨w, hw, by simpa using add_mem hxy h⟩

/-- A member of the classes of nonzero content is congruent to the image of a word under an operator
`Fᵢ`. -/
theorem exists_sub_apply_mem_of_mem_contentWordClasses {β : I →₀ ℕ} {x : V} (hβ : β ≠ 0)
    (h : x ∈ contentWordClasses A F u β) : ∃ i γ y, β = γ + single i 1 ∧ IsOperatorWord F u γ y ∧
      x - F i y ∈ maximalIdeal A • contentWordLattice A F u β := by
  obtain ⟨w, hw, h⟩ := mem_contentWordClasses.1 h
  rcases isOperatorWord_iff_eq_or_exists.1 hw with ⟨h0, -⟩ | ⟨i, γ, y, h1, hy, rfl⟩
  · exact absurd h0 hβ
  · exact ⟨i, γ, y, h1, hy, h⟩

/-- `Fᵢ` maps the classes of content `β` into those of content `β + αᵢ`. -/
theorem apply_mem_contentWordClasses [LinearMap.CompatibleSMul V V A K] {β : I →₀ ℕ} {x : V}
    (i : I) (h : x ∈ contentWordClasses A F u β) :
    F i x ∈ contentWordClasses A F u (β + single i 1) := by
  obtain ⟨w, hw, h⟩ := mem_contentWordClasses.1 h
  exact mem_contentWordClasses.2
    ⟨_, hw.cons i, by simpa using apply_mem_smul_contentWordLattice i h⟩

end Classes

/-! ### Words chosen in the classes -/

section ClassRep

variable [Semiring K] [AddCommGroup V] [Module K V] {F : I → Module.End K V} {u : V}
  {A : Type*} [CommRing A] [IsLocalRing A] [Module A V]

/-- Congruence of the words of content `β` modulo the maximal ideal. -/
private def contentWordSetoid (A : Type*) [CommRing A] [IsLocalRing A] [Module A V]
    (F : I → Module.End K V) (u : V) (β : I →₀ ℕ) : Setoid {x // IsOperatorWord F u β x} where
  r x y := (x : V) - y ∈ maximalIdeal A • contentWordLattice A F u β
  iseqv := ⟨fun x => by simp, fun {x y} h => by simpa using neg_mem h,
    fun {x y z} h h' => by simpa using add_mem h h'⟩

/-- The classes of the words of content `β` modulo the maximal ideal of the commutative local ring
`A`. -/
def ContentWordClassIndex (A : Type*) [CommRing A] [IsLocalRing A] [Module A V]
    (F : I → Module.End K V) (u : V) (β : I →₀ ℕ) : Type _ := Quotient (contentWordSetoid A F u β)

/-- There are finitely many classes of words of given content. -/
instance (β : I →₀ ℕ) : Finite (ContentWordClassIndex A F u β) :=
  have : Finite {x // IsOperatorWord F u β x} := finite_setOf_isOperatorWord β
  Quotient.finite _

/-- A word chosen in every class, for the classes of all contents. -/
def contentWordClassRep (A : Type*) [CommRing A] [IsLocalRing A] [Module A V]
    (F : I → Module.End K V) (u : V) (n : Σ β, ContentWordClassIndex A F u β) : V :=
  (Quotient.out n.2).val

/-- The chosen words are words. -/
@[simp]
theorem isOperatorWord_contentWordClassRep (n : Σ β, ContentWordClassIndex A F u β) :
    IsOperatorWord F u n.1 (contentWordClassRep A F u n) :=
  (Quotient.out n.2).property

/-- The chosen words are members of the classes. -/
theorem contentWordClassRep_mem_contentWordClasses (n : Σ β, ContentWordClassIndex A F u β) :
    contentWordClassRep A F u n ∈ contentWordClasses A F u n.1 :=
  (isOperatorWord_contentWordClassRep n).mem_contentWordClasses

/-- Two chosen words of the same content that are congruent modulo the maximal ideal are the
same. -/
theorem eq_of_contentWordClassRep_sub_mem {β : I →₀ ℕ} {b c : ContentWordClassIndex A F u β}
    (h : contentWordClassRep A F u ⟨β, b⟩ - contentWordClassRep A F u ⟨β, c⟩ ∈
      maximalIdeal A • contentWordLattice A F u β) : b = c := by
  rw [← Quotient.out_eq b, ← Quotient.out_eq c]
  exact Quotient.sound h

/-- Every member of the classes of content `β` is congruent to a chosen word of content `β`. -/
theorem exists_sub_contentWordClassRep_mem {β : I →₀ ℕ} {x : V}
    (hx : x ∈ contentWordClasses A F u β) : ∃ b : ContentWordClassIndex A F u β,
      x - contentWordClassRep A F u ⟨β, b⟩ ∈ maximalIdeal A • contentWordLattice A F u β := by
  obtain ⟨w, hw, h⟩ := mem_contentWordClasses.1 hx
  let b : ContentWordClassIndex A F u β := Quotient.mk (contentWordSetoid A F u β) ⟨w, hw⟩
  have h1 : w - contentWordClassRep A F u ⟨β, b⟩ ∈ maximalIdeal A • contentWordLattice A F u β :=
    Quotient.exact (s := contentWordSetoid A F u β) (Quotient.out_eq b).symm
  exact ⟨b, by simpa using add_mem h h1⟩

/-- The chosen words of content `β` span the lattice of content `β`. -/
theorem span_range_contentWordClassRep_mk (β : I →₀ ℕ) :
    Submodule.span A (Set.range fun b : ContentWordClassIndex A F u β =>
      contentWordClassRep A F u ⟨β, b⟩) = contentWordLattice A F u β := by
  refine le_antisymm (Submodule.span_le.2 ?_) ?_
  · rintro _ ⟨b, rfl⟩
    exact (isOperatorWord_contentWordClassRep ⟨β, b⟩).mem_contentWordLattice
  · refine Submodule.le_of_le_smul_of_le_jacobson (fg_contentWordLattice β)
      (ringJacobson_eq_maximalIdeal A).ge (contentWordLattice_le_iff.2 fun w hw => ?_)
    obtain ⟨b, hb⟩ := exists_sub_contentWordClassRep_mem (hw.mem_contentWordClasses (A := A))
    have h1 : contentWordClassRep A F u ⟨β, b⟩ ∈ Submodule.span A (Set.range
        fun b : ContentWordClassIndex A F u β => contentWordClassRep A F u ⟨β, b⟩) :=
      Submodule.subset_span ⟨b, rfl⟩
    simpa using add_mem (Submodule.mem_sup_right hb) (Submodule.mem_sup_left h1)

/-- The chosen words of all contents span the lattice of all words. -/
theorem span_range_contentWordClassRep :
    Submodule.span A (Set.range (contentWordClassRep A F u)) = wordLattice A F u := by
  simp only [Set.range_sigma_eq_iUnion_range, Submodule.span_iUnion,
    span_range_contentWordClassRep_mk, iSup_contentWordLattice]

end ClassRep

end TauCeti
