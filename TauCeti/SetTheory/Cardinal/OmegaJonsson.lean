/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Cofinite
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# `ω`-Jónsson functions and the Erdős–Hajnal theorem

An `ω`-Jónsson function for a type `A` assigns to every countably infinite subset of `A` an element
of `A`, in such a way that the countably infinite subsets of any `B ⊆ A` with as many elements as
`A` already realise every value. The Erdős–Hajnal theorem says that every infinite type has such a
function. In Kunen's proof that no nontrivial elementary embedding of the universe of sets into
itself exists, an `ω`-Jónsson function for the supremum `λ` of the critical sequence shows that the
pointwise image of `λ` is not a member of the target model.

The proof is that of Galvin and Prikry. Well-order `A` in order type the initial ordinal of `#A`, so
that every proper initial segment has fewer than `#A` elements, and choose a representative of every
class of subsets of `A` modulo finite sets. Send `s` to the greatest element of its representative
that lies below all of `s`. If `a₀ < a₁ < ⋯` is an increasing sequence, then for all large `n` this
function sends the tail `{aₙ₊₁, aₙ₊₂, …}` to `aₙ`. Suppose that every set of full cardinality had a
subset `B` of full cardinality on which the function omits some value `a` of the larger set. The
elements of `B` above `a` still form a set of full cardinality, so one could repeat this and get an
increasing sequence of omitted values, a contradiction. Hence the function is `ω`-Jónsson on some
subset of full cardinality, which is in bijection with `A`.

## Main definitions

* `TauCeti.IsOmegaJonsson`: `ω`-Jónsson functions.

## Main results

* `TauCeti.exists_isOmegaJonsson`: the Erdős–Hajnal theorem, that every infinite type has an
  `ω`-Jónsson function.
* `TauCeti.exists_isOmegaJonsson_iff`: a type has an `ω`-Jónsson function exactly when it is empty
  or infinite.

## References

* P. Erdős and A. Hajnal, *On a problem of B. Jónsson*, Bull. Acad. Polon. Sci. 14 (1966), 19–23.
* F. Galvin and K. Prikry, *Infinitary Jónsson algebras and partition relations*, Algebra
  Universalis 6 (1976), 367–376.
* A. Kanamori and M. Magidor, *The evolution of large cardinal axioms in set theory*, §17, p. 201.
* A. Kanamori, *The Higher Infinite*, §23.
-/

public section

universe u

open Cardinal Set Filter

namespace TauCeti

variable {A : Type u}

/-- A function `F` from the countably infinite subsets of `A` to `A` is *`ω`-Jónsson* when, for
every `B ⊆ A` of the same cardinality as `A`, every element of `A` is the value of `F` at some
countably infinite subset of `B`. -/
def IsOmegaJonsson (F : {s : Set A // s.Countable ∧ s.Infinite} → A) : Prop :=
  ∀ B : Set A, #B = #A → ∀ a : A, ∃ s : {s : Set A // s.Countable ∧ s.Infinite}, s.val ⊆ B ∧ F s = a

section API

variable {F : {s : Set A // s.Countable ∧ s.Infinite} → A}

/-- The defining property of an `ω`-Jónsson function. -/
theorem isOmegaJonsson_iff :
    IsOmegaJonsson F ↔ ∀ B : Set A, #B = #A → ∀ a : A,
      ∃ s : {s : Set A // s.Countable ∧ s.Infinite}, s.val ⊆ B ∧ F s = a :=
  Iff.rfl

/-- `F` is `ω`-Jónsson if and only if it maps the countably infinite subsets of `B` onto `A`, for
every `B ⊆ A` of the same cardinality as `A`. -/
theorem isOmegaJonsson_iff_image_eq_univ :
    IsOmegaJonsson F ↔ ∀ B : Set A, #B = #A → F '' {s | s.val ⊆ B} = univ := by
  simp [isOmegaJonsson_iff, eq_univ_iff_forall]

/-- An `ω`-Jónsson function takes every value. -/
theorem IsOmegaJonsson.surjective (hF : IsOmegaJonsson F) : Function.Surjective F := fun a ↦
  let ⟨s, _, hs⟩ := hF univ mk_univ a
  ⟨s, hs⟩

/-- A nonempty type with an `ω`-Jónsson function is infinite, since a finite type has no infinite
subset. -/
theorem IsOmegaJonsson.infinite [Nonempty A] (hF : IsOmegaJonsson F) : Infinite A := by
  obtain ⟨s, -⟩ := hF.surjective (Classical.arbitrary A)
  exact s.property.2.to_subtype.of_injective _ Subtype.val_injective

end API

/-- On a nonempty linear order there is a function on sets which, for every increasing sequence `a`,
recovers a term `a n` from the set of the terms after it. -/
private theorem exists_apply_image_Ioi_eq [LinearOrder A] [Nonempty A] :
    ∃ f : Set A → A, ∀ a : ℕ → A, StrictMono a → ∃ n, f (a '' Ioi n) = a n := by
  classical
  -- `R s` represents the class of `s` modulo finite sets.
  let q : Set A → Germ (cofinite : Filter A) Prop := fun s ↦ ((· ∈ s : A → Prop) : Germ _ _)
  let R : Set A → Set A := fun s ↦ Function.invFun q (q s)
  let f : Set A → A := fun s ↦
    if h : ∃ x, IsGreatest {x ∈ R s | ∀ y ∈ s, x < y} x then h.choose else Classical.arbitrary A
  refine ⟨f, fun a ha ↦ ?_⟩
  -- The representative of the range agrees with the range off a finite set.
  have hq : q (R (range a)) = q (range a) := Function.invFun_eq ⟨_, rfl⟩
  have hD : {x | ¬(x ∈ R (range a) ↔ x ∈ range a)}.Finite :=
    eventually_cofinite.1 (eventuallyEqSet_iff.1 (eventuallyEqSet_iff'.2 (Germ.coe_eq.1 hq)))
  -- For large `n`, the representative contains `a n`, and no point of the finite set lies strictly
  -- between `a n` and `a (n + 1)`. Points of the finite set above the whole sequence do no harm.
  have h₁ : ∀ᶠ n in atTop, a n ∈ R (range a) := by
    have := ha.injective.tendsto_cofinite.eventually hD.compl_mem_cofinite
    rw [Nat.cofinite_eq_atTop] at this
    filter_upwards [this] with n hn
    simpa using hn
  have h₂ : ∀ᶠ n in atTop, ∀ x ∈ {x | ¬(x ∈ R (range a) ↔ x ∈ range a)},
      x < a (n + 1) → x ≤ a n := by
    refine hD.eventually_all.2 fun x _ ↦ ?_
    by_cases hx : ∃ m, x ≤ a m
    · obtain ⟨m, hm⟩ := hx
      filter_upwards [eventually_ge_atTop m] with n hn _ using hm.trans (ha.monotone hn)
    · push Not at hx
      exact .of_forall fun n hn ↦ absurd hn (hx _).not_gt
  obtain ⟨n, hn₁, hn₂⟩ := (h₁.and h₂).exists
  have hR : R (a '' Ioi n) = R (range a) := by
    have htail : a '' Ioi n =ᶠ[cofinite] range a := by
      rw [eventuallyEqSet_iff]
      filter_upwards [((finite_Iic n).image a).compl_mem_cofinite] with x hx
      refine ⟨fun h ↦ image_subset_range _ _ h, ?_⟩
      rintro ⟨m, rfl⟩
      exact mem_image_of_mem a (mem_Ioi.2 (not_le.1 fun hm ↦ hx (mem_image_of_mem a hm)))
    exact congrArg (Function.invFun q) (Germ.coe_eq.2 (eventuallyEqSet_iff'.1 htail))
  have hgr : IsGreatest {x ∈ R (a '' Ioi n) | ∀ y ∈ a '' Ioi n, x < y} (a n) := by
    rw [hR]
    refine ⟨⟨hn₁, forall_mem_image.2 fun m hm ↦ ha hm⟩, fun x ⟨hxR, hx⟩ ↦ ?_⟩
    have hxn : x < a (n + 1) := hx _ (mem_image_of_mem a (mem_Ioi.2 n.lt_succ_self))
    by_cases hxa : x ∈ range a
    · obtain ⟨m, rfl⟩ := hxa
      exact ha.monotone (Nat.lt_succ_iff.1 (ha.lt_iff_lt.1 hxn))
    · exact hn₂ x (fun h ↦ hxa (h.1 hxR)) hxn
  refine ⟨n, ?_⟩
  have h : ∃ x, IsGreatest {x ∈ R (a '' Ioi n) | ∀ y ∈ a '' Ioi n, x < y} x := ⟨_, hgr⟩
  simp only [f, dite_eq_left h]
  exact h.choose_spec.unique hgr

/-- For every infinite type `A` there are a function `f` on the subsets of `A` and a subset `C` of
full cardinality such that `f` maps the countably infinite subsets of any `B ⊆ C` of full
cardinality onto a set containing `C`. -/
private theorem exists_subset_forall_exists_apply_eq (A : Type u) [Infinite A] :
    ∃ (f : Set A → A) (C : Set A), #C = #A ∧ ∀ B ⊆ C, #B = #A → ∀ a ∈ C,
      ∃ s ⊆ B, s.Countable ∧ s.Infinite ∧ f s = a := by
  obtain ⟨_, _, hA⟩ := exists_ord_eq_type_lt A
  obtain ⟨f, hf⟩ := exists_apply_image_Ioi_eq (A := A)
  refine ⟨f, ?_⟩
  by_contra! h
  -- Every `C` of full cardinality has a smaller one `B C` on which `f` omits the value `p C ∈ C`.
  choose! B hBC hB p hpC hp using h
  have hnext (C : Set A) (hC : #C = #A) : #(B C ∩ Ioi (p C) : Set A) = #A := by
    have hinf : (B C).Infinite := aleph0_le_mk_set.1 (hB C hC ▸ aleph0_le_mk A)
    have hlt : #(Iic (p C)) < #(B C) := hB C hC ▸ mk_Iic_lt _ hA (aleph0_le_mk A)
    rw [← compl_Iic, ← sdiff_eq, mk_sdiff_eq_left hinf hlt, hB C hC]
  let C : ℕ → {C : Set A // #C = #A} := fun n ↦
    n.rec ⟨univ, mk_univ⟩ fun _ C ↦ ⟨B C ∩ Ioi (p C), hnext C C.property⟩
  have hsucc (n : ℕ) : (C (n + 1)).val = B (C n).val ∩ Ioi (p (C n).val) := rfl
  have hanti : Antitone fun n ↦ (C n).val := antitone_nat_of_succ_le fun n ↦
    (hsucc n).trans_subset (inter_subset_left.trans (hBC _ (C n).property))
  -- The omitted values increase, and those after the `n`-th one lie in `B (C n)`.
  have hmem {n m : ℕ} (h : n < m) : p (C m).val ∈ B (C n).val ∩ Ioi (p (C n).val) :=
    hsucc n ▸ hanti h (hpC _ (C m).property)
  obtain ⟨n, hn⟩ := hf (fun n ↦ p (C n).val) fun _ _ h ↦ (hmem h).2
  have hinj : Function.Injective fun n ↦ p (C n).val :=
    StrictMono.injective fun _ _ h ↦ (hmem h).2
  exact hp _ (C n).property _ (image_subset_iff.2 fun _ hm ↦ (hmem hm).1)
    ((to_countable _).image _) ((Ioi_infinite n).image hinj.injOn) hn

/-- The **Erdős–Hajnal theorem**: every infinite type has an `ω`-Jónsson function. -/
theorem exists_isOmegaJonsson (A : Type u) [Infinite A] :
    ∃ F : {s : Set A // s.Countable ∧ s.Infinite} → A, IsOmegaJonsson F := by
  classical
  obtain ⟨f, C, hC, h⟩ := exists_subset_forall_exists_apply_eq A
  -- Carry the restriction of `f` to subsets of `C` along a bijection `C ≃ A`.
  obtain ⟨e⟩ := Cardinal.eq.1 hC
  let g : A → A := fun a ↦ e.symm a
  have hg : Function.Injective g := Subtype.val_injective.comp e.symm.injective
  have hgC (t : Set A) (ht : t ⊆ C) : g '' (g ⁻¹' t) = t :=
    image_preimage_eq_of_subset fun x hx ↦ ⟨e ⟨x, ht hx⟩, by simp [g]⟩
  refine ⟨fun s ↦ if hs : f (g '' s) ∈ C then e ⟨_, hs⟩ else Classical.arbitrary A,
    fun B hB a ↦ ?_⟩
  have hBC : g '' B ⊆ C := image_subset_iff.2 fun a _ ↦ (e.symm a).property
  obtain ⟨t, htB, htc, hti, hta⟩ :=
    h (g '' B) hBC ((mk_image_eq hg).trans hB) (g a) (e.symm a).property
  have htg := hgC t (htB.trans hBC)
  refine ⟨⟨g ⁻¹' t, htc.preimage hg, .of_image g (htg.symm ▸ hti)⟩, ?_, ?_⟩
  · exact (preimage_mono htB).trans (preimage_image_eq B hg).subset
  · have hfC : f (g '' (g ⁻¹' t)) = e.symm a := by rw [htg, hta]
    simp [hfC]

/-- A type has an `ω`-Jónsson function if and only if it is empty or infinite. -/
theorem exists_isOmegaJonsson_iff :
    (∃ F : {s : Set A // s.Countable ∧ s.Infinite} → A, IsOmegaJonsson F) ↔
      IsEmpty A ∨ Infinite A := by
  refine ⟨fun ⟨F, hF⟩ ↦ ?_, ?_⟩
  · cases isEmpty_or_nonempty A
    exacts [.inl ‹_›, .inr hF.infinite]
  · rintro (_ | _)
    · exact ⟨fun s ↦ s.property.2.nonempty.some, fun _ _ ↦ isEmptyElim⟩
    · exact exists_isOmegaJonsson A

end TauCeti
