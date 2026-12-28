/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SetTheory.Forcing.ChainCondition
public import TauCeti.SetTheory.Forcing.FinitePartialFunction
public import Mathlib.Order.Filter.Cofinite
import TauCeti.SetTheory.Cardinal.DeltaSystem

/-!
# The Knaster property of finite partial functions

Finite partial functions with countably many values at each coordinate, ordered by reverse
extension, have the Knaster property: every uncountable set of conditions has an uncountable subset
of pairwise compatible conditions. Hence they have the countable chain condition. This holds for an
arbitrary set of coordinates; in particular Cohen forcing `Fn(I, 2)`, the case
`β := fun _ : I => Bool`, is Knaster and ccc for every `I`.

The proof applies the Δ-system lemma to the domains of an uncountable set of conditions, thinning
it so that the conditions also take the same values on the root. Two conditions of the resulting
uncountable set then agree at every coordinate they both decide, so they are compatible.

The Knaster property and the countable chain condition here are external: they concern all
uncountable sets of conditions, not those a ground model sees.

A second argument, which avoids the Δ-system lemma, finds two compatible conditions in a family
along a filter `F` containing the cofinite sets, when the family frequently consists of
conditions with at most `n` coordinates, each coordinate taking finitely many values. By induction
on `n`: if some coordinate is frequently decided, then it is frequently decided with one value,
and the remaining coordinates of those conditions are handled by induction; otherwise each
coordinate of a fixed condition is eventually undecided, and a later condition has its domain
disjoint from that of the fixed one, outside the coordinates already agreed on. Taking for `F`
the final segments of an ordinal, this is the combinatorial core of the chain condition of
finite partial functions computed in a ground model, where the size of a family is measured by
the ground and the pigeonhole principle on sizes is the only step to be carried out in the
ground.

## Main results

* `TauCeti.Forcing.FinitePartialFunction.isKnaster`: finite partial functions with countable values
  have the Knaster property.
* `TauCeti.Forcing.FinitePartialFunction.isCCC`: they have the countable chain condition.
* `TauCeti.Forcing.FinitePartialFunction.exists_ne_agree_of_frequently`: a family of conditions of
  bounded size, with finitely many values at each coordinate, has two agreeing members along any
  filter containing the cofinite sets.

## References

* Kenneth Kunen, *Set Theory: An Introduction to Independence Proofs*, Studies in Logic and the
  Foundations of Mathematics 102, North-Holland (1980), Chapter VII, Lemma 5.4.
* Thomas Jech, *Set Theory*, third millennium edition, Springer (2003), Theorem 14.4 (the countable
  chain condition of Cohen forcing).
-/

public section

universe u v

open Set

namespace TauCeti.Forcing.FinitePartialFunction

variable {ι : Type u} {β : ι → Type v}

/-- **The Knaster property of finite partial functions.** If every coordinate takes countably many
values, every uncountable set of finite partial functions has an uncountable subset of pairwise
compatible conditions. The set of coordinates is arbitrary. -/
theorem isKnaster [∀ i, Countable (β i)] : IsKnaster (FinitePartialFunction β) := by
  classical
  refine isKnaster_iff.2 fun A hA => ?_
  -- The domains form a Δ-system along which the lookups agree on the root.
  obtain ⟨B, hBA, hB, r, hr, hg⟩ := exists_isDeltaSystem_forall_apply_eq_of_not_countable
    (f := fun p : FinitePartialFunction β => (p.keys : Set ι)) (fun p _ => p.keys.finite_toSet)
    (fun p => p.lookup) hA
  refine ⟨B, hBA, hB, isLinked_iff.2 fun p hp q hq => exists_le_le_iff_agree.2 ?_⟩
  exact agree_iff_lookup_eq.2 fun i hip hiq =>
    hr.apply_eq_apply_of_mem_inter hg hp hq (mem_inter hip hiq)

/-- **The countable chain condition of finite partial functions.** If every coordinate takes
countably many values, every antichain of finite partial functions is countable. The set of
coordinates is arbitrary. -/
theorem isCCC [∀ i, Countable (β i)] : IsCCC (FinitePartialFunction β) :=
  isKnaster.isCCC

/-! ### Two agreeing conditions along a filter -/

section Filter

open Filter

variable {α : Type*} {F : Filter α}

/-- The step of `TauCeti.Forcing.FinitePartialFunction.exists_ne_agree_of_frequently` at which
every coordinate outside a finite root `R`, on which the conditions `q a` with `p a` have the same
lookups, is eventually undecided: then a condition `q b` decides no coordinate of a fixed `q a`
outside `R`, and the two agree. -/
private theorem exists_ne_agree_of_eventually_notMem_keys [DecidableEq ι] (hF : F ≤ cofinite)
    (q : α → FinitePartialFunction β) {R : Finset ι} {p : α → Prop} (hp : ∃ᶠ a in F, p a)
    (hR : ∀ a b, p a → p b → ∀ i ∈ R, (q a).lookup i = (q b).lookup i)
    (hout : ∀ i ∉ R, ∀ᶠ a in F, p a → i ∉ (q a).keys) :
    ∃ a b, p a ∧ p b ∧ a ≠ b ∧ (q a).Agree (q b) := by
  obtain ⟨a, ha⟩ := hp.exists
  have hev : ∀ᶠ b in F, b ≠ a ∧ ∀ i ∈ (q a).keys \ R, p b → i ∉ (q b).keys :=
    ((eventually_cofinite_ne a).filter_mono hF).and
      ((eventually_all_finset _).2 fun i hi ↦ hout i (Finset.mem_sdiff.1 hi).2)
  obtain ⟨b, hb, hba, hbR⟩ := (hp.and_eventually hev).exists
  refine ⟨a, b, ha, hb, Ne.symm hba, agree_iff_lookup_eq.2 fun i hia hib ↦ ?_⟩
  by_cases hi : i ∈ R
  · exact hR a b ha hb i hi
  · exact absurd hib (hbR i (Finset.mem_sdiff.2 ⟨hia, hi⟩) hb)

/-- **Two agreeing conditions along a filter.** Let `F` be a filter containing the cofinite sets,
and `q` a family of finite partial functions indexed by `α`, each coordinate taking finitely many
values. If a property `p` holds frequently along `F`, and `q a` has at most `n` coordinates
whenever `p a` holds, then two distinct indices `a` and `b` satisfying `p` have agreeing, hence
compatible, conditions `q a` and `q b`. -/
theorem exists_ne_agree_of_frequently [∀ i, Finite (β i)] (hF : F ≤ cofinite)
    (q : α → FinitePartialFunction β) {p : α → Prop} {n : ℕ} (hp : ∃ᶠ a in F, p a)
    (hn : ∀ a, p a → (q a).keys.card ≤ n) :
    ∃ a b, p a ∧ p b ∧ a ≠ b ∧ (q a).Agree (q b) := by
  classical
  -- Induction on the number `n` of coordinates outside the root.
  suffices h : ∀ (n : ℕ) (R : Finset ι) (p : α → Prop), (∃ᶠ a in F, p a) →
      (∀ a, p a → ((q a).keys \ R).card ≤ n) →
      (∀ a b, p a → p b → ∀ i ∈ R, (q a).lookup i = (q b).lookup i) →
      ∃ a b, p a ∧ p b ∧ a ≠ b ∧ (q a).Agree (q b) from
    h n ∅ p hp (by simpa using hn) (by simp)
  intro n
  induction n with
  | zero =>
    intro R p hp hn hR
    refine exists_ne_agree_of_eventually_notMem_keys hF q hp hR
      fun i hi ↦ .of_forall fun a ha hia ↦ ?_
    have h0 := Finset.card_eq_zero.1 (Nat.le_zero.1 (hn a ha))
    exact Finset.notMem_empty i (h0 ▸ Finset.mem_sdiff.2 ⟨hia, hi⟩)
  | succ n ih =>
    intro R p hp hn hR
    by_cases hout : ∀ i ∉ R, ∀ᶠ a in F, p a → i ∉ (q a).keys
    · exact exists_ne_agree_of_eventually_notMem_keys hF q hp hR hout
    simp only [not_forall, not_eventually, not_not] at hout
    obtain ⟨i, hiR, hi⟩ := hout
    -- The coordinate `i` is frequently decided, hence frequently with a single value `b`; add it
    -- to the root.
    obtain ⟨b, hb⟩ := frequently_exists.1 <| hi.mono fun a ⟨ha, hia⟩ ↦
      (mem_keys_iff_exists.1 hia).imp fun b hb ↦ And.intro ha hb
    obtain ⟨a, a', ⟨ha, -⟩, ⟨ha', -⟩, hne, hag⟩ :=
      ih (Insert.insert i R) (fun a ↦ p a ∧ (q a).lookup i = some b) hb
        (fun a ⟨ha, hab⟩ ↦ by
          have hia : i ∈ (q a).keys \ R :=
            Finset.mem_sdiff.2 ⟨mem_keys_iff_exists.2 ⟨b, hab⟩, hiR⟩
          rw [Finset.sdiff_insert, Finset.card_erase_of_mem hia]
          have := hn a ha
          omega)
        (fun a a' ⟨ha, hab⟩ ⟨ha', ha'b⟩ j hj ↦ by
          rcases Finset.mem_insert.1 hj with rfl | hj
          · rw [hab, ha'b]
          · exact hR a a' ha ha' j hj)
    exact ⟨a, a', ha, ha', hne, hag⟩

end Filter

end TauCeti.Forcing.FinitePartialFunction
