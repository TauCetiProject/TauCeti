/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.Band.Class
public import TauCeti.RepresentationTheory.Quiver.String.Finiteness
import TauCeti.Combinatorics.Quiver.BoundedPaths

/-!
# Finiteness of strings and the absence of bands

For a finite quiver with all sufficiently long paths killed, the strings up to
inversion form a finite set exactly when there are no bands. This is the word
combinatorics behind the representation-finiteness criterion of A. Skowroński and
J. Waschbüsch, *Representation-finite biserial algebras* (1983), Theorem 1.

Cut a long string into blocks too long to have a single orientation. A repeated
block gives a factor `uvu`. Gluing across `u` gives the square of the loop `uv`.
Its primitive root is a band. The converse uses the distinct lengths of the
powers of a band, which remain distinct after inversion.
-/

public section

namespace TauCeti.PathAlgebra

open _root_.Quiver
open _root_.Quiver.Path (IsInfix isInfix_comp_left isInfix_comp_right)

universe u v w

variable {k : Type w} [Semiring k] {Q : Type u} [Quiver.{v} Q] [Finite Q]
  {I : Ideal (pathAlgebra k Q)} {a b : Symmetrify Q}

/-- Powers of a band give infinitely many distinct classes even after inversion. -/
theorem IsBand.infinite_stringClass {p : Path a a} (h : IsBand I p) :
    Infinite (StringClass I) := by
  refine Infinite.of_injective
    (fun n => StringClass.mk ⟨⟨a, a, p.loopPow n⟩, h.powers n⟩) ?_
  intro m n e
  apply Nat.mul_right_cancel (Nat.pos_of_ne_zero h.length_ne_zero)
  simpa only [StringClass.length_mk, Path.length_loopPow] using congrArg StringClass.length e

private theorem length_lt_of_no_band_infix {p : Path a b} (h : IsString I p)
    (he : ∀ {i : Symmetrify Q} (q : Path i i), IsBand I q → ¬ IsInfix q p)
    {n : ℕ} (hn : 0 < n)
    (hI : ∀ x : Quiver.TotalPath Q, n ≤ x.2.2.length → ofPath x ∈ I)
    (s : Finset (Quiver.TotalPath (Symmetrify Q)))
    (hs : ∀ {i j : Symmetrify Q} (u : Path i j),
      u.length = n → IsInfix u p → ⟨i, j, u⟩ ∈ s) :
    p.length < (s.card + 1) * n := by
  classical
  induction s using Finset.strongInductionOn generalizing a p with
  | _ s ih =>
    by_cases hlen : n ≤ p.length
    · obtain ⟨c, u, r, rfl, hu⟩ := p.exists_eq_comp_of_le_length hlen
      have hm := hs u hu (isInfix_comp_right u r)
      -- A second occurrence in the suffix would make the intervening loop repeatable.
      have hnr : ¬ IsInfix u r := by
        rw [Path.isInfix_def]
        rintro ⟨v, t, rfl⟩
        rw [← Path.comp_assoc, ← Path.comp_assoc] at h he
        have huv := h.prefix.prefix
        obtain ⟨hd, hi⟩ := huv.prefix.not_direct_and_not_inverse_of_le_length hn hI hu.ge
        have hsq := h.prefix.glue huv hd hi
        rw [Path.comp_assoc (u.comp v)] at hsq
        have hlen' : n ≤ (u.comp v).length := by simp [hu]
        obtain ⟨hd', hi'⟩ := huv.not_direct_and_not_inverse_of_le_length hn hI hlen'
        obtain ⟨q, k, hq, heq⟩ := hsq.exists_isBand_of_square hd' hi'
        have hf : IsInfix q (u.comp v) := by
          rw [heq, Path.loopPow_succ]
          exact isInfix_comp_left _ _
        exact he q hq ((hf.trans (isInfix_comp_right _ _)).trans (isInfix_comp_right _ _))
      -- The suffix uses one fewer block of length n.
      have hr := ih _ (Finset.erase_ssubset hm) h.suffix
        (fun q hq hf => he q hq (hf.trans (isInfix_comp_left u r))) (by
        intro i j w hw hf
        refine Finset.mem_erase.mpr ⟨?_, hs w hw (hf.trans (isInfix_comp_left u r))⟩
        rintro e
        cases e
        exact hnr hf)
      rw [Finset.card_erase_add_one hm] at hr
      rw [Path.length_comp, hu, Nat.succ_mul]
      omega
    · rw [Nat.succ_mul]
      omega

section Finite

variable [∀ i j : Q, Finite (i ⟶ j)]

/-- Suppose all paths of length at least `n > 0` vanish and there are `m` oriented
strings of length `n`. Every string of length at least `(m + 1) * n` contains a band. -/
theorem IsString.exists_isBand_of_le_length {p : Path a b} (h : IsString I p)
    {n : ℕ} (hn : 0 < n)
    (hI : ∀ x : Quiver.TotalPath Q, n ≤ x.2.2.length → ofPath x ∈ I)
    (hl : ({x : Quiver.TotalPath (Symmetrify Q) | IsString I x.2.2 ∧ x.2.2.length = n}.ncard + 1)
      * n ≤ p.length) :
    ∃ (i : Symmetrify Q) (q : Path i i), IsBand I q ∧ IsInfix q p := by
  let (i j : Q) : Fintype (i ⟶ j) := Fintype.ofFinite (i ⟶ j)
  have hf : {x : Quiver.TotalPath (Symmetrify Q) | IsString I x.2.2 ∧ x.2.2.length = n}.Finite :=
    (Quiver.finite_setOf_length_le n).subset fun _ hx => hx.2.le
  rw [Set.ncard_eq_toFinset_card _ hf] at hl
  by_contra he
  refine hl.not_gt (length_lt_of_no_band_infix h (fun q hq hw => he ⟨_, q, hq, hw⟩)
    hn hI hf.toFinset ?_)
  exact fun u hu hw => hf.mem_toFinset.mpr ⟨h.infix hw, hu⟩

/-- There are only finitely many band classes of length at most a given bound. -/
theorem BandClass.finite_setOf_length_le (I : Ideal (pathAlgebra k Q)) (n : ℕ) :
    {b : BandClass I | b.length ≤ n}.Finite := by
  let (i j : Q) : Fintype (i ⟶ j) := Fintype.ofFinite (i ⟶ j)
  let f (x : OrientedBand I) : Quiver.TotalPath (Symmetrify Q) := ⟨x.base, x.base, x.word⟩
  have hf : Function.Injective f := by
    rintro ⟨a, p, hp⟩ ⟨b, q, hq⟩ e
    cases e
    rfl
  have h : {x : OrientedBand I | x.word.length ≤ n}.Finite :=
    (Quiver.finite_setOf_length_le (V := Symmetrify Q) n).preimage hf.injOn
  refine Set.Finite.of_preimage ?_ mk_surjective
  simpa only [Set.preimage_ofPred_eq, length_mk] using h

/-- Over a finite quiver, if all sufficiently long paths vanish then there are
finitely many string classes exactly when there are no band classes. -/
theorem finite_stringClass_iff_isEmpty_bandClass
    (hI : ∃ n, ∀ x : Quiver.TotalPath Q, n ≤ x.2.2.length → ofPath x ∈ I) :
    Finite (StringClass I) ↔ IsEmpty (BandClass I) := by
  constructor
  · intro h
    refine ⟨fun b => ?_⟩
    obtain ⟨x, rfl⟩ := BandClass.mk_surjective b
    exact x.isBand.infinite_stringClass.false
  intro he
  obtain ⟨n, hn⟩ := hI
  let m := {x : Quiver.TotalPath (Symmetrify Q) | IsString I x.2.2 ∧ x.2.2.length = n + 1}.ncard
  apply Set.finite_univ_iff.mp
  apply (StringClass.finite_setOf_length_lt I ((m + 1) * (n + 1))).subset
  rintro s -
  obtain ⟨⟨⟨a, b, p⟩, h⟩, rfl⟩ := StringClass.mk_surjective s
  rw [Set.mem_ofPred_eq, StringClass.length_mk]
  apply lt_of_not_ge
  intro hl
  obtain ⟨i, q, hq, -⟩ := h.exists_isBand_of_le_length (Nat.succ_pos n)
    (fun x hx => hn x (Nat.le_of_succ_le hx)) hl
  exact he.false (BandClass.mk ⟨i, q, hq⟩)

end Finite

end TauCeti.PathAlgebra
