/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.String.Linked
import TauCeti.Logic.Relation

/-!
# Intervals of matching positions

For arbitrary words each projection of a connected component is an interval.
A projection is injective if the opposite word is reduced. When both outer
words are reduced, all matches through two components sharing a middle word
lie in one outer component (`quot_mk_eq_of_middle`). For admissible input components,
a nonempty composite is then admissible, as is the diagonal of a reduced word.
-/

public section

namespace TauCeti.PathAlgebra.Position

open _root_.Quiver
open _root_.Quiver.Path (Position)
open _root_.Quiver.Path.Position (ext_length)
open Relation

universe u v

variable {Q : Type u} [Quiver.{v} Q] {a b c d f g : Symmetrify Q}
variable {w : Path a b} {w' : Path c d} {w'' : Path f g}
variable {p q r : Position w × Position w'}

private def Forward (p q : Position w × Position w') : Prop :=
  SymmGen MatchingStep p q ∧ q.1.left.length = p.1.left.length + 1

private theorem orient (h : SymmGen MatchingStep p q) : Forward p q ∨ Forward q p := by
  have h' : q.1.left.length = p.1.left.length + 1 ∨
      p.1.left.length = q.1.left.length + 1 := by
    rcases h with h | h <;> obtain ⟨_, _, _, he, -⟩ := matchingStep_iff.mp h
    · exact he.left_length_eq_or_eq
    · exact or_comm.mp he.left_length_eq_or_eq
  exact Or.imp (fun e => ⟨h, e⟩) (fun e => ⟨SymmGen.symm h, e⟩) h'

private theorem forward_le (h : ReflTransGen Forward p q) :
    p.1.left.length ≤ q.1.left.length := by
  have hl := ReflTransGen.lift (p := (· ≤ ·))
    (fun s : Position w × Position w' => s.1.left.length)
    (fun _ _ e => (Nat.le_succ _).trans e.2.ge) p q h
  rwa [reflTransGen_eq_self] at hl

private theorem eq_of_forward (h : ReflTransGen Forward p q)
    (hle : q.1.left.length ≤ p.1.left.length) : p = q := by
  by_contra hne
  exact hle.not_gt (ReflTransGen.lt_of_forall_ne
    (g := fun s : Position w × Position w' => s.1.left.length)
    (fun _ _ e _ => Nat.lt_of_succ_le e.2.ge) (reflTransGen_swap.mpr h) hne)

private theorem neighbor_eq (hw' : w'.IsReduced) (h : SymmGen MatchingStep p q)
    (e : SymmGen MatchingStep p r)
    (he : q.1.left.length = r.1.left.length) : q = r := by
  obtain ⟨x, y⟩ := p
  obtain ⟨u, v⟩ := q
  obtain ⟨s, t⟩ := r
  have hu : u = s := ext_length he
  subst s
  exact Prod.ext rfl (symmGen_matchingStep_right_unique hw' h e)

private theorem forward_biUnique (hw' : w'.IsReduced) :
    Relator.BiUnique (Forward (w := w) (w' := w')) := by
  constructor
  · intro p q r hp hq
    exact neighbor_eq hw' (SymmGen.symm hp.1) (SymmGen.symm hq.1)
      (Nat.add_right_cancel (hp.2.symm.trans hq.2))
  · intro p q r hq hr
    exact neighbor_eq hw' hq.1 hr.1 (hq.2.trans hr.2.symm)

private theorem ascend (hw' : w'.IsReduced)
    (h : Quot.mk MatchingStep p = Quot.mk MatchingStep q)
    (hle : p.1.left.length ≤ q.1.left.length) : ReflTransGen Forward p q := by
  rw [Quot.eq, ← reflTransGen_symmGen] at h
  have path : ReflTransGen (SymmGen Forward) p q :=
    ReflTransGen.mono (fun _ _ => orient) p q h
  rw [reflTransGen_symmGen, eqvGen_iff_reflTransGen_or (forward_biUnique hw')] at path
  rcases path with e | e
  · exact e
  · obtain rfl := eq_of_forward e hle
    exact .refl

/-- The first projection is injective on each component when the second word is reduced. -/
theorem eq_of_quot_mk_eq_of_fst_eq (hw' : w'.IsReduced)
    (h : Quot.mk MatchingStep p = Quot.mk MatchingStep q) (he : p.1 = q.1) : p = q := by
  have hl := congrArg (fun x : Position w => x.left.length) he
  exact eq_of_forward (ascend hw' h hl.le) hl.ge

/-- Each source position occurs at most once per component when the opposite word
is reduced. -/
theorem right_unique (hw' : w'.IsReduced)
    {C : Quot (MatchingStep (w := w) (w' := w'))}
    {x : Position w} {y z : Position w'} (h : Quot.mk MatchingStep (x, y) = C)
    (e : Quot.mk MatchingStep (x, z) = C) : y = z :=
  congrArg Prod.snd (eq_of_quot_mk_eq_of_fst_eq hw' (h.trans e.symm) rfl)

/-- Each target position occurs at most once per component when the opposite word
is reduced. -/
theorem left_unique (hw : w.IsReduced)
    {C : Quot (MatchingStep (w := w) (w' := w'))}
    {x y : Position w} {z : Position w'} (h : Quot.mk MatchingStep (x, z) = C)
    (e : Quot.mk MatchingStep (y, z) = C) : x = y :=
  congrArg Prod.snd
    (eq_of_quot_mk_eq_of_fst_eq hw (quot_mk_swap_eq_quot_mk_swap (h.trans e.symm)) rfl)

/-- The first projection of a component contains every intermediate cut. -/
theorem exists_right_quot_mk_eq (h : Quot.mk MatchingStep p = Quot.mk MatchingStep q)
    (x : Position w)
    (lo : p.1.left.length ≤ x.left.length) (hi : x.left.length ≤ q.1.left.length) :
    ∃ y : Position w', Quot.mk MatchingStep (x, y) = Quot.mk MatchingStep p := by
  rw [Quot.eq, ← reflTransGen_symmGen] at h
  induction h with
  | refl =>
    obtain rfl := ext_length (le_antisymm hi lo)
    exact ⟨p.2, rfl⟩
  | @tail s t path e ih =>
    by_cases he : x.left.length ≤ s.1.left.length
    · exact ih he
    have hx : x = t.1 := by
      apply ext_length
      rcases orient e with h | h <;> have := h.2 <;> omega
    subst x
    refine ⟨t.2, Eq.symm ?_⟩
    rw [Quot.eq, ← reflTransGen_symmGen]
    exact path.tail e

/-- The second projection of a component contains every intermediate cut. -/
theorem exists_left_quot_mk_eq (h : Quot.mk MatchingStep p = Quot.mk MatchingStep q)
    (y : Position w')
    (lo : p.2.left.length ≤ y.left.length) (hi : y.left.length ≤ q.2.left.length) :
    ∃ x : Position w, Quot.mk MatchingStep (x, y) = Quot.mk MatchingStep p := by
  obtain ⟨x, e⟩ := exists_right_quot_mk_eq (quot_mk_swap_eq_quot_mk_swap h) y lo hi
  exact ⟨x, quot_mk_swap_eq_quot_mk_swap e⟩

private theorem synchronize (h : ReflTransGen Forward p q)
    {s t : Position w × Position w''} (g : ReflTransGen Forward s t)
    (start : p.1 = s.1) (finish : q.1 = t.1) :
    Quot.mk MatchingStep (p.2, s.2) = Quot.mk MatchingStep (q.2, t.2) := by
  induction h generalizing t with
  | refl =>
    have he := eq_of_forward g (le_of_eq (congrArg
      (fun x : Position w => x.left.length) (finish.symm.trans start)))
    subst t
    rfl
  | @tail r q path e ih =>
    rcases g.cases_tail with he | ⟨u, gu, et⟩
    · subst t
      have hl := forward_le path
      have hh := e.2
      rw [finish, ← start] at hh
      omega
    have hr : r.1 = u.1 := by
      apply ext_length
      exact Nat.add_right_cancel (e.2.symm.trans
        ((congrArg (fun x : Position w => x.left.length) finish).trans et.2))
    refine (ih gu hr).trans ?_
    have h₁ : SymmGen MatchingStep (r.2, r.1) (q.2, q.1) := symmGen_matchingStep_swap e.1
    rw [hr, finish] at h₁
    exact Quot.eqvGen_sound (symmGen_le_eqvGen _ _ _ (symmGen_matchingStep_comp h₁ et.1))

/-- Two matches through the same middle word determine a single outer component. -/
theorem quot_mk_eq_of_middle (hw : w.IsReduced) (hw'' : w''.IsReduced)
    {x x' : Position w} {y y' : Position w'} {z z' : Position w''}
    (h : Quot.mk MatchingStep (x, y) = Quot.mk MatchingStep (x', y'))
    (e : Quot.mk MatchingStep (y, z) = Quot.mk MatchingStep (y', z')) :
    Quot.mk MatchingStep (x, z) = Quot.mk MatchingStep (x', z') := by
  rcases le_total y.left.length y'.left.length with hl | hl
  · exact synchronize (ascend hw (quot_mk_swap_eq_quot_mk_swap h) hl) (ascend hw'' e hl) rfl rfl
  · exact (synchronize (ascend hw (quot_mk_swap_eq_quot_mk_swap h.symm) hl)
      (ascend hw'' e.symm hl) rfl rfl).symm

variable (C : AdmissibleComponent w w') (D : AdmissibleComponent w' w'')

/-- The admissible outer component containing a pair matched through a middle cut. -/
def composite {p : Position w × Position w''} (h : Through C D p) :
    AdmissibleComponent w w'' :=
  ⟨Quot.mk MatchingStep p, isAdmissible_of_through C D h⟩

@[simp]
theorem composite_val {p : Position w × Position w''} (h : Through C D p) :
    (composite C D h).val = Quot.mk MatchingStep p := (rfl)

/-- With reduced outer words the composite consists of all pairs matched through
the middle word, independently of the original witness. -/
theorem quot_mk_eq_composite_iff (hw : w.IsReduced) (hw'' : w''.IsReduced)
    {p : Position w × Position w''} (h : Through C D p) (q : Position w × Position w'') :
    Quot.mk MatchingStep q = (composite C D h).val ↔ Through C D q := by
  rw [composite_val]
  refine ⟨fun he => (through_congr C D he).mpr h, ?_⟩
  obtain ⟨y, hy, hz⟩ := (through_iff C D).mp h
  rw [through_iff]
  rintro ⟨t, ht, hu⟩
  exact quot_mk_eq_of_middle hw hw'' (ht.trans hy.symm) (hu.trans hz.symm)

/-- For reduced outer words, every witness gives the same composite component. -/
theorem composite_eq (hw : w.IsReduced) (hw'' : w''.IsReduced)
    {p q : Position w × Position w''} (h : Through C D p) (h' : Through C D q) :
    composite C D h = composite C D h' := by
  apply Subtype.ext
  rw [composite_val]
  exact (quot_mk_eq_composite_iff C D hw hw'' h' p).mpr h

/-- The diagonal component of a reduced word, based at its initial cut. -/
def diagonal (hw : w.IsReduced) : AdmissibleComponent w w :=
  let o : Position w := ⟨a, Path.nil, w, Path.nil_comp w⟩
  ⟨Quot.mk MatchingStep (o, o), by
    apply isAdmissible_iff.mpr
    rintro ⟨x, y⟩ h
    obtain rfl := right_unique hw h (quot_mk_self_eq_quot_mk_self x o)
    refine ⟨rfl, ?_, ?_⟩ <;> intro i j e t he <;> exact ⟨t, he⟩⟩

/-- Two cuts lie on the diagonal precisely when they coincide. -/
@[simp]
theorem quot_mk_eq_diagonal_iff (hw : w.IsReduced) (x y : Position w) :
    Quot.mk MatchingStep (x, y) = (diagonal hw).val ↔ x = y := by
  have hx : Quot.mk MatchingStep (x, x) = (diagonal hw).val :=
    quot_mk_self_eq_quot_mk_self x ⟨a, Path.nil, w, Path.nil_comp w⟩
  exact ⟨fun h => right_unique hw hx h, fun h => h ▸ hx⟩

end TauCeti.PathAlgebra.Position
