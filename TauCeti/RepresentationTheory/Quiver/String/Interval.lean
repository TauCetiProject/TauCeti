/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.String.Linked

/-!
# Intervals of matching positions

Orient the edges by increasing prefix length on the first word. A walk can be
straightened by deleting immediate returns, since a fixed neighbour on the first
word determines the other endpoint. This gives injectivity and convexity of both
projections and lets us synchronize two walks along their common word.
-/

public section

namespace TauCeti.PathAlgebra.Position

open _root_.Quiver
open _root_.Quiver.Path (Position)
open _root_.Quiver.Path.Position (ext_length)
open Relation

universe u v t

variable {Q : Type u} [Quiver.{v} Q] {a b c d f g : Symmetrify Q}
variable {w : Path a b} {w' : Path c d} {w'' : Path f g}
variable {p q r : Position w × Position w'}

private theorem quot_eq_of_link (h : SymmGen MatchingStep p q) :
    Quot.mk MatchingStep p = Quot.mk MatchingStep q :=
  Or.elim h (fun e => Quot.sound e) (fun e => (Quot.sound e).symm)

theorem MatchingStep.swap_pair (h : MatchingStep p q) : MatchingStep p.swap q.swap := by
  obtain ⟨i, j, e, h₁, h₂⟩ := matchingStep_iff.mp h
  exact matchingStep_iff.mpr ⟨i, j, e, h₂, h₁⟩

private theorem swap_link (h : SymmGen MatchingStep p q) : SymmGen MatchingStep p.swap q.swap :=
  Or.imp MatchingStep.swap_pair MatchingStep.swap_pair h

private theorem walk_of_eq (h : Quot.mk MatchingStep p = Quot.mk MatchingStep q) :
    ReflTransGen (SymmGen MatchingStep) p q := by
  have he := Quot.eqvGen_exact h
  rw [← Relation.reflTransGen_symmGen] at he
  exact he

theorem swap_quot_eq (h : Quot.mk MatchingStep p = Quot.mk MatchingStep q) :
    Quot.mk MatchingStep p.swap = Quot.mk MatchingStep q.swap := by
  replace h := walk_of_eq h
  induction h with
  | refl => rfl
  | tail _ e ih => exact ih.trans (quot_eq_of_link (swap_link e))

private def Forward (p q : Position w × Position w') : Prop :=
  SymmGen MatchingStep p q ∧ q.1.left.length = p.1.left.length + 1

private theorem orient (h : SymmGen MatchingStep p q) : Forward p q ∨ Forward q p := by
  have step_lengths {i j : Q} {e : i ⟶ j} {x y : Position w} (he : Step e x y) :
      y.left.length = x.left.length + 1 ∨ x.left.length = y.left.length + 1 := by
    rcases step_iff.mp he with he | he
    · exact Or.inl (he.left_length_eq.trans
        (congrArg (x.left.length + ·) (Path.length_toPath e.toPos)))
    · exact Or.inr (he.left_length_eq.trans
        (congrArg (y.left.length + ·) (Path.length_toPath e.toNeg)))
  have h' : q.1.left.length = p.1.left.length + 1 ∨
      p.1.left.length = q.1.left.length + 1 := by
    rcases h with h | h <;> obtain ⟨_, _, _, he, -⟩ := matchingStep_iff.mp h
    · exact step_lengths he
    · exact or_comm.mp (step_lengths he)
  exact Or.imp (fun e => ⟨h, e⟩) (fun e => ⟨SymmGen.symm h, e⟩) h'

private theorem forward_le (h : ReflTransGen Forward p q) :
    p.1.left.length ≤ q.1.left.length := by
  induction h with
  | refl => exact le_rfl
  | tail _ e ih => exact (ih.trans (Nat.le_succ _)).trans e.2.ge

private theorem eq_of_forward (h : ReflTransGen Forward p q)
    (hle : q.1.left.length ≤ p.1.left.length) : p = q := by
  rcases h.cases_tail with he | ⟨r, hr, e⟩
  · exact he.symm
  · have hl := forward_le hr
    have := e.2
    omega

variable {k : Type t} [Semiring k] [Finite Q] {I : Ideal (pathAlgebra k Q)}

private theorem neighbour_eq (hw' : IsString I w') (h : SymmGen MatchingStep p q)
    (e : SymmGen MatchingStep p r)
    (he : q.1.left.length = r.1.left.length) : q = r := by
  obtain ⟨x, y⟩ := p
  obtain ⟨u, v⟩ := q
  obtain ⟨s, t⟩ := r
  have hu : u = s := ext_length he
  subst s
  exact Prod.ext rfl (linked_unique hw' h e)

private theorem straighten (hw' : IsString I w')
    (h : ReflTransGen (SymmGen MatchingStep) p q) :
    ReflTransGen Forward p q ∨ ReflTransGen Forward q p := by
  induction h with
  | refl => exact Or.inl .refl
  | @tail s t _ e ih =>
    rcases ih with hs | hs
    · rcases orient e with he | he
      · exact Or.inl (hs.tail he)
      rcases hs.cases_tail with hsp | ⟨r, hr, ers⟩
      · subst s
        exact Or.inr (.single he)
      have hrt := neighbour_eq hw' (SymmGen.symm ers.1) e
        (Nat.add_right_cancel (ers.2.symm.trans he.2))
      subst t
      exact Or.inl hr
    · rcases orient e with he | he
      · rcases hs.cases_head with hsp | ⟨r, hr, ers⟩
        · subst s
          exact Or.inl (.single he)
        have hrt := neighbour_eq hw' hr.1 e (hr.2.trans he.2.symm)
        subst t
        exact Or.inr ers
      exact Or.inr (.head he hs)

private theorem ascend (hw' : IsString I w')
    (h : Quot.mk MatchingStep p = Quot.mk MatchingStep q)
    (hle : p.1.left.length ≤ q.1.left.length) : ReflTransGen Forward p q := by
  rcases straighten hw' (walk_of_eq h) with e | e
  · exact e
  · obtain rfl := eq_of_forward e hle
    exact .refl

/-- The first projection is injective on each component when the second word is a string. -/
theorem unique_over (hw' : IsString I w')
    (h : Quot.mk MatchingStep p = Quot.mk MatchingStep q) (he : p.1 = q.1) : p = q := by
  have hl := congrArg (fun x : Position w => x.left.length) he
  exact eq_of_forward (ascend hw' h hl.le) hl.ge

/-- Each source position occurs at most once in a graph map. -/
theorem right_unique (hw' : IsString I w') {C : AdmissibleComponent w w'}
    {x : Position w} {y z : Position w'} (h : Quot.mk MatchingStep (x, y) = C.val)
    (e : Quot.mk MatchingStep (x, z) = C.val) : y = z :=
  congrArg Prod.snd (unique_over hw' (h.trans e.symm) rfl)

/-- Each target position occurs at most once in a graph map. -/
theorem left_unique (hw : IsString I w) {C : AdmissibleComponent w w'}
    {x y : Position w} {z : Position w'} (h : Quot.mk MatchingStep (x, z) = C.val)
    (e : Quot.mk MatchingStep (y, z) = C.val) : x = y :=
  congrArg Prod.snd (unique_over hw (swap_quot_eq (h.trans e.symm)) rfl)

omit [Finite Q] in
private theorem intermediate (h : ReflTransGen Forward p q) (x : Position w)
    (lo : p.1.left.length ≤ x.left.length) (hi : x.left.length ≤ q.1.left.length) :
    ∃ y : Position w', Quot.mk MatchingStep (x, y) = Quot.mk MatchingStep p := by
  suffices ∃ s : Position w × Position w', s.1 = x ∧ ReflTransGen Forward p s by
    obtain ⟨s, hs, path⟩ := this
    have eq : Quot.mk MatchingStep s = Quot.mk MatchingStep p := by
      clear hs
      induction path with
      | refl => rfl
      | tail _ e ih => exact (quot_eq_of_link e.1).symm.trans ih
    exact ⟨s.2, by rw [← hs]; exact eq⟩
  induction h with
  | refl => exact ⟨p, ext_length (le_antisymm lo hi), .refl⟩
  | @tail s t path e ih =>
    by_cases he : x.left.length ≤ s.1.left.length
    · exact ih he
    have := e.2
    exact ⟨t, ext_length (by omega), path.tail e⟩

/-- The first projection of a component contains every intermediate cut. -/
theorem source_interval (hw' : IsString I w')
    (h : Quot.mk MatchingStep p = Quot.mk MatchingStep q) (x : Position w)
    (lo : p.1.left.length ≤ x.left.length) (hi : x.left.length ≤ q.1.left.length) :
    ∃ y : Position w', Quot.mk MatchingStep (x, y) = Quot.mk MatchingStep p :=
  intermediate (ascend hw' h (lo.trans hi)) x lo hi

/-- The second projection of a component contains every intermediate cut. -/
theorem target_interval (hw : IsString I w)
    (h : Quot.mk MatchingStep p = Quot.mk MatchingStep q) (y : Position w')
    (lo : p.2.left.length ≤ y.left.length) (hi : y.left.length ≤ q.2.left.length) :
    ∃ x : Position w, Quot.mk MatchingStep (x, y) = Quot.mk MatchingStep p := by
  obtain ⟨x, e⟩ := source_interval hw (swap_quot_eq h) y lo hi
  exact ⟨x, swap_quot_eq e⟩

omit [Finite Q] in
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
    have h₁ : SymmGen MatchingStep (r.2, r.1) (q.2, q.1) := swap_link e.1
    rw [hr, finish] at h₁
    exact quot_eq_of_link (linked_join h₁ et.1)

/-- Two matches through the same middle word determine a single outer component. -/
theorem join_quot_eq (hw : IsString I w) (hw'' : IsString I w'')
    {x x' : Position w} {y y' : Position w'} {z z' : Position w''}
    (h : Quot.mk MatchingStep (x, y) = Quot.mk MatchingStep (x', y'))
    (e : Quot.mk MatchingStep (y, z) = Quot.mk MatchingStep (y', z')) :
    Quot.mk MatchingStep (x, z) = Quot.mk MatchingStep (x', z') := by
  rcases le_total y.left.length y'.left.length with hl | hl
  · exact synchronize (ascend hw (swap_quot_eq h) hl) (ascend hw'' e hl) rfl rfl
  · exact (synchronize (ascend hw (swap_quot_eq h.symm) hl)
      (ascend hw'' e.symm hl) rfl rfl).symm

end TauCeti.PathAlgebra.Position
