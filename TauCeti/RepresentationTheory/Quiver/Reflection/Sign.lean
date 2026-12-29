/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.Reflection.Admissible
public import TauCeti.RepresentationTheory.Quiver.Reflection.Coxeter
import Mathlib.Algebra.Field.ULift
import TauCeti.RepresentationTheory.Quiver.Reflection.EulerForm
import TauCeti.RepresentationTheory.Quiver.Reflection.Source.Indecomposable

/-!
# Signs along admissible reflection words

A nonnegative vector carried to a simple vector by sink reflections stays nonnegative
under a source reflection, except at the corresponding simple. Its source coordinate is
then bounded by the sum over the outgoing arrows. The Tits form can be indefinite and
intermediate vectors can have either sign.

We read the word backwards with the Bernstein–Gelfand–Ponomarev source reflection
functors. At the exceptional simple the linear reflection reverses the sign, so we
track dimension vectors of indecomposables up to sign. Any field suffices for this
auxiliary realization. We use a copy of the rationals in the universe of the vertex spaces.
-/

public section

namespace TauCeti

open CategoryTheory

universe u v

variable {V : Type u}

/-- The dimension vector of a finite-dimensional indecomposable, up to sign. -/
private def IsSignedDimension (q : _root_.Quiver.{v} V) (d : V → ℤ) : Prop :=
  ∃ M : @QuiverRep.{max u v, u, v, max u v} (ULift.{max u v} ℚ) V _ q, Indecomposable M ∧
    (∀ j : V, FiniteDimensional (ULift.{max u v} ℚ) (M.obj j)) ∧
    (d = (fun j => (dimVector M j : ℤ)) ∨ d = -(fun j => (dimVector M j : ℤ)))

private theorem IsSignedDimension.neg {q : _root_.Quiver.{v} V} {d : V → ℤ}
    (hd : IsSignedDimension q d) : IsSignedDimension q (-d) := by
  obtain ⟨M, hM, hfd, hdim | hdim⟩ := hd
  · exact ⟨M, hM, hfd, Or.inr (congrArg Neg.neg hdim)⟩
  · exact ⟨M, hM, hfd, Or.inl (by rw [hdim, neg_neg])⟩

variable [q : _root_.Quiver.{v} V] [DecidableEq V]

private theorem isSignedDimension_single (j : V) : IsSignedDimension q (Pi.single j 1) := by
  refine ⟨simpleRep (ULift.{max u v} ℚ) V j, indecomposable_of_simple _,
    finiteDimensional_simpleRep_obj j, Or.inl ?_⟩
  funext a
  rw [dimVector_simpleRep]
  by_cases ha : a = j <;> simp [ha]

variable [hq : ∀ a b : V, Fintype (a ⟶ b)] [Fintype V]

/-- Source reflection preserves the set of signed dimension vectors. For the source simple,
the new representative is the corresponding sink simple and the sign changes. -/
private theorem IsSignedDimension.reflection {i : V} (hi : Quiver.IsSource i)
    {d : V → ℤ} (hd : IsSignedDimension q d) :
    IsSignedDimension (Quiver.reflectAt q i) (vertexPreReflection V i d) := by
  obtain ⟨M, hM, hfd, hdim⟩ := hd
  have hr : IsSignedDimension (Quiver.reflectAt q i)
      (vertexPreReflection V i (fun j => (dimVector M j : ℤ))) := by
    rcases outgoingMap_injective_or_forall_subsingleton hi hM with hinj | hsub
    · exact ⟨sourceReflectRep M hi, indecomposable_sourceReflectRep hi hM hinj,
        finiteDimensional_sourceReflectRep_obj M hi hfd,
        Or.inl (dimVector_sourceReflectRep M hi (fun e => hfd e.1) hinj).symm⟩
    · rw [dimVector_eq_single_of_forall_subsingleton hi.path_self_eq_nil hM hsub,
        vertexPreReflection_single_self V hi.isEmpty_hom_self]
      exact (isSignedDimension_single (q := Quiver.reflectAt q i) i).neg
  rcases hdim with hdim | hdim
  · rw [hdim]
    exact hr
  · rw [hdim, map_neg]
    exact hr.neg

private theorem isSignedDimension_of_vertexPreReflectionList_eq_single
    {l : List V} (hl : Quiver.IsSinkAdmissible q l) {d : V → ℤ} {j : V}
    (hd : vertexPreReflectionList V l d = Pi.single j 1) : IsSignedDimension q d := by
  induction l generalizing q d with
  | nil =>
    rw [vertexPreReflectionList_nil, one_apply_eq_self] at hd
    rw [hd]
    exact isSignedDimension_single j
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := Quiver.isSinkAdmissible_cons.mp hl
    rw [vertexPreReflectionList_apply_cons, ← vertexPreReflectionList_reflectAt V q hq i l] at hd
    have hs := ih (q := Quiver.reflectAt q i) (hq := @Quiver.instFintypeReflectHom V q hq i) hl hd
    have hr := IsSignedDimension.reflection (q := Quiver.reflectAt q i)
      (hq := @Quiver.instFintypeReflectHom V q hq i) hi.isSource_reflectAt hs
    have he (y : V → ℤ) :
        @vertexPreReflection V (Quiver.reflectAt q i) _ (@Quiver.instFintypeReflectHom V q hq i)
          _ i y = vertexPreReflection V i y :=
      funext (vertexPreReflection_reflect_apply (V := V) i i y)
    rwa [Quiver.reflectAt_reflectAt, he, involutive_vertexPreReflection V hi.isEmpty_hom_self] at hr

/-- Suppose a sink-admissible word carries a nonnegative vector to a simple. At a source
`i` with `d ≠ Pi.single i 1`, the reflected vector is nonnegative and the original coordinate
is at most the sum over the outgoing arrows. There is no sign condition on the intermediate
vectors of the word. -/
theorem vertexPreReflection_nonneg_and_le_sum_outgoing_of_vertexPreReflectionList_eq_single
    {i j : V} (hi : Quiver.IsSource i) {l : List V} (hl : Quiver.IsSinkAdmissible q l)
    {d : V → ℤ} (he : vertexPreReflectionList V l d = Pi.single j 1)
    (hd : 0 ≤ d) (hne : d ≠ Pi.single i 1) :
    0 ≤ vertexPreReflection V i d ∧ d i ≤ ∑ j : V, (Fintype.card (i ⟶ j) : ℤ) * d j := by
  obtain ⟨M, hM, hfd, hdim⟩ := isSignedDimension_of_vertexPreReflectionList_eq_single hl he
  have heq : d = (fun j => (dimVector M j : ℤ)) := by
    rcases hdim with h | h
    · exact h
    · rw [h] at hd ⊢
      have hz := le_antisymm (neg_nonneg.mp hd) (fun j => Int.natCast_nonneg (dimVector M j))
      rw [hz, neg_zero]
  rw [heq] at hne ⊢
  rcases outgoingMap_injective_or_forall_subsingleton hi hM with hinj | hsub
  · rw [← dimVector_sourceReflectRep M hi (fun e => hfd e.1) hinj]
    refine ⟨fun _ => Int.natCast_nonneg _, ?_⟩
    have h := dimVector_sourceReflectRep_self_add M hi (fun e => hfd e.1) hinj
    dsimp only
    exact_mod_cast (Nat.le_add_left _ _).trans_eq h
  · exact (hne (dimVector_eq_single_of_forall_subsingleton hi.path_self_eq_nil hM hsub)).elim

end TauCeti
