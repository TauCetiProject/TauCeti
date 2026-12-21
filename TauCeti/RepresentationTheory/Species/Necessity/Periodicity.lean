/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Species.Necessity.Basic

/-!
# Periodicity of the dimension multipliers

On a finite chain of adjoints, successive windows of length the number of
indecomposable dimensions are dimension sequences. Two such windows overlap
in all but one place. Since a dimension sequence determines its last entry
from the preceding ones, advancing the window by one rotates the list.

This is numerical periodicity. It makes no identification of the functors or
of their underlying division rings.
-/

public section

open CategoryTheory TauCeti.DimensionSequence

namespace TauCeti.DimensionSequence

/-- Two valid continuations of a fixed run by a single coefficient coincide. -/
theorem Valid.eq_last {p q : ℤ × ℤ} {l : List ℕ} {a b : ℕ}
    (ha : Valid p q (l ++ [a])) (hb : Valid p q (l ++ [b])) : a = b := by
  have ea := ((valid_iff _ _ _).mp ha).1
  have eb := ((valid_iff _ _ _).mp hb).1
  simp only [endPair_append, endPair_cons, endPair_nil, Prod.mk.injEq] at ea eb
  have he := congrArg Prod.fst (ea.2.trans eb.2.symm)
  simpa [ea.1] using he

/-- Overlapping dimension sequences of the same length agree after rotation. -/
theorem IsDimensionSequence.eq_of_overlap {l : List ℕ} {a b : ℕ}
    (ha : IsDimensionSequence (a :: l)) (hb : IsDimensionSequence (l ++ [b])) : a = b := by
  have h := ha.rotate 1
  rw [List.rotate_cons_succ, List.rotate_zero] at h
  exact h.valid.eq_last hb.valid

end TauCeti.DimensionSequence

universe u

namespace TauCeti.Species.IsReflectionSequence

variable {D E : Type u} [DivisionRing D] [DivisionRing E]
    {F : FGModuleCat.{u} D ⥤ FGModuleCat.{u} E} [F.Additive] {l : List ℕ}

/-- The number of distinct dimension vectors is a period of the list of multipliers.
Only indices within the supplied chain of adjoints are compared. For an infinite set
the count is zero by convention and the equality is trivial. -/
theorem getElem_add_ncard (h : IsReflectionSequence F l)
    (i : ℕ)
    (hi : i + (indecomposableVectors F).ncard < l.length) :
    l[i + (indecomposableVectors F).ncard] = l[i] := by
  by_cases hf : (indecomposableVectors F).Finite
  case neg => simp [Set.Infinite.ncard hf]
  have hl := h.isDimensionSequence_take_ncard hf (by omega)
  induction h generalizing i with
  | single =>
    have := hl.length_pos
    rw [List.length_take] at this
    simp only [List.length_singleton] at hi
    omega
  | @cons D E _ _ F G _ _ a l rank adj tail ih =>
    have him := image_sinkReflection_indecomposableVectors adj rank
    have hc := ncard_of_image_sinkReflection (sink_mem_indecomposableVectors F)
      (source_mem_indecomposableVectors G) him
    have ht := finite_of_image_sinkReflection hf him
    have he := tail.isDimensionSequence_take_ncard ht (by simp only [List.length_cons] at hi; omega)
    rw [hc] at he
    cases i with
    | zero =>
      rw [Nat.zero_add] at hi
      simp only [Nat.zero_add, List.getElem_cons_zero]
      generalize (indecomposableVectors F).ncard = d at *
      cases d with
      | zero => rfl
      | succ d =>
        rw [List.take_succ_cons] at hl
        rw [List.take_succ_eq_append_getElem (Nat.lt_of_succ_lt_succ hi)] at he
        exact (hl.eq_of_overlap he).symm
    | succ i =>
      simp only [Nat.succ_add, List.length_cons, Nat.succ_lt_succ_iff] at hi
      simp only [Nat.succ_add, List.getElem_cons_succ]
      rw [← hc] at hi
      simpa only [hc] using ih i hi ht (by rwa [hc])

end TauCeti.Species.IsReflectionSequence
