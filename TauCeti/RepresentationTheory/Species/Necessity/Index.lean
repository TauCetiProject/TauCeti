/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Species.Reconstruction
public import TauCeti.RepresentationTheory.Species.Necessity.Reflection

/-!
# The position of an indecomposable under successive reflections

For a finite set of indecomposable dimensions, the number of strict predecessors
of a vector counts how many reflections take it to the sink. Since each integral
reflection is injective, this index separates vectors even when distinct rays
have not been established in advance.
-/

public section

open CategoryTheory TauCeti.DimensionSequence

universe u

namespace TauCeti.Species.IsReflectionSequence

variable {D E : Type u} [DivisionRing D] [DivisionRing E]
    {F : FGModuleCat.{u} D ⥤ FGModuleCat.{u} E} [F.Additive] {l : List ℕ}

/-- A nonempty initial segment of an adjoint sequence is an adjoint sequence. -/
theorem take (h : IsReflectionSequence F l) {i : ℕ} (hi : 0 < i) :
    IsReflectionSequence F (l.take i) := by
  induction h generalizing i with
  | single rank =>
    cases i with
    | zero => contradiction
    | succ i => simpa using IsReflectionSequence.single rank
  | cons rank adj _ ih =>
    match i with
    | 0 => contradiction
    | 1 => exact .single rank
    | i + 2 => exact .cons rank adj (ih (Nat.succ_pos i))

/-- The branch index is the number of reflections needed to reach the sink simple,
provided the list records sufficiently many adjunctions. -/
theorem sinkReflections_take_branchIndex (h : IsReflectionSequence F l)
    (hf : (indecomposableVectors F).Finite) {v : ℤ × ℤ} (hv : v ∈ indecomposableVectors F)
    (hi : branchIndex (indecomposableVectors F) v < l.length) :
    sinkReflections (l.take (branchIndex (indecomposableVectors F) v)) v = (0, 1) := by
  induction h generalizing v with
  | @single D E _ _ F _ a _ =>
    have hz : branchIndex (indecomposableVectors F) v = 0 := by simpa using hi
    rw [hz, List.take_zero, sinkReflections_nil]
    by_contra hn
    exact (branchIndex_pos hf (sink_mem_indecomposableVectors _)
      (fst_pos_of_ne_sink hv hn)).ne' hz
  | @cons D E _ _ F G _ _ a l rank adj _ ih =>
    by_cases hn : v = (0, 1)
    · subst v
      rw [branchIndex_sink (fun _ hw ↦ (nonneg_of_mem_indecomposableVectors hw).1)]
      simp
    have him := image_sinkReflection_indecomposableVectors adj rank
    have hm := him.subset (Set.mem_image_of_mem _ ⟨hv, hn⟩)
    rw [branchIndex_sinkReflection (hf.sep _) (sink_mem_indecomposableVectors F) him
      (fst_pos_of_ne_sink hv hn)] at hi ⊢
    rw [List.take_succ_cons, sinkReflections_cons]
    exact ih (finite_of_image_sinkReflection hf him) hm.1 (Nat.lt_of_succ_lt_succ hi)

/-- Even at the last coefficient, where no further adjoint is assumed, the
index determines when the first coordinate vanishes. -/
theorem sinkReflections_fst_eq_zero_of_branchIndex_eq_length (h : IsReflectionSequence F l)
    {v : ℤ × ℤ} (hv : v ∈ indecomposableVectors F)
    (hi : branchIndex (indecomposableVectors F) v = l.length) :
    (sinkReflections l v).1 = 0 := by
  induction h generalizing v with
  | single rank =>
    rw [sinkReflections_cons, sinkReflections_nil]
    exact sinkReflection_fst_eq_zero_of_branchIndex_eq_one rank hv hi
  | @cons D E _ _ F G _ _ a l rank adj _ ih =>
    have hn : v ≠ (0, 1) := by
      rintro rfl
      rw [branchIndex_sink (fun _ hw ↦ (nonneg_of_mem_indecomposableVectors hw).1)] at hi
      simp at hi
    have him := image_sinkReflection_indecomposableVectors adj rank
    have hm := him.subset (Set.mem_image_of_mem _ ⟨hv, hn⟩)
    have hp : branchIndex (indecomposableVectors F) v ≠ 0 := hi.trans_ne (Nat.succ_ne_zero _)
    rw [branchIndex_sinkReflection (Set.finite_of_ncard_ne_zero hp)
      (sink_mem_indecomposableVectors F) him
      (fst_pos_of_ne_sink hv hn), List.length_cons] at hi
    rw [sinkReflections_cons]
    exact ih hm.1 (Nat.succ.inj hi)

/-- Each position is occupied by exactly one dimension vector. -/
theorem bijective_branchIndex (h : IsReflectionSequence F l)
    (hf : (indecomposableVectors F).Finite) (hl : (indecomposableVectors F).ncard ≤ l.length) :
    Function.Bijective (fun v : indecomposableVectors F ↦
      (⟨branchIndex (indecomposableVectors F) v, branchIndex_lt_ncard hf v.property⟩ :
        Fin (indecomposableVectors F).ncard)) := by
  rw [Nat.bijective_iff_injective_and_card, Nat.card_fin, Nat.card_coe_set_eq]
  refine ⟨?_, rfl⟩
  intro v w he
  have he' : branchIndex (indecomposableVectors F) v = branchIndex (indecomposableVectors F) w :=
    congrArg Fin.val he
  have hit (x : indecomposableVectors F) :=
    h.sinkReflections_take_branchIndex hf x.property
      ((branchIndex_lt_ncard hf x.property).trans_le hl)
  have hv := hit v
  rw [he'] at hv
  exact Subtype.ext (sinkReflections_injective _ (hv.trans (hit w).symm))

end TauCeti.Species.IsReflectionSequence
