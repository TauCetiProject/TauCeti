/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

/- Adapted from the unpublished KoszulBarDiagonal by The Tau Ceti contributors. -/

module

public import TauCeti.RingTheory.GradedAlgebra.RelativeBar.Word
public import TauCeti.Algebra.Module.Injective.Hom
import TauCeti.Data.List.Infix

/-!
# Diagonal cycles and right annihilators in normalized relative bar weights

The smallest possible internal weight in length `p` is `p`. All factors then have
degree one. In length `p - 1` at that weight exactly one factor has degree two, so the
adjacent multiplications land in distinct summands. For a right self-injective base,
the annihilator of the common kernel is the sum of the images of the dual faces.
The outgoing map starts in length two and uses a positive sign at position zero.
-/

public noncomputable section

namespace TauCeti.InternalGrading.RelativeBar

universe u v
variable {k : Type v} {A : Type u} [CommRing k] [Ring A] [Algebra k A]
    (G : InternalGrading k A ℤ) [SetLike.GradedMonoid G.piece]

local notation "S₀" => G.piece 0

/-- Total internal weight of a list of excesses over one. -/
def weight (l : List ℕ) := l.length + l.sum

/-- At diagonal weight all the positive factors have degree one. -/
theorem eq_replicate_of_weight_eq_length (l : List ℕ) (h : weight l = l.length) :
    l = List.replicate l.length 0 :=
  List.eq_replicate_length.mpr (List.sum_eq_zero_iff_forall_eq_nat.mp
    (by unfold weight at h; omega))

/-- There is no incoming normalized chain in diagonal weight from one higher length. -/
theorem no_longer_weight (p : ℕ) : ¬ ∃ l : List ℕ, l.length = p + 1 ∧ weight l = p := by
  rintro ⟨l, hl, hw⟩
  unfold weight at hw
  omega

/-- At one below diagonal length there is a unique doubled degree, with degree one elsewhere. -/
theorem one_double_of_weight (l : List ℕ) (h : weight l = l.length + 1) :
    ∃ i j : ℕ, l = List.replicate i 0 ++ 1 :: List.replicate j 0 := by
  have hs : l.sum = 1 := by unfold weight at h; omega
  clear h
  induction l with
  | nil => simp at hs
  | cons a l ih =>
    simp only [List.sum_cons] at hs
    by_cases ha : a = 0
    · obtain ⟨i, j, he⟩ := ih (by omega)
      exact ⟨i + 1, j, by simp [ha, he, List.replicate_succ]⟩
    · have hz := List.eq_replicate_length.mpr
        (List.sum_eq_zero_iff_forall_eq_nat.mp (show l.sum = 0 by omega))
      exact ⟨0, l.length, by simp [show a = 1 by omega, ← hz]⟩

/-- Excesses of the factors after multiplying at the given position. -/
abbrev faceDegrees (n : ℕ) (i : Fin (n + 1)) : List ℕ :=
  List.replicate i.val 0 ++ 1 :: List.replicate (n - i.val) 0

/-- Distinct adjacent multiplications land in different multidegrees. -/
theorem faceDegrees_injective (n : ℕ) : Function.Injective (faceDegrees n) := by
  intro i j h
  unfold faceDegrees at h
  rw [List.replicate_append_eq_replicate_append_iff (by simp) (by simp)] at h
  exact Fin.ext h.1

/-- Each multidegree one below diagonal length comes from exactly one face. -/
theorem existsUnique_faceDegrees (n : ℕ) (l : List ℕ) (hl : l.length = n + 1)
    (hw : weight l = n + 2) : ∃! i, faceDegrees n i = l := by
  obtain ⟨i, j, rfl⟩ := one_double_of_weight l (by omega)
  simp only [List.length_append, List.length_replicate, List.length_cons] at hl
  have he : faceDegrees n ⟨i, by omega⟩ =
      List.replicate i 0 ++ 1 :: List.replicate j 0 := by
    simp [faceDegrees, show n - i = j by omega]
  exact ⟨_, he, fun _ h => faceDegrees_injective n (h.trans he.symm)⟩

/-- All-one tensor word in a fixed length. -/
abbrev diagonalWord (p : ℕ) := (word G (List.replicate p 0)).space

/-- The multidegree containing a degree-two factor at the specified position. -/
abbrev faceWord (n : ℕ) (i : Fin (n + 1)) :=
  (word G (faceDegrees n i)).space

private theorem splitLength (n : ℕ) (i : Fin (n + 1)) :
    List.replicate (n + 2) 0 =
      List.replicate i.val 0 ++ 0 :: 0 :: List.replicate (n - i.val) 0 := by
  rw [← List.replicate_succ, ← List.replicate_succ, ← List.replicate_add]
  congr 1
  omega

/-- Expose the indicated adjacent pair of degree-one factors in the diagonal word. -/
def diagonalAt (n : ℕ) (i : Fin (n + 1)) :
    diagonalWord G (n + 2) ≃ₗ[S₀ᵐᵒᵖ]
      (word G (List.replicate i.val 0 ++ 0 :: 0 :: List.replicate (n - i.val) 0)).space :=
  LinearEquiv.cast (R := S₀ᵐᵒᵖ) (M := fun l => (word G l).space) (splitLength n i)

/-- The `i`th unsummed adjacent multiplication on the diagonal tensor word. -/
def adjacent (n : ℕ) (i : Fin (n + 1)) :
    diagonalWord G (n + 2) →ₗ[S₀ᵐᵒᵖ] faceWord G n i :=
  (rightFace G 0 0 (List.replicate (n - i.val) 0) (List.replicate i.val 0)).comp
    (diagonalAt G n i).toLinearMap

/-- Computing an adjacent coordinate after exposing the multiplication position. -/
theorem adjacent_apply (n : ℕ) (i : Fin (n + 1)) (x : diagonalWord G (n + 2)) :
    adjacent G n i x =
      face G 0 0 (List.replicate (n - i.val) 0) (List.replicate i.val 0) (diagonalAt G n i x) := by
  unfold adjacent
  exact rightFace_apply ..

/-- The signed `i`th coordinate of the outgoing reduced bar differential. -/
def signedAdjacent (n : ℕ) (i : Fin (n + 1)) :
    diagonalWord G (n + 2) →ₗ[S₀ᵐᵒᵖ] faceWord G n i :=
  if Even i.val then adjacent G n i else -adjacent G n i

/-- The outgoing differential in weight equal to length, in its distinct multiweight coordinates. -/
def outgoing (n : ℕ) : diagonalWord G (n + 2) →ₗ[S₀ᵐᵒᵖ] ((i : Fin (n + 1)) → faceWord G n i) :=
  LinearMap.pi (signedAdjacent G n)

/-- The signed coordinate at a prescribed position. -/
@[simp] theorem outgoing_apply (n : ℕ) (x : diagonalWord G (n + 2)) (i : Fin (n + 1)) :
    outgoing G n x i = if Even i.val then adjacent G n i x else -adjacent G n i x := by
  by_cases h : Even i.val <;> simp [outgoing, signedAdjacent, h]

/-- The common kernel of the actual adjacent multiplication maps. -/
def cycles (n : ℕ) : Submodule S₀ᵐᵒᵖ (diagonalWord G (n + 2)) := LinearMap.ker (outgoing G n)

/-- The alternation of signs causes no cancellation between distinct multiweights. -/
theorem cycles_eq_iInf (n : ℕ) : cycles G n = ⨅ i, LinearMap.ker (adjacent G n i) := by
  rw [cycles, outgoing, LinearMap.ker_pi]
  refine iInf_congr fun i => ?_
  unfold signedAdjacent
  split <;> simp

/-- A diagonal cycle is killed by each unsigned adjacent multiplication. -/
@[simp] theorem mem_cycles_iff (n : ℕ) (x : diagonalWord G (n + 2)) :
    x ∈ cycles G n ↔ ∀ i, adjacent G n i x = 0 := by
  rw [cycles_eq_iInf]
  simp

/-- The annihilator of the common kernel consists exactly of sums of face functionals.
The assertion concerns the base-valued right dual, without a ground-field trace. -/
theorem vanishes_on_cycles_iff_sum_faces [Module.Injective S₀ᵐᵒᵖ S₀] (n : ℕ)
    (f : diagonalWord G (n + 2) →ₗ[S₀ᵐᵒᵖ] S₀) :
    (∀ x ∈ cycles G n, f x = 0) ↔
      ∃ g : (i : Fin (n + 1)) → faceWord G n i →ₗ[S₀ᵐᵒᵖ] S₀,
        ∀ x, f x = ∑ i, g i (signedAdjacent G n i x) := by
  classical
  let d := outgoing G n
  constructor
  · intro hf
    obtain ⟨l, rfl⟩ := (LinearMap.exists_comp_eq_iff_ker_le d f).2 (fun x hx => hf x hx)
    refine ⟨fun i => l.comp (LinearMap.single S₀ᵐᵒᵖ (fun j => ↥(faceWord G n j)) i),
      fun x => ?_⟩
    calc
      _ = l (∑ i, Pi.single i (d x i)) :=
        congrArg l (LinearMap.sum_single_apply (fun j => ↥(faceWord G n j)) (d x)).symm
      _ = _ := by rw [map_sum]; rfl
  · rintro ⟨g, hg⟩ x hx
    have hz : d x = 0 := hx
    rw [hg]
    apply Finset.sum_eq_zero
    intro i _
    have hi : signedAdjacent G n i x = 0 := congrFun hz i
    rw [hi, map_zero]

end TauCeti.InternalGrading.RelativeBar
