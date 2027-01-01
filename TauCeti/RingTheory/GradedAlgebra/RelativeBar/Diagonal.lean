/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

/- Adapted from the unpublished KoszulBarDiagonal by The Tau Ceti contributors. -/

module

public import TauCeti.RingTheory.GradedAlgebra.RelativeBar.Word
public import TauCeti.Algebra.Module.Injective.Hom
public import TauCeti.Data.List.Infix.Replicate
import TauCeti.Data.List.Infix

/-!
# Diagonal cycles and right annihilators in normalized relative bar weights

The smallest possible internal weight in length `p` is `p`. All factors then have
degree one. In length `p - 1` at that weight exactly one factor has degree two, so the
adjacent multiplications land in distinct summands. With injective right-module
coefficients the annihilator of the common kernel is the sum of the images of the dual faces.
The outgoing map starts in length two and uses a positive sign at position zero.
-/

public noncomputable section

/-- Total internal weight of a list of excesses over one. -/
def List.relativeBarWeight (l : List ℕ) := l.length + l.sum

/-- The weight counts one for each factor in addition to its excess. -/
theorem List.relativeBarWeight_def (l : List ℕ) : l.relativeBarWeight = l.length + l.sum :=
  (rfl)

/-- All the factors of a diagonal word contribute weight one. -/
@[simp] theorem Nat.relativeBarWeight_replicate_zero (p : ℕ) :
    (List.replicate p 0).relativeBarWeight = p := by
  simp [List.relativeBarWeight]

/-- At diagonal weight all the positive factors have degree one. -/
theorem List.eq_replicate_of_relativeBarWeight_eq_length (l : List ℕ)
    (h : l.relativeBarWeight = l.length) : l = List.replicate l.length 0 :=
  List.eq_replicate_length.mpr (List.sum_eq_zero_iff_forall_eq_nat.mp
    (by unfold List.relativeBarWeight at h; omega))

/-- There is no incoming normalized chain in diagonal weight from one higher length. -/
theorem Nat.not_exists_relativeBarWeight_eq_of_length_succ (p : ℕ) :
    ¬ ∃ l : List ℕ, l.length = p + 1 ∧ l.relativeBarWeight = p := by
  rintro ⟨l, hl, hw⟩
  unfold List.relativeBarWeight at hw
  omega

/-- At one below diagonal length one degree is doubled and all other degrees are one. -/
theorem List.exists_replicate_append_one_of_relativeBarWeight_eq_length_add_one (l : List ℕ)
    (h : l.relativeBarWeight = l.length + 1) :
    ∃ i j : ℕ, l = List.replicate i 0 ++ 1 :: List.replicate j 0 := by
  have hs : l.sum = 1 := by unfold List.relativeBarWeight at h; omega
  clear h
  induction l with
  | nil => simp at hs
  | cons a l ih =>
    simp only [List.sum_cons] at hs
    by_cases ha : a = 0
    · obtain ⟨i, j, he⟩ := ih (by omega)
      exact ⟨i + 1, j, by simp [ha, he, List.replicate_succ]⟩
    · have hz := l.eq_replicate_of_relativeBarWeight_eq_length
        (by unfold List.relativeBarWeight; omega)
      exact ⟨0, l.length, by simp [show a = 1 by omega, ← hz]⟩

namespace Nat

/-- Excesses of the factors after multiplying at the given position. -/
abbrev relativeBarFaceDegrees (n : ℕ) (i : Fin (n + 1)) : List ℕ :=
  List.replicate i.val 0 ++ 1 :: List.replicate (n - i.val) 0

-- Apply before `List.length_append` expands the two blocks of the face index.
/-- Adjacent multiplication shortens the original word by one. -/
@[simp high] theorem length_relativeBarFaceDegrees (n : ℕ) (i : Fin (n + 1)) :
    (n.relativeBarFaceDegrees i).length = n + 1 := by
  simp only [relativeBarFaceDegrees, List.length_append, List.length_replicate, List.length_cons]
  omega

/-- Adjacent multiplication preserves the original diagonal weight. -/
@[simp] theorem relativeBarWeight_relativeBarFaceDegrees (n : ℕ) (i : Fin (n + 1)) :
    (n.relativeBarFaceDegrees i).relativeBarWeight = n + 2 := by
  rw [List.relativeBarWeight, length_relativeBarFaceDegrees]
  simp [relativeBarFaceDegrees]

/-- Distinct adjacent multiplications land in different multidegrees. -/
theorem relativeBarFaceDegrees_injective (n : ℕ) :
    Function.Injective n.relativeBarFaceDegrees := by
  intro i j h
  unfold relativeBarFaceDegrees at h
  rw [List.replicate_append_eq_replicate_append_iff (by simp) (by simp)] at h
  exact Fin.ext h.1

/-- Each multidegree one below diagonal length comes from exactly one face. -/
theorem existsUnique_relativeBarFaceDegrees (n : ℕ) (l : List ℕ) (hl : l.length = n + 1)
    (hw : l.relativeBarWeight = n + 2) : ∃! i, n.relativeBarFaceDegrees i = l := by
  obtain ⟨i, j, rfl⟩ :=
    l.exists_replicate_append_one_of_relativeBarWeight_eq_length_add_one (by omega)
  simp only [List.length_append, List.length_replicate, List.length_cons] at hl
  have he : n.relativeBarFaceDegrees ⟨i, by omega⟩ =
      List.replicate i 0 ++ 1 :: List.replicate j 0 := by
    simp [relativeBarFaceDegrees, show n - i = j by omega]
  exact ⟨_, he, fun _ h => n.relativeBarFaceDegrees_injective (h.trans he.symm)⟩

end Nat

namespace TauCeti.InternalGrading.RelativeBar

universe u v
variable {k : Type v} {A : Type u} [CommRing k] [Ring A] [Algebra k A]
    (G : InternalGrading k A ℤ) [SetLike.GradedMonoid G.piece]

local notation "S₀" => G.piece 0

/-- All-one tensor word in a fixed length. -/
abbrev diagonalWord (p : ℕ) := (word G (List.replicate p 0)).space

/-- The multidegree containing a degree-two factor at the specified position. -/
abbrev faceWord (n : ℕ) (i : Fin (n + 1)) :=
  (word G (n.relativeBarFaceDegrees i)).space

/-- Expose the indicated adjacent pair of degree-one factors in the diagonal word. -/
def diagonalAt (n : ℕ) (i : Fin (n + 1)) :
    diagonalWord G (n + 2) ≃ₗ[S₀ᵐᵒᵖ]
      (word G (List.replicate i.val 0 ++ 0 :: 0 :: List.replicate (n - i.val) 0)).space :=
  LinearEquiv.cast (R := S₀ᵐᵒᵖ) (M := fun l => (word G l).space)
    (List.replicate_eq_replicate_append_cons_cons 0 n i)

/-- Exposing an adjacent pair transports the same element along the splitting of the list. -/
theorem diagonalAt_apply (n : ℕ) (i : Fin (n + 1)) (x : diagonalWord G (n + 2)) :
    diagonalAt G n i x = cast (congrArg (fun l => ↥(word G l).space)
      (List.replicate_eq_replicate_append_cons_cons 0 n i)) x := by
  rw [diagonalAt, LinearEquiv.cast_apply]

/-- The left action on a word is unchanged by exposing any adjacent pair. -/
theorem diagonalAt_smul_left (n : ℕ) (i : Fin (n + 1)) (s : S₀)
    (x : diagonalWord G (n + 2)) :
    diagonalAt G n i (s • x) = s • diagonalAt G n i x := by
  simpa only [diagonalAt, LinearEquiv.cast_apply] using
    (LinearEquiv.cast (R := S₀) (M := fun l => (word G l).space)
      (List.replicate_eq_replicate_append_cons_cons 0 n i)).map_smul s x

/-- The `i`th unsummed adjacent multiplication on the diagonal tensor word. -/
def adjacent (n : ℕ) (i : Fin (n + 1)) :
    diagonalWord G (n + 2) →ₗ[S₀ᵐᵒᵖ] faceWord G n i :=
  (rightFace G 0 0 (List.replicate (n - i.val) 0) (List.replicate i.val 0)).comp
    (diagonalAt G n i).toLinearMap

/-- Computing an adjacent coordinate after exposing the multiplication position. -/
theorem adjacent_apply (n : ℕ) (i : Fin (n + 1)) (x : diagonalWord G (n + 2)) :
    adjacent G n i x =
      face G 0 0 (List.replicate (n - i.val) 0) (List.replicate i.val 0) (diagonalAt G n i x) := by
  rw [adjacent, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, rightFace_apply]

/-- Each adjacent multiplication preserves the outer left action. -/
theorem adjacent_smul_left (n : ℕ) (i : Fin (n + 1)) (s : S₀)
    (x : diagonalWord G (n + 2)) :
    adjacent G n i (s • x) = s • adjacent G n i x := by
  rw [adjacent_apply, adjacent_apply, diagonalAt_smul_left, map_smul]

/-- The signed `i`th coordinate of the outgoing reduced bar differential. -/
def signedAdjacent (n : ℕ) (i : Fin (n + 1)) :
    diagonalWord G (n + 2) →ₗ[S₀ᵐᵒᵖ] faceWord G n i :=
  if Even i.val then adjacent G n i else -adjacent G n i

/-- The signs alternate from a positive first face. -/
@[simp] theorem signedAdjacent_apply (n : ℕ) (i : Fin (n + 1)) (x : diagonalWord G (n + 2)) :
    signedAdjacent G n i x = if Even i.val then adjacent G n i x else -adjacent G n i x := by
  by_cases h : Even i.val <;> simp [signedAdjacent, h]

/-- The outgoing differential in weight equal to length, in its distinct multiweight coordinates. -/
def outgoing (n : ℕ) : diagonalWord G (n + 2) →ₗ[S₀ᵐᵒᵖ] ((i : Fin (n + 1)) → faceWord G n i) :=
  LinearMap.pi (signedAdjacent G n)

/-- The signed coordinate at a prescribed position. -/
@[simp] theorem outgoing_apply (n : ℕ) (x : diagonalWord G (n + 2)) (i : Fin (n + 1)) :
    outgoing G n x i = if Even i.val then adjacent G n i x else -adjacent G n i x := by
  rw [outgoing, LinearMap.pi_apply, signedAdjacent_apply]

/-- The common kernel of the actual adjacent multiplication maps. -/
def cycles (n : ℕ) : Submodule S₀ᵐᵒᵖ (diagonalWord G (n + 2)) := LinearMap.ker (outgoing G n)

/-- Diagonal cycles are precisely the kernel of the signed outgoing map. -/
theorem cycles_eq_ker_outgoing (n : ℕ) : cycles G n = LinearMap.ker (outgoing G n) := by
  rw [cycles]

/-- The alternation of signs causes no cancellation between distinct multiweights. -/
theorem cycles_eq_iInf (n : ℕ) : cycles G n = ⨅ i, LinearMap.ker (adjacent G n i) := by
  rw [cycles_eq_ker_outgoing, outgoing, LinearMap.ker_pi]
  refine iInf_congr fun i => ?_
  unfold signedAdjacent
  split <;> simp

/-- A diagonal cycle is killed by each unsigned adjacent multiplication. -/
@[simp] theorem mem_cycles_iff (n : ℕ) (x : diagonalWord G (n + 2)) :
    x ∈ cycles G n ↔ ∀ i, adjacent G n i x = 0 := by
  rw [cycles_eq_iInf]
  simp

/-- The common kernel is also closed under the outer left action. -/
theorem smul_mem_cycles (n : ℕ) (s : S₀) {x : diagonalWord G (n + 2)}
    (hx : x ∈ cycles G n) : s • x ∈ cycles G n := by
  simp only [mem_cycles_iff] at hx ⊢
  simp [adjacent_smul_left, hx]

/-- With injective right-module coefficients, the annihilator of the common kernel
consists exactly of sums of face functionals. -/
theorem vanishes_on_cycles_iff_sum_faces {I : Type u} [AddCommGroup I]
    [Module S₀ᵐᵒᵖ I] [Module.Injective S₀ᵐᵒᵖ I] (n : ℕ)
    (f : diagonalWord G (n + 2) →ₗ[S₀ᵐᵒᵖ] I) :
    (∀ x ∈ cycles G n, f x = 0) ↔
      ∃ g : (i : Fin (n + 1)) → faceWord G n i →ₗ[S₀ᵐᵒᵖ] I,
        ∀ x, f x = ∑ i, g i (signedAdjacent G n i x) := by
  rw [cycles_eq_ker_outgoing]
  -- Pointwise vanishing is inclusion of the corresponding kernels.
  change LinearMap.ker (outgoing G n) ≤ LinearMap.ker f ↔ _
  rw [← LinearMap.exists_comp_eq_iff_ker_le,
    ← (LinearMap.lsum S₀ᵐᵒᵖ (fun i => ↥(faceWord G n i)) ℕ (M := I)).toEquiv.exists_congr_right]
  refine exists_congr fun g => ?_
  simp only [LinearMap.ext_iff, LinearEquiv.coe_toEquiv, LinearMap.lsum_apply,
    LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.proj_apply, outgoing,
    LinearMap.pi_apply, eq_comm]

end TauCeti.InternalGrading.RelativeBar
