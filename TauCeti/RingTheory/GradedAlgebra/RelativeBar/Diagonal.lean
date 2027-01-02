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
theorem List.exists_eq_replicate_append_cons_replicate_of_relativeBarWeight_eq_length_add_one
    (l : List ℕ) (h : l.relativeBarWeight = l.length + 1) :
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

/-- The diagonal degree list split at a given adjacent pair. -/
abbrev relativeBarSplitDegrees (n : ℕ) (i : Fin (n + 1)) : List ℕ :=
  List.replicate i.val 0 ++ 0 :: 0 :: List.replicate (n - i.val) 0

/-- Extending the prefix of a split degree list prepends a degree-one entry. -/
theorem relativeBarSplitDegrees_succ (n : ℕ) (i : Fin (n + 1)) :
    (n + 1).relativeBarSplitDegrees i.succ = 0 :: n.relativeBarSplitDegrees i := by
  simp only [relativeBarSplitDegrees, Fin.val_succ, Nat.add_sub_add_right, List.replicate_succ,
    List.cons_append]

/-- The first face doubles the leading letter. -/
theorem relativeBarFaceDegrees_zero (n : ℕ) :
    n.relativeBarFaceDegrees 0 = 1 :: List.replicate n 0 := rfl

/-- Extending the prefix leaves its new leading letter in degree one. -/
theorem relativeBarFaceDegrees_succ (n : ℕ) (i : Fin (n + 1)) :
    (n + 1).relativeBarFaceDegrees i.succ = 0 :: n.relativeBarFaceDegrees i := by
  simp only [relativeBarFaceDegrees, Fin.val_succ, Nat.add_sub_add_right, List.replicate_succ,
    List.cons_append]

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
    l.exists_eq_replicate_append_cons_replicate_of_relativeBarWeight_eq_length_add_one (by omega)
  simp only [List.length_append, List.length_replicate, List.length_cons] at hl
  have he : n.relativeBarFaceDegrees ⟨i, by omega⟩ =
      List.replicate i 0 ++ 1 :: List.replicate j 0 := by
    simp [relativeBarFaceDegrees, show n - i = j by omega]
  exact ⟨_, he, fun _ h => n.relativeBarFaceDegrees_injective (h.trans he.symm)⟩

end Nat

namespace TauCeti.InternalGrading.RelativeBar

universe u v w
variable {k : Type v} {A : Type u} [CommRing k] [Ring A] [Algebra k A]
    (G : InternalGrading k A ℤ) [SetLike.GradedMonoid G.piece]

local notation "S₀" => G.piece 0
local notation "V₁" => G.piece 1

/-- All-one tensor word in a fixed length. -/
abbrev diagonalWord (p : ℕ) := (word G (List.replicate p 0)).space

/-- The multidegree containing a degree-two factor at the specified position. -/
abbrev faceWord (n : ℕ) (i : Fin (n + 1)) :=
  (word G (n.relativeBarFaceDegrees i)).space

/-- Expose the indicated adjacent pair of degree-one factors in the diagonal word. -/
def diagonalAt (n : ℕ) (i : Fin (n + 1)) :
    diagonalWord G (n + 2) ≃ₗ[S₀ᵐᵒᵖ]
      ↥(word G (n.relativeBarSplitDegrees i)).space :=
  LinearEquiv.cast (R := S₀ᵐᵒᵖ) (M := fun l => (word G l).space)
    (List.replicate_eq_replicate_append_cons_cons 0 n i)

/-- Exposing an adjacent pair transports the same element along the splitting of the list. -/
theorem diagonalAt_apply (n : ℕ) (i : Fin (n + 1)) (x : diagonalWord G (n + 2)) :
    diagonalAt G n i x = cast (congrArg (fun l => ↥(word G l).space)
      (List.replicate_eq_replicate_append_cons_cons 0 n i)) x := by
  rw [diagonalAt, LinearEquiv.cast_apply]

/-- Exposing the leading pair leaves the displayed word unchanged. -/
@[simp↓] theorem diagonalAt_zero_apply (n : ℕ) (x : diagonalWord G (n + 2)) :
    diagonalAt G n 0 x = x := by
  rw [diagonalAt_apply]
  rfl

private theorem cast_word_cons {l l' : List ℕ} (h : l = l') (v : V₁)
    (t : (word G l).space) :
    cast (congrArg (fun l => ↥(word G (0 :: l)).space) h)
        (cons G (a := 0) (T := word G l) v t) =
      cons G (a := 0) (T := word G l') v (cast (congrArg (fun l => ↥(word G l).space) h) t) := by
  cases h
  rfl

/-- Exposing a successor position leaves the leading letter in place. -/
@[simp↓] theorem diagonalAt_succ_cons (n : ℕ) (i : Fin (n + 1)) (v : V₁)
    (t : diagonalWord G (n + 2)) :
    diagonalAt G (n + 1) i.succ (cons G (a := 0) (T := word G (List.replicate (n + 2) 0)) v t) =
      cast (congrArg (fun l => ↥(word G l).space) (n.relativeBarSplitDegrees_succ i).symm)
        (cons G (a := 0) (T := word G (n.relativeBarSplitDegrees i)) v (diagonalAt G n i t)) := by
  simp only [diagonalAt_apply]
  rw [← cast_word_cons G (List.replicate_eq_replicate_append_cons_cons 0 n i) v t, cast_cast]

/-- The left action on a word is unchanged by exposing any adjacent pair. -/
theorem diagonalAt_smul_left (n : ℕ) (i : Fin (n + 1)) (s : S₀)
    (x : diagonalWord G (n + 2)) :
    diagonalAt G n i (s • x) = s • diagonalAt G n i x := by
  simpa only [diagonalAt, LinearEquiv.cast_apply] using
    (LinearEquiv.cast (R := S₀) (M := fun l => (word G l).space)
      (List.replicate_eq_replicate_append_cons_cons 0 n i)).map_smul s x

/-- The `i`th unsummed adjacent multiplication on the diagonal tensor word. -/
def diagonalFace (n : ℕ) (i : Fin (n + 1)) :
    diagonalWord G (n + 2) →ₗ[S₀ᵐᵒᵖ] faceWord G n i :=
  (rightFace G 0 0 (List.replicate (n - i.val) 0) (List.replicate i.val 0)).comp
    (diagonalAt G n i).toLinearMap

/-- Computing an adjacent coordinate after exposing the multiplication position. -/
theorem diagonalFace_apply (n : ℕ) (i : Fin (n + 1)) (x : diagonalWord G (n + 2)) :
    diagonalFace G n i x =
      face G 0 0 (List.replicate (n - i.val) 0) (List.replicate i.val 0) (diagonalAt G n i x) := by
  rw [diagonalFace, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, rightFace_apply]

/-- The first face multiplies the first two letters of a pure diagonal word. -/
@[simp↓] theorem diagonalFace_zero_cons (n : ℕ) (x y : V₁) (t : diagonalWord G n) :
    diagonalFace G n 0 (cons G (a := 0) (T := word G (List.replicate (n + 1) 0)) x
        (cons G (a := 0) (T := word G (List.replicate n 0)) y t)) =
      cons G (a := 1) (T := word G (List.replicate n 0)) (multiply G (a := 0) (b := 0) x y) t := by
  rw [diagonalFace_apply, diagonalAt_zero_apply]
  exact face_nil_cons G 0 0 (List.replicate n 0) x y t

private theorem face_cast_suffix (pre : List ℕ) {l l' : List ℕ} (h : l = l')
    (z : ↥(word G (pre ++ 0 :: 0 :: l)).space) :
    face G 0 0 l' pre (cast (congrArg (fun l => ↥(word G (pre ++ 0 :: 0 :: l)).space) h) z) =
      cast (congrArg (fun l => ↥(word G (pre ++ 1 :: l)).space) h) (face G 0 0 l pre z) := by
  cases h
  rfl

/-- A face in a successor position preserves the leading letter and multiplies in the suffix. -/
@[simp↓] theorem diagonalFace_succ_cons (n : ℕ) (i : Fin (n + 1)) (v : V₁)
    (t : diagonalWord G (n + 2)) :
    diagonalFace G (n + 1) i.succ (cons G (a := 0) (T := word G (List.replicate (n + 2) 0)) v t) =
      cast (congrArg (fun l => ↥(word G l).space) (n.relativeBarFaceDegrees_succ i).symm)
        (cons G (a := 0) (T := word G (n.relativeBarFaceDegrees i)) v (diagonalFace G n i t)) := by
  obtain ⟨j, hj⟩ := i
  rw [diagonalFace_apply G (n + 1), diagonalAt_succ_cons, diagonalFace_apply G n]
  let pre := List.replicate j 0
  have hs : List.replicate (n - j) 0 = List.replicate (n + 1 - (j + 1)) 0 := by
    rw [Nat.add_sub_add_right]
  let hd := congrArg (fun l => pre ++ 0 :: 0 :: l) hs
  let hf := congrArg (fun l => pre ++ 1 :: l) hs
  let d := diagonalAt G n ⟨j, hj⟩ t
  -- Both lists start with zero. Expose the common cons and the transported suffix
  -- so the same face can be applied before and after the length identification.
  change face G 0 0 _ (0 :: pre)
      (cast (congrArg (fun l => ↥(word G (0 :: l)).space) hd) (cons G (a := 0) v d)) =
    cast (congrArg (fun l => ↥(word G (0 :: l)).space) hf)
      (cons G (a := 0) v (face G 0 0 (List.replicate (n - j) 0) pre d))
  rw [cast_word_cons G hd, cast_word_cons G hf, face_cons_apply, face_cast_suffix G pre hs]

/-- Each adjacent multiplication preserves the outer left action. -/
theorem diagonalFace_smul_left (n : ℕ) (i : Fin (n + 1)) (s : S₀)
    (x : diagonalWord G (n + 2)) :
    diagonalFace G n i (s • x) = s • diagonalFace G n i x := by
  rw [diagonalFace_apply, diagonalFace_apply, diagonalAt_smul_left, map_smul]

/-- The signed `i`th coordinate of the outgoing reduced bar differential. -/
def signedDiagonalFace (n : ℕ) (i : Fin (n + 1)) :
    diagonalWord G (n + 2) →ₗ[S₀ᵐᵒᵖ] faceWord G n i :=
  if Even i.val then diagonalFace G n i else -diagonalFace G n i

/-- The signs alternate from a positive first face. -/
@[simp] theorem signedDiagonalFace_apply (n : ℕ) (i : Fin (n + 1)) (x : diagonalWord G (n + 2)) :
    signedDiagonalFace G n i x =
      if Even i.val then diagonalFace G n i x else -diagonalFace G n i x := by
  by_cases h : Even i.val <;> simp [signedDiagonalFace, h]

/-- The outgoing differential in weight equal to length, in its distinct multiweight coordinates. -/
def diagonalDifferential (n : ℕ) :
    diagonalWord G (n + 2) →ₗ[S₀ᵐᵒᵖ] ((i : Fin (n + 1)) → faceWord G n i) :=
  LinearMap.pi (signedDiagonalFace G n)

/-- The signed coordinate at a prescribed position. -/
@[simp] theorem diagonalDifferential_apply (n : ℕ) (x : diagonalWord G (n + 2)) (i : Fin (n + 1)) :
    diagonalDifferential G n x i =
      if Even i.val then diagonalFace G n i x else -diagonalFace G n i x := by
  rw [diagonalDifferential, LinearMap.pi_apply, signedDiagonalFace_apply]

/-- The common kernel of the actual adjacent multiplication maps. -/
def cycles (n : ℕ) : Submodule S₀ᵐᵒᵖ (diagonalWord G (n + 2)) :=
  LinearMap.ker (diagonalDifferential G n)

/-- Diagonal cycles are precisely the kernel of the signed outgoing map. -/
theorem cycles_eq_ker_diagonalDifferential (n : ℕ) :
    cycles G n = LinearMap.ker (diagonalDifferential G n) := by
  rw [cycles]

/-- The alternation of signs causes no cancellation between distinct multiweights. -/
theorem cycles_eq_iInf (n : ℕ) : cycles G n = ⨅ i, LinearMap.ker (diagonalFace G n i) := by
  rw [cycles_eq_ker_diagonalDifferential, diagonalDifferential, LinearMap.ker_pi]
  refine iInf_congr fun i => ?_
  unfold signedDiagonalFace
  split <;> simp

/-- A diagonal cycle is killed by each unsigned adjacent multiplication. -/
@[simp] theorem mem_cycles_iff (n : ℕ) (x : diagonalWord G (n + 2)) :
    x ∈ cycles G n ↔ ∀ i, diagonalFace G n i x = 0 := by
  rw [cycles_eq_iInf]
  simp

/-- The common kernel is also closed under the outer left action. -/
theorem smul_mem_cycles (n : ℕ) (s : S₀) {x : diagonalWord G (n + 2)}
    (hx : x ∈ cycles G n) : s • x ∈ cycles G n := by
  simp only [mem_cycles_iff] at hx ⊢
  simp [diagonalFace_smul_left, hx]

/-- With injective right-module coefficients, the annihilator of the common kernel
consists exactly of sums of face functionals. -/
theorem forall_mem_cycles_eq_zero_iff_exists_eq_sum {I : Type w} [AddCommGroup I]
    [Module S₀ᵐᵒᵖ I] [Small.{w} S₀ᵐᵒᵖ] [Module.Injective S₀ᵐᵒᵖ I] (n : ℕ)
    (f : diagonalWord G (n + 2) →ₗ[S₀ᵐᵒᵖ] I) :
    (∀ x ∈ cycles G n, f x = 0) ↔
      ∃ g : (i : Fin (n + 1)) → faceWord G n i →ₗ[S₀ᵐᵒᵖ] I,
        ∀ x, f x = ∑ i, g i (signedDiagonalFace G n i x) := by
  rw [cycles_eq_ker_diagonalDifferential, diagonalDifferential]
  -- Vanishing on a submodule means inclusion in the kernel of the functional.
  change LinearMap.ker (LinearMap.pi (signedDiagonalFace G n)) ≤ LinearMap.ker f ↔ _
  rw [LinearMap.ker_pi]
  exact LinearMap.iInf_ker_le_iff_exists_eq_sum (signedDiagonalFace G n) f

end TauCeti.InternalGrading.RelativeBar
