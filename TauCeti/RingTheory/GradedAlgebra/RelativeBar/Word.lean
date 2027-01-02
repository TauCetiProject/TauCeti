/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

/- Adapted from the unpublished KoszulBarWord by The Tau Ceti contributors. -/

module

public import TauCeti.RingTheory.GradedAlgebra.MultiplicationStrand
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Associator
import TauCeti.LinearAlgebra.TensorProduct.Balanced.Actions.LeftTensor

/-!
# Multiweight tensors in the normalized relative bar construction

A list records the excess above one of each positive internal degree. The tensor is
right-associated over degree zero and ends in the regular base module. A face multiplies
adjacent homogeneous factors in their original order, leaving the other factors in place.
-/

public noncomputable section

namespace TauCeti.InternalGrading.RelativeBar

open MulOpposite BalancedTensorProduct

universe u v
variable {k : Type v} {A : Type u}

section Multiplication

variable [CommSemiring k] [Semiring A] [Algebra k A]
    (G : InternalGrading k A ℤ) [SetLike.GradedMonoid G.piece]

local notation "P[" a "]" => G.piece ((a : ℤ) + 1)

/-- The ordered product of two adjacent positive homogeneous entries, indexed by excess. -/
def multiply {a b : ℕ} : P[a] →ₗ[k] P[b] →ₗ[k] P[a + b + 1] :=
  (DirectSum.gMulLHom k (fun i => G.piece i) (i := (a : ℤ) + 1) (j := (b : ℤ) + 1)).compr₂
    (LinearEquiv.ofEq _ _ (congrArg G.piece (by omega))).toLinearMap

/-- The degree cast in the product preserves the order of the underlying algebra elements. -/
@[simp] theorem multiply_val {a b : ℕ} (x : P[a]) (y : P[b]) :
    (multiply G x y).val = x.val * y.val := by
  simp [multiply, DirectSum.gMulLHom]

end Multiplication

variable [CommRing k] [Ring A] [Algebra k A]
    (G : InternalGrading k A ℤ) [SetLike.GradedMonoid G.piece]

local notation "S₀" => G.piece 0
local notation "P[" a "]" => G.piece ((a : ℤ) + 1)

attribute [local instance] pieceLeftModule pieceRightModule pieceLeftTower pieceRightTower
  pieceActionsComm gradeZeroLeftTower gradeZeroRightTower

/-- A suffix of a relative tensor word, retaining its ground and outer left actions. -/
structure Strand (k : Type v) (S : Type u) [CommRing k] [Ring S] [Algebra k S] where
  /-- The ground module of the strand. -/
  space : ModuleCat.{u} k
  /-- The outer left action balances the next tensor factor. -/
  [leftModule : Module S space]
  /-- The outer action extends ground scalars. -/
  [tower : IsScalarTower k S space]
  /-- The outer right action on the last factor. -/
  [rightModule : Module Sᵐᵒᵖ space]
  /-- Restriction of the outer right action recovers the ground action. -/
  [rightTower : IsScalarTower k Sᵐᵒᵖ space]
  /-- The two outer actions commute. -/
  [outerComm : SMulCommClass S Sᵐᵒᵖ space]

attribute [instance] Strand.leftModule Strand.tower Strand.rightModule
  Strand.outerComm Strand.rightTower
attribute [local instance 100] BalancedTensorProduct.leftModule
  BalancedTensorProduct.leftSMulCommClass BalancedTensorProduct.rightModule
  BalancedTensorProduct.rightSMulCommClass BalancedTensorProduct.outerSMulCommClass

/-- Adjoin one homogeneous factor of internal degree `a + 1` to a suffix. -/
abbrev prepend (a : ℕ) (T : Strand k S₀) : Strand k S₀ where
  space := ModuleCat.of k (BalancedTensorProduct k S₀ P[a] T.space)
  leftModule := BalancedTensorProduct.leftModule S₀
  tower := BalancedTensorProduct.leftIsScalarTower S₀
  rightModule := BalancedTensorProduct.rightModule S₀ᵐᵒᵖ
  rightTower := BalancedTensorProduct.rightIsScalarTower S₀ᵐᵒᵖ
  outerComm := BalancedTensorProduct.outerSMulCommClass S₀ S₀ᵐᵒᵖ

/-- Prepending a homogeneous element to an element of a strand. -/
abbrev cons {a : ℕ} {T : Strand k S₀} (x : P[a]) (t : T.space) :
    (prepend G a T).space := tmul k S₀ x t

/-- The outer left action on a pure word acts on its leading letter. -/
@[simp↓] theorem smul_cons {a : ℕ} {T : Strand k S₀} (s : S₀) (x : P[a]) (t : T.space) :
    s • cons G x t = cons G (s • x) t := by
  unfold cons
  exact smul_tmul_left S₀ s x t

-- A face at an arbitrary prefix needs the recursive equation. The simplifier must also
-- recognize nested `cons` terms as elements of the implicit word modules in its rules.
/-- The regular terminal coefficient and successive relative tensor factors. -/
@[expose, implicit_reducible] def word : List ℕ → Strand k S₀
  | [] => { space := ModuleCat.of k S₀, leftModule := Semiring.toModule,
            tower := gradeZeroLeftTower G,
            rightModule := inferInstanceAs (Module S₀ᵐᵒᵖ S₀),
            rightTower := gradeZeroRightTower G,
            outerComm := ⟨fun a b z => Subtype.ext (mul_assoc a.val z.val b.unop.val).symm⟩ }
  | a :: l => prepend G a (word l)

/-- A nonempty word tensors its first homogeneous entry with the suffix. -/
theorem word_cons (a : ℕ) (l : List ℕ) : word G (a :: l) = prepend G a (word G l) := by
  rw [word]

/-- The balanced product of two letters, expressed in the excess indexing convention. -/
def balancedMul (a b : ℕ) : BalancedTensorProduct k S₀ P[a] P[b] →ₗ[k] P[a + b + 1] :=
  (LinearEquiv.ofEq _ _ (congrArg G.piece (by omega))).toLinearMap.comp
    (G.pieceMulBalanced ((a : ℤ) + 1) ((b : ℤ) + 1))

/-- Balanced multiplication evaluates to the ordered homogeneous product. -/
@[simp] theorem balancedMul_tmul {a b : ℕ} (x : P[a]) (y : P[b]) :
    balancedMul G a b (tmul k S₀ x y) = multiply G x y := by
  apply Subtype.ext
  simp [balancedMul, DirectSum.gMulLHom]

/-- The diagonal bar product is the first-letter strand product in suffix degree one. -/
theorem balancedMul_zero_zero : balancedMul G 0 0 = G.firstLetterMul 1 := by
  apply BalancedTensorProduct.hom_ext
  intro x y
  apply Subtype.ext
  exact (congrArg Subtype.val (balancedMul_tmul G (a := 0) (b := 0) x y)).trans
    ((multiply_val G (a := 0) (b := 0) x y).trans (G.firstLetterMul_tmul x y).symm)

/-- Left multiplication by a degree-zero element acts on the first input. -/
theorem balancedMul_smul_left (a b : ℕ) (s : S₀) (z : BalancedTensorProduct k S₀ P[a] P[b]) :
    balancedMul G a b (s • z) = s • balancedMul G a b z := by
  apply Subtype.ext
  simp [balancedMul, pieceMulBalanced_smul_left]

/-- Right multiplication by a degree-zero element acts on the second input. -/
theorem balancedMul_smul_right (a b : ℕ) (s : S₀) (z : BalancedTensorProduct k S₀ P[a] P[b]) :
    balancedMul G a b (op s • z) = op s • balancedMul G a b z := by
  apply Subtype.ext
  simp [balancedMul, pieceMulBalanced_smul_right]

/-- The first bar face reassociates the word and tensors balanced multiplication
with the identity on the suffix. -/
def merge (a b : ℕ) (T : Strand k S₀) :
    (prepend G a (prepend G b T)).space →ₗ[S₀] (prepend G (a + b + 1) T).space where
  toFun z := BalancedTensorProduct.map (balancedMul G a b) LinearMap.id
    (balancedMul_smul_right G a b) (fun _ _ => rfl) (assoc.symm z)
  map_add' x y := by rw [map_add, map_add]
  map_smul' s z := by
    obtain ⟨w, rfl⟩ := assoc.surjective z
    rw [← assoc_smul_left, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
    exact map_smul_left S₀ _ LinearMap.id _ _ (balancedMul_smul_left G a b) s w

/-- A face acts only on the first pair after reassociation. -/
theorem merge_apply (a b : ℕ) (T : Strand k S₀) (z : (prepend G a (prepend G b T)).space) :
    merge G a b T z = BalancedTensorProduct.map (balancedMul G a b) LinearMap.id
      (balancedMul_smul_right G a b) (fun _ _ => rfl) (assoc.symm z) := by
  unfold merge
  rfl

/-- The first face multiplies the two indicated entries and preserves the suffix. -/
@[simp↓] theorem merge_cons (a b : ℕ) (T : Strand k S₀) (x : P[a]) (y : P[b]) (t : T.space) :
    merge G a b T (cons G x (cons G y t)) = cons G (multiply G x y) t := by
  rw [merge_apply]
  unfold cons
  rw [assoc_symm_tmul, map_tmul, balancedMul_tmul, LinearMap.id_apply]

/-- Adjacent multiplication commutes with the right action on the terminal coefficient. -/
theorem merge_smul_right (a b : ℕ) (T : Strand k S₀) (s : S₀ᵐᵒᵖ)
    (z : (prepend G a (prepend G b T)).space) :
    merge G a b T (s • z) = s • merge G a b T z := by
  obtain ⟨w, rfl⟩ := assoc.surjective z
  rw [merge_apply, merge_apply, ← assoc_smul_right, LinearEquiv.symm_apply_apply,
    LinearEquiv.symm_apply_apply]
  exact map_smul_right S₀ᵐᵒᵖ _ LinearMap.id _ _ (fun _ _ => rfl) s w

/-- Multiply the adjacent factors following any specified prefix. -/
def face (a b : ℕ) (suffix : List ℕ) : (pre : List ℕ) →
    (word G (pre ++ a :: b :: suffix)).space →ₗ[S₀]
      (word G (pre ++ (a + b + 1) :: suffix)).space
  | [] => merge G a b (word G suffix)
  | c :: l => lTensorLeft k P[c] S₀ (face a b suffix l)

/-- The empty prefix gives the initial multiplication. -/
@[simp] theorem face_nil (a b : ℕ) (suf : List ℕ) :
    face G a b suf [] = merge G a b (word G suf) := by
  rw [face]

-- Apply before `face_nil` so that matching the word indices does not require the
-- simplifier to identify the implicit modules of `word` and `prepend`.
/-- At the start of a pure word the face multiplies exactly the leading pair. -/
@[simp↓] theorem face_nil_cons (a b : ℕ) (suf : List ℕ) (x : P[a]) (y : P[b])
    (t : (word G suf).space) :
    face G a b suf [] (cons G x (cons G y t)) = cons G (multiply G x y) t := by
  rw [face_nil]
  exact merge_cons G a b (word G suf) x y t

/-- A nonempty prefix leaves its first letter unchanged. -/
@[simp] theorem face_cons (a b c : ℕ) (suf pre : List ℕ) :
    face G a b suf (c :: pre) = lTensorLeft k P[c] S₀ (face G a b suf pre) := by
  rw [face]

/-- On a pure word the face skips the first letter of a nonempty prefix. -/
@[simp↓] theorem face_cons_apply (a b c : ℕ) (suf pre : List ℕ) (x : P[c])
    (t : (word G (pre ++ a :: b :: suf)).space) :
    face G a b suf (c :: pre) (cons G x t) = cons G x (face G a b suf pre t) := by
  rw [face_cons]
  -- The word constructors are pure tensors for the suffix and its image.
  exact (lTensorLeft_apply k P[c] S₀ (face G a b suf pre) (tmul k S₀ x t)).trans
    (lTensor_tmul (k := k) (face G a b suf pre) x t)

/-- All the bar faces are right-linear, as required for the base-valued right dual. -/
theorem face_smul_right (a b : ℕ) (suf : List ℕ) (pre : List ℕ) (s : S₀ᵐᵒᵖ)
    (z : (word G (pre ++ a :: b :: suf)).space) :
    face G a b suf pre (s • z) = s • face G a b suf pre z := by
  induction pre generalizing s with
  | nil =>
    rw [face]
    exact merge_smul_right G a b (word G suf) s z
  | cons c l ih =>
    rw [face]
    rw [lTensorLeft_apply, lTensorLeft_apply]
    exact lTensor_smul_right k P[c] S₀ᵐᵒᵖ (face G a b suf l) ih s z

/-- The right-linear form of the bar face. -/
def rightFace (a b : ℕ) (suf pre : List ℕ) :
    (word G (pre ++ a :: b :: suf)).space →ₗ[S₀ᵐᵒᵖ]
      (word G (pre ++ (a + b + 1) :: suf)).space where
  toFun := face G a b suf pre
  map_add' := map_add _
  map_smul' := face_smul_right G a b suf pre

/-- The two sided-linear forms evaluate to the same adjacent product. -/
@[simp] theorem rightFace_apply (a b : ℕ) (suf pre : List ℕ)
    (x : (word G (pre ++ a :: b :: suf)).space) :
    rightFace G a b suf pre x = face G a b suf pre x := by
  unfold rightFace
  rfl

end TauCeti.InternalGrading.RelativeBar
