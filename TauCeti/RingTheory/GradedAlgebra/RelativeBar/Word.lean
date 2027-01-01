/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

/- Adapted from the unpublished KoszulBarWord by The Tau Ceti contributors. -/

module

public import TauCeti.RingTheory.GradedAlgebra.PieceActions
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Actions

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
variable {k : Type v} {A : Type u} [CommRing k] [Ring A] [Algebra k A]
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
  BalancedTensorProduct.leftIsScalarTower BalancedTensorProduct.rightModule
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

-- The recursive equation must reduce when constructing a face at an arbitrary prefix.
/-- The regular terminal coefficient and successive relative tensor factors. -/
@[expose] def word : List ℕ → Strand k S₀
  | [] => { space := ModuleCat.of k S₀, leftModule := Semiring.toModule,
            tower := gradeZeroLeftTower G,
            rightModule := inferInstanceAs (Module S₀ᵐᵒᵖ S₀),
            rightTower := gradeZeroRightTower G,
            outerComm := ⟨fun a b z => Subtype.ext (mul_assoc a.val z.val b.unop.val).symm⟩ }
  | a :: l => prepend G a (word l)

/-- A nonempty word tensors its first homogeneous entry with the suffix. -/
theorem word_cons (a : ℕ) (l : List ℕ) : word G (a :: l) = prepend G a (word G l) := by
  rw [word]

/-- The ordered product of two adjacent positive homogeneous entries. -/
def multiply {a b : ℕ} (x : P[a]) (y : P[b]) : P[a + b + 1] :=
  ⟨x.val * y.val, by
    exact (show (a : ℤ) + 1 + (b + 1) = ((a + b + 1 : ℕ) : ℤ) + 1 by omega) ▸
      SetLike.mul_mem_graded x.prop y.prop⟩

/-- The underlying algebra element of an adjacent product retains the word order. -/
@[simp] theorem multiply_val {a b : ℕ} (x : P[a]) (y : P[b]) :
    (multiply G x y).val = x.val * y.val := by
  unfold multiply
  rfl

private def mulLeft {a b : ℕ} (x : P[a]) : P[b] →ₗ[k] P[a + b + 1] where
  toFun := multiply G x
  map_add' y z := Subtype.ext (mul_add x.val y.val z.val)
  map_smul' c y := Subtype.ext (mul_smul_comm c x.val y.val)

private def mergeAt {a b : ℕ} (T : Strand k S₀) (x : P[a]) :
    (prepend G b T).space →ₗ[k] (prepend G (a + b + 1) T).space :=
  BalancedTensorProduct.map (mulLeft G x) LinearMap.id
    (fun s y => Subtype.ext (mul_assoc x.val y.val s.val).symm) (fun _ _ => rfl)

private theorem mergeAt_cons {a b : ℕ} (T : Strand k S₀) (x : P[a]) (y : P[b]) (t : T.space) :
    mergeAt G T x (cons G y t) = cons G (multiply G x y) t := map_tmul ..

private def mergePair (a b : ℕ) (T : Strand k S₀) :
    P[a] →ₗ[k] (prepend G b T).space →ₗ[k] (prepend G (a + b + 1) T).space where
  toFun := mergeAt G T
  map_add' x y := by
    apply BalancedTensorProduct.hom_ext
    intro v t
    -- Expose the pointwise sum on a pure suffix.
    change mergeAt G T (x + y) (cons G v t) = mergeAt G T x (cons G v t) + _
    rw [mergeAt_cons, mergeAt_cons, mergeAt_cons]
    exact (congrArg (fun z => cons G z t)
      (Subtype.ext (add_mul x.val y.val v.val))).trans (add_tmul ..)
  map_smul' c x := by
    apply BalancedTensorProduct.hom_ext
    intro v t
    -- Expose pointwise scalar multiplication.
    change mergeAt G T (c • x) (cons G v t) = c • mergeAt G T x (cons G v t)
    rw [mergeAt_cons, mergeAt_cons]
    exact (congrArg (fun z => cons G z t)
      (Subtype.ext (smul_mul_assoc c x.val v.val))).trans (smul_tmul ..)

private def mergeLinear (a b : ℕ) (T : Strand k S₀) :
    (prepend G a (prepend G b T)).space →ₗ[k] (prepend G (a + b + 1) T).space :=
  lift (mergePair G a b T) (fun s x t => by
    -- Expand the curried map before induction on the suffix.
    change mergeAt G T (op s • x) t = mergeAt G T x (s • t)
    induction t using BalancedTensorProduct.induction_on with
    | ht y t =>
      rw [smul_tmul_left]
      exact (mergeAt_cons G T _ y t).trans ((congrArg (fun z => cons G z t)
        (Subtype.ext (mul_assoc x.val s.val y.val))).trans (mergeAt_cons G T x _ t).symm)
    | ha t u ht hu => simp only [smul_add, map_add, ht, hu])

private theorem mergeLinear_cons (a b : ℕ) (T : Strand k S₀) (x : P[a]) (y : P[b]) (t : T.space) :
    mergeLinear G a b T (cons G x (cons G y t)) = cons G (multiply G x y) t := by
  unfold mergeLinear
  rw [lift_tmul]
  exact mergeAt_cons G T x y t

/-- The first bar face, left-linear for the outer action. -/
def merge (a b : ℕ) (T : Strand k S₀) :
    (prepend G a (prepend G b T)).space →ₗ[S₀] (prepend G (a + b + 1) T).space where
  toFun := mergeLinear G a b T
  map_add' := map_add _
  map_smul' s z := by
    -- Expose the underlying map for the equivariance proof.
    change mergeLinear G a b T (s • z) = s • mergeLinear G a b T z
    induction z using BalancedTensorProduct.induction_on with
    | ht x t =>
      rw [smul_tmul_left]
      induction t using BalancedTensorProduct.induction_on with
      | ht y t =>
        rw [show mergeLinear G a b T (tmul k S₀ (s • x) (tmul k S₀ y t)) =
          cons G (multiply G (s • x) y) t from mergeLinear_cons G a b T _ y t,
          show mergeLinear G a b T (tmul k S₀ x (tmul k S₀ y t)) =
          cons G (multiply G x y) t from mergeLinear_cons G a b T x y t]
        exact (congrArg (fun z => cons G z t)
          (Subtype.ext (mul_assoc s.val x.val y.val))).trans (smul_tmul_left ..).symm
      | ha t u ht hu => simp only [tmul_add, map_add, smul_add, ht, hu]
    | ha x y hx hy => simp only [smul_add, map_add, hx, hy]

/-- The first face multiplies the two indicated entries and preserves the suffix. -/
theorem merge_cons (a b : ℕ) (T : Strand k S₀) (x : P[a]) (y : P[b]) (t : T.space) :
    merge G a b T (cons G x (cons G y t)) = cons G (multiply G x y) t :=
  mergeLinear_cons G a b T x y t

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

/-- A nonempty prefix leaves its first letter unchanged. -/
theorem face_cons (a b c : ℕ) (suf pre : List ℕ) :
    face G a b suf (c :: pre) = lTensorLeft k P[c] S₀ (face G a b suf pre) := by
  rw [face]

/-- Adjacent multiplication commutes with the right action coming from the terminal coefficient. -/
theorem merge_smul_right (a b : ℕ) (T : Strand k S₀) (s : S₀ᵐᵒᵖ)
    (z : (prepend G a (prepend G b T)).space) :
    merge G a b T (s • z) = s • merge G a b T z := by
  induction z using BalancedTensorProduct.induction_on with
  | ht x t =>
    rw [smul_tmul_right]
    induction t using BalancedTensorProduct.induction_on with
    | ht y t =>
      rw [smul_tmul_right]
      -- Write the nested pure tensor using the word constructor.
      change merge G a b T (cons G x (cons G y (s • t))) =
        s • merge G a b T (cons G x (cons G y t))
      rw [merge_cons, merge_cons]
      exact (smul_tmul_right ..).symm
    | ha t u ht hu => simp only [smul_add, tmul_add, map_add, ht, hu]
  | ha x y hx hy => simp only [smul_add, map_add, hx, hy]

private theorem lTensorLeft_smul_right (a : ℕ) {T U : Strand k S₀} (f : T.space →ₗ[S₀] U.space)
    (hf : ∀ (s : S₀ᵐᵒᵖ) t, f (s • t) = s • f t) (s : S₀ᵐᵒᵖ)
    (z : BalancedTensorProduct k S₀ P[a] T.space) :
    lTensorLeft k P[a] S₀ f (s • z) = s • lTensorLeft k P[a] S₀ f z := by
  rw [lTensorLeft_apply, lTensorLeft_apply, lTensor_eq_map]
  exact map_smul_right S₀ᵐᵒᵖ LinearMap.id (f.restrictScalars k)
    (fun _ _ => rfl) f.map_smul hf s z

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
    exact lTensorLeft_smul_right G c (face G a b suf l) ih s z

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
