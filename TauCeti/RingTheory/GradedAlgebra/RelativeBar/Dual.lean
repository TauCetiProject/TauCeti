/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

/- Adapted from the unpublished KoszulBarWordDual by The Tau Ceti contributors. -/

module

public import TauCeti.RingTheory.GradedAlgebra.RelativeBar.Diagonal
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.RightDual

/-!
# Reversed right duals of relative bar words

The recursive comparison tensors the dual of the suffix with the dual of the first
letter, in that order. This evaluation works for arbitrary letters. It is an equivalence
when every letter is finite projective as a right module. If the regular right module is
injective, functionals on cycles extend to the full word and the kernel of restriction
consists of the sums of face functionals.
-/

public noncomputable section

namespace TauCeti.InternalGrading.RelativeBar

open MulOpposite BalancedTensorProduct
open scoped BimoduleRightDual

universe u v
variable {k : Type v} {A : Type u} [CommRing k] [Ring A] [Algebra k A]
    (G : InternalGrading k A ℤ) [SetLike.GradedMonoid G.piece]

local notation "S₀" => G.piece 0
local notation "V₁" => G.piece 1
local notation "P[" a "]" => G.piece ((a : ℤ) + 1)
attribute [local instance 900] pieceRightModule
attribute [local instance] pieceLeftModule pieceLeftTower pieceRightTower
  pieceActionsComm gradedAlgebra gradeZeroLeftTower gradeZeroRightTower
attribute [local instance 100] BalancedTensorProduct.rightModule

/-- A concrete tensor model for the regular right dual of a bar strand, with its
outer right action retained so the next balanced tensor can be formed. -/
structure DualModel (T : Strand k S₀) where
  /-- The ground module of reversed words. -/
  space : ModuleCat.{u} k
  /-- The outer right action on the reversed word. -/
  [rightModule : Module S₀ᵐᵒᵖ space]
  /-- Evaluation on primal words. -/
  pairing : space →ₗ[k] BimoduleRightDual S₀ T.space
  /-- Equivariance in the domain action of the right dual. -/
  pairing_op_smul : ∀ (s : S₀) z, pairing (op s • z) = op s • pairing z

attribute [instance] DualModel.rightModule

/-- Append the dual of one letter to the right of the reversed suffix. -/
abbrev appendDual (a : ℕ) {T : Strand k S₀} (M : DualModel G T) : DualModel G (prepend G a T) := by
  let idV : Module.End k (BimoduleRightDual S₀ P[a]) := LinearMap.id
  let e : BalancedTensorProduct k S₀ M.space (BimoduleRightDual S₀ P[a]) →ₗ[k]
      BalancedTensorProduct k S₀ (BimoduleRightDual S₀ T.space) (BimoduleRightDual S₀ P[a]) :=
    BalancedTensorProduct.map M.pairing idV M.pairing_op_smul (fun _ _ => rfl)
  let q := BimoduleRightDual.tensorMap k S₀ P[a] T.space
  have he := BalancedTensorProduct.map_smul_right (k := k) (A := S₀) (M := M.space)
    (M' := BimoduleRightDual S₀ T.space)
    (N := BimoduleRightDual S₀ P[a]) (N' := BimoduleRightDual S₀ P[a]) S₀ᵐᵒᵖ
    M.pairing idV M.pairing_op_smul (fun _ _ => rfl) (fun _ _ => rfl)
  exact {
    space := ModuleCat.of k (BalancedTensorProduct k S₀ M.space (BimoduleRightDual S₀ P[a]))
    rightModule := BalancedTensorProduct.rightModule S₀ᵐᵒᵖ
    pairing := q.comp e
    pairing_op_smul := fun s z => (congrArg q (he (op s) z)).trans
      (BimoduleRightDual.tensorMap_op_smul k S₀ P[a] T.space s (e z)) }

/-- The appended dual letter is evaluated on the first primal letter. Its coefficient
acts on the remaining primal word before the suffix functional is evaluated. -/
@[simp↓] theorem appendDual_pairing_tmul_cons (a : ℕ) {T : Strand k S₀} (M : DualModel G T)
    (f : M.space) (φ : BimoduleRightDual S₀ P[a]) (v : P[a]) (t : T.space) :
    (appendDual G a M).pairing (tmul k S₀ f φ) (cons G v t) = M.pairing f (φ v • t) := by
  unfold appendDual cons
  rw [LinearMap.comp_apply, map_tmul, LinearMap.id_apply, BimoduleRightDual.tensorMap_tmul_tmul]

/-- The reversed dual of a multiweight word, based at the dual of the terminal coefficient. -/
def wordDual : (l : List ℕ) → DualModel G (word G l)
  | [] => { space := ModuleCat.of k (BimoduleRightDual S₀ (word G []).space)
            rightModule := BimoduleRightDual.rightModule S₀ (word G []).space
            pairing := LinearMap.id
            pairing_op_smul := fun _ _ => rfl }
  | a :: l => appendDual G a (wordDual l)

/-- Reversed dual of the word in which every letter has degree one. -/
abbrev diagonalDual (p : ℕ) : DualModel G (word G (List.replicate p 0)) :=
  wordDual G (List.replicate p 0)

/-- Appending a last dual letter identifies the reversed tensor with the dual word
whose first primal letter has excess `a`. -/
def wordDualCons (a : ℕ) (l : List ℕ) :
    BalancedTensorProduct k S₀ (wordDual G l).space (BimoduleRightDual S₀ P[a]) ≃ₗ[k]
      (wordDual G (a :: l)).space :=
  LinearEquiv.refl k _

/-- The outer right action on a dual word is the action on the last dual letter. -/
@[simp] theorem wordDualCons_op_smul (a : ℕ) (l : List ℕ) (s : S₀)
    (z : BalancedTensorProduct k S₀ (wordDual G l).space (BimoduleRightDual S₀ P[a])) :
    wordDualCons G a l (op s • z) = op s • wordDualCons G a l z := by
  -- The cons equation defines the target action to be the tensor's outer right action.
  rfl

/-- Pairing through the cons identification evaluates the appended dual letter first. -/
@[simp] theorem pairing_wordDualCons (a : ℕ) (l : List ℕ)
    (z : BalancedTensorProduct k S₀ (wordDual G l).space (BimoduleRightDual S₀ P[a])) :
    (wordDual G (a :: l)).pairing (wordDualCons G a l z) =
      (appendDual G a (wordDual G l)).pairing z := by
  -- Both pairings are the same map by the cons equation for the primal word.
  rfl

/-- On pure words evaluate the first primal letter against the last dual letter. -/
@[simp↓] theorem pairing_wordDualCons_tmul_cons (a : ℕ) (l : List ℕ) (f : (wordDual G l).space)
    (φ : BimoduleRightDual S₀ P[a]) (v : P[a]) (t : (word G l).space) :
    (wordDual G (a :: l)).pairing (wordDualCons G a l (tmul k S₀ f φ)) (cons G v t) =
      (wordDual G l).pairing f (φ v • t) := by
  rw [pairing_wordDualCons]
  exact appendDual_pairing_tmul_cons G a (wordDual G l) f φ v t

/-- The empty dual word consists of a single functional on the terminal coefficient. -/
def diagonalDualZero : BimoduleRightDual S₀ (diagonalWord G 0) ≃ₗ[k] (diagonalDual G 0).space :=
  LinearEquiv.refl k _

/-- The empty word retains the right action on the dual of its coefficient. -/
@[simp] theorem diagonalDualZero_op_smul (s : S₀) (φ : BimoduleRightDual S₀ (diagonalWord G 0)) :
    diagonalDualZero G (op s • φ) = op s • diagonalDualZero G φ := by
  -- The empty model uses precisely the coefficient dual's action.
  rfl

/-- Pairing an empty dual word recovers its terminal functional. -/
@[simp↓] theorem pairing_diagonalDualZero (φ : BimoduleRightDual S₀ (diagonalWord G 0)) :
    (diagonalDual G 0).pairing (diagonalDualZero G φ) = φ := by
  -- The empty model pairs by the identity on the terminal dual.
  exact LinearMap.id_apply φ

/-- Evaluate the terminal coefficient before simplification changes its module to the base. -/
@[simp↓] theorem pairing_diagonalDualZero_apply (φ : BimoduleRightDual S₀ (diagonalWord G 0))
    (x : diagonalWord G 0) :
    (diagonalDual G 0).pairing (diagonalDualZero G φ) x = φ x := by
  rw [pairing_diagonalDualZero]

/-- Attach the last dual letter, which corresponds to the first primal letter. -/
def diagonalDualSucc (p : ℕ) :
    BalancedTensorProduct k S₀ (diagonalDual G p).space (BimoduleRightDual S₀ V₁) ≃ₗ[k]
      (diagonalDual G (p + 1)).space :=
  wordDualCons G 0 (List.replicate p 0)

/-- The successor identification carries the right action on the final dual letter. -/
@[simp] theorem diagonalDualSucc_op_smul (p : ℕ) (s : S₀)
    (z : BalancedTensorProduct k S₀ (diagonalDual G p).space (BimoduleRightDual S₀ V₁)) :
    diagonalDualSucc G p (op s • z) = op s • diagonalDualSucc G p z :=
  wordDualCons_op_smul G 0 (List.replicate p 0) s z

/-- Under the successor identification evaluation is the appended pairing. -/
@[simp] theorem pairing_diagonalDualSucc (p : ℕ)
    (z : BalancedTensorProduct k S₀ (diagonalDual G p).space (BimoduleRightDual S₀ V₁)) :
    (diagonalDual G (p + 1)).pairing (diagonalDualSucc G p z) =
      (appendDual G 0 (diagonalDual G p)).pairing z := by
  exact pairing_wordDualCons G 0 (List.replicate p 0) z

/-- On pure words evaluate the first primal letter against the last dual letter. -/
@[simp↓] theorem pairing_diagonalDualSucc_tmul_cons (p : ℕ) (f : (diagonalDual G p).space)
    (φ : BimoduleRightDual S₀ V₁) (v : V₁) (t : diagonalWord G p) :
    (diagonalDual G (p + 1)).pairing (diagonalDualSucc G p (tmul k S₀ f φ)) (cons G v t) =
      (diagonalDual G p).pairing f (φ v • t) := by
  exact pairing_wordDualCons_tmul_cons G 0 (List.replicate p 0) f φ v t

/-- The coefficient from the previous pairing acts on the next primal letter.
The explicit word type selects the same left action as `pairing_diagonalDualSucc_tmul_cons`. -/
@[simp↓] theorem pairing_diagonalDualSucc_tmul_smul_cons (p : ℕ) (f : (diagonalDual G p).space)
    (φ : BimoduleRightDual S₀ V₁) (s : S₀) (v : V₁) (t : diagonalWord G p) :
    (diagonalDual G (p + 1)).pairing (diagonalDualSucc G p (tmul k S₀ f φ))
        (s • (show diagonalWord G (p + 1) from cons G v t)) =
      (diagonalDual G p).pairing f (φ (s • v) • t) := by
  rw [smul_cons, pairing_diagonalDualSucc_tmul_cons]

/-- Restrict a reversed word to the diagonal cycles. -/
def cyclePairing (n : ℕ) : (diagonalDual G (n + 2)).space →ₗ[k]
    (cycles G n →ₗ[S₀ᵐᵒᵖ] S₀) :=
  ((cycles G n).subtype.lcomp k S₀).comp (diagonalDual G (n + 2)).pairing

/-- On cycles the pairing evaluates the corresponding functional on the underlying word. -/
@[simp] theorem cyclePairing_apply (n : ℕ) (z : (diagonalDual G (n + 2)).space)
    (x : cycles G n) :
    cyclePairing G n z x = (diagonalDual G (n + 2)).pairing z x.val := by
  rw [cyclePairing, LinearMap.comp_apply, LinearMap.lcomp_apply, Submodule.subtype_apply]

/-- A reversed word vanishes on diagonal cycles exactly when its pairing is a sum of
adjacent face functionals. -/
theorem cyclePairing_eq_zero_iff [Module.Injective S₀ᵐᵒᵖ S₀] (n : ℕ)
    (z : (diagonalDual G (n + 2)).space) :
    cyclePairing G n z = 0 ↔
      ∃ g : (i : Fin (n + 1)) → faceWord G n i →ₗ[S₀ᵐᵒᵖ] S₀,
        ∀ x, (diagonalDual G (n + 2)).pairing z x = ∑ i, g i (signedDiagonalFace G n i x) := by
  rw [← forall_mem_cycles_eq_zero_iff_exists_eq_sum]
  simp only [LinearMap.ext_iff, cyclePairing_apply, LinearMap.zero_apply, Subtype.forall]

/-- Appending the dual of a finite projective letter preserves a perfect pairing. -/
theorem appendDual_pairing_bijective (a : ℕ) {T : Strand k S₀}
    [Module.Finite S₀ᵐᵒᵖ P[a]] [Module.Projective S₀ᵐᵒᵖ P[a]] (M : DualModel G T)
    (h : Function.Bijective M.pairing) : Function.Bijective (appendDual G a M).pairing := by
  let e : BalancedTensorProduct k S₀ M.space (BimoduleRightDual S₀ P[a]) ≃ₗ[k]
      BalancedTensorProduct k S₀ (BimoduleRightDual S₀ T.space) (BimoduleRightDual S₀ P[a]) :=
    BalancedTensorProduct.congr (LinearEquiv.ofBijective M.pairing h)
      (LinearEquiv.refl k _) M.pairing_op_smul (fun _ _ => rfl)
  let q := BimoduleRightDual.tensorEquiv k S₀ P[a] T.space
  have he : (appendDual G a M).pairing = (e.trans q).toLinearMap := by
    refine LinearMap.ext fun z => ?_
    unfold appendDual e q
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
      BimoduleRightDual.tensorEquiv_apply]
    -- Reduce the actions on the forward maps of `ofBijective` and `refl` to match
    -- the equivariance proofs used by tensor congruence.
    erw [BalancedTensorProduct.congr_apply]
    rfl
  rw [he, LinearEquiv.coe_toLinearMap]
  exact (e.trans q).bijective

/-- Evaluation is a perfect pairing if each letter in the word is finite projective on the right. -/
theorem wordDual_pairing_bijective (l : List ℕ)
    (hfinite : ∀ a ∈ l, Module.Finite S₀ᵐᵒᵖ P[a])
    (hprojective : ∀ a ∈ l, Module.Projective S₀ᵐᵒᵖ P[a]) :
    Function.Bijective (wordDual G l).pairing := by
  induction l with
  | nil => exact Function.bijective_id
  | cons a l ih =>
    let : Module.Finite S₀ᵐᵒᵖ P[a] := hfinite a (List.mem_cons_self ..)
    let : Module.Projective S₀ᵐᵒᵖ P[a] := hprojective a (List.mem_cons_self ..)
    exact appendDual_pairing_bijective G a (wordDual G l)
      (ih (fun b hb => hfinite b (List.mem_cons_of_mem _ hb))
        (fun b hb => hprojective b (List.mem_cons_of_mem _ hb)))

/-- The reversed dual word identifies with the full right dual of its primal word. -/
def wordDualEquiv (l : List ℕ) (hfinite : ∀ a ∈ l, Module.Finite S₀ᵐᵒᵖ P[a])
    (hprojective : ∀ a ∈ l, Module.Projective S₀ᵐᵒᵖ P[a]) :
    (wordDual G l).space ≃ₗ[k] BimoduleRightDual S₀ (word G l).space :=
  LinearEquiv.ofBijective (wordDual G l).pairing
    (wordDual_pairing_bijective G l hfinite hprojective)

/-- The finite-projective equivalence for multiweight words is evaluation. -/
@[simp] theorem wordDualEquiv_apply (l : List ℕ) (hfinite : ∀ a ∈ l, Module.Finite S₀ᵐᵒᵖ P[a])
    (hprojective : ∀ a ∈ l, Module.Projective S₀ᵐᵒᵖ P[a]) (z : (wordDual G l).space) :
    wordDualEquiv G l hfinite hprojective z = (wordDual G l).pairing z := by
  rw [wordDualEquiv, LinearEquiv.ofBijective_apply]

section FiniteProjective

variable [Module.Finite (G.piece 0)ᵐᵒᵖ (G.piece 1)]
  [Module.Projective (G.piece 0)ᵐᵒᵖ (G.piece 1)]

/-- The reversed tensor words identify with the full right dual under finite projectivity
of the degree-one letter alone. -/
def diagonalDualEquiv (p : ℕ) :
    (diagonalDual G p).space ≃ₗ[k] BimoduleRightDual S₀ (diagonalWord G p) :=
  wordDualEquiv G (List.replicate p 0)
    (fun _ ha => (List.eq_of_mem_replicate ha).symm ▸ inferInstanceAs (Module.Finite S₀ᵐᵒᵖ V₁))
    (fun _ ha => (List.eq_of_mem_replicate ha).symm ▸ inferInstanceAs (Module.Projective S₀ᵐᵒᵖ V₁))

/-- The finite-projective comparison uses the same ordered evaluation. -/
@[simp] theorem diagonalDualEquiv_apply (p : ℕ) (z : (diagonalDual G p).space) :
    diagonalDualEquiv G p z = (diagonalDual G p).pairing z := by
  rw [diagonalDualEquiv, wordDualEquiv_apply]

/-- Every right functional on diagonal cycles is represented by a reversed balanced word. -/
theorem cyclePairing_surjective [Module.Injective S₀ᵐᵒᵖ S₀] (n : ℕ) :
    Function.Surjective (cyclePairing G n) := by
  intro f
  obtain ⟨g, hg⟩ := Module.Injective.extension_property S₀ᵐᵒᵖ S₀
    (cycles G n) (diagonalWord G (n + 2))
    (cycles G n).subtype (cycles G n).injective_subtype f
  obtain ⟨z, hz⟩ := (diagonalDualEquiv G (n + 2)).surjective g
  rw [diagonalDualEquiv_apply] at hz
  refine ⟨z, LinearMap.ext fun x => ?_⟩
  rw [cyclePairing_apply, hz, ← hg, LinearMap.comp_apply, Submodule.subtype_apply]

end FiniteProjective

end TauCeti.InternalGrading.RelativeBar
