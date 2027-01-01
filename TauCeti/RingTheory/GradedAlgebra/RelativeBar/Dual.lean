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
# Reversed right duals of all diagonal relative bar words

The recursive comparison tensors the dual of the suffix with the dual of the first
letter, in that order. Only the degree-one right module must be finite projective.
Assume the regular right module is injective for the following assertion.
Restriction onto the diagonal cycles has kernel the sums of the face functionals.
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
  pairing : space ≃ₗ[k] BimoduleRightDual S₀ T.space
  /-- Equivariance in the domain action of the right dual. -/
  right_eq : ∀ (s : S₀) z, pairing (op s • z) = op s • pairing z

attribute [instance] DualModel.rightModule

variable [Module.Finite (G.piece 0)ᵐᵒᵖ (G.piece 1)]
  [Module.Projective (G.piece 0)ᵐᵒᵖ (G.piece 1)]

/-- Append the dual of one letter to the right of the reversed suffix. -/
abbrev appendDual {T : Strand k S₀} (M : DualModel G T) : DualModel G (prepend G 0 T) := by
  let E := LinearEquiv.refl k (BimoduleRightDual S₀ V₁)
  let e : BalancedTensorProduct k S₀ M.space (BimoduleRightDual S₀ V₁) ≃ₗ[k]
      BalancedTensorProduct k S₀ (BimoduleRightDual S₀ T.space) (BimoduleRightDual S₀ V₁) :=
    BalancedTensorProduct.congr M.pairing E M.right_eq (fun _ _ => rfl)
  let q := BimoduleRightDual.tensorEquiv k S₀ V₁ T.space
  exact {
    space := ModuleCat.of k (BalancedTensorProduct k S₀ M.space (BimoduleRightDual S₀ V₁))
    rightModule := BalancedTensorProduct.rightModule S₀ᵐᵒᵖ
    pairing := e.trans q
    right_eq := fun s z => (congrArg q (congr_smul_right S₀ᵐᵒᵖ M.pairing E M.right_eq
      (fun _ _ => rfl) (fun _ _ => rfl) (op s) z)).trans
        (BimoduleRightDual.tensorEquiv_op_smul k S₀ V₁ T.space s (e z)) }

/-- The appended dual letter is evaluated on the first primal letter; its coefficient
acts on the remaining primal word before the suffix functional is evaluated. -/
theorem appendDual_tmul {T : Strand k S₀} (M : DualModel G T) (f : M.space)
    (φ : BimoduleRightDual S₀ V₁) (v : V₁) (t : T.space) :
    (appendDual G M).pairing (tmul k S₀ f φ) (cons G v t) = M.pairing f (φ v • t) := by
  unfold appendDual
  simp only [LinearEquiv.trans_apply]
  let E := LinearEquiv.refl k (BimoduleRightDual S₀ V₁)
  have hE : ∀ (s : S₀) (φ : BimoduleRightDual S₀ V₁), E (s • φ) = s • E φ := fun _ _ => rfl
  have he : BalancedTensorProduct.congr M.pairing E M.right_eq hE (tmul k S₀ f φ) =
      tmul k S₀ (M.pairing f) (E φ) := BalancedTensorProduct.congr_tmul ..
  apply Eq.trans (congrArg (fun z => BimoduleRightDual.tensorEquiv k S₀ V₁ T.space z
    (tmul k S₀ v t)) he)
  exact (BimoduleRightDual.tensorEquiv_tmul_tmul k S₀ V₁ T.space (M.pairing f) φ v t)

/-- Left-associated reversed tensor powers, based at the right dual of the terminal
regular coefficient. -/
@[expose] def diagonalDual : (p : ℕ) → DualModel G (word G (List.replicate p 0))
  | 0 => { space := ModuleCat.of k (BimoduleRightDual S₀ (word G []).space)
           rightModule := BimoduleRightDual.rightModule S₀ (word G []).space
           pairing := LinearEquiv.refl k _
           right_eq := fun _ _ => rfl }
  | p + 1 => by
    rw [List.replicate_succ, word_cons]
    exact appendDual G (diagonalDual p)

/-- Restrict a reversed word to the diagonal cycles. -/
def cyclePairing (n : ℕ) : (diagonalDual G (n + 2)).space →ₗ[k]
    (cycles G n →ₗ[S₀ᵐᵒᵖ] S₀) :=
  ((cycles G n).subtype.lcomp k S₀).comp (diagonalDual G (n + 2)).pairing.toLinearMap

/-- On cycles the pairing evaluates the corresponding functional on the underlying word. -/
@[simp] theorem cyclePairing_apply (n : ℕ) (z : (diagonalDual G (n + 2)).space)
    (x : cycles G n) :
    cyclePairing G n z x = (diagonalDual G (n + 2)).pairing z x.val := (rfl)

/-- Every right functional on diagonal cycles is represented by a reversed balanced word. -/
theorem cyclePairing_surjective [Module.Injective S₀ᵐᵒᵖ S₀] (n : ℕ) :
    Function.Surjective (cyclePairing G n) := by
  intro f
  obtain ⟨g, hg⟩ := Module.Injective.extension_property S₀ᵐᵒᵖ S₀
    (cycles G n) (diagonalWord G (n + 2))
    (cycles G n).subtype (cycles G n).injective_subtype f
  obtain ⟨z, hz⟩ := (diagonalDual G (n + 2)).pairing.surjective g
  exact ⟨z, (congrArg (fun l => LinearMap.comp l (cycles G n).subtype) hz).trans hg⟩

/-- A reversed word vanishes on diagonal cycles exactly when its pairing is a sum of
adjacent face functionals. -/
theorem cyclePairing_eq_zero_iff [Module.Injective S₀ᵐᵒᵖ S₀] (n : ℕ)
    (z : (diagonalDual G (n + 2)).space) :
    cyclePairing G n z = 0 ↔
      ∃ g : (i : Fin (n + 1)) → faceWord G n i →ₗ[S₀ᵐᵒᵖ] S₀,
        ∀ x, (diagonalDual G (n + 2)).pairing z x = ∑ i, g i (signedAdjacent G n i x) := by
  rw [← vanishes_on_cycles_iff_sum_faces]
  exact ⟨fun he x hx => LinearMap.congr_fun he ⟨x, hx⟩,
    fun he => LinearMap.ext fun x => he x.val x.prop⟩

end TauCeti.InternalGrading.RelativeBar
