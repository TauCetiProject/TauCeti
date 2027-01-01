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
letter, in that order. This evaluation works for arbitrary letters. It is an equivalence
when the degree-one right module is finite projective. If the regular right module is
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
  right_eq : ∀ (s : S₀) z, pairing (op s • z) = op s • pairing z

attribute [instance] DualModel.rightModule

/-- Append the dual of one letter to the right of the reversed suffix. -/
abbrev appendDual {T : Strand k S₀} (M : DualModel G T) : DualModel G (prepend G 0 T) := by
  let idV : Module.End k (BimoduleRightDual S₀ V₁) := LinearMap.id
  let e : BalancedTensorProduct k S₀ M.space (BimoduleRightDual S₀ V₁) →ₗ[k]
      BalancedTensorProduct k S₀ (BimoduleRightDual S₀ T.space) (BimoduleRightDual S₀ V₁) :=
    BalancedTensorProduct.map M.pairing idV M.right_eq (fun _ _ => rfl)
  let q := BimoduleRightDual.tensorMap k S₀ V₁ T.space
  have he := BalancedTensorProduct.map_smul_right (k := k) (A := S₀) (M := M.space)
    (M' := BimoduleRightDual S₀ T.space)
    (N := BimoduleRightDual S₀ V₁) (N' := BimoduleRightDual S₀ V₁) S₀ᵐᵒᵖ
    M.pairing idV M.right_eq (fun _ _ => rfl) (fun _ _ => rfl)
  exact {
    space := ModuleCat.of k (BalancedTensorProduct k S₀ M.space (BimoduleRightDual S₀ V₁))
    rightModule := BalancedTensorProduct.rightModule S₀ᵐᵒᵖ
    pairing := q.comp e
    right_eq := fun s z => (congrArg q (he (op s) z)).trans
      (BimoduleRightDual.tensorMap_op_smul k S₀ V₁ T.space s (e z)) }

/-- The appended dual letter is evaluated on the first primal letter. Its coefficient
acts on the remaining primal word before the suffix functional is evaluated. -/
@[simp↓] theorem appendDual_tmul {T : Strand k S₀} (M : DualModel G T) (f : M.space)
    (φ : BimoduleRightDual S₀ V₁) (v : V₁) (t : T.space) :
    (appendDual G M).pairing (tmul k S₀ f φ) (cons G v t) = M.pairing f (φ v • t) := by
  unfold appendDual cons
  rw [LinearMap.comp_apply, map_tmul, LinearMap.id_apply, BimoduleRightDual.tensorMap_tmul_tmul]

/-- Left-associated reversed tensor powers, based at the right dual of the terminal
regular coefficient. -/
def diagonalDual : (p : ℕ) → DualModel G (word G (List.replicate p 0))
  | 0 => { space := ModuleCat.of k (BimoduleRightDual S₀ (word G []).space)
           rightModule := BimoduleRightDual.rightModule S₀ (word G []).space
           pairing := LinearMap.id
           right_eq := fun _ _ => rfl }
  -- Both list replication and the primal word reduce on successors, avoiding a cast.
  | p + 1 => appendDual G (diagonalDual p)

/-- The empty dual word consists of a single functional on the terminal coefficient. -/
def diagonalDualZero : BimoduleRightDual S₀ (diagonalWord G 0) ≃ₗ[k] (diagonalDual G 0).space :=
  LinearEquiv.refl k _

/-- Pairing an empty dual word recovers its terminal functional. -/
@[simp↓] theorem diagonalDualZero_pairing (φ : BimoduleRightDual S₀ (diagonalWord G 0)) :
    (diagonalDual G 0).pairing (diagonalDualZero G φ) = φ := by
  -- The empty model pairs by the identity on the terminal dual.
  exact LinearMap.id_apply φ

/-- Evaluate the terminal coefficient before simplification changes its module to the base. -/
@[simp↓] theorem diagonalDualZero_pairing_apply (φ : BimoduleRightDual S₀ (diagonalWord G 0))
    (x : diagonalWord G 0) :
    (diagonalDual G 0).pairing (diagonalDualZero G φ) x = φ x := by
  rw [diagonalDualZero_pairing]

/-- Attach the last dual letter, which corresponds to the first primal letter. -/
def diagonalDualSucc (p : ℕ) :
    BalancedTensorProduct k S₀ (diagonalDual G p).space (BimoduleRightDual S₀ V₁) ≃ₗ[k]
      (diagonalDual G (p + 1)).space :=
  LinearEquiv.refl k _

/-- Under the successor identification evaluation is the appended pairing. -/
@[simp] theorem diagonalDualSucc_pairing (p : ℕ)
    (z : BalancedTensorProduct k S₀ (diagonalDual G p).space (BimoduleRightDual S₀ V₁)) :
    (diagonalDual G (p + 1)).pairing (diagonalDualSucc G p z) =
      (appendDual G (diagonalDual G p)).pairing z := by
  -- Both identifications use the successor equation for the primal word.
  unfold diagonalDualSucc
  rfl

/-- On pure words evaluate the first primal letter against the last dual letter. -/
@[simp↓] theorem diagonalDualSucc_tmul (p : ℕ) (f : (diagonalDual G p).space)
    (φ : BimoduleRightDual S₀ V₁) (v : V₁) (t : diagonalWord G p) :
    (diagonalDual G (p + 1)).pairing (diagonalDualSucc G p (tmul k S₀ f φ)) (cons G v t) =
      (diagonalDual G p).pairing f (φ v • t) := by
  rw [diagonalDualSucc_pairing]
  exact appendDual_tmul G (diagonalDual G p) f φ v t

/-- The coefficient from the previous pairing acts on the next primal letter.
The explicit word type selects the same left action as `diagonalDualSucc_tmul`. -/
@[simp↓] theorem diagonalDualSucc_smul_cons (p : ℕ) (f : (diagonalDual G p).space)
    (φ : BimoduleRightDual S₀ V₁) (s : S₀) (v : V₁) (t : diagonalWord G p) :
    (diagonalDual G (p + 1)).pairing (diagonalDualSucc G p (tmul k S₀ f φ))
        (s • (show diagonalWord G (p + 1) from cons G v t)) =
      (diagonalDual G p).pairing f (φ (s • v) • t) := by
  rw [smul_cons, diagonalDualSucc_tmul]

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
        ∀ x, (diagonalDual G (n + 2)).pairing z x = ∑ i, g i (signedAdjacent G n i x) := by
  rw [← vanishes_on_cycles_iff_sum_faces]
  simp only [LinearMap.ext_iff, cyclePairing_apply, LinearMap.zero_apply, Subtype.forall]

section FiniteProjective

variable [Module.Finite (G.piece 0)ᵐᵒᵖ (G.piece 1)]
  [Module.Projective (G.piece 0)ᵐᵒᵖ (G.piece 1)]

/-- Appending the dual of a finite projective letter preserves a perfect pairing. -/
theorem appendDual_pairing_bijective {T : Strand k S₀} (M : DualModel G T)
    (h : Function.Bijective M.pairing) : Function.Bijective (appendDual G M).pairing := by
  let e : BalancedTensorProduct k S₀ M.space (BimoduleRightDual S₀ V₁) ≃ₗ[k]
      BalancedTensorProduct k S₀ (BimoduleRightDual S₀ T.space) (BimoduleRightDual S₀ V₁) :=
    BalancedTensorProduct.congr (LinearEquiv.ofBijective M.pairing h)
      (LinearEquiv.refl k _) M.right_eq (fun _ _ => rfl)
  let q := BimoduleRightDual.tensorEquiv k S₀ V₁ T.space
  have he : (appendDual G M).pairing = (e.trans q).toLinearMap := by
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

/-- The reversed tensor words identify with the full right dual under finite projectivity
of the degree-one letter alone. -/
def diagonalDualEquiv (p : ℕ) :
    (diagonalDual G p).space ≃ₗ[k] BimoduleRightDual S₀ (diagonalWord G p) :=
  LinearEquiv.ofBijective (diagonalDual G p).pairing (by
    induction p with
    | zero =>
      rw [diagonalDual]
      exact Function.bijective_id
    | succ p ih =>
      rw [diagonalDual]
      exact appendDual_pairing_bijective G (diagonalDual G p) ih)

/-- The finite-projective comparison uses the same ordered evaluation. -/
@[simp] theorem diagonalDualEquiv_apply (p : ℕ) (z : (diagonalDual G p).space) :
    diagonalDualEquiv G p z = (diagonalDual G p).pairing z := by
  rw [diagonalDualEquiv, LinearEquiv.ofBijective_apply]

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
