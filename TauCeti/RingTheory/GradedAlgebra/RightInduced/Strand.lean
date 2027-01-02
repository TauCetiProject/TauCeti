/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.GradedAlgebra.RightInduced.LastFace
public import TauCeti.RingTheory.GradedAlgebra.RightInduced.Word
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.RightDual

/-!
# Quadratic strands of right tensor words

Append copies of the degree-one piece of a graded algebra to a right module
over its degree-zero ring. After the first letter, each step intersects the
image of the previous strand tensored with a letter with the kernel of the
last multiplication. The right action on the final letter preserves both
conditions, so these strands have right-linear duals before any Koszulity
or semisimplicity assumption.

Adapted from the unpublished KoszulInducedWords and KoszulInducedStrands by
The Tau Ceti contributors. For the quadratic intersections see Beilinson,
Ginzburg and Soergel, *Koszul duality patterns in representation theory*, §2.6.
-/

public noncomputable section

namespace TauCeti.InternalGrading.RightInduced

open BalancedTensorProduct
open scoped DegreeZeroRight

universe u v
variable {k : Type v} {A : Type u} [CommRing k] [Ring A] [Algebra k A]
    (G : InternalGrading k A ℤ) [SetLike.GradedMonoid G.piece]

attribute [local instance] degreeZeroModule degreeZeroActionsComm
attribute [local instance 100] BalancedTensorProduct.rightModule
  BalancedTensorProduct.rightIsScalarTower BalancedTensorProduct.rightSMulCommClass

local notation "S₀" => G.piece 0
local notation "V" => G.piece 1

/-- Left-associated quadratic strands with an arbitrary initial coefficient.
For lengths at least two each new letter imposes its adjacent multiplication kernel. -/
def quadraticStrand (B : Coefficient k S₀) : (n : ℕ) → Submodule k (word G B n).space
  | 0 => ⊤
  | 1 => ⊤
  | n + 2 => Submodule.map₂ (BalancedTensorProduct.mk k S₀) (quadraticStrand B (n + 1)) ⊤ ⊓
      (lastFace G (word G B n).space).ker

@[simp] theorem quadraticStrand_zero (D : Coefficient k S₀) : quadraticStrand G D 0 = ⊤ := (rfl)

@[simp] theorem quadraticStrand_one (D : Coefficient k S₀) : quadraticStrand G D 1 = ⊤ := (rfl)

/-- Each new adjacent pair contributes one multiplication kernel. -/
theorem quadraticStrand_succ_succ (D : Coefficient k S₀) (n : ℕ) :
    quadraticStrand G D (n + 2) =
      Submodule.map₂ (BalancedTensorProduct.mk k S₀) (quadraticStrand G D (n + 1)) ⊤ ⊓
        (lastFace G (word G D n).space).ker := (rfl)

private abbrev quadraticStrandTensorLetter (D : Coefficient k S₀) (n : ℕ) :
    Submodule k (BalancedTensorProduct k S₀ (word G D (n + 1)).space V) :=
  Submodule.map₂ (BalancedTensorProduct.mk k S₀) (quadraticStrand G D (n + 1)) ⊤

private theorem mem_quadraticStrand_succ_succ (D : Coefficient k S₀) (n : ℕ)
    (x : (word G D (n + 2)).space) :
    x ∈ quadraticStrand G D (n + 2) ↔
      x ∈ quadraticStrandTensorLetter G D n ∧ lastFace G (word G D n).space x = 0 := by
  rw [quadraticStrand_succ_succ]
  -- Fix the tensor submodules explicitly because x belongs to the bundled word carrier.
  have hker := LinearMap.mem_ker (f := lastFace G (word G D n).space) (y := x)
  exact (Submodule.mem_inf (p := quadraticStrandTensorLetter G D n)
    (q := (lastFace G (word G D n).space).ker) (x := x)).trans
      (and_congr Iff.rfl hker)

/-- Acting on the final letter preserves every quadratic constraint. -/
theorem smul_mem_quadraticStrand (D : Coefficient k S₀) (n : ℕ) (s : S₀ᵐᵒᵖ)
    {x : (word G D n).space}
    (hx : x ∈ quadraticStrand G D n) : s • x ∈ quadraticStrand G D n := by
  rcases n with _ | _ | n
  · simp
  · simp
  · let P := quadraticStrandTensorLetter G D n
    rw [mem_quadraticStrand_succ_succ] at hx ⊢
    refine ⟨?_, ?_⟩
    · have hP : P ≤ P.comap (DistribSMul.toLinearMap k _ s) := by
        refine Submodule.map₂_le.2 fun w hw v _ => ?_
        rw [Submodule.mem_comap, DistribSMul.toLinearMap_apply, mk_apply, smul_tmul_right,
          ← mk_apply]
        exact Submodule.apply_mem_map₂ _ hw Submodule.mem_top
      exact hP hx.1
    · exact (lastFace_op_smul G (word G D n).space s x).trans
        ((congrArg (s • ·) hx.2).trans (smul_zero s))

/-- The quadratic strand with its ambient right degree-zero action. -/
def rightStrand (D : Coefficient k (G.piece 0)) (n : ℕ) :
    Submodule S₀ᵐᵒᵖ (word G D n).space where
  carrier := quadraticStrand G D n
  add_mem' := (quadraticStrand G D n).add_mem
  zero_mem' := (quadraticStrand G D n).zero_mem
  smul_mem' s x hx := smul_mem_quadraticStrand G D n s (x := x) hx

@[simp] theorem mem_rightStrand (D : Coefficient k (G.piece 0)) (n : ℕ)
    (x : (word G D n).space) :
    x ∈ rightStrand G D n ↔ x ∈ quadraticStrand G D n := Iff.rfl

/-- Changing only the initial coefficient preserves every adjacent multiplication kernel. -/
theorem wordMap_mem_rightStrand {B D : Coefficient k S₀} (a : B.space →ₗ[S₀ᵐᵒᵖ] D.space)
    (n : ℕ) {x : (word G B n).space} (hx : x ∈ rightStrand G B n) :
    wordMap G a n x ∈ rightStrand G D n := by
  induction n with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp
    | succ n =>
      let P (C : Coefficient k S₀) := quadraticStrandTensorLetter G C n
      rw [mem_rightStrand, mem_quadraticStrand_succ_succ] at hx ⊢
      rw [wordMap_succ]
      refine ⟨?_, ?_⟩
      · have hP : P B ≤ (P D).comap (rTensor k V (wordMap G a (n + 1))) := by
          refine Submodule.map₂_le.2 fun w hw v _ => ?_
          rw [Submodule.mem_comap, mk_apply, rTensor_tmul, ← mk_apply]
          have hmem := ih ((mem_rightStrand G B (n + 1) w).mpr hw)
          exact Submodule.apply_mem_map₂ _ ((mem_rightStrand G D _ _).mp hmem) Submodule.mem_top
        exact hP hx.1
      · rw [wordMap_succ_eq]
        exact (lastFace_natural G (wordMap G a n) x).trans
          ((congrArg (rTensor k (G.piece 2) (wordMap G a n)) hx.2).trans (map_zero _))

/-- Right-linear functionals on the strand with values in the degree-zero ring. -/
abbrev strandDual (D : Coefficient k (G.piece 0)) (n : ℕ) :=
  BimoduleRightDual S₀ (rightStrand G D n)

end TauCeti.InternalGrading.RightInduced
