/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.GradedAlgebra.RightInduced.LastFace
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

/-- A right coefficient module for iterated balanced tensoring over degree zero. -/
structure Coefficient (k : Type v) (S : Type u) [CommRing k] [Ring S] [Algebra k S] where
  /-- Ground module. -/
  space : ModuleCat.{u} k
  /-- Right scalar action. -/
  [right : Module Sᵐᵒᵖ space]
  /-- Ground scalars restrict along the base. -/
  [tower : IsScalarTower k Sᵐᵒᵖ space]

attribute [instance] Coefficient.right Coefficient.tower

/-- Append a single letter on the right. -/
abbrev snocLetter (B : Coefficient k S₀) : Coefficient k S₀ where
  space := ModuleCat.of k (BalancedTensorProduct k S₀ B.space V)
  right := BalancedTensorProduct.rightModule S₀ᵐᵒᵖ
  tower := BalancedTensorProduct.rightIsScalarTower S₀ᵐᵒᵖ

-- The successor must reduce in types to a balanced tensor product for the face maps.
/-- An ordinary tensor word, with a coefficient at the left endpoint. -/
@[expose] def word (B : Coefficient k S₀) : ℕ → Coefficient k S₀
  | 0 => B
  | n + 1 => snocLetter G (word B n)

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

/-- Acting on the final letter preserves every quadratic constraint. -/
theorem smul_mem_quadraticStrand (D : Coefficient k S₀) (n : ℕ) (s : S₀ᵐᵒᵖ)
    {x : (word G D n).space}
    (hx : x ∈ quadraticStrand G D n) : s • x ∈ quadraticStrand G D n := by
  rcases n with _ | _ | n
  · simp
  · simp
  · let P : Submodule k (BalancedTensorProduct k S₀ (word G D (n + 1)).space V) :=
      Submodule.map₂ (BalancedTensorProduct.mk k S₀) (quadraticStrand G D (n + 1)) ⊤
    rw [quadraticStrand_succ_succ] at hx ⊢
    -- Expose both conditions on the balanced tensor. Rewriting membership alone cannot
    -- identify the module instances on the recursive word and its tensor presentation.
    change x ∈ P ∧ lastFace G (word G D n).space x = 0 at hx
    change s • x ∈ P ∧ lastFace G (word G D n).space (s • x) = 0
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

/-- Right-linear functionals on the strand with values in the degree-zero ring. -/
abbrev strandDual (D : Coefficient k (G.piece 0)) (n : ℕ) :=
  BimoduleRightDual S₀ (rightStrand G D n)

end TauCeti.InternalGrading.RightInduced
