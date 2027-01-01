/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.GradedAlgebra.RightInduced.Strand
public import TauCeti.Algebra.Module.Injective.Hom
import Mathlib.RingTheory.SimpleModule.InjectiveProjective
import TauCeti.LinearAlgebra.LinearMap.PseudoInverse
import TauCeti.LinearAlgebra.TensorProduct.Balanced.Kernel
import Mathlib.RingTheory.SimpleModule.WedderburnArtin

/-!
# All adjacent equations on a tensor word

At each stage combine the previous obstruction tensored with a final letter and the
multiplication of the last two letters. The kernel of the resulting right-linear map
is the full quadratic strand when the degree-zero ring is semisimple.

Adapted from the unpublished KoszulStrandFaces and KoszulStrandQuotient
by The Tau Ceti contributors.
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

/-- Tensor with a homogeneous double letter as the last factor. -/
abbrev doubled (B : Coefficient k S₀) : Coefficient k S₀ where
  space := ModuleCat.of k (BalancedTensorProduct k S₀ B.space (G.piece 2))
  right := BalancedTensorProduct.rightModule S₀ᵐᵒᵖ
  tower := BalancedTensorProduct.rightIsScalarTower S₀ᵐᵒᵖ

/-- Product of coefficient modules, used to retain the separate face equations. -/
abbrev Coefficient.prod {R : Type u} [Ring R] [Algebra k R]
    (B D : Coefficient k R) : Coefficient k R where
  space := ModuleCat.of k (B.space × D.space)
  right := inferInstanceAs (Module Rᵐᵒᵖ (B.space × D.space))
  tower := inferInstanceAs (IsScalarTower k Rᵐᵒᵖ (B.space × D.space))

/-- The right-linear final multiplication on a tensor word with arbitrary prefix. -/
def lastFaceRight (B : Coefficient k S₀) :
    (snocLetter G (snocLetter G B)).space →ₗ[S₀ᵐᵒᵖ] (doubled G B).space where
  toFun := lastFace G B.space
  map_add' := map_add _
  map_smul' := lastFace_op_smul G B.space

/-- Forgetting the right action recovers the original last face. -/
@[simp] theorem lastFaceRight_apply (B : Coefficient k S₀)
    (z : (snocLetter G (snocLetter G B)).space) :
    lastFaceRight G B z = lastFace G B.space z := (rfl)

-- Clients use the product projections in the successor equation.
/-- Codomain recording all the earlier adjacent multiplications and the final one.
In length one the zero obstruction takes values in the coefficient module. -/
@[expose] def faceTarget (B : Coefficient k S₀) : ℕ → Coefficient k S₀
  | 0 => B
  | n + 1 => Coefficient.prod (snocLetter G (faceTarget B n)) (doubled G (word G B n))

/-- All adjacent equations on words of length `n + 1`, as a single right-linear map. -/
def faces (B : Coefficient k S₀) : (n : ℕ) →
    (word G B (n + 1)).space →ₗ[S₀ᵐᵒᵖ] (faceTarget G B n).space
  | 0 => 0
  | n + 1 => (rTensorRight k V S₀ᵐᵒᵖ (faces B n)).prod (lastFaceRight G (word G B n))

/-- A single letter has no adjacent equation. -/
@[simp] theorem faces_zero (B : Coefficient k S₀) : faces G B 0 = 0 := by
  rw [faces]

/-- Appending one letter tensors the old equations and adds the last multiplication. -/
theorem faces_succ (B : Coefficient k S₀) (n : ℕ) :
    faces G B (n + 1) =
      (rTensorRight k V S₀ᵐᵒᵖ (faces G B n)).prod (lastFaceRight G (word G B n)) := by
  rw [faces]

/-- Quotient of the right dual of a coefficient by the image of precomposition. -/
abbrev Coefficient.dualQuotient {R : Type u} [Ring R] [Algebra k R]
    (B D : Coefficient k R) (a : B.space →ₗ[Rᵐᵒᵖ] D.space) :=
  (B.space →ₗ[Rᵐᵒᵖ] R) ⧸ (a.lcomp k R).range

/-- Full-word functionals modulo the image of the dual faces. -/
abbrev wordQuotient (B : Coefficient k S₀) (n : ℕ) :=
  Coefficient.dualQuotient (word G B (n + 1)) (faceTarget G B n) (faces G B n)

variable [IsSemisimpleRing (G.piece 0)]

private theorem ker_snoc {B D : Coefficient k S₀} (a : B.space →ₗ[S₀ᵐᵒᵖ] D.space) :
    ((rTensorRight k V S₀ᵐᵒᵖ a).restrictScalars k).ker =
      Submodule.map₂ (BalancedTensorProduct.mk k S₀) (a.restrictScalars k).ker ⊤ := by
  obtain ⟨g, hg⟩ := a.exists_comp_comp_eq_self
  rw [← ker_rTensor_of_comp_comp_eq_self k V a g hg]
  ext x
  simp only [LinearMap.mem_ker, LinearMap.restrictScalars_apply, rTensorRight_apply]

/-- All adjacent equations cut out precisely the recursively defined quadratic strand. -/
theorem ker_faces (B : Coefficient k S₀) : ∀ n,
    ((faces G B n).restrictScalars k).ker = quadraticStrand G B (n + 1)
  | 0 => by rw [faces_zero, quadraticStrand_one]; simp
  | n + 1 => by
    rw [quadraticStrand_succ_succ, ← ker_faces B n]
    erw [← ker_snoc G (B := word G B (n + 1))
      (D := faceTarget G B n) (faces G B n)]
    rw [faces_succ]
    ext x
    exact Prod.ext_iff

/-- The kernel over the opposite base identifies with the right strand itself. -/
theorem ker_faces_eq_rightStrand (B : Coefficient k S₀) (n : ℕ) :
    (faces G B n).ker = rightStrand G B (n + 1) := by
  ext x
  rw [mem_rightStrand, ← ker_faces, LinearMap.ker_restrictScalars, Submodule.restrictScalars_mem]

/-- Restriction to a quadratic strand presents its right dual as a cokernel. -/
def wordQuotientEquivStrandDual (B : Coefficient k S₀) (n : ℕ) :
    wordQuotient G B n ≃ₗ[k] strandDual G B (n + 1) := by
  letI := Module.injective_of_isSemisimpleRing S₀ᵐᵒᵖ S₀
  exact (LinearMap.cokernelEquivDualKer (S := k) (I := S₀) (faces G B n)).trans
    (LinearEquiv.congrLeft S₀ k (LinearEquiv.ofEq _ _ (ker_faces_eq_rightStrand G B n)))

/-- The quotient comparison evaluates a representative on the underlying word. -/
@[simp] theorem wordQuotientEquivStrandDual_mk_apply (B : Coefficient k S₀) (n : ℕ)
    (f : (word G B (n + 1)).space →ₗ[S₀ᵐᵒᵖ] S₀) (x : rightStrand G B (n + 1)) :
    wordQuotientEquivStrandDual G B n (Submodule.Quotient.mk f) x = f x.val := by
  simp [wordQuotientEquivStrandDual]

end TauCeti.InternalGrading.RightInduced
