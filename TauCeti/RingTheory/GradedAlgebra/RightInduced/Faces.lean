/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.AuslanderReiten.Defect.Basic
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
is the full quadratic strand when the degree-zero ring is semisimple. Under this hypothesis,
`wordDualQuotientEquivStrandDual` identifies the right dual of the strand with full-word
functionals modulo pullbacks along the face map.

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

/-- The coefficient module `B ⊗_{A₀} A₂` obtained by appending the degree-two piece.
Multiplying the last two letters of `(B ⊗ A₁) ⊗ A₁` lands in this module. -/
abbrev snocPieceTwo (B : Coefficient k S₀) : Coefficient k S₀ where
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
    (snocLetter G (snocLetter G B)).space →ₗ[S₀ᵐᵒᵖ] (snocPieceTwo G B).space where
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
  | n + 1 => Coefficient.prod (snocLetter G (faceTarget B n)) (snocPieceTwo G (word G B n))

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

/-- Full-word functionals modulo the image of the dual faces, the covariant defect of
`faces` at the regular right module. -/
abbrev wordDualQuotient (B : Coefficient k S₀) (n : ℕ) :=
  LinearMap.covariantDefect k (faces G B n) S₀

private theorem mem_ker_faces_succ (B : Coefficient k S₀) (n : ℕ)
    (x : (word G B (n + 2)).space) :
    x ∈ ((faces G B (n + 1)).restrictScalars k).ker ↔
      rTensorRight k V S₀ᵐᵒᵖ (faces G B n) x = 0 ∧ lastFace G (word G B n).space x = 0 := by
  rw [LinearMap.mem_ker, LinearMap.restrictScalars_apply, faces_succ]
  -- The successor target has the product carrier of `Coefficient.prod`.
  -- Expose its two coordinates and the componentwise zero.
  change (rTensorRight k V S₀ᵐᵒᵖ (faces G B n) x, lastFaceRight G (word G B n) x) =
    (0, 0) ↔ _
  -- The argument of the last face is the recursive word with two `snocLetter`s exposed.
  erw [lastFaceRight_apply, Prod.mk.injEq]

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
    -- The strand uses the module on the recursive word, while `ker_snoc` uses the
    -- balanced tensor module on the same word with its last letter exposed.
    erw [← ker_snoc G (B := word G B (n + 1))
      (D := faceTarget G B n) (faces G B n)]
    ext x
    -- Membership in the intersection of the two kernels is definitionally the pair
    -- of zero equations. Restricting scalars leaves the value of the first map unchanged.
    exact mem_ker_faces_succ G B n x

/-- The kernel over the opposite base identifies with the right strand itself. -/
theorem ker_faces_eq_rightStrand (B : Coefficient k S₀) (n : ℕ) :
    (faces G B n).ker = rightStrand G B (n + 1) := by
  ext x
  rw [mem_rightStrand, ← ker_faces, LinearMap.ker_restrictScalars, Submodule.restrictScalars_mem]

/-- Restriction to a quadratic strand presents its right dual as a cokernel. -/
def wordDualQuotientEquivStrandDual (B : Coefficient k S₀) (n : ℕ) :
    wordDualQuotient G B n ≃ₗ[k] strandDual G B (n + 1) := by
  letI := Module.injective_of_isSemisimpleRing S₀ᵐᵒᵖ S₀
  exact (LinearMap.cokernelEquivDualKer (S := k) (I := S₀) (faces G B n)).trans
    (LinearEquiv.congrLeft S₀ k (LinearEquiv.ofEq _ _ (ker_faces_eq_rightStrand G B n)))

/-- The quotient comparison evaluates a representative on the underlying word. -/
@[simp] theorem wordDualQuotientEquivStrandDual_mk_apply (B : Coefficient k S₀) (n : ℕ)
    (f : (word G B (n + 1)).space →ₗ[S₀ᵐᵒᵖ] S₀) (x : rightStrand G B (n + 1)) :
    wordDualQuotientEquivStrandDual G B n (Submodule.Quotient.mk f) x = f x.val := by
  simp [wordDualQuotientEquivStrandDual]

end TauCeti.InternalGrading.RightInduced
