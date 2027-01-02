/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.GradedAlgebra.Koszul.Yoneda.LastLetter
import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import TauCeti.LinearAlgebra.FreeModule.RegularRightModule
import TauCeti.LinearAlgebra.TensorProduct.Balanced.Generators
import TauCeti.RingTheory.GradedAlgebra.Koszul.Yoneda.RightDual

/-!
# Finite generation in the right Koszul tower

Suppose the degree-zero ring of a right Koszul algebra is semisimple and the degree-one
piece is finitely generated as a right module over it. Then the generating component
at every stage of the right Koszul tower is finitely generated over the degree-zero ring.

The augmentation head is the regular right module over that ring. Splitting off the last
letter embeds each successive generating component in the balanced tensor product of
the preceding component and the degree-one piece.

Adapted from the unpublished KoszulStrandFinite by The Tau Ceti contributors.
-/

public section

namespace TauCeti.InternalGrading.RightInduced

open scoped DegreeZeroRight

universe u v

attribute [local instance] degreeZeroModule degreeZeroActionsComm
attribute [local instance 100] BalancedTensorProduct.rightModule
  BalancedTensorProduct.rightIsScalarTower

variable {k : Type v} {A : Type u} [CommRing k] [Ring A] [Algebra k A]
    (G : InternalGrading k A ℤ) [SetLike.GradedMonoid G.piece] (h : G.IsRightKoszul)
    [IsSemisimpleRing (G.piece 0)] [Module.Finite (G.piece 0)ᵐᵒᵖ (G.piece 1)]

local notation "S₀" => G.piece 0
local notation "K" => tower G h

/-- If the degree-one piece is finite as a right module over the semisimple degree-zero
ring, the generating component of each canonical right Koszul syzygy is finite over it. -/
theorem finite_generators (n : ℕ) : Module.Finite S₀ᵐᵒᵖ ((K n).generators G) := by
  induction n with
  | zero =>
    -- Stage zero is the augmentation module. Shifting leaves its right action unchanged.
    let e : S₀ ≃ₗ[S₀ᵐᵒᵖ] (K 0).obj :=
      (G.rightHeadCoordinate h.piece_eq_bot_of_neg).toAddEquiv.toLinearEquiv
        (fun s a => G.rightHeadCoordinate_mul h.piece_eq_bot_of_neg a s.unop)
    let := Module.Finite.equiv e
    exact Module.Finite.of_injective ((K 0).generators G).subtype Subtype.val_injective
  | succ n ih =>
    let := BalancedTensorProduct.finite_right (k := k) (S := S₀) (T := S₀ᵐᵒᵖ)
      (W := (K n).generators G) (N := G.piece 1)
    exact Module.Finite.of_injective (lastLetter G h n) (lastLetter_injective G h n)

end TauCeti.InternalGrading.RightInduced
