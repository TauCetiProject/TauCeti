/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SymmetricAlgebra.IntegerGrading
public import TauCeti.RingTheory.KoszulComplex.LinearResolution
public import TauCeti.RingTheory.GradedAlgebra.Koszul.Basic
public import TauCeti.LinearAlgebra.SymmetricAlgebra.RegularSequence
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis

/-!
# A linear resolution of the symmetric algebra's right augmentation

Given a finite basis of a module over a commutative ring, the Koszul complex on its linear
generators resolves the regular augmentation module of the symmetric algebra. We construct
the right resolution over the ordinary opposite algebra. In homological degree `n`, the
exterior basis has internal weight `n`, so the resolution witnesses right Koszulity.

The construction uses the right augmentation directly over the ordinary opposite algebra.
It applies over an arbitrary commutative coefficient ring.
-/

public noncomputable section

namespace TauCeti.SymmetricAlgebra

universe uk uV

variable {k : Type uk} {V : Type uV} [CommRing k] [AddCommMonoid V] [Module k V]
    {d : ℕ} (b : Module.Basis (Fin d) k V)

local notation "S" => _root_.SymmetricAlgebra k V
local notation "G" => internalGrading k V
local notation "vars" => MulOpposite.op ∘ _root_.SymmetricAlgebra.ι k V ∘ b

/-- The linear generators in the ordinary opposite form a weakly regular sequence, including
over the zero ring. -/
theorem opposite_basisVariables_isWeaklyRegular :
    RingTheory.Sequence.IsWeaklyRegular Sᵐᵒᵖ (List.ofFn vars) := by
  let e := RingEquiv.toOpposite S
  have h : List.ofFn vars = (List.ofFn (_root_.SymmetricAlgebra.ι k V ∘ b)).map e := by
    simp [e, List.map_ofFn, Function.comp_def]
  rw [h]
  exact (e.toAddEquiv.isWeaklyRegular_congr <| List.forall₂_map_right_iff.mpr <|
    List.forall₂_same.mpr fun _ _ _ ↦ map_mul e _ _).mp b.isWeaklyRegular_ofFn_symmetricAlgebra_ι

/-- The explicit graded Koszul resolution of the regular right augmentation module.
The body is exposed to identify its term carriers with the graded free terms; the differential
and augmentation are characterized by the coordinate lemmas below. -/
@[expose]
def rightResolution :
    GradedProjectiveResolution (G).opposite.piece (G).rightAugmentationModule.grading :=
  GradedKoszul.resolution (G).opposite.piece vars
    (fun i => (G).op_mem_opposite_piece_iff 1 _ |>.2 (ι_mem_integerPiece_one k V (b i)))
    (opposite_basisVariables_isWeaklyRegular b)
    (gradedPositiveMulIdeal_opposite_eq_span_op_ι b b.span_eq)

/-- The right resolution's differential is Koszul contraction in exterior coordinates. -/
theorem rightResolution_d_coordinates (n : ℕ) (z : (rightResolution b).X (n + 1)) :
    GradedKoszul.exteriorCoordinates (G).opposite.piece d n ((rightResolution b).d n z) =
      koszulDifferential (Fintype.linearCombination Sᵐᵒᵖ vars) n
        (GradedKoszul.exteriorCoordinates (G).opposite.piece d (n + 1) z) :=
  GradedKoszul.exteriorCoordinates_resolution_d _ _ _ _ _ n z

/-- The right resolution's augmentation is the regular quotient map in scalar coordinates. -/
theorem rightResolution_π_coordinates (z : (rightResolution b).X 0) :
    (rightResolution b).π z = gradedPositiveMulQuotientMkOne (G).opposite.piece
      (GradedKoszul.scalarCoordinates (G).opposite.piece d z) :=
  GradedKoszul.resolution_π_coordinates _ _ _ _ _ z

/-- The `n`th term of the right Koszul resolution is generated in internal degree `n`. -/
theorem rightResolution_isLinear : (rightResolution b).IsLinear :=
  GradedKoszul.resolution_isLinear _ _ _ _ _

/-- The exterior resolution vanishes in homological degrees above the size of the basis. -/
theorem rightResolution_X_subsingleton {n : ℕ} (hn : d < n) :
    Subsingleton ((rightResolution b).X n) := by
  have : Subsingleton (⋀[Sᵐᵒᵖ]^n (Fin d → Sᵐᵒᵖ)) :=
    exteriorPower.subsingleton_of_span_eq_top_of_card_lt (Pi.basisFun Sᵐᵒᵖ (Fin d))
      (Pi.basisFun Sᵐᵒᵖ (Fin d)).span_eq n (by simpa using hn)
  exact (GradedKoszul.exteriorCoordinates (G).opposite.piece d n).injective.subsingleton

/-- The symmetric algebra of a finite free module is right Koszul for its total-degree grading. -/
theorem isRightKoszul [Module.Free k V] [Module.Finite k V] : (G).IsRightKoszul := by
  classical
  -- Reindex the chosen finite basis directly, so the zero ring needs no rank-condition instance.
  let b := (Module.Free.chooseBasis k V).reindex
    (Fintype.equivFin (Module.Free.ChooseBasisIndex k V))
  exact (G).isRightKoszul_of_isLinear
    (fun _ hp => Graded.extendByZero_of_neg _ hp) (rightResolution_isLinear b)

end TauCeti.SymmetricAlgebra
