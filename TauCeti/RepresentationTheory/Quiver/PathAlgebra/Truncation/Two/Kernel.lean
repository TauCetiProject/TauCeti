/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Truncation.Augmentation
public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Truncation.Two.Coordinates

/-!
# Kernels of arrow maps modulo the square of the arrow ideal

Multiplication by an outgoing arrow detects precisely the stationary path coefficient
in its source projective. Its kernel is therefore the kernel of the vertex augmentation,
regardless of how many arrows enter the source.
-/

public noncomputable section

namespace TauCeti.PathAlgebra.Truncation.Two

open CategoryTheory GradedModuleCat MulOpposite

universe u v w
variable (k : Type w) [CommRing k] {Q : Type u} [Quiver.{v} Q] [Finite Q]

local notation "B" => arrowIdealQuotientBasis k Q 2
local notation "P" => rightProjective k 2
local notation "vertexIndex₂" => vertexIndex (Nat.zero_lt_succ 1)

-- Once the stationary coefficient vanishes, only arrows into j survive the projection.
private theorem op_vertexClass_mul_mem_span (j : Q) (z : algebra k Q 2)
    (hz : (B).repr z (vertexIndex₂ j) = 0) :
    op (vertexClass k 2 j * z) ∈
      Ideal.span (Set.range fun a : (i : Q) × (i ⟶ j) => op (arrowClass k 2 a.2)) := by
  classical
  let basis := (B).map (opLinearEquiv k)
  let incoming : Set (ShortPath Q 2) :=
    Set.range fun a : (i : Q) × (i ⟶ j) => arrowIndex (Nat.lt_succ_self 1) a.2
  have hm : op (vertexClass k 2 j * z) ∈ Submodule.span k (basis '' incoming) := by
    rw [Module.Basis.mem_span_image]
    intro p hp
    have hne := Finsupp.mem_support_iff.mp hp
    dsimp only [basis] at hne
    rw [Module.Basis.map_repr, LinearEquiv.trans_apply, coe_opLinearEquiv_symm,
      unop_op, repr_vertexClass_mul] at hne
    by_cases ht : p.val.2.1 = j
    · rw [ite_eq_left ht] at hne
      obtain ⟨p, rfl⟩ := shortPathTwoEquiv.surjective p
      rcases p with i | ⟨s, t, a⟩
      · rw [coe_shortPathTwoEquiv_inl] at ht
        dsimp only at ht
        subst i
        rw [← vertexIndex_eq_shortPathTwoEquiv, hz] at hne
        exact (hne rfl).elim
      · rw [coe_shortPathTwoEquiv_inr] at ht
        dsimp only at ht
        subst t
        exact ⟨⟨s, a⟩, a.arrowIndex_eq_shortPathTwoEquiv⟩
    · exact (hne (ite_eq_right ht)).elim
  have hle : Submodule.span k (basis '' incoming) ≤
      (Ideal.span (Set.range fun a : (i : Q) × (i ⟶ j) =>
        op (arrowClass k 2 a.2))).restrictScalars k := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
    dsimp only [basis]
    rw [SetLike.mem_coe, Submodule.restrictScalars_mem, Module.Basis.map_apply,
      coe_opLinearEquiv, arrowIdealQuotientBasis_arrowIndex]
    exact Ideal.subset_span ⟨a, rfl⟩
  simpa only [Submodule.restrictScalars_mem] using hle hm

/-- An outgoing arrow kills exactly the kernel of the vertex augmentation at its source. -/
theorem arrowMap_hom_apply_eq_zero_iff {j l : Q} (b : j ⟶ l) (x : P j) :
    (arrowMap k 2 b).hom x = 0 ↔ (rightVertexAugmentation k 2 j).hom x = 0 := by
  rw [rightVertexAugmentation_hom_apply_eq_zero_iff]
  constructor
  · intro hx
    have hz := (Truncation.arrowMap_hom_apply_eq_zero_iff k 2 b x).mp hx (vertexIndex₂ j)
      (by simpa only [Quiver.Path.length_nil, zero_add] using (show 1 < 2 by decide))
    have h := op_vertexClass_mul_mem_span k j x.val.unop hz
    rwa [vertexClass_mul_unop_val, op_unop] at h
  · intro hx
    have hle : Ideal.span (Set.range fun a : (i : Q) × (i ⟶ j) => op (arrowClass k 2 a.2)) ≤
        LinearMap.ker (LinearMap.mulRight (algebra k Q 2)ᵐᵒᵖ (op (arrowClass k 2 b))) := by
      apply Ideal.span_le.mpr
      rintro _ ⟨⟨i, a⟩, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.mulRight_apply, ← op_mul,
        arrowClass_mul_arrowClass, op_zero]
    have h := hle hx
    rw [LinearMap.mem_ker, LinearMap.mulRight_apply] at h
    apply Subtype.ext
    apply unop_injective
    rw [unop_val_arrowMap_hom_apply, Submodule.coe_zero, unop_zero]
    simpa only [unop_mul, unop_op, unop_zero] using congrArg unop h

/-- If the middle vertex has a unique incoming arrow, its shifted image is the kernel
of every outgoing arrow map. -/
theorem exact_arrowMap_arrowMap {i j l : Q} (a : i ⟶ j) (b : j ⟶ l)
    [Subsingleton ((s : Q) × (s ⟶ j))] :
    Function.Exact ((shiftFunctor 1).map (arrowMap k 2 a)).hom (arrowMap k 2 b).hom := by
  rw [hom_shiftFunctor_map]
  intro x
  rw [arrowMap_hom_apply_eq_zero_iff]
  exact exact_arrowMap_rightVertexAugmentation k 2 a x

end TauCeti.PathAlgebra.Truncation.Two
