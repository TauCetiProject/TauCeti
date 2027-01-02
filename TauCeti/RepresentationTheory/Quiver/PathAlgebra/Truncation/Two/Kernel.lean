/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Truncation.Head
public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Truncation.Two.Coordinates

/-!
# Kernels of arrow maps in the square-zero quotient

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
local notation "idx" => vertexIndex (Nat.zero_lt_succ 1)

-- Once the stationary coefficient vanishes, only arrows into j survive the projection.
private theorem op_vertexClass_mul_mem_span (j : Q) (z : algebra k Q 2)
    (hz : (B).repr z (idx j) = 0) :
    op (vertexClass k 2 j * z) ∈
      Ideal.span (Set.range fun a : (i : Q) × (i ⟶ j) => op (arrowClass k 2 a.2)) := by
  have hm : z ∈ Submodule.span k (B '' {p | p ≠ idx j}) := by
    rw [Module.Basis.mem_span_image]
    intro p hp he
    exact Finsupp.mem_support_iff.mp hp (he.symm ▸ hz)
  clear hz
  induction hm using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨p, hp, rfl⟩ := hy
    obtain ⟨p, rfl⟩ := shortPathTwoEquiv.surjective p
    rcases p with i | ⟨s, t, a⟩
    · have he : shortPathTwoEquiv (.inl i) = idx i :=
        (vertexIndex_eq_shortPathTwoEquiv i).symm
      have hji : j ≠ i := fun h => hp (he.trans (congrArg (fun r : Q => idx r) h.symm))
      rw [he, arrowIdealQuotientBasis_vertexIndex, vertexClass_mul_vertexClass_of_ne k 2 hji,
        op_zero]
      exact zero_mem _
    · have he : shortPathTwoEquiv (.inr ⟨s, t, a⟩) = arrowIndex (Nat.lt_succ_self 1) a :=
        (arrowIndex_eq_shortPathTwoEquiv a).symm
      rw [he, arrowIdealQuotientBasis_arrowIndex]
      by_cases hj : j = t
      · subst t
        rw [vertexClass_mul_arrowClass]
        exact Ideal.subset_span ⟨⟨s, a⟩, rfl⟩
      · rw [vertexClass_mul_arrowClass_of_ne k 2 a hj, op_zero]
        exact zero_mem _
  | zero => rw [mul_zero, op_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [mul_add, MulOpposite.op_add]; exact add_mem hx hy
  | smul c x _ hx =>
    rw [mul_smul_comm, op_smul]
    exact Submodule.smul_of_tower_mem _ c hx

/-- An outgoing arrow kills exactly the kernel of the vertex augmentation at its source. -/
theorem arrowMap_hom_apply_eq_zero_iff {j l : Q} (b : j ⟶ l) (x : P j) :
    (arrowMap k 2 b).hom x = 0 ↔ (rightVertexAugmentationπ k 2 j).hom x = 0 := by
  rw [rightVertexAugmentationπ_hom_apply_eq_zero_iff]
  constructor
  · intro hx
    have hz := congrArg (fun y : P l => y.val.unop) hx
    dsimp only at hz
    rw [val_unop_arrowMap_hom_apply, Submodule.coe_zero, unop_zero, arrowClass_mul,
      smul_arrowClass_eq_zero_iff k 2 (Nat.lt_succ_self 1) b] at hz
    have h := op_vertexClass_mul_mem_span k j x.val.unop hz
    rwa [vertexClass_mul_val_unop, op_unop] at h
  · intro hx
    have hle : Ideal.span (Set.range fun a : (i : Q) × (i ⟶ j) => op (arrowClass k 2 a.2)) ≤
        LinearMap.ker (LinearMap.mulRight (algebra k Q 2)ᵐᵒᵖ (op (arrowClass k 2 b))) := by
      apply Ideal.span_le.mpr
      rintro _ ⟨⟨i, a⟩, rfl⟩
      -- The span criterion gives membership in the kernel as a set. Evaluate its generator.
      change op (arrowClass k 2 a) * op (arrowClass k 2 b) = 0
      rw [← op_mul, arrowClass_mul_arrowClass, op_zero]
    have h := hle hx
    rw [LinearMap.mem_ker, LinearMap.mulRight_apply] at h
    apply Subtype.ext
    apply unop_injective
    rw [val_unop_arrowMap_hom_apply, Submodule.coe_zero, unop_zero]
    simpa only [unop_mul, unop_op, unop_zero] using congrArg unop h

/-- If the middle vertex has a unique incoming arrow, its shifted image is the kernel
of every outgoing arrow map. -/
theorem exact_arrowMap_arrowMap {i j l : Q} (a : i ⟶ j) (b : j ⟶ l)
    [Subsingleton ((s : Q) × (s ⟶ j))] :
    Function.Exact ((shiftFunctor 1).map (arrowMap k 2 a)).hom (arrowMap k 2 b).hom := by
  rw [hom_shiftFunctor_map]
  intro x
  rw [arrowMap_hom_apply_eq_zero_iff]
  exact exact_arrowMap_rightVertexAugmentationπ k 2 a x

end TauCeti.PathAlgebra.Truncation.Two
