/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Truncation.Projection
public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Truncation.Two.Kernel

/-!
# Projection onto one incoming arrow

Modulo the square of the arrow ideal, the kernel of a vertex augmentation is spanned
over the base ring by the incoming arrows. The kernel and every incoming arrow image
are concentrated in degree one. The general last-arrow projection therefore retains
just the coefficient of the selected arrow, including at a branching vertex.
-/

public noncomputable section

namespace TauCeti.PathAlgebra.Truncation.Two

open CategoryTheory GradedModuleCat MulOpposite

universe u v w
variable (k : Type w) [CommRing k] {Q : Type u} [Quiver.{v} Q] [Finite Q]
  {j l : Q} (b : j ⟶ l)

local notation "K" => kernelObj (rightVertexAugmentation k 2 l)
local notation "C" => Module.Basis.repr (arrowIdealQuotientBasis k Q 2)
local notation "arrowIndex₂" => arrowIndex (Nat.lt_succ_self 1)
local notation "q" => Limits.factorThruImage (arrowMap k 2 b)
local notation "ι" => Limits.image.ι (arrowMap k 2 b)
local notation "y" => GradedModuleCat.Hom.hom (q) (vertexGenerator k 2 j)

/-- The arrow image of a projective element is its source vertex coefficient times the arrow. -/
theorem unop_val_image_ι_factorThruImage_apply_eq_smul (x : rightProjective k 2 j) :
    ((ι).hom ((q).hom x)).val.unop =
      C x.val.unop (vertexIndex (Nat.zero_lt_succ 1) j) • arrowClass k 2 b := by
  rw [Truncation.unop_val_image_ι_factorThruImage_apply, arrowClass_mul]

/-- The image inclusion sends the image of the source projective generator to the arrow class. -/
theorem unop_val_image_ι_factorThruImage_vertexGenerator :
    ((ι).hom y).val.unop = arrowClass k 2 b := by
  simpa only [unop_val_vertexGenerator, repr_vertexClass k 2 (Nat.zero_lt_succ 1),
    Finsupp.single_eq_same, one_smul] using
    unop_val_image_ι_factorThruImage_apply_eq_smul k b (vertexGenerator k 2 j)

/-- In the augmentation kernel the incoming arrows span already over the base ring. -/
theorem unop_val_val_mem_span_arrowClass (x : K) :
    x.val.val.unop ∈ Submodule.span k (Set.range fun a : (i : Q) × (i ⟶ l) =>
      arrowClass k 2 a.2) := by
  let W := Submodule.span k (Set.range fun a : (i : Q) × (i ⟶ l) => arrowClass k 2 a.2)
  have he : ∀ z ∈ Ideal.span (Set.range fun a : (i : Q) × (i ⟶ l) =>
      op (arrowClass k 2 a.2)), ∀ r : algebra k Q 2, z.unop * r ∈ W := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨a, rfl⟩ := hz
      intro r
      rw [unop_op, arrowClass_mul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
    | zero => intro r; rw [unop_zero, zero_mul]; exact zero_mem _
    | add z t _ _ hz ht => intro r; rw [MulOpposite.unop_add, add_mul]; exact add_mem (hz r) (ht r)
    | smul c z _ hz =>
      intro r
      rw [smul_eq_mul, unop_mul, mul_assoc]
      exact hz _
  have hx := (rightVertexAugmentation_hom_apply_eq_zero_iff k 2 l x.val).mp
    (LinearMap.mem_ker.mp x.property)
  simpa only [mul_one] using he x.val.val hx 1

/-- Only the degree-one piece of the augmentation kernel can be nonzero. -/
theorem mem_kernelObj_rightVertexAugmentation_piece_one (x : K) :
    x ∈ (K).grading.piece 1 := by
  apply (InternalGrading.mem_ker_piece _ _).mpr
  apply (mem_ofIdeal_piece_iff (isHomogeneous_span_op_vertexClass k 2 l)).mpr
  rw [← op_unop x.val.val, InternalGrading.op_mem_opposite_piece_iff]
  refine Submodule.span_le.2 ?_ (unop_val_val_mem_span_arrowClass k x)
  rintro _ ⟨a, rfl⟩
  exact arrowClass_mem_piece_one k 2 a.2

/-- The vertex augmentation kernel is concentrated in degree one at cutoff two. -/
theorem kernelObj_rightVertexAugmentation_piece_eq_bot (l : Q) (p : ℤ) (hp : p ≠ 1) :
    (kernelObj (rightVertexAugmentation k 2 l)).grading.piece p = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  rw [← DirectSum.decompose_of_mem_same (kernelObj (rightVertexAugmentation k 2 l)).grading.piece
    hx, DirectSum.decompose_of_mem_ne _ (mem_kernelObj_rightVertexAugmentation_piece_one k x)
      (Ne.symm hp)]

/-- Each arrow image lies in the degree-one augmentation kernel. -/
theorem image_arrowMap_piece_eq_bot (p : ℤ) (hp : p ≠ 1) :
    (Limits.image (arrowMap k 2 b)).grading.piece p = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  have hz : (arrowImageι k 2 b).hom x = 0 := by
    have h := GradedModuleCat.map_mem (arrowImageι k 2 b) hx
    rwa [kernelObj_rightVertexAugmentation_piece_eq_bot k l p hp, Submodule.mem_bot] at h
  have h := LinearMap.congr_fun (congrArg Hom.hom (arrowImageι_comp_arrowImageπ k 2 b)) x
  simpa only [GradedModuleCat.hom_comp, LinearMap.comp_apply, hz, map_zero,
    GradedModuleCat.hom_id, LinearMap.id_apply] using h.symm

/-- At cutoff two the projection retains just the coordinate of the chosen arrow. -/
theorem arrowImageπ_hom_apply (x : K) :
    (arrowImageπ k 2 b).hom x = C x.val.val.unop (arrowIndex₂ b) • y := by
  have he : C ((ι).hom ((arrowImageπ k 2 b).hom x)).val.unop (arrowIndex₂ b) =
      C x.val.val.unop (arrowIndex₂ b) :=
    repr_image_ι_arrowImageπ_apply_cons k 2 b x .nil (Nat.lt_succ_self 1)
  obtain ⟨z, hz⟩ := (epi_iff_surjective q).mp inferInstance ((arrowImageπ k 2 b).hom x)
  rw [← hz, unop_val_image_ι_factorThruImage_apply_eq_smul, map_smul, smul_apply,
    repr_arrowClass k 2 (Nat.lt_succ_self 1), Finsupp.single_eq_same, smul_eq_mul, mul_one] at he
  rw [← hz, ← he]
  apply (mono_iff_injective ι).mp inferInstance
  apply Subtype.ext
  apply unop_injective
  rw [unop_val_image_ι_factorThruImage_apply_eq_smul, LinearMap.map_smul_of_tower,
    Submodule.coe_smul_of_tower, MulOpposite.unop_smul,
    unop_val_image_ι_factorThruImage_vertexGenerator]

end TauCeti.PathAlgebra.Truncation.Two
