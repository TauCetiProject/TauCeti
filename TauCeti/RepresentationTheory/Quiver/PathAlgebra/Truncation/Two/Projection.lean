/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Truncation.Two.Kernel

/-!
# Projection onto one incoming arrow

Modulo the square of the arrow ideal, the kernel of a vertex augmentation is spanned
over the base ring by the incoming arrows. Its right action on each arrow depends
only on the stationary coefficient at that arrow's source. Thus projection onto
any chosen arrow is a graded module map, including at a branching vertex.
-/

public noncomputable section

namespace TauCeti.PathAlgebra.Truncation.Two

open CategoryTheory GradedModuleCat MulOpposite

universe u v w
variable (k : Type w) [CommRing k] {Q : Type u} [Quiver.{v} Q] [Finite Q]
  {j l : Q} (b : j ⟶ l)

local notation "R" => algebra k Q 2
local notation "K" => kernelObj (rightVertexAugmentation k 2 l)
local notation "C" => Module.Basis.repr (arrowIdealQuotientBasis k Q 2)
local notation "arrowIndex₂" => arrowIndex (Nat.lt_succ_self 1)
local notation "vertexIndex₂" => vertexIndex (Nat.zero_lt_succ 1)
local notation "I" => Limits.image (arrowMap k 2 b)
local notation "q" => Limits.factorThruImage (arrowMap k 2 b)
local notation "ι" => Limits.image.ι (arrowMap k 2 b)
local notation "y" => GradedModuleCat.Hom.hom (q) (vertexGenerator k 2 j)

/-- The arrow image of a projective element is its source vertex coefficient times the arrow. -/
theorem unop_val_image_ι_factorThruImage_apply (x : rightProjective k 2 j) :
    ((ι).hom ((q).hom x)).val.unop = C x.val.unop (vertexIndex₂ j) • arrowClass k 2 b := by
  have h := LinearMap.congr_fun (congrArg Hom.hom (Limits.image.fac (arrowMap k 2 b))) x
  simpa only [GradedModuleCat.hom_comp, LinearMap.comp_apply, unop_val_arrowMap_hom_apply,
    arrowClass_mul] using congrArg (fun z : rightProjective k 2 l => z.val.unop) h

/-- The image inclusion sends the image of the source projective generator to the arrow class. -/
theorem unop_val_image_ι_factorThruImage_vertexGenerator :
    ((ι).hom y).val.unop = arrowClass k 2 b := by
  simpa only [unop_val_vertexGenerator, repr_vertexClass k 2 (Nat.zero_lt_succ 1),
    Finsupp.single_eq_same, one_smul] using
    unop_val_image_ι_factorThruImage_apply k b (vertexGenerator k 2 j)

/-- In the augmentation kernel the incoming arrows span already over the base ring. -/
theorem unop_val_val_mem_span_arrowClass (x : K) :
    x.val.val.unop ∈ Submodule.span k (Set.range fun a : (i : Q) × (i ⟶ l) =>
      arrowClass k 2 a.2) := by
  let W := Submodule.span k (Set.range fun a : (i : Q) × (i ⟶ l) => arrowClass k 2 a.2)
  have he : ∀ z ∈ Ideal.span (Set.range fun a : (i : Q) × (i ⟶ l) =>
      op (arrowClass k 2 a.2)), ∀ r : R, z.unop * r ∈ W := by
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

-- Right multiplication acts diagonally on the incoming arrows.
private theorem repr_mul_arrowIndex (x : K) (z : R) :
    C (x.val.val.unop * z) (arrowIndex₂ b) =
      C x.val.val.unop (arrowIndex₂ b) * C z (vertexIndex₂ j) := by
  classical
  have hx := unop_val_val_mem_span_arrowClass k x
  generalize x.val.val.unop = t at hx ⊢
  induction hx using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨⟨i, a⟩, rfl⟩ := ht
    rw [arrowClass_mul, map_smul, smul_apply, smul_eq_mul, mul_comm,
      repr_arrowClass k 2 (Nat.lt_succ_self 1)]
    by_cases h : arrowIndex₂ b = arrowIndex₂ a
    · have hji : j = i := congrArg (fun p : ShortPath Q 2 => p.val.1) h
      subst i
      rfl
    · rw [Finsupp.single_eq_of_ne h, zero_mul, zero_mul]
  | zero => simp
  | add s t _ _ hs ht =>
    rw [add_mul, map_add, add_apply, hs, ht, map_add, add_apply, add_mul]
  | smul c t _ ht =>
    rw [smul_mul_assoc, map_smul, smul_apply, ht, map_smul, smul_apply,
      smul_mul_assoc]

private theorem smul_image_generator (r : Rᵐᵒᵖ) : r • y = C r.unop (vertexIndex₂ j) • y := by
  apply (mono_iff_injective ι).mp inferInstance
  apply Subtype.ext
  apply unop_injective
  simp only [map_smul, LinearMap.map_smul_of_tower, Submodule.coe_smul, smul_eq_mul, unop_mul,
    Submodule.coe_smul_of_tower, MulOpposite.unop_smul]
  rw [unop_val_image_ι_factorThruImage_vertexGenerator k b, arrowClass_mul]

private def arrowProjection : K →ₗ[Rᵐᵒᵖ] (I).carrier where
  toFun x := C x.val.val.unop (arrowIndex₂ b) • y
  map_add' x x' := by
    rw [Submodule.coe_add, Submodule.coe_add, MulOpposite.unop_add, map_add, add_apply, add_smul]
  map_smul' r x := by
    rw [RingHom.id_apply, Submodule.coe_smul, Submodule.coe_smul, smul_eq_mul, unop_mul,
      repr_mul_arrowIndex, mul_smul, smul_comm r, smul_image_generator]

/-- Project the full augmentation kernel onto the image of the specified incoming arrow. -/
def arrowImageπ : K ⟶ I := by
  apply ofHom (arrowProjection k b)
  refine LinearMap.isHomogeneous_def.2 fun p x hx => ?_
  rw [add_zero]
  by_cases hp : p = 1
  · subst p
    have hy : y ∈ (I).grading.piece 1 := by
      apply GradedModuleCat.map_mem
      rw [mem_shiftObj_piece_iff, sub_self]
      apply (mem_ofIdeal_piece_iff (isHomogeneous_span_op_vertexClass k 2 j)).mpr
      rw [vertexGenerator, coe_spanSingletonGenerator, InternalGrading.op_mem_opposite_piece_iff]
      exact vertexClass_mem_piece_zero k 2 j
    exact Submodule.smul_mem _ (C x.val.val.unop (arrowIndex₂ b)) hy
  · have hx₀ : x = 0 := by
      rw [← DirectSum.decompose_of_mem_same (K).grading.piece hx,
        DirectSum.decompose_of_mem_ne _ (mem_kernelObj_rightVertexAugmentation_piece_one k x)
          (Ne.symm hp)]
    rw [hx₀, map_zero]
    exact zero_mem _

/-- The arrow projection retains exactly the coordinate of the chosen arrow. -/
theorem arrowImageπ_hom_apply (x : K) :
    (arrowImageπ k b).hom x = C x.val.val.unop (arrowIndex₂ b) • y := by
  rw [arrowImageπ, hom_ofHom]
  rfl

/-- Each arrow image is a direct summand of the full augmentation kernel. -/
@[reassoc (attr := simp)]
theorem arrowImageι_π : arrowImageι k 2 b ≫ arrowImageπ k b = 𝟙 _ := by
  apply GradedModuleCat.hom_ext
  apply LinearMap.ext
  intro t
  have hi : ((arrowImageι k 2 b).hom t).val = (ι).hom t := by
    simpa only [GradedModuleCat.hom_comp, LinearMap.comp_apply, hom_kernelι,
      Submodule.subtype_apply] using
      LinearMap.congr_fun (congrArg Hom.hom (arrowImageι_kernelι k 2 b)) t
  rw [GradedModuleCat.hom_comp, LinearMap.comp_apply, arrowImageπ_hom_apply, hi,
    GradedModuleCat.hom_id, LinearMap.id_apply]
  obtain ⟨x, rfl⟩ := (epi_iff_surjective q).mp inferInstance t
  apply (mono_iff_injective ι).mp inferInstance
  apply Subtype.ext
  apply unop_injective
  simp only [LinearMap.map_smul_of_tower, Submodule.coe_smul_of_tower, MulOpposite.unop_smul]
  rw [unop_val_image_ι_factorThruImage_vertexGenerator k b,
    unop_val_image_ι_factorThruImage_apply k b x]
  simp only [map_smul, smul_apply, repr_arrowClass k 2 (Nat.lt_succ_self 1),
    Finsupp.single_eq_same, smul_eq_mul, mul_one]

end TauCeti.PathAlgebra.Truncation.Two
