/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Truncation.Augmentation

/-!
# Projection onto the image of an incoming arrow

In a truncated path algebra, a nonzero product of a path of positive length with
another path on the right has the same last arrow as the original path. Filtering
the path coordinates by this arrow therefore gives a graded right module map on
the augmentation kernel. This projection splits the inclusion of the chosen arrow
image and vanishes on the other incoming arrow images.
-/

public noncomputable section

namespace TauCeti.PathAlgebra.Truncation

open CategoryTheory GradedModuleCat MulOpposite

universe u v w
variable (k : Type w) [CommRing k] {Q : Type u} [Quiver.{v} Q] [Finite Q] (n : ℕ)
  {j l : Q} (b : j ⟶ l)

local notation "R" => algebra k Q n
local notation "C" => Module.Basis.repr (arrowIdealQuotientBasis k Q n)
local notation "K" => kernelObj (rightVertexAugmentation k n l)
local notation "I" => Limits.image (arrowMap k n b)
local notation "ι" => Limits.image.ι (arrowMap k n b)

private def endsIn (p : Quiver.TotalPath Q) : Prop :=
  ∃ (s : Q) (q : Quiver.Path s j), p = ⟨s, l, q.cons b⟩

omit [Finite Q] in
private theorem endsIn_cons_iff {s i : Q} (p : Quiver.Path s i) (a : i ⟶ l) :
    endsIn b ⟨s, l, p.cons a⟩ ↔ (⟨i, a⟩ : Σ t, t ⟶ l) = ⟨j, b⟩ := by
  constructor
  · rintro ⟨_, _, h⟩
    exact (Quiver.TotalPath.mk_cons_eq_mk_cons_iff.mp h).2
  · intro h
    obtain ⟨rfl, h⟩ := Sigma.mk.inj h
    obtain rfl := eq_of_heq h
    exact ⟨s, p, rfl⟩

open Classical in
private def keepLast : R →ₗ[k] R where
  toFun z := (C).symm ((C z).filter fun p => endsIn b p.val)
  map_add' x y := by rw [map_add, Finsupp.filter_add, map_add]
  map_smul' c x := by rw [RingHom.id_apply, map_smul, Finsupp.filter_smul, map_smul]

open Classical in
private theorem repr_keepLast (x : R) :
    C (keepLast k n b x) = (C x).filter (fun p => endsIn b p.val) :=
  (C).apply_symm_apply _

open Classical in
private theorem keepLast_mk_ofPath (p : Quiver.TotalPath Q) :
    keepLast k n b (Ideal.Quotient.mk (arrowIdeal k Q ^ n) (ofPath p)) =
      if endsIn b p then Ideal.Quotient.mk (arrowIdeal k Q ^ n) (ofPath p) else 0 := by
  by_cases hp : p.2.2.length < n
  · apply (C).injective
    rw [repr_keepLast, repr_mk_ofPath k n ⟨p, hp⟩]
    split_ifs with h
    · rw [repr_mk_ofPath k n ⟨p, hp⟩]
      apply Finsupp.filter_single_of_pos
      exact h
    · rw [map_zero]
      apply Finsupp.filter_single_of_neg
      exact h
  · have hz : Ideal.Quotient.mk (arrowIdeal k Q ^ n) (ofPath p) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr
        (mem_arrowIdeal_pow.mpr (ofPath_mem_pathSpan (le_of_not_gt hp)))
    rw [hz, map_zero, ite_self]

private theorem keepLast_mem_piece {d : ℤ} {x : R}
    (hx : x ∈ (arrowIdealQuotientGrading k Q n).piece d) :
    keepLast k n b x ∈ (arrowIdealQuotientGrading k Q n).piece d := by
  rw [arrowIdealQuotientGrading, InternalGrading.ofDecomposition_piece,
    arrowIdealQuotientPiece] at hx ⊢
  rcases le_or_gt 0 d with hd | hd
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hd
    have hs := (integerGrade_ofNat k Q m).trans (grade_eq_span_range k Q m)
    -- Test the preimage inclusion on the spanning paths of this piece.
    refine (show TauCeti.GradedAlgebra.quotientPiece (integerGrade k Q) (arrowIdeal k Q ^ n) m ≤
      (TauCeti.GradedAlgebra.quotientPiece (integerGrade k Q) (arrowIdeal k Q ^ n) m).comap
        (keepLast k n b) from ?_) hx
    rw [TauCeti.GradedAlgebra.quotientPiece_le_iff_of_eq_span _ _ hs]
    rintro _ ⟨⟨p, hp⟩, rfl⟩
    rw [Submodule.mem_comap, keepLast_mk_ofPath]
    split
    · apply TauCeti.GradedAlgebra.mk_mem_quotientPiece
      rw [integerGrade_ofNat]
      exact ofPath_mem_grade_of_length hp
    · exact zero_mem _
  · rw [TauCeti.GradedAlgebra.mem_quotientPiece_iff, integerGrade_eq_bot_of_neg k Q hd] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    rw [Submodule.mem_bot] at hy
    rw [hy, map_zero, map_zero]
    exact zero_mem _

open Classical in
private theorem keepLast_arrowClass_mul {i : Q} (a : i ⟶ l) (x : R) :
    keepLast k n b (arrowClass k n a * x) =
      if (⟨i, a⟩ : Σ t, t ⟶ l) = ⟨j, b⟩ then arrowClass k n a * x else 0 := by
  have hx : x ∈ Submodule.span k (Set.range (arrowIdealQuotientBasis k Q n)) := by
    rw [Module.Basis.span_eq]
    exact Submodule.mem_top
  induction hx using Submodule.closure_induction with
  | zero => rw [mul_zero, map_zero, ite_self]
  | add x y _ _ hx hy =>
    rw [mul_add, map_add, hx, hy]
    split <;> simp only [add_zero]
  | smul_mem c x hx =>
    obtain ⟨⟨⟨s, t, p⟩, _⟩, rfl⟩ := hx
    rw [mul_smul_comm, map_smul, arrowIdealQuotientBasis_apply, arrowClass, ← map_mul]
    by_cases h : t = i
    · subst t
      rw [ofArrow_mul_ofPath, keepLast_mk_ofPath, endsIn_cons_iff]
      split <;> simp only [smul_zero]
    · rw [ofArrow_eq_ofPath,
        ofPath_mul_ofPath_of_not_composable (x := ⟨i, l, a.toPath⟩) (y := ⟨s, t, p⟩) h,
        map_zero, map_zero, smul_zero, ite_self]

/-- The factorization through the image still acts by multiplication by the arrow. -/
theorem unop_val_image_ι_factorThruImage_apply (x : rightProjective k n j) :
    ((ι).hom ((Limits.factorThruImage (arrowMap k n b)).hom x)).val.unop =
      arrowClass k n b * x.val.unop := by
  have h := LinearMap.congr_fun (congrArg Hom.hom (Limits.image.fac (arrowMap k n b))) x
  simpa only [GradedModuleCat.hom_comp, LinearMap.comp_apply, unop_val_arrowMap_hom_apply]
    using congrArg (fun z : rightProjective k n l => z.val.unop) h

-- Keep the right multiplier arbitrary so the same induction gives the image
-- witness and compatibility with the right module action.
private theorem exists_image_mul (x : K) :
    ∃ y : (I).carrier, ∀ z : R,
      ((ι).hom y).val.unop * z = keepLast k n b (x.val.val.unop * z) := by
  have hx := (rightVertexAugmentation_hom_apply_eq_zero_iff k n l x.val).mp
    (LinearMap.mem_ker.mp x.property)
  generalize x.val.val = t at hx ⊢
  induction hx using Submodule.closure_induction with
  | zero =>
    refine ⟨0, fun z => ?_⟩
    rw [map_zero, Submodule.coe_zero, unop_zero, zero_mul, map_zero]
  | add x y _ _ hx hy =>
    obtain ⟨u, hu⟩ := hx
    obtain ⟨v, hv⟩ := hy
    refine ⟨u + v, fun z => ?_⟩
    rw [map_add, Submodule.coe_add, MulOpposite.unop_add, add_mul, hu, hv,
      MulOpposite.unop_add, add_mul, map_add]
  | smul_mem r x hx =>
    obtain ⟨⟨i, a⟩, rfl⟩ := hx
    by_cases h : (⟨i, a⟩ : Σ t, t ⟶ l) = ⟨j, b⟩
    · obtain ⟨hi, ha⟩ := Sigma.mk.inj h
      subst i
      have ha' := eq_of_heq ha
      subst a
      refine ⟨r • (Limits.factorThruImage (arrowMap k n b)).hom (vertexGenerator k n j),
        fun z => ?_⟩
      rw [map_smul, Submodule.coe_smul, smul_eq_mul, unop_mul,
        unop_val_image_ι_factorThruImage_apply, unop_val_vertexGenerator,
        arrowClass_mul_vertexClass, smul_eq_mul, unop_mul, unop_op, mul_assoc,
        keepLast_arrowClass_mul, ite_eq_left rfl]
    · refine ⟨0, fun z => ?_⟩
      rw [map_zero, Submodule.coe_zero, unop_zero, zero_mul, smul_eq_mul, unop_mul, unop_op,
        mul_assoc, keepLast_arrowClass_mul, ite_eq_right h]

private def project (x : K) : (I).carrier := (exists_image_mul k n b x).choose

private theorem unop_val_image_ι_project (x : K) :
    ((ι).hom (project k n b x)).val.unop = keepLast k n b x.val.val.unop := by
  simpa only [project, mul_one] using (exists_image_mul k n b x).choose_spec 1

private def arrowProjection : K →ₗ[Rᵐᵒᵖ] (I).carrier where
  toFun := project k n b
  map_add' x y := by
    apply (mono_iff_injective ι).mp inferInstance
    apply Subtype.ext
    apply unop_injective
    rw [map_add, Submodule.coe_add, MulOpposite.unop_add, unop_val_image_ι_project,
      Submodule.coe_add, Submodule.coe_add, MulOpposite.unop_add, map_add,
      unop_val_image_ι_project, unop_val_image_ι_project]
  map_smul' r x := by
    apply (mono_iff_injective ι).mp inferInstance
    apply Subtype.ext
    apply unop_injective
    rw [RingHom.id_apply, map_smul, Submodule.coe_smul, smul_eq_mul, unop_mul,
      unop_val_image_ι_project, Submodule.coe_smul, Submodule.coe_smul, smul_eq_mul, unop_mul]
    exact ((exists_image_mul k n b x).choose_spec r.unop).symm

private theorem arrowProjection_apply (x : K) :
    arrowProjection k n b x = project k n b x := rfl

/-- Retain all surviving paths whose last arrow is `b` in the augmentation kernel. -/
def arrowImageπ : K ⟶ I := by
  apply ofHom (arrowProjection k n b)
  refine LinearMap.isHomogeneous_def.2 fun p x hx => ?_
  rw [add_zero]
  apply (ι).isHomogeneous.mem_of_injective ((mono_iff_injective ι).mp inferInstance)
  rw [add_zero, mem_ofIdeal_piece_iff (isHomogeneous_span_op_vertexClass k n l),
    InternalGrading.mem_opposite_piece_iff, arrowProjection_apply, unop_val_image_ι_project]
  apply keepLast_mem_piece
  exact (InternalGrading.mem_opposite_piece_iff _ _ _).mp
    ((mem_ofIdeal_piece_iff (isHomogeneous_span_op_vertexClass k n l)).mp
      ((InternalGrading.mem_ker_piece _ _).mp hx))

private theorem unop_val_image_ι_arrowImageπ_apply (x : K) :
    ((ι).hom ((arrowImageπ k n b).hom x)).val.unop = keepLast k n b x.val.val.unop := by
  simp only [arrowImageπ, hom_ofHom]
  rw [arrowProjection_apply, unop_val_image_ι_project]

/-- Projection preserves the coordinate of every surviving path ending in `b`. -/
theorem repr_image_ι_arrowImageπ_apply_cons (x : K) {s : Q} (p : Quiver.Path s j)
    (hp : p.length + 1 < n) :
    C ((ι).hom ((arrowImageπ k n b).hom x)).val.unop ⟨⟨s, l, p.cons b⟩, hp⟩ =
      C x.val.val.unop ⟨⟨s, l, p.cons b⟩, hp⟩ := by
  classical
  rw [unop_val_image_ι_arrowImageπ_apply, repr_keepLast]
  exact Finsupp.filter_apply_pos _ _ ⟨s, p, rfl⟩

open Classical in
private theorem arrowImageι_comp_arrowImageπ_comp_image_ι {i : Q} (a : i ⟶ l) :
    arrowImageι k n a ≫ arrowImageπ k n b ≫ ι =
      if (⟨i, a⟩ : Σ t, t ⟶ l) = ⟨j, b⟩ then Limits.image.ι (arrowMap k n a) else 0 := by
  apply GradedModuleCat.hom_ext
  apply LinearMap.ext
  intro t
  have hi : ((arrowImageι k n a).hom t).val = (Limits.image.ι (arrowMap k n a)).hom t := by
    simpa only [GradedModuleCat.hom_comp, LinearMap.comp_apply, hom_kernelι,
      Submodule.subtype_apply] using
      LinearMap.congr_fun (congrArg Hom.hom (arrowImageι_comp_kernelι k n a)) t
  apply Subtype.ext
  apply unop_injective
  rw [GradedModuleCat.hom_comp, GradedModuleCat.hom_comp, LinearMap.comp_apply,
    LinearMap.comp_apply, unop_val_image_ι_arrowImageπ_apply, hi]
  obtain ⟨x, rfl⟩ := (epi_iff_surjective (Limits.factorThruImage (arrowMap k n a))).mp
    inferInstance t
  rw [unop_val_image_ι_factorThruImage_apply, keepLast_arrowClass_mul]
  split
  · rw [unop_val_image_ι_factorThruImage_apply]
  · rw [GradedModuleCat.hom_zero, LinearMap.zero_apply, Submodule.coe_zero, unop_zero]

/-- Every incoming arrow image is a direct summand of the augmentation kernel. -/
@[reassoc (attr := simp)]
theorem arrowImageι_comp_arrowImageπ : arrowImageι k n b ≫ arrowImageπ k n b = 𝟙 _ := by
  rw [← cancel_mono ι, Category.assoc, arrowImageι_comp_arrowImageπ_comp_image_ι,
    ite_eq_left rfl, Category.id_comp]

/-- Projection kills the image of any other incoming arrow, including a parallel arrow. -/
@[reassoc (attr := simp)]
theorem arrowImageι_comp_arrowImageπ_of_ne {i : Q} (a : i ⟶ l)
    (h : (⟨i, a⟩ : Σ t, t ⟶ l) ≠ ⟨j, b⟩) :
    arrowImageι k n a ≫ arrowImageπ k n b = 0 := by
  rw [← cancel_mono ι, Category.assoc, arrowImageι_comp_arrowImageπ_comp_image_ι,
    ite_eq_right h, Limits.zero_comp]

end TauCeti.PathAlgebra.Truncation
