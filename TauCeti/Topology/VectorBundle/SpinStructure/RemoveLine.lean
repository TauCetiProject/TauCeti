/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.SpinStructure.Normal
public import TauCeti.Topology.VectorBundle.Transfer
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Topology.VectorBundle.Constructions

/-!
# Removing a trivial line from a Spin bundle

The fibre metric on the sum is the orthogonal sum. The model fibre is the ordinary product,
so the underlying local trivializations are those of the product bundle.
-/

@[expose] public section

noncomputable section

open Bundle Topology
open scoped RealInnerProductSpace

namespace TauCeti.SpinStructure

variable {X : Type*} [TopologicalSpace X] {F : Type*} {E : X → Type}
  [TopologicalSpace (TotalSpace F E)]

/-- Orthogonal sum of a bundle with a trivial real line. -/
abbrev AddLine (E : X → Type) (x : X) := WithLp 2 (E x × ℝ)

/-- Give the orthogonal sum the topology of the fibrewise product. -/
scoped instance : TopologicalSpace (TotalSpace (F × ℝ) (AddLine E)) :=
  totalSpaceInduced (E := E ×ᵇ Trivial X ℝ) (F × ℝ) (fun _ v ↦ v.ofLp)

/-- Projection to the two factors, with a single common base point, induces the topology. -/
theorem isInducing_addLine :
    IsInducing fun v : TotalSpace (F × ℝ) (AddLine E) ↦
      ((⟨v.proj, v.snd.fst⟩ : TotalSpace F E),
        (⟨v.proj, v.snd.snd⟩ : TotalSpace ℝ (Trivial X ℝ))) :=
  (FiberBundle.Prod.isInducing_diag F E ℝ (Trivial X ℝ)).comp
    (isInducing_totalSpaceInduced (E := E ×ᵇ Trivial X ℝ) (E' := AddLine E)
      (F × ℝ) (fun _ v ↦ v.ofLp))

variable [NormedAddCommGroup F] [NormedSpace ℝ F] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [FiberBundle F E] [VectorBundle ℝ F E]

variable (F E) in
/-- Points of the stabilized total space are a vector in the old bundle and one real number. -/
def addLineHomeomorph : TotalSpace (F × ℝ) (AddLine E) ≃ₜ TotalSpace F E × ℝ where
  toFun v := (⟨v.proj, v.snd.fst⟩, v.snd.snd)
  invFun v := ⟨v.1.proj, WithLp.toLp 2 (v.1.snd, v.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    have hc := (isInducing_addLine (E := E) (F := F)).continuous
    exact hc.fst.prodMk (((Trivial.isInducing_toProd X ℝ).continuous.comp hc.snd).snd)
  continuous_invFun := by
    apply isInducing_addLine.continuous_iff.mpr
    have hc : Continuous fun v : TotalSpace F E × ℝ ↦
        (⟨v.1.proj, v.2⟩ : TotalSpace ℝ (Trivial X ℝ)) :=
      (Trivial.isInducing_toProd X ℝ).continuous_iff.mpr
        (((FiberBundle.continuous_proj F E).comp continuous_fst).prodMk continuous_snd)
    exact continuous_fst.prodMk hc

omit [NormedSpace ℝ F] [VectorBundle ℝ F E] [∀ x, InnerProductSpace ℝ (E x)] in
@[simp]
theorem addLineHomeomorph_apply (v : TotalSpace (F × ℝ) (AddLine E)) :
    addLineHomeomorph F E v = (⟨v.proj, v.snd.fst⟩, v.snd.snd) := rfl

omit [NormedSpace ℝ F] [VectorBundle ℝ F E] [∀ x, InnerProductSpace ℝ (E x)] in
@[simp]
theorem addLineHomeomorph_symm_apply (v : TotalSpace F E × ℝ) :
    (addLineHomeomorph F E).symm v = ⟨v.1.proj, WithLp.toLp 2 (v.1.snd, v.2)⟩ := rfl

omit [NormedSpace ℝ F] [VectorBundle ℝ F E] [∀ x, InnerProductSpace ℝ (E x)] in
/-- Continuity into the sum can be checked on the old total space and the real coordinate. -/
theorem continuous_addLine_iff {Y : Type*} [TopologicalSpace Y]
    {f : Y → TotalSpace (F × ℝ) (AddLine E)} :
    Continuous f ↔
      (Continuous fun y ↦ (⟨(f y).proj, (f y).snd.fst⟩ : TotalSpace F E)) ∧
        Continuous fun y ↦ (f y).snd.snd :=
  (addLineHomeomorph F E).isInducing.continuous_iff.trans continuous_prodMk

/-- Transport the product bundle charts to the orthogonal sum. -/
scoped instance : FiberBundle (F × ℝ) (AddLine E) :=
  FiberBundle.ofContinuousLinearEquiv (E := E ×ᵇ Trivial X ℝ) (F × ℝ)
    (fun x ↦ WithLp.prodContinuousLinearEquiv 2 ℝ (E x) ℝ)
    (isInducing_totalSpaceInduced (E := E ×ᵇ Trivial X ℝ) (E' := AddLine E)
      (F × ℝ) (fun _ v ↦ v.ofLp))

/-- The transported charts have fibrewise linear transition functions. -/
scoped instance : VectorBundle ℝ (F × ℝ) (AddLine E) :=
  VectorBundle.ofContinuousLinearEquiv (E := E ×ᵇ Trivial X ℝ) (F × ℝ)
    (fun x ↦ WithLp.prodContinuousLinearEquiv 2 ℝ (E x) ℝ)
    (isInducing_totalSpaceInduced (E := E ×ᵇ Trivial X ℝ) (E' := AddLine E)
      (F × ℝ) (fun _ v ↦ v.ofLp))

variable (E) in
/-- The positive unit vector of the new real line. -/
def lineNormal (x : X) : AddLine E x := WithLp.toLp 2 (0, (1 : ℝ))

omit [TopologicalSpace X] [∀ x, InnerProductSpace ℝ (E x)] in
@[simp]
theorem norm_lineNormal (x : X) : ‖lineNormal E x‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, WithLp.prod_norm_sq_eq_of_L2]
  simp [lineNormal]

/-- Inclusion into the orthogonal complement of the new line. -/
def lineComplement (x : X) : E x ≃ₗᵢ[ℝ] (ℝ ∙ lineNormal E x)ᗮ where
  toFun v := ⟨WithLp.toLp 2 (v, (0 : ℝ)), by
    simp [Submodule.mem_orthogonal_singleton_iff_inner_left, lineNormal, WithLp.prod_inner_apply]⟩
  invFun v := v.val.fst
  left_inv _ := rfl
  right_inv v := by
    have h := v.property
    simp [Submodule.mem_orthogonal_singleton_iff_inner_left, lineNormal,
      WithLp.prod_inner_apply] at h
    exact Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext rfl h.symm))
  map_add' _ _ := by
    apply Subtype.ext
    apply WithLp.ofLp_injective 2
    exact Prod.ext rfl (zero_add _).symm
  map_smul' _ _ := by
    apply Subtype.ext
    apply WithLp.ofLp_injective 2
    exact Prod.ext rfl (smul_zero _).symm
  norm_map' v := by
    change ‖WithLp.toLp 2 (v, (0 : ℝ))‖ = _
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
    simp

/-- The normal of the added line varies continuously. -/
theorem continuous_lineNormal :
    Continuous fun x ↦ (⟨x, lineNormal E x⟩ : TotalSpace (F × ℝ) (AddLine E)) :=
  isInducing_addLine.continuous_iff.mpr <|
    (Trivialization.continuous_zeroSection ℝ (F := F) (E := E)).prodMk
      ((Trivial.isInducing_toProd X ℝ).continuous_iff.mpr (continuous_id.prodMk continuous_const))

omit [NormedSpace ℝ F] [VectorBundle ℝ F E] in
/-- The inclusion into the zero slice induces the original topology. -/
theorem isInducing_lineComplement :
    IsInducing fun v : TotalSpace F E ↦
      (⟨v.proj, lineComplement v.proj v.snd⟩ : TotalSpace (F × ℝ) (AddLine E)) := by
  apply (addLineHomeomorph F E).isInducing.of_comp_iff.mp
  exact IsInducing.of_comp (continuous_id.prodMk continuous_const) continuous_fst IsInducing.id

/-- Remove the positive unit normal, placed last, from a stabilized Spin structure. -/
def removeLine {n : ℕ} [NeZero n]
    (s : SpinStructure (F × ℝ) (AddLine E) (n + 1)) : SpinStructure F E n :=
  s.restrict continuous_lineNormal norm_lineNormal isInducing_lineComplement

end TauCeti.SpinStructure
