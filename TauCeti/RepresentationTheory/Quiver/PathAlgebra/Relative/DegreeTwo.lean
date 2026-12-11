/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Relative.Tensor
public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Grading

/-
Adapted from stages 09 and 12 of the unpublished DGAInfinity-11.1-remaining-milestones
formalisation by The Tau Ceti contributors.
-/

/-!
# The balanced arrow square is the length-two path space

Noncomposable basis tensors vanish by balancing at the intermediate vertex.
Splitting a length-two path into its outer and inner arrows defines the inverse
to path multiplication. The order agrees with later-factor-first path multiplication.
-/

public section

noncomputable section

open MulOpposite
open _root_.Quiver

namespace TauCeti.PathAlgebra.ArrowBimodule

universe w u v

variable (k : Type w) (Q : Type u) [CommRing k] [Quiver.{v} Q]

local notation "S" => Q → k
local notation "V" => ArrowBimodule k Q
local notation "J" => Σ a b : Q, a ⟶ b
local notation "P" => pathAlgebra k Q
local notation "T" => BalancedTensorProduct k S V V
local notation "tm" => BalancedTensorProduct.tmul k S
local notation "vOf" => arrow k Q
local notation "gen" => RelativeTensorAlgebra.ι k S V

/-- A finite enumeration of all arrows, used for coordinate expansion in the proofs. -/
local instance degreeTwoFintypeArrows [Finite (Σ a b : Q, a ⟶ b)] : Fintype J := Fintype.ofFinite J

variable [Finite (Σ a b : Q, a ⟶ b)] in
/-- Linear maps out of the balanced arrow square agree if they agree on pairs of arrows. -/
@[ext high]
theorem tensor_hom_ext {M : Type*} [AddCommMonoid M] [Module k M] {f g : T →ₗ[k] M}
    (h : ∀ a b : J, f (tm (vOf a) (vOf b)) = g (tm (vOf a) (vOf b))) : f = g := by
  apply BalancedTensorProduct.hom_ext
  intro x y
  rw [← sum_coord_smul_arrow k Q x, ← sum_coord_smul_arrow k Q y]
  simp only [BalancedTensorProduct.sum_tmul, BalancedTensorProduct.tmul_sum,
    BalancedTensorProduct.smul_tmul, BalancedTensorProduct.tmul_smul, map_sum, map_smul, h]

variable [Finite Q] [Finite (Σ a b : Q, a ⟶ b)]

private theorem gen_mem_grade_one (x : V) :
    pathAlgebraEquiv k Q (gen x) ∈ grade k Q 1 := by
  rw [← sum_coord_smul_arrow k Q x, map_sum, map_sum]
  apply Submodule.sum_mem
  intro a _
  rw [map_smul, map_smul, pathAlgebraEquiv_ι]
  exact (grade k Q 1).smul_mem _ (ofArrow_mem_grade_one a.2.2)

/-- Degree-two path multiplication, with the balanced tensor square as its domain. -/
def degreeTwoPath : T →ₗ[k] grade k Q 2 := by
  let m := (pathAlgebraEquiv k Q).toLinearMap.comp (RelativeTensorAlgebra.ι₂ k S V)
  apply m.codRestrict
  intro z
  induction z using BalancedTensorProduct.induction_on with
  | ht x y =>
    simp only [m, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
      RelativeTensorAlgebra.ι₂_tmul_eq_mul, map_mul]
    exact grade_mul_grade_le (k := k) (Q := Q) 1 1 (Submodule.mul_mem_mul (gen_mem_grade_one k Q x)
      (gen_mem_grade_one k Q y))
  | ha x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy

/-- Forgetting the degree-two membership recovers the image in the path algebra. -/
theorem degreeTwoPath_coe (z : T) :
    (degreeTwoPath k Q z : P) = pathAlgebraEquiv k Q (RelativeTensorAlgebra.ι₂ k S V z) :=
  (rfl)

/-- The path multiplication map sends a pure arrow tensor to their product. -/
@[simp]
theorem degreeTwoPath_tmul (a b : J) :
    (degreeTwoPath k Q (tm (vOf a) (vOf b)) : P) = ofArrow a.2.2 * ofArrow b.2.2 := by
  rw [degreeTwoPath_coe, RelativeTensorAlgebra.ι₂_tmul_eq_mul, map_mul, pathAlgebraEquiv_ι,
    pathAlgebraEquiv_ι]

omit [Finite Q] [Finite (Σ a b : Q, a ⟶ b)] in
/-- Balancing annihilates every noncomposable pair of arrows. -/
theorem tmul_arrow_eq_zero (a b : J) (h : b.2.1 ≠ a.1) : tm (vOf a) (vOf b) = 0 := by
  classical
  let p : S := Pi.single a.1 1
  have h₁ : op p • vOf a = vOf a := by simp [op_smul_arrow, p]
  have h₂ : p • vOf b = 0 := by simp [smul_arrow, p, h]
  calc
    tm (vOf a) (vOf b) = tm (op p • vOf a) (vOf b) := by rw [h₁]
    _ = tm (vOf a) (p • vOf b) := BalancedTensorProduct.balance k S p _ _
    _ = 0 := by rw [h₂, BalancedTensorProduct.tmul_zero]

private def splitPath {i j : Q} (p : _root_.Quiver.Path i j) (hp : p.length = 2) : T := by
  cases p with
  | nil => simp at hp
  | cons p b =>
    cases p with
    | nil => simp at hp
    | cons p a =>
      cases p with
      | nil => exact tm (vOf ⟨_, _, b⟩) (vOf ⟨_, _, a⟩)
      | cons p c => simp at hp

omit [Finite Q] [Finite (Σ a b : Q, a ⟶ b)] in
private theorem splitPath_cons_cons {i j l : Q} (a : i ⟶ j) (b : j ⟶ l)
    (hp : (a.toPath.cons b).length = 2) :
    splitPath k Q (a.toPath.cons b) hp = tm (vOf ⟨j, l, b⟩) (vOf ⟨i, j, a⟩) := (rfl)

private def splitLinear : grade k Q 2 →ₗ[k] T :=
  (gradeBasis k Q 2).constr k fun p ↦ splitPath k Q p.val.2.2 p.property

private theorem degreeTwoPath_composable {i j l : Q} (a : i ⟶ j) (b : j ⟶ l) :
    degreeTwoPath k Q (tm (vOf ⟨j, l, b⟩) (vOf ⟨i, j, a⟩)) =
      gradeBasis k Q 2 ⟨⟨i, l, a.toPath.cons b⟩, rfl⟩ := by
  apply Subtype.ext
  rw [degreeTwoPath_tmul, coe_gradeBasis_apply, ofArrow_eq_ofPath a, ofArrow_mul_ofPath]

private theorem degreeTwo_split (p : {p : Quiver.TotalPath Q // p.2.2.length = 2}) :
    degreeTwoPath k Q (splitPath k Q p.val.2.2 p.property) = gradeBasis k Q 2 p := by
  obtain ⟨⟨i, j, path⟩, hp⟩ := p
  cases path with
  | nil => simp at hp
  | cons path b =>
    cases path with
    | nil => simp at hp
    | cons path a =>
      cases path with
      | nil =>
        exact (congrArg (degreeTwoPath k Q) (splitPath_cons_cons k Q a b hp)).trans
          (degreeTwoPath_composable k Q a b)
      | cons path c => simp at hp

private theorem split_degreeTwo_arrow (a b : J) :
    splitLinear k Q (degreeTwoPath k Q (tm (vOf a) (vOf b))) = tm (vOf a) (vOf b) := by
  obtain ⟨i, j, a⟩ := a
  obtain ⟨l, m, b⟩ := b
  by_cases h : m = i
  · subst m
    rw [degreeTwoPath_composable, splitLinear, Module.Basis.constr_basis, splitPath_cons_cons]
  · rw [tmul_arrow_eq_zero _ _ _ _ h, map_zero, map_zero]

/-- Degree two of the native path algebra is the balanced square of the arrow bimodule. -/
def degreeTwoPathEquiv : T ≃ₗ[k] grade k Q 2 := by
  apply LinearEquiv.ofLinearMap (degreeTwoPath k Q) (splitLinear k Q)
  · apply (gradeBasis k Q 2).ext
    intro p
    rw [LinearMap.comp_apply, splitLinear, Module.Basis.constr_basis, degreeTwo_split,
      LinearMap.id_apply]
  · apply tensor_hom_ext k Q
    intro a b
    rw [LinearMap.comp_apply, LinearMap.id_apply, split_degreeTwo_arrow]

/-- The forward map of the equivalence is path multiplication. -/
theorem degreeTwoPathEquiv_apply (z : T) : degreeTwoPathEquiv k Q z = degreeTwoPath k Q z :=
  (rfl)

/-- The equivalence sends a pure arrow tensor to the product of its arrows. -/
@[simp] theorem degreeTwoPathEquiv_tmul (a b : J) :
    (degreeTwoPathEquiv k Q (tm (vOf a) (vOf b)) : P) = ofArrow a.2.2 * ofArrow b.2.2 :=
  degreeTwoPath_tmul k Q a b

/-- A composable pure arrow tensor maps to the corresponding length-two basis path. -/
@[simp] theorem degreeTwoPathEquiv_tmul_composable {i j l : Q} (a : i ⟶ j) (b : j ⟶ l) :
    degreeTwoPathEquiv k Q (tm (vOf ⟨j, l, b⟩) (vOf ⟨i, j, a⟩)) =
      gradeBasis k Q 2 ⟨⟨i, l, a.toPath.cons b⟩, rfl⟩ :=
  degreeTwoPath_composable k Q a b

/-- The inverse sends a length-two basis path to its outer arrow tensored with its inner arrow. -/
@[simp] theorem degreeTwoPathEquiv_symm_gradeBasis {i j l : Q} (a : i ⟶ j) (b : j ⟶ l) :
    (degreeTwoPathEquiv k Q).symm (gradeBasis k Q 2 ⟨⟨i, l, a.toPath.cons b⟩, rfl⟩) =
      tm (vOf ⟨j, l, b⟩) (vOf ⟨i, j, a⟩) := by
  apply (degreeTwoPathEquiv k Q).injective
  rw [LinearEquiv.apply_symm_apply, degreeTwoPathEquiv_apply, degreeTwoPath_composable]

end TauCeti.PathAlgebra.ArrowBimodule
