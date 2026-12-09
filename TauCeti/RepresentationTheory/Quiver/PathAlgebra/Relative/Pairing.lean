/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

/-
Adapted from the unpublished `DGAInfinity-11.1-remaining-milestones` formalisation by
The Tau Ceti contributors, stage 12 (`12-native-quiver-dual.patch`).
-/
module

public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Relative.ArrowDual
public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Relative.DegreeTwo
public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Quadratic.Dual
public import TauCeti.LinearAlgebra.TensorAlgebra.RelativeQuadratic.Dual.Pi
import Mathlib.Algebra.BigOperators.Pi

/-!
# Relative relations and native quadratic orthogonality

Degree-two path multiplication sends the relative relation subbimodule to the native
relation space `pathRelations`. Reversing the dual arrow tensors exchanges the order
of their factors. Under these maps, the native scalar path pairing is the vertex trace
of the ordered relative pairing. The relative right orthogonal maps onto the entire
native `quadraticOrthogonal` of `pathRelations`.
-/

public section

noncomputable section

open MulOpposite
open scoped TensorProduct TauCeti.BimoduleRightDual TauCeti.RelativeQuadraticAlgebra

namespace TauCeti.PathAlgebra.ArrowBimodule

universe w u v

variable (k : Type w) (Q : Type u) [Quiver.{v} Q]

local notation "S" => Q → k
local notation "V" => ArrowBimodule k Q
local notation "J" => Σ a b : Q, a ⟶ b
local notation "D" => BimoduleRightDual S V
local notation "U" => BalancedTensorProduct k S D D
local notation "T" => BalancedTensorProduct k S V V
local notation "P" => pathAlgebra k Q
local notation "tm" => BalancedTensorProduct.tmul k S
local notation "dual" => dualArrow k Q
local notation "vOf" => arrow k Q
local notation "pair" => BimoduleRightDual.tensorBimoduleMap k S V V

section Words

variable [CommSemiring k]

private theorem twoArrowPath_eq_iff {i j m p q o : Q}
    (a : i ⟶ j) (b : j ⟶ m) (d : p ⟶ q) (c : q ⟶ o) :
    (⟨i, m, a.toPath.cons b⟩ : Quiver.TotalPath Q) = ⟨p, o, d.toPath.cons c⟩ ↔
      (⟨i, j, a⟩ : J) = ⟨p, q, d⟩ ∧ (⟨j, m, b⟩ : J) = ⟨q, o, c⟩ := by
  constructor
  · intro h
    obtain rfl : m = o := congrArg (fun z : Quiver.TotalPath Q ↦ z.2.1) h
    obtain ⟨hp, hc⟩ := Quiver.TotalPath.mk_cons_eq_mk_cons_iff.mp h
    obtain rfl : j = q := congrArg Sigma.fst hc
    obtain rfl : i = p := congrArg Sigma.fst hp
    obtain rfl : b = c := eq_of_heq (Sigma.mk.inj hc).2
    have e : a.toPath = d.toPath := eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj hp).2)).2
    cases e
    exact ⟨rfl, rfl⟩
  · rintro ⟨h₁, h₂⟩
    cases h₁
    cases h₂
    rfl

open Classical in
private theorem pathPairing_words (a b c d : J) :
    pathPairing k Q (ofArrow b.2.2 * ofArrow a.2.2) (ofArrow c.2.2 * ofArrow d.2.2) =
      if a = d ∧ b = c ∧ a.2.1 = b.1 then 1 else 0 := by
  classical
  obtain ⟨i, j, a⟩ := a
  obtain ⟨l, m, b⟩ := b
  obtain ⟨n, o, c⟩ := c
  obtain ⟨p, q, d⟩ := d
  by_cases h : j = l
  · subst l
    by_cases h' : q = n
    · subst n
      simp only [ofArrow_eq_ofPath]
      rw [ofPath_mul_ofPath_of_comp, ofPath_mul_ofPath_of_comp]
      simp only [_root_.Quiver.Path.comp_toPath_eq_cons, pathPairing_apply_ofPath]
      rw [ofPath_eq_single, pathAlgebraBasis_repr_single]
      simp only [and_true, Finsupp.single_apply, twoArrowPath_eq_iff]
    · have hn : ¬ ((⟨i, j, a⟩ : J) = ⟨p, q, d⟩ ∧ (⟨j, m, b⟩ : J) = ⟨n, o, c⟩ ∧ True) := by
        rintro ⟨h₁, h₂, _⟩
        exact h' ((congrArg (fun z : J ↦ z.2.1) h₁).symm.trans (congrArg Sigma.fst h₂))
      rw [ofArrow_eq_ofPath c, ofArrow_eq_ofPath d, ofPath_mul_ofPath_of_not_composable h']
      simp only [hn, ↓reduceIte, map_zero]
  · rw [ofArrow_eq_ofPath b, ofArrow_eq_ofPath a, ofPath_mul_ofPath_of_not_composable h]
    simp [h]

end Words

variable [CommRing k]

/-- The original tensor square has the outer action on its first factor. -/
local instance pairingLeftTensorModule : Module S T := BalancedTensorProduct.leftModule S
/-- The original tensor square has the outer right action on its second factor. -/
local instance pairingRightTensorModule : Module Sᵐᵒᵖ T := BalancedTensorProduct.rightModule Sᵐᵒᵖ

attribute [local instance 100] BalancedTensorProduct.leftIsScalarTower
  BalancedTensorProduct.rightIsScalarTower BalancedTensorProduct.outerSMulCommClass

section Reverse

variable [Finite (Σ a b : Q, a ⟶ b)]

private def reverseDualWords : U →ₗ[k] T := by
  let e := (dualCoordEquiv k Q).toLinearMap
  apply BalancedTensorProduct.lift (((BalancedTensorProduct.mk k S).comp e).flip.comp e)
  intro s f g
  simp only [LinearMap.comp_apply, LinearMap.flip_apply, BalancedTensorProduct.mk_apply,
    e, LinearEquiv.coe_toLinearMap, dualCoordEquiv_op_smul, dualCoordEquiv_smul]
  exact (BalancedTensorProduct.balance k S s _ _).symm

private def unreverseDualWords : T →ₗ[k] U := by
  let e := (dualCoordEquiv k Q).symm.toLinearMap
  apply BalancedTensorProduct.lift (((BalancedTensorProduct.mk k S).comp e).flip.comp e)
  intro s v w
  simp only [LinearMap.comp_apply, LinearMap.flip_apply, BalancedTensorProduct.mk_apply,
    e, LinearEquiv.coe_toLinearMap, dualCoordEquiv_symm_smul, dualCoordEquiv_symm_op_smul]
  exact (BalancedTensorProduct.balance k S s _ _).symm

/-- Reversed arrow tensors in the path algebra's original orientation. -/
def dualReverse : U ≃ₗ[k] T :=
  LinearEquiv.ofLinearMap (reverseDualWords k Q) (unreverseDualWords k Q)
    (BalancedTensorProduct.hom_ext fun _ _ ↦ by simp [reverseDualWords, unreverseDualWords])
    (BalancedTensorProduct.hom_ext fun _ _ ↦ by simp [reverseDualWords, unreverseDualWords])

/-- Reversal exchanges the two factors after identifying dual arrow coordinates. -/
@[simp] theorem dualReverse_tmul (f g : D) :
    dualReverse k Q (tm f g) = tm (dualCoordEquiv k Q g) (dualCoordEquiv k Q f) := by
  simp [dualReverse, reverseDualWords]

/-- The inverse reverses a pure arrow tensor and applies the inverse coordinate equivalence. -/
@[simp] theorem dualReverse_symm_tmul (x y : V) :
    (dualReverse k Q).symm (tm x y) =
      tm ((dualCoordEquiv k Q).symm y) ((dualCoordEquiv k Q).symm x) := by
  apply (dualReverse k Q).injective
  simp only [LinearEquiv.apply_symm_apply, dualReverse_tmul]

/-- Maps out of the balanced dual arrow square agree if they agree on pairs of dual arrows. -/
@[ext high]
theorem dualTensor_hom_ext {M : Type*} [AddCommMonoid M] [Module k M] {f g : U →ₗ[k] M}
    (h : ∀ a b : J, f (tm (dual a) (dual b)) = g (tm (dual a) (dual b))) : f = g := by
  apply (dualReverse k Q).symm.surjective.injective_linearMapComp_right
  apply tensor_hom_ext k Q
  intro a b
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, dualReverse_symm_tmul,
    dualCoordEquiv_symm_arrow] using h b a

end Reverse

section FinitePaths

variable [Finite Q] [∀ i j : Q, Finite (i ⟶ j)]

/-- Path relations in the native path algebra, given by the images of relative relations. -/
def pathRelations (R : RelativeQuadraticAlgebra.Relations k S V) : Submodule k P :=
  Submodule.span k ((fun r : T ↦ (degreeTwoPath k Q r : P)) '' (R : Set T))

/-- The native relation space is the scalar span of the images of relative relations. -/
theorem pathRelations_def (R : RelativeQuadraticAlgebra.Relations k S V) :
    pathRelations k Q R =
      Submodule.span k ((fun r : T ↦ (degreeTwoPath k Q r : P)) '' (R : Set T)) := (rfl)

/-- A native path relation is the degree-two image of a relative relation. -/
theorem mem_pathRelations_iff (R : RelativeQuadraticAlgebra.Relations k S V) (p : P) :
    p ∈ pathRelations k Q R ↔ ∃ r ∈ R, (degreeTwoPath k Q r : P) = p := by
  rw [pathRelations_def]
  constructor
  · intro hp
    induction hp using Submodule.span_induction with
    | mem _ hp => exact hp
    | zero => exact ⟨0, R.zero_mem, by simp⟩
    | add p q _ _ hp hq =>
      obtain ⟨r, hr, rfl⟩ := hp
      obtain ⟨s, hs, rfl⟩ := hq
      exact ⟨r + s, R.add_mem hr hs, by simp⟩
    | smul c p _ hp =>
      obtain ⟨r, hr, rfl⟩ := hp
      refine ⟨c • r, ?_, by simp⟩
      simpa only [TensorProduct.Algebra.smul_def, one_smul, IsScalarTower.algebraMap_smul] using
        R.smul_mem ((algebraMap k S c) ⊗ₜ[k] (1 : Sᵐᵒᵖ)) hr
  · rintro ⟨r, hr, rfl⟩
    exact Submodule.subset_span ⟨r, hr, rfl⟩

/-- Degree-two path multiplication sends every relative relation into the native relation space. -/
theorem degreeTwoPath_mem_pathRelations (R : RelativeQuadraticAlgebra.Relations k S V)
    {r : T} (hr : r ∈ R) : (degreeTwoPath k Q r : P) ∈ pathRelations k Q R :=
  (mem_pathRelations_iff k Q R _).2 ⟨r, hr, rfl⟩

/-- Every path relation obtained from a relative relation has degree two. -/
theorem pathRelations_le_grade (R : RelativeQuadraticAlgebra.Relations k S V) :
    pathRelations k Q R ≤ grade k Q 2 := by
  intro p hp
  obtain ⟨r, _, rfl⟩ := (mem_pathRelations_iff k Q R p).1 hp
  exact (degreeTwoPath k Q r).property

private def pathMap : T →ₗ[k] P := (grade k Q 2).subtype.comp (degreeTwoPath k Q)

private def scalarPathPair : U →ₗ[k] Module.Dual k T :=
  ((pathPairing k Q).comp ((pathMap k Q).comp (dualReverse k Q).toLinearMap)).compl₂ (pathMap k Q)

private theorem scalarPathPair_apply (z : U) (r : T) :
    scalarPathPair k Q z r =
      pathPairing k Q (degreeTwoPath k Q (dualReverse k Q z) : P) (degreeTwoPath k Q r : P) :=
  (rfl)

end FinitePaths

section Trace

variable [Fintype Q] [∀ i j : Q, Finite (i ⟶ j)]

omit [∀ i j : Q, Finite (i ⟶ j)] in
private theorem trace_words (a b c d : J) :
    ∑ i, pair (tm (dual a) (dual b)) (tm (vOf c) (vOf d)) i =
      pathPairing k Q (ofArrow b.2.2 * ofArrow a.2.2) (ofArrow c.2.2 * ofArrow d.2.2) := by
  classical
  rw [pathPairing_words]
  simp only [BimoduleRightDual.tensorBimoduleMap_tmul_tmul, dualArrow_arrow]
  by_cases h : b = c
  · subst c
    by_cases h' : a = d
    · subst d
      by_cases hh : a.2.1 = b.1 <;>
        simp [smul_arrow, hh, Pi.single_apply, -dualArrow_apply, dualArrow_arrow]
    · simp [h', dualArrow_apply, coord_smul, coord_arrow]
  · simp [h, -dualArrow_apply]

private def scalarPair : U →ₗ[k] Module.Dual k T where
  toFun z := (∑ i : Q, (LinearMap.proj i : S →ₗ[k] k)).comp
    ((BimoduleRightDual.tensorMap k S V V z).restrictScalars k)
  map_add' z w := LinearMap.ext fun r ↦ by simp [Finset.sum_add_distrib]
  map_smul' a z := LinearMap.ext fun r ↦ by simp [Finset.mul_sum]

omit [∀ i j : Q, Finite (i ⟶ j)] in
private theorem scalarPair_apply (z : U) (r : T) : scalarPair k Q z r = ∑ i, pair z r i := by
  simp only [scalarPair, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
    LinearMap.sum_apply, LinearMap.proj_apply, LinearMap.restrictScalars_apply,
    BimoduleRightDual.tensorBimoduleMap_apply]

private theorem pair_eq_pathPair : scalarPair k Q = scalarPathPair k Q := by
  apply dualTensor_hom_ext k Q
  intro a b
  apply tensor_hom_ext k Q
  intro c d
  simpa only [scalarPair_apply, scalarPathPair_apply, dualReverse_tmul, dualCoordEquiv_dualArrow,
    degreeTwoPath_tmul] using trace_words k Q a b c d

/-- The native scalar path pairing is the vertex trace of the ordered relative pairing. -/
theorem pathPairing_dualReverse (z : U) (r : T) :
    pathPairing k Q (degreeTwoPath k Q (dualReverse k Q z) : P) (degreeTwoPath k Q r : P) =
      ∑ i, pair z r i := by
  rw [← scalarPair_apply, pair_eq_pathPair, scalarPathPair_apply]

end Trace

variable [Finite Q] [∀ i j : Q, Finite (i ⟶ j)]

/-- A finite enumeration for the internal trace test. -/
local instance pairingFintypeVertices : Fintype Q := Fintype.ofFinite Q

/-- Membership in the actual native quadratic orthogonal is membership in the relative
right orthogonal after reversing the labeled dual arrows. -/
theorem mem_quadraticOrthogonal_iff (R : RelativeQuadraticAlgebra.Relations k S V) (z : U) :
    (degreeTwoPath k Q (dualReverse k Q z) : P) ∈ quadraticOrthogonal k Q (pathRelations k Q R) ↔
      z ∈ RelativeQuadraticAlgebra.orthogonal R := by
  rw [pathRelations_def, mem_quadraticOrthogonal_span_iff,
    RelativeQuadraticAlgebra.mem_orthogonal_iff_trace k Q V]
  constructor
  · intro h r hr
    rw [← pathPairing_dualReverse]
    exact h.2 _ ⟨r, hr, rfl⟩
  · intro h
    refine ⟨(degreeTwoPath k Q _).property, ?_⟩
    rintro _ ⟨r, hr, rfl⟩
    exact (pathPairing_dualReverse k Q z r).trans (h r hr)

/-- The relative orthogonal maps onto the entire native quadratic orthogonal. -/
theorem image_orthogonal (R : RelativeQuadraticAlgebra.Relations k S V) :
    (fun z : U ↦ (degreeTwoPath k Q (dualReverse k Q z) : P)) ''
      (RelativeQuadraticAlgebra.orthogonal R : Set U) =
        (quadraticOrthogonal k Q (pathRelations k Q R) : Set P) := by
  ext p
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact (mem_quadraticOrthogonal_iff k Q R z).2 hz
  · intro hp
    have hg := quadraticOrthogonal_le_grade_two (pathRelations k Q R) hp
    obtain ⟨x, hx⟩ := (degreeTwoPathEquiv k Q).surjective ⟨p, hg⟩
    obtain ⟨z, rfl⟩ := (dualReverse k Q).surjective x
    have he : (degreeTwoPath k Q (dualReverse k Q z) : P) = p := by
      simpa only [degreeTwoPathEquiv_apply] using congrArg Subtype.val hx
    exact ⟨z, (mem_quadraticOrthogonal_iff k Q R z).1 (he.symm ▸ hp), he⟩

end TauCeti.PathAlgebra.ArrowBimodule
