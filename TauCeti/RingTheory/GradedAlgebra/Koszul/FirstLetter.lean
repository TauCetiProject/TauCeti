/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.GradedAlgebra.Koszul.FirstPresentation
public import TauCeti.RingTheory.GradedAlgebra.RightInduced.Projective
public import TauCeti.Algebra.DirectSum.Component
import TauCeti.RingTheory.GradedAlgebra.PositivePart

/-!
# Maps out of the first-letter module

The extension and evaluation maps in `RightInduced` identify first-letter maps
with assignments on degree-one generators. Here `firstLetterModule_lift` lifts such
maps across graded epimorphisms whose kernels vanish in degree one.

For a nonnegative grading and a target concentrated in degree one,
`rightPositiveIdealLift` descends a map to the positive ideal. The resulting
correspondence is `firstPresentationHomEquiv`.

This module is adapted from an earlier unpublished formalization by The Tau Ceti contributors.
-/

public noncomputable section

namespace TauCeti.InternalGrading

open MulOpposite GradedModuleCat CategoryTheory _root_.DirectSum

universe u v

variable {k : Type v} {A : Type u} [CommRing k] [Ring A] [Algebra k A]
    (G : InternalGrading k A ℤ) [SetLike.GradedMonoid G.piece]

attribute [local instance] degreeZeroModule degreeZeroActionsComm firstLetterRightModule
  firstLetterRightTower

local notation "S₀" => G.piece 0
local notation "V₁" => G.piece 1

open scoped DegreeZeroRight

variable {N : GradedModuleCat.{u} G.opposite.piece}

/-- Maps from the first-letter module lift across a graded epimorphism whose kernel vanishes
in degree one. The lift is obtained by lifting the letters in degree one and extending over
the suffixes. -/
theorem firstLetterModule_lift {S : ShortComplex (GradedModuleCat.{u} G.opposite.piece)}
    (hS : S.ShortExact)
    (h₁ : S.X₁.grading.piece 1 = ⊥) (g : G.firstLetterModule ⟶ S.X₃) :
    ∃ f : G.firstLetterModule ⟶ S.X₂, f ≫ S.g = g := by
  have hinj {x y : S.X₂} (hx : x ∈ S.X₂.grading.piece 1) (hy : y ∈ S.X₂.grading.piece 1)
      (hxy : S.g.hom x = S.g.hom y) : x = y := by
    have hzero : S.g.hom (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    obtain ⟨z, hz⟩ := (GradedModuleCat.exact_iff.1 hS.exact (x - y)).1 hzero
    have hz₁ : z ∈ S.X₁.grading.piece 1 := S.f.isHomogeneous.mem_of_injective
      ((GradedModuleCat.mono_iff_injective _).1 hS.mono_f)
      (by rw [hz, add_zero]; exact sub_mem hx hy)
    rw [h₁, Submodule.mem_bot] at hz₁
    exact sub_eq_zero.1 (by rw [← hz, hz₁, map_zero])
  have hpre (v : V₁) : ∃ x ∈ S.X₂.grading.piece 1,
      S.g.hom x = RightInduced.evalAtUnit G V₁ 1 g v :=
    exists_mem_piece_of_surjective S.g ((GradedModuleCat.epi_iff_surjective _).1 hS.epi_g) 1
      (RightInduced.evalAtUnit_mem G V₁ 1 g v)
  choose l hl hval using hpre
  -- The unique degree-one lifts respect addition and the degree-zero scalar action.
  let f : V₁ →ₗ[S₀ᵐᵒᵖ] S.X₂ :=
    { toFun := l
      map_add' := fun v w =>
        hinj (hl _) (add_mem (hl v) (hl w)) (by simp only [hval, map_add])
      map_smul' := fun s v => by
        have hs : op s.unop.val ∈ G.opposite.piece 0 :=
          (G.op_mem_opposite_piece_iff 0 _).2 s.unop.prop
        have hsmul : s • l v ∈ S.X₂.grading.piece 1 := by
          rw [DegreeZeroRight.rightBaseModule_smul]
          simpa only [vadd_eq_add, zero_add] using S.X₂.gradedSMul.smul_mem hs (hl v)
        exact hinj (hl _) hsmul (by
          simp only [RingHom.id_apply, hval, DegreeZeroRight.rightBaseModule_smul,
            LinearMap.map_smul]) }
  refine ⟨RightInduced.extendHom G V₁ 1 f hl, RightInduced.evalAtUnit_injective G V₁ 1 ?_⟩
  apply LinearMap.ext
  intro v
  calc
    RightInduced.evalAtUnit G V₁ 1 (RightInduced.extendHom G V₁ 1 f hl ≫ S.g) v =
        S.g.hom (f v) := by
      rw [RightInduced.evalAtUnit_apply G V₁ 1, GradedModuleCat.hom_comp, LinearMap.comp_apply,
        ← RightInduced.evalAtUnit_apply G V₁ 1, RightInduced.evalAtUnit_extendHom G V₁ 1]
    _ = RightInduced.evalAtUnit G V₁ 1 g v := hval v

/-- A homogeneous element of the positive right ideal has the same degree in the algebra. -/
theorem rightPositiveIdealModule_mem_piece {p : ℤ} {x : G.rightPositiveIdealModule}
    (hx : x ∈ G.rightPositiveIdealModule.grading.piece p) : x.val.val.unop ∈ G.piece p :=
  (G.mem_opposite_piece_iff p _).1
    ((mem_ofIdeal_piece_iff _).1 ((mem_ker_piece _ _).1 hx))

/-- Projection of the positive right ideal to its degree-one letters. -/
def rightPositiveIdealLetter : G.rightPositiveIdealModule →ₗ[k] G.piece 1 :=
  let π := gradedPositiveMulQuotientπ (SetLike.one_mem_graded G.opposite.piece)
  let incl := (Ideal.span {(1 : Aᵐᵒᵖ)} : Ideal Aᵐᵒᵖ).subtype.comp (kernelι π).hom
  homogeneousProj G.piece 1 ∘ₗ (opLinearEquiv k).symm.toLinearMap ∘ₗ incl.restrictScalars k

-- Keep the expanded kernel carrier out of the simplifier's lookup key.
/-- The letter projection takes the degree-one component in the original algebra. -/
@[simp] theorem rightPositiveIdealLetter_apply (x : G.rightPositiveIdealModule) :
    DFunLike.coe (F := no_index _) (α := no_index _) (rightPositiveIdealLetter G) x =
      homogeneousProj G.piece 1 x.val.val.unop := by
  simp only [rightPositiveIdealLetter, LinearMap.comp_apply, coe_opLinearEquiv_symm_toLinearMap,
    LinearMap.restrictScalars_apply, hom_kernelι, Submodule.subtype_apply]

/-- Only the degree-zero component of a scalar acts on the bottom component of the ideal. -/
theorem rightPositiveIdealLetter_smul (hn : ∀ p < 0, G.piece p = ⊥)
    (a : Aᵐᵒᵖ) (x : G.rightPositiveIdealModule) :
    rightPositiveIdealLetter G (a • x) =
      op (decompose G.piece a.unop 0) • rightPositiveIdealLetter G x := by
  have hx := mem_gradedPositiveMulIdeal_of_kernelObj (SetLike.one_mem_graded G.opposite.piece) x
  have hn' := G.opposite_piece_eq_bot_of_neg hn
  have hx' : x.val.val ∈ positivePart G.opposite.piece :=
    mem_positivePart_iff.2 fun _ hp => decompose_eq_zero_of_mem_gradedPositiveMulIdeal hn' hx hp
  -- State the product formula with the decomposition chosen by the internal grading.
  have hm : (decompose G.opposite.piece (a * x.val.val) 1 : Aᵐᵒᵖ) =
      (decompose G.opposite.piece a 0 : Aᵐᵒᵖ) * (decompose G.opposite.piece x.val.val 1 : Aᵐᵒᵖ) :=
    decompose_one_mul_of_mem_positivePart hn' hx' a
  have h := congrArg MulOpposite.unop hm
  simp only [unop_mul, G.unop_decompose_opposite] at h
  rw [rightPositiveIdealLetter_apply, rightPositiveIdealLetter_apply]
  apply Subtype.ext
  rw [G.coe_pieceRightModule_smul, Submodule.coe_smul, Submodule.coe_smul, smul_eq_mul,
    homogeneousProj_apply, homogeneousProj_apply]
  exact h

/-- A right-linear assignment on letters extends to the positive ideal when its target is
concentrated in degree one. -/
def rightPositiveIdealLift (hn : ∀ p < 0, G.piece p = ⊥)
    (hN : ∀ p, p ≠ 1 → N.grading.piece p = ⊥)
    (f : G.piece 1 →ₗ[(G.piece 0)ᵐᵒᵖ] N) : G.rightPositiveIdealModule ⟶ N := by
  -- Align the chosen decomposition with the graded action's component formula.
  let : GradedAlgebra G.opposite.piece := G.opposite.gradedAlgebra
  let l : G.rightPositiveIdealModule →ₗ[Aᵐᵒᵖ] N :=
    { toFun := fun x => f (rightPositiveIdealLetter G x)
      map_add' x y := by rw [map_add, map_add]
      map_smul' a x := by
        rw [rightPositiveIdealLetter_smul G hn, f.map_smul, DegreeZeroRight.rightBaseModule_smul,
          unop_op, RingHom.id_apply, smul_eq_decompose_zero_smul_of_concentrated hN a]
        congr 1
        exact unop_injective (G.unop_decompose_opposite 0 a).symm }
  refine ofHom l (LinearMap.isHomogeneous_def.2 fun p x hx => ?_)
  rw [add_zero]
  by_cases hp : p = 1
  · subst p
    rw [piece_eq_top_of_concentrated hN]
    exact Submodule.mem_top
  · simp only [l, LinearMap.coe_mk, AddHom.coe_mk]
    rw [rightPositiveIdealLetter_apply,
      homogeneousProj_apply_of_mem_ne G.piece (G.rightPositiveIdealModule_mem_piece hx) hp,
      map_zero]
    exact Submodule.zero_mem _

/-- The extension from the positive ideal evaluates its bottom projection. -/
@[simp] theorem rightPositiveIdealLift_apply (hn : ∀ p < 0, G.piece p = ⊥)
    (hN : ∀ p, p ≠ 1 → N.grading.piece p = ⊥)
    (f : G.piece 1 →ₗ[(G.piece 0)ᵐᵒᵖ] N) (x : G.rightPositiveIdealModule) :
    (rightPositiveIdealLift G hn hN f).hom x = f (rightPositiveIdealLetter G x) := by
  simp only [rightPositiveIdealLift, GradedModuleCat.hom_ofHom, LinearMap.coe_mk, AddHom.coe_mk]

/-- Multiplication of a letter with unit suffix preserves its degree-one coordinate.
Use this as an explicit rewrite: the general projection formula determines simp normal form. -/
theorem rightPositiveIdealLetter_firstPresentationMap_atUnit (v : G.piece 1) :
    rightPositiveIdealLetter G (G.firstPresentationMap.hom (RightInduced.atUnit G V₁ 1 v)) = v := by
  rw [rightPositiveIdealLetter_apply, RightInduced.atUnit_apply G V₁ 1,
    G.firstPresentationMap_tmul,
    mul_one]
  exact homogeneousProj_apply_of_mem G.piece v.prop

private theorem firstPresentationMap_comp_rightPositiveIdealLift (hn : ∀ p < 0, G.piece p = ⊥)
    (hN : ∀ p, p ≠ 1 → N.grading.piece p = ⊥) (g : G.firstLetterModule ⟶ N) :
    G.firstPresentationMap ≫
      rightPositiveIdealLift G hn hN (RightInduced.evalAtUnit G V₁ 1 g) = g := by
  apply RightInduced.evalAtUnit_injective G V₁ 1
  apply LinearMap.ext
  intro v
  rw [RightInduced.evalAtUnit_apply G V₁ 1, GradedModuleCat.hom_comp, LinearMap.comp_apply,
    rightPositiveIdealLift_apply, rightPositiveIdealLetter_firstPresentationMap_atUnit]

/-- For targets concentrated in degree one, precomposing with the induced presentation is
bijective without any generation assumption on the positive ideal. -/
def firstPresentationHomEquiv (hn : ∀ p < 0, G.piece p = ⊥)
    (N : GradedModuleCat.{u} G.opposite.piece)
    (hN : ∀ p, p ≠ 1 → N.grading.piece p = ⊥) :
    (G.rightPositiveIdealModule ⟶ N) ≃ₗ[k] (G.firstLetterModule ⟶ N) := by
  refine LinearEquiv.ofBijective (Linear.leftComp k N G.firstPresentationMap) ⟨?_, ?_⟩
  · intro f g hfg
    simp only [Linear.leftComp_apply] at hfg
    apply GradedModuleCat.hom_ext
    apply G.rightPositiveIdealModule.grading.linearMap_ext
    intro p x hx
    by_cases hp : p = 1
    · subst p
      let v : G.piece 1 := ⟨x.val.val.unop, G.rightPositiveIdealModule_mem_piece hx⟩
      have hv : G.firstPresentationMap.hom (RightInduced.atUnit G V₁ 1 v) = x := by
        apply rightPositiveIdealModule.ext G
        rw [RightInduced.atUnit_apply G V₁ 1,
          G.firstPresentationMap_tmul, mul_one]
      have hh := congrArg (fun t : G.firstLetterModule ⟶ N =>
        t.hom (RightInduced.atUnit G V₁ 1 v)) hfg
      simpa only [GradedModuleCat.hom_comp, LinearMap.comp_apply, hv] using hh
    · exact hom_apply_eq_of_piece_eq_bot (hN p hp) f g hx
  · intro g
    refine ⟨rightPositiveIdealLift G hn hN (RightInduced.evalAtUnit G V₁ 1 g), ?_⟩
    rw [Linear.leftComp_apply, firstPresentationMap_comp_rightPositiveIdealLift]

/-- The comparison restricts a representative by multiplying the induced letters. -/
@[simp] theorem firstPresentationHomEquiv_apply (hn : ∀ p < 0, G.piece p = ⊥)
    (N : GradedModuleCat.{u} G.opposite.piece)
    (hN : ∀ p, p ≠ 1 → N.grading.piece p = ⊥)
    (f : G.rightPositiveIdealModule ⟶ N) :
    firstPresentationHomEquiv G hn N hN f = G.firstPresentationMap ≫ f := by
  unfold firstPresentationHomEquiv
  exact (LinearEquiv.ofBijective_apply (Linear.leftComp k N G.firstPresentationMap) f).trans
    (Linear.leftComp_apply k N G.firstPresentationMap f)

/-- The inverse comparison extends evaluation at the unit over the positive ideal. -/
@[simp] theorem firstPresentationHomEquiv_symm_apply (hn : ∀ p < 0, G.piece p = ⊥)
    (N : GradedModuleCat.{u} G.opposite.piece)
    (hN : ∀ p, p ≠ 1 → N.grading.piece p = ⊥) (g : G.firstLetterModule ⟶ N) :
    (firstPresentationHomEquiv G hn N hN).symm g =
      rightPositiveIdealLift G hn hN (RightInduced.evalAtUnit G V₁ 1 g) := by
  apply (firstPresentationHomEquiv G hn N hN).injective
  rw [LinearEquiv.apply_symm_apply, firstPresentationHomEquiv_apply,
    firstPresentationMap_comp_rightPositiveIdealLift]

end TauCeti.InternalGrading
