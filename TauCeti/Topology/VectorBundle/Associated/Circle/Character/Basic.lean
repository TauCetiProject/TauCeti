/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Circle.Action
public import TauCeti.Topology.VectorBundle.Associated.Metric

/-!
# The line bundle of a character

Let `P → B` be a principal `G`-bundle for a topological group `G`, and let `χ : G → U(1)` be a
continuous character. The group `G` acts on `ℂ` through `χ`, by `g • w = χ(g) w`
(`ContinuousMonoidHom.distribMulActionComplex χ`, explicit data rather than an instance), and the
associated bundle `P ×_χ ℂ` is a complex line bundle over `B`. This file defines it, with its
vector bundle and inner product structures, the classes `[p, w]` and the formulas for its
trivializations. Its first Chern class is studied in
`TauCeti.Topology.VectorBundle.Associated.Circle.Character`.

## Main definitions

* `TauCeti.CharacterLineBundle P χ`: the line bundle `P ×_χ ℂ`.
* `TauCeti.CharacterLineBundle.mk χ p w`: the class `[p, w]`.
* `TauCeti.CharacterLineBundle.mkContinuousLinearEquiv χ p`: the identification `w ↦ [p, w]` of `ℂ`
  with the fibre of `p`.

## Main results

* `TauCeti.CharacterLineBundle.mk_op_smul`: `[p · g, w] = [p, χ(g) w]`.
* `TauCeti.CharacterLineBundle.coordChange_trivializationAt`: the coordinate changes of `P ×_χ ℂ`
  are multiplication by `χ` of those of `P`.
-/

public section

noncomputable section

open Bundle Module MulOpposite

namespace TauCeti

section CharacterLineBundle

variable {G : Type*} [Group G] [TopologicalSpace G] {B : Type*} [TopologicalSpace B]
  (P : B → Type*) [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] (χ : G →ₜ* Circle)

/-- The **line bundle of a character**: for a principal `G`-bundle `P → B` and a continuous
character `χ : G →ₜ* U(1)`, the complex line bundle `P ×_χ ℂ` associated to `P` by the action
`g • w = χ(g) w` of `G` on `ℂ`. The character is an explicit argument, so the action is that of `χ`
for every group `G`, the circle included. -/
abbrev CharacterLineBundle : B → Type :=
  letI := χ.distribMulActionComplex
  AssociatedBundle G P ℂ

namespace CharacterLineBundle

-- The instances of associated bundles look for an action of `G` on `ℂ` by instance search. These
-- take it from the character instead.
instance instNormedAddCommGroup (b : B) : NormedAddCommGroup (CharacterLineBundle P χ b) :=
  letI := χ.distribMulActionComplex
  AssociatedBundle.instNormedAddCommGroup b

instance instAddCommGroup (b : B) : AddCommGroup (CharacterLineBundle P χ b) :=
  letI := χ.distribMulActionComplex
  AssociatedBundle.instAddCommGroup b

instance instIsTopologicalAddGroup (b : B) : IsTopologicalAddGroup (CharacterLineBundle P χ b) :=
  letI := χ.distribMulActionComplex
  AssociatedBundle.instIsTopologicalAddGroup b

instance instModuleComplex (b : B) : Module ℂ (CharacterLineBundle P χ b) :=
  letI := χ.distribMulActionComplex
  AssociatedBundle.instModule b

instance instModuleReal (b : B) : Module ℝ (CharacterLineBundle P χ b) :=
  letI := χ.distribMulActionComplex
  AssociatedBundle.instModule b

instance instIsScalarTower (b : B) : IsScalarTower ℝ ℂ (CharacterLineBundle P χ b) :=
  letI := χ.distribMulActionComplex
  AssociatedBundle.instIsScalarTower b

instance instContinuousSMulComplex (b : B) : ContinuousSMul ℂ (CharacterLineBundle P χ b) :=
  letI := χ.distribMulActionComplex
  AssociatedBundle.instContinuousSMul b

instance instContinuousSMulReal (b : B) : ContinuousSMul ℝ (CharacterLineBundle P χ b) :=
  letI := χ.distribMulActionComplex
  AssociatedBundle.instContinuousSMul b

/-- The fibres of `P ×_χ ℂ` have the real inner product of `ℂ`. -/
instance instInnerProductSpaceReal (b : B) : InnerProductSpace ℝ (CharacterLineBundle P χ b) :=
  letI := χ.distribMulActionComplex
  AssociatedBundle.instInnerProductSpace b

instance instVectorBundleComplex : VectorBundle ℂ ℂ (CharacterLineBundle P χ) :=
  letI := χ.distribMulActionComplex
  AssociatedBundle.instVectorBundle

instance instVectorBundleReal : VectorBundle ℝ ℂ (CharacterLineBundle P χ) :=
  letI := χ.distribMulActionComplex
  AssociatedBundle.instVectorBundle

variable {P}

/-- The class `[p, w]` in `P ×_χ ℂ` of a point `p` of `P` and `w : ℂ`. -/
abbrev mk {b : B} (p : P b) (w : ℂ) : CharacterLineBundle P χ b :=
  letI := χ.distribMulActionComplex
  AssociatedBundle.mk G p w

/-- `[p · g, w] = [p, χ(g) w]` in the line bundle of `χ`. -/
theorem mk_op_smul {b : B} (p : P b) (g : G) (w : ℂ) :
    mk χ (op g • p) w = mk χ p (χ g * w) :=
  letI := χ.distribMulActionComplex
  (AssociatedBundle.mk_smul p g w).trans (congrArg (mk χ p) (χ.distribMulActionComplex_smul g w))

/-- The class `[p, 0]` is the zero of the fibre. -/
theorem mk_zero {b : B} (p : P b) : mk χ p 0 = 0 :=
  letI := χ.distribMulActionComplex
  AssociatedBundle.mk_zero p

/-- The classes `[p, w]` for a fixed point `p` are additive in `w`. -/
theorem mk_add {b : B} (p : P b) (v w : ℂ) : mk χ p (v + w) = mk χ p v + mk χ p w :=
  letI := χ.distribMulActionComplex
  AssociatedBundle.mk_add p v w

/-- The classes `[p, w]` for a fixed point `p` respect negation. -/
theorem mk_neg {b : B} (p : P b) (w : ℂ) : mk χ p (-w) = -mk χ p w :=
  letI := χ.distribMulActionComplex
  AssociatedBundle.mk_neg p w

/-- The classes `[p, w]` for a fixed point `p` are `ℂ`-linear in `w`. -/
theorem mk_smul_scalar {b : B} (p : P b) (r w : ℂ) : mk χ p (r • w) = r • mk χ p w :=
  letI := χ.distribMulActionComplex
  AssociatedBundle.mk_smul_scalar p r w

/-- `[p, v] = [q, w]` exactly when `v = χ(g) w`, where `g` is the element of `G` dividing `p` and
`q`. -/
theorem mk_eq_mk_iff {b : B} {p q : P b} {v w : ℂ} :
    mk χ p v = mk χ q w ↔ v = χ (PrincipalBundle.division G p q) * w :=
  letI := χ.distribMulActionComplex
  AssociatedBundle.mk_eq_mk_iff.trans
    (Eq.congr_right (χ.distribMulActionComplex_smul (PrincipalBundle.division G p q) w))

/-- The class `[p, w]` has the norm of `w`. -/
theorem norm_mk {b : B} (p : P b) (w : ℂ) : ‖mk χ p w‖ = ‖w‖ :=
  letI := χ.distribMulActionComplex
  AssociatedBundle.norm_mk p w

/-- The real inner product of two classes in the same frame `p` is that of `ℂ`. -/
theorem inner_mk {b : B} (p : P b) (v w : ℂ) : inner ℝ (mk χ p v) (mk χ p w) = inner ℝ v w :=
  letI := χ.distribMulActionComplex
  AssociatedBundle.inner_mk p v w

/-- Each point `p` of the fibre of `P` identifies `ℂ` with the fibre of `P ×_χ ℂ`. -/
theorem mk_bijective {b : B} (p : P b) : Function.Bijective (mk χ p) :=
  letI := χ.distribMulActionComplex
  AssociatedBundle.mk_bijective p

/-- The continuous linear equivalence `w ↦ [p, w]` from `ℂ` to the fibre of `P ×_χ ℂ` at a point
`p` of `P`, for the action `χ.distribMulActionComplex` of `G` on `ℂ`. -/
def mkContinuousLinearEquiv {b : B} (p : P b) : ℂ ≃L[ℂ] CharacterLineBundle P χ b :=
  letI := χ.distribMulActionComplex
  AssociatedBundle.mkContinuousLinearEquiv ℂ G p

/-- The identification of `ℂ` with the fibre at `p` sends `w` to the class `[p, w]`. -/
@[simp]
theorem mkContinuousLinearEquiv_apply {b : B} (p : P b) (w : ℂ) :
    mkContinuousLinearEquiv χ p w = mk χ p w :=
  letI := χ.distribMulActionComplex
  AssociatedBundle.mkContinuousLinearEquiv_apply p w

/-- The coordinate of the class `[q, w]` with respect to the point `p` is `χ(g) w`, where `g` is
the element of `G` dividing `p` and `q`. -/
@[simp]
theorem mkContinuousLinearEquiv_symm_apply_mk {b : B} (p q : P b) (w : ℂ) :
    (mkContinuousLinearEquiv χ p).symm (mk χ q w) = χ (PrincipalBundle.division G p q) * w :=
  letI := χ.distribMulActionComplex
  (AssociatedBundle.mkContinuousLinearEquiv_symm_apply_mk p q w).trans
    (χ.distribMulActionComplex_smul _ w)

variable {χ}

/-- Every point of `P ×_χ ℂ` is a class `[p, w]`. -/
theorem exists_mk {b : B} (v : CharacterLineBundle P χ b) : ∃ (p : P b) (w : ℂ), mk χ p w = v :=
  letI := χ.distribMulActionComplex
  AssociatedBundle.exists_mk v

/-- The coordinate changes of `P ×_χ ℂ` are multiplication by `χ` of those of `P`. -/
theorem coordChange_trivializationAt {b b' x : B} (hb : x ∈ (trivializationAt G P b).baseSet)
    (hb' : x ∈ (trivializationAt G P b').baseSet) (w : ℂ) :
    (trivializationAt ℂ (CharacterLineBundle P χ) b).coordChange
        (trivializationAt ℂ (CharacterLineBundle P χ) b') x w =
      χ ((trivializationAt G P b).coordChange (trivializationAt G P b') x 1) * w :=
  letI := χ.distribMulActionComplex
  (AssociatedBundle.coordChange_trivializationAt hb hb' w).trans
    (χ.distribMulActionComplex_smul _ w)

/-- In the preferred trivialization at `b'`, the class `[p, w]` has coordinate `χ(g) w`, where `g`
is the coordinate of `p` in the preferred trivialization of `P` at `b'`. -/
theorem trivializationAt_mk_snd {b' b : B} (hb : b ∈ (trivializationAt G P b').baseSet) (p : P b)
    (w : ℂ) :
    (trivializationAt ℂ (CharacterLineBundle P χ) b' ⟨b, mk χ p w⟩).2 =
      χ (trivializationAt G P b' ⟨b, p⟩).2 * w :=
  letI := χ.distribMulActionComplex
  (AssociatedBundle.trivializationAt_mk_snd hb p w).trans (χ.distribMulActionComplex_smul _ w)

/-- The class `[p, w]` vanishes exactly when `w` does. -/
theorem mk_eq_zero_iff {b : B} (p : P b) (w : ℂ) : mk χ p w = 0 ↔ w = 0 :=
  letI := χ.distribMulActionComplex
  AssociatedBundle.mk_eq_zero_iff p w

end CharacterLineBundle

end CharacterLineBundle

end TauCeti
