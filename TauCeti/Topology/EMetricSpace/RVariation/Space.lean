/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.EMetricSpace.RVariation.Complete
public import Mathlib.Topology.ContinuousMap.Algebra

/-!
# The Banach space of continuous paths of finite `p`-variation

Let `T` be a linearly ordered topological space of times with a base point `a`, let `E` be a normed
group and let `1 ≤ p < ∞`. The continuous paths `X : T → E` of finite `p`-variation form the space
`TauCeti.PVariationSpace p a E`, with the norm `‖X a‖ + V_p(X)`, where `V_p` is
`TauCeti.rEVariationOn p` on all of `T`. It is a normed group, a normed space over every normed
field acting on `E`, and it is complete when `E` is. For `T = Set.Icc a b` with `a ≤ b` and the base
point `a`, this is Lyons–Caruana–Lévy, *Differential Equations Driven by Rough Paths*, Lecture Notes
in Mathematics 1908, Springer 2007, Proposition 1.7, p. 5.

A path given as a function `f` on a larger time set, continuous and of finite `p`-variation on a
subset `s`, defines an element of the space over the subtype `s`
(`TauCeti.PVariationSpace.ofContinuousOn`), with norm `‖f a‖ + V_p(f; s)`.

## Main declarations

* `TauCeti.PVariationSpace`: the continuous paths of finite `p`-variation.
* `TauCeti.PVariationSpace.norm_def`: `‖X‖ = ‖X a‖ + (rEVariationOn p X univ).toReal`;
  `TauCeti.PVariationSpace.enorm_def` and `TauCeti.PVariationSpace.edist_def` are the versions in
  `ℝ≥0∞`.
* `TauCeti.PVariationSpace.instNormedAddCommGroup`, `TauCeti.PVariationSpace.instNormedSpace`,
  `TauCeti.PVariationSpace.instCompleteSpace`: the Banach space structure.
* `TauCeti.PVariationSpace.norm_apply_le_norm`: the norm bounds every value of the path.
* `TauCeti.PVariationSpace.inclusionL`: for `p ≤ q`, the inclusion of the paths of finite
  `p`-variation into those of finite `q`-variation, a continuous linear map that does not increase
  the norm.
* `TauCeti.PVariationSpace.ofContinuousOn`: the element of the space over `s` given by a function
  continuous and of finite `p`-variation on `s`.

## Implementation notes

`PVariationSpace` is a structure rather than a subtype of `C(T, E)`, because a subtype would
inherit the compact-open topology. The base point `a` is a parameter of the type: the norm depends
on it, although the set of paths does not.
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal

namespace TauCeti

/-- The space of continuous paths `X : T → E` of finite `p`-variation on a linearly ordered
topological space `T`. For `1 ≤ p` it carries the norm `‖X a‖ + V_p(X)`, which depends on the base
point `a`. -/
structure PVariationSpace {T : Type*} [LinearOrder T] [TopologicalSpace T] (p : ℝ≥0) (a : T)
    (E : Type*) [SeminormedAddCommGroup E] extends C(T, E) where
  /-- The path has finite `p`-variation. Use `PVariationSpace.rEVariationOn_ne_top`. -/
  rEVariationOn_ne_top' : rEVariationOn p toFun univ ≠ ⊤

namespace PVariationSpace

variable {T E : Type*} [LinearOrder T] [TopologicalSpace T] {p q : ℝ≥0} {a : T}

section Seminormed

variable [SeminormedAddCommGroup E]

instance instFunLike : FunLike (PVariationSpace p a E) T E where
  coe X := X.toFun
  coe_injective := by
    rintro ⟨X, hX⟩ ⟨Y, hY⟩ h
    congr 1
    exact DFunLike.coe_injective h

instance instContinuousMapClass : ContinuousMapClass (PVariationSpace p a E) T E where
  map_continuous X := X.continuous_toFun

/-- Two paths of finite `p`-variation are equal when they agree at every time. -/
@[ext]
theorem ext {X Y : PVariationSpace p a E} (h : ∀ t, X t = Y t) : X = Y := DFunLike.ext _ _ h

@[simp]
theorem coe_toContinuousMap (X : PVariationSpace p a E) : ⇑X.toContinuousMap = X := rfl

@[simp]
theorem coe_mk (X : C(T, E)) (hX : rEVariationOn p X univ ≠ ⊤) :
    ⇑(⟨X, hX⟩ : PVariationSpace p a E) = X := rfl

/-- An element of the space has finite `p`-variation. -/
theorem rEVariationOn_ne_top (X : PVariationSpace p a E) : rEVariationOn p X univ ≠ ⊤ :=
  X.rEVariationOn_ne_top'

instance instZero : Zero (PVariationSpace p a E) :=
  ⟨⟨0, (rEVariationOn_zero_fun p (univ : Set T)).trans_ne ENNReal.zero_ne_top⟩⟩

instance instNeg : Neg (PVariationSpace p a E) :=
  ⟨fun X ↦ ⟨-X.toContinuousMap, (rEVariationOn_neg p X univ).trans_ne X.rEVariationOn_ne_top⟩⟩

@[simp]
theorem coe_zero : ⇑(0 : PVariationSpace p a E) = 0 := (rfl)

@[simp]
theorem coe_neg (X : PVariationSpace p a E) : ⇑(-X) = -X := (rfl)

/-- The norm `‖X a‖ + V_p(X)` of a continuous path of finite `p`-variation. -/
instance instNorm : Norm (PVariationSpace p a E) where
  norm X := ‖X a‖ + (rEVariationOn p X univ).toReal

/-- The norm is the norm of the value at the base point plus the `p`-variation. -/
theorem norm_def (X : PVariationSpace p a E) :
    ‖X‖ = ‖X a‖ + (rEVariationOn p X univ).toReal := (rfl)

section LinearStructure

variable [Fact (1 ≤ p)]

instance instAdd : Add (PVariationSpace p a E) :=
  ⟨fun X Y ↦ ⟨X.toContinuousMap + Y.toContinuousMap,
    ((rEVariationOn.add_le Fact.out X Y univ).trans_lt (ENNReal.add_lt_top.2
      ⟨X.rEVariationOn_ne_top.lt_top, Y.rEVariationOn_ne_top.lt_top⟩)).ne⟩⟩

@[simp]
theorem coe_add (X Y : PVariationSpace p a E) : ⇑(X + Y) = X + Y := (rfl)

instance instAddCommGroup : AddCommGroup (PVariationSpace p a E) where
  add_assoc X Y Z := ext fun t ↦ by simp [add_assoc]
  zero_add X := ext fun t ↦ by simp
  add_zero X := ext fun t ↦ by simp
  add_comm X Y := ext fun t ↦ by simp [add_comm]
  neg_add_cancel X := ext fun t ↦ by simp
  nsmul := nsmulRec
  zsmul := zsmulRec

@[simp]
theorem coe_sub (X Y : PVariationSpace p a E) : ⇑(X - Y) = X - Y := by
  rw [sub_eq_add_neg, coe_add, coe_neg, sub_eq_add_neg]

/-- The map from paths of finite `p`-variation to functions, as an additive homomorphism. -/
def coeAddMonoidHom : PVariationSpace p a E →+ (T → E) where
  toFun := (⇑)
  map_zero' := coe_zero
  map_add' := coe_add

@[simp]
theorem coe_coeAddMonoidHom :
    ⇑(coeAddMonoidHom : PVariationSpace p a E →+ (T → E)) = DFunLike.coe := (rfl)

@[simp]
theorem coe_nsmul (n : ℕ) (X : PVariationSpace p a E) : ⇑(n • X) = n • ⇑X :=
  map_nsmul (coeAddMonoidHom : PVariationSpace p a E →+ (T → E)) n X

@[simp]
theorem coe_zsmul (n : ℤ) (X : PVariationSpace p a E) : ⇑(n • X) = n • ⇑X :=
  map_zsmul (coeAddMonoidHom : PVariationSpace p a E →+ (T → E)) n X

private theorem coe_ne_zero : (p : ℝ≥0∞) ≠ 0 :=
  ENNReal.coe_ne_zero.2 (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'

section Module

variable {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E]

instance instSMul : SMul 𝕜 (PVariationSpace p a E) :=
  ⟨fun c X ↦ ⟨c • X.toContinuousMap, by
    exact (rEVariationOn_const_smul coe_ne_zero c X univ).trans_ne
      (ENNReal.mul_ne_top ENNReal.coe_ne_top X.rEVariationOn_ne_top)⟩⟩

@[simp]
theorem coe_smul (c : 𝕜) (X : PVariationSpace p a E) : ⇑(c • X) = c • ⇑X := (rfl)

instance instModule : Module 𝕜 (PVariationSpace p a E) :=
  Function.Injective.module 𝕜 coeAddMonoidHom
    (by simpa using DFunLike.coe_injective)
    fun c X ↦ by simp

end Module

/-- The norm `‖X a‖ + V_p(X)` makes the paths of finite `p`-variation a seminormed group. -/
instance instSeminormedAddCommGroup : SeminormedAddCommGroup (PVariationSpace p a E) :=
  AddGroupSeminorm.toSeminormedAddCommGroup
    { toFun := norm
      map_zero' := by simp [norm_def]
      add_le' X Y := by
        have h := ENNReal.toReal_mono
          (ENNReal.add_ne_top.2 ⟨X.rEVariationOn_ne_top, Y.rEVariationOn_ne_top⟩)
          (rEVariationOn.add_le Fact.out X Y univ)
        rw [ENNReal.toReal_add X.rEVariationOn_ne_top Y.rEVariationOn_ne_top] at h
        calc ‖X + Y‖
            = ‖X a + Y a‖ + (rEVariationOn p (⇑X + ⇑Y) univ).toReal := by
              rw [norm_def, coe_add, Pi.add_apply]
          _ ≤ ‖X a‖ + ‖Y a‖ +
              ((rEVariationOn p X univ).toReal + (rEVariationOn p Y univ).toReal) :=
            add_le_add (norm_add_le _ _) h
          _ = ‖X‖ + ‖Y‖ := add_add_add_comm _ _ _ _
      neg' X := by simp [norm_def] }

/-- The norm in `ℝ≥0∞`: `‖X‖ₑ = ‖X a‖ₑ + V_p(X)`. -/
theorem enorm_def (X : PVariationSpace p a E) :
    ‖X‖ₑ = ‖X a‖ₑ + rEVariationOn p X univ := by
  rw [← ofReal_norm, norm_def, ENNReal.ofReal_add (norm_nonneg _) ENNReal.toReal_nonneg,
    ofReal_norm, ENNReal.ofReal_toReal X.rEVariationOn_ne_top]

/-- The distance of two paths is the distance of their values at the base point plus the
`p`-variation of their difference. -/
theorem edist_def (X Y : PVariationSpace p a E) :
    edist X Y = edist (X a) (Y a) + rEVariationOn p (⇑X - ⇑Y) univ := by
  rw [eDist_eq_eNorm_sub, enorm_def, eDist_eq_eNorm_sub, coe_sub, Pi.sub_apply]

/-- Two paths are at every time at most as far apart as in the space of paths of finite
`p`-variation. -/
theorem edist_apply_le_edist (X Y : PVariationSpace p a E) (t : T) :
    edist (X t) (Y t) ≤ edist X Y := by
  rw [edist_def]
  exact rEVariationOn.edist_le_edist_add coe_ne_zero X Y (mem_univ a) (mem_univ t)

/-- The norm bounds every value of the path. -/
theorem norm_apply_le_norm (X : PVariationSpace p a E) (t : T) : ‖X t‖ ≤ ‖X‖ := by
  simpa [edist_zero_right, eNorm_le_iff_norm_le] using edist_apply_le_edist X 0 t

private theorem norm_smul_eq {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E] (c : 𝕜)
    (X : PVariationSpace p a E) : ‖c • X‖ = ‖c‖ * ‖X‖ := by
  rw [norm_def, coe_smul, rEVariationOn_const_smul coe_ne_zero, Pi.smul_apply, norm_smul,
    norm_def]
  simp [mul_add]

/-- The continuous paths of finite `p`-variation form a normed space. -/
instance instNormedSpace {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E] :
    NormedSpace 𝕜 (PVariationSpace p a E) where
  norm_smul_le c X := by exact (norm_smul_eq c X).le

/-- **The Banach space of paths of finite `p`-variation** (Lyons–Caruana–Lévy, Proposition 1.7):
the continuous paths of finite `p`-variation with values in a complete normed group are complete
for the norm `‖X a‖ + V_p(X)`. -/
instance instCompleteSpace [CompleteSpace E] : CompleteSpace (PVariationSpace p a E) := by
  refine EMetric.complete_of_cauchySeq_tendsto fun X hX ↦ ?_
  obtain ⟨Y, hunif, hY⟩ := exists_tendstoUniformlyOn_and_tendsto_rEVariationOn_sub
    (r := p) (X := fun n ↦ ⇑(X n)) coe_ne_zero (mem_univ a) fun ε hε ↦ by
      simpa only [edist_def] using EMetric.cauchySeq_iff.1 hX ε hε
  have hfin : rEVariationOn p Y univ ≠ ⊤ :=
    rEVariationOn_ne_top_of_tendsto Fact.out (fun n ↦ (X n).rEVariationOn_ne_top)
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hY (fun _ ↦ zero_le)
        fun _ ↦ le_add_self)
  have hcont : Continuous Y := (tendstoUniformlyOn_univ.1 hunif).continuous
    (Frequently.of_forall fun n ↦ map_continuous (X n))
  refine ⟨⟨⟨Y, hcont⟩, hfin⟩, tendsto_iff_edist_tendsto_0.2 ?_⟩
  simpa only [edist_def, coe_mk, ContinuousMap.coe_mk] using hY

/-- For `p ≤ q`, the `q`-variation of a path is at most its `p`-variation. -/
private theorem rEVariationOn_le_of_le (hpq : p ≤ q) (X : PVariationSpace p a E) :
    rEVariationOn q X univ ≤ rEVariationOn p X univ :=
  rEVariationOn_anti coe_ne_zero (ENNReal.coe_le_coe.2 hpq) ENNReal.coe_ne_top X univ

/-- For `p ≤ q`, a path of finite `q`-variation with the same values as a path `X` of finite
`p`-variation has norm at most `‖X‖`. -/
private theorem norm_le_of_coe_eq (hpq : p ≤ q) {X : PVariationSpace p a E}
    {Y : PVariationSpace q a E} (h : ⇑Y = ⇑X) : ‖Y‖ ≤ ‖X‖ := by
  rw [norm_def, norm_def, h]
  exact add_le_add le_rfl
    (ENNReal.toReal_mono X.rEVariationOn_ne_top (rEVariationOn_le_of_le hpq X))

end LinearStructure

section Inclusion

variable [Fact (1 ≤ p)] [Fact (1 ≤ q)] (𝕜 : Type*) [NormedField 𝕜] [NormedSpace 𝕜 E]

/-- For `p ≤ q`, the inclusion of the continuous paths of finite `p`-variation into those of finite
`q`-variation, as a continuous linear map. -/
def inclusionL (hpq : p ≤ q) :
    PVariationSpace p a E →L[𝕜] PVariationSpace q a E :=
  LinearMap.mkContinuous
    { toFun X := ⟨X.toContinuousMap,
        ne_top_of_le_ne_top X.rEVariationOn_ne_top (rEVariationOn_le_of_le hpq X)⟩
      map_add' X Y := ext fun t ↦ by simp
      map_smul' c X := ext fun t ↦ by simp } 1 fun X ↦ by
    rw [one_mul]
    exact norm_le_of_coe_eq hpq (coe_mk _ _)

@[simp]
theorem coe_inclusionL (hpq : p ≤ q) (X : PVariationSpace p a E) :
    ⇑(inclusionL 𝕜 hpq X) = X := (rfl)

/-- The inclusion for increasing `p` does not increase the norm. -/
theorem norm_inclusionL_apply_le (hpq : p ≤ q) (X : PVariationSpace p a E) :
    ‖inclusionL 𝕜 hpq X‖ ≤ ‖X‖ :=
  norm_le_of_coe_eq hpq (coe_inclusionL 𝕜 hpq X)

end Inclusion

section OfContinuousOn

variable {s : Set T} {b : s} {f : T → E}

/-- A function that is continuous and of finite `p`-variation on `s`, as a path on the subtype
`s`. -/
def ofContinuousOn (f : T → E) (hf : ContinuousOn f s) (hfin : rEVariationOn p f s ≠ ⊤) :
    PVariationSpace p b E :=
  ⟨⟨s.domRestrict f, hf.domRestrict⟩, (rEVariationOn_domRestrict p f s).trans_ne hfin⟩

@[simp]
theorem ofContinuousOn_apply (hf : ContinuousOn f s) (hfin : rEVariationOn p f s ≠ ⊤) (t : s) :
    (ofContinuousOn f hf hfin : PVariationSpace p b E) t = f t := (rfl)

@[simp]
theorem coe_ofContinuousOn (hf : ContinuousOn f s) (hfin : rEVariationOn p f s ≠ ⊤) :
    ⇑(ofContinuousOn f hf hfin : PVariationSpace p b E) = s.domRestrict f := (rfl)

/-- The norm of the path on `s` given by `f` is `‖f b‖ + V_p(f; s)`. -/
theorem norm_ofContinuousOn (hf : ContinuousOn f s)
    (hfin : rEVariationOn p f s ≠ ⊤) :
    ‖(ofContinuousOn f hf hfin : PVariationSpace p b E)‖ =
      ‖f b‖ + (rEVariationOn p f s).toReal := by
  rw [norm_def, ofContinuousOn_apply, coe_ofContinuousOn, rEVariationOn_domRestrict]

end OfContinuousOn

end Seminormed

/-- For a normed group `E`, the norm `‖X a‖ + V_p(X)` separates paths. -/
instance instNormedAddCommGroup [NormedAddCommGroup E] [Fact (1 ≤ p)] :
    NormedAddCommGroup (PVariationSpace p a E) :=
  NormedAddCommGroup.ofSeparation fun X hX ↦
    ext fun t ↦ norm_le_zero_iff.1 ((norm_apply_le_norm X t).trans hX.le)

end PVariationSpace

end TauCeti
