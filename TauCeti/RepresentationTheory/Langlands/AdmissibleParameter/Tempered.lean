/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Langlands.AdmissibleParameter.Basic
public import TauCeti.Algebra.GroupAction.OrbitRelQuotient
public import TauCeti.RepresentationTheory.Langlands.Tempered.Basic
import TauCeti.Topology.Algebra.PointTopology.Separation

/-!
# Tempered admissible parameters

Let `φ : W × SL₂(k) →* G(k) ⋊ W` be an admissible parameter. The `G(k)`-coordinate of its
restriction to `W` is a crossed cocycle, and `φ` is *tempered* if this cocycle is, that is, if the
elements `(φ (w, 1)).left` are relatively compact in `G(k)`. No condition is imposed on the image of
`SL₂(k)`. For `k = ℂ` with its usual topology this image is not relatively compact unless it is
trivial. Temperedness is invariant under conjugation by `G(k)`, so it is a property of conjugacy
classes.

## Main definitions

* `TauCeti.Langlands.AdmissibleParameter.weilCocycle`: the crossed cocycle of an admissible
  parameter.
* `TauCeti.Langlands.AdmissibleParameter.IsTempered`: tempered admissible parameters.
* `TauCeti.Langlands.AdmissibleParameterClass.IsTempered`: tempered conjugacy classes.

## Main results

* `TauCeti.Langlands.AdmissibleParameter.isTempered_smul_iff`: invariance under conjugation.

## References

* A. Borel, *Automorphic L-functions*, §8.
* J. Arthur, *The endoscopic classification of representations*, §1.
-/

public section

noncomputable section

open CategoryTheory SemidirectProduct TauCeti.CommHopfAlgCat
open scoped MatrixGroups SemidirectProduct

namespace TauCeti.Langlands

universe u v

variable {k : Type u} [Field k] [TopologicalSpace k] {H : _root_.CommHopfAlgCat.{u} k}
  {W : Type v} [Group W] [TopologicalSpace W] {σ : W →* Aut H} [Finite σ.range] {I : Subgroup W}

namespace AdmissibleParameter

/-- The crossed cocycle `w ↦ (φ (w, 1)).left` with values in `G(k)` of an admissible parameter
`φ`. -/
def weilCocycle (φ : AdmissibleParameter σ I) : CrossedCocycle (pointsAction σ k) :=
  CrossedCocycle.ofSemidirectHom φ.weil φ.rightHom_comp_weil

@[simp]
theorem weilCocycle_apply (φ : AdmissibleParameter σ I) (w : W) :
    φ.weilCocycle w = (φ (w, 1)).left :=
  (CrossedCocycle.ofSemidirectHom_apply φ.weil φ.rightHom_comp_weil w).trans <| by
    rw [weil_apply]

/-- An admissible parameter `φ` is **tempered** if the `G(k)`-coordinates of the elements
`φ (w, 1)` are relatively compact in `G(k)`. -/
def IsTempered (φ : AdmissibleParameter σ I) : Prop :=
  φ.weilCocycle.IsTempered

@[simp]
theorem isTempered_weilCocycle_iff {φ : AdmissibleParameter σ I} :
    φ.weilCocycle.IsTempered ↔ φ.IsTempered :=
  .rfl

theorem isTempered_iff {φ : AdmissibleParameter σ I} :
    φ.IsTempered ↔ IsCompact (closure (Set.range fun w ↦ (φ (w, 1)).left)) := by
  rw [← isTempered_weilCocycle_iff, CrossedCocycle.isTempered_iff, funext φ.weilCocycle_apply]

/-- The crossed cocycle of the standard parameter `(w, s) ↦ (1, w)` is trivial. -/
@[simp]
theorem weilCocycle_standard [NeZero (Nat.card σ.range : k)] : (standard σ I).weilCocycle = 1 := by
  ext1 w
  simp

/-- The standard parameter `(w, s) ↦ (1, w)` is tempered. -/
@[simp]
theorem isTempered_standard [NeZero (Nat.card σ.range : k)] : (standard σ I).IsTempered := by
  rw [← isTempered_weilCocycle_iff, weilCocycle_standard]
  exact CrossedCocycle.isTempered_one

section Conj

variable [SeparatelyContinuousMul (LGroup σ k)]

/-- Conjugation of an admissible parameter by a point `g` of `G` is the gauge action of `g` on its
crossed cocycle. -/
theorem weilCocycle_smul (x : (rightHom : LGroup σ k →* W).ker) (φ : AdmissibleParameter σ I) :
    (x • φ).weilCocycle = (x : LGroup σ k).left • φ.weilCocycle := by
  have hx : (x : LGroup σ k).right = 1 := x.property
  ext1 w
  simp [hx, mul_assoc, CrossedCocycle.smul_apply]

/-- Conjugate admissible parameters are simultaneously tempered. -/
@[simp]
theorem isTempered_smul_iff (x : (rightHom : LGroup σ k →* W).ker) (φ : AdmissibleParameter σ I) :
    (x • φ).IsTempered ↔ φ.IsTempered := by
  have : SeparatelyContinuousMul (WithConv (H →ₐ[k] k)) :=
    isEmbedding_inl.isInducing.separatelyContinuousMul (inl : _ →* LGroup σ k)
  rw [← isTempered_weilCocycle_iff, weilCocycle_smul]
  refine CrossedCocycle.isTempered_smul_iff_of_finite_range ?_ _
  exact finite_range_pointsAction (by simpa using (σ.range : Set (Aut H)).toFinite) k

end Conj

end AdmissibleParameter

namespace AdmissibleParameterClass

variable [SeparatelyContinuousMul (LGroup σ k)]

/-- A conjugacy class of admissible parameters is **tempered** if its members are. -/
def IsTempered : AdmissibleParameterClass σ I → Prop :=
  MulAction.orbitRelQuotientLift AdmissibleParameter.IsTempered fun x φ ↦
    propext (φ.isTempered_smul_iff x)

@[simp]
theorem isTempered_mk (φ : AdmissibleParameter σ I) :
    IsTempered (Quotient.mk _ φ) ↔ φ.IsTempered :=
  (MulAction.orbitRelQuotientLift_mk (f := AdmissibleParameter.IsTempered) φ).to_iff

end AdmissibleParameterClass

end TauCeti.Langlands
