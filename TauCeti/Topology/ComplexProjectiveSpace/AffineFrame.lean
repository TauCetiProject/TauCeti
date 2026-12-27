/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.VectorBundle.Constructions
public import TauCeti.Topology.Algebra.Module.ModuleTopology
public import TauCeti.Topology.ComplexProjectiveSpace.Charts
public import TauCeti.Topology.ComplexProjectiveSpace.Grassmannian
public import TauCeti.Topology.Grassmannian.Tautological
import TauCeti.Topology.FiberBundle.Pullback

/-!
# The affine frames of the tautological line bundle

The tautological line bundle `O(-1)` over `CPⁿ` has the line `ℂ ∙ v` as its fibre over `[v]`. It is
the pullback `TauCeti.ComplexProjectiveSpace.tautologicalLine n` of the tautological bundle over
`Gr₁(ℂⁿ⁺¹)`. Over the affine open set where the `k`-th homogeneous coordinate does not vanish, it
has the frame given at the point `[v]`, `v k = 1`, by the vector `v` itself
(`TauCeti.ComplexProjectiveSpace.affineFrame`). This frame is continuous
(`TauCeti.ComplexProjectiveSpace.continuous_mk_affineFrame`).

## Main definitions

* `TauCeti.ComplexProjectiveSpace.tautologicalLine n`: the tautological line bundle over `CPⁿ`.
* `TauCeti.ComplexProjectiveSpace.affineFrame k z h`: the frame of its fibre over the point with
  affine coordinates `z` in the `k`-th chart.

## Main results

* `TauCeti.ComplexProjectiveSpace.continuous_mk_affineFrame`: the affine frames are continuous.
* `TauCeti.ComplexProjectiveSpace.mk_affineFrame_eq_mk_affineFrame`: vectors in different affine
  frames agree when they are the same vector of `ℂⁿ⁺¹`.

## References

* J. W. Milnor and J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton University Press (1974), §14.
-/

public section

noncomputable section

open Bundle Module

namespace TauCeti.ComplexProjectiveSpace

variable {n : ℕ}

variable (n) in
/-- The **tautological line bundle** `O(-1)` over `CPⁿ`: its fibre over `[v]` is the line `ℂ ∙ v`.
It is the pullback of the tautological bundle along `CPⁿ ≃ₜ Gr₁(ℂⁿ⁺¹)`. -/
abbrev tautologicalLine : ComplexProjectiveSpace n → Type :=
  (homeomorphFiniteGrassmannian n).toContinuousMap *ᵖ (finiteGrassmannian.Tautological ℂ 1 (n + 1))

/-- The affine vector `v`, `v k = 1`, spans the line of the point with the same affine
coordinates. -/
theorem frameSpan_ofNeZero_affineVector (k : Fin (n + 1)) (z : Fin n → ℂ) :
    finiteGrassmannian.frameSpan (finiteFullRankFrame.ofNeZero
      ⟨WithLp.ofLp (affineVector k z), by simpa using affineVector_ne_zero k z⟩) =
      homeomorphFiniteGrassmannian n (affineParam k z) := by
  refine Subtype.ext ?_
  have h : IsUnit ((‖affineVector k z‖⁻¹ : ℝ) : ℂ) := by simpa using affineVector_ne_zero k z
  simp [affineParam_def, coe_affineUnitVector_apply, finiteGrassmannian.coe_frameSpan,
    ← Complex.coe_smul, Submodule.span_singleton_smul_eq h, -Complex.ofReal_inv]

/-- The frame of the tautological line over the point `p` with affine coordinates `z` in the `k`-th
chart. The coordinate `v` is sent to the multiple `v 0 • w` of the vector `w` with `k`-th coordinate
`1` and other coordinates `z`. The point is a parameter, with a proof that its coordinates are `z`,
so that frames in different charts lie in the same fibre. -/
def affineFrame (k : Fin (n + 1)) (z : Fin n → ℂ) {p : ComplexProjectiveSpace n}
    (h : affineParam k z = p) : (Fin 1 → ℂ) ≃L[ℂ]
      finiteGrassmannian.Tautological ℂ 1 (n + 1) (homeomorphFiniteGrassmannian n p) :=
  LinearEquiv.toContinuousLinearEquivOfIsModuleTopology
    (finiteGrassmannian.frameBasis _ ((frameSpan_ofNeZero_affineVector k z).trans
      (congrArg _ h))).equivFun.symm

/-- As a vector of `ℂⁿ⁺¹`, the image of `v` in the affine frame is `v 0 • affineVector k z`. -/
@[simp]
theorem coe_affineFrame_apply (k : Fin (n + 1)) (z : Fin n → ℂ) {p : ComplexProjectiveSpace n}
    (h : affineParam k z = p) (v : Fin 1 → ℂ) :
    (affineFrame k z h v : EuclideanSpace ℂ (Fin (n + 1))) = v 0 • affineVector k z := by
  simp [affineFrame, Basis.equivFun_symm_apply]

/-- Two vectors of the pullback of the tautological line bundle along a map `f : B → CPⁿ`, given by
coordinates in affine frames, agree when they are the same vector of `ℂⁿ⁺¹` over the same point. -/
theorem mk_affineFrame_eq_mk_affineFrame {B : Type*} {f : B → ComplexProjectiveSpace n}
    {k l : Fin (n + 1)} {z w : Fin n → ℂ} {b b' : B} (h : affineParam k z = f b)
    (h' : affineParam l w = f b') (hb : b = b') {v v' : Fin 1 → ℂ}
    (hv : v 0 • affineVector k z = v' 0 • affineVector l w) :
    TotalSpace.mk' (Fin 1 → ℂ) (E := f *ᵖ (tautologicalLine n)) b (affineFrame k z h v) =
      TotalSpace.mk' (Fin 1 → ℂ) (E := f *ᵖ (tautologicalLine n)) b' (affineFrame l w h' v') := by
  subst hb
  -- The fibre of `f *ᵖ tautologicalLine n` over `b` is by definition a subspace of `ℂⁿ⁺¹`, the line
  -- of `f b`. The types of the vectors depend on this, so it is not a rewriting step.
  refine congrArg _ (Subtype.ext ?_)
  rw [coe_affineFrame_apply, coe_affineFrame_apply, hv]

/-- The affine frames of the tautological line bundle are continuous, also in the pullback along a
map `f : B → CPⁿ`: for points `p x` of `B` whose images have the affine coordinates `z x`, with `p`
and `z` continuous, the vector over `p x` with coordinate `v` in the affine frame depends
continuously on `x` and `v`. -/
theorem continuous_mk_affineFrame {X B : Type*} [TopologicalSpace X] [TopologicalSpace B]
    {f : B → ComplexProjectiveSpace n} (k : Fin (n + 1)) {z : X → Fin n → ℂ} (hz : Continuous z)
    {p : X → B} (hp : Continuous p) (h : ∀ x, affineParam k (z x) = f (p x)) :
    Continuous fun q : X × (Fin 1 → ℂ) ↦
      TotalSpace.mk' (Fin 1 → ℂ) (E := f *ᵖ (tautologicalLine n)) (p q.1)
        (affineFrame k _ (h q.1) q.2) := by
  have hfp : Continuous fun x ↦ f (p x) := ((continuous_affineParam k).comp hz).congr h
  -- A vector of a pullback is by definition a vector of the original bundle, so both lifts keep the
  -- vector and only move its base point. Since the types depend on the base point, this is not a
  -- rewriting step. It remains to see that the underlying vector of `ℂⁿ⁺¹` is continuous.
  refine Pullback.continuous_iff.2 ⟨hp.comp continuous_fst, Pullback.continuous_iff.2
    ⟨hfp.comp continuous_fst, (isEmbedding_totalSpace_range _ _).continuous_iff.2 <|
      ((homeomorphFiniteGrassmannian n).continuous.comp (hfp.comp continuous_fst)).prodMk ?_⟩⟩
  refine (((continuous_apply 0).comp continuous_snd).smul
    (((continuous_affineVector k).comp hz).comp continuous_fst)).congr fun q ↦ ?_
  exact (coe_affineFrame_apply k _ (h q.1) q.2).symm

end TauCeti.ComplexProjectiveSpace
