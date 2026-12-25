/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Compactness.Paracompact
public import TauCeti.Analysis.InnerProductSpace.Euclidean.Space
public import TauCeti.Topology.FiberBundle.Principal.Trivialization.Basic
public import TauCeti.Topology.VectorBundle.OrthonormalFrame.Lift.Orientation
public import TauCeti.Topology.VectorBundle.Riemannian.Hermitian
public import TauCeti.Topology.VectorBundle.SpinStructure.Basic
import Mathlib.Analysis.Normed.Module.Connected
import TauCeti.Topology.FiberBundle.Trivialization
import TauCeti.Topology.VectorBundle.Associated.Circle.BallExtension
import TauCeti.Topology.VectorBundle.Associated.Circle.Homotopy
import TauCeti.Topology.VectorBundle.OrthonormalFrame.Lift.Orientation.Continuous
import TauCeti.Topology.VectorBundle.SpinStructure.Twist.Transitive

/-!
# `Spinᶜ` structures determined by their restrictions

Let `s` and `t` be `Spinᶜ` structures on a real vector bundle `V → X` which induce the same
orientation. They differ by a twist by a principal `U(1)`-bundle `L`
(`TauCeti.SpinCStructure.exists_twist_equiv_iff_fiberOrientation_eq`), and are equivalent exactly
when `L` is trivial (`TauCeti.SpinCStructure.nonempty_twist_equiv_self_iff`). Hence if the pullbacks
of `s` and `t` along a map `f : Y → X` are equivalent and only trivial circle bundles on `X` become
trivial over `Y`, then `s` and `t` are equivalent
(`TauCeti.SpinCStructure.nonempty_equiv_of_nonempty_pullback_equiv`). This file applies this to two
subspaces which meet every component, over which the induced orientations then agree everywhere.

* **A time slice of a cylinder.** For `X` paracompact and R₁, two `Spinᶜ` structures over `X × I`
  which are equivalent over one slice `X × {t₀}` are equivalent
  (`TauCeti.SpinCStructure.nonempty_equiv_of_nonempty_pullback_slice_equiv`).
* **The complement of a ball.** For `X` Hausdorff, two `Spinᶜ` structures over `X` which are
  equivalent outside an embedded open ball of dimension at least three are equivalent
  (`TauCeti.SpinCStructure.nonempty_equiv_of_nonempty_pullback_compl_ball_equiv`). The dimension
  matters: on the two-sphere, any two `Spinᶜ` structures with the same orientation are equivalent
  outside a disc, but they need not be equivalent.

## Main results

* `TauCeti.SpinCStructure.nonempty_equiv_of_nonempty_pullback_equiv`: descent of equivalences along
  a map which detects trivial circle bundles.
* `TauCeti.SpinCStructure.nonempty_equiv_of_nonempty_pullback_slice_equiv`: the case of a time slice
  of a cylinder.
* `TauCeti.SpinCStructure.nonempty_equiv_of_nonempty_pullback_compl_ball_equiv`: the case of the
  complement of a ball.

## References

* H. B. Lawson, M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989, Appendix D.
-/

public section

open Bundle CliffordAlgebra Metric Module Set Topology TauCeti.PrincipalBundle
open scoped unitInterval

namespace TauCeti.SpinCStructure

variable {X : Type*} [TopologicalSpace X] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {n : ℕ} [NeZero n]

section Descent

variable {V : X → Type} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContinuousFiberNorm F V] {s t : SpinCStructure F V n}

omit [NormedAddCommGroup F] [NormedSpace ℝ F] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContinuousFiberNorm F V] in
/-- If the pullbacks of `s` and `t` along `f` are equivalent, then `s` and `t` induce the same
orientation of the fibres over the image of `f`. -/
private theorem fiberOrientation_eq_of_nonempty_pullback_equiv
    (o : Orientation ℝ (EuclideanSpace ℝ (Fin n)) (Fin n)) {Y : Type*} [TopologicalSpace Y]
    (f : C(Y, X)) (hst : Nonempty ((s.pullback f).Equiv (t.pullback f))) (y : Y) :
    s.fiberOrientation o (f y) = t.fiberOrientation o (f y) := by
  obtain ⟨φ⟩ := hst
  rw [← s.fiberOrientation_pullback det_toSpecialOrthogonal_pos f,
    ← t.fiberOrientation_pullback det_toSpecialOrthogonal_pos f,
    φ.fiberOrientation_eq det_toSpecialOrthogonal_pos]

/-- **Equivalences of `Spinᶜ` structures descend along maps which detect trivial circle bundles.**
Let `s` and `t` be `Spinᶜ` structures over `X` inducing the same orientation, and `f : Y → X` a
continuous map such that a principal `U(1)`-bundle over `X` is trivial when its pullback to `Y`
is. If the pullbacks of `s` and `t` along `f` are equivalent, then so are `s` and `t`. -/
theorem nonempty_equiv_of_nonempty_pullback_equiv
    (o : Orientation ℝ (EuclideanSpace ℝ (Fin n)) (Fin n))
    (h : ∀ x, s.fiberOrientation o x = t.fiberOrientation o x)
    {Y : Type*} [TopologicalSpace Y] (f : C(Y, X))
    (hf : ∀ (L : X → Type) [TopologicalSpace (TotalSpace Circle L)] [∀ x, TopologicalSpace (L x)]
      [FiberBundle Circle L] [∀ x, MulAction Circleᵐᵒᵖ (L x)] [PrincipalBundle Circle L],
      Nonempty (GlobalTrivialization Circle ((f : Y → X) *ᵖ L)) →
        Nonempty (GlobalTrivialization Circle L))
    (hst : Nonempty ((s.pullback f).Equiv (t.pullback f))) : Nonempty (s.Equiv t) := by
  obtain ⟨L, _, _, _, _, _, ⟨ψ⟩⟩ := (exists_twist_equiv_iff_fiberOrientation_eq s t o).2 h
  obtain ⟨φ⟩ := hst
  have := nonempty_fiber_of_nonempty Circle L
  -- Over `Y`, the twist of `s` by `L` is equivalent to `s`, so `L` is trivial there.
  have hL : Nonempty (GlobalTrivialization Circle ((f : Y → X) *ᵖ L)) :=
    (nonempty_twist_equiv_self_iff ((f : Y → X) *ᵖ L) (s.pullback f)).1
      ⟨(s.twistPullbackEquiv _ _ _ _ _ f).trans ((ψ.pullback f).trans φ.symm)⟩
  obtain ⟨χ⟩ := (nonempty_twist_equiv_self_iff L s).2 (hf L hL)
  exact ⟨χ.symm.trans ψ⟩

/-- **`Spinᶜ` structures equivalent outside a ball are equivalent**, in dimension at least three.
Let `X` be Hausdorff and let `φ` embed the closed unit ball of a real normed space of finite
dimension at least three in `X`, with the open unit ball going to an open set `U`. Two `Spinᶜ`
structures over `X` whose restrictions to the complement of `U` are equivalent are equivalent. -/
theorem nonempty_equiv_of_nonempty_pullback_compl_ball_equiv [T2Space X]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (hE : 2 < finrank ℝ E)
    {φ : closedBall (0 : E) 1 → X} (hφ : IsEmbedding φ) (hU : IsOpen (φ '' {x | ‖(x : E)‖ < 1}))
    (hst : Nonempty ((s.pullback (⟨(↑), continuous_subtypeVal⟩ :
        C(((φ '' {x | ‖(x : E)‖ < 1})ᶜ : Set X), X))).Equiv
      (t.pullback (⟨(↑), continuous_subtypeVal⟩ :
        C(((φ '' {x | ‖(x : E)‖ < 1})ᶜ : Set X), X))))) :
    Nonempty (s.Equiv t) := by
  classical
  let o : Orientation ℝ (EuclideanSpace ℝ (Fin n)) (Fin n) :=
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.orientation
  -- The orientations agree outside `U`, hence also along the ball, which meets its complement.
  have h₀ (x) (hx : x ∈ (φ '' {x | ‖(x : E)‖ < 1})ᶜ) :
      s.fiberOrientation o x = t.fiberOrientation o x :=
    fiberOrientation_eq_of_nonempty_pullback_equiv o _ hst ⟨x, hx⟩
  have h (x : X) : s.fiberOrientation o x = t.fiberOrientation o x := by
    by_cases hx : x ∈ φ '' {x | ‖(x : E)‖ < 1}
    · have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
      have : PreconnectedSpace (closedBall (0 : E) 1) :=
        Subtype.preconnectedSpace isPreconnected_closedBall
      obtain ⟨v, hv⟩ := exists_norm_eq E zero_le_one
      let v' : closedBall (0 : E) 1 := ⟨v, mem_closedBall_zero_iff.2 hv.le⟩
      exact OrthonormalFrameLift.fiberOrientation_eq_of_isPreconnected det_toSpecialOrthogonal_pos
        det_toSpecialOrthogonal_pos o (isPreconnected_range hφ.continuous) (mem_range_self v')
        (image_subset_range φ _ hx) (h₀ _ (by simp [hφ.injective.mem_set_image, v', hv]))
    · exact h₀ x hx
  refine nonempty_equiv_of_nonempty_pullback_equiv o h _ (fun L _ _ _ _ _ ⟨T⟩ ↦ ?_) hst
  -- A section of `L` outside `U`, extended arbitrarily to a function on `X`.
  let r (x : X) : L x := if hx : x ∈ (φ '' {x | ‖(x : E)‖ < 1})ᶜ then T.sectionValue ⟨x, hx⟩
    else (FiberBundle.homeomorphAt Circle L x).symm 1
  have hr : ContinuousOn (fun x ↦ (⟨x, r x⟩ : TotalSpace Circle L))
      (φ '' {x | ‖(x : E)‖ < 1})ᶜ := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine ((Pullback.continuous_lift _ _ _).comp T.continuous_sectionValue).congr fun x ↦ ?_
    have hx : r x = T.sectionValue x := dite_eq_left x.property
    exact congrArg (TotalSpace.mk (x : X)) hx.symm
  obtain ⟨τ, hτ, -⟩ := exists_continuous_section_extension_ball hE hφ hU hr
  exact ⟨.ofSection τ hτ⟩

end Descent

section Cylinder

variable [R1Space X] [ParacompactSpace X] {V : X × I → Type} [∀ q, NormedAddCommGroup (V q)]
  [∀ q, InnerProductSpace ℝ (V q)] [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [VectorBundle ℝ F V] [ContinuousFiberNorm F V] {s t : SpinCStructure F V n}

/-- **`Spinᶜ` structures over a cylinder are determined by a time slice.** Let `X` be paracompact
and R₁. Two `Spinᶜ` structures over `X × I` whose restrictions to the slice `X × {t₀}` are
equivalent are equivalent. -/
theorem nonempty_equiv_of_nonempty_pullback_slice_equiv (t₀ : I)
    (hst : Nonempty ((s.pullback ((ContinuousMap.id X).prodMk (.const X t₀))).Equiv
      (t.pullback ((ContinuousMap.id X).prodMk (.const X t₀))))) :
    Nonempty (s.Equiv t) := by
  let o : Orientation ℝ (EuclideanSpace ℝ (Fin n)) (Fin n) :=
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.orientation
  -- The orientations agree over the slice, hence along each segment `{x} × I`.
  have h (q : X × I) : s.fiberOrientation o q = t.fiberOrientation o q :=
    OrthonormalFrameLift.fiberOrientation_eq_of_isPreconnected det_toSpecialOrthogonal_pos
      det_toSpecialOrthogonal_pos o (isPreconnected_range (Continuous.prodMk_right q.1))
      (mem_range_self t₀) (mem_range_self q.2)
      (fiberOrientation_eq_of_nonempty_pullback_equiv o _ hst q.1)
  refine nonempty_equiv_of_nonempty_pullback_equiv o h _ (fun L _ _ _ _ _ ⟨T⟩ ↦ ?_) hst
  obtain ⟨τ, hτ, -⟩ := exists_continuous_section_cylinder t₀ (s := T.sectionValue)
    ((Pullback.continuous_lift _ _ _).comp T.continuous_sectionValue)
  exact ⟨.ofSection τ hτ⟩

end Cylinder

end TauCeti.SpinCStructure
