/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Compactness.Paracompact
public import TauCeti.Topology.VectorBundle.Section.Turaev
public import TauCeti.Topology.VectorBundle.SpinStructure.IsoClass
public import TauCeti.Topology.VectorBundle.SpinStructure.PlaneField.Basic
import TauCeti.Topology.VectorBundle.SpinStructure.Descent
import TauCeti.Topology.VectorBundle.SpinStructure.PlaneField.Homotopy
import TauCeti.Topology.VectorBundle.SpinStructure.PlaneField.Orientation

/-!
# The `Spinᶜ` structure of a class of vector fields

Let `E → X` be an oriented rank-three real vector bundle with fibre inner products, such as the
tangent bundle of a closed oriented Riemannian three-manifold. Nowhere vanishing sections `V` and
`W` which are homologous in Turaev's sense (`TauCeti.HomologousOffBall`), that is, homotopic
through sections without zeros outside an embedded open three-ball, have equivalent `Spinᶜ`
structures
(`TauCeti.OrthonormalFrameBundle.nonempty_vectorFieldSpinCStructure_equiv_of_homologousOffBall`):
by homotopy invariance the two structures agree outside the ball
(`nonempty_pullback_vectorFieldSpinCStructure_equiv_of_nonvanishingHomotopicOn`),
and `Spinᶜ` structures which agree outside a ball of dimension at least three are equivalent
(`TauCeti.SpinCStructure.nonempty_equiv_of_nonempty_pullback_compl_ball_equiv`). So `V ↦ 𝔰(V)`
descends to a map `TauCeti.VectorFieldClass.toSpinCIsoClass` from the classes of nowhere vanishing
sections (`TauCeti.VectorFieldClass`) to the isomorphism classes of `Spinᶜ` structures.

## Main definitions

* `TauCeti.VectorFieldClass.toSpinCIsoClass`: the class of the `Spinᶜ` structure `𝔰(V)`, as a
  function of the class of `V`.

## Main results

* `TauCeti.OrthonormalFrameBundle.nonempty_vectorFieldSpinCStructure_equiv_of_homologousOffBall`:
  homologous vector fields have equivalent `Spinᶜ` structures.
* `TauCeti.VectorFieldClass.fiberOrientation_toSpinCIsoClass`: the `Spinᶜ` structures of vector
  fields induce the given orientation.
* `TauCeti.VectorFieldClass.pullback_toSpinCIsoClass_mk_eq`: vector fields homotopic over a set `A`
  have the same `Spinᶜ` structure after pullback along every map with values in `A`.

## References

* V. Turaev, *Torsion invariants of `Spinᶜ`-structures on 3-manifolds*, Mathematical Research
  Letters 4, 679–695.
* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, arXiv:math/0101206, Section 2.6.
-/

public section

noncomputable section

open Bundle Metric Module Set Topology

namespace TauCeti

/-- The Euclidean space `ℝ³`. -/
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

section SpinC

variable {X : Type*} [TopologicalSpace X] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContinuousFiberNorm F E] [T2Space X] [ParacompactSpace X]
  (s : VectorBundleOrientation F E (Fin 3)) (o : Orientation ℝ ℝ³ (Fin 3)) {V W : ∀ x, E x}

/-- **Homologous vector fields have equivalent `Spinᶜ` structures.** Let `V` and `W` be continuous
nowhere vanishing sections of an oriented rank-three bundle over a paracompact Hausdorff space,
homotopic through sections without zeros outside an embedded open three-ball. Then the `Spinᶜ`
structures of `V` and `W` are equivalent. -/
theorem OrthonormalFrameBundle.nonempty_vectorFieldSpinCStructure_equiv_of_homologousOffBall
    (hV : Continuous fun x ↦ (⟨x, V x⟩ : TotalSpace F E)) (hV₀ : ∀ x, V x ≠ 0)
    (hW : Continuous fun x ↦ (⟨x, W x⟩ : TotalSpace F E)) (hW₀ : ∀ x, W x ≠ 0)
    (hF : finrank ℝ F = 3) (h : HomologousOffBall F V W) :
    Nonempty ((vectorFieldSpinCStructure s o hV hV₀ hF).Equiv
      (vectorFieldSpinCStructure s o hW hW₀ hF)) := by
  obtain ⟨φ, hφ, hU, h⟩ := (homologousOffBall_iff F).1 h
  have : ParacompactSpace ((φ '' {x | ‖(x : ℝ³)‖ < 1})ᶜ : Set X) :=
    hU.isClosed_compl.isClosedEmbedding_subtypeVal.paracompactSpace
  exact SpinCStructure.nonempty_equiv_of_nonempty_pullback_compl_ball_equiv (by simp) hφ hU
    (nonempty_pullback_vectorFieldSpinCStructure_equiv_of_nonvanishingHomotopicOn s o hV hV₀ hW hW₀
      hF h)

namespace VectorFieldClass

/-- **The `Spinᶜ` structure of a class of vector fields**: the isomorphism class of the `Spinᶜ`
structure `𝔰(V)` (`TauCeti.OrthonormalFrameBundle.vectorFieldSpinCStructure`), as a function of the
class of the nowhere vanishing section `V` under Turaev's homology relation. -/
def toSpinCIsoClass (hF : finrank ℝ F = 3) (c : VectorFieldClass F E) :
    SpinCStructure.IsoClass F E 3 :=
  c.lift (fun _ hV hV₀ ↦ OrthonormalFrameLift.IsoClass.mk
      (OrthonormalFrameBundle.vectorFieldSpinCStructure s o hV hV₀ hF))
    fun _ _ hV hV₀ hW hW₀ h ↦ OrthonormalFrameLift.IsoClass.mk_eq_mk_iff.2 <|
      OrthonormalFrameBundle.nonempty_vectorFieldSpinCStructure_equiv_of_homologousOffBall s o
        hV hV₀ hW hW₀ hF h

@[simp]
theorem toSpinCIsoClass_mk (hF : finrank ℝ F = 3)
    (hV : Continuous fun x ↦ (⟨x, V x⟩ : TotalSpace F E)) (hV₀ : ∀ x, V x ≠ 0) :
    toSpinCIsoClass s o hF (mk hV hV₀) = OrthonormalFrameLift.IsoClass.mk
      (OrthonormalFrameBundle.vectorFieldSpinCStructure s o hV hV₀ hF) :=
  lift_mk ..

/-- The `Spinᶜ` structures of vector fields induce the given orientation of `E`. -/
@[simp]
theorem fiberOrientation_toSpinCIsoClass (hF : finrank ℝ F = 3) (c : VectorFieldClass F E)
    (x : X) : (toSpinCIsoClass s o hF c).fiberOrientation
      SpinCStructure.det_toSpecialOrthogonal_pos o x = s x := by
  induction c using VectorFieldClass.ind with
  | mk V hV hV₀ =>
    rw [toSpinCIsoClass_mk, OrthonormalFrameLift.IsoClass.fiberOrientation_mk]
    exact OrthonormalFrameBundle.fiberOrientation_vectorFieldSpinCStructure s o hV hV₀ hF x

/-- **Vector fields homotopic over a set have the same `Spinᶜ` structure on every space over it.**
Let `V` and `W` be continuous nowhere vanishing sections, homotopic through sections without zeros
over `A ⊆ X`, and let `f : Y → X` be a continuous map from a paracompact R₁ space with values
in `A`. Then the pullbacks along `f` of the classes of the `Spinᶜ` structures of `V` and `W`
agree. -/
theorem pullback_toSpinCIsoClass_mk_eq {Y : Type*} [TopologicalSpace Y] [R1Space Y]
    [ParacompactSpace Y] {K : Type*} [FunLike K Y X] [ContinuousMapClass K Y X]
    (hF : finrank ℝ F = 3) (f : K) {A : Set X} (hf : ∀ y, f y ∈ A)
    {hV : Continuous fun x ↦ (⟨x, V x⟩ : TotalSpace F E)} {hV₀ : ∀ x, V x ≠ 0}
    {hW : Continuous fun x ↦ (⟨x, W x⟩ : TotalSpace F E)} {hW₀ : ∀ x, W x ≠ 0}
    (h : NonvanishingHomotopicOn F A V W) :
    (toSpinCIsoClass s o hF (mk hV hV₀)).pullback f =
      (toSpinCIsoClass s o hF (mk hW hW₀)).pullback f := by
  let g : C(Y, X) := ⟨f, map_continuous f⟩
  have hV' := Pullback.continuous_section_comp hV g.continuous
  have hW' := Pullback.continuous_section_comp hW g.continuous
  have h' := h.pullback g.continuous
  rw [show g ⁻¹' A = univ from eq_univ_of_forall hf] at h'
  obtain ⟨φ⟩ := OrthonormalFrameBundle.nonempty_vectorFieldSpinCStructure_pullback_equiv s o hF g
    hV hV₀ hV' (fun y ↦ hV₀ (g y)) fun _ ↦ rfl
  obtain ⟨ψ⟩ := OrthonormalFrameBundle.nonempty_vectorFieldSpinCStructure_pullback_equiv s o hF g
    hW hW₀ hW' (fun y ↦ hW₀ (g y)) fun _ ↦ rfl
  obtain ⟨χ⟩ :=
    OrthonormalFrameBundle.nonempty_vectorFieldSpinCStructure_equiv_of_nonvanishingHomotopicOn
      (s.pullback g) o hV' (fun y ↦ hV₀ (g y)) hW' (fun y ↦ hW₀ (g y)) hF h'
  rw [toSpinCIsoClass_mk, toSpinCIsoClass_mk, OrthonormalFrameLift.IsoClass.pullback_mk,
    OrthonormalFrameLift.IsoClass.pullback_mk]
  exact OrthonormalFrameLift.IsoClass.mk_eq_mk_iff.2 ⟨φ.symm.trans (χ.trans ψ)⟩

end VectorFieldClass

end SpinC

end TauCeti
