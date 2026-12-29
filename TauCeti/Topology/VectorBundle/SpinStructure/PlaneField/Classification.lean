/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.SpinStructure.PlaneField.Spinor
import TauCeti.Geometry.Manifold.CoordinateBall
import TauCeti.Geometry.Manifold.ModelTransport.Homeomorph
import TauCeti.Geometry.Manifold.VectorBundle.Section.Nonvanishing.Extension
import TauCeti.Topology.VectorBundle.SpinStructure.PlaneField.Orientation

/-!
# Turaev's classification of `Spinᶜ` structures by vector fields

Let `E → X` be an oriented rank-three real vector bundle with fibre inner products over a compact
Hausdorff three-manifold without boundary, such as the tangent bundle of a closed oriented
Riemannian three-manifold. Only the topology of `X` is used: its charts need not be smoothly
compatible. The map `TauCeti.VectorFieldClass.toSpinCIsoClass` from Turaev's classes of nowhere
vanishing sections of `E` to the isomorphism classes of `Spinᶜ` structures is injective
(`TauCeti.VectorFieldClass.toSpinCIsoClass_injective`). With
`TauCeti.VectorFieldClass.range_toSpinCIsoClass` this gives a bijection onto the classes of `Spinᶜ`
structures inducing the given orientation (`TauCeti.VectorFieldClass.toSpinCIsoClassEquiv`).

**Injectivity.** If two nowhere vanishing sections have equivalent `Spinᶜ` structures, both are
vector fields of spinor fields without zeros of a single `Spinᶜ` structure `𝔱`
(`TauCeti.SpinCStructure.nonempty_vectorFieldSpinCStructure_equiv_iff`). The spinor bundle of `𝔱`
has real rank four, more than the dimension of `X`. So the two spinor fields are joined by a finite
chain of spinor fields without zeros, each agreeing with the next outside an embedded open
three-ball (`TauCeti.reflTransGen_exists_forall_notMem_eq_of_finrank_lt`). The vector fields of this
chain are successively homologous.

This argument constructs the homology directly from the equivalence of `Spinᶜ` structures. It uses
neither a cell structure on `X` nor obstruction theory.

## Main definitions

* `TauCeti.VectorFieldClass.toSpinCIsoClassEquiv`: the bijection between the classes of nowhere
  vanishing sections and the classes of `Spinᶜ` structures inducing the given orientation.

## Main results

* `TauCeti.VectorFieldClass.mk_vectorField_eq_mk_vectorField`: the vector fields of any two spinor
  fields without zeros of one `Spinᶜ` structure have the same class.
* `TauCeti.VectorFieldClass.toSpinCIsoClass_injective`: vector fields with equivalent `Spinᶜ`
  structures have the same class.

## References

* V. Turaev, *Torsion invariants of `Spinᶜ`-structures on 3-manifolds*, Mathematical Research
  Letters 4, 679–695.
* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, arXiv:math/0101206, Section 2.6.
-/

public section

noncomputable section

open Bundle Metric Module Set

namespace TauCeti.VectorFieldClass

/-- The Euclidean space `ℝ³`. -/
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E' H) [I.Boundaryless] [ChartedSpace H X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

include I in
/-- **The vector fields of the spinor fields of a `Spinᶜ` structure are homologous.** Let `𝔱` be a
`Spinᶜ` structure of rank three over a compact Hausdorff three-manifold without boundary. The vector
fields of any two continuous spinor fields of `𝔱` without zeros have the same class. -/
theorem mk_vectorField_eq_mk_vectorField {E : X → Type*} [∀ x, NormedAddCommGroup (E x)]
    [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
    [VectorBundle ℝ F E] (hE' : finrank ℝ E' = 3) {t : SpinCStructure F E 3}
    {ψ ψ' : ∀ x, t.ThreeSpinorBundle x}
    (hψ : Continuous fun x ↦ (⟨x, ψ x⟩ : TotalSpace ThreeSpinor t.ThreeSpinorBundle))
    (hψ₀ : ∀ x, ψ x ≠ 0)
    (hψ' : Continuous fun x ↦ (⟨x, ψ' x⟩ : TotalSpace ThreeSpinor t.ThreeSpinorBundle))
    (hψ'₀ : ∀ x, ψ' x ≠ 0) :
    mk (SpinCStructure.continuous_vectorField hψ)
        (fun x ↦ SpinCStructure.vectorField_eq_zero_iff.not.2 (hψ₀ x)) =
      mk (SpinCStructure.continuous_vectorField hψ')
        (fun x ↦ SpinCStructure.vectorField_eq_zero_iff.not.2 (hψ'₀ x)) := by
  have : FiniteDimensional ℝ E' := Module.finite_of_finrank_pos (by omega)
  let _ : ChartedSpace E' X := I.toHomeomorph.chartedSpaceComp X
  -- Cover `X` by embedded open three-balls.
  choose φ hφ hU _ hφx using fun x : X ↦ isOpen_univ.exists_isEmbedding_closedBall
    (ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (E := ℝ³) (F := E') (by simp [hE'])) (mem_univ x)
  have hcover : ⋃ x, φ x '' {v | ‖(v : ℝ³)‖ < 1} = univ :=
    iUnion_eq_univ_iff.2 fun x ↦ ⟨x, _, by simp, hφx x⟩
  have h := reflTransGen_exists_forall_notMem_eq_of_finrank_lt I (F := ThreeSpinor)
    (V := t.ThreeSpinorBundle) (by rw [ThreeSpinor.finrank_eq_four]; omega) hU hcover
    ⟨ψ, hψ, hψ₀⟩ ⟨ψ', hψ', hψ'₀⟩
  -- The class of the vector field is constant along the chain of spinor fields.
  let c (ρ : {ρ : ∀ x, t.ThreeSpinorBundle x // Continuous (fun x ↦
      (⟨x, ρ x⟩ : TotalSpace ThreeSpinor t.ThreeSpinorBundle)) ∧ ∀ x, ρ x ≠ 0}) :
      VectorFieldClass F E :=
    mk (SpinCStructure.continuous_vectorField ρ.property.1)
      fun x ↦ SpinCStructure.vectorField_eq_zero_iff.not.2 (ρ.property.2 x)
  have hc : Relation.ReflTransGen Eq (c ⟨ψ, hψ, hψ₀⟩) (c ⟨ψ', hψ', hψ'₀⟩) :=
    h.lift c fun ρ ρ' ⟨x, hx⟩ ↦ mk_eq_mk_of_forall_notMem_iUnion_ball (ι := Unit)
      (fun _ ↦ hφ x) (fun _ ↦ hU x) Subsingleton.pairwise _ _ _ _ fun y hy ↦
        SpinCStructure.vectorField_congr (hx y (by simpa using hy))
  rwa [Relation.reflTransGen_eq_self] at hc

variable {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContinuousFiberNorm F E] (s : VectorBundleOrientation F E (Fin 3))
  (o : Orientation ℝ ℝ³ (Fin 3))

include I in
/-- **Vector fields with equivalent `Spinᶜ` structures are homologous.** Let `E` be an oriented
rank-three bundle over a compact Hausdorff three-manifold without boundary, such as the tangent
bundle of a closed oriented three-manifold. Two classes of nowhere vanishing sections of `E` with
the same class of `Spinᶜ` structures are equal. -/
theorem toSpinCIsoClass_injective (hE' : finrank ℝ E' = 3) (hF : finrank ℝ F = 3) :
    Function.Injective (toSpinCIsoClass s o hF : VectorFieldClass F E → _) := by
  intro v w h
  induction v using VectorFieldClass.ind with | mk V hV hV₀ =>
  induction w using VectorFieldClass.ind with | mk W hW hW₀ =>
  rw [toSpinCIsoClass_mk, toSpinCIsoClass_mk, OrthonormalFrameLift.IsoClass.mk_eq_mk_iff] at h
  have hs := OrthonormalFrameBundle.fiberOrientation_vectorFieldSpinCStructure s o hW hW₀ hF
  -- `V` and `W` are vector fields of spinor fields of the `Spinᶜ` structure of `W`.
  obtain ⟨ψ, hψ, rfl⟩ :=
    (SpinCStructure.nonempty_vectorFieldSpinCStructure_equiv_iff hV hV₀ hF hs).1 h
  -- `W` cannot be substituted by the vector field of `ψ'`, whose type depends on `W`.
  obtain ⟨ψ', hψ', hW'⟩ :=
    (SpinCStructure.nonempty_vectorFieldSpinCStructure_equiv_iff hW hW₀ hF hs).1 ⟨.refl _⟩
  have hψ₀ (x : X) : ψ x ≠ 0 := SpinCStructure.vectorField_eq_zero_iff.not.1 (hV₀ x)
  have hψ'₀ (x : X) : ψ' x ≠ 0 :=
    SpinCStructure.vectorField_eq_zero_iff.not.1 ((congrFun hW' x).trans_ne (hW₀ x))
  refine (mk_vectorField_eq_mk_vectorField I hE' hψ hψ₀ hψ' hψ'₀).trans ?_
  simp only [hW']

/-- **Turaev's classification of `Spinᶜ` structures.** Let `E` be an oriented rank-three bundle over
a compact Hausdorff three-manifold without boundary, such as the tangent bundle of a closed oriented
three-manifold. The map sending a nowhere vanishing section `V` to its `Spinᶜ` structure is a
bijection from the classes of nowhere vanishing sections of `E` to the isomorphism classes of
`Spinᶜ` structures inducing the given orientation. -/
def toSpinCIsoClassEquiv (hE' : finrank ℝ E' = 3) (hF : finrank ℝ F = 3) :
    VectorFieldClass F E ≃ {c : SpinCStructure.IsoClass F E 3 //
      c.fiberOrientation SpinCStructure.det_toSpecialOrthogonal_pos o = s} :=
  .ofBijective
    (fun v ↦ ⟨toSpinCIsoClass s o hF v, funext (fiberOrientation_toSpinCIsoClass s o hF v)⟩)
    ⟨fun _ _ h ↦ toSpinCIsoClass_injective I s o hE' hF (congrArg Subtype.val h), fun c ↦
      let ⟨v, hv⟩ := (range_toSpinCIsoClass I s o hE'.le hF).ge (congrFun c.property)
      ⟨v, Subtype.ext hv⟩⟩

/-- The `Spinᶜ` structure corresponding to a class of vector fields under Turaev's classification is
`TauCeti.VectorFieldClass.toSpinCIsoClass`. -/
@[simp]
theorem coe_toSpinCIsoClassEquiv (hE' : finrank ℝ E' = 3) (hF : finrank ℝ F = 3)
    (v : VectorFieldClass F E) :
    (toSpinCIsoClassEquiv I s o hE' hF v : SpinCStructure.IsoClass F E 3) =
      toSpinCIsoClass s o hF v :=
  (rfl)

/-- The class of vector fields corresponding to a `Spinᶜ` structure has that `Spinᶜ` structure. -/
@[simp]
theorem toSpinCIsoClass_toSpinCIsoClassEquiv_symm (hE' : finrank ℝ E' = 3) (hF : finrank ℝ F = 3)
    (c : {c : SpinCStructure.IsoClass F E 3 //
      c.fiberOrientation SpinCStructure.det_toSpecialOrthogonal_pos o = s}) :
    toSpinCIsoClass s o hF ((toSpinCIsoClassEquiv I s o hE' hF).symm c) = c :=
  congrArg Subtype.val ((toSpinCIsoClassEquiv I s o hE' hF).apply_symm_apply c)

end TauCeti.VectorFieldClass
