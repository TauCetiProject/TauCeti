/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.SpinC.ThreeSpinor
public import TauCeti.Topology.FiberBundle.Associated.Section
public import TauCeti.Topology.VectorBundle.Associated.Basic
public import TauCeti.Topology.VectorBundle.SpinStructure.PlaneField.Turaev
public import Mathlib.Geometry.Manifold.IsManifold.Basic
import TauCeti.Topology.VectorBundle.Section.NowhereZero
import TauCeti.Topology.VectorBundle.SpinStructure.PlaneField.Reduction

/-!
# The vector field of a spinor field in rank three

Let `𝔱` be a `Spinᶜ` structure of an oriented rank-three real vector bundle `E → X` with fibre inner
products, such as the tangent bundle of an oriented Riemannian three-manifold, and let `P` be its
principal `Spinᶜ(3)`-bundle. A section `ψ` of the spinor bundle `P ×_{Spinᶜ(3)} ℍ` determines a
section `V` of `E` (`TauCeti.SpinCStructure.vectorField`) with `‖V‖ = ‖ψ‖²`, by applying the
equivariant map `TauCeti.ThreeSpinor.toVector` in each fibre.

If `ψ` is continuous and has no zeros, then `𝔱` is equivalent to the `Spinᶜ` structure `𝔰(V)`
(`TauCeti.SpinCStructure.nonempty_vectorFieldSpinCStructure_vectorField_equiv`). Indeed the points
of `P` in which `ψ` is a positive multiple of the spinor `1` form a reduction of `P` to the
stabilizer of `1`, the circle of rotations about the first axis, and the frames of these points send
`e₀` to the direction of `V`
(`TauCeti.SpinCStructure.frameAt_single_eq_normalize_vectorField`). A `Spinᶜ` structure with such a
reduction is that of a plane field
(`TauCeti.SpinCStructure.exists_planeFieldSpinCStructure_equiv_of_reduction`).

The spinor bundle has real rank four. So over a compact Hausdorff manifold of dimension at most
three, possibly with boundary or corners and without any smoothness assumption, it has a continuous
section without zeros, and every `Spinᶜ` structure is equivalent to that of a nowhere vanishing
section of `E` (`TauCeti.SpinCStructure.exists_vectorFieldSpinCStructure_equiv`). Hence the map
`TauCeti.VectorFieldClass.toSpinCIsoClass`, from Turaev's classes of nowhere vanishing sections to
the isomorphism classes of `Spinᶜ` structures, is onto the classes inducing the given orientation
(`TauCeti.VectorFieldClass.range_toSpinCIsoClass`).

## Main definitions

* `TauCeti.SpinCStructure.ThreeSpinorBundle`: the spinor bundle of a `Spinᶜ` structure of rank
  three.
* `TauCeti.SpinCStructure.vectorField`: the vector field of a spinor field.

## Main results

* `TauCeti.SpinCStructure.vectorField_eq_zero_iff`, `TauCeti.SpinCStructure.continuous_vectorField`:
  the vector field vanishes exactly where the spinor field does, and is continuous if the spinor
  field is.
* `TauCeti.SpinCStructure.frameAt_single_eq_normalize_vectorField`: the frames of the points in
  which the spinor field is a positive multiple of `1` send `e₀` to the direction of the vector
  field.
* `TauCeti.SpinCStructure.vectorField_smul`: the vector field depends quadratically on the spinor
  field.
* `TauCeti.SpinCStructure.nonempty_vectorFieldSpinCStructure_vectorField_equiv`: a `Spinᶜ` structure
  with a nowhere-zero spinor field is that of its vector field.
* `TauCeti.VectorFieldClass.range_toSpinCIsoClass`: the `Spinᶜ` structures of nowhere vanishing
  vector fields are all the `Spinᶜ` structures inducing the given orientation.

## References

* V. Turaev, *Torsion invariants of `Spinᶜ`-structures on 3-manifolds*, Mathematical Research
  Letters 4, 679–695.
* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, arXiv:math/0101206, Section 2.6.
* P. B. Kronheimer and T. S. Mrowka, *Monopoles and contact structures*, Inventiones Mathematicae
  130 (1997), 209–255.
-/

public section

noncomputable section

open Bundle CliffordAlgebra Metric Module MulOpposite Set Topology

universe w

namespace TauCeti

/-- The Euclidean space `ℝ³`. -/
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The group `Spinᶜ(3)`. -/
local notation "Spinᶜ₃" => realCliffordSpinCGroupZero 3

namespace SpinCStructure

section VectorField

variable {X : Type*} [TopologicalSpace X] {F : Type*} {E : X → Type w}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] (t : SpinCStructure F E 3)

/-- The **spinor bundle** `P ×_{Spinᶜ(3)} ℍ` of a `Spinᶜ` structure of rank three with principal
bundle `P`, a real vector bundle of rank four. -/
abbrev ThreeSpinorBundle : X → Type := AssociatedBundle Spinᶜ₃ t.P ThreeSpinor

variable {t}

/-- **The vector field of a spinor field** `ψ`. At `x` it is the image, under the frame of a point
`p` of the principal bundle over `x`, of the vector `TauCeti.ThreeSpinor.toVector` of the spinor
`ψ x` read in `p`. It does not depend on `p` (`TauCeti.SpinCStructure.vectorField_eq`). -/
def vectorField (ψ : ∀ x, t.ThreeSpinorBundle x) (x : X) : E x :=
  t.frameAt (Classical.arbitrary (t.P x))
    (AssociatedBundle.sectionFunction ψ ⟨x, Classical.arbitrary (t.P x)⟩).toVector

/-- The vector field of a spinor field can be computed in any point of the principal bundle. -/
theorem vectorField_eq (ψ : ∀ x, t.ThreeSpinorBundle x) {x : X} (p : t.P x) :
    vectorField ψ x = t.frameAt p (AssociatedBundle.sectionFunction ψ ⟨x, p⟩).toVector := by
  rw [vectorField]
  generalize Classical.arbitrary (t.P x) = q
  obtain ⟨g, rfl⟩ : ∃ g : Spinᶜ₃, op g • q = p := ⟨_, PrincipalBundle.smul_division q p⟩
  have h := t.frameAt_smul q g
    (WithLp.ofLp (AssociatedBundle.sectionFunction ψ ⟨x, op g • q⟩).toVector)
  rw [WithLp.toLp_ofLp] at h
  rw [h, MonoidHom.comp_apply, Subgroup.coe_subtype, ← ThreeSpinor.toVector_spinC_smul,
    AssociatedBundle.sectionFunction_smul, smul_inv_smul]

/-- The length of the vector field of a spinor field is the square of the length of the spinor
field, read in any point of the principal bundle. -/
theorem norm_vectorField (ψ : ∀ x, t.ThreeSpinorBundle x) {x : X} (p : t.P x) :
    ‖vectorField ψ x‖ = ‖AssociatedBundle.sectionFunction ψ ⟨x, p⟩‖ ^ 2 := by
  rw [vectorField_eq ψ p, LinearIsometryEquiv.norm_map, ThreeSpinor.norm_toVector]

/-- The vector field vanishes exactly where the spinor field does. -/
@[simp]
theorem vectorField_eq_zero_iff {ψ : ∀ x, t.ThreeSpinorBundle x} {x : X} :
    vectorField ψ x = 0 ↔ ψ x = 0 := by
  let p := Classical.arbitrary (t.P x)
  rw [← norm_eq_zero, norm_vectorField ψ p, sq_eq_zero_iff, norm_eq_zero,
    AssociatedBundle.sectionFunction_eq_iff, AssociatedBundle.mk_zero, eq_comm]

/-- The vector field of a spinor field depends quadratically on the spinor field. -/
@[simp]
theorem vectorField_smul (r : X → ℝ) (ψ : ∀ x, t.ThreeSpinorBundle x) (x : X) :
    vectorField (fun y ↦ r y • ψ y) x = r x ^ 2 • vectorField ψ x := by
  let p := Classical.arbitrary (t.P x)
  have h : AssociatedBundle.sectionFunction (fun y ↦ r y • ψ y) ⟨x, p⟩ =
      r x • AssociatedBundle.sectionFunction ψ ⟨x, p⟩ := by
    rw [AssociatedBundle.sectionFunction_eq_iff, AssociatedBundle.mk_smul_scalar,
      AssociatedBundle.mk_sectionFunction]
  rw [vectorField_eq _ p, h, ThreeSpinor.toVector_smul, map_smul, vectorField_eq ψ p]

/-- In a point where the spinor field `ψ` is a positive multiple of the spinor `1`, the frame sends
`e₀` to the direction of the vector field of `ψ`. -/
theorem frameAt_single_eq_normalize_vectorField {ψ : ∀ x, t.ThreeSpinorBundle x} {x : X} {p : t.P x}
    {r : ℝ} (hr : 0 < r) (hp : AssociatedBundle.sectionFunction ψ ⟨x, p⟩ = r • (1 : ThreeSpinor)) :
    t.frameAt p (EuclideanSpace.single 0 1) = NormedSpace.normalize (vectorField ψ x) := by
  rw [vectorField_eq ψ p, hp, ThreeSpinor.toVector_smul, ThreeSpinor.toVector_one, map_smul,
    NormedSpace.normalize_smul_of_pos (by positivity), NormedSpace.normalize_eq_self_of_norm_eq_one]
  simp

variable (t) in
/-- **Nowhere-zero spinor fields exist in dimension at most three.** Over a compact Hausdorff
manifold of dimension at most three, possibly with boundary or corners, the spinor bundle of a
`Spinᶜ` structure of rank three has a continuous section without zeros. -/
theorem exists_continuous_threeSpinorBundle_ne_zero [T2Space X] [CompactSpace X] {EM HM : Type*}
    [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM] (IM : ModelWithCorners ℝ EM HM)
    [ChartedSpace HM X] (hEM : finrank ℝ EM ≤ 3) :
    ∃ ψ : ∀ x, t.ThreeSpinorBundle x,
      Continuous (fun x ↦ (⟨x, ψ x⟩ : TotalSpace ThreeSpinor t.ThreeSpinorBundle)) ∧
        ∀ x, ψ x ≠ 0 :=
  exists_continuous_section_forall_ne_zero_of_finrank_lt IM
    (by rw [ThreeSpinor.finrank_eq_four]; omega)

variable [NormedAddCommGroup F] [NormedSpace ℝ F] [FiberBundle F E] [VectorBundle ℝ F E]

/-- The vector field of a continuous spinor field is continuous. -/
theorem continuous_vectorField {ψ : ∀ x, t.ThreeSpinorBundle x}
    (hψ : Continuous fun x ↦ (⟨x, ψ x⟩ : TotalSpace ThreeSpinor t.ThreeSpinorBundle)) :
    Continuous fun x ↦ (⟨x, vectorField ψ x⟩ : TotalSpace F E) := by
  refine (FiberBundle.isQuotientMap_proj (F := Spinᶜ₃) (E := t.P)).continuous_iff.2 ?_
  refine (OrthonormalFrameBundle.continuous_totalSpaceMk_frame_apply.comp
    (t.continuous_toFrame.prodMk (ThreeSpinor.continuous_toVector.comp
      (AssociatedBundle.continuous_sectionFunction ψ hψ)))).congr fun ⟨x, p⟩ ↦ ?_
  simp only [Function.comp_apply, vectorField_eq ψ p, t.toFrame_mk]

end VectorField

/-! ### The `Spinᶜ` structure of the vector field of a spinor field

The `Spinᶜ` structure of a vector field is defined for bundles with fibres in `Type`. -/

section Reduction

variable {X : Type*} [TopologicalSpace X] {F : Type*} {E : X → Type}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] {t : SpinCStructure F E 3} {ψ : ∀ x, t.ThreeSpinorBundle x}

variable (ψ) in
/-- The points in which the spinor field `ψ` is a positive multiple of the spinor `1`. -/
private def adaptedPoints : Set (TotalSpace Spinᶜ₃ t.P) :=
  {p | ∃ r : ℝ, 0 < r ∧ AssociatedBundle.sectionFunction ψ p = r • (1 : ThreeSpinor)}

/-- `Spinᶜ(3)` moves an adapted point to an adapted point exactly through the lift of the rotations
about the first axis. -/
private theorem smul_mem_adaptedPoints_iff {p : TotalSpace Spinᶜ₃ t.P} (hp : p ∈ adaptedPoints ψ)
    (g : Spinᶜ₃) : op g • p ∈ adaptedPoints ψ ↔ g ∈ axisSpinCLift.range := by
  obtain ⟨x, p⟩ := p
  obtain ⟨r, hr, hp⟩ := hp
  rw [← ThreeSpinor.smul_one_eq_one_iff, TotalSpace.smul_mk]
  constructor
  · rintro ⟨r', hr', hg⟩
    rw [AssociatedBundle.sectionFunction_smul, hp, inv_smul_eq_iff, smul_comm] at hg
    have hn := congrArg norm hg
    rw [norm_smul, norm_smul, ThreeSpinor.norm_spinC_smul, Real.norm_of_nonneg hr.le,
      Real.norm_of_nonneg hr'.le] at hn
    obtain rfl : r = r' := by simpa using hn
    exact (smul_right_injective _ hr.ne' hg).symm
  · intro hg
    refine ⟨r, hr, ?_⟩
    rw [AssociatedBundle.sectionFunction_smul, hp, inv_smul_eq_iff, smul_comm, hg]

/-- If `ψ` is continuous and has no zeros, there are continuous local sections of adapted points. -/
private theorem exists_section_mem_adaptedPoints
    (hψ : Continuous fun x ↦ (⟨x, ψ x⟩ : TotalSpace ThreeSpinor t.ThreeSpinorBundle))
    (hψ₀ : ∀ x, ψ x ≠ 0) (x : X) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∃ τ : ∀ y, t.P y,
      (∀ y ∈ U, (⟨y, τ y⟩ : TotalSpace Spinᶜ₃ t.P) ∈ adaptedPoints ψ) ∧
        ContinuousOn (fun y ↦ TotalSpace.mk' Spinᶜ₃ y (τ y)) U := by
  obtain ⟨g, hg⟩ := ThreeSpinor.exists_continuousMap_smul_one_eq
  let u := AssociatedBundle.sectionFunction ψ
  have hu (p : TotalSpace Spinᶜ₃ t.P) : u p ≠ 0 := fun h ↦ hψ₀ p.proj <| by
    rw [← AssociatedBundle.mk_sectionFunction ψ p.snd, AssociatedBundle.mk_eq_zero_iff]
    exact h
  have huc : Continuous u := AssociatedBundle.continuous_sectionFunction ψ hψ
  -- The element `c p` of `Spinᶜ(3)` moves the point `p` to an adapted point.
  let c : TotalSpace Spinᶜ₃ t.P → Spinᶜ₃ := fun p ↦
    g ⟨‖u p‖⁻¹ • u p, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (hu p))⟩
  have hc : Continuous c := g.continuous.comp
    (((huc.norm.inv₀ fun p ↦ norm_ne_zero_iff.2 (hu p)).smul huc).subtype_mk _)
  let e := trivializationAt Spinᶜ₃ t.P x
  let τ (y : X) : t.P y := e.symm y 1
  have hτ : ContinuousOn (fun y ↦ TotalSpace.mk' Spinᶜ₃ y (τ y)) e.baseSet :=
    fun _ hy ↦ (e.continuousAt_totalSpaceMk_symm hy 1).continuousWithinAt
  refine ⟨e.baseSet, e.open_baseSet, mem_baseSet_trivializationAt _ _ x,
    fun y ↦ op (c ⟨y, τ y⟩) • τ y, fun y _ ↦ ⟨‖u ⟨y, τ y⟩‖, norm_pos_iff.2 (hu _), ?_⟩,
    ContinuousOn.totalSpaceMk_smul (f := id) (p := τ) hτ (hc.comp_continuousOn hτ)⟩
  rw [AssociatedBundle.sectionFunction_smul, inv_smul_eq_iff, smul_comm, hg,
    smul_inv_smul₀ (norm_ne_zero_iff.2 (hu _))]

end Reduction

variable {X : Type*} [TopologicalSpace X] {F : Type*} {E : X → Type}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] {t : SpinCStructure F E 3}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContinuousFiberNorm F E]

/-- **A `Spinᶜ` structure of rank three with a nowhere-zero spinor field is the `Spinᶜ` structure
of its vector field.** -/
theorem nonempty_vectorFieldSpinCStructure_vectorField_equiv
    (s : VectorBundleOrientation F E (Fin 3)) (o : Orientation ℝ ℝ³ (Fin 3))
    {ψ : ∀ x, t.ThreeSpinorBundle x}
    (hψ : Continuous fun x ↦ (⟨x, ψ x⟩ : TotalSpace ThreeSpinor t.ThreeSpinorBundle))
    (hψ₀ : ∀ x, ψ x ≠ 0) (hF : finrank ℝ F = 3) (hs : ∀ x, t.fiberOrientation o x = s x) :
    Nonempty ((OrthonormalFrameBundle.vectorFieldSpinCStructure s o (continuous_vectorField hψ)
      (fun x ↦ vectorField_eq_zero_iff.not.2 (hψ₀ x)) hF).Equiv t) := by
  have hsec := exists_section_mem_adaptedPoints hψ hψ₀
  obtain ⟨R, hR, hR₁, hRS, h⟩ := t.exists_planeFieldSpinCStructure_equiv_of_reduction
    (fun _ hp g ↦ smul_mem_adaptedPoints_iff hp g) hsec s o hs hF
  -- The section `R` of the reduction is the direction of the vector field.
  obtain rfl : R = fun x ↦ NormedSpace.normalize (vectorField ψ x) := funext fun x ↦ by
    obtain ⟨U, -, hx, τ, hτ, -⟩ := hsec x
    obtain ⟨r, hr, hp⟩ := hτ x hx
    exact (hRS _ (hτ x hx)).symm.trans (frameAt_single_eq_normalize_vectorField hr hp)
  rwa [OrthonormalFrameBundle.vectorFieldSpinCStructure_eq]

/-! ### Every `Spinᶜ` structure of rank three over a closed three-manifold -/

section Surjective

variable {EM HM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  (IM : ModelWithCorners ℝ EM HM) [ChartedSpace HM X] [T2Space X] [CompactSpace X]
  (s : VectorBundleOrientation F E (Fin 3))
  (o : Orientation ℝ ℝ³ (Fin 3))

variable (t) in
include IM in
/-- **Every `Spinᶜ` structure on a three-manifold is that of a vector field.** Let `E` be an
oriented rank-three bundle over a compact Hausdorff manifold of dimension at most three, possibly
with boundary or corners. Then every `Spinᶜ` structure of `E` inducing the given orientation is
equivalent to the `Spinᶜ` structure of a continuous nowhere vanishing section of `E`. -/
theorem exists_vectorFieldSpinCStructure_equiv (hEM : finrank ℝ EM ≤ 3) (hF : finrank ℝ F = 3)
    (hs : ∀ x, t.fiberOrientation o x = s x) :
    ∃ (V : ∀ x, E x) (hV : Continuous fun x ↦ (⟨x, V x⟩ : TotalSpace F E)) (hV₀ : ∀ x, V x ≠ 0),
      Nonempty ((OrthonormalFrameBundle.vectorFieldSpinCStructure s o hV hV₀ hF).Equiv t) := by
  obtain ⟨ψ, hψ, hψ₀⟩ := exists_continuous_threeSpinorBundle_ne_zero t IM hEM
  exact ⟨vectorField ψ, continuous_vectorField hψ, fun x ↦ vectorField_eq_zero_iff.not.2 (hψ₀ x),
    nonempty_vectorFieldSpinCStructure_vectorField_equiv s o hψ hψ₀ hF hs⟩

end Surjective

end SpinCStructure

namespace VectorFieldClass

variable {X : Type*} [TopologicalSpace X] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContinuousFiberNorm F E] [T2Space X] [CompactSpace X]
  {EM HM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  (IM : ModelWithCorners ℝ EM HM) [ChartedSpace HM X]
  (s : VectorBundleOrientation F E (Fin 3)) (o : Orientation ℝ ℝ³ (Fin 3))

include IM in
/-- **Turaev's classes of vector fields realize every `Spinᶜ` structure.** Let `E` be an oriented
rank-three bundle over a compact Hausdorff manifold of dimension at most three, possibly with
boundary or corners, such as the tangent bundle of a closed oriented three-manifold. The classes
of `Spinᶜ` structures of nowhere vanishing sections of `E` are exactly the classes of `Spinᶜ`
structures inducing the given orientation. -/
theorem range_toSpinCIsoClass (hEM : finrank ℝ EM ≤ 3) (hF : finrank ℝ F = 3) :
    range (toSpinCIsoClass s o hF) =
      {c | ∀ x, c.fiberOrientation SpinCStructure.det_toSpecialOrthogonal_pos o x = s x} := by
  refine Subset.antisymm (range_subset_iff.2 fun v x ↦ fiberOrientation_toSpinCIsoClass s o hF v x)
    fun c hc ↦ ?_
  obtain ⟨t, rfl⟩ := SpinCStructure.IsoClass.exists_mk_eq c
  obtain ⟨V, hV, hV₀, h⟩ := t.exists_vectorFieldSpinCStructure_equiv IM s o hEM hF fun x ↦ by
    simpa using hc x
  exact ⟨mk hV hV₀, (toSpinCIsoClass_mk s o hF hV hV₀).trans
    (OrthonormalFrameLift.IsoClass.mk_eq_mk_iff.2 h)⟩

end VectorFieldClass

end TauCeti
