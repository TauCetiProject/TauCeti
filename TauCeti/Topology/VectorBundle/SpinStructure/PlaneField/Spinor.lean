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
public import Mathlib.Geometry.Manifold.ChartedSpace
import TauCeti.Topology.VectorBundle.Section.NowhereZero
import TauCeti.Topology.VectorBundle.Smul

/-!
# The vector field of a spinor field in rank three

Let `𝔱` be a `Spinᶜ` structure of an oriented rank-three real vector bundle `E → X` with fibre inner
products, such as the tangent bundle of an oriented Riemannian three-manifold, and let `P` be its
principal `Spinᶜ(3)`-bundle. A section `ψ` of the spinor bundle `P ×_{Spinᶜ(3)} ℍ` determines a
section `V` of `E` (`TauCeti.SpinCStructure.vectorField`) with `‖V‖ = ‖ψ‖²`, by applying the
equivariant map `TauCeti.ThreeSpinor.toVector` in each fibre
(`TauCeti.SpinCStructure.spinorVector`).

If `ψ` is continuous and has no zeros, then `𝔱` is equivalent to the `Spinᶜ` structure `𝔰(V)`
(`TauCeti.SpinCStructure.nonempty_vectorFieldSpinCStructure_vectorField_equiv`). Indeed the points
of `P` in which `ψ` is a positive multiple of the spinor `1` form a reduction of `P` to the
stabilizer of `1`, the circle of rotations about the first axis, and the frames of these points are
the oriented frames whose first vector is the direction of `V`. Conversely, if `𝔱` is equivalent to
`𝔰(V)`, then `V` is the vector field of a continuous spinor field of `𝔱`
(`TauCeti.SpinCStructure.exists_vectorField_eq_of_equiv`).

The spinor bundle has real rank four. So over a compact Hausdorff space which is locally
homeomorphic to a normed space of dimension at most three it has a continuous section without
zeros, and every `Spinᶜ` structure is equivalent to that of a nowhere vanishing section of `E`
(`TauCeti.SpinCStructure.exists_vectorFieldSpinCStructure_equiv`). Hence the map
`TauCeti.VectorFieldClass.toSpinCIsoClass`, from Turaev's classes of nowhere vanishing sections to
the isomorphism classes of `Spinᶜ` structures, is onto the classes inducing the given orientation
(`TauCeti.VectorFieldClass.range_toSpinCIsoClass`).

## Main definitions

* `TauCeti.SpinCStructure.ThreeSpinorBundle`: the spinor bundle of a `Spinᶜ` structure of rank
  three.
* `TauCeti.SpinCStructure.spinorVector`: the vector of an element of the spinor bundle.
* `TauCeti.SpinCStructure.vectorField`: the vector field of a spinor field.

## Main results

* `TauCeti.SpinCStructure.vectorField_eq_zero_iff`, `TauCeti.SpinCStructure.continuous_vectorField`:
  the vector field vanishes exactly where the spinor field does, and is continuous if the spinor
  field is.
* `TauCeti.SpinCStructure.vectorField_smul`: the vector field depends quadratically on the spinor
  field.
* `TauCeti.SpinCStructure.nonempty_vectorFieldSpinCStructure_vectorField_equiv`: a `Spinᶜ` structure
  with a nowhere-zero spinor field is that of its vector field.
* `TauCeti.SpinCStructure.exists_vectorField_eq_of_equiv`: a nowhere vanishing section is the vector
  field of a spinor field of every `Spinᶜ` structure equivalent to its own.
* `TauCeti.NonvanishingHomotopicOn.vectorField`: homotopies of spinor fields without zeros give
  homotopies of their vector fields.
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

/-- **The vector of an element of the spinor bundle.** It is the image, under the frame of a point
`p` of the principal bundle, of the vector `TauCeti.ThreeSpinor.toVector` of the element read in
`p`. It does not depend on `p` (`TauCeti.SpinCStructure.spinorVector_mk`). -/
def spinorVector {x : X} (v : t.ThreeSpinorBundle x) : E x :=
  t.frameAt (Classical.arbitrary (t.P x)) ((Equiv.ofBijective _
    (AssociatedBundle.mk_bijective (G := Spinᶜ₃) (F := ThreeSpinor)
      (Classical.arbitrary (t.P x)))).symm v).toVector

/-- The vector of the element `[p, v]` of the spinor bundle is the image under the frame of `p` of
the vector of `v`. -/
@[simp]
theorem spinorVector_mk {x : X} (p : t.P x) (v : ThreeSpinor) :
    spinorVector (AssociatedBundle.mk Spinᶜ₃ p v) = t.frameAt p v.toVector := by
  have key (q : t.P x) (w : ThreeSpinor)
      (hw : AssociatedBundle.mk Spinᶜ₃ q w = AssociatedBundle.mk Spinᶜ₃ p v) :
      t.frameAt q w.toVector = t.frameAt p v.toVector := by
    obtain ⟨g, rfl⟩ : ∃ g : Spinᶜ₃, op g • q = p := ⟨_, PrincipalBundle.smul_division q p⟩
    rw [AssociatedBundle.mk_smul] at hw
    have h := t.frameAt_smul q g (WithLp.ofLp v.toVector)
    rw [WithLp.toLp_ofLp] at h
    rw [h, MonoidHom.comp_apply, Subgroup.coe_subtype, ← ThreeSpinor.toVector_spinC_smul,
      (AssociatedBundle.mk_bijective q).injective hw]
  exact key _ _ (Equiv.apply_symm_apply (Equiv.ofBijective _ _) _)

/-- An element of the spinor bundle is zero exactly when its vector is. -/
@[simp]
theorem spinorVector_eq_zero_iff {x : X} {v : t.ThreeSpinorBundle x} :
    spinorVector v = 0 ↔ v = 0 := by
  obtain ⟨p, w, rfl⟩ := AssociatedBundle.exists_mk v
  rw [spinorVector_mk, LinearIsometryEquiv.map_eq_zero_iff, ThreeSpinor.toVector_eq_zero_iff,
    AssociatedBundle.mk_eq_zero_iff]

/-- The vector of an element of the spinor bundle depends quadratically on the element. -/
@[simp]
theorem spinorVector_smul {x : X} (r : ℝ) (v : t.ThreeSpinorBundle x) :
    spinorVector (r • v) = r ^ 2 • spinorVector v := by
  obtain ⟨p, w, rfl⟩ := AssociatedBundle.exists_mk v
  rw [AssociatedBundle.smul_mk, spinorVector_mk, spinorVector_mk, ThreeSpinor.toVector_smul,
    map_smul]

/-- **The vector field of a spinor field** `ψ`: at `x` it is the vector
`TauCeti.SpinCStructure.spinorVector` of `ψ x`. -/
def vectorField (ψ : ∀ x, t.ThreeSpinorBundle x) (x : X) : E x :=
  spinorVector (ψ x)

/-- The vector field of a spinor field at `x` is the vector of its value at `x`. -/
theorem vectorField_apply (ψ : ∀ x, t.ThreeSpinorBundle x) (x : X) :
    vectorField ψ x = spinorVector (ψ x) := (rfl)

/-- The vector field of a spinor field can be computed in any point of the principal bundle. -/
theorem vectorField_eq (ψ : ∀ x, t.ThreeSpinorBundle x) {x : X} (p : t.P x) :
    vectorField ψ x = t.frameAt p (AssociatedBundle.sectionFunction ψ ⟨x, p⟩).toVector := by
  rw [vectorField_apply, ← AssociatedBundle.mk_sectionFunction ψ p, spinorVector_mk]

/-- The length of the vector field of a spinor field is the square of the length of the spinor
field, read in any point of the principal bundle. -/
theorem norm_vectorField (ψ : ∀ x, t.ThreeSpinorBundle x) {x : X} (p : t.P x) :
    ‖vectorField ψ x‖ = ‖AssociatedBundle.sectionFunction ψ ⟨x, p⟩‖ ^ 2 := by
  rw [vectorField_eq ψ p, LinearIsometryEquiv.norm_map, ThreeSpinor.norm_toVector]

/-- The vector field vanishes exactly where the spinor field does. -/
@[simp]
theorem vectorField_eq_zero_iff {ψ : ∀ x, t.ThreeSpinorBundle x} {x : X} :
    vectorField ψ x = 0 ↔ ψ x = 0 :=
  spinorVector_eq_zero_iff

/-- The vector field of a spinor field depends quadratically on the spinor field. -/
@[simp]
theorem vectorField_smul (r : X → ℝ) (ψ : ∀ x, t.ThreeSpinorBundle x) (x : X) :
    vectorField (fun y ↦ r y • ψ y) x = r x ^ 2 • vectorField ψ x :=
  spinorVector_smul (r x) (ψ x)

variable (t) in
/-- **Nowhere-zero spinor fields exist in dimension at most three.** Over a compact Hausdorff space
locally homeomorphic to a normed space `H` of dimension at most three, the spinor bundle of a
`Spinᶜ` structure of rank three has a continuous section without zeros. -/
theorem exists_continuous_threeSpinorBundle_ne_zero [T2Space X] [CompactSpace X] (H : Type*)
    [NormedAddCommGroup H] [NormedSpace ℝ H] [ChartedSpace H X] (hH : finrank ℝ H ≤ 3) :
    ∃ ψ : ∀ x, t.ThreeSpinorBundle x,
      Continuous (fun x ↦ (⟨x, ψ x⟩ : TotalSpace ThreeSpinor t.ThreeSpinorBundle)) ∧
        ∀ x, ψ x ≠ 0 :=
  exists_continuous_section_forall_ne_zero_of_finrank_lt H
    (by rw [ThreeSpinor.finrank_eq_four]; omega)

variable [NormedAddCommGroup F] [NormedSpace ℝ F] [FiberBundle F E] [VectorBundle ℝ F E]

variable (t) in
/-- The vector of an element of the spinor bundle depends continuously on the element. -/
theorem continuous_spinorVector :
    Continuous fun v : TotalSpace ThreeSpinor t.ThreeSpinorBundle ↦
      (⟨v.proj, spinorVector v.snd⟩ : TotalSpace F E) := by
  refine (AssociatedBundle.isOpenQuotientMap_totalSpaceMk_mk Spinᶜ₃ t.P
    ThreeSpinor).continuous_comp_iff.1 ?_
  refine (OrthonormalFrameBundle.continuous_totalSpaceMk_frame_apply.comp
    ((t.continuous_toFrame.comp continuous_fst).prodMk
      (ThreeSpinor.continuous_toVector.comp continuous_snd))).congr fun ⟨⟨x, p⟩, v⟩ ↦ ?_
  simp only [Function.comp_apply, spinorVector_mk, t.toFrame_mk]

/-- The vector field of a continuous spinor field is continuous. -/
theorem continuous_vectorField {ψ : ∀ x, t.ThreeSpinorBundle x}
    (hψ : Continuous fun x ↦ (⟨x, ψ x⟩ : TotalSpace ThreeSpinor t.ThreeSpinorBundle)) :
    Continuous fun x ↦ (⟨x, vectorField ψ x⟩ : TotalSpace F E) :=
  (continuous_spinorVector t).comp hψ

/-- Spinor fields which are homotopic through spinor fields without zeros have vector fields which
are homotopic through vector fields without zeros. -/
theorem _root_.TauCeti.NonvanishingHomotopicOn.vectorField {A : Set X}
    {ψ φ : ∀ x, t.ThreeSpinorBundle x} (h : NonvanishingHomotopicOn ThreeSpinor A ψ φ) :
    NonvanishingHomotopicOn F A (vectorField ψ) (vectorField φ) :=
  h.map (φ := fun _ ↦ spinorVector) (continuous_spinorVector t)
    fun _ _ _ ↦ spinorVector_eq_zero_iff.not.2

end VectorField

/-! ### The `Spinᶜ` structure of the vector field of a spinor field

The `Spinᶜ` structure of a vector field is defined for bundles with fibres in `Type`. -/

variable {X : Type*} [TopologicalSpace X] {F : Type*} {E : X → Type}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] {t : SpinCStructure F E 3}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiberBundle F E] [VectorBundle ℝ F E]

section Equivalence

omit [NormedAddCommGroup F] [NormedSpace ℝ F] [FiberBundle F E] [VectorBundle ℝ F E] in
variable (ψ : ∀ x, t.ThreeSpinorBundle x) in
/-- A point is adapted to a spinor field when the spinor is a positive multiple of `1` in it. -/
private def IsAdapted {x : X} (p : t.P x) : Prop :=
  ∃ r : ℝ, 0 < r ∧ AssociatedBundle.sectionFunction ψ ⟨x, p⟩ = r • (1 : ThreeSpinor)

variable {ψ : ∀ x, t.ThreeSpinorBundle x}

omit [NormedAddCommGroup F] [NormedSpace ℝ F] [FiberBundle F E] [VectorBundle ℝ F E] in
/-- The frame of an adapted point sends `e₀` to the direction of the vector field. -/
private theorem IsAdapted.frameAt_apply {x : X} {p : t.P x} (hp : IsAdapted ψ p) :
    t.frameAt p (EuclideanSpace.single 0 1) = NormedSpace.normalize (vectorField ψ x) := by
  obtain ⟨r, hr, hp⟩ := hp
  rw [vectorField_eq ψ p, hp, ThreeSpinor.toVector_smul, ThreeSpinor.toVector_one, map_smul,
    NormedSpace.normalize_smul_of_pos (by positivity), NormedSpace.normalize_eq_self_of_norm_eq_one]
  simp

variable [ContinuousFiberNorm F E] (s : VectorBundleOrientation F E (Fin 3))
  (o : Orientation ℝ ℝ³ (Fin 3))
  (hψ : Continuous fun x ↦ (⟨x, ψ x⟩ : TotalSpace ThreeSpinor t.ThreeSpinorBundle))
  (hψ₀ : ∀ x, ψ x ≠ 0) (hF : finrank ℝ F = 3) (hs : ∀ x, t.fiberOrientation o x = s x)

/-- The adapted frames of the plane field orthogonal to the vector field of a spinor field. -/
private abbrev spinorFrameLift : OrthonormalFrameLift F E 3 axisRotationGroup
    ((euclideanLinearEquivHom ℝ (Fin 3)).comp axisRotationGroup.subtype) :=
  OrthonormalFrameBundle.planeFieldFrameLift s o
    ((continuous_vectorField hψ).normalize_bundle_of_continuousFiberNorm
      fun x ↦ vectorField_eq_zero_iff.not.2 (hψ₀ x))
    (fun x ↦ NormedSpace.norm_normalize_eq_one_iff.2 (vectorField_eq_zero_iff.not.2 (hψ₀ x))) hF

/-- The adapted frame of an adapted point. -/
private def IsAdapted.toFrame {x : X} {p : t.P x} (hp : IsAdapted ψ p) :
    (spinorFrameLift s o hψ hψ₀ hF).P x :=
  ⟨.ofFrame (t.frameAt p), OrthonormalFrameBundle.mk_mem_sectionFrames_iff.2 hp.frameAt_apply,
    OrthonormalFrameBundle.mem_orientedFrames_iff.2 <| by
      rw [← hs x, t.fiberOrientation_eq_map_frameAt det_toSpecialOrthogonal_pos o p]⟩

/-- The adapted frame of an adapted point `p`, as an element of the reduction, is the frame of
`p`. -/
private theorem IsAdapted.val_frame_toFrame {x : X} {p : t.P x} (hp : IsAdapted ψ p) :
    (hp.toFrame s o hψ hψ₀ hF hs).val.frame = t.frameAt p := by
  rw [IsAdapted.toFrame, OrthonormalFrameBundle.Fiber.frame_ofFrame]

/-- The frame of the adapted frame of an adapted point is the frame of that point. -/
private theorem IsAdapted.frameAt_toFrame {x : X} {p : t.P x} (hp : IsAdapted ψ p) :
    (spinorFrameLift s o hψ hψ₀ hF).frameAt (hp.toFrame s o hψ hψ₀ hF hs) = t.frameAt p := by
  -- The fibre of `spinorFrameLift` is the reduction fibre by `planeFieldFrameLift_P`.
  have h : (spinorFrameLift s o hψ hψ₀ hF).toFrame ⟨x, hp.toFrame s o hψ hψ₀ hF hs⟩ =
      ⟨x, (hp.toFrame s o hψ hψ₀ hF hs).val.frame⟩ :=
    OrthonormalFrameBundle.planeFieldFrameLift_toFrame s o _ _ hF _
  rw [OrthonormalFrameLift.toFrame_mk, hp.val_frame_toFrame] at h
  exact OrthonormalFrameBundle.mk_eq_mk_iff.1 h

/-- The rotation of the lift of `g` applied to the frame of an adapted point `p` is the frame of the
adapted frame of `p` moved by `g`. -/
private theorem IsAdapted.frameAt_smul {x : X} {p : t.P x} (hp : IsAdapted ψ p)
    (g : axisRotationGroup) :
    t.frameAt (op (axisSpinCLift g) • p) =
      (spinorFrameLift s o hψ hψ₀ hF).frameAt (op g • hp.toFrame s o hψ hψ₀ hF hs) := by
  refine LinearIsometryEquiv.ext fun v ↦ ?_
  rw [← WithLp.toLp_ofLp 2 v, t.frameAt_smul, OrthonormalFrameLift.frameAt_smul,
    hp.frameAt_toFrame, ← toSpecialOrthogonal_comp_axisSpinCLift, MonoidHom.comp_apply _ _ g]

/-- Two adapted points differ by the lift of the rotation between their frames. -/
private theorem IsAdapted.smul_eq {x : X} {p q : t.P x} (hp : IsAdapted ψ p)
    (hq : IsAdapted ψ q) :
    op (axisSpinCLift (PrincipalBundle.division axisRotationGroup
      (hp.toFrame s o hψ hψ₀ hF hs) (hq.toFrame s o hψ hψ₀ hF hs))) • p = q := by
  obtain ⟨c, rfl⟩ : ∃ c : Spinᶜ₃, op c • p = q := ⟨_, PrincipalBundle.smul_division p q⟩
  set g := PrincipalBundle.division axisRotationGroup
    (hp.toFrame s o hψ hψ₀ hF hs) (hq.toFrame s o hψ hψ₀ hF hs) with hg
  have hc : c • (1 : ThreeSpinor) = 1 := by
    obtain ⟨r, hr, hp⟩ := hp
    obtain ⟨r', hr', hq⟩ := hq
    rw [AssociatedBundle.sectionFunction_smul, hp, inv_smul_eq_iff, smul_comm] at hq
    have hn := congrArg norm hq
    rw [norm_smul, norm_smul, ThreeSpinor.norm_spinC_smul, Real.norm_of_nonneg hr.le,
      Real.norm_of_nonneg hr'.le] at hn
    obtain rfl : r = r' := by simpa using hn
    exact (smul_right_injective _ hr.ne' hq).symm
  refine (congrArg (op · • p) (ThreeSpinor.eq_axisSpinCLift_of_smul_one hc (g := g) ?_)).symm
  refine Subtype.ext (LinearEquiv.ext fun v ↦ WithLp.toLp_injective 2 ((t.frameAt p).injective ?_))
  have h := hp.frameAt_smul s o hψ hψ₀ hF hs g
  rw [hg, PrincipalBundle.smul_division, IsAdapted.frameAt_toFrame, ← hg] at h
  have hv := DFunLike.congr_fun h (WithLp.toLp 2 v)
  rw [t.frameAt_smul, t.frameAt_smul] at hv
  simp only [MonoidHom.comp_apply, Subgroup.coe_subtype] at hv
  exact hv.symm

omit [NormedAddCommGroup F] [NormedSpace ℝ F] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContinuousFiberNorm F E] in
/-- Every point can be moved to an adapted point, continuously. -/
private theorem exists_isAdapted_smul (hψ₀ : ∀ x, ψ x ≠ 0) :
    ∃ c : TotalSpace Spinᶜ₃ t.P → Spinᶜ₃,
      ((Continuous fun x ↦ (⟨x, ψ x⟩ : TotalSpace ThreeSpinor t.ThreeSpinorBundle)) →
        Continuous c) ∧ ∀ (x : X) (p : t.P x), IsAdapted ψ (op (c ⟨x, p⟩) • p) := by
  obtain ⟨g, hg⟩ := ThreeSpinor.exists_continuousMap_smul_one_eq
  let u := AssociatedBundle.sectionFunction ψ
  have hu (p : TotalSpace Spinᶜ₃ t.P) : u p ≠ 0 := fun h ↦ hψ₀ p.proj <| by
    rw [← AssociatedBundle.mk_sectionFunction ψ p.snd, AssociatedBundle.mk_eq_zero_iff]
    exact h
  refine ⟨fun p ↦ g ⟨‖u p‖⁻¹ • u p, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (hu p))⟩,
    fun hψ ↦ ?_, fun x p ↦ ⟨‖u ⟨x, p⟩‖, norm_pos_iff.2 (hu _), ?_⟩⟩
  · have hu' : Continuous u := AssociatedBundle.continuous_sectionFunction ψ hψ
    exact g.continuous.comp (((hu'.norm.inv₀ fun p ↦ norm_ne_zero_iff.2 (hu p)).smul
      hu').subtype_mk _)
  · rw [AssociatedBundle.sectionFunction_smul, inv_smul_eq_iff, smul_comm, hg,
      smul_inv_smul₀ (norm_ne_zero_iff.2 (hu _))]

/-- The adapted frames of adapted points along a section continuous on `U` are continuous on
`U`. -/
private theorem IsAdapted.continuousOn_toFrame {U : Set X} {q : ∀ x, t.P x}
    (hq : ContinuousOn (fun x ↦ TotalSpace.mk' Spinᶜ₃ x (q x)) U) (hqa : ∀ x, IsAdapted ψ (q x)) :
    ContinuousOn (fun x ↦ TotalSpace.mk' axisRotationGroup
      (E := (spinorFrameLift s o hψ hψ₀ hF).P) x ((hqa x).toFrame s o hψ hψ₀ hF hs)) U := by
  -- `spinorFrameLift` is a `reductionLift`, by the definition of `planeFieldFrameLift`.
  have h : IsInducing (spinorFrameLift s o hψ hψ₀ hF).toFrame :=
    OrthonormalFrameBundle.isInducing_reductionLift_toFrame _
  refine h.continuousOn_iff.2 ((t.continuousOn_mk_frameAt hq).congr fun x _ ↦ ?_)
  rw [Function.comp_apply, OrthonormalFrameLift.toFrame_mk, IsAdapted.frameAt_toFrame]

omit [NormedAddCommGroup F] [NormedSpace ℝ F] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContinuousFiberNorm F E] in
/-- There is an adapted point over every point of the base. -/
private theorem exists_isAdapted (hψ₀ : ∀ x, ψ x ≠ 0) (x : X) : ∃ p : t.P x, IsAdapted ψ p :=
  let ⟨_, _, hc⟩ := exists_isAdapted_smul hψ₀
  ⟨_, hc x (Classical.arbitrary (t.P x))⟩

/-- The adapted point with a given adapted frame. -/
private def adaptedPoint (x : X) (f : (spinorFrameLift s o hψ hψ₀ hF).P x) : t.P x :=
  op (axisSpinCLift (PrincipalBundle.division axisRotationGroup
    ((exists_isAdapted hψ₀ x).choose_spec.toFrame s o hψ hψ₀ hF hs) f)) •
      (exists_isAdapted hψ₀ x).choose

/-- The adapted point with a given adapted frame can be computed from any adapted point. -/
private theorem adaptedPoint_eq {x : X} {q : t.P x} (hq : IsAdapted ψ q)
    (f : (spinorFrameLift s o hψ hψ₀ hF).P x) :
    adaptedPoint s o hψ hψ₀ hF hs x f = op (axisSpinCLift (PrincipalBundle.division
      axisRotationGroup (hq.toFrame s o hψ hψ₀ hF hs) f)) • q := by
  refine .trans ?_ (congrArg (op (axisSpinCLift _) • ·)
    ((exists_isAdapted hψ₀ x).choose_spec.smul_eq s o hψ hψ₀ hF hs hq))
  rw [← mul_smul, ← op_mul, ← map_mul, PrincipalBundle.division_mul_division, adaptedPoint]

/-- The adapted point with a given adapted frame depends continuously on the frame. -/
private theorem continuous_adaptedPoint :
    Continuous fun f : TotalSpace axisRotationGroup (spinorFrameLift s o hψ hψ₀ hF).P ↦
      TotalSpace.mk' Spinᶜ₃ f.proj (adaptedPoint s o hψ hψ₀ hF hs f.proj f.snd) := by
  obtain ⟨c, hc, hcp⟩ := exists_isAdapted_smul (t := t) hψ₀
  refine continuous_iff_continuousAt.2 fun ⟨x, f⟩ ↦ ?_
  -- Near `x`, use the adapted points of a continuous local section.
  let e := trivializationAt Spinᶜ₃ t.P x
  let τ (y : X) : t.P y := e.symm y 1
  have hτ : ContinuousOn (fun y ↦ TotalSpace.mk' Spinᶜ₃ y (τ y)) e.baseSet :=
    fun _ hy ↦ (e.continuousAt_totalSpaceMk_symm hy 1).continuousWithinAt
  let q (y : X) : t.P y := op (c ⟨y, τ y⟩) • τ y
  have hqa (y : X) : IsAdapted ψ (q y) := hcp y (τ y)
  have hq : ContinuousOn (fun y ↦ TotalSpace.mk' Spinᶜ₃ y (q y)) e.baseSet :=
    ContinuousOn.totalSpaceMk_smul (f := id) (p := τ) hτ ((hc hψ).comp_continuousOn hτ)
  have hproj : Continuous
      (TotalSpace.proj : TotalSpace axisRotationGroup (spinorFrameLift s o hψ hψ₀ hF).P → X) :=
    FiberBundle.continuous_proj _ _
  refine ContinuousOn.continuousAt (s := TotalSpace.proj ⁻¹' e.baseSet) ?_
    ((e.open_baseSet.preimage hproj).mem_nhds (mem_baseSet_trivializationAt _ _ x))
  have hdiv := ((IsAdapted.continuousOn_toFrame s o hψ hψ₀ hF hs hq hqa).comp
    hproj.continuousOn (mapsTo_preimage _ _)).division (p := fun z : TotalSpace axisRotationGroup
      (spinorFrameLift s o hψ hψ₀ hF).P ↦ (hqa z.proj).toFrame s o hψ hψ₀ hF hs)
      (q := fun z ↦ z.snd) continuousOn_id
  exact (ContinuousOn.totalSpaceMk_smul
    (p := fun z : TotalSpace axisRotationGroup (spinorFrameLift s o hψ hψ₀ hF).P ↦ q z.proj)
    (hq.comp hproj.continuousOn (mapsTo_preimage _ _))
    (continuous_axisSpinCLift.comp_continuousOn hdiv)).congr fun z _ ↦
      congrArg (TotalSpace.mk z.proj) (adaptedPoint_eq s o hψ hψ₀ hF hs (hqa z.proj) z.snd)

include hs in
/-- **A `Spinᶜ` structure of rank three with a nowhere-zero spinor field is the `Spinᶜ` structure
of its vector field.** -/
theorem nonempty_vectorFieldSpinCStructure_vectorField_equiv :
    Nonempty ((OrthonormalFrameBundle.vectorFieldSpinCStructure s o (continuous_vectorField hψ)
      (fun x ↦ vectorField_eq_zero_iff.not.2 (hψ₀ x)) hF).Equiv t) := by
  rw [OrthonormalFrameBundle.vectorFieldSpinCStructure_eq,
    OrthonormalFrameBundle.planeFieldSpinCStructure_eq]
  refine ⟨(spinorFrameLift s o hψ hψ₀ hF).extendSpinCEquivOfEquivariant axisSpinCLift
    continuous_axisSpinCLift toSpecialOrthogonal_comp_axisSpinCLift t
    (adaptedPoint s o hψ hψ₀ hF hs) (fun x f g ↦ ?_) (continuous_adaptedPoint s o hψ hψ₀ hF hs)
    fun x f ↦ ?_⟩
  · rw [adaptedPoint, adaptedPoint, PrincipalBundle.division_smul_right, map_mul, op_mul, mul_smul]
  · rw [adaptedPoint, OrthonormalFrameLift.toFrame_mk, OrthonormalFrameLift.toFrame_mk,
      (exists_isAdapted hψ₀ x).choose_spec.frameAt_smul s o hψ hψ₀ hF hs,
      PrincipalBundle.smul_division]

end Equivalence

/-! ### Vector fields with a given `Spinᶜ` structure -/

section Converse

variable [ContinuousFiberNorm F E] (s : VectorBundleOrientation F E (Fin 3))
  (o : Orientation ℝ ℝ³ (Fin 3))

/-- If `t` is equivalent to the `Spinᶜ` structure of the plane field orthogonal to `R`, then `R` is
the vector field of a continuous spinor field of `t`. -/
private theorem exists_vectorField_eq_of_planeField_equiv {R : ∀ x, E x}
    (hR : Continuous fun x ↦ (⟨x, R x⟩ : TotalSpace F E)) (hR₁ : ∀ x, ‖R x‖ = 1)
    (hF : finrank ℝ F = 3)
    (e : (OrthonormalFrameBundle.planeFieldSpinCStructure s o hR hR₁ hF).Equiv t) :
    ∃ ψ : ∀ x, t.ThreeSpinorBundle x,
      Continuous (fun x ↦ (⟨x, ψ x⟩ : TotalSpace ThreeSpinor t.ThreeSpinorBundle)) ∧
        ∀ x, vectorField ψ x = R x := by
  let P := (OrthonormalFrameBundle.planeFieldFrameLift s o hR hR₁ hF).P
  let q {x : X} (f : P x) : t.P x :=
    e.toEquiv x (OrthonormalFrameBundle.planeFieldSpinCStructureInl s o hR hR₁ hF f)
  have hq : Continuous fun f : TotalSpace axisRotationGroup P ↦
      TotalSpace.mk' Spinᶜ₃ f.proj (q f.snd) :=
    e.continuous_toFun.comp
      (OrthonormalFrameBundle.continuous_planeFieldSpinCStructureInl s o hR hR₁ hF)
  -- The spinor `1` read in the point of an adapted frame does not depend on the frame.
  let ψ (x : X) : t.ThreeSpinorBundle x :=
    AssociatedBundle.mk Spinᶜ₃ (q (Classical.arbitrary (P x))) 1
  have hψ {x : X} (f : P x) : ψ x = AssociatedBundle.mk Spinᶜ₃ (q f) 1 := by
    obtain ⟨g, rfl⟩ : ∃ g : axisRotationGroup, op g • Classical.arbitrary (P x) = f :=
      ⟨_, PrincipalBundle.smul_division _ f⟩
    simp only [ψ, q]
    rw [OrthonormalFrameBundle.planeFieldSpinCStructureInl_smul, e.map_smul,
      AssociatedBundle.mk_smul, ThreeSpinor.axisSpinCLift_smul_one]
  refine ⟨ψ, ?_, fun x ↦ ?_⟩
  · refine (FiberBundle.isQuotientMap_proj (F := axisRotationGroup) (E := P)).continuous_iff.2 ?_
    exact (hq.totalSpaceMk_associatedBundleMk continuous_const).congr fun f ↦
      congrArg (TotalSpace.mk f.proj) (hψ f.snd).symm
  · rw [vectorField_apply, spinorVector_mk, ThreeSpinor.toVector_one, e.frameAt_toEquiv,
      OrthonormalFrameBundle.frameAt_planeFieldSpinCStructureInl_apply_single_zero]

/-- **A vector field is the vector field of a spinor field of its `Spinᶜ` structure.** If `t` is
equivalent to the `Spinᶜ` structure of a nowhere vanishing section `V`, then `V` is the vector field
of a continuous spinor field of `t`. That spinor field has no zeros, by
`TauCeti.SpinCStructure.vectorField_eq_zero_iff`. Together with
`TauCeti.SpinCStructure.nonempty_vectorFieldSpinCStructure_vectorField_equiv`, this describes the
nowhere vanishing sections whose `Spinᶜ` structure is equivalent to `t`. -/
theorem exists_vectorField_eq_of_equiv {V : ∀ x, E x}
    (hV : Continuous fun x ↦ (⟨x, V x⟩ : TotalSpace F E)) (hV₀ : ∀ x, V x ≠ 0)
    (hF : finrank ℝ F = 3)
    (h : Nonempty ((OrthonormalFrameBundle.vectorFieldSpinCStructure s o hV hV₀ hF).Equiv t)) :
    ∃ ψ : ∀ x, t.ThreeSpinorBundle x,
      Continuous (fun x ↦ (⟨x, ψ x⟩ : TotalSpace ThreeSpinor t.ThreeSpinorBundle)) ∧
        vectorField ψ = V := by
  rw [OrthonormalFrameBundle.vectorFieldSpinCStructure_eq] at h
  obtain ⟨φ, hφ, hφV⟩ := exists_vectorField_eq_of_planeField_equiv s o _ _ hF h.some
  -- Rescale: the vector field is quadratic in the spinor field.
  refine ⟨fun x ↦ √‖V x‖ • φ x, Continuous.smul_totalSpace
    (Real.continuous_sqrt.comp hV.norm_bundle_of_continuousFiberNorm) hφ, funext fun x ↦ ?_⟩
  rw [vectorField_smul, hφV, Real.sq_sqrt (norm_nonneg _), NormedSpace.norm_smul_normalize]

end Converse

/-! ### Every `Spinᶜ` structure of rank three over a closed three-manifold -/

section Surjective

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [ChartedSpace H X] [T2Space X]
  [CompactSpace X]

variable [ContinuousFiberNorm F E] (s : VectorBundleOrientation F E (Fin 3))
  (o : Orientation ℝ ℝ³ (Fin 3))

variable (H t) in
/-- **Every `Spinᶜ` structure on a closed three-manifold is that of a vector field.** Let `E` be an
oriented rank-three bundle over a compact Hausdorff space locally homeomorphic to a normed space `H`
of dimension at most three. Then every `Spinᶜ` structure of `E` inducing the given orientation is
equivalent to the `Spinᶜ` structure of a continuous nowhere vanishing section of `E`. -/
theorem exists_vectorFieldSpinCStructure_equiv (hH : finrank ℝ H ≤ 3) (hF : finrank ℝ F = 3)
    (hs : ∀ x, t.fiberOrientation o x = s x) :
    ∃ (V : ∀ x, E x) (hV : Continuous fun x ↦ (⟨x, V x⟩ : TotalSpace F E)) (hV₀ : ∀ x, V x ≠ 0),
      Nonempty ((OrthonormalFrameBundle.vectorFieldSpinCStructure s o hV hV₀ hF).Equiv t) := by
  obtain ⟨ψ, hψ, hψ₀⟩ := exists_continuous_threeSpinorBundle_ne_zero t H hH
  exact ⟨vectorField ψ, continuous_vectorField hψ, fun x ↦ vectorField_eq_zero_iff.not.2 (hψ₀ x),
    nonempty_vectorFieldSpinCStructure_vectorField_equiv s o hψ hψ₀ hF hs⟩

end Surjective

end SpinCStructure

namespace VectorFieldClass

variable {X : Type*} [TopologicalSpace X] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContinuousFiberNorm F E] [T2Space X] [CompactSpace X]
  {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [ChartedSpace H X]
  (s : VectorBundleOrientation F E (Fin 3)) (o : Orientation ℝ ℝ³ (Fin 3))

variable (H) in
/-- **Turaev's classes of vector fields realize every `Spinᶜ` structure.** Let `E` be an oriented
rank-three bundle over a compact Hausdorff space locally homeomorphic to a normed space `H` of
dimension at most three, such as the tangent bundle of a closed oriented three-manifold. The classes
of `Spinᶜ` structures of nowhere vanishing sections of `E` are exactly the classes of `Spinᶜ`
structures inducing the given orientation. -/
theorem range_toSpinCIsoClass (hH : finrank ℝ H ≤ 3) (hF : finrank ℝ F = 3) :
    range (toSpinCIsoClass s o hF) =
      {c | ∀ x, c.fiberOrientation SpinCStructure.det_toSpecialOrthogonal_pos o x = s x} := by
  refine Subset.antisymm (range_subset_iff.2 fun v x ↦ fiberOrientation_toSpinCIsoClass s o hF v x)
    fun c hc ↦ ?_
  obtain ⟨t, rfl⟩ := SpinCStructure.IsoClass.exists_mk_eq c
  obtain ⟨V, hV, hV₀, h⟩ := t.exists_vectorFieldSpinCStructure_equiv H s o hH hF fun x ↦ by
    simpa using hc x
  exact ⟨mk hV hV₀, (toSpinCIsoClass_mk s o hF hV hV₀).trans
    (OrthonormalFrameLift.IsoClass.mk_eq_mk_iff.2 h)⟩

end VectorFieldClass

end TauCeti
