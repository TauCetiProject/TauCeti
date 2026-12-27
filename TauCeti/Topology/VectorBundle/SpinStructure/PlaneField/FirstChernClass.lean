/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Orientation.SectionOrthogonal
public import TauCeti.Topology.VectorBundle.SpinStructure.FirstChernClass
public import TauCeti.Topology.VectorBundle.SpinStructure.PlaneField.Turaev
import TauCeti.LinearAlgebra.Complex.Realification.Index
import TauCeti.Topology.VectorBundle.SpinStructure.PlaneField.Determinant

/-!
# The first Chern class of a class of vector fields

Let `E → X` be an oriented rank-three real vector bundle with fibre inner products, such as the
tangent bundle of a closed oriented Riemannian three-manifold, and let `V` be a nowhere vanishing
section. The orthogonal plane field `V^⊥` is oriented so that `(V, f₁, f₂)` is a positive frame of
`E` whenever `(f₁, f₂)` is one of `V^⊥`; as an oriented plane bundle it is a complex line bundle,
whose first Chern class is its Euler class `e(V^⊥) ∈ H²(X; ℤ)`
(`TauCeti.VectorBundleOrientation.orthogonalEulerClass`). This file proves

`c₁(𝔰(V)) = e(V^⊥)`

for the `Spinᶜ` structure `𝔰(V)` of `V`
(`TauCeti.OrthonormalFrameBundle.firstChernClass_vectorFieldSpinCStructure`): the determinant line
of `𝔰(V)` is the plane field, by `[[p, 1], w] ↦ p (Re w e₁ + Im w e₂)` for the frames `p` adapted
to `V` (`TauCeti.OrthonormalFrameBundle.planeFieldDeterminantLineEquivPlane`), and this
identification carries the complex orientation, given by `[[p, 1], 1]` and `[[p, 1], i]`, to that of
the frame `(p e₁, p e₂)`.

The frames adapted to `V` carry an orientation `o` of `ℝ³` to that of `E`. The identity is for the
standard orientation `o`, that of `(e₀, e₁, e₂)`. For the opposite one the frames `p` make
`(V, p e₁, p e₂)` negative, and the class changes sign.

**Classes of vector fields.** Homologous vector fields have equivalent `Spinᶜ` structures, so
`V ↦ e(V^⊥)` descends to Turaev's classes of vector fields
(`TauCeti.VectorFieldClass.firstChernClass`), and it is the first Chern class of the associated
class of `Spinᶜ` structures (`TauCeti.VectorFieldClass.firstChernClass_toSpinCIsoClass`). Since
`(-V)^⊥` is `V^⊥` with the opposite orientation, `c₁(-c) = -c₁(c)`
(`TauCeti.VectorFieldClass.firstChernClass_neg`), as expected from the fact that `-V` represents
the conjugate `Spinᶜ` structure.

## Main definitions

* `TauCeti.VectorFieldClass.firstChernClass`: the first Chern class of the orthogonal plane field,
  as a function of the class of a nowhere vanishing section.

## Main results

* `TauCeti.OrthonormalFrameBundle.firstChernClass_planeFieldSpinCStructure_eq_orthogonalEulerClass`,
  `TauCeti.OrthonormalFrameBundle.firstChernClass_vectorFieldSpinCStructure`: `c₁(𝔰(V)) = e(V^⊥)`.
* `TauCeti.VectorFieldClass.firstChernClass_toSpinCIsoClass`: the first Chern class of a class of
  vector fields is that of its class of `Spinᶜ` structures.
* `TauCeti.VectorFieldClass.firstChernClass_neg`: reversing the vector field negates it.

## References

* V. Turaev, *Torsion invariants of `Spinᶜ`-structures on 3-manifolds*, Mathematical Research
  Letters 4, 679–695.
* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, arXiv:math/0101206, Section 2.6.
* P. B. Kronheimer and T. S. Mrowka, *Monopoles and contact structures*, Inventiones
  Mathematicae 130 (1997), 209–255 (the canonical `Spinᶜ` structure of an oriented plane field,
  whose determinant line is the plane field).
-/

public section

noncomputable section

open Bundle Module

namespace TauCeti

/-- The Euclidean space `ℝ³`. -/
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The standard orientation of `ℝ³`, that of `(e₀, e₁, e₂)`. -/
local notation "o₀" =>
  Basis.orientation (OrthonormalBasis.toBasis (EuclideanSpace.basisFun (Fin 3) ℝ))

variable {X : Type} [TopologicalSpace X] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContinuousFiberNorm F E] (s : VectorBundleOrientation F E (Fin 3)) {R V : ∀ x, E x}

namespace OrthonormalFrameBundle

/-- Over every point the determinant line of `𝔰_ξ` has a real basis `u, i u`, positive for its
complex orientation, that the comparison with the plane field sends to `p e₁, p e₂` for a frame `p`
adapted to `R`, so that `R x, p e₁, p e₂` is a positive basis of `E x`. -/
private theorem exists_basis_determinantLine
    (hR : Continuous fun x ↦ (⟨x, R x⟩ : TotalSpace F E)) (hR₁ : ∀ x, ‖R x‖ = 1)
    (hF : finrank ℝ F = 3) (x : X) :
    ∃ (b : Basis (Fin 1) ℂ ((planeFieldSpinCStructure s o₀ hR hR₁ hF).determinantLine x))
      (c : Basis (Fin 3) ℝ (E x)), c.orientation = s x ∧ c 0 = R x ∧
        ∀ i, c i.succ = planeFieldDeterminantLineEquivPlane s o₀ hR hR₁ hF x
          (b.complexToReal.reindex (complexRealIndexEquiv 1) i) := by
  let p : (planeFieldFrameLift s o₀ hR hR₁ hF).P x := Classical.arbitrary _
  let v : (planeFieldSpinCStructure s o₀ hR hR₁ hF).determinantLine x :=
    AssociatedBundle.mk _ (planeFieldSpinCStructureInl s o₀ hR hR₁ hF p)
      (SpinCStructure.DeterminantModel.toComplex.symm 1)
  have hφ (z : ℂ) : (planeFieldDeterminantLineEquivPlane s o₀ hR hR₁ hF x (z • v) : E x) =
      p.val.frame (axisPlaneInclusion z) := by
    rw [← AssociatedBundle.mk_smul_scalar, planeFieldDeterminantLineEquivPlane_mk_inl]
    simp
  have hv : v ≠ 0 := fun h ↦ by
    have h1 := hφ 1
    rw [h, smul_zero, map_zero, axisPlaneInclusion_one, Submodule.coe_zero, eq_comm,
      map_eq_zero_iff _ p.val.frame.injective] at h1
    simpa using congrArg (fun w : ℝ³ ↦ w 1) h1
  refine ⟨FiniteDimensional.basisSingleton (Fin 1)
      (SpinCStructure.finrank_determinantLine _ x) v hv,
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map p.val.frame.toLinearEquiv, ?_, ?_, fun i ↦ ?_⟩
  · rw [Basis.orientation_map]
    exact orientation_map_planeFieldFrameLift_frame s o₀ hR hR₁ hF p
  · simp
  · obtain ⟨⟨j, k⟩, rfl⟩ := (complexRealIndexEquiv 1).surjective i
    obtain rfl := Subsingleton.elim j 0
    rw [Basis.reindex_apply, Equiv.symm_apply_apply, Basis.complexToReal_apply,
      FiniteDimensional.basisSingleton_apply, hφ]
    fin_cases k
    · simpa using congrArg (fun i : Fin 2 ↦ EuclideanSpace.single i.succ (1 : ℝ))
        (complexRealIndexEquiv_apply_zero 1 0)
    · simpa using congrArg (fun i : Fin 2 ↦ EuclideanSpace.single i.succ (1 : ℝ))
        (complexRealIndexEquiv_apply_one 1 0)

/-- **The first Chern class of the `Spinᶜ` structure of a plane field is the Euler class of the
plane field**: `c₁(𝔰_ξ) = e(ξ)` for `ξ = R^⊥`, where `R` is a continuous section of unit vectors of
an oriented rank-three bundle. -/
theorem firstChernClass_planeFieldSpinCStructure_eq_orthogonalEulerClass
    (hR : Continuous fun x ↦ (⟨x, R x⟩ : TotalSpace F E)) (hR₁ : ∀ x, ‖R x‖ = 1)
    (hR₀ : ∀ x, R x ≠ 0) (hF : finrank ℝ F = 3) :
    (planeFieldSpinCStructure s o₀ hR hR₁ hF).firstChernClass =
      s.orthogonalEulerClass hR hR₀ hF := by
  rw [SpinCStructure.firstChernClass_def, lineFirstChernClass_def, complexEulerClass_def]
  refine s.eulerClass_eq_orthogonalEulerClass hR hR₀ hF _ _
    (planeFieldDeterminantLineEquivPlane s o₀ hR hR₁ hF)
    continuous_planeFieldDeterminantLineEquivPlane fun x ↦ ?_
  obtain ⟨b, c, hc, hc₀, hcb⟩ := exists_basis_determinantLine s hR hR₁ hF x
  refine ⟨_, c, ?_, hc, hc₀ ▸ SameRay.rfl, hcb⟩
  have := VectorBundle.finiteDimensional ℂ (SpinCStructure.DeterminantModel 3)
    (planeFieldSpinCStructure s o₀ hR hR₁ hF).determinantLine x
  rw [Basis.orientation_reindex, b.complexOrientation_eq_reindex
      (SpinCStructure.finrank_determinantLine _ x).symm,
    VectorBundleOrientation.reindex_apply, VectorBundleOrientation.complex_apply]
  exact (Orientation.reindex_finCongr_reindex_finCongr ..).symm

/-- **The first Chern class of the `Spinᶜ` structure of a vector field is the Euler class of its
orthogonal plane field**: `c₁(𝔰(V)) = e(V^⊥)` for a continuous nowhere vanishing section `V` of an
oriented rank-three bundle. -/
theorem firstChernClass_vectorFieldSpinCStructure
    (hV : Continuous fun x ↦ (⟨x, V x⟩ : TotalSpace F E)) (hV₀ : ∀ x, V x ≠ 0)
    (hF : finrank ℝ F = 3) :
    (vectorFieldSpinCStructure s o₀ hV hV₀ hF).firstChernClass =
      s.orthogonalEulerClass hV hV₀ hF := by
  rw [vectorFieldSpinCStructure_eq,
    firstChernClass_planeFieldSpinCStructure_eq_orthogonalEulerClass s _ _
      (fun x ↦ (NormedSpace.normalize_eq_zero_iff _).not.2 (hV₀ x))]
  exact s.orthogonalEulerClass_eq_of_sameRay _ _ hV hV₀ hF fun x ↦
    SameRay.sameRay_nonneg_smul_left _ (inv_nonneg.2 (norm_nonneg _))

end OrthonormalFrameBundle

namespace VectorFieldClass

variable [T2Space X] [ParacompactSpace X]

/-- **The first Chern class of a class of vector fields**: the class `e(V^⊥) ∈ H²(X; ℤ)` of the
oriented plane field orthogonal to a nowhere vanishing section `V` of an oriented rank-three bundle,
as a function of the class of `V` under Turaev's homology relation. -/
def firstChernClass (hF : finrank ℝ F = 3) (c : VectorFieldClass F E) :
    (TopCat.of X).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 2 :=
  c.lift (fun _ hV hV₀ ↦ s.orthogonalEulerClass hV hV₀ hF) fun _ _ hV hV₀ hW hW₀ h ↦ by
    obtain ⟨φ⟩ :=
      OrthonormalFrameBundle.nonempty_vectorFieldSpinCStructure_equiv_of_homologousOffBall s o₀
        hV hV₀ hW hW₀ hF h
    rw [← OrthonormalFrameBundle.firstChernClass_vectorFieldSpinCStructure,
      ← OrthonormalFrameBundle.firstChernClass_vectorFieldSpinCStructure, φ.firstChernClass_eq]

/-- The first Chern class of the class of `V` is the Euler class of the plane field `V^⊥`. -/
@[simp]
theorem firstChernClass_mk (hF : finrank ℝ F = 3)
    (hV : Continuous fun x ↦ (⟨x, V x⟩ : TotalSpace F E)) (hV₀ : ∀ x, V x ≠ 0) :
    (mk hV hV₀).firstChernClass s hF = s.orthogonalEulerClass hV hV₀ hF :=
  lift_mk ..

/-- **The first Chern class of a class of vector fields is that of its `Spinᶜ` structures.** -/
@[simp]
theorem firstChernClass_toSpinCIsoClass (hF : finrank ℝ F = 3) (c : VectorFieldClass F E) :
    (c.toSpinCIsoClass s o₀ hF).firstChernClass = c.firstChernClass s hF := by
  induction c using VectorFieldClass.ind with
  | mk V hV hV₀ =>
    rw [toSpinCIsoClass_mk, SpinCStructure.IsoClass.firstChernClass_mk,
      OrthonormalFrameBundle.firstChernClass_vectorFieldSpinCStructure, firstChernClass_mk]

/-- **Reversing a vector field negates the first Chern class**: `c₁(-c) = -c₁(c)`. -/
@[simp]
theorem firstChernClass_neg (hF : finrank ℝ F = 3) (c : VectorFieldClass F E) :
    (-c).firstChernClass s hF = -c.firstChernClass s hF := by
  induction c using VectorFieldClass.ind with
  | mk V hV hV₀ =>
    have hV' := hV.neg_totalSpace ℝ
    have hV₀' (x : X) : -V x ≠ 0 := neg_ne_zero.2 (hV₀ x)
    rw [neg_mk hV hV₀ hV' hV₀', firstChernClass_mk, firstChernClass_mk,
      s.orthogonalEulerClass_neg_section hV hV₀ hF hV' hV₀']

end VectorFieldClass

end TauCeti
