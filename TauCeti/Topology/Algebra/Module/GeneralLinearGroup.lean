/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.Topology.Algebra.Module.ModuleTopology
public import TauCeti.Algebra.Module.Equiv.AutCongr
public import TauCeti.LinearAlgebra.Matrix.ToLin

import TauCeti.Algebra.Module.Equiv.Basic

/-!
# The topology of linear automorphisms

The endomorphism algebra of a module over a topological commutative semiring has its canonical
module topology; it is finite and well behaved for finite free modules over a topological
commutative ring, such as finite-dimensional vector spaces or free modules over the adeles.
Mathlib's `IsModuleTopology.isTopologicalRing` supplies continuous composition. The unit
topology on that algebra records both an automorphism and its inverse. Transporting it
along Mathlib's `LinearMap.GeneralLinearGroup.generalLinearEquiv` equips linear automorphisms with
a topological group structure. In particular, continuity into this group is equivalent to
continuity of both the forward and inverse endomorphisms.
Conjugation by a linear equivalence `V ≃ₗ[K] W` acts on both the forward and the inverse
endomorphism by the linear map `LinearEquiv.conj`, so it is continuous between these groups
(`LinearEquiv.continuous_autCongr`). A finite basis of `V` identifies this group with the invertible
matrices over `K`, as topological groups (`Module.Basis.matrixLinearContinuousMulEquiv`).

Over a complete nontrivially normed field, a linear equivalence of `V` with a normed space `E`
identifies the endomorphism algebra of a finite-dimensional `V` with the operators on `E`, with
their norm topology (`LinearEquiv.endContinuousMulEquiv`).

Over a commutative ring, the endomorphism algebra of a finite free module is itself finite free,
so its module topology is Hausdorff when the ring is Hausdorff and locally compact when the ring
is locally compact. The unit topology inherits both properties, so the linear automorphisms of a
finite free module over a Hausdorff locally compact ring form a locally compact group. This is the
local-compactness input for the orthogonal point group over `ℝ` and `ℚ_p`, and it applies equally
to free modules over the adeles of a number field. Endomorphisms of a finite module act jointly
continuously on it (`TauCeti.instContinuousSMulModuleEnd`), and so do those of a finite-dimensional
Hausdorff topological vector space over a complete nontrivially normed field
(`TauCeti.instContinuousSMulModuleEndOfFiniteDimensional`). Evaluation of an automorphism and of its
inverse is jointly continuous (`TauCeti.continuous_linearEquiv_apply`,
`TauCeti.continuous_linearEquiv_symm_apply`), and so is multiplication by a unit of the scalar ring
(`TauCeti.continuous_linearEquiv_smulOfUnit`). Over a field
with the indiscrete topology, on the other hand, both the endomorphism algebra and the linear
automorphisms are indiscrete, so no proper nonempty subset of them is open or closed.

Over a commutative topological ring the determinant is continuous on endomorphisms, being a
polynomial in the matrix entries in any finite basis, and hence `LinearEquiv.det` is a continuous
homomorphism from linear automorphisms to the units of the ring.
-/

public section

namespace TauCeti

open scoped Topology

section EndTopology

variable {K V : Type*} [CommSemiring K] [TopologicalSpace K]
  [AddCommMonoid V] [Module K V]

/-- The endomorphism algebra carries the canonical module topology. -/
noncomputable instance instTopologicalSpaceModuleEnd : TopologicalSpace (Module.End K V) :=
  moduleTopology K (Module.End K V)

end EndTopology

section EndRing

variable {K V : Type*} [CommRing K] [TopologicalSpace K] [IsTopologicalRing K]
  [AddCommGroup V] [Module K V] [Module.Finite K (Module.End K V)]

/-- The endomorphism algebra is a topological ring when it is finite over the scalar ring. -/
instance instIsTopologicalRingModuleEnd : IsTopologicalRing (Module.End K V) :=
  IsModuleTopology.isTopologicalRing K (Module.End K V)

end EndRing

variable {K V : Type*} [CommSemiring K] [TopologicalSpace K]
  [AddCommMonoid V] [Module K V]

/-- A linear automorphism has the topology induced by its forward and inverse endomorphisms. -/
noncomputable instance instTopologicalSpaceLinearEquiv : TopologicalSpace (V ≃ₗ[K] V) :=
  TopologicalSpace.induced
    (LinearMap.GeneralLinearGroup.generalLinearEquiv K V).symm inferInstance

section TopologicalGroup

variable [ContinuousMul (Module.End K V)]

/-- Linear automorphisms form a topological group in the forward-and-inverse topology. -/
instance instIsTopologicalGroupLinearEquiv : IsTopologicalGroup (V ≃ₗ[K] V) :=
  isTopologicalGroup_induced
    (LinearMap.GeneralLinearGroup.generalLinearEquiv K V).symm.toMonoidHom

end TopologicalGroup

/-- The canonical equivalence between invertible endomorphisms and linear automorphisms is
continuous in both directions. -/
noncomputable def generalLinearContinuousMulEquiv :
    LinearMap.GeneralLinearGroup K V ≃ₜ* V ≃ₗ[K] V where
  __ := LinearMap.GeneralLinearGroup.generalLinearEquiv K V
  continuous_toFun := by
    apply continuous_induced_rng.mpr
    convert (continuous_id : Continuous (fun x : LinearMap.GeneralLinearGroup K V => x)) using 1
    funext x
    exact (LinearMap.GeneralLinearGroup.generalLinearEquiv K V).symm_apply_apply x
  continuous_invFun := continuous_induced_dom

/-- The topological equivalence has Mathlib's canonical algebraic equivalence as its underlying
multiplicative equivalence. -/
@[simp]
theorem coe_generalLinearContinuousMulEquiv :
    (generalLinearContinuousMulEquiv (K := K) (V := V) :
      LinearMap.GeneralLinearGroup K V ≃* V ≃ₗ[K] V) =
      LinearMap.GeneralLinearGroup.generalLinearEquiv K V := (rfl)

/-- The automorphism attached to an invertible endomorphism has that endomorphism as its underlying
linear map. -/
@[simp]
theorem coe_generalLinearContinuousMulEquiv_apply (u : LinearMap.GeneralLinearGroup K V) :
    ((generalLinearContinuousMulEquiv u : V ≃ₗ[K] V) : Module.End K V) = u :=
  (rfl)

/-- The invertible endomorphism attached to an automorphism is its underlying linear map. -/
@[simp]
theorem coe_generalLinearContinuousMulEquiv_symm_apply (g : V ≃ₗ[K] V) :
    ((generalLinearContinuousMulEquiv.symm g : LinearMap.GeneralLinearGroup K V) :
      Module.End K V) = g :=
  (rfl)

/-- A family of linear automorphisms is continuous exactly when its forward and inverse
endomorphisms are both continuous. -/
theorem continuous_linearEquiv_iff {X : Type*} [TopologicalSpace X]
    {f : X → V ≃ₗ[K] V} :
    Continuous f ↔
      Continuous (fun x => (f x : Module.End K V)) ∧
      Continuous (fun x => (((f x)⁻¹ : V ≃ₗ[K] V) : Module.End K V)) := by
  let e := generalLinearContinuousMulEquiv (K := K) (V := V)
  have h := e.symm.isEmbedding.isInducing.continuous_iff (f := f)
  rw [h, Units.continuous_iff]
  let g := LinearMap.GeneralLinearGroup.generalLinearEquiv K V
  have he : e.toMulEquiv = g := rfl
  have he_symm (a : V ≃ₗ[K] V) : e.symm.toHomeomorph a = g.symm a := by
    exact congrArg (fun t : LinearMap.GeneralLinearGroup K V ≃* V ≃ₗ[K] V =>
      t.symm a) he
  simp only [Function.comp_def, he_symm]
  dsimp only [g]
  have h_forward (a : V ≃ₗ[K] V) :
      (((LinearMap.GeneralLinearGroup.generalLinearEquiv K V).symm a :
        LinearMap.GeneralLinearGroup K V) : Module.End K V) = (a : Module.End K V) := rfl
  have h_inverse (a : V ≃ₗ[K] V) :
      (((((LinearMap.GeneralLinearGroup.generalLinearEquiv K V).symm a)⁻¹ :
        LinearMap.GeneralLinearGroup K V) : Module.End K V)) =
        ((a⁻¹ : V ≃ₗ[K] V) : Module.End K V) := rfl
  simp only [h_forward, h_inverse]

/-- The underlying endomorphism varies continuously with a linear automorphism. -/
@[fun_prop]
theorem continuous_linearEquiv_toLinearMap :
    Continuous (fun e : V ≃ₗ[K] V => (e : Module.End K V)) :=
  (continuous_linearEquiv_iff.mp (continuous_id : Continuous (fun e : V ≃ₗ[K] V => e))).1

section Evaluation

variable {K V : Type*} [CommRing K] [TopologicalSpace K] [IsTopologicalSemiring K]
  [AddCommGroup V] [Module K V] [TopologicalSpace V] [IsModuleTopology K V]
  [Module.Finite K V]

/-- Endomorphisms of a finite module act jointly continuously on it, for the module topologies. By
restriction to units, so does `LinearMap.GeneralLinearGroup K V`. -/
instance instContinuousSMulModuleEnd : ContinuousSMul (Module.End K V) V where
  continuous_smul := by
    have : ContinuousAdd V := IsModuleTopology.toContinuousAdd K V
    simp only [Module.End.smul_def]
    exact (IsModuleTopology.continuous_linearMap_apply_iff fun f : Module.End K V ↦ f).2
      fun v ↦ IsModuleTopology.continuous_of_linearMap
        ((LinearMap.applyₗ : V →ₗ[K] Module.End K V →ₗ[K] V) v)

/-- Evaluation of linear automorphisms on a finite module is jointly continuous for the
forward-and-inverse topology and the caller's module topology. -/
@[fun_prop]
theorem continuous_linearEquiv_apply :
    Continuous (fun p : (V ≃ₗ[K] V) × V ↦ p.1 p.2) :=
  ((continuous_linearEquiv_toLinearMap.comp continuous_fst).smul continuous_snd).congr
    fun _ ↦ by simp

/-- Evaluation of the inverse of a linear automorphism on a finite module is jointly continuous
for the forward-and-inverse topology and the caller's module topology. -/
@[fun_prop]
theorem continuous_linearEquiv_symm_apply :
    Continuous (fun p : (V ≃ₗ[K] V) × V ↦ p.1.symm p.2) :=
  (((continuous_linearEquiv_iff.mp continuous_id).2.comp continuous_fst).smul continuous_snd).congr
    fun _ ↦ by simp

/-- Endomorphisms of a finite-dimensional Hausdorff topological vector space over a complete
nontrivially normed field, with the module topology, act jointly continuously on the space. By
restriction to units, so does `LinearMap.GeneralLinearGroup 𝕜 E`. This is
`TauCeti.instContinuousSMulModuleEnd`, as the topology of such a space is its module topology. -/
instance instContinuousSMulModuleEndOfFiniteDimensional {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul 𝕜 E] [T2Space E] [FiniteDimensional 𝕜 E] :
    ContinuousSMul (Module.End 𝕜 E) E :=
  have : IsModuleTopology 𝕜 E := isModuleTopologyOfFiniteDimensional
  instContinuousSMulModuleEnd

end Evaluation

section SMul

variable {K V : Type*} [CommSemiring K] [TopologicalSpace K] [AddCommMonoid V] [Module K V]

/-- Multiplication by a unit of the scalar ring is a continuous map from the units to the linear
automorphisms with the forward-and-inverse topology. -/
@[fun_prop]
theorem continuous_linearEquiv_smulOfUnit :
    Continuous (LinearEquiv.smulOfUnit : Kˣ → V ≃ₗ[K] V) := by
  have : ContinuousSMul K (Module.End K V) := IsModuleTopology.toContinuousSMul K _
  refine continuous_linearEquiv_iff.mpr ⟨?_, ?_⟩
  · refine (Units.continuous_val.smul (continuous_const (y := (1 : Module.End K V)))).congr
      fun a ↦ ?_
    ext v
    simp
  · refine (Units.continuous_coe_inv.smul (continuous_const (y := (1 : Module.End K V)))).congr
      fun a ↦ ?_
    ext v
    simp

end SMul

section AutCongr

variable {W : Type*} [AddCommMonoid W] [Module K W]

/-- Conjugation by a linear equivalence is continuous for the forward-and-inverse topologies on
linear automorphisms: on both the forward and the inverse endomorphism it is the linear map
`LinearEquiv.conj e`, which is continuous for the module topologies. -/
@[fun_prop]
theorem _root_.LinearEquiv.continuous_autCongr (e : V ≃ₗ[K] W) :
    Continuous (LinearEquiv.autCongr e) := by
  have : ContinuousAdd (Module.End K W) := IsModuleTopology.toContinuousAdd K _
  have hconj : Continuous (e.conj : Module.End K V → Module.End K W) :=
    IsModuleTopology.continuous_of_linearMap e.conj.toLinearMap
  rw [continuous_linearEquiv_iff]
  refine ⟨(hconj.comp continuous_linearEquiv_toLinearMap).congr fun f ↦ ?_,
    (hconj.comp (continuous_linearEquiv_iff.mp continuous_id).2).congr fun f ↦ ?_⟩
  · ext m
    simp
  · ext m
    simp [LinearEquiv.autCongr_apply]

end AutCongr

section Basis

variable [TopologicalSpace V] [IsModuleTopology K V]

/-- A family of endomorphisms is continuous exactly when its values on the vectors of a finite
basis vary continuously. -/
theorem _root_.Module.Basis.continuous_iff_apply {X ι : Type*} [TopologicalSpace X]
    [Finite ι] (b : Module.Basis ι K V) (f : X → Module.End K V) :
    Continuous f ↔ ∀ i, Continuous (fun x ↦ f x (b i)) := by
  let _ : ContinuousAdd V := IsModuleTopology.toContinuousAdd K V
  let _ : ContinuousAdd (Module.End K V) :=
    IsModuleTopology.toContinuousAdd K (Module.End K V)
  constructor
  · intro hf i
    exact (IsModuleTopology.continuous_of_linearMap
      ((LinearMap.applyₗ : V →ₗ[K] Module.End K V →ₗ[K] V) (b i))).comp hf
  · intro h
    let : IsModuleTopology K (ι → V) := inferInstance
    have hvalues : Continuous (fun x i ↦ f x (b i)) := continuous_pi h
    have hconstr : Continuous ((b.constr K).toLinearMap : (ι → V) → Module.End K V) :=
      IsModuleTopology.continuous_of_linearMap (b.constr K).toLinearMap
    exact (hconstr.comp hvalues).congr fun x ↦ b.constr_self K (f x)

end Basis

section Matrix

variable {K V ι : Type*} [CommSemiring K] [TopologicalSpace K] [IsTopologicalSemiring K]
  [AddCommMonoid V] [Module K V] [Fintype ι] [DecidableEq ι]

/-- A finite basis identifies the invertible matrices with the linear automorphisms of its module,
as topological groups: `Module.Basis.matrixLinearEquiv` is a homeomorphism. -/
noncomputable def _root_.Module.Basis.matrixLinearContinuousMulEquiv (b : Module.Basis ι K V) :
    Matrix.GeneralLinearGroup ι K ≃ₜ* (V ≃ₗ[K] V) :=
  (Units.mapContinuousMulEquiv
    { (Matrix.toLinAlgEquiv b).toMulEquiv with
      continuous_toFun := by
        have : ContinuousAdd (Module.End K V) := IsModuleTopology.toContinuousAdd K _
        exact IsModuleTopology.continuous_of_linearMap (Matrix.toLinAlgEquiv b).toLinearMap
      continuous_invFun := IsModuleTopology.continuous_of_linearMap
        (Matrix.toLinAlgEquiv b).symm.toLinearMap }).trans generalLinearContinuousMulEquiv

/-- The topological isomorphism `b.matrixLinearContinuousMulEquiv` is `b.matrixLinearEquiv` on
elements. -/
@[simp]
theorem _root_.Module.Basis.matrixLinearContinuousMulEquiv_apply (b : Module.Basis ι K V)
    (g : Matrix.GeneralLinearGroup ι K) :
    b.matrixLinearContinuousMulEquiv g = b.matrixLinearEquiv g := by
  refine LinearEquiv.toLinearMap_injective (LinearMap.ext fun x ↦ ?_)
  rw [Module.Basis.matrixLinearContinuousMulEquiv, ContinuousMulEquiv.trans_apply,
    coe_generalLinearContinuousMulEquiv_apply, LinearEquiv.coe_toLinearMap,
    b.matrixLinearEquiv_apply, Matrix.toLin_apply]
  -- the endomorphism on the left is by definition `Matrix.toLinAlgEquiv b g`
  exact Matrix.toLinAlgEquiv_apply b g.val x

/-- The inverse of `b.matrixLinearContinuousMulEquiv` is the inverse of `b.matrixLinearEquiv` on
elements. -/
@[simp]
theorem _root_.Module.Basis.matrixLinearContinuousMulEquiv_symm_apply (b : Module.Basis ι K V)
    (e : V ≃ₗ[K] V) :
    b.matrixLinearContinuousMulEquiv.symm e = b.matrixLinearEquiv.symm e := by
  rw [ContinuousMulEquiv.symm_apply_eq, Module.Basis.matrixLinearContinuousMulEquiv_apply,
    MulEquiv.apply_symm_apply]

end Matrix

section Free

variable {K V : Type*} [CommRing K] [TopologicalSpace K] [IsTopologicalSemiring K]
  [AddCommGroup V] [Module K V] [Module.Free K V] [Module.Finite K V]

/-- The endomorphism algebra of a finite free module over a Hausdorff ring is Hausdorff. -/
instance instT2SpaceModuleEnd [T2Space K] : T2Space (Module.End K V) :=
  t2Space_moduleTopology

/-- The endomorphism algebra of a finite free module over a locally compact ring is locally
compact. -/
instance instLocallyCompactSpaceModuleEnd [LocallyCompactSpace K] :
    LocallyCompactSpace (Module.End K V) :=
  ModuleTopology.locallyCompactSpace (Module.Free.chooseBasis K (Module.End K V))

/-- The linear automorphisms of a finite free module over a Hausdorff ring form a Hausdorff
space. -/
instance instT2SpaceLinearEquiv [T2Space K] : T2Space (V ≃ₗ[K] V) :=
  (generalLinearContinuousMulEquiv (K := K) (V := V)).toHomeomorph.symm.isEmbedding.t2Space

end Free

section Normed

variable {𝕜 V E : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [AddCommGroup V] [Module 𝕜 V]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]

/-- A linear equivalence `e` of `V` with a finite-dimensional normed space `E` identifies the
endomorphisms of `V` with the continuous linear operators on `E`, topologically and
multiplicatively, by `f ↦ e ∘ f ∘ e⁻¹`. -/
noncomputable def _root_.LinearEquiv.endContinuousMulEquiv (e : V ≃ₗ[𝕜] E) :
    Module.End 𝕜 V ≃ₜ* (E →L[𝕜] E) where
  __ := ((e.conjAlgEquiv 𝕜).trans (Module.End.toContinuousLinearMap E)).toMulEquiv
  continuous_toFun := IsModuleTopology.continuous_of_linearMap
    ((e.conjAlgEquiv 𝕜).trans (Module.End.toContinuousLinearMap E)).toLinearMap
  continuous_invFun := by
    have : ContinuousAdd (Module.End 𝕜 V) := IsModuleTopology.toContinuousAdd 𝕜 _
    have : IsModuleTopology 𝕜 (E →L[𝕜] E) := isModuleTopologyOfFiniteDimensional
    exact IsModuleTopology.continuous_of_linearMap
      ((e.conjAlgEquiv 𝕜).trans (Module.End.toContinuousLinearMap E)).symm.toLinearMap

/-- `e.endContinuousMulEquiv f` is the operator `e ∘ f ∘ e⁻¹`. -/
@[simp]
theorem _root_.LinearEquiv.endContinuousMulEquiv_apply (e : V ≃ₗ[𝕜] E) (f : Module.End 𝕜 V)
    (x : E) : e.endContinuousMulEquiv f x = e (f (e.symm x)) :=
  (rfl)

/-- The endomorphism of `V` corresponding to an operator `A` on `E` is `e⁻¹ ∘ A ∘ e`. -/
@[simp]
theorem _root_.LinearEquiv.endContinuousMulEquiv_symm_apply (e : V ≃ₗ[𝕜] E) (A : E →L[𝕜] E)
    (v : V) : e.endContinuousMulEquiv.symm A v = e.symm (A (e v)) :=
  (rfl)

end Normed

section Indiscrete

variable {K V : Type*} [CommSemiring K] [TopologicalSpace K] [IndiscreteTopology K]
  [AddCommMonoid V] [Module K V]

/-- The endomorphism algebra over a scalar ring with the indiscrete topology is indiscrete. -/
instance instIndiscreteTopologyModuleEnd : IndiscreteTopology (Module.End K V) :=
  have := IsModuleTopology.toContinuousSMul K (Module.End K V)
  IndiscreteTopology.of_continuousSMul K (Module.End K V)

/-- The linear automorphisms over a scalar ring with the indiscrete topology form an indiscrete
space. -/
instance instIndiscreteTopologyLinearEquiv : IndiscreteTopology (V ≃ₗ[K] V) := by
  have : IndiscreteTopology (Module.End K V)ᵐᵒᵖ := MulOpposite.opHomeomorph.indiscreteTopology
  have : IndiscreteTopology (LinearMap.GeneralLinearGroup K V) :=
    Units.isInducing_embedProduct.indiscreteTopology
  exact generalLinearContinuousMulEquiv.toHomeomorph.indiscreteTopology

end Indiscrete

section LocallyCompact

variable {K V : Type*} [CommRing K] [TopologicalSpace K] [IsTopologicalRing K] [T2Space K]
  [LocallyCompactSpace K] [AddCommGroup V] [Module K V] [Module.Free K V] [Module.Finite K V]

/-- The linear automorphisms of a finite free module over a Hausdorff locally compact ring form a
locally compact group. -/
instance instLocallyCompactSpaceLinearEquiv : LocallyCompactSpace (V ≃ₗ[K] V) :=
  (generalLinearContinuousMulEquiv (K := K) (V := V)).toHomeomorph.locallyCompactSpace_iff.mp
    inferInstance

end LocallyCompact

section Det

variable {K V : Type*} [CommRing K] [TopologicalSpace K] [IsTopologicalRing K]
  [AddCommGroup V] [Module K V]

/-- The determinant of an endomorphism is continuous in the module topology: in a finite basis it
is a polynomial in the matrix entries, and without a finite basis it is the constant `1`. -/
@[fun_prop]
theorem continuous_linearMap_det : Continuous (LinearMap.det : Module.End K V → K) := by
  classical
  by_cases H : ∃ s : Finset V, Nonempty (Module.Basis s K V)
  · obtain ⟨s, ⟨b⟩⟩ := H
    have h : Continuous (LinearMap.toMatrix b b : Module.End K V → Matrix s s K) :=
      IsModuleTopology.continuous_of_linearMap (LinearMap.toMatrix b b).toLinearMap
    exact h.matrix_det.congr fun f ↦ LinearMap.det_toMatrix b f
  · simp only [LinearMap.coe_det, H, dite_false]
    exact continuous_const

/-- The determinant of a linear automorphism is continuous as a map to the units of the scalar
ring. -/
@[fun_prop]
theorem continuous_linearEquiv_det :
    Continuous (LinearEquiv.det : (V ≃ₗ[K] V) → Kˣ) := by
  refine Units.continuous_iff.mpr ⟨?_, ?_⟩
  · simp_rw [Function.comp_def, LinearEquiv.coe_det]
    exact continuous_linearMap_det.comp continuous_linearEquiv_toLinearMap
  · simp_rw [LinearEquiv.coe_inv_det]
    exact continuous_linearMap_det.comp
      (continuous_linearEquiv_iff.mp (continuous_id : Continuous fun e : V ≃ₗ[K] V ↦ e)).2

end Det

end TauCeti
