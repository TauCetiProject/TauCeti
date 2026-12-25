/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.Topology.Algebra.Module.Equiv.Basic
public import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Topology.Algebra.Group.Basic
import TauCeti.LinearAlgebra.TensorProduct.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# The contraction topology on a coefficient extension

Let `O` be a module over a commutative ring `R` and let `M` be an `R`-module with a topology.
Every linear form `φ` on `O` gives a contraction `O ⊗[R] M → M`, `a ⊗ m ↦ φ a • m`. The
*contraction topology* `TauCeti.contractionTopology R O M` on `O ⊗[R] M` is the coarsest topology
for which all these contractions are continuous.

When `O` has a finite basis `b`, the contractions against the coordinate forms of `b` identify
`O ⊗[R] M` with `ι → M` (`Module.Basis.contractionTopologyEquivPi`), and this identification is a
homeomorphism onto the product topology as soon as `M` has continuous addition and continuous
scalar multiplication by each element of `R`. So for a finite free coefficient module the
contraction topology is the product topology in any basis, and it is compact or Hausdorff when
`M` is. Linear maps `M → N` that are continuous stay continuous after tensoring with `O`, and
multiplication by an element of a coefficient algebra `O` is continuous. When the coefficient
algebra `O` is finite free and carries its `R`-module topology, the scalar action of `O` is even
jointly continuous; for a compact, totally disconnected `M` with continuous `R`-action this makes
`O ⊗[R] M` a compact module over `O`.

This is the topology used to extend the coefficients of a compact module along a finite free
ring extension, such as from `ℤ_[p]` to the integers of an unramified extension of `ℚ_[p]`. No
topology on `R` or on `O` is used. In contrast with `moduleTopology O (O ⊗[R] M)`, the given
topology of `M` is kept even when `M` is not finitely generated, as for compact inverse limits.

The topology is a definition rather than an instance, since `O ⊗[R] M` may carry other
topologies; statements below install it as a local instance.

## Main definitions

* `TauCeti.contractionTopology R O M`: the contraction topology on `O ⊗[R] M`.
* `Module.Basis.contractionTopologyEquivPi`: for a finite basis of `O`, the continuous linear
  equivalence `O ⊗[R] M ≃L[R] (ι → M)` given by the coordinates.

## Main results

* `TauCeti.continuous_contractionTopology_iff`: a map into `O ⊗[R] M` is continuous exactly when
  its contractions are continuous.
* `TauCeti.continuous_lTensor_contractionTopology`: tensoring a continuous linear map with `O`
  gives a continuous map.
* `TauCeti.compactSpace_contractionTopology` and `TauCeti.t2Space_contractionTopology`:
  compactness and separation pass from `M` to `O ⊗[R] M` for finite free, respectively free, `O`.
* `TauCeti.totallyDisconnectedSpace_contractionTopology`: total disconnectedness passes from `M`
  to `O ⊗[R] M` for finite free `O`.
* `TauCeti.continuousSMul_left_contractionTopology`: the scalar action of a finite free
  coefficient algebra with its module topology is jointly continuous.

## References

* A. A. Burungale, S. Kobayashi and K. Ota, *Rubin's conjecture on local units in the
  anticyclotomic tower at inert primes*, Annals of Mathematics 194 (2021), §2.
-/

public section

noncomputable section

open TensorProduct

namespace TauCeti

variable (R O M : Type*) [CommSemiring R] [AddCommMonoid O] [Module R O] [AddCommMonoid M]
  [Module R M] [TopologicalSpace M]

/-- **The contraction topology** on `O ⊗[R] M`: the coarsest topology making the contraction
`a ⊗ m ↦ φ a • m` continuous for every linear form `φ` on `O`. It is not an instance, since
`O ⊗[R] M` may carry other topologies. -/
@[instance_reducible]
def contractionTopology : TopologicalSpace (O ⊗[R] M) :=
  ⨅ φ : Module.Dual R O, .induced (fun x ↦ TensorProduct.lid R M (φ.rTensor M x)) inferInstance

attribute [local instance] contractionTopology

variable {R O M}

/-- Each contraction against a linear form on `O` is continuous for the contraction topology. -/
@[fun_prop]
theorem continuous_contraction (φ : Module.Dual R O) :
    Continuous fun x : O ⊗[R] M ↦ TensorProduct.lid R M (φ.rTensor M x) :=
  continuous_iInf_dom continuous_induced_dom

/-- A map into `O ⊗[R] M` is continuous for the contraction topology exactly when its
contraction against every linear form on `O` is continuous. -/
theorem continuous_contractionTopology_iff {X : Type*} [TopologicalSpace X] {f : X → O ⊗[R] M} :
    Continuous f ↔
      ∀ φ : Module.Dual R O, Continuous fun x ↦ TensorProduct.lid R M (φ.rTensor M (f x)) :=
  continuous_iInf_rng.trans (forall_congr' fun _ ↦ continuous_induced_rng)

/-- Addition is continuous for the contraction topology when it is continuous on `M`. -/
theorem continuousAdd_contractionTopology [ContinuousAdd M] : ContinuousAdd (O ⊗[R] M) where
  continuous_add := continuous_contractionTopology_iff.mpr fun φ ↦ by
    simp only [map_add]
    exact ((continuous_contraction φ).comp continuous_fst).add
      ((continuous_contraction (M := M) φ).comp continuous_snd)

/-- Multiplication by an element of `R` is continuous for the contraction topology when it is
continuous on `M`. -/
theorem continuousConstSMul_contractionTopology [ContinuousConstSMul R M] :
    ContinuousConstSMul R (O ⊗[R] M) where
  continuous_const_smul r := continuous_contractionTopology_iff.mpr fun φ ↦ by
    simpa only [map_smul, Function.comp_def] using
      (continuous_const_smul r).comp (continuous_contraction (M := M) φ)

/-- Tensoring a continuous linear map with `O` gives a continuous map for the contraction
topologies. -/
@[fun_prop]
theorem continuous_lTensor_contractionTopology {N : Type*} [AddCommMonoid N] [Module R N]
    [TopologicalSpace N] {f : M →ₗ[R] N} (hf : Continuous f) :
    Continuous (f.lTensor O) := by
  refine continuous_contractionTopology_iff.mpr fun φ ↦ ?_
  simpa only [← LinearMap.lTensor_rTensor_comm, LinearMap.lid_lTensor_apply, Function.comp_def]
    using hf.comp (continuous_contraction (M := M) φ)

/-- Multiplication by an element of a coefficient algebra `O` is continuous for the contraction
topology. -/
theorem continuousConstSMul_left_contractionTopology {O : Type*} [Semiring O] [Algebra R O] :
    ContinuousConstSMul O (O ⊗[R] M) where
  continuous_const_smul a := continuous_contractionTopology_iff.mpr fun φ ↦ by
    have h (x : O ⊗[R] M) :
        TensorProduct.lid R M (φ.rTensor M (a • x)) =
          TensorProduct.lid R M ((φ ∘ₗ LinearMap.mulLeft R a).rTensor M x) := by
      induction x using TensorProduct.inductionOn with
      | tmul b m => simp [TensorProduct.smul_tmul']
      | add x y hx hy => simp only [smul_add, map_add, hx, hy]
    simpa only [h] using continuous_contraction (φ ∘ₗ LinearMap.mulLeft R a)

/-- For a free coefficient module, the contraction topology is Hausdorff when `M` is. -/
theorem t2Space_contractionTopology [Module.Free R O] [T2Space M] : T2Space (O ⊗[R] M) := by
  let b := Module.Free.chooseBasis R O
  refine T2Space.of_injective_continuous (f := fun (x : O ⊗[R] M) (φ : Module.Dual R O) ↦
    TensorProduct.lid R M (φ.rTensor M x)) (fun x y hxy ↦ ?_) (continuous_pi continuous_contraction)
  apply (TensorProduct.equivFinsuppOfBasisLeft b).injective
  ext i
  simpa only [TensorProduct.equivFinsuppOfBasisLeft_apply] using congr_fun hxy (b.coord i)

end TauCeti

namespace Module.Basis

open TauCeti

variable {R O M ι : Type*} [CommSemiring R] [AddCommMonoid O] [Module R O] [AddCommMonoid M]
  [Module R M] [TopologicalSpace M] [ContinuousAdd M] [ContinuousConstSMul R M] [Fintype ι]
  [DecidableEq ι]

attribute [local instance] contractionTopology

/-- **Coordinates in the contraction topology.** A finite basis `b` of `O` identifies
`O ⊗[R] M` with `ι → M`, sending `x` to its contractions against the coordinate forms of `b`;
this is a homeomorphism for the contraction topology. -/
def contractionTopologyEquivPi (b : Basis ι R O) : O ⊗[R] M ≃L[R] (ι → M) where
  toLinearEquiv :=
    TensorProduct.equivFinsuppOfBasisLeft b ≪≫ₗ Finsupp.linearEquivFunOnFinite R M ι
  continuous_toFun := continuous_pi fun i ↦
    (continuous_contraction (M := M) (b.coord i)).congr fun x ↦ by
      simp [TensorProduct.equivFinsuppOfBasisLeft_apply]
  continuous_invFun := continuous_contractionTopology_iff.mpr fun φ ↦ by
    have h (y : ι → M) :
        TensorProduct.lid R M (φ.rTensor M
          ((TensorProduct.equivFinsuppOfBasisLeft b).symm
            ((Finsupp.linearEquivFunOnFinite R M ι).symm y))) = ∑ i, φ (b i) • y i := by
      simp [Finsupp.sum_fintype]
    simp only [LinearEquiv.invFun_eq_symm, LinearEquiv.trans_symm, LinearEquiv.trans_apply, h]
    fun_prop

/-- The `i`-th coordinate of `x` is its contraction against the `i`-th coordinate form. -/
@[simp]
theorem contractionTopologyEquivPi_apply (b : Basis ι R O) (x : O ⊗[R] M) (i : ι) :
    b.contractionTopologyEquivPi x i = TensorProduct.lid R M ((b.coord i).rTensor M x) := by
  simp [contractionTopologyEquivPi, TensorProduct.equivFinsuppOfBasisLeft_apply]

/-- The family `y` of coordinates corresponds to `∑ i, b i ⊗ y i`. -/
@[simp]
theorem contractionTopologyEquivPi_symm_apply (b : Basis ι R O) (y : ι → M) :
    b.contractionTopologyEquivPi.symm y = ∑ i, b i ⊗ₜ[R] y i := by
  rw [ContinuousLinearEquiv.symm_apply_eq]
  ext i
  simp [Finsupp.single_apply]

end Module.Basis

namespace TauCeti

variable {R O M : Type*} [CommSemiring R] [AddCommMonoid O] [Module R O] [AddCommMonoid M]
  [Module R M] [TopologicalSpace M]

attribute [local instance] contractionTopology

/-- For a finite free coefficient module, the contraction topology is compact when `M` is. -/
theorem compactSpace_contractionTopology [Module.Free R O] [Module.Finite R O] [CompactSpace M]
    [ContinuousAdd M] [ContinuousConstSMul R M] : CompactSpace (O ⊗[R] M) := by
  classical
  exact (Module.Free.chooseBasis R O).contractionTopologyEquivPi.symm.toHomeomorph.compactSpace

/-- For a finite free coefficient module, the contraction topology is totally disconnected when
`M` is. -/
theorem totallyDisconnectedSpace_contractionTopology [Module.Free R O] [Module.Finite R O]
    [TotallyDisconnectedSpace M] [ContinuousAdd M] [ContinuousConstSMul R M] :
    TotallyDisconnectedSpace (O ⊗[R] M) := by
  classical
  exact (Module.Free.chooseBasis R O).contractionTopologyEquivPi.symm.toHomeomorph
    |>.totallyDisconnectedSpace

/-- Over a ring, the contraction topology is a group topology when addition on `M` is continuous.
Negation of `O ⊗[R] M` comes from `O`, so `M` itself need not be a group. -/
theorem isTopologicalAddGroup_contractionTopology {R O : Type*} [CommRing R] [AddCommGroup O]
    [Module R O] [Module R M] [ContinuousAdd M] : IsTopologicalAddGroup (O ⊗[R] M) where
  toContinuousAdd := continuousAdd_contractionTopology
  continuous_neg := continuous_contractionTopology_iff.mpr fun φ ↦ by
    have h (x : O ⊗[R] M) :
        TensorProduct.lid R M (φ.rTensor M (-x)) = TensorProduct.lid R M ((-φ).rTensor M x) := by
      induction x using TensorProduct.inductionOn with
      | tmul a m => simp [← TensorProduct.neg_tmul]
      | add x y hx hy => simp only [neg_add, map_add, hx, hy]
    simpa only [h] using continuous_contraction (M := M) (-φ)

/-- **The scalar action of a coefficient algebra is jointly continuous.** If `O` is a finite free
`R`-algebra carrying its `R`-module topology, and the scalar action of `R` on `M` is continuous,
then the scalar action `O × (O ⊗[R] M) → O ⊗[R] M` is continuous for the contraction topology. -/
theorem continuousSMul_left_contractionTopology {R O : Type*} [CommSemiring R]
    [TopologicalSpace R] [IsTopologicalSemiring R] [Semiring O] [Algebra R O] [TopologicalSpace O]
    [IsModuleTopology R O] [Module.Free R O] [Module.Finite R O] [Module R M] [ContinuousAdd M]
    [ContinuousSMul R M] : ContinuousSMul O (O ⊗[R] M) where
  continuous_smul := continuous_contractionTopology_iff.mpr fun φ ↦ by
    classical
    let b := Module.Free.chooseBasis R O
    -- In the basis `b`, the contraction of `a • x` against `φ` is `∑ i, φ (a * b i) • x i`, where
    -- `x i` is the contraction of `x` against the `i`-th coordinate form.
    have h (a : O) (x : O ⊗[R] M) :
        TensorProduct.lid R M (φ.rTensor M (a • x)) =
          ∑ i, φ (a * b i) • TensorProduct.lid R M ((b.coord i).rTensor M x) := by
      induction x using TensorProduct.inductionOn with
      | tmul c m =>
        simp only [TensorProduct.smul_tmul', smul_eq_mul, LinearMap.rTensor_tmul,
          TensorProduct.lid_tmul, Module.Basis.coord_apply, smul_smul, ← Finset.sum_smul]
        congr 1
        conv_lhs => rw [← b.sum_repr c, Finset.mul_sum, map_sum]
        simp only [mul_smul_comm, map_smul, smul_eq_mul]
        exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      | add x y hx hy => simp only [smul_add, map_add, hx, hy, ← Finset.sum_add_distrib]
    simp only [h]
    refine continuous_finsetSum _ fun i _ ↦ ?_
    exact ((IsModuleTopology.continuous_of_linearMap (φ ∘ₗ LinearMap.mulRight R (b i))).comp
      continuous_fst).smul ((continuous_contraction (b.coord i)).comp continuous_snd)

end TauCeti
