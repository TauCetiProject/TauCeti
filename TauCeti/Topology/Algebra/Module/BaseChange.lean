/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Module.GeneralLinearGroup
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.IsTensorProduct
import TauCeti.LinearAlgebra.Dimension.BaseChange
import TauCeti.Topology.Algebra.Module.ModuleTopology
import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree

/-!
# Continuity of extension of scalars

Let `K → L` be a continuous homomorphism of commutative semirings carrying topologies and let
`V` be a `K`-module. Extension of scalars sends an endomorphism of `V` to an endomorphism of
`L ⊗[K] V`. This operation is continuous for the canonical module topologies: it is semilinear
with respect to `K → L`. Consequently scalar extension also gives a continuous homomorphism
between the corresponding general linear groups.

These results provide the topological infrastructure for localizing matrix-defined point groups.

Let `W` be the base change to `L` of a `K`-module `V`, with its module topology over `L`. If `V` is
free and `L` is Hausdorff, so is `W`, by the coordinates in a basis. If `V` is finite and `L` is
locally compact or second countable, so is `W`, as an open quotient of `Lⁿ`. The base change of a
finite `K`-algebra is a topological ring. For `K` a number field and `L` its adele ring, this is the
topology of the adelic points of a vector space or an algebra over `K`.

## Main results

* `LinearMap.continuous_baseChange`: scalar extension of endomorphisms is continuous.
* `LinearEquiv.continuous_baseChange`: scalar extension of linear automorphisms is continuous.
* `IsBaseChange.t2Space`, `IsBaseChange.locallyCompactSpace`,
  `IsBaseChange.secondCountableTopology`: topological properties of a base change of a module.
* `IsBaseChange.isTopologicalRing`: the base change of a finite algebra is a topological ring.
-/

public section

open scoped TensorProduct

namespace LinearMap

universe u v w

variable {K : Type u} {L : Type v} {V : Type w}
  [CommSemiring K] [CommSemiring L] [Algebra K L]
  [TopologicalSpace K] [TopologicalSpace L]
  [AddCommMonoid V] [Module K V]

/-- Extension of scalars is continuous on endomorphism spaces equipped with their canonical
module topologies, provided the scalar homomorphism is continuous. -/
@[fun_prop]
theorem continuous_baseChange (hKL : Continuous (algebraMap K L)) :
    Continuous (fun f : Module.End K V => f.baseChange L) := by
  let F : Module.End K V →ₛₗ[algebraMap K L] Module.End L (L ⊗[K] V) :=
    { (Module.End.baseChangeHom K L V).toLinearMap with
      map_smul' := fun c f =>
        (map_smul (Module.End.baseChangeHom K L V) c f).trans
          (IsScalarTower.algebraMap_smul L c (f.baseChange L)).symm }
  let _ : ContinuousAdd (Module.End L (L ⊗[K] V)) :=
    IsModuleTopology.toContinuousAdd L _
  exact IsModuleTopology.continuous_of_linearMapₛₗ hKL F

end LinearMap

namespace LinearEquiv

universe u v w

variable {K : Type u} {L : Type v} {V : Type w}
  [CommSemiring K] [CommSemiring L] [Algebra K L]
  [TopologicalSpace K] [TopologicalSpace L]
  [AddCommMonoid V] [Module K V]

/-- Extension of scalars is continuous on general linear groups in their forward-and-inverse
topologies, provided the scalar homomorphism is continuous. -/
@[fun_prop]
theorem continuous_baseChange (hKL : Continuous (algebraMap K L)) :
    Continuous (fun e : V ≃ₗ[K] V => e.baseChange K L V V) := by
  rw [TauCeti.continuous_linearEquiv_iff]
  constructor
  · exact ((LinearMap.continuous_baseChange (V := V) hKL).comp
        TauCeti.continuous_linearEquiv_toLinearMap).congr fun e =>
          (LinearEquiv.coe_baseChange K L V V e).symm
  · have h := (LinearMap.continuous_baseChange (V := V) hKL).comp
        (TauCeti.continuous_linearEquiv_iff.mp continuous_id).2
    refine h.congr fun e => ?_
    exact congrArg LinearEquiv.toLinearMap (LinearEquiv.baseChange_inv K L V e).symm

end LinearEquiv

namespace IsBaseChange

/-- The base change of a free module to a Hausdorff ring is Hausdorff for the module topology. -/
theorem t2Space {K L V W : Type*} [CommSemiring K] [CommSemiring L] [Algebra K L]
    [TopologicalSpace L] [IsTopologicalSemiring L] [T2Space L] [AddCommMonoid V] [Module K V]
    [Module.Free K V] [AddCommMonoid W] [Module K W] [Module L W] [IsScalarTower K L W]
    [TopologicalSpace W] [IsModuleTopology L W] {f : V →ₗ[K] W} (hf : IsBaseChange L f) :
    T2Space W :=
  TauCeti.ModuleTopology.t2Space (hf.basis (Module.Free.chooseBasis K V))

section Finite

variable {K L V W : Type*} [CommRing K] [CommRing L] [Algebra K L] [TopologicalSpace L]
  [IsTopologicalRing L] [AddCommGroup V] [Module K V] [Module.Finite K V] [AddCommGroup W]
  [Module K W] [Module L W] [IsScalarTower K L W] [TopologicalSpace W] [IsModuleTopology L W]
  {f : V →ₗ[K] W} (hf : IsBaseChange L f)

include hf

/-- The base change of a finite module to a locally compact ring is locally compact for the module
topology. -/
theorem locallyCompactSpace [LocallyCompactSpace L] : LocallyCompactSpace W := by
  have : Module.Finite L W := IsBaseChange.finite hf
  obtain ⟨n, π, hπ⟩ := Module.Finite.exists_fin' L W
  exact (IsModuleTopology.isOpenQuotientMap_of_surjective hπ).locallyCompactSpace

/-- The base change of a finite module to a second countable ring is second countable for the module
topology. -/
theorem secondCountableTopology [SecondCountableTopology L] : SecondCountableTopology W := by
  have : Module.Finite L W := IsBaseChange.finite hf
  obtain ⟨n, π, hπ⟩ := Module.Finite.exists_fin' L W
  exact Topology.IsOpenQuotientMap.secondCountableTopology
    (IsModuleTopology.isOpenQuotientMap_of_surjective hπ)

end Finite

/-- The base change of a finite algebra to a topological ring is a topological ring for the module
topology. The algebra need not be commutative. -/
theorem isTopologicalRing {K L D A : Type*} [CommRing K] [CommRing L] [Algebra K L]
    [TopologicalSpace L] [IsTopologicalRing L] [Ring D] [Algebra K D] [Module.Finite K D] [Ring A]
    [Algebra K A] [Algebra L A] [IsScalarTower K L A] [TopologicalSpace A] [IsModuleTopology L A]
    {f : D →ₗ[K] A} (hf : IsBaseChange L f) : IsTopologicalRing A :=
  have : Module.Finite L A := IsBaseChange.finite hf
  IsModuleTopology.isTopologicalRing L A

end IsBaseChange
