/-
Copyright (c) 2026 GromovWitten Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GromovWitten Contributors, Codex
-/
module

public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.Norm.Basic
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.RingTheory.LocalProperties.Reduced
import TauCeti.RingTheory.Norm.FiniteAlgebra
import TauCeti.RingTheory.NormTrace.BaseChange

/-!
# Residue-field norms under reduced finite field base change

For a field extension `K / F` and a finite extension `L / F` with reduced pushout `A`, the norm of
an element of `K` maps in `L` to the product of the norms of its images in the residue fields of
`A`. In particular, this applies to finite separable base change, and supplies the norm identity
for compatibility of proper representable pushforward of Vistoli rational functions with étale
atlas refinement. If `K / F` is infinite, each norm is one by the convention for `Algebra.norm`.

Adapted from Paul-Lez/GromovWitten,
`GromovWitten/Algebra/TensorFieldDecomposition.lean` (Apache 2.0).
-/

public section

namespace TauCeti

variable (F K L A : Type*) [Field F] [Field K] [Field L] [CommRing A]
  [Algebra F K] [Algebra F L] [Algebra F A] [Algebra K A] [Algebra L A]
  [IsScalarTower F K A] [IsScalarTower F L A] [Algebra.IsPushout F K L A]

/-- Under finite field base change with reduced pushout `A`, the norm of an element maps to
the product of the norms of its images in the residue fields of `A`. -/
theorem algebraMap_norm_eq_finprod_norm_residueField [IsReduced A] [Module.Finite F L]
    (a : K) : algebraMap F L (Algebra.norm F a) =
      ∏ᶠ p : PrimeSpectrum A, Algebra.norm L
        (algebraMap A p.asIdeal.ResidueField (algebraMap K A a)) := by
  classical
  by_cases hK : Module.Finite F K
  · have : Algebra.IsPushout F L K A := Algebra.IsPushout.symm inferInstance
    have : Module.Finite L A := Module.Finite.equiv (Algebra.IsPushout.equiv F L K A).toLinearEquiv
    have : IsArtinianRing A := IsArtinianRing.of_finite L A
    rw [Algebra.algebraMap_norm_eq_norm_of_isPushout (S' := A) a,
      Algebra.norm_eq_finprod_norm_residue_pow_length]
    refine finprod_congr fun p ↦ ?_
    let B := Localization.AtPrime p.asIdeal
    let _ : Field B := (IsArtinianRing.isField_of_isReduced_of_isLocalRing B).toField
    rw [Module.length_eq_one B B, ENat.toNat_one, pow_one]
  · rw [Algebra.norm_eq_one_of_not_module_finite hK, map_one]
    symm
    refine finprod_eq_one_of_forall_eq_one fun p ↦ Algebra.norm_eq_one_of_not_module_finite ?_ _
    intro hp
    have : Module.Finite F p.asIdeal.ResidueField := Module.Finite.trans L _
    let g : K →ₐ[F] p.asIdeal.ResidueField :=
      (IsScalarTower.toAlgHom F A p.asIdeal.ResidueField).comp (IsScalarTower.toAlgHom F K A)
    exact hK (FiniteDimensional.of_injective g.toLinearMap g.injective)

end TauCeti
