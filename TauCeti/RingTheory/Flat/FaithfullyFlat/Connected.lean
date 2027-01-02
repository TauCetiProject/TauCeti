/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Topology

import TauCeti.LinearAlgebra.TensorProduct.Torsion
import TauCeti.RingTheory.Spectrum.Prime.FreeLocus

/-!
# Faithful flatness over a ring with connected spectrum

The rank of a finitely presented flat module is locally constant on the spectrum. If the spectrum
is connected, the module therefore has a zero fibre only if it is zero. So a nonzero finitely
presented flat module is faithfully flat, and its tensor product with a nonzero module is nonzero.
For instance, such a module over `ℤ` vanishes as soon as its reduction modulo one prime does.

## Main results

* `Module.FaithfullyFlat.of_preconnectedSpace`: over a ring with connected spectrum, a nonzero
  finitely presented flat module is faithfully flat.
* `Module.subsingleton_tensorProduct_iff_of_preconnectedSpace`: its tensor product with a nonzero
  module vanishes only if the module itself does.
-/

public section

open scoped TensorProduct

variable {R M : Type*} [CommRing R] [PreconnectedSpace (PrimeSpectrum R)] [AddCommGroup M]
  [Module R M]

/-- **Over a ring with connected spectrum, a nonzero finitely presented flat module is faithfully
flat**: its rank is constant, so none of its fibres vanishes. -/
theorem Module.FaithfullyFlat.of_preconnectedSpace [Module.FinitePresentation R M]
    [Module.Flat R M] [Nontrivial M] : Module.FaithfullyFlat R M where
  submodule_ne_top m _ h := by
    have : Subsingleton (m.Fiber M) :=
      TauCeti.subsingleton_tensorProduct_of_isTorsionBySet_left (fun x a ↦ by
        rw [Algebra.smul_def, Ideal.algebraMap_residueField_eq_zero.mpr a.property, zero_mul]) h
    exact not_subsingleton M (m.subsingleton_of_subsingleton_fiber this)

/-- Over a ring with connected spectrum, the tensor product of a finitely presented flat module
with a nonzero module vanishes only if the flat module does. -/
theorem Module.subsingleton_tensorProduct_iff_of_preconnectedSpace (N : Type*) [AddCommGroup N]
    [Module R N] [Nontrivial N] [Module.FinitePresentation R M] [Module.Flat R M] :
    Subsingleton (N ⊗[R] M) ↔ Subsingleton M := by
  refine ⟨fun h ↦ ?_, fun _ ↦ inferInstance⟩
  by_contra hM
  have := not_subsingleton_iff_nontrivial.mp hM
  have := Module.FaithfullyFlat.of_preconnectedSpace (R := R) (M := M)
  exact not_subsingleton (N ⊗[R] M) h
