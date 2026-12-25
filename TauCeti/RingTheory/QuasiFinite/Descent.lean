/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.QuasiFinite.Basic
import TauCeti.RingTheory.RingHom.FaithfullyFlat

/-!
# Quasi-finiteness descends along faithfully flat extensions

Let `R → A → B` be ring maps with `B` faithfully flat over `A`. If `B` is quasi-finite over `R`,
then so is `A`: the fibres of `A` embed into those of `B`. This is the algebraic core of the fact
that being locally quasi-finite is local on the source for the étale topology.

## Main results

* `Algebra.QuasiFinite.of_faithfullyFlat`: if `A → B` is faithfully flat and `B` is quasi-finite
  over `R`, then `A` is quasi-finite over `R`.
-/

public section

open TensorProduct

namespace Algebra

variable {R A : Type*} (B : Type*) [CommRing R] [CommRing A] [CommRing B] [Algebra R A]
  [Algebra A B] [Algebra R B] [IsScalarTower R A B]

/-- **Quasi-finiteness descends along faithfully flat extensions.** If `R → A → B` are ring maps
with `B` faithfully flat over `A` and quasi-finite over `R`, then `A` is quasi-finite over `R`: the
fibres of `A` over the primes of `R` embed into those of `B`. -/
theorem QuasiFinite.of_faithfullyFlat [Module.FaithfullyFlat A B] [QuasiFinite R B] :
    QuasiFinite R A where
  finite_fiber P _ :=
    have hf : (IsScalarTower.toAlgHom R A B).FaithfullyFlat :=
      (RingHom.faithfullyFlat_algebraMap_iff (R := A) (S := B)).2 inferInstance
    .of_injective (TensorProduct.lTensor (S := P.ResidueField) P.ResidueField
      (IsScalarTower.toAlgHom R A B)).toLinearMap (hf.lTensor (S := P.ResidueField) _).injective

end Algebra
