/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.FinitePresentation
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import TauCeti.RingTheory.AdjoinRoot.Basic

/-!
# Roots of units over faithfully flat algebras

Let `a` be a unit of a commutative ring `S` and `n ≠ 0`. The algebra `S[X]/(Xⁿ - a)` is free of rank
`n` over `S`, hence faithfully flat, it is of finite presentation, and the class of `X` is a unit
whose `n`-th power is `a`. So units have `n`-th roots locally for the fppf topology. Nothing is
assumed about `n`; when `n` is not invertible in `S` the algebra need not be étale.

## Main results

* `TauCeti.exists_faithfullyFlat_finitePresentation_isUnit_pow_eq`: a unit has a unit `n`-th root
  over a faithfully flat algebra of finite presentation.
-/

public section

universe u

namespace TauCeti

/-- **A unit has an `n`-th root fppf-locally.** If `a` is a unit of `S` and `n ≠ 0`, there are a
faithfully flat `S`-algebra `T` of finite presentation and a unit `r` of `T` with `rⁿ = a`. -/
theorem exists_faithfullyFlat_finitePresentation_isUnit_pow_eq {S : Type u} [CommRing S] {a : S}
    (ha : IsUnit a) {n : ℕ} (hn : n ≠ 0) :
    ∃ (T : Type u) (_ : CommRing T) (_ : Algebra S T) (_ : Module.FaithfullyFlat S T)
      (_ : Algebra.FinitePresentation S T) (r : T), IsUnit r ∧ r ^ n = algebraMap S T a := by
  obtain _ | _ := subsingleton_or_nontrivial S
  · exact ⟨S, inferInstance, inferInstance, inferInstance, inferInstance, 1, isUnit_one,
      Subsingleton.elim _ _⟩
  have : NeZero n := ⟨hn⟩
  let f : Polynomial S := .X ^ n - .C a
  have : Module.FaithfullyFlat S (AdjoinRoot f) :=
    .of_linearEquiv _ _ (AdjoinRoot.basisXPowSubC n a).repr
  have hunit : IsUnit (AdjoinRoot.root f) := AdjoinRoot.isUnit_root_X_pow_sub_C ha hn
  have hroot : AdjoinRoot.root f ^ n = algebraMap S (AdjoinRoot f) a :=
    AdjoinRoot.root_X_pow_sub_C_pow n a
  exact ⟨AdjoinRoot f, inferInstance, inferInstance, inferInstance, inferInstance,
    AdjoinRoot.root f, hunit, hroot⟩

end TauCeti
