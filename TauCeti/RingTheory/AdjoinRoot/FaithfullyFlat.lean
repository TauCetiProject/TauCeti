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
# Roots over faithfully flat algebras

Let `a` be an element of a commutative ring `S` and `n ≠ 0`. The algebra `S[X]/(Xⁿ - a)` is free of
rank `n` over `S`, hence faithfully flat, it is of finite presentation, and the `n`-th power of the
class of `X` is `a`. So every element has an `n`-th root locally for the fppf topology, which is a
unit if the element is (`isUnit_pow_iff`). It is not assumed that `n` is invertible in `S`; when it
is not, the algebra need not be étale.

## Main results

* `TauCeti.exists_faithfullyFlat_finitePresentation_pow_eq`: every element has an `n`-th root over a
  faithfully flat algebra of finite presentation.
-/

public section

universe u

namespace TauCeti

/-- **Every element has an `n`-th root fppf-locally.** If `a` is an element of `S` and `n ≠ 0`,
there are a faithfully flat `S`-algebra `T` of finite presentation and an element `r` of `T` with
`rⁿ = a`. -/
theorem exists_faithfullyFlat_finitePresentation_pow_eq {S : Type u} [CommRing S] (a : S)
    {n : ℕ} (hn : n ≠ 0) :
    ∃ (T : Type u) (_ : CommRing T) (_ : Algebra S T) (_ : Module.FaithfullyFlat S T)
      (_ : Algebra.FinitePresentation S T) (r : T), r ^ n = algebraMap S T a := by
  obtain _ | _ := subsingleton_or_nontrivial S
  · exact ⟨S, inferInstance, inferInstance, inferInstance, inferInstance, 1,
      Subsingleton.elim _ _⟩
  have : NeZero n := ⟨hn⟩
  let f : Polynomial S := .X ^ n - .C a
  have : Module.FaithfullyFlat S (AdjoinRoot f) :=
    .of_linearEquiv _ _ (AdjoinRoot.basisXPowSubC n a).repr
  exact ⟨AdjoinRoot f, inferInstance, inferInstance, inferInstance, inferInstance,
    AdjoinRoot.root f, AdjoinRoot.root_X_pow_sub_C_pow n a⟩

end TauCeti
