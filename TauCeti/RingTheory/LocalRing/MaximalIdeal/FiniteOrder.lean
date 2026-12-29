/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.Localization.Submodule
import TauCeti.RingTheory.LocalRing.MaximalIdeal.Basic

/-!
# Images of the maximal ideal of a local ring are not roots of unity

Let `A` be a commutative local ring with maximal ideal `𝔪`. A homomorphism from `A` to a nontrivial
semiring sends no element of `𝔪` to a root of unity, that is, to an element of finite order.

## Main results

* `RingHom.not_isOfFinOrder_map_of_mem_maximalIdeal`: the statement for a homomorphism.
* `TauCeti.IsLocalRing.not_isOfFinOrder_of_mem_coeSubmodule_maximalIdeal`: the statement for the
  elements of the image of `𝔪` in an `A`-algebra.
-/

public section

open IsLocalRing

/-- The image of an element of `𝔪` under a homomorphism from a commutative local ring to a
nontrivial semiring is not a root of unity. -/
theorem RingHom.not_isOfFinOrder_map_of_mem_maximalIdeal {A S : Type*} [CommRing A] [IsLocalRing A]
    [Semiring S] [Nontrivial S] (f : A →+* S) {x : A} (hx : x ∈ maximalIdeal A) :
    ¬IsOfFinOrder (f x) := fun h => by
  obtain ⟨n, hn, h⟩ := isOfFinOrder_iff_pow_eq_one.1 h
  exact f.map_ne_one_of_mem_maximalIdeal (Ideal.pow_mem_of_mem _ hx n hn) (by rw [map_pow, h])

/-- An element of a nontrivial commutative algebra over a commutative local ring that is the image
of an element of `𝔪` is not a root of unity. -/
theorem TauCeti.IsLocalRing.not_isOfFinOrder_of_mem_coeSubmodule_maximalIdeal {A S : Type*}
    [CommRing A] [IsLocalRing A] [CommSemiring S] [Nontrivial S] [Algebra A S] {x : S}
    (hx : x ∈ IsLocalization.coeSubmodule S (maximalIdeal A)) : ¬IsOfFinOrder x := by
  obtain ⟨a, ha, rfl⟩ := (IsLocalization.mem_coeSubmodule S _).1 hx
  exact (algebraMap A S).not_isOfFinOrder_map_of_mem_maximalIdeal ha
