/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdjoinRoot.Basic

/-!
# Homomorphisms out of `AdjoinRoot f`

Mathlib computes `AdjoinRoot.lift i a h` on the class of a polynomial (`AdjoinRoot.lift_mk`) and
its composite with `AdjoinRoot.of` (`AdjoinRoot.lift_comp_of`). This file adds its composite with
the quotient map `AdjoinRoot.mk f`, as an equality of ring homomorphisms.

A root `x` of `f` in an `R`-algebra `A` corresponds to an algebra map `AdjoinRoot f → A`
(`AdjoinRoot.algHomEquiv`). Its image is the subalgebra `R[x]`, and it is injective exactly when `f`
divides every polynomial over `R` vanishing at `x`. In that case `AdjoinRoot f` is isomorphic to
`R[x]`. Neither a domain nor a monic polynomial is needed, and `A` may be a noncommutative semiring.

## Main definitions

* `AdjoinRoot.algEquivAdjoinSingleton`: the isomorphism `AdjoinRoot f ≃ₐ[R] R[x]` for a root `x` of
  `f` such that `f` divides every polynomial vanishing at `x`.

## Main results

* `AdjoinRoot.lift_comp_mk`: the composite of `AdjoinRoot.lift i a h` with `AdjoinRoot.mk f` is
  evaluation at `a` through `i`.
* `AdjoinRoot.algHomEquiv_symm_injective_iff`: the algebra map attached to a root is injective
  exactly when `f` divides every polynomial vanishing at the root.
* `AdjoinRoot.range_algHomEquiv_symm`: its image is `R[x]`.
-/

public section

open Polynomial

namespace AdjoinRoot

/-- The lift of `i` to `AdjoinRoot f` sending the root to `a`, composed with the quotient map
`R[X] → AdjoinRoot f`, is evaluation at `a` through `i`. -/
@[simp]
theorem lift_comp_mk {R S : Type*} [CommRing R] [CommRing S] {f : R[X]} {i : R →+* S} {a : S}
    (h : f.eval₂ i a = 0) : (lift i a h).comp (mk f) = eval₂RingHom i a :=
  RingHom.ext fun g ↦ lift_mk h g

section AlgHom

variable {R A : Type*} [CommRing R] [Semiring A] [Algebra R A] {f : R[X]}

/-- The algebra map `AdjoinRoot f → A` sending the adjoined root to `x` is injective exactly when
`f` divides every polynomial over `R` vanishing at `x`. -/
theorem algHomEquiv_symm_injective_iff (x : {x : A // aeval x f = 0}) :
    Function.Injective ((algHomEquiv A f).symm x) ↔ ∀ p : R[X], aeval (x : A) p = 0 → f ∣ p := by
  simp_rw [injective_iff_map_eq_zero, mk_surjective.forall, algHomEquiv_symm_apply_mk, mk_eq_zero]

/-- The image of the algebra map `AdjoinRoot f → A` sending the adjoined root to `x` is `R[x]`. -/
theorem range_algHomEquiv_symm (x : {x : A // aeval x f = 0}) :
    ((algHomEquiv A f).symm x).range = Algebra.adjoin R {(x : A)} := by
  rw [Algebra.adjoin_singleton_eq_range_aeval]
  ext y
  simp [mk_surjective.exists]

/-- If `f` vanishes at `x` and divides every polynomial over `R` vanishing at `x`, then
`AdjoinRoot f` is isomorphic to the subalgebra `R[x]`, the adjoined root going to `x`. For a monic
`f` over a domain `R` and `x` in a domain containing `R`, the divisibility says that `f` is
irreducible over the fraction field (`Polynomial.Monic.irreducible_map_iff_forall_dvd`). -/
noncomputable def algEquivAdjoinSingleton {x : A} (hx : aeval x f = 0)
    (hdvd : ∀ p : R[X], aeval x p = 0 → f ∣ p) : AdjoinRoot f ≃ₐ[R] Algebra.adjoin R {x} :=
  (AlgEquiv.ofInjective _ ((algHomEquiv_symm_injective_iff ⟨x, hx⟩).2 hdvd)).trans
    (Subalgebra.equivOfEq _ _ (range_algHomEquiv_symm _))

variable {x : A} (hx : aeval x f = 0) (hdvd : ∀ p : R[X], aeval x p = 0 → f ∣ p)

/-- The isomorphism with `R[x]`, followed by the inclusion in `A`, is the algebra map sending the
adjoined root to `x`. -/
theorem coe_algEquivAdjoinSingleton (y : AdjoinRoot f) :
    (algEquivAdjoinSingleton hx hdvd y : A) = (algHomEquiv A f).symm ⟨x, hx⟩ y :=
  (rfl)

/-- The isomorphism with `R[x]` sends the class of `p` to `p(x)`. -/
@[simp]
theorem coe_algEquivAdjoinSingleton_mk (p : R[X]) :
    (algEquivAdjoinSingleton hx hdvd (mk f p) : A) = aeval x p :=
  (coe_algEquivAdjoinSingleton hx hdvd _).trans (algHomEquiv_symm_apply_mk _ p)

/-- The isomorphism with `R[x]` sends the adjoined root to `x`. -/
@[simp]
theorem algEquivAdjoinSingleton_root :
    algEquivAdjoinSingleton hx hdvd (root f) = ⟨x, Algebra.self_mem_adjoin_singleton R x⟩ :=
  Subtype.ext ((coe_algEquivAdjoinSingleton hx hdvd _).trans (algHomEquiv_symm_apply_root _))

/-- The inverse isomorphism sends `x` to the adjoined root. -/
@[simp]
theorem algEquivAdjoinSingleton_symm_self (h : x ∈ Algebra.adjoin R {x}) :
    (algEquivAdjoinSingleton hx hdvd).symm ⟨x, h⟩ = root f := by
  rw [AlgEquiv.symm_apply_eq, algEquivAdjoinSingleton_root]

end AlgHom

end AdjoinRoot
