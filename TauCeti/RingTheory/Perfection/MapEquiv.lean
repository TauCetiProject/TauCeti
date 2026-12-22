/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Perfection

/-!
# Perfection of a ring isomorphism

A ring isomorphism `e : R ≃+* S` of semirings of characteristic `p` induces a ring isomorphism
`Perfection R p ≃+* Perfection S p`, acting on coordinates by `e`, with inverse induced by
`e.symm`. It upgrades Mathlib's `Perfection.map` to ring isomorphisms.

## Main definitions

* `Perfection.mapEquiv`: the ring isomorphism of perfections induced by a ring isomorphism.

## Main results

* `Perfection.mapEquiv_quotQuotEquivQuotSup_map_quotientMap`: on perfections, reducing
  `R ⧸ I` modulo the image of `J` and then identifying `(R ⧸ J) ⧸ I` with `R ⧸ (J ⊔ I)` is
  reduction from `R ⧸ I` to `R ⧸ (J ⊔ I)`.
-/

public section

namespace Perfection

variable (p : ℕ) [Fact p.Prime] {R S : Type*} [CommSemiring R] [CharP R p] [CommSemiring S]
  [CharP S p]

/-- The ring isomorphism `Perfection R p ≃+* Perfection S p` induced by a ring isomorphism
`e : R ≃+* S`, acting on coordinates by `e`. -/
def mapEquiv (e : R ≃+* S) : Perfection R p ≃+* Perfection S p where
  __ := map p (e : R →+* S)
  invFun := map p (e.symm : S →+* R)
  left_inv x := ext fun n ↦ by simp
  right_inv y := ext fun n ↦ by simp

variable {p}

@[simp]
theorem mapEquiv_apply (e : R ≃+* S) (x : Perfection R p) :
    mapEquiv p e x = map p (e : R →+* S) x :=
  (rfl)

@[simp]
theorem mapEquiv_symm (e : R ≃+* S) : (mapEquiv p e).symm = mapEquiv p e.symm :=
  (rfl)

theorem coeff_mapEquiv (e : R ≃+* S) (x : Perfection R p) (n : ℕ) :
    coeff S p n (mapEquiv p e x) = e (coeff R p n x) :=
  coeff_map p _ x n

/-- On perfections, reducing `R ⧸ I` modulo the image of `J` and then identifying the double
quotient with `R ⧸ (J ⊔ I)` is the reduction from `R ⧸ I` to `R ⧸ (J ⊔ I)`. -/
theorem mapEquiv_quotQuotEquivQuotSup_map_quotientMap {R : Type*} [CommRing R] (I J : Ideal R)
    [CharP (R ⧸ I) p] [CharP ((R ⧸ J) ⧸ I.map (Ideal.Quotient.mk J)) p] [CharP (R ⧸ (J ⊔ I)) p]
    (x : Perfection (R ⧸ I) p) :
    mapEquiv p (DoubleQuot.quotQuotEquivQuotSup J I)
        (map p (Ideal.quotientMap _ (Ideal.Quotient.mk J) Ideal.le_comap_map) x) =
      map p (Ideal.Quotient.factor le_sup_right) x := by
  refine ext fun n ↦ ?_
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (coeff _ p n x)
  rw [coeff_mapEquiv, coeff_map, coeff_map, ← hy]
  exact DoubleQuot.quotQuotEquivQuotSup_quotQuotMk J I y

end Perfection
