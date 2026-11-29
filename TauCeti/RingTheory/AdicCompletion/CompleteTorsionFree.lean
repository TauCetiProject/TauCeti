module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.RingTheory.WittVector.Complete
public import TauCeti.RingTheory.DividedPowers.FactorialDvdPowIdeal

import Mathlib.RingTheory.Regular.IsSMulRegular
import Mathlib.RingTheory.WittVector.Domain

/-!
# `p`-torsion-free `p`-adically complete test algebras

This file defines the predicate `IsCompleteTorsionFree p S` for a commutative ring `S` that is
`p`-torsion-free and `p`-adically complete, supplies a concrete witness via Witt vectors
`WittVector p k`, proves basic consequences using both fields, and sets up the full subcategory
`CompleteTorsionFreeAlg p S` together with its reduction functor
`A ↦ A ⧸ factorialDvdPowIdeal A`.

## Main definitions

* `IsCompleteTorsionFree`: a commutative ring `S` that is `p`-torsion-free (`IsSMulRegular S p`)
  and `(p)`-adically complete (`IsAdicComplete (Ideal.span {(p : S)}) S`).
* `CompleteTorsionFreeAlg`: the full subcategory of `CommAlgCat S` consisting of `p`-torsion-free
  `p`-adically complete commutative `S`-algebras.
* `CompleteTorsionFreeAlg.pdReduction`: for a ring homomorphism
  `r : k →+* B ⧸ factorialDvdPowIdeal B`, the functor `A ↦ A ⧸ factorialDvdPowIdeal A` from
  `CompleteTorsionFreeAlg p B` to `CommAlgCat k`.
* `CompleteTorsionFreeAlg.restrictScalars`: restriction of scalars from `B`-algebras to
  `S`-algebras on `CompleteTorsionFreeAlg`.

## Main results

* `isCompleteTorsionFree_wittVector`: for a prime `p` and a field `k` of characteristic `p`,
  `WittVector p k` is `p`-torsion-free and `p`-adically complete.
* `IsCompleteTorsionFree.isSMulRegular_pow`: multiplication by `p ^ n` is injective.
* `IsCompleteTorsionFree.span_le_factorialDvdPowIdeal`: `(p) ≤ factorialDvdPowIdeal S`.
* `IsCompleteTorsionFree.isLocalHom_mk_factorialDvdPowIdeal`: for `p ≠ 0`, the quotient map
  `S →+* S ⧸ factorialDvdPowIdeal S` is a local homomorphism.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0,
Copyright 2026 Anthropic, PBC), file `src/Lib/PadicComparison/Descent/TestCategory.lean`
(`IsCompleteTorsionFree`, `CrysTest`, `pdReduction`, `CrysTest.restrictScalars`).
-/

public section

open CategoryTheory Ideal TauCeti

/-- A commutative ring `S` is `p`-torsion-free and `p`-adically complete. -/
structure IsCompleteTorsionFree (p : ℕ) (S : Type*) [CommRing S] : Prop where
  /-- Multiplication by `p` on `S` is injective. -/
  regular : IsSMulRegular S p
  /-- `S` is `(p)`-adically complete. -/
  complete : IsAdicComplete (Ideal.span {(p : S)}) S

namespace IsCompleteTorsionFree

variable {p : ℕ} {S : Type*} [CommRing S]

/-- Multiplication by any power `p ^ n` is injective on a `p`-torsion-free complete ring. -/
theorem isSMulRegular_pow (h : IsCompleteTorsionFree p S) (n : ℕ) :
    IsSMulRegular S (p ^ n) :=
  h.regular.pow n

/-- In a `p`-adically complete `p`-torsion-free ring, `(p)` lies in `factorialDvdPowIdeal S`. -/
theorem span_le_factorialDvdPowIdeal (h : IsCompleteTorsionFree p S) :
    Ideal.span {(p : S)} ≤ factorialDvdPowIdeal S :=
  have := h.complete
  span_natCast_le_factorialDvdPowIdeal S p

/-- For `p ≠ 0`, the quotient map `S →+* S ⧸ factorialDvdPowIdeal S` reflects units. -/
theorem isLocalHom_mk_factorialDvdPowIdeal (h : IsCompleteTorsionFree p S) (hp : p ≠ 0) :
    IsLocalHom (Ideal.Quotient.mk (factorialDvdPowIdeal S)) := by
  have := h.complete
  have hjac : (p : S) ∈ Ring.jacobson S :=
    IsAdicComplete.le_jacobson (Ideal.span {(p : S)}) (Ideal.subset_span rfl)
  exact TauCeti.isLocalHom_mk_factorialDvdPowIdeal hp hjac

end IsCompleteTorsionFree

/-- For a prime `p` and a perfect field `k` of characteristic `p`, the ring of `p`-typical Witt
vectors `WittVector p k` is `p`-torsion-free and `p`-adically complete. -/
theorem isCompleteTorsionFree_wittVector (p : ℕ) [Fact p.Prime] (k : Type*) [Field k]
    [CharP k p] [PerfectRing k p] : IsCompleteTorsionFree p (WittVector p k) where
  regular a b h := by
    have hp : (p : WittVector p k) ≠ 0 := fun h0 ↦ by
      have h1 : ((1 : WittVector p k) * p).coeff 1 = (0 : WittVector p k).coeff 1 :=
        congrArg (fun x : WittVector p k ↦ x.coeff 1) (by simpa using h0)
      simp at h1
    exact mul_left_cancel₀ hp (by simpa [nsmul_eq_mul] using h)
  complete := WittVector.isAdicCompleteIdealSpanP

/-- The full subcategory of commutative `S`-algebras that are `p`-torsion-free and `p`-adically
complete. -/
abbrev CompleteTorsionFreeAlg (p : ℕ) (S : Type*) [CommRing S] :=
  ObjectProperty.FullSubcategory fun A : CommAlgCat S ↦ IsCompleteTorsionFree p A

namespace CompleteTorsionFreeAlg

variable {p : ℕ} {S B k : Type*} [CommRing S] [CommRing B] [CommRing k]

/-- For a commutative ring homomorphism `f : R →+* T`, the induced ring homomorphism
`R ⧸ factorialDvdPowIdeal R →+* T ⧸ factorialDvdPowIdeal T`. -/
noncomputable def factorialDvdPowQuotientMap {R T : Type*} [CommRing R] [CommRing T]
    (f : R →+* T) :
    R ⧸ factorialDvdPowIdeal R →+* T ⧸ factorialDvdPowIdeal T :=
  Ideal.quotientMap (factorialDvdPowIdeal T) f (factorialDvdPowIdeal_le_comap f)

@[simp]
theorem factorialDvdPowQuotientMap_mk {R T : Type*} [CommRing R] [CommRing T]
    (f : R →+* T) (x : R) :
    factorialDvdPowQuotientMap f (Ideal.Quotient.mk (factorialDvdPowIdeal R) x) =
      Ideal.Quotient.mk (factorialDvdPowIdeal T) (f x) := by
  rfl

/-- For a ring homomorphism `r : k →+* B ⧸ factorialDvdPowIdeal B`, the functor sending each
`p`-torsion-free `p`-adically complete `B`-algebra `A` to the `k`-algebra
`A ⧸ factorialDvdPowIdeal A`. -/
noncomputable def pdReduction (r : k →+* B ⧸ factorialDvdPowIdeal B) :
    CompleteTorsionFreeAlg p B ⥤ CommAlgCat k := by
  let (A : CompleteTorsionFreeAlg p B) : Algebra k (A.obj ⧸ factorialDvdPowIdeal A.obj) :=
    ((factorialDvdPowQuotientMap (algebraMap B A.obj)).comp r).toAlgebra
  refine
    { obj A := CommAlgCat.of k (A.obj ⧸ factorialDvdPowIdeal A.obj)
      map {A₁ A₂} f :=
        CommAlgCat.ofHom
          { toRingHom := factorialDvdPowQuotientMap f.hom.hom.toRingHom
            commutes' a := by
              obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (r a)
              rw [RingHom.algebraMap_toAlgebra, RingHom.algebraMap_toAlgebra,
                RingHom.comp_apply, RingHom.comp_apply, ← hb,
                factorialDvdPowQuotientMap_mk, factorialDvdPowQuotientMap_mk]
              exact congrArg (Ideal.Quotient.mk _) (f.hom.hom.commutes b) }
      map_id _ := ?_
      map_comp _ _ := ?_ }
  all_goals
    ext x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl

/-- Restriction of scalars along `S →+* B` on `p`-torsion-free `p`-adically complete algebras. -/
noncomputable def restrictScalars [Algebra S B] :
    CompleteTorsionFreeAlg p B ⥤ CompleteTorsionFreeAlg p S := by
  let (A : CompleteTorsionFreeAlg p B) : Algebra S A.obj :=
    Algebra.compHom A.obj (algebraMap S B)
  exact
    { obj A := ⟨CommAlgCat.of S A.obj, A.property⟩
      map f := ObjectProperty.homMk
        (CommAlgCat.ofHom
          { toRingHom := f.hom.hom.toRingHom
            commutes' s := f.hom.hom.commutes (algebraMap S B s) })
      map_id _ := rfl
      map_comp _ _ := rfl }

end CompleteTorsionFreeAlg

end
