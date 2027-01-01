/-
Copyright (c) 2026 GromovWitten Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GromovWitten Contributors, Codex, The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.ReesAlgebra.Extended
public import TauCeti.RingTheory.ReesAlgebra.Map
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
import TauCeti.RingTheory.Ideal.Maps
import TauCeti.RingTheory.Ideal.Span.Basic
import TauCeti.Algebra.MonoidAlgebra.Basic
import TauCeti.Algebra.Polynomial.Laurent.Basic
import TauCeti.Algebra.Polynomial.Laurent.Polynomial

/-!
# Maps of extended Rees algebras

A ring homomorphism `f : R → S` taking an ideal `I` into an ideal `J` induces
a comparison homomorphism `R[It,t⁻¹] → S[Jt,t⁻¹]`. If `f` is surjective and
`J` is the image ideal of `I`, the comparison is surjective. In particular,
the affine deformation to the normal cone of a closed subscheme maps into the
ambient deformation space by a closed immersion.

The comparison preserves the deformation parameter `t⁻¹`, so it descends to
`specialFiberMap` on the quotients by `t⁻¹`. Under the symbol isomorphisms,
this map agrees with `AssociatedGraded.map`.

## Main declarations

* `Ideal.extendedReesAlgebra.map`: the comparison homomorphism.
* `Ideal.extendedReesAlgebra.map_surjective`: it is surjective if `f` is surjective and `J` is the
  image ideal of `I`.
* `Ideal.extendedReesAlgebra.specialFiberMap`: the induced map on special-fibre coordinate rings.
* `Ideal.extendedReesAlgebra.quotientEquivAssociatedGraded_specialFiberMap`: the induced map
  agrees with the associated-graded comparison under the symbol isomorphisms.

## References

* W. Fulton, *Intersection Theory*, 2nd ed., Chapter 5.

## Source

The comparison and its surjectivity are adapted from
`GromovWitten/AlgebraicGeometry/Cones/DeformationSpecialization.lean` in
Paul-Lez/GromovWitten at commit `f27f369076556f42df6f09bb02cdd802fc0bfa2f` (Apache-2.0).
-/

public section

open LaurentPolynomial

namespace Ideal.extendedReesAlgebra

variable {R S : Type*} [CommRing R] [CommRing S] {I : Ideal R} {J : Ideal S}

/-- Apply a ring homomorphism to the coefficients of an extended Rees element. -/
noncomputable def map (f : R →+* S) (h : I ≤ J.comap f) :
    I.extendedReesAlgebra →+* J.extendedReesAlgebra :=
  ((AddMonoidAlgebra.mapRingHom ℤ f).comp I.extendedReesAlgebra.val.toRingHom).codRestrict
    J.extendedReesAlgebra fun g ↦ by
      apply Ideal.mem_extendedReesAlgebra_iff.mpr
      intro n
      rw [RingHom.comp_apply, AddMonoidAlgebra.coeff_mapRingHom]
      exact Ideal.map_mem_pow_of_le_comap f h (mem_extendedReesAlgebra_iff.mp g.property n)

/-- The extended Rees comparison is the coefficientwise Laurent polynomial map. -/
@[simp]
theorem coe_map (f : R →+* S) (h : I ≤ J.comap f) (g : I.extendedReesAlgebra) :
    (map f h g : S[T;T⁻¹]) = AddMonoidAlgebra.mapRingHom ℤ f (g : R[T;T⁻¹]) :=
  (rfl)

/-- Equal ring homomorphisms induce equal comparison maps. -/
theorem map_congr {f g : R →+* S} (hfg : f = g) (h : I ≤ J.comap f) :
    map f h = map g (hfg ▸ h) := by
  subst hfg
  rfl

/-- The comparison for the identity ring homomorphism is the identity. -/
@[simp]
theorem map_id (h : I ≤ I.comap (RingHom.id R)) :
    map (RingHom.id R) h = RingHom.id I.extendedReesAlgebra := by
  ext x : 1
  apply Subtype.ext
  rw [coe_map, AddMonoidAlgebra.mapRingHom_id]
  rfl

/-- Comparison maps compose according to the underlying coefficient homomorphisms. -/
theorem map_comp {U : Type*} [CommRing U] {K : Ideal U}
    (g : S →+* U) (f : R →+* S) (hJK : J ≤ K.comap g) (hIJ : I ≤ J.comap f) :
    (map g hJK).comp (map f hIJ) = map (g.comp f) (by
      intro x hx
      exact hJK (hIJ hx)) := by
  ext x : 1
  apply Subtype.ext
  simp only [RingHom.comp_apply, coe_map, AddMonoidAlgebra.mapRingHom_comp]

/-- Comparison maps preserve the embedded coefficient rings. -/
@[simp]
theorem map_algebraMap (f : R →+* S) (h : I ≤ J.comap f) (r : R) :
    map f h (algebraMap R I.extendedReesAlgebra r) =
      algebraMap S J.extendedReesAlgebra (f r) := by
  apply Subtype.ext
  rw [coe_map, Subalgebra.coe_algebraMap, Subalgebra.coe_algebraMap,
    ← C_eq_algebraMap, ← C_eq_algebraMap, LaurentPolynomial.mapRingHom_C]

/-- The inclusion of the Rees algebra in the extended Rees algebra commutes with coefficient
comparison. -/
@[simp]
theorem map_toExtendedRees (f : R →+* S) (h : I ≤ J.comap f) (x : reesAlgebra I) :
    map f h (toExtendedRees I x) = toExtendedRees J (reesAlgebra.map f h x) := by
  apply Subtype.ext
  rw [coe_map, coe_toExtendedRees, coe_toExtendedRees, reesAlgebra.coe_map,
    LaurentPolynomial.mapRingHom_toLaurent]

/-- The symbol map to the special fibre commutes with coefficient comparison. -/
@[simp]
theorem toAssociatedGraded_map (f : R →+* S) (h : I ≤ J.comap f)
    (x : I.extendedReesAlgebra) :
    toAssociatedGraded J (map f h x) = AssociatedGraded.map f h (toAssociatedGraded I x) := by
  ext n
  rw [toAssociatedGraded_apply, AssociatedGraded.map_apply, toAssociatedGraded_apply,
    gradedPieceMap_mk]
  simp only [coe_map, AddMonoidAlgebra.coeff_mapRingHom]

/-- The comparison preserves the deformation parameter. -/
@[simp]
theorem map_tInv (f : R →+* S) (h : I ≤ J.comap f) :
    map f h (tInv I) = tInv J := by
  exact Subtype.ext (by rw [coe_map, coe_tInv, coe_tInv, LaurentPolynomial.mapRingHom_T])

/-- Coefficient comparison commutes with evaluation of a polynomial at the deformation
parameter. -/
@[simp]
theorem map_aevalTInv (f : R →+* S) (h : I ≤ J.comap f) :
    (map f h).comp (aevalTInv I) =
      (aevalTInv J).toRingHom.comp (Polynomial.mapRingHom f) := by
  refine RingHom.ext fun p ↦ ?_
  have he := Polynomial.map_aeval_eq_aeval_map (φ := f) (ψ := map f h)
    (RingHom.ext fun r ↦ (map_algebraMap f h r).symm) p (tInv I)
  rw [map_tInv, ← aevalTInv_X I, ← aevalTInv_X J, Polynomial.aeval_algHom_apply,
    Polynomial.aeval_algHom_apply (aevalTInv J), Polynomial.aeval_X_left_apply,
    Polynomial.aeval_X_left_apply] at he
  exact he

/-- An extended Rees element belongs to the kernel precisely when all of its
coefficients belong to the kernel of the underlying ring map. -/
theorem mem_ker_map_iff (f : R →+* S) (h : I ≤ J.comap f) (g : I.extendedReesAlgebra) :
    g ∈ RingHom.ker (map f h) ↔ ∀ n : ℤ, (g : R[T;T⁻¹]).coeff n ∈ RingHom.ker f := by
  rw [RingHom.mem_ker, ← Subtype.coe_inj, coe_map, ZeroMemClass.coe_zero,
    AddMonoidAlgebra.mapRingHom_eq_zero_iff, AddMonoidAlgebra.mem_ideal_smul_top_iff]

/-- When `J = I.map f` and the ring map `f` is surjective, the induced map on extended
Rees algebras is surjective. -/
theorem map_surjective (f : R →+* S) (h : I ≤ J.comap f) (hf : Function.Surjective f)
    (hJ : J ≤ I.map f) : Function.Surjective (map f h) := by
  intro g
  obtain ⟨a, ha⟩ : ∃ a : ℤ → R, ∀ n,
      a n ∈ I ^ n.toNat ∧ f (a n) = (g : S[T;T⁻¹]).coeff n := by
    classical
    have hpre n : ∃ a : R, a ∈ I ^ n.toNat ∧ f a = (g : S[T;T⁻¹]).coeff n := by
      apply (Ideal.mem_map_iff_of_surjective f hf).mp
      rw [Ideal.map_pow]
      exact pow_le_pow_left hJ _ (mem_extendedReesAlgebra_iff.mp g.property n)
    choose a ha using hpre
    exact ⟨a, ha⟩
  classical
  let z (n : ℤ) : I.extendedReesAlgebra :=
    ⟨C (a n) * T n, C_mul_T_mem_extendedReesAlgebra_iff.mpr (ha n).1⟩
  refine ⟨∑ n ∈ (g : S[T;T⁻¹]).coeff.support, z n, ?_⟩
  rw [map_sum]
  conv_rhs => rw [as_sum_support g]
  apply Finset.sum_congr rfl
  intro n _
  apply Subtype.ext
  simp only [coe_map, z, ← single_eq_C_mul_T, AddMonoidAlgebra.mapRingHom_single, (ha n).2]

/-- The homomorphism of special-fibre coordinate rings induced by a coefficient map. -/
noncomputable def specialFiberMap (f : R →+* S) (h : I ≤ J.comap f) :
    specialFiberRing I →+* specialFiberRing J :=
  Ideal.quotientMap (Ideal.span {tInv J}) (map f h) (by
    rw [← map_tInv f h]
    exact Ideal.span_singleton_le_comap_span_singleton (map f h) (tInv I))

/-- The special-fibre map is the quotient of the extended Rees coefficient map. -/
theorem specialFiberMap_def (f : R →+* S) (h : I ≤ J.comap f) :
    specialFiberMap f h = Ideal.quotientMap (Ideal.span {tInv J}) (map f h) (by
      rw [← map_tInv f h]
      exact Ideal.span_singleton_le_comap_span_singleton (map f h) (tInv I)) := (rfl)

@[simp]
theorem specialFiberMap_mk (f : R →+* S) (h : I ≤ J.comap f) (x : I.extendedReesAlgebra) :
    specialFiberMap f h (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (map f h x) :=
  Ideal.quotientMap_mk

/-- The special-fibre comparison acts on coefficients by the original ring homomorphism. -/
@[simp]
theorem specialFiberMap_algebraMap (f : R →+* S) (h : I ≤ J.comap f) (r : R) :
    specialFiberMap f h (algebraMap R (specialFiberRing I) r) =
      algebraMap S (specialFiberRing J) (f r) := by
  rw [specialFiberMap_def, Ideal.quotientMap_algebraMap, map_algebraMap,
    Ideal.Quotient.mk_algebraMap]

@[simp]
theorem specialFiberMap_id (h : I ≤ I.comap (RingHom.id R)) :
    specialFiberMap (RingHom.id R) h = RingHom.id (specialFiberRing I) := by
  apply Ideal.Quotient.ringHom_ext
  refine RingHom.ext fun x ↦ ?_
  simp only [RingHom.comp_apply]
  rw [specialFiberMap_mk, map_id, RingHom.id_apply, RingHom.id_apply]

/-- The special-fibre comparison respects composition of coefficient maps. -/
theorem specialFiberMap_comp {U : Type*} [CommRing U] {K : Ideal U}
    (g : S →+* U) (f : R →+* S) (hJK : J ≤ K.comap g) (hIJ : I ≤ J.comap f) :
    (specialFiberMap g hJK).comp (specialFiberMap f hIJ) =
      specialFiberMap (g.comp f) (by
        rw [← Ideal.comap_comap]
        exact hIJ.trans (Ideal.comap_mono hJK)) := by
  apply Ideal.Quotient.ringHom_ext
  refine RingHom.ext fun x ↦ ?_
  simp only [RingHom.comp_apply]
  rw [specialFiberMap_mk (g.comp f) _, specialFiberMap_mk f hIJ, specialFiberMap_mk g hJK,
    ← map_comp g f hJK hIJ, RingHom.comp_apply]

/-- Under the symbol isomorphisms the special-fibre map is the associated graded map. -/
@[simp]
theorem quotientEquivAssociatedGraded_specialFiberMap (f : R →+* S) (h : I ≤ J.comap f)
    (x : specialFiberRing I) :
    quotientEquivAssociatedGraded J (specialFiberMap f h x) =
      AssociatedGraded.map f h (quotientEquivAssociatedGraded I x) := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [specialFiberMap_mk, quotientEquivAssociatedGraded_mk, quotientEquivAssociatedGraded_mk,
    toAssociatedGraded_map]

/-- A surjective coefficient comparison induces a surjection on special-fibre rings when the
target ideal is the image of the source ideal. -/
theorem specialFiberMap_surjective (f : R →+* S) (h : I ≤ J.comap f)
    (hf : Function.Surjective f) (hJ : J ≤ I.map f) :
    Function.Surjective (specialFiberMap f h) :=
  Ideal.quotientMap_surjective (map_surjective f h hf hJ)

end Ideal.extendedReesAlgebra
