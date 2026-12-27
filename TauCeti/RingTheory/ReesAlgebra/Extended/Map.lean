/-
Copyright (c) 2026 GromovWitten Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GromovWitten Contributors, Codex, The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.ReesAlgebra.Extended
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Ideal
import TauCeti.RingTheory.Ideal.Maps
import TauCeti.Algebra.MonoidAlgebra.Basic
import TauCeti.Algebra.Polynomial.Laurent.Basic

/-!
# Maps of extended Rees algebras

A ring homomorphism `f : R → S` taking an ideal `I` into an ideal `J` induces
a comparison homomorphism `R[It,t⁻¹] → S[Jt,t⁻¹]`. If `f` is surjective and
`J` is the image ideal of `I`, the comparison is surjective. In particular,
the affine deformation to the normal cone of a closed subscheme maps into the
ambient deformation space by a closed immersion.

If `S` is the localization of `R` away from `r` and `J = I S`, the comparison is the localization
away from `r`. This lets one glue the spectra of the extended Rees algebras of the ideals of
sections of an ideal sheaf over the affine opens of a scheme.

## Main declarations

* `Ideal.extendedReesAlgebra.map`: the comparison homomorphism.
* `Ideal.extendedReesAlgebra.map_surjective`: it is surjective if `f` is surjective and `J` is the
  image ideal of `I`.
* `Ideal.extendedReesAlgebra.isLocalizationAway_map`: it is the localization away from `r` if
  `S = R[1/r]` and `J = I S`.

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

/-! ### Localization -/

section Localization

variable [Algebra R S]

/-- An element of `(I S)ⁿ`, multiplied by a power of `r`, comes from `Iⁿ`. -/
private lemma exists_mul_pow_eq (r : R) [IsLocalization.Away r S] (hJ : J = I.map (algebraMap R S))
    {n : ℕ} {x : S} (hx : x ∈ J ^ n) :
    ∃ (k : ℕ) (a : R), a ∈ I ^ n ∧ x * algebraMap R S r ^ k = algebraMap R S a := by
  rw [hJ, ← Ideal.map_pow] at hx
  obtain ⟨⟨a, ⟨_, k, rfl⟩⟩, h⟩ :=
    (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers r) S).mp hx
  exact ⟨k, a, a.property, by simpa using h⟩

/-- Elements of the extended Rees algebra of `I` with the same image in that of the localization
agree after multiplication by a power of `r`. -/
private lemma exists_pow_mul_eq_of_map_eq (r : R) [IsLocalization.Away r S]
    (h : I ≤ J.comap (algebraMap R S)) {x y : I.extendedReesAlgebra}
    (hxy : map (algebraMap R S) h x = map (algebraMap R S) h y) :
    ∃ k : ℕ, algebraMap R I.extendedReesAlgebra r ^ k * x = algebraMap R _ r ^ k * y := by
  -- The coefficients of `x - y` are killed by powers of `r`; take the largest one.
  have hc (n : ℤ) : algebraMap R S ((x : R[T;T⁻¹]).coeff n) =
      algebraMap R S ((y : R[T;T⁻¹]).coeff n) := by
    have := congrArg (fun z : J.extendedReesAlgebra ↦ (z : S[T;T⁻¹]).coeff n) hxy
    simpa using this
  have hex (n : ℤ) :
      ∃ k : ℕ, r ^ k * (x : R[T;T⁻¹]).coeff n = r ^ k * (y : R[T;T⁻¹]).coeff n := by
    obtain ⟨⟨_, k, rfl⟩, hk⟩ :=
      IsLocalization.exists_of_eq (M := Submonoid.powers r) (hc n)
    exact ⟨k, hk⟩
  choose k hk using hex
  let s := (x : R[T;T⁻¹]).coeff.support ∪ (y : R[T;T⁻¹]).coeff.support
  refine ⟨s.sup k, Subtype.ext (AddMonoidAlgebra.ext (Finsupp.ext fun n ↦ ?_))⟩
  rw [Subalgebra.coe_mul, Subalgebra.coe_mul, Subalgebra.coe_pow, Subalgebra.coe_algebraMap,
    ← map_pow, ← Algebra.smul_def, ← Algebra.smul_def, AddMonoidAlgebra.coeff_smul,
    AddMonoidAlgebra.coeff_smul, smul_apply, smul_apply, smul_eq_mul,
    smul_eq_mul]
  by_cases hn : n ∈ s
  · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (Finset.le_sup (f := k) hn)
    rw [hm, add_comm, pow_add, mul_assoc, mul_assoc, hk]
  · rw [Finset.mem_union, not_or, Finsupp.notMem_support_iff, Finsupp.notMem_support_iff] at hn
    rw [hn.1, hn.2]

/-- **The extended Rees algebra commutes with localization.** If `S` is the localization of `R`
away from `r` and `J = I S`, the comparison `R[It, t⁻¹] → S[Jt, t⁻¹]` is the localization away
from `r`. -/
theorem isLocalizationAway_map (r : R) [IsLocalization.Away r S]
    (hJ : J = I.map (algebraMap R S)) :
    letI := (map (algebraMap R S) (Ideal.map_le_iff_le_comap.mp hJ.ge)).toAlgebra
    IsLocalization.Away (algebraMap R I.extendedReesAlgebra r) J.extendedReesAlgebra := by
  have h : I ≤ J.comap (algebraMap R S) := Ideal.map_le_iff_le_comap.mp hJ.ge
  let := (map (algebraMap R S) h).toAlgebra
  have hr : algebraMap I.extendedReesAlgebra J.extendedReesAlgebra (algebraMap R _ r) =
      algebraMap S _ (algebraMap R S r) := map_algebraMap _ h r
  refine IsLocalization.Away.mk _ ?_ (fun x ↦ ?_) (fun x y hxy ↦ ?_)
  · rw [hr]
    exact (IsLocalization.Away.algebraMap_isUnit r).map _
  · -- Clear the denominators of the finitely many coefficients of `x`, one monomial at a time.
    rw [hr, as_sum_support x]
    induction (x : S[T;T⁻¹]).coeff.support using Finset.induction_on with
    | empty => exact ⟨0, 0, by simp⟩
    | insert n s hn ih =>
      obtain ⟨k, a, ha⟩ := ih
      obtain ⟨l, b, hb, hbx⟩ :=
        exists_mul_pow_eq r hJ (mem_extendedReesAlgebra_iff.mp x.property n)
      refine ⟨k + l, a * algebraMap R _ r ^ l + ⟨C b * T n,
        C_mul_T_mem_extendedReesAlgebra_iff.mpr hb⟩ * algebraMap R _ r ^ k, ?_⟩
      have hb' : (⟨C ((x : S[T;T⁻¹]).coeff n) * T n, C_mul_T_mem_extendedReesAlgebra_iff.mpr
            (mem_extendedReesAlgebra_iff.mp x.property n)⟩ : J.extendedReesAlgebra) *
          algebraMap S _ (algebraMap R S r) ^ l =
          algebraMap I.extendedReesAlgebra J.extendedReesAlgebra
            ⟨C b * T n, C_mul_T_mem_extendedReesAlgebra_iff.mpr hb⟩ := by
        refine Subtype.ext ?_
        rw [Subalgebra.coe_mul, Subalgebra.coe_pow, Subalgebra.coe_algebraMap, ← C_eq_algebraMap,
          ← map_pow, mul_right_comm, ← map_mul, hbx]
        exact ((coe_map _ h _).trans (by
          rw [map_mul, LaurentPolynomial.mapRingHom_C, LaurentPolynomial.mapRingHom_T])).symm
      rw [Finset.sum_insert hn, add_mul, map_add, map_mul, map_mul, map_pow, map_pow, hr, ← ha,
        ← hb']
      ring
  · exact exists_pow_mul_eq_of_map_eq r h hxy

end Localization

end Ideal.extendedReesAlgebra
