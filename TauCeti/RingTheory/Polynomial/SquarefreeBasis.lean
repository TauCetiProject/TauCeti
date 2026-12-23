/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.Polynomial.Content
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

import TauCeti.Algebra.Squarefree
import TauCeti.RingTheory.Polynomial.Localization
import TauCeti.RingTheory.Polynomial.Resultant.Basic
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# Squarefree bases of finite families of polynomials

Let `D` be a GCD domain and `F` a finite family of polynomials in one distinguished variable
over `D`. A *squarefree basis* of `F`, in McCallum's sense, is a finite set `B` of primitive,
squarefree polynomials of positive degree which are pairwise relatively prime, such that every
member of `F` is a constant times a product of powers of members of `B`. The constant is the
content of the member up to a unit, since products of primitive polynomials are primitive.

Every irreducible basis (`Finset.IsIrreducibleBasis`) is a squarefree basis, but the members
of a squarefree basis need not be irreducible: over `ℤ`, `{X ^ 2 - 1}` is a squarefree basis
of itself, and the nonconstant factors `sᵢ` of a factorization `f = c * ∏ i, sᵢ ^ i` of a
single polynomial `f` into primitive, squarefree, pairwise relatively prime `sᵢ` form a
squarefree basis of `{f}`. McCallum's family lifting theorem only uses
the properties recorded here.

When the polynomials over `D` form a decomposition monoid, as over a GCD domain by Gauss's
lemma, the product of a squarefree basis is squarefree and stays squarefree over every
localization of `D`. When in addition `D` is cancellative (`IsCancelMulZero`), distinct members
stay pairwise coprime over the fraction field and therefore have nonzero resultant. When `D` is a
domain whose polynomials form a decomposition monoid and whose fraction field is perfect (for
instance, in characteristic zero), the discriminant of the product of any subfamily is nonzero.

The factorization of each member also reconstructs its roots and their multiplicities after any
specialization into a domain that does not nullify the member: the multiplicity of a root is a
weighted sum of its multiplicities in the specialized basis members, with exponents independent
of the specialization and of the root. Specialized basis members may acquire common or multiple
roots, and their contributions then add. This transfers invariant multiplicities on common root
sections from the basis to the original family. Nullified members have multiplicity zero,
following the convention of `Polynomial.rootMultiplicity`.

## Main definitions and results

* `Finset.IsSquarefreeBasis F B`: `B` is a squarefree basis of the finite family `F`.
* `Finset.IsSquarefreeBasis.exists_eq_C_content_mul_unit_mul_prod`: every member of the family
  is its content times a unit times a product of powers of the basis.
* `Finset.IsSquarefreeBasis.squarefree_prod`, `Finset.IsSquarefreeBasis.squarefree_prod_map`:
  when `D[X]` is a decomposition monoid, the product of the basis is squarefree, also over every
  localization of `D`.
* `Finset.IsSquarefreeBasis.isCoprime_map`, `Finset.IsSquarefreeBasis.resultant_ne_zero`:
  when `D` is cancellative (`IsCancelMulZero`) and `D[X]` is a decomposition monoid, distinct
  members of the basis are coprime over the fraction field, so their resultant is nonzero.
* `Finset.IsSquarefreeBasis.discr_prod_ne_zero`, `Finset.IsSquarefreeBasis.discr_ne_zero`: over a
  domain `D` whose polynomials form a decomposition monoid and whose fraction field is perfect (in
  particular, in characteristic zero), the product of any subfamily of the basis, in particular
  each member, has nonzero discriminant.
* `Finset.IsSquarefreeBasis.exists_subset_forall_exists_dvd`: discarding the basis members that
  divide no nonzero member of the family leaves a squarefree basis.
* `Finset.IsSquarefreeBasis.isRoot_map_iff`: after a specialization `φ : D →+* A` into a
  domain under which a member `f` of the family does not vanish, the roots of the specialized
  `f` are exactly the roots of the specialized basis members dividing `f`.
* `Finset.IsSquarefreeBasis.exists_rootMultiplicity_eq_sum`,
  `Finset.IsSquarefreeBasis.exists_rootMultiplicity_map_eq_sum`: after any such specialization,
  the root multiplicities of the specialized `f` are a weighted sum of those of the specialized
  basis members, with weights independent of the specialization and of the root.
* `Finset.IsSquarefreeBasis.rootMultiplicity_map_eq`: equal basis multiplicities at two
  specialized points give equal multiplicities for every member of the family that is nullified
  by both specializations or by neither.

## References

* S. McCallum, *An improved projection operation for cylindrical algebraic decomposition*, in
  *Quantifier Elimination and Cylindrical Algebraic Decomposition*, Springer (1998), 242–268.
-/

public section

open Polynomial

namespace Finset

section Defs

variable {D : Type*} [CommRing D]

/-- `B` is a squarefree basis of the finite family `F` of polynomials over `D`: its members
are primitive, squarefree, of positive degree and pairwise relatively prime, and every member
of `F` is a constant times a product of powers of members of `B`. -/
structure IsSquarefreeBasis (F B : Finset D[X]) : Prop where
  /-- Every member of the basis is primitive. -/
  isPrimitive : ∀ b ∈ B, b.IsPrimitive
  /-- Every member of the basis has positive degree. -/
  natDegree_pos : ∀ b ∈ B, 0 < b.natDegree
  /-- Every member of the basis is squarefree. -/
  squarefree : ∀ b ∈ B, Squarefree b
  /-- Distinct members of the basis are relatively prime. -/
  isRelPrime : ∀ b ∈ B, ∀ b' ∈ B, b ≠ b' → IsRelPrime b b'
  /-- Every member of the family is a constant times a product of powers of the basis. -/
  exists_eq_C_mul_prod : ∀ f ∈ F, ∃ (c : D) (e : D[X] → ℕ), f = C c * ∏ b ∈ B, b ^ e b

end Defs

namespace IsSquarefreeBasis

variable {D : Type*} [CommRing D] {F B : Finset D[X]} {b b' : D[X]}

/-- Roots of a specialized member of the family are the roots of the specialized members of
the basis dividing it, provided the specialization of the member does not vanish. -/
theorem isRoot_map_iff (hB : F.IsSquarefreeBasis B) {f : D[X]} (hf : f ∈ F) {A : Type*}
    [CommRing A] [IsDomain A] (φ : D →+* A) (hφ : f.map φ ≠ 0) (t : A) :
    (f.map φ).IsRoot t ↔ ∃ b ∈ B, b ∣ f ∧ (b.map φ).IsRoot t := by
  refine ⟨fun ht ↦ ?_, fun ⟨b, _, hbf, hbt⟩ ↦ hbt.dvd (Polynomial.map_dvd φ hbf)⟩
  obtain ⟨c, e, rfl⟩ := hB.exists_eq_C_mul_prod f hf
  have hc : φ c ≠ 0 := by rintro hc; simp [Polynomial.map_mul, hc] at hφ
  simp only [Polynomial.map_mul, map_C, Polynomial.map_prod, Polynomial.map_pow, IsRoot,
    eval_mul, eval_C, eval_prod, eval_pow, mul_eq_zero, hc, false_or,
    Finset.prod_eq_zero_iff, pow_eq_zero_iff', ne_eq] at ht
  obtain ⟨b, hb, hbt, he⟩ := ht
  exact ⟨b, hb, ((dvd_pow_self b he).trans
    (dvd_prod_of_mem (fun b ↦ b ^ e b) hb)).mul_left _, hbt⟩

/-- Discarding the members of a squarefree basis that divide no nonzero member of the family
leaves a squarefree basis of the same family. -/
theorem exists_subset_forall_exists_dvd (hB : F.IsSquarefreeBasis B) :
    ∃ B' ⊆ B, F.IsSquarefreeBasis B' ∧ ∀ b ∈ B', ∃ f ∈ F, f ≠ 0 ∧ b ∣ f := by
  classical
  refine ⟨B.filter fun b ↦ ∃ f ∈ F, f ≠ 0 ∧ b ∣ f, filter_subset _ _,
    ⟨fun b hb ↦ hB.isPrimitive b (mem_filter.1 hb).1,
      fun b hb ↦ hB.natDegree_pos b (mem_filter.1 hb).1,
      fun b hb ↦ hB.squarefree b (mem_filter.1 hb).1,
      fun b hb b' hb' ↦ hB.isRelPrime b (mem_filter.1 hb).1 b' (mem_filter.1 hb').1,
      fun f hf ↦ ?_⟩, fun b hb ↦ (mem_filter.1 hb).2⟩
  by_cases hf0 : f = 0
  · exact ⟨0, 0, by simp [hf0]⟩
  obtain ⟨c, e, hfe⟩ := hB.exists_eq_C_mul_prod f hf
  refine ⟨c, e, ?_⟩
  -- A basis member occurring with a positive exponent divides `f`.
  refine hfe.trans (congrArg _ (prod_filter_of_ne fun b hb hne ↦ ⟨f, hf, hf0, ?_⟩).symm)
  have he : e b ≠ 0 := by
    rintro h
    simp [h] at hne
  rw [hfe]
  exact ((dvd_pow_self b he).trans (dvd_prod_of_mem (fun b ↦ b ^ e b) hb)).mul_left _

/-- Every product of powers of the members of a squarefree basis is primitive, so the
constant in `exists_eq_C_mul_prod` is the content of the member up to a unit. -/
theorem isPrimitive_prod [IsGCDMonoid D] (hB : F.IsSquarefreeBasis B) (e : D[X] → ℕ) :
    (∏ b ∈ B, b ^ e b).IsPrimitive := by
  let := Classical.arbitrary (NormalizedGCDMonoid D)
  refine Finset.prod_induction _ IsPrimitive (fun _ _ ↦ IsPrimitive.mul) isPrimitive_one
    fun b hb ↦ ?_
  induction e b with
  | zero => simp
  | succ n ih => simpa [pow_succ] using ih.mul (hB.isPrimitive b hb)

/-- Every member of the family is its content, times a unit, times a product of powers of the
members of a squarefree basis. -/
theorem exists_eq_C_content_mul_unit_mul_prod [NormalizedGCDMonoid D]
    (hB : F.IsSquarefreeBasis B) {f : D[X]} (hf : f ∈ F) :
    ∃ (u : Dˣ) (e : D[X] → ℕ), f = C (f.content * u) * ∏ b ∈ B, b ^ e b := by
  obtain ⟨c, e, rfl⟩ := hB.exists_eq_C_mul_prod f hf
  have hc := associated_content_C_mul c (∏ b ∈ B, b ^ e b)
  rw [(hB.isPrimitive_prod e).content_eq_one, mul_one] at hc
  obtain ⟨u, hu⟩ := hc.symm
  exact ⟨u⁻¹, e, by rw [← hu, Units.mul_inv_cancel_right]⟩

section Multiplicity

variable {A : Type*} [CommRing A] [IsDomain A] {f : D[X]}

/-- One fixed exponent vector reconstructs root multiplicities under every
zero-preserving multiplicative map that sends constants to constants and does
not nullify the input. Additivity and preservation of degrees are not required. -/
theorem exists_rootMultiplicity_eq_sum (hB : F.IsSquarefreeBasis B) (hf : f ∈ F) :
    ∃ e : D[X] → ℕ, ∀ (φ : D[X] →*₀ A[X]),
      (∀ c : D, ∃ a : A, φ (C c) = C a) → φ f ≠ 0 → ∀ t : A,
      (φ f).rootMultiplicity t = ∑ b ∈ B, e b * (φ b).rootMultiplicity t := by
  classical
  obtain ⟨c, e, hfe⟩ := hB.exists_eq_C_mul_prod f hf
  refine ⟨e, fun φ hC hφ t ↦ ?_⟩
  obtain ⟨a, ha⟩ := hC c
  have hmap : φ f = C a * ∏ b ∈ B, (φ b) ^ e b := by
    rw [hfe, map_mul, ha, map_prod]
    simp only [map_pow]
  have hc : a ≠ 0 := by
    intro hc
    simp [hmap, hc] at hφ
  have hprod : (∏ b ∈ B, (φ b) ^ e b) ≠ 0 :=
    right_ne_zero_of_mul (hmap ▸ hφ)
  rw [← count_roots, hmap, roots_C_mul _ hc, roots_prod _ _ hprod]
  simp only [Multiset.count_bind, roots_pow, Multiset.count_nsmul, count_roots]
  rfl

/-- One fixed exponent vector reconstructs root multiplicities after every
specialization that does not nullify the input. Neither injectivity of the
coefficient map nor preservation of degrees or coprimality is required. -/
theorem exists_rootMultiplicity_map_eq_sum (hB : F.IsSquarefreeBasis B) (hf : f ∈ F) :
    ∃ e : D[X] → ℕ, ∀ (φ : D →+* A), f.map φ ≠ 0 → ∀ t : A,
      (f.map φ).rootMultiplicity t =
        ∑ b ∈ B, e b * (b.map φ).rootMultiplicity t := by
  obtain ⟨e, he⟩ := hB.exists_rootMultiplicity_eq_sum (A := A) hf
  exact ⟨e, fun φ ↦ he (Polynomial.mapRingHom φ) (fun c ↦ ⟨φ c, map_C φ⟩)⟩

/-- Equal basis multiplicities at two specialized points give equal input
multiplicities, provided the input is nullified by both maps or by neither.
The two root values need not be equal, so this applies along moving sections. -/
theorem rootMultiplicity_map_eq (hB : F.IsSquarefreeBasis B) (hf : f ∈ F)
    (φ ψ : D →+* A) (s t : A) (hzero : f.map φ = 0 ↔ f.map ψ = 0)
    (hm : ∀ b ∈ B, (b.map φ).rootMultiplicity s = (b.map ψ).rootMultiplicity t) :
    (f.map φ).rootMultiplicity s = (f.map ψ).rootMultiplicity t := by
  by_cases hφ : f.map φ = 0
  · simp [hφ, hzero.mp hφ]
  · obtain ⟨e, he⟩ := hB.exists_rootMultiplicity_map_eq_sum (A := A) hf
    rw [he φ hφ s, he ψ (hzero.not.mp hφ) t]
    exact Finset.sum_congr rfl fun b hb ↦ congrArg (e b * ·) (hm b hb)

end Multiplicity

/-- If polynomials over `D` form a decomposition monoid, as over a GCD domain, the product of the
members of a squarefree basis is squarefree. -/
theorem squarefree_prod [DecompositionMonoid D[X]] (hB : F.IsSquarefreeBasis B) :
    Squarefree (∏ b ∈ B, b) :=
  Finset.squarefree_prod_iff.2 ⟨hB.isRelPrime, hB.squarefree⟩

/-- If polynomials over `D` form a decomposition monoid, as over a GCD domain, the product of the
members of a squarefree basis is squarefree over every localization of `D`, in particular over the
fraction field. -/
theorem squarefree_prod_map [DecompositionMonoid D[X]] {S : Type*} [CommSemiring S] [Algebra D S]
    (hB : F.IsSquarefreeBasis B) (M : Submonoid D) [IsLocalization M S] :
    Squarefree (∏ b ∈ B, b.map (algebraMap D S)) := by
  rw [← Polynomial.map_prod]
  exact hB.squarefree_prod.map_localization_map M

/-- Over a domain whose polynomials form a decomposition monoid and whose fraction field is perfect
(such as a GCD domain of characteristic zero), the product of any subfamily of a squarefree basis
has nonzero discriminant. This includes the empty subfamily, whose product is `1`. -/
theorem discr_prod_ne_zero [IsDomain D] [DecompositionMonoid D[X]] [PerfectField (FractionRing D)]
    (hB : F.IsSquarefreeBasis B) {A : Finset D[X]} (hA : A ⊆ B) : (∏ b ∈ A, b).discr ≠ 0 :=
  (hB.squarefree_prod.squarefree_of_dvd (Finset.prod_dvd_prod_of_subset A B _ hA)).discr_ne_zero

/-- Over a domain whose polynomials form a decomposition monoid and whose fraction field is perfect
(such as a GCD domain of characteristic zero), the discriminant of a member of a squarefree basis
is nonzero. -/
theorem discr_ne_zero [IsDomain D] [DecompositionMonoid D[X]] [PerfectField (FractionRing D)]
    (hB : F.IsSquarefreeBasis B) (hb : b ∈ B) : b.discr ≠ 0 :=
  (hB.squarefree b hb).discr_ne_zero

/-- If `D` is cancellative and polynomials over `D` form a decomposition monoid, as over a GCD
domain, distinct members of a squarefree basis are coprime over the fraction field. -/
theorem isCoprime_map [IsCancelMulZero D] [DecompositionMonoid D[X]]
    (hB : F.IsSquarefreeBasis B) (K : Type*) [CommSemiring K] [Algebra D K] [IsFractionRing D K]
    (hb : b ∈ B) (hb' : b' ∈ B) (hne : b ≠ b') :
    IsCoprime (b.map (algebraMap D K)) (b'.map (algebraMap D K)) := by
  have : Nontrivial D := Polynomial.Nontrivial.of_polynomial_ne hne
  have : IsDomain D := ⟨⟩
  let L := FractionRing D
  have h : IsCoprime (b.map (algebraMap D L)) (b'.map (algebraMap D L)) :=
    ((hB.isRelPrime b hb b' hb' hne).map_localization_map (nonZeroDivisors D)).isCoprime
  have e : L →ₐ[D] K := (IsLocalization.algEquiv (nonZeroDivisors D) L K).toAlgHom
  simpa [Polynomial.map_map, e.comp_algebraMap] using h.map (mapRingHom (e : L →+* K))

/-- If `D` is cancellative and polynomials over `D` form a decomposition monoid, as over a GCD
domain, the resultant of two distinct members of a squarefree basis is nonzero. -/
theorem resultant_ne_zero [IsCancelMulZero D] [DecompositionMonoid D[X]]
    (hB : F.IsSquarefreeBasis B) (hb : b ∈ B) (hb' : b' ∈ B) (hne : b ≠ b') :
    resultant b b' ≠ 0 := by
  have : Nontrivial D := Polynomial.Nontrivial.of_polynomial_ne hne
  have : IsDomain D := ⟨⟩
  have hinj := IsFractionRing.injective D (FractionRing D)
  have h := Polynomial.resultant_ne_zero _ _ (hB.isCoprime_map (FractionRing D) hb hb' hne)
  rwa [resultant_map_of_natDegree_eq _ (natDegree_map_eq_of_injective hinj _)
    (natDegree_map_eq_of_injective hinj _), map_ne_zero_iff _ hinj] at h

end IsSquarefreeBasis

end Finset
