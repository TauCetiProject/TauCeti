/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Data.Multiset.Fintype
import Mathlib.RingTheory.Prime
import TauCeti.Algebra.GCDMonoid.Basic
import TauCeti.Algebra.MvPolynomial.Degrees
import TauCeti.Algebra.MvPolynomial.Equiv
import TauCeti.Algebra.MvPolynomial.Units
import TauCeti.RingTheory.MvPolynomial.Kronecker
import TauCeti.RingTheory.Polynomial.IrreducibleBasis.Basic
import TauCeti.RingTheory.Polynomial.Primitive

/-!
# Irreducibility of specializations by the Kronecker substitution

Let `A` be a domain, for example `A = K[T]`, and let `φ : A →+* k` run over the ring homomorphisms
to a field `k`. This file reduces the question whether the specialization `φ(F)` of a polynomial `F`
in several variables over `A` has a nontrivial factorization to polynomials in one variable: there
are finitely many `q ∈ A[X]`, irreducible over the fraction field of `A`, and a nonzero `a ∈ A`,
depending only on `F`, such that `φ(F)` has no new factorization whenever `φ(a) ≠ 0` and every
`φ(q)` is irreducible. In particular `φ(F)` is then irreducible if `F` is irreducible over the
fraction field. If `A` is a GCD domain, the `q` can be taken irreducible in `A[X]` and of positive
degree. For `A = K[T]` the condition on the `φ(q)` is the one of Hilbert's irreducibility theorem in
one parameter.

## Proof

Choose a weight `e` separating the exponent vectors bounded by the partial degrees of `F`, and let
`κ` be the Kronecker substitution `Xₛ ↦ X ^ eₛ`. Factor `κ F = a₀ ∏ q` into a constant and
irreducible polynomials of positive degree; over a domain that is not a GCD domain, first multiply
`F` by a constant. If `φ(F) = G H ≠ 0` and every `φ(q)` is irreducible, then unique factorization in
`k[X]` shows that, up to constants, `κ G` and `κ H` are the images under `φ` of complementary
subproducts of `∏ q`. Undoing the substitution on both subproducts (`MvPolynomial.ofKronecker`)
gives polynomials `P` and `Q` over `A` with `φ(F) = φ(a₀ P Q)`. One nonzero coefficient of each
nonzero difference `F - a₀ P Q`, for the finitely many pairs of subproducts, is made a factor of
`a`, so that `F = a₀ P Q` already over `A`.

## Main results

* `MvPolynomial.exists_forall_map_eq_mul_degreeOf_eq_zero`: over a GCD domain, if `F` is not a
  product of two polynomials involving the variable `i`, then neither are its good specializations.
* `MvPolynomial.exists_ne_zero_forall_irreducible_map_of_aeval_X_pow_eq`: if `F` is irreducible over
  a field containing `A`, then its good specializations are irreducible. Here the weight `e` and the
  factors `q` of `κ F` are given.
* `MvPolynomial.exists_forall_irreducible_map_of_irreducible_map_algebraMap`: if `F` is irreducible
  over the fraction field of `A`, then its good specializations are irreducible.
* `Polynomial.exists_forall_irreducible_map_map_algebraMap`: over a unique factorization domain `A`,
  if `f ∈ A[X_τ][Y]` is irreducible over the fraction field of `A[X_τ]`, then its good
  specializations are irreducible over the fraction field of `k[X_τ]`.

## References

* M. Fried, M. Jarden, *Field Arithmetic*, 3rd ed., §12.1, for the reduction of Hilbert sets in
  several parameters to one parameter.
* A. Schinzel, *Polynomials with Special Regard to Reducibility*, Cambridge University Press (2000),
  §1.9, Lemma 1, for the reduction of irreducible specialization in several variables to one.
-/

public section

noncomputable section

namespace MvPolynomial

open Finsupp

variable {ι A k : Type*}

/-- A polynomial over `A` has a nonzero `c ∈ A` such that ring homomorphisms that do not kill `c`
do not kill the polynomial, unless it is zero. -/
private theorem exists_ne_zero_forall_map_eq_zero [CommSemiring A] [Nontrivial A]
    [CommSemiring k] (F : MvPolynomial ι A) :
    ∃ c : A, c ≠ 0 ∧ ∀ φ : A →+* k, φ c ≠ 0 → map φ F = 0 → F = 0 := by
  by_cases hF : F = 0
  · exact ⟨1, one_ne_zero, fun _ _ _ ↦ hF⟩
  · obtain ⟨μ, hμ⟩ := ne_zero_iff.mp hF
    exact ⟨_, hμ, fun φ hφ h ↦ (hφ (by
      rw [← coeff_map, h, AddMonoidAlgebra.coeff_zero, zero_apply])).elim⟩

/-- Some weight separates the exponent vectors bounded by the partial degrees of `F`. -/
private theorem exists_injOn_weight_setOf_le_degreeOf [CommSemiring A] (F : MvPolynomial ι A) :
    ∃ e : ι → ℕ, Set.InjOn (weight e) {μ | ∀ i, μ i ≤ degreeOf i F} := by
  classical
  obtain ⟨e, -, he⟩ := Finsupp.exists_injOn_weight (Finset.Iic (Multiset.toFinsupp F.degrees))
  have hD : {μ : ι →₀ ℕ | ∀ i, μ i ≤ degreeOf i F} ⊆ Finset.Iic (Multiset.toFinsupp F.degrees) :=
    fun μ hμ ↦ Finset.mem_coe.mpr <| Finset.mem_Iic.mpr fun i ↦
      (hμ i).trans_eq (by rw [Multiset.toFinsupp_apply, degreeOf_def])
  exact ⟨e, he.mono hD⟩

/-- Factors of a specialization come from the prime factors of the Kronecker image. -/
private theorem exists_eq_C_mul_map_ofKronecker [CommRing A] [Field k] {e : ι → ℕ}
    {D : Finset (ι →₀ ℕ)} (he : Set.InjOn (weight e) (D : Set (ι →₀ ℕ))) {φ : A →+* k}
    {κ : Type*} {T : Finset κ} {q : κ → Polynomial A} (hq : ∀ j ∈ T, Irreducible ((q j).map φ))
    {c : k} (hc : c ≠ 0)
    {G H : MvPolynomial ι k} (hG : G.support ⊆ D) (hH : H.support ⊆ D)
    (h : aeval (fun s ↦ (Polynomial.X : Polynomial k) ^ e s) (G * H) =
      Polynomial.C c * ∏ j ∈ T, (q j).map φ) :
    ∃ (t u : Finset κ) (b d : k), b * d = c ∧
      G = C b * map φ (ofKronecker e D (∏ j ∈ t, q j)) ∧
      H = C d * map φ (ofKronecker e D (∏ j ∈ u, q j)) := by
  classical
  rw [map_mul] at h
  obtain ⟨t, u, b, d, -, -, hbd, hGt, hHu⟩ :=
    mul_eq_mul_prime_prod (fun j hj ↦ (hq j hj).prime) h
  have hbd0 : IsUnit (b * d) := hbd ▸ Polynomial.isUnit_C.mpr hc.isUnit
  obtain ⟨b, -, rfl⟩ := Polynomial.isUnit_iff.mp (isUnit_of_mul_isUnit_left hbd0)
  obtain ⟨d, -, rfl⟩ := Polynomial.isUnit_iff.mp (isUnit_of_mul_isUnit_right hbd0)
  refine ⟨t, u, b, d, Polynomial.C_injective (by rw [Polynomial.C_mul, hbd]), ?_, ?_⟩
  · rw [map_ofKronecker, Polynomial.map_prod, ← ofKronecker_C_mul, ← hGt,
      ofKronecker_aeval_X_pow he hG]
  · rw [map_ofKronecker, Polynomial.map_prod, ← ofKronecker_C_mul, ← hHu,
      ofKronecker_aeval_X_pow he hH]

/-- Let `e` separate the exponent vectors bounded by the partial degrees of `F`, and let the image
of `F` under the Kronecker substitution `Xₛ ↦ X ^ eₛ` be a constant times the product of `M`. If `φ`
keeps finitely many elements of `A` nonzero, depending only on `F` and `M`, and every polynomial in
`M` irreducible, then every factorization of `φ(F)` is, up to a constant, the image of one of `F`.
-/
private theorem exists_finset_forall_map_eq_mul [CommRing A] [Field k] {F : MvPolynomial ι A}
    (hF : F ≠ 0) {e : ι → ℕ} (he : Set.InjOn (weight e) {μ | ∀ i, μ i ≤ degreeOf i F}) {a₀ : A}
    {M : Multiset (Polynomial A)}
    (hM : aeval (fun s ↦ (Polynomial.X : Polynomial A) ^ e s) F = Polynomial.C a₀ * M.prod) :
    ∃ S : Finset A, 0 ∉ S ∧ ∀ φ : A →+* k, (∀ c ∈ S, φ c ≠ 0) → (∀ q ∈ M, Irreducible (q.map φ)) →
      ∀ G H, map φ F = G * H →
        ∃ P Q, F = P * Q ∧ ∃ c : k, c ≠ 0 ∧ G = C c * map φ P ∧ H = C c⁻¹ * map φ Q := by
  have : Nontrivial A := (ne_zero_iff.mp hF).elim fun μ hμ ↦ ⟨_, _, hμ⟩
  classical
  set m : ι →₀ ℕ := Multiset.toFinsupp F.degrees
  have hm (j) : degreeOf j F = m j := by rw [Multiset.toFinsupp_apply, degreeOf_def]
  have hD : (Finset.Iic m : Set (ι →₀ ℕ)) ⊆ {μ | ∀ i, μ i ≤ degreeOf i F} := fun μ hμ i ↦
    (Finset.mem_Iic.mp (Finset.mem_coe.mp hμ) i).trans (hm i).ge
  replace he := he.mono hD
  have hsupp {Q : MvPolynomial ι k} (hQ : ∀ j, degreeOf j Q ≤ m j) : Q.support ⊆ Finset.Iic m :=
    fun μ hμ ↦ Finset.mem_Iic.mpr fun j ↦ degreeOf_le_iff.mp (hQ j) μ hμ
  have ha₀ : a₀ ≠ 0 := by
    rintro rfl
    refine hF ?_
    rw [← ofKronecker_aeval_X_pow he (f := F) fun μ hμ ↦ Finset.mem_Iic.mpr fun j ↦
      degreeOf_le_iff.mp (hm j).le μ hμ, hM, Polynomial.C_0, zero_mul, map_zero]
  let P (t : Finset M) : MvPolynomial ι A :=
    ofKronecker e (Finset.Iic m) (∏ j ∈ t, (j : Polynomial A))
  choose c hc hcΔ using fun t : Finset M × Finset M ↦
    exists_ne_zero_forall_map_eq_zero (k := k) (F - C a₀ * P t.1 * P t.2)
  obtain ⟨c₀, hc₀, hcF⟩ := exists_ne_zero_forall_map_eq_zero (k := k) F
  refine ⟨insert c₀ (insert a₀ (Finset.univ.image c)), by simp [hc₀.symm, ha₀.symm, hc],
    fun φ hφ hirr G H hGH ↦ ?_⟩
  simp only [Finset.forall_mem_insert, Finset.forall_mem_image] at hφ
  obtain ⟨hφ₀, hφa, hφc⟩ := hφ
  obtain ⟨hG0, hH0⟩ := mul_ne_zero_iff.mp (hGH ▸ fun h ↦ hF (hcF φ hφ₀ h))
  have hdeg (j : ι) : degreeOf j G + degreeOf j H ≤ m j := by
    rw [← degreeOf_mul_eq hG0 hH0, ← hGH, ← hm]
    exact degreeOf_map_le φ F j
  obtain ⟨t, u, b, d, hbd, hG, hH⟩ := exists_eq_C_mul_map_ofKronecker (T := Finset.univ)
    (q := fun j : M ↦ (j : Polynomial A)) he (fun j _ ↦ hirr j Multiset.coe_mem) hφa
    (hsupp fun j ↦ (Nat.le_add_right _ _).trans (hdeg j))
    (hsupp fun j ↦ (Nat.le_add_left _ _).trans (hdeg j))
    (by rw [← hGH, ← map_aeval_X_pow, hM, Polynomial.map_mul, Polynomial.map_C,
      Multiset.prod_eq_prod_coe, Polynomial.map_prod])
  refine ⟨C a₀ * P t, P u, sub_eq_zero.mp (hcΔ (t, u) φ (hφc (Finset.mem_univ _)) ?_), ?_⟩
  · rw [map_sub, map_mul, map_mul, map_C, hGH, hG, hH, ← hbd, C_mul]
    ring
  · have hd : d ≠ 0 := right_ne_zero_of_mul (hbd ▸ hφa)
    refine ⟨d⁻¹, inv_ne_zero hd, ?_, by rw [inv_inv, hH]⟩
    rw [map_mul, map_C, ← mul_assoc, ← C_mul, ← hbd, mul_comm b, inv_mul_cancel_left₀ hd, hG]

/-- **Factorizations of specializations.** Let `F` be a polynomial in several variables over a GCD
domain `A`, and suppose that in every factorization of `F` one of the two factors does not involve
the variable `i`. Then there are finitely many irreducible `q ∈ A[X]` of positive degree and a
nonzero `a ∈ A` such that `φ(F)` has the same property for every ring homomorphism `φ` from `A` to
the field `k` with `φ(a) ≠ 0` for which every `φ(q)` is irreducible. -/
theorem exists_forall_map_eq_mul_degreeOf_eq_zero [CommRing A] [Nontrivial A] [IsGCDMonoid A]
    [Field k] {F : MvPolynomial ι A} {i : ι}
    (hF : ∀ G H, F = G * H → degreeOf i G = 0 ∨ degreeOf i H = 0) :
    ∃ (s : Finset (Polynomial A)) (a : A), a ≠ 0 ∧ (∀ q ∈ s, Irreducible q ∧ 0 < q.natDegree) ∧
      ∀ φ : A →+* k, φ a ≠ 0 → (∀ q ∈ s, Irreducible (q.map φ)) →
        ∀ G H, map φ F = G * H → degreeOf i G = 0 ∨ degreeOf i H = 0 := by
  classical
  have : IsDomain A := TauCeti.isDomain_of_isGCDMonoid
  by_cases hF0 : F = 0
  · refine ⟨∅, 1, one_ne_zero, by simp, fun φ _ _ G H h ↦ ?_⟩
    rw [hF0, map_zero, zero_eq_mul] at h
    exact h.imp (fun h ↦ by rw [h, degreeOf_zero]) fun h ↦ by rw [h, degreeOf_zero]
  obtain ⟨e, he⟩ := exists_injOn_weight_setOf_le_degreeOf F
  obtain ⟨a₀, M, hM, hFM⟩ := Polynomial.exists_eq_C_mul_prod_irreducible
    (aeval (fun s ↦ (Polynomial.X : Polynomial A) ^ e s) F)
  obtain ⟨S, hS, h⟩ := exists_finset_forall_map_eq_mul (k := k) hF0 he hFM
  refine ⟨M.toFinset, ∏ c ∈ S, c, Finset.prod_ne_zero_iff.mpr fun c hc ↦ ne_of_mem_of_not_mem hc hS,
    by simpa using hM, fun φ hφ hφM G H hGH ↦ ?_⟩
  rw [map_prod, Finset.prod_ne_zero_iff] at hφ
  obtain ⟨P, Q, hPQ, c, -, rfl, rfl⟩ := h φ hφ (by simpa using hφM) G H hGH
  have hle (x : k) (Q : MvPolynomial ι A) (h : degreeOf i Q = 0) :
      degreeOf i (C x * map φ Q) = 0 :=
    Nat.le_zero.mp ((degreeOf_C_mul_le _ _ _).trans ((degreeOf_map_le φ Q i).trans h.le))
  exact (hF P Q hPQ).imp (hle _ _) (hle _ _)

section Irreducible

variable {E : Type*} [CommRing A] [Field k] [Field E] [Algebra A E] [FaithfulSMul A E]
  {F : MvPolynomial ι A}

/-- Suppose that `F` is irreducible over a field containing `A`. If a nonzero coefficient of `F` at
a nonzero exponent vector survives `φ` and every factorization of `φ(F)` comes from one of `F`, then
`φ(F)` is irreducible. -/
private theorem irreducible_map_of_forall_map_eq_mul (hF : Irreducible (map (algebraMap A E) F))
    {φ : A →+* k} {μ : ι →₀ ℕ} (hμ : μ ≠ 0) (hφ : φ (F.coeff μ) ≠ 0)
    (h : ∀ G H, map φ F = G * H →
      ∃ P Q, F = P * Q ∧ ∃ c : k, c ≠ 0 ∧ G = C c * map φ P ∧ H = C c⁻¹ * map φ Q) :
    Irreducible (map φ F) := by
  rw [← coeff_map] at hφ
  have hφ0 : map φ F ≠ 0 := ne_zero_iff.mpr ⟨μ, hφ⟩
  have hunit {c : k} {P : MvPolynomial ι A} (h0 : C c * map φ P ≠ 0)
      (hP : IsUnit (map (algebraMap A E) P)) : IsUnit (C c * map φ P) := by
    rw [isUnit_iff_totalDegree_eq_zero hP.ne_zero,
      totalDegree_map_of_injective _ (FaithfulSMul.algebraMap_injective A E),
      totalDegree_eq_zero_iff_eq_C] at hP
    rw [hP, map_C, ← C_mul] at h0 ⊢
    exact (isUnit_iff_ne_zero.mpr (C_ne_zero.mp h0)).map C
  refine ⟨fun hu ↦ hφ ((isUnit_iff.mp hu).2 μ hμ).eq_zero, fun G H hGH ↦ ?_⟩
  obtain ⟨hG0, hH0⟩ := mul_ne_zero_iff.mp (hGH ▸ hφ0)
  obtain ⟨P, Q, hPQ, c, -, rfl, rfl⟩ := h G H hGH
  exact (hF.isUnit_or_isUnit (by rw [hPQ, map_mul])).imp (hunit hG0) (hunit hH0)

omit [FaithfulSMul A E] in
/-- A polynomial irreducible over a field containing `A` has a nonzero coefficient at a nonzero
exponent vector. -/
private theorem exists_ne_zero_coeff_ne_zero_of_irreducible
    (hF : Irreducible (map (algebraMap A E) F)) : ∃ μ, μ ≠ 0 ∧ F.coeff μ ≠ 0 := by
  by_contra! h
  refine hF.not_isUnit (isUnit_iff.mpr
    ⟨isUnit_iff_ne_zero.mpr fun h0 ↦ hF.ne_zero ?_, fun μ hμ ↦ ?_⟩)
  · ext μ
    by_cases hμ : μ = 0
    · simp [hμ, h0]
    · simp [coeff_map, h μ hμ]
  · rw [coeff_map, h μ hμ, map_zero]
    exact IsNilpotent.zero

/-- **Kronecker's reduction of irreducible specialization to one variable, for a given Kronecker
image.** Let `A` be a domain and let `F` be a polynomial in several variables over `A` that is
irreducible over a field `E` containing `A`, for example the fraction field of `A`. Let the weight
`e` separate the exponent vectors bounded by the partial degrees of `F`; for variables indexed by
`Fin n` one can take `e i = d ^ i` for `d` greater than these degrees (`Finsupp.injOn_weight_pow`).
Let the image of `F` under the Kronecker substitution `Xₛ ↦ X ^ eₛ` be a constant times the product
of a multiset `M` of polynomials in one variable, for example its irreducible factors of positive
degree. Then there is a nonzero `a ∈ A` such that `φ(F)` is irreducible for every ring
homomorphism `φ` from `A` to the field `k` with `φ(a) ≠ 0` for which every `φ(q)`, for `q ∈ M`, is
irreducible. -/
theorem exists_ne_zero_forall_irreducible_map_of_aeval_X_pow_eq
    (hF : Irreducible (map (algebraMap A E) F)) {e : ι → ℕ}
    (he : Set.InjOn (weight e) {μ | ∀ i, μ i ≤ degreeOf i F}) {a₀ : A} {M : Multiset (Polynomial A)}
    (hM : aeval (fun s ↦ (Polynomial.X : Polynomial A) ^ e s) F = Polynomial.C a₀ * M.prod) :
    ∃ a : A, a ≠ 0 ∧ ∀ φ : A →+* k, φ a ≠ 0 → (∀ q ∈ M, Irreducible (q.map φ)) →
      Irreducible (map φ F) := by
  have : IsDomain A := (FaithfulSMul.algebraMap_injective A E).isDomain
  obtain ⟨μ, hμ, hFμ⟩ := exists_ne_zero_coeff_ne_zero_of_irreducible hF
  obtain ⟨S, hS, h⟩ := exists_finset_forall_map_eq_mul (k := k) (ne_zero_iff.mpr ⟨μ, hFμ⟩) he hM
  refine ⟨(∏ c ∈ S, c) * F.coeff μ, mul_ne_zero
    (Finset.prod_ne_zero_iff.mpr fun c hc ↦ ne_of_mem_of_not_mem hc hS) hFμ, fun φ hφ hφM ↦ ?_⟩
  rw [map_mul, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at hφ
  exact irreducible_map_of_forall_map_eq_mul hF hμ hφ.2 (h φ hφ.1 hφM)

omit [FaithfulSMul A E] in
/-- **Kronecker's reduction of irreducible specialization to one variable.** Let `A` be a domain
with fraction field `E`, and let `F` be a polynomial in several variables over `A` that is
irreducible over `E`. Then there are finitely many polynomials `q ∈ A[X]` irreducible over `E` and a
nonzero `a ∈ A` such that `φ(F)` is irreducible for every ring homomorphism `φ` from `A` to the
field `k` with `φ(a) ≠ 0` for which every `φ(q)` is irreducible. -/
theorem exists_forall_irreducible_map_of_irreducible_map_algebraMap [IsFractionRing A E]
    (hF : Irreducible (map (algebraMap A E) F)) :
    ∃ (s : Finset (Polynomial A)) (a : A), a ≠ 0 ∧
      (∀ q ∈ s, Irreducible (q.map (algebraMap A E))) ∧
      ∀ φ : A →+* k, φ a ≠ 0 → (∀ q ∈ s, Irreducible (q.map φ)) → Irreducible (map φ F) := by
  classical
  have hinj := IsFractionRing.injective A E
  have : IsDomain A := hinj.isDomain
  obtain ⟨e, he⟩ := exists_injOn_weight_setOf_le_degreeOf F
  obtain ⟨b, a₀, M, hb, hM, hFM⟩ := Polynomial.exists_C_mul_eq_C_mul_prod_irreducible_map E
    (aeval (fun s ↦ (Polynomial.X : Polynomial A) ^ e s) F)
  -- The reduction is applied to the multiple `b F`, whose Kronecker image is `a₀ ∏ M`.
  obtain ⟨a, ha, h⟩ := exists_ne_zero_forall_irreducible_map_of_aeval_X_pow_eq (k := k) (E := E)
    (F := C b * F) (by
      rwa [map_mul, map_C, irreducible_isUnit_mul (((map_ne_zero_iff _ hinj).mpr hb).isUnit.map C)])
    (by simpa only [degreeOf_C_mul _ _ (mem_nonZeroDivisors_of_ne_zero hb)] using he)
    (by rw [map_mul, aeval_C, Polynomial.algebraMap_eq, hFM])
  refine ⟨M.toFinset, a * b, mul_ne_zero ha hb, by simpa using hM, fun φ hφ hφM ↦ ?_⟩
  rw [map_mul, mul_ne_zero_iff] at hφ
  have := h φ hφ.1 (by simpa using hφM)
  rwa [map_mul, map_C, irreducible_isUnit_mul (hφ.2.isUnit.map C)] at this

end Irreducible

end MvPolynomial

namespace Polynomial

/-- **Irreducibility of specializations over a field of rational functions.** Let `A` be a unique
factorization domain and let `f ∈ A[X_τ][Y]` be irreducible over the fraction field of `A[X_τ]`.
Then there are finitely many irreducible `q ∈ A[X]` of positive degree and a nonzero `a ∈ A` such
that `φ(f)` is irreducible over the fraction field of `k[X_τ]` for every ring homomorphism `φ` from
`A` to the field `k` with `φ(a) ≠ 0` for which every `φ(q)` is irreducible. -/
theorem exists_forall_irreducible_map_map_algebraMap {τ A k E L : Type*} [CommRing A] [IsDomain A]
    [UniqueFactorizationMonoid A] [Field k] [Field E] [Algebra (MvPolynomial τ A) E]
    [IsFractionRing (MvPolynomial τ A) E] [Field L] [Algebra (MvPolynomial τ k) L]
    [IsFractionRing (MvPolynomial τ k) L] {f : (MvPolynomial τ A)[X]}
    (hf : Irreducible (f.map (algebraMap (MvPolynomial τ A) E))) :
    ∃ (s : Finset A[X]) (a : A), a ≠ 0 ∧ (∀ q ∈ s, Irreducible q ∧ 0 < q.natDegree) ∧
      ∀ φ : A →+* k, φ a ≠ 0 → (∀ q ∈ s, Irreducible (q.map φ)) →
        Irreducible ((f.map (MvPolynomial.map φ)).map (algebraMap (MvPolynomial τ k) L)) := by
  obtain ⟨hpos, hfac⟩ := irreducible_map_algebraMap_iff_natDegree.mp hf
  set F := (MvPolynomial.optionEquivLeft A τ).symm f
  obtain ⟨s, a, ha, hs, h⟩ := MvPolynomial.exists_forall_map_eq_mul_degreeOf_eq_zero (k := k)
    (F := F) (i := none) fun G H hGH ↦ by
      rw [← MvPolynomial.natDegree_optionEquivLeft, ← MvPolynomial.natDegree_optionEquivLeft]
      exact hfac _ _ (by rw [← map_mul, ← hGH, AlgEquiv.apply_symm_apply])
  have hlc : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hpos)
  obtain ⟨μ, hμ⟩ := MvPolynomial.ne_zero_iff.mp hlc
  refine ⟨s, a * f.leadingCoeff.coeff μ, mul_ne_zero ha hμ, hs, fun φ hφ hφs ↦ ?_⟩
  rw [map_mul, mul_ne_zero_iff] at hφ
  refine irreducible_map_algebraMap_iff_natDegree.mpr ⟨?_, fun g₁ g₂ hg ↦ ?_⟩
  · rwa [natDegree_map_of_leadingCoeff_ne_zero _ fun h0 ↦ hφ.2 (by
      rw [← MvPolynomial.coeff_map, h0, AddMonoidAlgebra.coeff_zero, zero_apply])]
  · have := h φ hφ.1 hφs ((MvPolynomial.optionEquivLeft k τ).symm g₁)
      ((MvPolynomial.optionEquivLeft k τ).symm g₂) (by
        rw [← map_mul, ← hg, AlgEquiv.eq_symm_apply, MvPolynomial.optionEquivLeft_map,
          AlgEquiv.apply_symm_apply])
    simpa only [← MvPolynomial.natDegree_optionEquivLeft, AlgEquiv.apply_symm_apply] using this

end Polynomial
