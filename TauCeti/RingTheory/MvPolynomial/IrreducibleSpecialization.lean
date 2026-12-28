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
import TauCeti.RingTheory.MvPolynomial.Kronecker
import TauCeti.RingTheory.Polynomial.IrreducibleBasis.Basic
import TauCeti.RingTheory.Polynomial.Primitive

/-!
# Irreducibility of specializations by the Kronecker substitution

Let `A` be a GCD domain, for example `A = K[T]`, and let `φ : A →+* k` run over the ring
homomorphisms to a field `k`. This file reduces the question whether the specialization `φ(F)` of a
polynomial `F` in several variables over `A` has a nontrivial factorization to polynomials in one
variable: there are finitely many irreducible `q ∈ A[X]` of positive degree and
a nonzero `a ∈ A`, depending only on `F`, such that `φ(F)` has no new factorization whenever
`φ(a) ≠ 0` and every `φ(q)` is irreducible. For `A = K[T]` the condition on the `φ(q)` is the one of
Hilbert's irreducibility theorem in one parameter.

## Proof

Choose a weight `e` separating the exponent vectors bounded by the partial degrees of `F`, and let
`κ` be the Kronecker substitution `Xₛ ↦ X ^ eₛ`. Factor `κ F = a₀ ∏ q` into a constant and
irreducible polynomials of positive degree. If `φ(F) = G H` and every `φ(q)` is irreducible, then
unique factorization in `k[X]` shows that, up to constants, `κ G` and `κ H` are the images under
`φ` of complementary subproducts of `∏ q`. Undoing the substitution on both subproducts gives
polynomials `P` and `Q` over `A` with `φ(F) = φ(a₀ P Q)`. One nonzero coefficient of each nonzero
difference `F - a₀ P Q`, for the finitely many pairs of subproducts, is made a factor of `a`, so
that `F = a₀ P Q` already over `A`.

## Main results

* `MvPolynomial.exists_forall_map_eq_mul_degreeOf_eq_zero`: if `F` is not a product of two
  polynomials involving the variable `i`, then neither are its good specializations.
* `Polynomial.exists_forall_irreducible_map_map_algebraMap`: if `f ∈ A[X_τ][Y]` is irreducible over
  the fraction field of `A[X_τ]`, then its good specializations are irreducible over the fraction
  field of `k[X_τ]`.

## References

* M. Fried, M. Jarden, *Field Arithmetic*, 3rd ed., §12.1, for the reduction of Hilbert sets in
  several parameters to one parameter.
-/

public section

noncomputable section

namespace MvPolynomial

open Finsupp

variable {ι A k : Type*}

section OfKronecker

variable [CommSemiring A] [CommSemiring k] {e : ι → ℕ} {D : Finset (ι →₀ ℕ)}

/-- The inverse of the Kronecker substitution `Xₛ ↦ X ^ eₛ` on polynomials supported in `D`: the
coefficient of `X^μ` for `μ ∈ D` is the coefficient of `X ^ (weight e μ)` in `q`. -/
private def ofKronecker (e : ι → ℕ) (D : Finset (ι →₀ ℕ)) (q : Polynomial A) :
    MvPolynomial ι A := ∑ μ ∈ D, monomial μ (q.coeff (weight e μ))

private theorem ofKronecker_C_mul (a : A) (q : Polynomial A) :
    ofKronecker e D (Polynomial.C a * q) = C a * ofKronecker e D q := by
  simp [ofKronecker, Finset.mul_sum, C_mul_monomial]

private theorem map_ofKronecker (φ : A →+* k) (q : Polynomial A) :
    map φ (ofKronecker e D q) = ofKronecker e D (q.map φ) := by
  simp [ofKronecker, map_monomial]

private theorem ofKronecker_aeval (he : Set.InjOn (weight e) (D : Set (ι →₀ ℕ)))
    {f : MvPolynomial ι A} (hf : f.support ⊆ D) :
    ofKronecker e D (aeval (fun s ↦ (Polynomial.X : Polynomial A) ^ e s) f) = f := by
  rw [ofKronecker, Finset.sum_congr rfl fun μ hμ ↦ by
    rw [coeff_aeval_X_pow_weight he (Finset.coe_subset.mpr hf) hμ]]
  conv_rhs => rw [f.as_sum]
  exact (Finset.sum_subset hf fun μ _ h ↦ by rw [notMem_support_iff.mp h, monomial_zero]).symm

end OfKronecker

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
  · rw [map_ofKronecker, Polynomial.map_prod, ← ofKronecker_C_mul, ← hGt, ofKronecker_aeval he hG]
  · rw [map_ofKronecker, Polynomial.map_prod, ← ofKronecker_C_mul, ← hHu, ofKronecker_aeval he hH]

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
  have hzero {G H : MvPolynomial ι k} (h : G * H = 0) : degreeOf i G = 0 ∨ degreeOf i H = 0 :=
    (mul_eq_zero.mp h).imp (fun h ↦ by rw [h, degreeOf_zero]) fun h ↦ by rw [h, degreeOf_zero]
  by_cases hF0 : F = 0
  · exact ⟨∅, 1, one_ne_zero, by simp, fun φ _ _ G H h ↦ hzero (by rw [← h, hF0, map_zero])⟩
  set m : ι →₀ ℕ := Multiset.toFinsupp F.degrees
  have hm (j) : degreeOf j F = m j := by rw [Multiset.toFinsupp_apply, degreeOf_def]
  obtain ⟨e, he⟩ := Finsupp.exists_injOn_weight (Finset.Iic m)
  have hκ : aeval (fun s ↦ (Polynomial.X : Polynomial A) ^ e s) F ≠ 0 := fun h ↦ hF0 <| by
    rw [← ofKronecker_aeval he (f := F) fun μ hμ ↦ Finset.mem_Iic.mpr fun j ↦
      degreeOf_le_iff.mp (hm j).le μ hμ, h]
    simp [ofKronecker]
  obtain ⟨a₀, M, hM, hκM⟩ := Polynomial.exists_eq_C_mul_prod_irreducible
    (aeval (fun s ↦ (Polynomial.X : Polynomial A) ^ e s) F)
  have ha₀ : a₀ ≠ 0 := by
    rintro rfl
    exact hκ (by rw [hκM, Polynomial.C_0, zero_mul])
  let P (t : Finset M) : MvPolynomial ι A :=
    ofKronecker e (Finset.Iic m) (∏ j ∈ t, (j : Polynomial A))
  choose c hc hcΔ using fun t : Finset M × Finset M ↦
    exists_ne_zero_forall_map_eq_zero (k := k) (F - C a₀ * P t.1 * P t.2)
  refine ⟨M.toFinset, a₀ * ∏ t, c t, mul_ne_zero ha₀ (Finset.prod_ne_zero_iff.mpr fun t _ ↦ hc t),
    by simpa using hM, fun φ hφ hirr G H hGH ↦ ?_⟩
  rw [map_mul, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at hφ
  by_cases h0 : G * H = 0
  · exact hzero h0
  obtain ⟨hG0, hH0⟩ := mul_ne_zero_iff.mp h0
  have hdeg (j : ι) : degreeOf j G + degreeOf j H ≤ m j := by
    rw [← degreeOf_mul_eq hG0 hH0, ← hGH, ← hm]
    exact degreeOf_map_le φ F j
  have hsupp {Q : MvPolynomial ι k} (hQ : ∀ j, degreeOf j Q ≤ m j) : Q.support ⊆ Finset.Iic m :=
    fun μ hμ ↦ Finset.mem_Iic.mpr fun j ↦ degreeOf_le_iff.mp (hQ j) μ hμ
  obtain ⟨t, u, b, d, hbd, hG, hH⟩ := exists_eq_C_mul_map_ofKronecker (T := Finset.univ)
    (q := fun j : M ↦ (j : Polynomial A)) he
    (fun j _ ↦ hirr j (Multiset.mem_toFinset.mpr Multiset.coe_mem)) hφ.1
    (hsupp fun j ↦ (Nat.le_add_right _ _).trans (hdeg j))
    (hsupp fun j ↦ (Nat.le_add_left _ _).trans (hdeg j))
    (by rw [← hGH, ← map_aeval_X_pow, hκM, Polynomial.map_mul, Polynomial.map_C,
      Multiset.prod_eq_prod_coe, Polynomial.map_prod])
  have hFtu : F = C a₀ * P t * P u := by
    refine sub_eq_zero.mp (hcΔ (t, u) φ (hφ.2 _ (Finset.mem_univ _)) ?_)
    rw [map_sub, map_mul, map_mul, map_C, hGH, hG, hH, ← hbd, C_mul]
    ring
  have hle (x : k) (Q : MvPolynomial ι A) (h : degreeOf i Q = 0) :
      degreeOf i (C x * map φ Q) = 0 :=
    Nat.le_zero.mp ((degreeOf_C_mul_le _ _ _).trans ((degreeOf_map_le φ Q i).trans h.le))
  rw [hG, hH]
  refine (hF _ _ hFtu).imp (fun h ↦ hle _ _ ?_) (hle _ _)
  rwa [degreeOf_C_mul _ _ (mem_nonZeroDivisors_of_ne_zero ha₀)] at h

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
