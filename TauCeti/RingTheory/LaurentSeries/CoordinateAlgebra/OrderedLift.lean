/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Multiset.Sort
public import Mathlib.Order.Prod.Lex.Basic
import Mathlib.RingTheory.MvPolynomial.Ideal
import TauCeti.Topology.Algebra.Nonarchimedean.LinearTopology
public import TauCeti.RingTheory.LaurentSeries.CoordinateAlgebra

/-!
# Ordered substitutions in the coordinate algebra of Laurent tuples

Let `F` be the coordinate algebra of the `ι`-tuples of Laurent series
(`TauCeti.LaurentCoordinateAlgebra`), a completion of the polynomial algebra in the coordinates
`q_(i,j)`, and let `A` be a complete algebra, not necessarily commutative, whose topology is defined
by left ideals. Given elements `x (i,j)` of `A` which tend to zero as `j → -∞`, we would like to
substitute `x (i,j)` for `q_(i,j)`. If the `x (i,j)` do not commute, there is no homomorphism
`F → A` with these values, and the products of the `x (i,j)` in an arbitrary order do not extend to
`F`: a product is small only if its _rightmost_ factor is small.

This file constructs the continuous linear map `F → A` which sends a monomial in the `q_(i,j)` to
the product of the corresponding `x (i,j)`, in the order in which `j` decreases from left to right
(`TauCeti.LaurentCoordinateAlgebra.orderedLift`). Then a small factor, if there is one, is on the
right. Ties are broken by a linear order on `ι`. The map is not multiplicative in general.

## Main definitions

* `TauCeti.LaurentCoordinateAlgebra.orderedProd`: the ordered product of the `x (i,j)` over a
  monomial.
* `TauCeti.LaurentCoordinateAlgebra.orderedLift`: the ordered substitution, as a continuous linear
  map.

## Main results

* `TauCeti.LaurentCoordinateAlgebra.orderedLift_monomial`: its values on the monomials.
* `TauCeti.LaurentCoordinateAlgebra.map_orderedLift`: a continuous homomorphism `A → B` such that
  the images of the `x (i,j)` are the values on the `q_(i,j)` of a continuous homomorphism `F → B`
  carries the ordered substitution to this homomorphism.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, §4.3.2, for the completed polynomial
  algebra of the Segal–Sugawara modes, whose topology is defined by left ideals of the completed
  enveloping algebra.
-/

public section

noncomputable section

open Filter MvPolynomial Topology

namespace TauCeti.LaurentCoordinateAlgebra

variable {ι k A : Type*} [LinearOrder ι]

/-- The indices `(i, j)` ordered by decreasing `j`, and then by `i`. -/
private def indexEquiv : ι × ℤ ≃ ℤᵒᵈ ×ₗ ι :=
  (Equiv.prodComm ι ℤ).trans ((OrderDual.toDual.prodCongr (.refl ι)).trans toLex)

private theorem snd_le_of_indexEquiv_le {p q : ι × ℤ} (h : indexEquiv p ≤ indexEquiv q) :
    q.2 ≤ p.2 :=
  OrderDual.toDual_le_toDual.1 (Prod.Lex.monotone_fst _ _ h)

/-- The factors `(i, j)` of a monomial, listed with their multiplicities in the order of decreasing
`j`, and for equal `j` in the order of increasing `i`. -/
def orderedFactors (m : ι × ℤ →₀ ℕ) : List (ι × ℤ) :=
  ((m.toMultiset.map indexEquiv).sort).map indexEquiv.symm

@[simp]
theorem coe_orderedFactors (m : ι × ℤ →₀ ℕ) : (orderedFactors m : Multiset (ι × ℤ)) =
    m.toMultiset := by
  rw [orderedFactors, ← Multiset.map_coe, Multiset.sort_eq, Multiset.map_map]
  simp

/-- The second index decreases along the ordered factors of a monomial. -/
theorem pairwise_orderedFactors (m : ι × ℤ →₀ ℕ) :
    (orderedFactors m).Pairwise fun p q ↦ q.2 ≤ p.2 := by
  refine List.pairwise_map.2 ((Multiset.pairwise_sort _ _).imp fun {a b} h ↦ ?_)
  exact snd_le_of_indexEquiv_le (by simpa using h)

/-- The product of the elements `x (i, j)` over the factors of a monomial, in the order of
decreasing `j` from left to right. -/
def orderedProd [Monoid A] (x : ι × ℤ → A) (m : ι × ℤ →₀ ℕ) : A :=
  ((orderedFactors m).map x).prod

theorem orderedProd_def [Monoid A] (x : ι × ℤ → A) (m : ι × ℤ →₀ ℕ) :
    orderedProd x m = ((orderedFactors m).map x).prod :=
  (rfl)

/-- Homomorphisms preserve ordered products. -/
theorem map_orderedProd [Monoid A] {B : Type*} [Monoid B] (φ : A →* B) (x : ι × ℤ → A)
    (m : ι × ℤ →₀ ℕ) : φ (orderedProd x m) = orderedProd (fun p ↦ φ (x p)) m := by
  simp [orderedProd, map_list_prod, Function.comp_def]

/-- In a commutative monoid the order of the factors does not matter. -/
theorem orderedProd_eq_prod [CommMonoid A] (x : ι × ℤ → A) (m : ι × ℤ →₀ ℕ) :
    orderedProd x m = m.prod fun p n ↦ x p ^ n := by
  rw [orderedProd, ← Multiset.prod_coe, ← Multiset.map_coe, coe_orderedFactors,
    Finsupp.toMultiset_map, Finsupp.prod_toMultiset, Finsupp.prod_mapDomain_index (by simp)
      fun _ _ _ ↦ pow_add _ _ _]

/-- The ordered product of the coordinates over a monomial is this monomial. -/
@[simp]
theorem orderedProd_coord [CommRing k] (m : ι × ℤ →₀ ℕ) :
    orderedProd (fun p : ι × ℤ ↦ coord (k := k) p.1 p.2) m =
      ofMvPolynomial ι k (monomial m 1) := by
  simp only [monomial_eq, map_one, one_mul, map_finsuppProd, map_pow, ofMvPolynomial_X,
    orderedProd_eq_prod]

omit [LinearOrder ι] in
private theorem prod_mem_of_pairwise [Ring A] {U : Submodule A A} {x : ι × ℤ → A} {N : ℕ}
    (hU : ∀ p : ι × ℤ, p.2 < -(N : ℤ) → x p ∈ U) :
    ∀ l : List (ι × ℤ), l.Pairwise (fun p q ↦ q.2 ≤ p.2) →
      (∃ p ∈ l, p.2 < -(N : ℤ)) → (l.map x).prod ∈ U
  | [], _, h => by simp at h
  | [p], _, h => by simpa using hU p (by simpa using h)
  | p :: q :: l, hl, h => by
    rw [List.map_cons, List.prod_cons]
    refine U.smul_mem _ (prod_mem_of_pairwise hU (q :: l) hl.of_cons ?_)
    obtain ⟨r, hr, hrN⟩ := h
    rcases List.mem_cons.1 hr with rfl | hr
    · exact ⟨q, List.mem_cons_self, ((List.pairwise_cons.1 hl).1 q List.mem_cons_self).trans_lt hrN⟩
    · exact ⟨r, hr, hrN⟩

/-- If the elements `x (i,j)` with `j < -N` lie in a left ideal, then so does the ordered product
over every monomial with such a factor. -/
theorem orderedProd_mem [Ring A] {U : Submodule A A} {x : ι × ℤ → A} {N : ℕ}
    (hU : ∀ p : ι × ℤ, p.2 < -(N : ℤ) → x p ∈ U) {m : ι × ℤ →₀ ℕ} {p : ι × ℤ} (hp : m p ≠ 0)
    (hpN : p.2 < -(N : ℤ)) : orderedProd x m ∈ U :=
  prod_mem_of_pairwise hU _ (pairwise_orderedFactors m)
    ⟨p, by rwa [← Multiset.mem_coe, coe_orderedFactors, Finsupp.mem_toMultiset,
      Finsupp.mem_support_iff], hpN⟩

variable [CommRing k] [Ring A] [Algebra k A]

/-- The ordered substitution in the polynomials. -/
private def orderedLiftPoly (x : ι × ℤ → A) : MvPolynomial (ι × ℤ) k →ₗ[k] A :=
  (basisMonomials (ι × ℤ) k).constr k (orderedProd x)

private theorem orderedLiftPoly_monomial (x : ι × ℤ → A) (m : ι × ℤ →₀ ℕ) :
    orderedLiftPoly (k := k) x (monomial m 1) = orderedProd x m := by
  simpa [orderedLiftPoly] using (basisMonomials (ι × ℤ) k).constr_basis k (orderedProd x) m

variable [UniformSpace A] [IsLinearTopology A A]

private theorem continuousConstSMul_of_isLinearTopology [IsUniformAddGroup A] :
    ContinuousConstSMul k A :=
  have := IsLinearTopology.continuousConstSMul A A
  IsScalarTower.continuousConstSMul k A A

private theorem exists_nat_forall_orderedLiftPoly_mem {x : ι × ℤ → A}
    (hx : Tendsto x (comap Prod.snd atBot) (𝓝 0)) {V : Set A} (hV : V ∈ 𝓝 0) :
    ∃ N : ℕ, ∀ f, proj N (ofMvPolynomial ι k f) = 0 → orderedLiftPoly x f ∈ V := by
  obtain ⟨U, hU, hUV⟩ := (IsLinearTopology.hasBasis_submodule A).mem_iff.1 hV
  obtain ⟨N, -, hN⟩ := hasBasis_comap_snd_atBot.tendsto_left_iff.1 hx U hU
  refine ⟨N, fun f hf ↦ hUV ?_⟩
  rw [proj_ofMvPolynomial_eq_zero_iff, mem_ideal_span_X_image] at hf
  rw [f.as_sum, map_sum]
  refine U.sum_mem fun m hm ↦ ?_
  obtain ⟨p, hp, hpm⟩ := hf m hm
  rw [← mul_one (f.coeff m), ← smul_eq_mul, ← smul_monomial, map_smul, orderedLiftPoly_monomial,
    Algebra.smul_def]
  exact U.smul_mem _ (orderedProd_mem (fun p hp ↦ hN hp) hpm hp)

variable [IsUniformAddGroup A] [CompleteSpace A] [T2Space A]

/-- **The ordered substitution.** Let `A` be a complete Hausdorff algebra whose topology is defined
by left ideals, and `x (i,j)` elements of `A` which tend to zero as `j → -∞`. This is the continuous
linear map from the coordinate algebra to `A` which sends every monomial in the coordinates
`q_(i,j)` to the product of the `x (i,j)` in the order of decreasing `j` from left to right. -/
def orderedLift (x : ι × ℤ → A) (hx : Tendsto x (comap Prod.snd atBot) (𝓝 0)) :
    LaurentCoordinateAlgebra ι k →L[k] A :=
  haveI : ContinuousConstSMul k A := continuousConstSMul_of_isLinearTopology
  extendLinear (orderedLiftPoly x) fun _ ↦ exists_nat_forall_orderedLiftPoly_mem hx

variable {x : ι × ℤ → A} (hx : Tendsto x (comap Prod.snd atBot) (𝓝 0))

/-- The ordered substitution sends a monomial to the ordered product. -/
@[simp]
theorem orderedLift_monomial (m : ι × ℤ →₀ ℕ) :
    orderedLift x hx (ofMvPolynomial ι k (monomial m 1)) = orderedProd x m := by
  have : ContinuousConstSMul k A := continuousConstSMul_of_isLinearTopology
  rw [orderedLift, extendLinear_ofMvPolynomial, orderedLiftPoly_monomial]

/-- **The ordered substitution lifts homomorphisms.** Let `π : A → B` be a continuous homomorphism
and `c` a continuous homomorphism from the coordinate algebra to the center of `B`. If `x (i,j)`
lifts `c q_(i,j)`, then the ordered substitution lifts `c`. -/
theorem map_orderedLift {B : Type*} [Ring B] [Algebra k B] [TopologicalSpace B] [T2Space B]
    (π : A →ₐ[k] B) (hπ : Continuous π)
    (c : LaurentCoordinateAlgebra ι k →ₐ[k] Subalgebra.center k B) (hc : Continuous c)
    (hxc : ∀ p, π (x p) = c (coord p.1 p.2)) (f : LaurentCoordinateAlgebra ι k) :
    π (orderedLift x hx f) = c f := by
  have h : π.toLinearMap ∘ₗ (orderedLift x hx).toLinearMap =
      (Subalgebra.center k B).val.toLinearMap ∘ₗ c.toLinearMap := by
    refine linearMap_ext_of_continuous (hπ.comp (orderedLift x hx).continuous)
      (continuous_subtypeVal.comp hc) fun m ↦ ?_
    have h₁ := map_orderedProd (π : A →* B) x m
    have h₂ := map_orderedProd
      ((Subalgebra.center k B).val.comp c : LaurentCoordinateAlgebra ι k →* B)
      (fun p ↦ coord p.1 p.2) m
    rw [orderedProd_coord] at h₂
    simpa [hxc] using h₁.trans (by simpa [hxc] using h₂.symm)
  exact LinearMap.congr_fun h f

end TauCeti.LaurentCoordinateAlgebra
