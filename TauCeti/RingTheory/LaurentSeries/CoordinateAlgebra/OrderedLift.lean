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
public import TauCeti.RingTheory.LaurentSeries.CoordinateAlgebra.Basic

/-!
# Ordered substitutions in the coordinate algebra of Laurent tuples

Let `F` be the coordinate algebra of the `ι`-tuples of Laurent series
(`TauCeti.LaurentCoordinateAlgebra`), a completion of the polynomial algebra in the coordinates
`q_(i,j)`, and let `A` be a complete algebra, not necessarily commutative, whose topology is defined
by left ideals. Given elements `x (i,j)` of `A` which tend to zero as `j → -∞`, we would like to
substitute `x (i,j)` for `q_(i,j)`. If the `x (i,j)` do not commute, there is no homomorphism
`F → A` with these values, and the products of the `x (i,j)` in an arbitrary order do not extend to
`F`: a product is certainly small if its _rightmost_ factor is small, since left ideals absorb
multiplication from the left, but it need not be small if only another factor is.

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
* `TauCeti.LaurentCoordinateAlgebra.orderedLift_one`,
  `TauCeti.LaurentCoordinateAlgebra.orderedLift_coord_pow`: its values at `1` and at the powers of a
  coordinate.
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

private theorem indexEquiv_le_indexEquiv {p q : ι × ℤ} :
    indexEquiv p ≤ indexEquiv q ↔ q.2 < p.2 ∨ q.2 = p.2 ∧ p.1 ≤ q.1 := by
  simp [indexEquiv, Prod.Lex.toLex_le_toLex, eq_comm]

/-- The factors `(i, j)` of a monomial, listed with their multiplicities in the order of decreasing
`j`, and for equal `j` in the order of increasing `i`. -/
def orderedFactors (m : ι × ℤ →₀ ℕ) : List (ι × ℤ) :=
  ((m.toMultiset.map indexEquiv).sort).map indexEquiv.symm

@[simp]
theorem coe_orderedFactors (m : ι × ℤ →₀ ℕ) : (orderedFactors m : Multiset (ι × ℤ)) =
    m.toMultiset := by
  rw [orderedFactors, ← Multiset.map_coe, Multiset.sort_eq, Multiset.map_map]
  simp

/-- Along the ordered factors `(i, j)` of a monomial `j` decreases, and `i` increases where `j` is
constant. Together with `coe_orderedFactors` this characterizes the list. -/
theorem pairwise_orderedFactors (m : ι × ℤ →₀ ℕ) :
    (orderedFactors m).Pairwise fun p q ↦ q.2 < p.2 ∨ q.2 = p.2 ∧ p.1 ≤ q.1 := by
  refine List.pairwise_map.2 ((Multiset.pairwise_sort _ _).imp fun {a b} h ↦ ?_)
  exact indexEquiv_le_indexEquiv.1 (by simpa using h)

/-- The monomial `1` has no factors. -/
@[simp]
theorem orderedFactors_zero : orderedFactors (0 : ι × ℤ →₀ ℕ) = [] :=
  (Multiset.coe_eq_zero _).1 (by simp)

/-- The factors of a power of a single coordinate. -/
@[simp]
theorem orderedFactors_single (p : ι × ℤ) (n : ℕ) :
    orderedFactors (Finsupp.single p n) = List.replicate n p :=
  List.perm_replicate.1 <| Multiset.coe_eq_coe.1 <| by
    rw [coe_orderedFactors, Finsupp.toMultiset_single, Multiset.coe_replicate,
      Multiset.nsmul_singleton]

/-- The product of the elements `x (i, j)` over the factors of a monomial, in the order of
decreasing `j` from left to right. -/
def orderedProd [Monoid A] (x : ι × ℤ → A) (m : ι × ℤ →₀ ℕ) : A :=
  ((orderedFactors m).map x).prod

theorem orderedProd_def [Monoid A] (x : ι × ℤ → A) (m : ι × ℤ →₀ ℕ) :
    orderedProd x m = ((orderedFactors m).map x).prod :=
  (rfl)

/-- The ordered product over the monomial `1` is `1`. -/
@[simp]
theorem orderedProd_zero [Monoid A] (x : ι × ℤ → A) : orderedProd x 0 = 1 := by
  simp [orderedProd]

/-- The ordered product over a power of a single coordinate. -/
@[simp]
theorem orderedProd_single [Monoid A] (x : ι × ℤ → A) (p : ι × ℤ) (n : ℕ) :
    orderedProd x (Finsupp.single p n) = x p ^ n := by
  simp [orderedProd]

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
  prod_mem_of_pairwise hU _ ((pairwise_orderedFactors m).imp fun h ↦ h.elim le_of_lt (·.1.le))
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
  haveI := IsLinearTopology.continuousConstSMul_of_isScalarTower k A A
  extendLinear (orderedLiftPoly x) fun _ ↦ exists_nat_forall_orderedLiftPoly_mem hx

variable {x : ι × ℤ → A} (hx : Tendsto x (comap Prod.snd atBot) (𝓝 0))

/-- The ordered substitution sends a monomial to the ordered product. -/
@[simp]
theorem orderedLift_monomial (m : ι × ℤ →₀ ℕ) :
    orderedLift x hx (ofMvPolynomial ι k (monomial m 1)) = orderedProd x m := by
  have := IsLinearTopology.continuousConstSMul_of_isScalarTower k A A
  rw [orderedLift, extendLinear_ofMvPolynomial, orderedLiftPoly_monomial]

/-- The ordered substitution sends `1` to `1`. -/
@[simp]
theorem orderedLift_one : orderedLift x hx (1 : LaurentCoordinateAlgebra ι k) = 1 := by
  simpa using orderedLift_monomial (k := k) hx 0

/-- The ordered substitution sends the powers of `q_(i,j)` to the powers of `x (i,j)`. -/
@[simp]
theorem orderedLift_coord_pow (i : ι) (j : ℤ) (n : ℕ) :
    orderedLift x hx (coord (k := k) i j ^ n) = x (i, j) ^ n := by
  rw [← ofMvPolynomial_X (i, j), ← map_pow, X_pow_eq_monomial, orderedLift_monomial,
    orderedProd_single]

/-- The ordered substitution sends `q_(i,j)` to `x (i,j)`. -/
@[simp]
theorem orderedLift_coord (i : ι) (j : ℤ) :
    orderedLift x hx (coord (k := k) i j) = x (i, j) := by
  simpa only [pow_one] using orderedLift_coord_pow (k := k) hx i j 1

/-- **The ordered substitution lifts homomorphisms.** Let `π : A → B` be a continuous homomorphism
and `c` a continuous homomorphism from the coordinate algebra to `B`. If `x (i,j)` lifts
`c q_(i,j)`, then the ordered substitution lifts `c`. -/
theorem map_orderedLift {B : Type*} [Semiring B] [Algebra k B] [TopologicalSpace B] [T2Space B]
    (π : A →ₐ[k] B) (hπ : Continuous π) (c : LaurentCoordinateAlgebra ι k →ₐ[k] B)
    (hc : Continuous c) (hxc : ∀ p, π (x p) = c (coord p.1 p.2))
    (f : LaurentCoordinateAlgebra ι k) : π (orderedLift x hx f) = c f := by
  have h : π.toLinearMap ∘ₗ (orderedLift x hx).toLinearMap = c.toLinearMap := by
    refine linearMap_ext_of_continuous (hπ.comp (orderedLift x hx).continuous) hc fun m ↦ ?_
    -- both sides are the ordered product of the `c q_(i,j)`
    have h₁ : π (orderedProd x m) = orderedProd (fun p ↦ c (coord p.1 p.2)) m := by
      simpa [hxc] using map_orderedProd (π : A →* B) x m
    have h₂ : c (ofMvPolynomial ι k (monomial m 1)) =
        orderedProd (fun p ↦ c (coord p.1 p.2)) m := by
      simpa using map_orderedProd (c : LaurentCoordinateAlgebra ι k →* B)
        (fun p ↦ coord p.1 p.2) m
    simpa using h₁.trans h₂.symm
  exact LinearMap.congr_fun h f

end TauCeti.LaurentCoordinateAlgebra
