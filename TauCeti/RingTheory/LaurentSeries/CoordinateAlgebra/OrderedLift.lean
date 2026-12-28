/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Multiset.Sort
public import Mathlib.Order.Prod.Lex.Basic
import Mathlib.RingTheory.MvPolynomial.Ideal
public import TauCeti.Algebra.BigOperators.Finsupp.StandardMonomial
public import TauCeti.RingTheory.LaurentSeries.CoordinateAlgebra.Differential.Basic
import TauCeti.Order.Filter.AtTopBot.Group
import TauCeti.Topology.Algebra.Nonarchimedean.LinearTopology

/-!
# Ordered substitutions in the coordinate algebra of Laurent tuples

Let `F` be the coordinate algebra of the `ι`-tuples of Laurent series
(`TauCeti.LaurentCoordinateAlgebra`), a completion of the polynomial algebra in the coordinates
`q_(i,j)`, and let `A` be a complete Hausdorff algebra, not necessarily commutative, whose topology
is defined by left ideals. Given elements `x (i,j)` of `A` which tend to zero as `j → -∞`, uniformly
in `i`, we would like to substitute `x (i,j)` for `q_(i,j)`. If the `x (i,j)` do not commute, there
is no homomorphism `F → A` with these values, and the products of the `x (i,j)` in an arbitrary
order do not extend to `F`: a product is certainly small if its _rightmost_ factor is small, since
left ideals absorb multiplication from the left, but it need not be small if only another factor is.

This file constructs the continuous linear map `F → A` which sends a monomial in the `q_(i,j)` to
the product of the corresponding `x (i,j)`, in the order in which `j` decreases from left to right
(`TauCeti.LaurentCoordinateAlgebra.orderedLift`). Then a small factor, if there is one, is on the
right. Ties are broken by a linear order on `ι`. The map is not multiplicative in general.

## Main definitions

* `TauCeti.LaurentCoordinateAlgebra.orderedProd`: the ordered product of the `x (i,j)` over a
  monomial, an instance of `TauCeti.standardMonomial`.
* `TauCeti.LaurentCoordinateAlgebra.orderedLift`: the ordered substitution, as a continuous linear
  map.

## Main results

* `TauCeti.LaurentCoordinateAlgebra.orderedLift_monomial`: its values on the monomials.
* `TauCeti.LaurentCoordinateAlgebra.orderedLift_one`,
  `TauCeti.LaurentCoordinateAlgebra.orderedLift_coord_pow`: its values at `1` and at the powers of a
  coordinate.
* `TauCeti.LaurentCoordinateAlgebra.orderedLift_mem`: compatibility with the stages; if the
  `x (i,j)` with `j < -N` lie in a closed left ideal, then so do the values on the kernel of the
  projection to the stage `N`.
* `TauCeti.LaurentCoordinateAlgebra.orderedLift_mem_subalgebra`: the values lie in every closed
  subalgebra which contains the `x (i,j)`.
* `TauCeti.LaurentCoordinateAlgebra.map_orderedLift`: a continuous homomorphism `A → B` such that
  the images of the `x (i,j)` are the values on the `q_(i,j)` of a continuous homomorphism `F → B`
  carries the ordered substitution to this homomorphism.
* `TauCeti.LaurentCoordinateAlgebra.map_d_eq_map_orderedLift`: the values at exact differentials
  `dz` of a map on the continuous differentials, in terms of the ordered substitution in `z`.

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
decreasing `j` from left to right, and of increasing `i` where `j` is constant: the standard
monomial for this order of the indices. -/
def orderedProd [Monoid A] (x : ι × ℤ → A) (m : ι × ℤ →₀ ℕ) : A :=
  standardMonomial (x ∘ indexEquiv.symm) (m.mapDomain indexEquiv)

/-- The ordered product is the product along the list of the ordered factors. -/
theorem orderedProd_eq_prod_map_orderedFactors [Monoid A] (x : ι × ℤ → A) (m : ι × ℤ →₀ ℕ) :
    orderedProd x m = ((orderedFactors m).map x).prod := by
  rw [orderedProd, standardMonomial_def, ← Finsupp.toMultiset_map, orderedFactors, List.map_map]

/-- The ordered product over the monomial `1` is `1`. -/
@[simp]
theorem orderedProd_zero [Monoid A] (x : ι × ℤ → A) : orderedProd x 0 = 1 := by
  simp [orderedProd]

/-- The ordered product over a power of a single coordinate. -/
@[simp]
theorem orderedProd_single [Monoid A] (x : ι × ℤ → A) (p : ι × ℤ) (n : ℕ) :
    orderedProd x (Finsupp.single p n) = x p ^ n := by
  simp [orderedProd, Finsupp.mapDomain_single]

/-- Homomorphisms preserve ordered products. -/
theorem map_orderedProd [Monoid A] {B F : Type*} [Monoid B] [FunLike F A B] [MonoidHomClass F A B]
    (φ : F) (x : ι × ℤ → A) (m : ι × ℤ →₀ ℕ) :
    φ (orderedProd x m) = orderedProd (fun p ↦ φ (x p)) m := by
  simp only [orderedProd, map_standardMonomial, Function.comp_def]

/-- In a commutative monoid the order of the factors does not matter. -/
theorem orderedProd_eq_prod [CommMonoid A] (x : ι × ℤ → A) (m : ι × ℤ →₀ ℕ) :
    orderedProd x m = m.prod fun p n ↦ x p ^ n := by
  rw [orderedProd, standardMonomial_eq_prod,
    Finsupp.prod_mapDomain_index_inj indexEquiv.injective]
  simp

/-- The ordered product of the coordinates over a monomial is this monomial. -/
@[simp]
theorem orderedProd_coord [CommRing k] (m : ι × ℤ →₀ ℕ) :
    orderedProd (fun p : ι × ℤ ↦ coord (k := k) p.1 p.2) m =
      ofMvPolynomial ι k (monomial m 1) := by
  simp only [monomial_eq, map_one, one_mul, map_finsuppProd, map_pow, ofMvPolynomial_X,
    orderedProd_eq_prod]

/-- If the elements `x (i,j)` with `j < n` lie in a left ideal, then so does the ordered product
over every monomial with such a factor. -/
theorem orderedProd_mem [Semiring A] {U : Submodule A A} {x : ι × ℤ → A} {n : ℤ}
    (hU : ∀ p : ι × ℤ, p.2 < n → x p ∈ U) {m : ι × ℤ →₀ ℕ} {p : ι × ℤ} (hp : m p ≠ 0)
    (hpn : p.2 < n) : orderedProd x m ∈ U := by
  rw [orderedProd]
  refine standardMonomial_mem_of_forall_le (i := indexEquiv p) ?_ fun q hq ↦ hU _ ?_
  · rwa [Finsupp.mapDomain_apply_of_injective indexEquiv.injective]
  · rw [← indexEquiv.apply_symm_apply q, indexEquiv_le_indexEquiv] at hq
    omega

variable [CommRing k] [Ring A] [Algebra k A]

/-- The ordered substitution in the polynomials. -/
private def orderedLiftPoly (x : ι × ℤ → A) : MvPolynomial (ι × ℤ) k →ₗ[k] A :=
  (basisMonomials (ι × ℤ) k).constr k (orderedProd x)

private theorem orderedLiftPoly_monomial (x : ι × ℤ → A) (m : ι × ℤ →₀ ℕ) :
    orderedLiftPoly (k := k) x (monomial m 1) = orderedProd x m := by
  simpa [orderedLiftPoly] using (basisMonomials (ι × ℤ) k).constr_basis k (orderedProd x) m

private theorem orderedLiftPoly_mem {U : Submodule A A} {x : ι × ℤ → A} {N : ℕ}
    (hU : ∀ p : ι × ℤ, p.2 < -(N : ℤ) → x p ∈ U) {f : MvPolynomial (ι × ℤ) k}
    (hf : proj N (ofMvPolynomial ι k f) = 0) : orderedLiftPoly x f ∈ U := by
  rw [proj_ofMvPolynomial_eq_zero_iff, mem_ideal_span_X_image] at hf
  rw [f.as_sum, map_sum]
  refine U.sum_mem fun m hm ↦ ?_
  obtain ⟨p, hp, hpm⟩ := hf m hm
  rw [← mul_one (f.coeff m), ← smul_eq_mul, ← smul_monomial, map_smul, orderedLiftPoly_monomial,
    Algebra.smul_def]
  exact U.smul_mem _ (orderedProd_mem hU hpm hp)

variable [UniformSpace A] [IsLinearTopology A A]

private theorem exists_nat_forall_orderedLiftPoly_mem {x : ι × ℤ → A}
    (hx : Tendsto x (comap Prod.snd atBot) (𝓝 0)) {V : Set A} (hV : V ∈ 𝓝 0) :
    ∃ N : ℕ, ∀ f, proj N (ofMvPolynomial ι k f) = 0 → orderedLiftPoly x f ∈ V := by
  obtain ⟨U, hU, hUV⟩ := (IsLinearTopology.hasBasis_submodule A).mem_iff.1 hV
  obtain ⟨N, -, hN⟩ := (atBot_basis_Iio_neg_natCast.comap _).tendsto_left_iff.1 hx U hU
  exact ⟨N, fun f hf ↦ hUV (orderedLiftPoly_mem (fun p hp ↦ hN (by simpa using hp)) hf)⟩

variable [IsUniformAddGroup A] [CompleteSpace A] [T2Space A]

/-- **The ordered substitution.** Let `A` be a complete Hausdorff algebra whose topology is defined
by left ideals, and `x (i,j)` elements of `A` which tend to zero as `j → -∞`, uniformly in `i`. This
is the continuous linear map from the coordinate algebra to `A` which sends every monomial in the
coordinates `q_(i,j)` to the product of the `x (i,j)` in the order of decreasing `j` from left to
right, and of increasing `i` where `j` is constant. -/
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

/-- **The ordered substitution and the stages.** If the elements `x (i,j)` with `j < -N` lie in a
closed left ideal, then the ordered substitution sends the functions which vanish in the stage `N`
to this left ideal. -/
theorem orderedLift_mem {U : Submodule A A} (hUc : IsClosed (U : Set A)) {N : ℕ}
    (hU : ∀ p : ι × ℤ, p.2 < -(N : ℤ) → x p ∈ U) {f : LaurentCoordinateAlgebra ι k}
    (hf : proj N f = 0) : orderedLift x hx f ∈ U := by
  -- the kernel of `proj N` is open, so the claim is a closed condition on `f`
  have hker : IsOpen {f : LaurentCoordinateAlgebra ι k | proj N f = 0} :=
    (proj (ι := ι) (k := k) N : LaurentCoordinateAlgebra ι k →+ Stage ι k N).ker.isOpen_of_mem_nhds
      (hasBasis_nhds_zero.mem_of_mem trivial)
  refine denseRange_ofMvPolynomial.induction_on (p := fun f ↦ proj N f = 0 → orderedLift x hx f ∈ U)
    f (isClosed_imp hker (hUc.preimage (orderedLift x hx).continuous)) (fun g hg ↦ ?_) hf
  have := IsLinearTopology.continuousConstSMul_of_isScalarTower k A A
  rw [orderedLift, extendLinear_ofMvPolynomial]
  exact orderedLiftPoly_mem hU hg

/-- The ordered substitution takes its values in every closed subalgebra which contains the
elements `x (i,j)`. -/
theorem orderedLift_mem_subalgebra {S : Subalgebra k A} (hS : IsClosed (S : Set A))
    (hxS : ∀ p, x p ∈ S) (f : LaurentCoordinateAlgebra ι k) : orderedLift x hx f ∈ S := by
  refine denseRange_ofMvPolynomial.induction_on (p := fun f ↦ orderedLift x hx f ∈ S) f
    (hS.preimage (orderedLift x hx).continuous) fun g ↦ ?_
  have hle : Submodule.span k (Set.range (orderedProd x)) ≤ Subalgebra.toSubmodule S := by
    rw [Submodule.span_le, Set.range_subset_iff]
    intro m
    rw [orderedProd_eq_prod_map_orderedFactors]
    exact S.list_prod_mem (by simpa using fun i j _ ↦ hxS (i, j))
  have := IsLinearTopology.continuousConstSMul_of_isScalarTower k A A
  rw [orderedLift, extendLinear_ofMvPolynomial]
  exact hle (((basisMonomials (ι × ℤ) k).constr_range k).le (LinearMap.mem_range_self _ g))

/-- **The ordered substitution lifts homomorphisms.** Let `π : A → B` be a continuous homomorphism
to a Hausdorff algebra, and `c` a continuous homomorphism from the coordinate algebra to `B`. If
`x (i,j)` lifts `c q_(i,j)`, then the ordered substitution lifts `c`. -/
theorem map_orderedLift {B : Type*} [Semiring B] [Algebra k B] [TopologicalSpace B] [T2Space B]
    (π : A →ₐ[k] B) (hπ : Continuous π) (c : LaurentCoordinateAlgebra ι k →ₐ[k] B)
    (hc : Continuous c) (hxc : ∀ p, π (x p) = c (coord p.1 p.2))
    (f : LaurentCoordinateAlgebra ι k) : π (orderedLift x hx f) = c f := by
  have h : π.toLinearMap ∘ₗ (orderedLift x hx).toLinearMap = c.toLinearMap := by
    refine linearMap_ext_of_continuous (hπ.comp (orderedLift x hx).continuous) hc fun m ↦ ?_
    -- both sides are the ordered product of the `c q_(i,j)`
    have h₁ : π (orderedProd x m) = orderedProd (fun p ↦ c (coord p.1 p.2)) m := by
      simpa only [hxc] using map_orderedProd π x m
    have h₂ : c (ofMvPolynomial ι k (monomial m 1)) =
        orderedProd (fun p ↦ c (coord p.1 p.2)) m := by
      simpa only [orderedProd_coord] using map_orderedProd c (fun p ↦ coord p.1 p.2) m
    simpa using h₁.trans h₂.symm
  exact LinearMap.congr_fun h f

/-- **Exact differentials and the ordered substitution.** Let the elements `x (i,j)` lie in a
subalgebra `S` of `A` which contains the values of their ordered substitution. Let `D` be a
continuous map on the continuous differentials, semilinear along `σ`, and let `E` be a continuous
linear map on `S` with `D (dq_(i,j)) = E (x (i,j))` which satisfies the Leibniz rule for products
`x (i,j) * v`, where `v` corresponds to an element of the coordinate algebra under a multiplicative
map `τ` with `τ (x (i,j)) = σ q_(i,j)`. Then `D (dz)` is the value of `E` at the ordered
substitution in `z`, for all `z`. -/
theorem map_d_eq_map_orderedLift {R M : Type*} [Semiring R] [AddCommMonoid M] [Module k M]
    [Module R M] [TopologicalSpace M] [T2Space M] {σ : LaurentCoordinateAlgebra ι k →+* R}
    (hσ : ∀ (r : k) (m : M), σ (algebraMap k _ r) • m = r • m)
    {D : CompletedDifferential ι k →ₛₗ[σ] M} (hD : Continuous D) {S : Subalgebra k A}
    {E : S →ₗ[k] M} (hE : Continuous E) (hE₁ : E 1 = 0) (τ : S →* R) {x : ι × ℤ → S}
    (hx : Tendsto (fun p ↦ (x p : A)) (comap Prod.snd atBot) (𝓝 0))
    (hτ : ∀ p, τ (x p) = σ (coord p.1 p.2)) (hDE : ∀ p, D (d ι k (coord p.1 p.2)) = E (x p))
    (hmul : ∀ p v f, τ v = σ f → E (x p * v) = σ (coord p.1 p.2) • E v + σ f • E (x p))
    (hS : ∀ z : LaurentCoordinateAlgebra ι k, orderedLift _ hx z ∈ S)
    (z : LaurentCoordinateAlgebra ι k) : D (d ι k z) = E ⟨orderedLift _ hx z, hS z⟩ := by
  -- both sides are continuous and linear over `k` in `z`
  let s : LaurentCoordinateAlgebra ι k →ₗ[k] S :=
    (orderedLift _ hx).toLinearMap.codRestrict (Subalgebra.toSubmodule S) hS
  let φ : LaurentCoordinateAlgebra ι k →ₗ[k] M :=
    { toFun := fun z ↦ D (d ι k z)
      map_add' := fun z₁ z₂ ↦ by rw [map_add, map_add]
      map_smul' := fun r z ↦ by
        rw [Derivation.map_smul, ← algebraMap_smul (LaurentCoordinateAlgebra ι k) r, map_smulₛₗ,
          hσ, RingHom.id_apply] }
  -- on products of coordinates the claim follows from the Leibniz rule
  have hprod (l : List (ι × ℤ)) :
      D (d ι k (l.map fun p ↦ coord p.1 p.2).prod) = E (l.map x).prod := by
    induction l with
    | nil => simp [hE₁]
    | cons p l ih =>
      have hl : τ (l.map x).prod = σ (l.map fun p ↦ coord p.1 p.2).prod := by
        simp only [map_list_prod, List.map_map, Function.comp_def, hτ]
      rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, Derivation.leibniz, map_add,
        map_smulₛₗ, map_smulₛₗ, ih, hDE, hmul p _ _ hl]
  refine LinearMap.congr_fun (linearMap_ext_of_continuous (φ := φ) (ψ := E ∘ₗ s)
    (hD.comp continuous_d) (hE.comp ((orderedLift _ hx).continuous.subtype_mk hS)) fun m ↦ ?_) z
  have hsm : s (ofMvPolynomial ι k (monomial m 1)) = ((orderedFactors m).map x).prod := by
    refine Subtype.ext ((orderedLift_monomial hx m).trans ?_)
    rw [← orderedProd_eq_prod_map_orderedFactors]
    exact (map_orderedProd S.val x m).symm
  rw [LinearMap.comp_apply, hsm, ← hprod, ← orderedProd_eq_prod_map_orderedFactors,
    orderedProd_coord]
  -- `φ` is defined as `z ↦ D (dz)`
  rfl

end TauCeti.LaurentCoordinateAlgebra
