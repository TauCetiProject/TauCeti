/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.PerfectPairing.GradedTrilinearProduct
public import TauCeti.RingTheory.NovikovSeries.Convolution
public import TauCeti.RingTheory.NovikovSeries.Grading

/-!
# The product of a Novikov series of trilinear forms

Let `p : M × P → R` be a perfect pairing over a commutative semiring `R`, let `H` be an additive
monoid with a period homomorphism `N : H →+ ℝ`, and let `Ω = ∑_A q^A Ω_A` be a Novikov series of
trilinear forms `Ω_A : V × W × P → R`: only finitely many `Ω_A` are nonzero below each period.
Each coefficient has its product `x ⋆_A y = LinearMap.trilinearProduct p Ω_A x y ∈ M`,
characterised by `p (x ⋆_A y) z = Ω_A x y z`. This file assembles them into a bilinear product of
Novikov series with coefficients in `V` and `W`,

`(a ⋆ b)_h = ∑_(A + u + u' = h) a_u ⋆_A b_(u')`,

a finite sum (`TauCeti.NovikovSeries.trilinearProduct`,
`TauCeti.NovikovSeries.coeff_trilinearProduct`).

This is the small quantum product of a closed symplectic manifold `X`. There `V = W = M = P` is
the rational cohomology `H^*(X; ℚ)` with its Poincaré pairing, `H = H₂(X; ℤ)` with the
symplectic area as period, the Novikov series with coefficients in `V` are the completed state
module `H^*(X; ℚ) ⊗̂ Λ_ω` (`TauCeti.NovikovSeries.module`), and `Ω_A` is the genus-zero three-point
Gromov–Witten form `⟨I_(0,3,A)(a, b, c)⟩` in the class `A`. That `Ω` is a Novikov series, with
finitely many classes of nonzero invariants below each energy, is the input that makes the
product well defined. No basis enters the definition, so the product does not depend on one.

* **The formula on constant series.** The product of two constant series `x, y ∈ V` is
  `∑_A q^A (x ⋆_A y)`, coefficient by coefficient
  (`TauCeti.NovikovSeries.coeff_trilinearProduct_single_zero_single_zero`). In a finite basis `e`
  of `P` with left dual basis `e^j` this is the defining formula
  `x ⋆ y = ∑_A q^A ∑_j Ω_A(x, y, e_j) e^j` of the quantum product
  (`TauCeti.NovikovSeries.coeff_trilinearProduct_single_zero_single_zero_eq_sum`).
* **The term `A = 0`.** If `Ω_A(x, y, z) = p(x ∪ y, z)` for a bilinear map `∪`, then the
  coefficient of `q^A` in `x ⋆ y` is `x ∪ y`
  (`TauCeti.NovikovSeries.coeff_trilinearProduct_single_zero_single_zero_eq`). At `A = 0` the
  three-point invariants of constant maps are the triple intersections `∫ x ⌣ y ⌣ z`, so the
  quantum product has the cup product as its term `A = 0`.
* **Degree zero.** Let `V`, `W`, `M`, `P` be graded by an additive group, `p` of degree `n` and
  each `Ω_A` of degree `n' + δ A` for an additive degree `δ` of the exponents. Then the product of
  series of degrees `i` and `j`, in the sense of `TauCeti.NovikovSeries.gradeByCoeff`, has the
  degree `m` with `i + j + n = m + n'`
  (`TauCeti.NovikovSeries.trilinearProduct_mem_gradeByCoeff`). For the Poincaré pairing of a
  closed manifold of dimension `2d`, with `n = n' = 2d`, the degree axiom `δ A = 2 c₁(A)` and
  `deg q^A = 2 c₁(A)`, this says `deg (a ⋆ b) = deg a + deg b`.
* **Bilinearity over the Novikov ring.** Over a commutative exponent monoid the product is
  bilinear for the action of `Λ = NovikovSeries R H N`
  (`TauCeti.NovikovSeries.trilinearProduct_smul_left`,
  `TauCeti.NovikovSeries.trilinearProduct_smul_right`), and bundles into the `Λ`-bilinear map
  `TauCeti.NovikovSeries.trilinearProductₗ`.
* **Commutativity.** If exchanging the factors of every product `⋆_A` costs a sign `ε` on the
  coefficients of two series, then so does exchanging the series
  (`TauCeti.NovikovSeries.trilinearProduct_apply_eq_smul`). For the Koszul sign of a correlator on
  a superspace this is graded commutativity, `a ⋆ b = (-1)^(i j) • b ⋆ a` for series whose
  coefficients have parities `i` and `j`
  (`TauCeti.NovikovSeries.trilinearProduct_apply_eq_neg_one_pow_smul`); the monomials `q^A` are
  even, so the parity of a series is that of its coefficients.
* **The unit.** If `u` satisfies the fundamental class axiom, `Ω_0(a, u, c) = p(a, c)` and
  `Ω_A(a, u, c) = 0` for `A ≠ 0`, then the constant series `u` is a right unit
  (`TauCeti.NovikovSeries.trilinearProduct_apply_eq_self_right`), and likewise on the left
  (`TauCeti.NovikovSeries.trilinearProduct_apply_eq_self_left`).

## Main definitions

* `TauCeti.NovikovSeries.trilinearProduct Ω p`: the product of Novikov series of a Novikov series
  of trilinear forms `Ω` through a perfect pairing `p`.
* `TauCeti.NovikovSeries.trilinearProductₗ Ω p`: the same product as a bilinear map over the
  Novikov ring.

## Main results

* `TauCeti.NovikovSeries.coeff_trilinearProduct`,
  `TauCeti.NovikovSeries.apply_coeff_trilinearProduct`: the coefficients of the product, and
  their pairings.
* `TauCeti.NovikovSeries.coeff_trilinearProduct_single_zero_single_zero`: on constant series the
  coefficient of `q^A` is the product of `Ω_A`.
* `TauCeti.NovikovSeries.trilinearProduct_mem_gradeByCoeff`: the product has degree zero for the
  degree axiom.
* `TauCeti.NovikovSeries.trilinearProduct_smul_left`,
  `TauCeti.NovikovSeries.trilinearProduct_smul_right`: bilinearity over the Novikov ring.
* `TauCeti.NovikovSeries.trilinearProduct_apply_eq_neg_one_pow_smul`: graded commutativity.
* `TauCeti.NovikovSeries.trilinearProduct_apply_eq_self_right`,
  `TauCeti.NovikovSeries.trilinearProduct_apply_eq_self_left`: the unit.

## References

* M. Kontsevich and Yu. Manin, *Gromov–Witten classes, quantum cohomology, and enumerative
  geometry*, Comm. Math. Phys. **164** (1994), 525–562, Theorem-Definition 4.5.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS, 2012,
  Section 11.1, on the small quantum product over the Novikov ring.
-/

public section

noncomputable section

open Finset

namespace TauCeti

namespace NovikovSeries

variable {R H M P V W : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid P]
  [Module R P] [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]

section AddZeroClass

variable [AddZeroClass H] {N : H →+ ℝ} (Ω : NovikovSeries (V →ₗ[R] W →ₗ[R] P →ₗ[R] R) H N)
  (p : M →ₗ[R] P →ₗ[R] R) [p.IsPerfPair]

/-- **The product of a Novikov series of trilinear forms.** For a Novikov series `Ω = ∑_A q^A Ω_A`
of trilinear forms and a perfect pairing `p`, the bilinear map of Novikov series with
`(a ⋆ b)_h = ∑_(A + u + u' = h) LinearMap.trilinearProduct p Ω_A a_u b_(u')`
(`TauCeti.NovikovSeries.coeff_trilinearProduct`): the series `Ω` of products is convolved with
`a` and then with `b`. For the three-point Gromov–Witten forms and the Poincaré pairing it is the
small quantum product. -/
def trilinearProduct : NovikovSeries V H N →ₗ[R] NovikovSeries W H N →ₗ[R] NovikovSeries M H N :=
  convolutionₗ (LinearMap.id : (W →ₗ[R] M) →ₗ[R] W →ₗ[R] M) ∘ₗ
    convolutionₗ (LinearMap.id : (V →ₗ[R] W →ₗ[R] M) →ₗ[R] V →ₗ[R] W →ₗ[R] M)
      (mapLinearEquiv p.trilinearProduct Ω)

/-- The product as an iterated convolution. -/
theorem trilinearProduct_apply (a : NovikovSeries V H N) (b : NovikovSeries W H N) :
    Ω.trilinearProduct p a b =
      convolutionₗ (LinearMap.id : (W →ₗ[R] M) →ₗ[R] W →ₗ[R] M)
        (convolutionₗ (LinearMap.id : (V →ₗ[R] W →ₗ[R] M) →ₗ[R] V →ₗ[R] W →ₗ[R] M)
          (mapLinearEquiv p.trilinearProduct Ω) a) b :=
  (rfl)

/-- **A constant series on the right.** The coefficient of `a ⋆ y` at `h`, for a constant series
`y`, is the sum of `a_u ⋆_A y` over the pairs of support exponents of `Ω` and `a` with
`A + u = h`. -/
theorem coeff_trilinearProduct_single_zero_right (a : NovikovSeries V H N) (y : W) (h : H) :
    (Ω.trilinearProduct p a (single 0 y)).coeff h =
      ∑ q ∈ (finite_setOf_add_eq Ω a h).toFinset,
        p.trilinearProduct (Ω.coeff q.1) (a.coeff q.2) y := by
  rw [trilinearProduct_apply, convolutionₗ_apply, coeff_convolution_single_zero_right,
    coeff_convolutionₗ_eq_sum _ (s := (finite_setOf_add_eq Ω a h).toFinset)
      (fun q hq => ((Set.Finite.mem_toFinset _).1 hq).1) fun A u hAu hA hu =>
        (Set.Finite.mem_toFinset _).2 ⟨hAu, fun hΩ => hA (by
          rw [coeff_mapLinearEquiv, hΩ, map_zero]), hu⟩]
  simp

/-- **A constant series on the left.** The coefficient of `x ⋆ b` at `h`, for a constant series
`x`, is the sum of `x ⋆_A b_u` over the pairs of support exponents of `Ω` and `b` with
`A + u = h`. -/
theorem coeff_trilinearProduct_single_zero_left (x : V) (b : NovikovSeries W H N) (h : H) :
    (Ω.trilinearProduct p (single 0 x) b).coeff h =
      ∑ q ∈ (finite_setOf_add_eq Ω b h).toFinset,
        p.trilinearProduct (Ω.coeff q.1) x (b.coeff q.2) := by
  -- the inner convolution evaluates each product of `Ω` at `x`
  have hx (A : H) : (convolutionₗ (LinearMap.id : (V →ₗ[R] W →ₗ[R] M) →ₗ[R] V →ₗ[R] W →ₗ[R] M)
      (mapLinearEquiv p.trilinearProduct Ω) (single 0 x)).coeff A =
        p.trilinearProduct (Ω.coeff A) x := by
    rw [convolutionₗ_apply, coeff_convolution_single_zero_right]
    simp
  rw [trilinearProduct_apply,
    coeff_convolutionₗ_eq_sum _ (s := (finite_setOf_add_eq Ω b h).toFinset)
      (fun q hq => ((Set.Finite.mem_toFinset _).1 hq).1) fun A u hAu hA hu =>
      (Set.Finite.mem_toFinset _).2 ⟨hAu, fun hΩ => hA (by
        rw [hx, hΩ, map_zero, LinearMap.zero_apply]), hu⟩]
  simp [hx]

/-- **The product of constant series.** The coefficient of `q^A` in the product of the constant
series `x` and `y` is `x ⋆_A y`, the product of the coefficient `Ω_A`: the product of constant
series is `∑_A q^A (x ⋆_A y)`. -/
@[simp]
theorem coeff_trilinearProduct_single_zero_single_zero (x : V) (y : W) (A : H) :
    (Ω.trilinearProduct p (single 0 x) (single 0 y)).coeff A =
      p.trilinearProduct (Ω.coeff A) x y := by
  rw [trilinearProduct_apply, convolutionₗ_apply, coeff_convolution_single_zero_right,
    convolutionₗ_apply, coeff_convolution_single_zero_right]
  simp

/-- **The term of a class through a bilinear map.** If `Ω_A(x, y, z) = p(x ∪ y, z)` for a bilinear
map `∪`, then the coefficient of `q^A` in the product of constant series `x` and `y` is `x ∪ y`.
At `A = 0`, where the three-point invariants of constant maps are the triple intersections
`∫ x ⌣ y ⌣ z = p(x ⌣ y, z)`, this makes the cup product the term `A = 0` of the quantum
product. -/
theorem coeff_trilinearProduct_single_zero_single_zero_eq {μ : V →ₗ[R] W →ₗ[R] M} {A : H}
    (hμ : ∀ x y z, Ω.coeff A x y z = p (μ x y) z) (x : V) (y : W) :
    (Ω.trilinearProduct p (single 0 x) (single 0 y)).coeff A = μ x y := by
  rw [coeff_trilinearProduct_single_zero_single_zero, eq_comm, p.eq_trilinearProduct_apply_iff]
  exact fun z => (hμ x y z).symm

/-- **The product of constant series in a basis.** For a finite basis `e` of `P` with left dual
basis `e^j`, the coefficient of `q^A` in the product of the constant series `x` and `y` is
`∑_j Ω_A(x, y, e_j) e^j`: the product is `∑_A q^A ∑_j Ω_A(x, y, e_j) e^j`. -/
theorem coeff_trilinearProduct_single_zero_single_zero_eq_sum {ι : Type*} [DecidableEq ι]
    [Fintype ι] (e : Module.Basis ι R P) (x : V) (y : W) (A : H) :
    (Ω.trilinearProduct p (single 0 x) (single 0 y)).coeff A =
      ∑ j, Ω.coeff A x y (e j) • p.leftDualBasis e j := by
  rw [coeff_trilinearProduct_single_zero_single_zero, p.trilinearProduct_apply_eq_sum e]

end AddZeroClass

section AddMonoid

variable [AddMonoid H] {N : H →+ ℝ} (Ω : NovikovSeries (V →ₗ[R] W →ₗ[R] P →ₗ[R] R) H N)
  (p : M →ₗ[R] P →ₗ[R] R) [p.IsPerfPair]

/-- **The coefficients of the product.** The coefficient of `a ⋆ b` at `h` is the sum of
`a_u ⋆_A b_(u')` over the finitely many triples `(A, u, u')` of support exponents of `Ω`, `a` and
`b` with `A + u + u' = h`. -/
theorem coeff_trilinearProduct (a : NovikovSeries V H N) (b : NovikovSeries W H N) (h : H) :
    (Ω.trilinearProduct p a b).coeff h =
      ∑ t ∈ (finite_setOf_add_add_eq Ω a b h).toFinset,
        p.trilinearProduct (Ω.coeff t.1) (a.coeff t.2.1) (b.coeff t.2.2) := by
  have hT : (finite_setOf_add_add_eq (mapLinearEquiv p.trilinearProduct Ω) a b h).toFinset =
      (finite_setOf_add_add_eq Ω a b h).toFinset := by
    ext t
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, coeff_mapLinearEquiv, ne_eq,
      LinearEquiv.map_eq_zero_iff]
  rw [trilinearProduct_apply, convolutionₗ_apply, convolutionₗ_apply,
    coeff_convolution_convolution_eq_sum, hT]
  simp

/-- **The coefficients of the product over any finite set of triples.** The coefficient of
`a ⋆ b` at `h` is the sum of `a_u ⋆_A b_(u')` over any finite set of triples `(A, u, u')` with
`A + u + u' = h` containing every such triple of support exponents. -/
theorem coeff_trilinearProduct_eq_sum {a : NovikovSeries V H N} {b : NovikovSeries W H N} {h : H}
    {s : Finset (H × H × H)} (hs : ∀ t ∈ s, t.1 + t.2.1 + t.2.2 = h)
    (hab : ∀ A u u', A + u + u' = h → Ω.coeff A ≠ 0 → a.coeff u ≠ 0 → b.coeff u' ≠ 0 →
      (A, u, u') ∈ s) :
    (Ω.trilinearProduct p a b).coeff h =
      ∑ t ∈ s, p.trilinearProduct (Ω.coeff t.1) (a.coeff t.2.1) (b.coeff t.2.2) := by
  rw [coeff_trilinearProduct]
  refine sum_subset (fun t ht => ?_) fun t hts ht => ?_
  · obtain ⟨htA, hΩ, ha, hb⟩ := (Set.Finite.mem_toFinset _).1 ht
    exact hab t.1 t.2.1 t.2.2 htA hΩ ha hb
  · -- a triple of `s` outside the support has a vanishing factor
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_and_or, not_and_or, not_and_or] at ht
    rcases ht with ht | ht | ht | ht
    · exact absurd (hs t hts) ht
    · rw [not_not.1 ht, map_zero, LinearMap.zero_apply, LinearMap.zero_apply]
    · rw [not_not.1 ht, map_zero, LinearMap.zero_apply]
    · rw [not_not.1 ht, map_zero]

/-- **The pairings of the coefficients of the product**: `p ((a ⋆ b)_h, c)` is the sum of
`Ω_A(a_u, b_(u'), c)` over the triples of support exponents with `A + u + u' = h`. -/
theorem apply_coeff_trilinearProduct (a : NovikovSeries V H N) (b : NovikovSeries W H N) (h : H)
    (c : P) :
    p ((Ω.trilinearProduct p a b).coeff h) c =
      ∑ t ∈ (finite_setOf_add_add_eq Ω a b h).toFinset,
        Ω.coeff t.1 (a.coeff t.2.1) (b.coeff t.2.2) c := by
  simp only [coeff_trilinearProduct, map_sum, LinearMap.sum_apply,
    LinearMap.apply_trilinearProduct]

/-- **The product has degree zero for the degree axiom.** Let `p` have degree `n` and each `Ω_A`
degree `n' + δ A`, for an additive degree `δ` of the exponents. Then the product of series of
degrees `i` and `j` has the degree `m` with `i + j + n = m + n'`. For the quantum product of a
closed symplectic manifold of dimension `2d`, with `n = n' = 2d` and `δ A = 2 c₁(A)`, this is
`deg (a ⋆ b) = deg a + deg b`. -/
theorem trilinearProduct_mem_gradeByCoeff {Γ : Type*} [AddCommGroup Γ] [DecidableEq Γ]
    {ℳ : Γ → Submodule R M} {ℬ : Γ → Submodule R P} [DirectSum.Decomposition ℳ]
    [DirectSum.Decomposition ℬ]
    {𝒱 : Γ → Submodule R V} {𝒲 : Γ → Submodule R W} (δ : H →+ Γ) {n n' : Γ}
    (hp : ∀ i k, ∀ a ∈ ℳ i, ∀ c ∈ ℬ k, i + k ≠ n → p a c = 0)
    (hΩ : ∀ A i j k, ∀ a ∈ 𝒱 i, ∀ b ∈ 𝒲 j, ∀ c ∈ ℬ k, i + j + k ≠ n' + δ A →
      Ω.coeff A a b c = 0)
    {i j m : Γ} (hm : i + j + n = m + n') {a : NovikovSeries V H N} {b : NovikovSeries W H N}
    (ha : a ∈ gradeByCoeff N 𝒱 δ i) (hb : b ∈ gradeByCoeff N 𝒲 δ j) :
    Ω.trilinearProduct p a b ∈ gradeByCoeff N ℳ δ m := by
  rw [mem_gradeByCoeff] at ha hb ⊢
  intro h
  rw [coeff_trilinearProduct]
  refine Submodule.sum_mem _ fun t ht => p.trilinearProduct_mem hp (hΩ t.1) ?_ (ha t.2.1)
    (hb t.2.2)
  rw [← ((Set.Finite.mem_toFinset _).1 ht).1, map_add, map_add, eq_sub_of_add_eq hm.symm]
  abel

end AddMonoid

section AddCommMonoid

variable [AddCommMonoid H] {N : H →+ ℝ} (Ω : NovikovSeries (V →ₗ[R] W →ₗ[R] P →ₗ[R] R) H N)
  (p : M →ₗ[R] P →ₗ[R] R) [p.IsPerfPair]

/-- **Novikov scalars in the first factor.** The product commutes with the action of the Novikov
ring on its first factor. -/
theorem trilinearProduct_smul_left (c : NovikovSeries R H N) (a : NovikovSeries V H N)
    (b : NovikovSeries W H N) :
    letI := module R V N
    letI := module R M N
    Ω.trilinearProduct p (c • a) b = c • Ω.trilinearProduct p a b := by
  rw [trilinearProduct_apply, trilinearProduct_apply, convolutionₗ_smul_right,
    convolutionₗ_smul_left]

/-- **Novikov scalars in the second factor.** The product commutes with the action of the Novikov
ring on its second factor. -/
theorem trilinearProduct_smul_right (c : NovikovSeries R H N) (a : NovikovSeries V H N)
    (b : NovikovSeries W H N) :
    letI := module R W N
    letI := module R M N
    Ω.trilinearProduct p a (c • b) = c • Ω.trilinearProduct p a b := by
  rw [trilinearProduct_apply, trilinearProduct_apply, convolutionₗ_smul_right]

/-- **The product as a bilinear map over the Novikov ring.** Over a commutative exponent monoid,
`TauCeti.NovikovSeries.trilinearProduct` is bilinear for the action of `Λ = NovikovSeries R H N`
on series with coefficients in a module (`TauCeti.NovikovSeries.module`). -/
def trilinearProductₗ :
    letI := module R V N
    letI := module R W N
    letI := module R M N
    NovikovSeries V H N →ₗ[NovikovSeries R H N] NovikovSeries W H N →ₗ[NovikovSeries R H N]
      NovikovSeries M H N :=
  letI := module R V N
  letI := module R W N
  letI := module R M N
  LinearMap.mk₂ _ (fun a b => Ω.trilinearProduct p a b)
    (fun a a' b => by rw [map_add, LinearMap.add_apply]) (Ω.trilinearProduct_smul_left p)
    (fun a b b' => map_add _ b b') (Ω.trilinearProduct_smul_right p)

/-- The bilinear map over the Novikov ring is the product of Novikov series. -/
@[simp]
theorem trilinearProductₗ_apply (a : NovikovSeries V H N) (b : NovikovSeries W H N) :
    letI := module R V N
    letI := module R W N
    letI := module R M N
    Ω.trilinearProductₗ p a b = Ω.trilinearProduct p a b :=
  (rfl)

end AddCommMonoid

section Commutativity

variable [AddCommMonoid H] {N : H →+ ℝ} (Ω : NovikovSeries (V →ₗ[R] V →ₗ[R] P →ₗ[R] R) H N)
  (p : M →ₗ[R] P →ₗ[R] R) [p.IsPerfPair]

/-- **Commutativity of the product.** If exchanging the factors of every product `⋆_A` at the
coefficients of `a` and `b` multiplies it by `ε`, then `a ⋆ b = ε • (b ⋆ a)`. -/
theorem trilinearProduct_apply_eq_smul {S : Type*} [Monoid S] [DistribMulAction S M]
    {a b : NovikovSeries V H N} {ε : S}
    (h : ∀ A u u', p.trilinearProduct (Ω.coeff A) (a.coeff u) (b.coeff u') =
      ε • p.trilinearProduct (Ω.coeff A) (b.coeff u') (a.coeff u)) :
    Ω.trilinearProduct p a b = ε • Ω.trilinearProduct p b a := by
  classical
  ext k
  set T := (finite_setOf_add_add_eq Ω b a k).toFinset
  have hT (t : H × H × H) : t ∈ T ↔ t.1 + t.2.1 + t.2.2 = k ∧ Ω.coeff t.1 ≠ 0 ∧
      b.coeff t.2.1 ≠ 0 ∧ a.coeff t.2.2 ≠ 0 :=
    Set.Finite.mem_toFinset _
  -- exchanging the last two exponents identifies the triples of `b ⋆ a` with those of `a ⋆ b`
  let σ : H × H × H → H × H × H := fun t => (t.1, t.2.2, t.2.1)
  have hσ : Function.Injective σ := fun t t' htt' => by
    simp only [σ, Prod.mk.injEq] at htt'
    exact Prod.ext htt'.1 (Prod.ext htt'.2.2 htt'.2.1)
  have hs : ∀ t ∈ T.image σ, t.1 + t.2.1 + t.2.2 = k := fun t ht => by
    obtain ⟨t', ht', rfl⟩ := mem_image.1 ht
    rw [← ((hT t').1 ht').1, add_right_comm]
  have hab : ∀ A u u', A + u + u' = k → Ω.coeff A ≠ 0 → a.coeff u ≠ 0 → b.coeff u' ≠ 0 →
      (A, u, u') ∈ T.image σ := fun A u u' hAu hA hu hu' =>
    mem_image.2 ⟨(A, u', u), (hT _).2 ⟨by rw [add_right_comm, hAu], hA, hu', hu⟩, rfl⟩
  rw [coeff_smul, coeff_trilinearProduct Ω p b a, smul_sum,
    coeff_trilinearProduct_eq_sum Ω p hs hab, sum_image hσ.injOn]
  exact sum_congr rfl fun t _ => h _ _ _

end Commutativity

section Super

variable [AddCommMonoid H] {N : H →+ ℝ} {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  (Ω : NovikovSeries (M →ₗ[R] M →ₗ[R] M →ₗ[R] R) H N) (p : M →ₗ[R] M →ₗ[R] R) [p.IsPerfPair]
  {𝒜 : ZMod 2 → Submodule R M} [DirectSum.Decomposition 𝒜]

/-- **Graded commutativity of the product.** If exchanging the first two arguments of every `Ω_A`
costs the Koszul sign on homogeneous elements, then `a ⋆ b = (-1)^(i j) • b ⋆ a` for series `a`
and `b` whose coefficients have parities `i` and `j`. -/
theorem trilinearProduct_apply_eq_neg_one_pow_smul
    (hswap : ∀ A i j k, ∀ a ∈ 𝒜 i, ∀ b ∈ 𝒜 j, ∀ c ∈ 𝒜 k,
      Ω.coeff A a b c = ((-1 : ℤˣ) ^ (i * j)) • Ω.coeff A b a c)
    {i j : ZMod 2} {a b : NovikovSeries M H N} (ha : ∀ u, a.coeff u ∈ 𝒜 i)
    (hb : ∀ u, b.coeff u ∈ 𝒜 j) :
    Ω.trilinearProduct p a b = ((-1 : ℤˣ) ^ (i * j)) • Ω.trilinearProduct p b a :=
  Ω.trilinearProduct_apply_eq_smul p fun A u u' =>
    p.trilinearProduct_apply_eq_neg_one_pow_smul (hswap A) (ha u) (hb u')

end Super

section Unit

variable [AddZeroClass H] {N : H →+ ℝ} (p : M →ₗ[R] P →ₗ[R] R) [p.IsPerfPair]

/-- **The right unit.** If `u` satisfies the fundamental class axiom in the second slot,
`Ω_0(a, u, c) = p(a, c)` and `Ω_A(a, u, c) = 0` for `A ≠ 0`, then the constant series `u` is a
right unit: `a ⋆ u = a`. -/
theorem trilinearProduct_apply_eq_self_right
    (Ω : NovikovSeries (M →ₗ[R] W →ₗ[R] P →ₗ[R] R) H N) {u : W}
    (hu₀ : ∀ a c, Ω.coeff 0 a u c = p a c) (hu : ∀ A ≠ 0, ∀ a c, Ω.coeff A a u c = 0)
    (a : NovikovSeries M H N) :
    Ω.trilinearProduct p a (single 0 u) = a := by
  ext h
  rw [coeff_trilinearProduct_single_zero_right, sum_finite_setOf_add_eq_eq_single Ω a h
    (fun q hq => ?_) fun h₀ => ?_, p.trilinearProduct_apply_eq_self_right _ hu₀]
  · -- the classes `A ≠ 0` do not contribute
    refine ((p.eq_trilinearProduct_apply_iff).2 fun c => ?_).symm
    rw [map_zero, LinearMap.zero_apply, hu q.1 hq]
  · rcases h₀ with h₀ | h₀ <;> simp [h₀]

/-- **The left unit.** If `u` satisfies the fundamental class axiom in the first slot,
`Ω_0(u, b, c) = p(b, c)` and `Ω_A(u, b, c) = 0` for `A ≠ 0`, then the constant series `u` is a
left unit: `u ⋆ b = b`. -/
theorem trilinearProduct_apply_eq_self_left
    (Ω : NovikovSeries (V →ₗ[R] M →ₗ[R] P →ₗ[R] R) H N) {u : V}
    (hu₀ : ∀ b c, Ω.coeff 0 u b c = p b c) (hu : ∀ A ≠ 0, ∀ b c, Ω.coeff A u b c = 0)
    (b : NovikovSeries M H N) :
    Ω.trilinearProduct p (single 0 u) b = b := by
  ext h
  rw [coeff_trilinearProduct_single_zero_left, sum_finite_setOf_add_eq_eq_single Ω b h
    (fun q hq => ?_) fun h₀ => ?_, p.trilinearProduct_apply_eq_self_left _ hu₀]
  · -- the classes `A ≠ 0` do not contribute
    refine ((p.eq_trilinearProduct_apply_iff).2 fun c => ?_).symm
    rw [map_zero, LinearMap.zero_apply, hu q.1 hq]
  · rcases h₀ with h₀ | h₀ <;> simp [h₀]

end Unit

end NovikovSeries

end TauCeti
