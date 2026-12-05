/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.GradedMonoid
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Ordered evaluation of polynomials in a noncommutative algebra

A polynomial in finitely many numbered variables has a canonical linear evaluation in any
algebra: evaluate each monomial with the variables in increasing order. This is useful for
writing polynomial relations in a free associative algebra, before imposing commutation of
its generators. It agrees with ordinary evaluation in commutative algebras, but is only a
linear map in general.

Ordered evaluation of a weighted homogeneous polynomial at homogeneous elements of a graded
algebra is homogeneous of the weighted degree. Next to an idempotent commuting with the
evaluation points, the points may be cut down by that idempotent, so the same conclusion holds
when only the cut-down points are homogeneous.
-/

public section

open MvPolynomial

namespace TauCeti

variable {R B C : Type*} [CommSemiring R] [Semiring B] [Algebra R B]
  [Semiring C] [Algebra R C] {m : ℕ}

/-- Linear evaluation with each monomial ordered by increasing variable index. -/
noncomputable def orderedProdEval (x : Fin m → B) : MvPolynomial (Fin m) R →ₗ[R] B :=
  (basisMonomials (Fin m) R).constr R fun d => (List.ofFn fun i => x i ^ d i).prod

/-- Ordered evaluation sends a monomial to its coefficient times the ordered product. -/
@[simp]
theorem orderedProdEval_monomial (x : Fin m → B) (d : Fin m →₀ ℕ) (r : R) :
    orderedProdEval x (monomial d r) = r • (List.ofFn fun i => x i ^ d i).prod := by
  have hm : monomial d r = r • monomial d (1 : R) := by
    simp only [smul_monomial, smul_eq_mul, mul_one]
  rw [hm, map_smul]
  exact congrArg (r • ·) ((basisMonomials (Fin m) R).constr_basis R _ d)

@[simp]
theorem orderedProdEval_C (x : Fin m → B) (r : R) :
    orderedProdEval x (MvPolynomial.C r) = algebraMap R B r := by
  rw [C_apply, orderedProdEval_monomial]
  simp [Algebra.smul_def]

@[simp]
theorem orderedProdEval_one (x : Fin m → B) :
    orderedProdEval x (1 : MvPolynomial (Fin m) R) = 1 := by
  simpa using orderedProdEval_C (R := R) x 1

/-- Ordered evaluation sends a pure variable power to the same power in the target. -/
@[simp]
theorem orderedProdEval_X_pow (x : Fin m → B) (i : Fin m) (a : ℕ) :
    orderedProdEval x (X i ^ a : MvPolynomial (Fin m) R) = x i ^ a := by
  rw [X_pow_eq_monomial, orderedProdEval_monomial, one_smul, List.ofFn_eq_map]
  rw [List.prod_map_eq_pow_single i _ (by
    intro j hj _
    simp [hj])]
  simp

@[simp]
theorem orderedProdEval_X (x : Fin m → B) (i : Fin m) :
    orderedProdEval x (X i : MvPolynomial (Fin m) R) = x i := by
  simpa using orderedProdEval_X_pow (R := R) x i 1

/-- Ordered evaluation is natural under algebra homomorphisms of the target. -/
theorem _root_.AlgHom.map_orderedProdEval (f : B →ₐ[R] C) (x : Fin m → B)
    (p : MvPolynomial (Fin m) R) :
    f (orderedProdEval x p) = orderedProdEval (f ∘ x) p := by
  have h : f.toLinearMap.comp (orderedProdEval x) = orderedProdEval (f ∘ x) := by
    apply (basisMonomials (Fin m) R).ext
    intro d
    simp [coe_basisMonomials, map_list_prod, List.map_ofFn, Function.comp_def]
  exact DFunLike.congr_fun h p

/-- Naturality on a two-variable vector literal. -/
theorem _root_.AlgHom.map_orderedProdEval_vec2 (f : B →ₐ[R] C) (a b : B)
    (p : MvPolynomial (Fin 2) R) :
    f (orderedProdEval ![a, b] p) = orderedProdEval ![f a, f b] p := by
  simpa only [Matrix.vecCons, Fin.comp_cons, Matrix.empty_eq] using f.map_orderedProdEval ![a, b] p

/-- Naturality on a three-variable vector literal. -/
theorem _root_.AlgHom.map_orderedProdEval_vec3 (f : B →ₐ[R] C) (a b c : B)
    (p : MvPolynomial (Fin 3) R) :
    f (orderedProdEval ![a, b, c] p) = orderedProdEval ![f a, f b, f c] p := by
  simpa only [Matrix.vecCons, Fin.comp_cons, Matrix.empty_eq] using
    f.map_orderedProdEval ![a, b, c] p

/-- Ordered evaluation is unchanged when the coefficients are first pushed to an intermediate
algebra over which the target is a scalar tower. -/
@[simp]
theorem orderedProdEval_map_algebraMap {S : Type*} [CommSemiring S] [Algebra R S] [Algebra S B]
    [IsScalarTower R S B] (x : Fin m → B) (p : MvPolynomial (Fin m) R) :
    orderedProdEval x (MvPolynomial.map (algebraMap R S) p) = orderedProdEval x p := by
  induction p using MvPolynomial.induction_on' with
  | monomial d r => simp [algebraMap_smul]
  | add p q hp hq => simp only [map_add, hp, hq]

/-- In a commutative algebra, ordered evaluation is ordinary polynomial evaluation. -/
theorem orderedProdEval_eq_aeval {D : Type*} [CommSemiring D] [Algebra R D]
    (x : Fin m → D) (p : MvPolynomial (Fin m) R) :
    orderedProdEval x p = aeval x p := by
  have h : orderedProdEval (R := R) x = (aeval x).toLinearMap := by
    apply (basisMonomials (Fin m) R).ext
    intro d
    simp [coe_basisMonomials, aeval_monomial, Fin.prod_ofFn, Finsupp.prod_fintype, Algebra.smul_def]
  exact DFunLike.congr_fun h p

/-- Ordered evaluation of a weighted homogeneous polynomial at homogeneous elements is
homogeneous of the weighted degree, transported along an additive map of degree monoids. -/
theorem orderedProdEval_mem_of_isWeightedHomogeneous {M Γ S : Type*} [AddCommMonoid M]
    [AddCommMonoid Γ] [SetLike S B] [AddSubmonoidClass S B] [SMulMemClass S R B]
    {𝒜 : Γ → S} [SetLike.GradedMonoid 𝒜] (σ : M →+ Γ) {w : Fin m → M} {x : Fin m → B}
    (hx : ∀ i, x i ∈ 𝒜 (σ (w i))) {p : MvPolynomial (Fin m) R} {D : M}
    (hp : p.IsWeightedHomogeneous w D) : orderedProdEval x p ∈ 𝒜 (σ D) := by
  classical
  rw [p.as_sum, map_sum]
  refine sum_mem fun d hd => ?_
  rw [orderedProdEval_monomial]
  refine SMulMemClass.smul_mem _ ?_
  have hprod := SetLike.list_prod_ofFn_mem_graded (A := 𝒜) (fun i => d i • σ (w i))
    (fun i => x i ^ d i) fun i => SetLike.pow_mem_graded _ (hx i)
  convert hprod using 2
  rw [List.sum_ofFn, ← hp (mem_support_iff.mp hd), Finsupp.weight_apply,
    Finsupp.sum_fintype _ _ (by simp), map_sum]
  exact Finset.sum_congr rfl fun i _ => map_nsmul σ _ _

/-- Next to an idempotent `ε` commuting with every evaluation point, ordered evaluation may use
the cut-down points `x i * ε` instead. -/
theorem orderedProdEval_mul_of_commute {ε : B} (hε : IsIdempotentElem ε) {x : Fin m → B}
    (hx : ∀ i, Commute (x i) ε) (p : MvPolynomial (Fin m) R) :
    orderedProdEval x p * ε = orderedProdEval (fun i => x i * ε) p * ε := by
  -- A product of factors commuting with `ε` may be cut by `ε` after every factor.
  have hcut (l : List B) (hl : ∀ c ∈ l, Commute c ε) :
      l.prod * ε = (l.map (· * ε)).prod * ε := by
    induction l with
    | nil => simp
    | cons c l ih =>
      have hZ : Commute (l.map (· * ε)).prod ε := Commute.list_prod_left _ _ fun z hz => by
        obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hz
        exact (hl c' (List.mem_cons_of_mem _ hc')).mul_left (Commute.refl ε)
      simp only [List.prod_cons, List.map_cons, mul_assoc]
      rw [ih fun c' hc' => hl c' (List.mem_cons_of_mem _ hc'), ← mul_assoc ε, ← hZ.eq,
        mul_assoc, hε.eq]
  have hpow (i : Fin m) (a : ℕ) : (x i * ε) ^ a * ε = x i ^ a * ε := by
    rw [(hx i).mul_pow, mul_assoc, ← pow_succ, hε.pow_succ_eq]
  induction p using MvPolynomial.induction_on' with
  | monomial d r =>
    simp only [orderedProdEval_monomial, smul_mul_assoc]
    congr 1
    rw [hcut _ (by simp only [List.mem_ofFn]; rintro _ ⟨i, rfl⟩; exact (hx i).pow_left _),
      hcut (List.ofFn fun i => (x i * ε) ^ d i) (by
        simp only [List.mem_ofFn]
        rintro _ ⟨i, rfl⟩
        exact ((hx i).mul_left (Commute.refl ε)).pow_left _)]
    simp only [List.map_ofFn, Function.comp_def, hpow]
  | add p q hp hq => simp only [map_add, add_mul, hp, hq]

end TauCeti
