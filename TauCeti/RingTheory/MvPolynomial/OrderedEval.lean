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
public import TauCeti.RingTheory.MvPolynomial.Rescale
public import Mathlib.Data.Finsupp.Weight
public import TauCeti.Algebra.MvPolynomial.AevalOfCommute
public import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# Ordered evaluation of polynomials in a noncommutative algebra

A polynomial in finitely many numbered variables has a canonical linear evaluation in any
algebra: evaluate each monomial with the variables in increasing order. This is useful for
writing polynomial relations in a free associative algebra, before imposing commutation of
its generators. It agrees with ordinary evaluation in commutative algebras, but is only a
linear map in general. At a pairwise commuting family it is multiplicative and compatible
with renaming the variables and passing to the opposite algebra. Rescaling the variables of
the polynomial amounts to scaling the evaluation points, without any commutation hypothesis.
Next to an element `ε`, ordered evaluation only depends on the points next to `ε`, provided the
points commute with `ε`.

Ordered evaluation of a weighted homogeneous polynomial at homogeneous elements of a graded
algebra is homogeneous of the weighted degree. The weight-bound lemmas apply to multiplicative
filtrations, including integer filtrations with negative generator degrees and idempotent summands.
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

/-- Ordered evaluation lands in every subalgebra containing the evaluation points. -/
theorem _root_.Subalgebra.orderedProdEval_mem (S : Subalgebra R B) {x : Fin m → B}
    (hx : ∀ i, x i ∈ S) (p : MvPolynomial (Fin m) R) : orderedProdEval x p ∈ S := by
  induction p using MvPolynomial.induction_on' with
  | monomial d r =>
    rw [orderedProdEval_monomial]
    exact S.smul_mem (S.list_prod_mem fun b hb => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hb
      exact S.pow_mem (hx i) _) r
  | add p q hp hq => rw [map_add]; exact S.add_mem hp hq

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

/-- An element commuting with every variable value commutes with each ordered evaluation. -/
theorem commute_orderedProdEval {x : Fin m → B} {c : B} (hc : ∀ t, Commute c (x t))
    (p : MvPolynomial (Fin m) R) : Commute c (orderedProdEval x p) := by
  induction p using MvPolynomial.induction_on' with
  | monomial d r =>
    rw [orderedProdEval_monomial]
    exact (Commute.list_prod_right _ _ fun b hb => by
      obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hb
      exact (hc t).pow_right _).smul_right r
  | add p q hp hq => simpa only [map_add] using hp.add_right hq

/-- Ordered evaluation at commuting points agrees with the algebra homomorphism evaluating
at those points. -/
theorem orderedProdEval_eq_aevalOfCommute (x : Fin m → B)
    (hx : ∀ i j, Commute (x i) (x j)) (p : MvPolynomial (Fin m) R) :
    orderedProdEval x p = aevalOfCommute x hx p := by
  simpa only [Function.comp_def, aevalOfCommute_X, orderedProdEval_eq_aeval,
    aeval_X_left_apply] using
    ((aevalOfCommute x hx).map_orderedProdEval (fun i => X i) p).symm

/-- At a pairwise commuting family, ordered evaluation is multiplicative. -/
theorem orderedProdEval_mul_of_pairwise_commute {x : Fin m → B}
    (hx : Pairwise fun i j => Commute (x i) (x j)) (p q : MvPolynomial (Fin m) R) :
    orderedProdEval x (p * q) = orderedProdEval x p * orderedProdEval x q := by
  have hc : ∀ i j, Commute (x i) (x j) := fun i j =>
    hx.range_pairwise.forall₂ (Set.mem_range_self i) (Set.mem_range_self j)
  rw [orderedProdEval_eq_aevalOfCommute x hc, orderedProdEval_eq_aevalOfCommute x hc,
    orderedProdEval_eq_aevalOfCommute x hc]
  exact map_mul (aevalOfCommute x hc) p q

/-- Ordered evaluations at two families of points agree next to `ε` if the points agree next
to `ε` and the points of the second family commute with `ε`. -/
theorem orderedProdEval_mul_eq_of_mul_eq {x x' : Fin m → B} {ε : B} (hx : ∀ t, x t * ε = x' t * ε)
    (hc : ∀ t, Commute (x' t) ε) (p : MvPolynomial (Fin m) R) :
    orderedProdEval x p * ε = orderedProdEval x' p * ε := by
  -- One factor at a time: `a * ε = a' * ε` and `b * ε = b' * ε`, with `b'` commuting with `ε`,
  -- give `a * b * ε = a * ε * b' = a' * ε * b' = a' * b' * ε`.
  have step {a a' b b' : B} (ha : a * ε = a' * ε) (hb : b * ε = b' * ε) (hb' : Commute b' ε) :
      a * b * ε = a' * b' * ε := by
    rw [mul_assoc, hb, hb'.eq, ← mul_assoc, ha, mul_assoc, ← hb'.eq, ← mul_assoc]
  -- Compare the ordered products of powers one factor at a time, by induction on their number.
  have key : ∀ {l : ℕ} (z z' : Fin l → B), (∀ t, z t * ε = z' t * ε) →
      (∀ t, Commute (z' t) ε) → ∀ d : Fin l → ℕ,
        (List.ofFn fun t => z t ^ d t).prod * ε = (List.ofFn fun t => z' t ^ d t).prod * ε := by
    intro l
    induction l with
    | zero => simp
    | succ l ih =>
      intro z z' hz hc d
      have hpow (a : ℕ) : z 0 ^ a * ε = z' 0 ^ a * ε := by
        induction a with
        | zero => simp
        | succ a iha => simpa only [pow_succ] using step iha (hz 0) (hc 0)
      have hcomm : Commute (List.ofFn fun t : Fin l => z' t.succ ^ d t.succ).prod ε :=
        Commute.list_prod_left _ _ fun w hw => by
          obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hw
          exact (hc t.succ).pow_left _
      simpa only [List.ofFn_succ, List.prod_cons] using
        step (hpow (d 0)) (ih _ _ (fun t => hz t.succ) (fun t => hc t.succ) _) hcomm
  induction p using MvPolynomial.induction_on' with
  | monomial d r =>
    simp only [orderedProdEval_monomial, smul_mul_assoc]
    rw [key x x' hx hc]
  | add p q hp hq => simp only [map_add, add_mul, hp, hq]

/-- Ordered evaluation in a filtered algebra respects bounds on monomial weights. The
variable values need not commute, and their weights may be negative. -/
theorem orderedProdEval_mem_of_weight_le {Γ : Type*} [AddCommMonoid Γ] [PartialOrder Γ]
    (F : Γ → Submodule R B) [SetLike.GradedMonoid F] (hF : Monotone F)
    {w : Fin m → Γ} {x : Fin m → B} (hx : ∀ i, x i ∈ F (w i))
    {p : MvPolynomial (Fin m) R} {D : Γ}
    (hp : ∀ d ∈ p.support, Finsupp.weight w d ≤ D) : orderedProdEval x p ∈ F D := by
  classical
  rw [p.as_sum, map_sum]
  refine sum_mem fun d hd => ?_
  rw [orderedProdEval_monomial]
  apply (F D).smul_mem
  apply hF (hp d hd)
  have hprod := SetLike.list_prod_ofFn_mem_graded (A := F) (fun i => d i • w i)
    (fun i => x i ^ d i) fun i => SetLike.pow_mem_graded _ (hx i)
  simpa only [List.sum_ofFn, Finsupp.weight_eq_sum] using hprod

/-- A polynomial in operators commuting with an idempotent obeys the weight bound on that
idempotent summand as soon as its variable values do. -/
theorem orderedProdEval_mul_mem_of_weight_le {Γ : Type*} [AddCommMonoid Γ] [PartialOrder Γ]
    (F : Γ → Submodule R B) [SetLike.GradedMonoid F] (hF : Monotone F)
    {w : Fin m → Γ} {x : Fin m → B} {ε : B} (hε : IsIdempotentElem ε)
    (hεF : ε ∈ F 0) (hc : ∀ i, Commute (x i) ε) (hx : ∀ i, x i * ε ∈ F (w i))
    {p : MvPolynomial (Fin m) R} {D : Γ}
    (hp : ∀ d ∈ p.support, Finsupp.weight w d ≤ D) : orderedProdEval x p * ε ∈ F D := by
  rw [orderedProdEval_mul_eq_of_mul_eq (x' := fun i => x i * ε)
    (fun i => by simp only [mul_assoc, hε.eq])
    (fun i => (hc i).mul_left (Commute.refl ε))]
  simpa only [add_zero] using SetLike.mul_mem_graded
    (orderedProdEval_mem_of_weight_le F hF hx hp) hεF

/-- Ordered evaluation of a rescaled polynomial is ordered evaluation at the scaled points
`a i • x i`. Unlike `MvPolynomial.aeval_rescale`, the points need not commute. -/
theorem orderedProdEval_rescale (a : Fin m → R) (x : Fin m → B) (p : MvPolynomial (Fin m) R) :
    orderedProdEval x (rescale a p) = orderedProdEval (fun i => a i • x i) p := by
  -- Scalars pull out of an ordered product, by induction on the number of factors.
  have key : ∀ {l : ℕ} (c : Fin l → R) (f : Fin l → B),
      (List.ofFn fun i => c i • f i).prod = (∏ i, c i) • (List.ofFn f).prod := by
    intro l
    induction l with
    | zero => simp
    | succ l ih =>
      intro c f
      rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, Fin.prod_univ_succ,
        ih, smul_mul_smul_comm]
  induction p using MvPolynomial.induction_on' with
  | monomial d r =>
    simp only [rescale_monomial, orderedProdEval_monomial, smul_pow,
      key fun i => a i ^ d i, smul_smul,
      Finsupp.prod_fintype _ _ fun i => pow_zero (a i), mul_comm r]
  | add p q hp hq => simp only [map_add, hp, hq]

/-- Next to `ε`, ordered evaluation at points `x t` acting there as the scaled points
`c t • z t` is ordered evaluation of the rescaled polynomial at the points `z t`, provided
these commute with `ε`. -/
theorem orderedProdEval_mul_eq_rescale_of_mul_eq {x z : Fin m → B} {c : Fin m → R} {ε : B}
    (hx : ∀ t, x t * ε = c t • (z t * ε)) (hz : ∀ t, Commute (z t) ε)
    (p : MvPolynomial (Fin m) R) :
    orderedProdEval x p * ε = orderedProdEval z (rescale c p) * ε := by
  rw [orderedProdEval_rescale]
  exact orderedProdEval_mul_eq_of_mul_eq (fun t => by rw [hx, smul_mul_assoc])
    (fun t => (hz t).smul_left _) p

/-- For a pairwise commuting family, ordered evaluation of a renamed polynomial is ordered
evaluation at the reindexed family. -/
theorem orderedProdEval_rename_of_pairwise_commute {m' : ℕ} {x : Fin m' → B}
    (hx : Pairwise fun i j => Commute (x i) (x j)) (σ : Fin m → Fin m')
    (p : MvPolynomial (Fin m) R) :
    orderedProdEval x (rename σ p) = orderedProdEval (x ∘ σ) p := by
  have hc : ∀ i j, Commute (x i) (x j) := fun i j =>
    hx.range_pairwise.forall₂ (Set.mem_range_self i) (Set.mem_range_self j)
  rw [orderedProdEval_eq_aevalOfCommute x hc,
    orderedProdEval_eq_aevalOfCommute (x ∘ σ) (fun i j => hc _ _)]
  have he : (aevalOfCommute (R := R) x hc).comp (rename σ) =
      aevalOfCommute (x ∘ σ) (fun i j => hc _ _) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp
  exact DFunLike.congr_fun he p

/-- For a pairwise commuting family, ordered evaluation commutes with passing to the opposite
algebra. -/
theorem orderedProdEval_op_of_pairwise_commute {x : Fin m → B}
    (hx : Pairwise fun i j => Commute (x i) (x j)) (p : MvPolynomial (Fin m) R) :
    orderedProdEval (fun i => MulOpposite.op (x i)) p = MulOpposite.op (orderedProdEval x p) := by
  have hc : ∀ i j, Commute (x i) (x j) := fun i j =>
    hx.range_pairwise.forall₂ (Set.mem_range_self i) (Set.mem_range_self j)
  let f := aevalOfCommute (R := R) x hc
  have hf (a b) : Commute (f a) (f b) := by
    exact (Commute.all a b).map f
  have he : aevalOfCommute (fun i => MulOpposite.op (x i)) (fun i j => (hc i j).op) =
      f.toOpposite hf := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [f, AlgHom.toOpposite_apply]
  rw [orderedProdEval_eq_aevalOfCommute _ (fun i j => (hc i j).op), he,
    AlgHom.toOpposite_apply, orderedProdEval_eq_aevalOfCommute x hc]
  simp only [f, Function.comp_apply]

/-- Ordered evaluation of a weighted homogeneous polynomial at monomials in an additive
monoid algebra is the monomial with the evaluated coefficient and the total weight as exponent.
The coefficients need not commute. -/
theorem orderedProdEval_single_of_isWeightedHomogeneous {M : Type*} [AddCommMonoid M] {m : ℕ}
    {w : Fin m → M} (b : Fin m → B) {q : MvPolynomial (Fin m) R} {D : M}
    (hq : q.IsWeightedHomogeneous w D) :
    orderedProdEval (fun t ↦ AddMonoidAlgebra.single (w t) (b t)) q =
      AddMonoidAlgebra.single D (orderedProdEval b q) := by
  classical
  have hprod {l : ℕ} (g : Fin l → M) (c : Fin l → B) :
      (List.ofFn fun t ↦ AddMonoidAlgebra.single (g t) (c t)).prod =
        AddMonoidAlgebra.single (∑ t, g t) (List.ofFn c).prod := by
    have h := map_list_prod (AddMonoidAlgebra.singleHom (R := B) (M := M))
      (List.ofFn fun t ↦ (c t, Multiplicative.ofAdd (g t)))
    have hf := map_list_prod (MonoidHom.fst B (Multiplicative M))
      (List.ofFn fun t ↦ (c t, Multiplicative.ofAdd (g t)))
    have hs := map_list_prod (MonoidHom.snd B (Multiplicative M))
      (List.ofFn fun t ↦ (c t, Multiplicative.ofAdd (g t)))
    simp only [MonoidHom.coe_fst, MonoidHom.coe_snd, List.map_ofFn, Function.comp_def] at hf hs
    simp only [AddMonoidAlgebra.singleHom_apply, List.map_ofFn, Function.comp_def] at h
    rw [hf, hs] at h
    simpa [toAdd_list_sum, List.map_ofFn, Function.comp_def, Fin.sum_ofFn] using h.symm
  rw [q.as_sum, map_sum, map_sum]
  refine (Finset.sum_congr rfl fun d hd ↦ ?_).trans
    (map_sum (AddMonoidAlgebra.singleAddHom D) _ _).symm
  simp only [orderedProdEval_monomial, AddMonoidAlgebra.single_pow, hprod,
    AddMonoidAlgebra.smul_single, AddMonoidAlgebra.singleAddHom_apply]
  congr 1
  rw [← hq (mem_support_iff.mp hd), Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]

end TauCeti
