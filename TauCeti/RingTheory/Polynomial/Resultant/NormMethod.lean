/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import TauCeti.RingTheory.AdjoinRoot.Polynomial
public import TauCeti.RingTheory.Polynomial.Resultant.AdjoinRoot
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.Algebra.GCDMonoid.Multiset
import TauCeti.RingTheory.Norm.NonZeroDivisors
import TauCeti.RingTheory.Polynomial.Factors
import TauCeti.RingTheory.Polynomial.Roots

/-!
# Factoring over a simple algebraic extension: the norm method

Let `R` be a commutative ring, `P ∈ R[y]` monic and `α` the class of `y` in `AdjoinRoot P`. Every
`f ∈ (AdjoinRoot P)[x]` is `F(x, α)` for a unique `F ∈ R[x][y]` of degree less than `deg P` in `y`
(`Polynomial.normLift`). The norm of `f` is the
resultant `N(f) = Res_y(P, F) ∈ R[x]` (`Polynomial.adjoinRootNorm`). It is the algebra norm of `f`
for the free `R[x]`-algebra `R[x][y]/(P) ≅ (AdjoinRoot P)[x]`, hence multiplicative.

When `R = K` is a field and `P` is irreducible, `L = AdjoinRoot P` is a field, and the norm reduces
factorization in `L[x]` to factorization in `K[x]`, as in Trager's algorithm: if `N(f)` is
squarefree, the irreducible factors of `f` are the `gcd(f, G)` for the irreducible factors `G` of
`N(f)`. For separable `f` and `P` the norm becomes squarefree after all but finitely many
substitutions `x ↦ x - s α` with `s ∈ K`; over a finite field this does not provide such an `s`.

## Main definitions

* `Polynomial.normLift hP f`: the representative `F ∈ R[x][y]` of `f`, with outer variable `y`.
* `Polynomial.adjoinRootNorm hP f`: the norm `Res_y(P, F) ∈ R[x]`.
* `Polynomial.adjoinRootNormHom hP`: the norm as a monoid homomorphism.

## Main results

* `Polynomial.coeff_coeff_normLift`, `Polynomial.normLift_C`, `Polynomial.degree_normLift_lt`,
  `Polynomial.eval_map_normLift`, `Polynomial.eval_map_normLift_eq_map`: the coefficients of the
  lift, its degree, and its values at `α` and at any other root of `P`.
* `Polynomial.normLift_eq_of_degree_lt`, `AdjoinRoot.polynomialEquiv_eq_mk_normLift`: the lift is
  the unique representative of degree less than `deg P`, and it represents `f` in
  `R[x][y]/(P)`.
* `Polynomial.adjoinRootNorm_eq_norm`: the norm is an algebra norm over `R[x]`.
* `Polynomial.adjoinRootNorm_mul`, `Polynomial.adjoinRootNorm_one`,
  `Polynomial.adjoinRootNorm_zero`, `Polynomial.adjoinRootNorm_map`,
  `Polynomial.adjoinRootNorm_map_of`, `Polynomial.adjoinRootNorm_C`: `N(f g) = N(f) N(g)`,
  `N(1) = 1`, `N(0) = 0` when `deg P ≠ 0`, `N(g) = g ^ deg P` for `g ∈ R[x]`, and on constants `N`
  is the norm of `AdjoinRoot P` over `R`; `Polynomial.adjoinRootNorm_pow`,
  `Polynomial.adjoinRootNorm_multisetProd` and `Polynomial.adjoinRootNorm_prod` follow from the
  bundled `Polynomial.adjoinRootNormHom`.
* `Polynomial.map_adjoinRootNorm_eq_prod`: the norm is the product of the conjugates of `f`.
* `Polynomial.dvd_map_adjoinRootNorm`, `Polynomial.isUnit_adjoinRootNorm_iff`,
  `Polynomial.adjoinRootNorm_dvd_adjoinRootNorm`: `f` divides its norm, is a unit exactly when its
  norm is, and the norm preserves divisibility.
* `Polynomial.exists_associated_adjoinRootNorm_pow_of_dvd_map`,
  `Polynomial.dvd_adjoinRootNorm_of_dvd_map`, `Polynomial.dvd_adjoinRootNorm_iff_dvd_map`: the norm
  of a nonunit divisor `f` of a prime `G ∈ R[x]` is associated to a positive power of `G`, and for
  irreducible `P`, `f` and `G` over a field, `G ∣ N(f)` exactly when `f ∣ G`.
* `Polynomial.exists_irreducible_associated_adjoinRootNorm_pow`: the norm of an irreducible
  polynomial is associated to a power of an irreducible polynomial.
* `Polynomial.finite_setOf_not_separable_adjoinRootNorm_comp`,
  `Polynomial.finite_setOf_not_squarefree_adjoinRootNorm_comp`: for separable `P` and `f`, the norm
  of `f(x - s α)` is separable, and so squarefree, for all but finitely many `s`.
* `Polynomial.associated_prod_gcd_of_squarefree_adjoinRootNorm`,
  `Polynomial.irreducible_gcd_of_dvd_of_squarefree_adjoinRootNorm`,
  `Polynomial.irreducible_gcd_of_squarefree_adjoinRootNorm`: if `N(f)` is squarefree, `f` is
  associated to the product of the `gcd(f, G)` over the monic irreducible factors `G` of `N(f)`,
  and each of these gcds is irreducible.

## References

* F. Winkler, *Polynomial Algorithms in Computer Algebra*, Springer, 1996, §5.4, pp. 141–142:
  Theorems 5.4.1 and 5.4.2, Lemma 5.4.3 and Theorem 5.4.5.
* M. Pohst and H. Zassenhaus, *Algorithmic Algebraic Number Theory*, Cambridge University Press,
  1989, Definition (4.6) and Lemmas (4.8) and (4.9), p. 346.

Adapted from B. Braams, `lean-POLY`, `POLY/FactorizationAlgorithms/NormMethod.lean`
(<https://github.com/bjbraams/lean-POLY>). There the base is a field and the shift theorem is
for characteristic zero.
-/

public section

open UniqueFactorizationMonoid

namespace Polynomial

section CommRing

variable {R : Type*} [CommRing R] {P : R[X]}

/-- The representative `F ∈ R[x][y]` of `f ∈ (R[y]/(P))[x]`, for `P` monic: every coefficient of
`f` is replaced by its representative of degree less than `deg P`. The outer variable of `R[x][y]`
is `y`, so that `f = F(x, α)` with `α` the class of `y`. -/
noncomputable def normLift (hP : P.Monic) (f : (AdjoinRoot P)[X]) : R[X][X] :=
  ∑ j ∈ f.support, (AdjoinRoot.modByMonicHom hP (f.coeff j)).map C * C (X ^ j)

/-- The defining formula of `Polynomial.normLift`. -/
theorem normLift_def (hP : P.Monic) (f : (AdjoinRoot P)[X]) :
    normLift hP f =
      ∑ j ∈ f.support, (AdjoinRoot.modByMonicHom hP (f.coeff j)).map C * C (X ^ j) :=
  (rfl)

/-- The coefficient of `x ^ j y ^ i` in the lift of `f` is the `i`-th coefficient of the
representative of the `j`-th coefficient of `f`. -/
@[simp]
theorem coeff_coeff_normLift (hP : P.Monic) (f : (AdjoinRoot P)[X]) (i j : ℕ) :
    ((normLift hP f).coeff i).coeff j = (AdjoinRoot.modByMonicHom hP (f.coeff j)).coeff i := by
  simp only [normLift_def, finsetSum_coeff, coeff_mul_C, coeff_map, coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, map_zero, coeff_zero]

/-- The lift of zero is zero. -/
@[simp]
theorem normLift_zero (hP : P.Monic) : normLift hP 0 = 0 := by
  ext i j
  simp

/-- The lift preserves addition. -/
@[simp]
theorem normLift_add (hP : P.Monic) (f g : (AdjoinRoot P)[X]) :
    normLift hP (f + g) = normLift hP f + normLift hP g := by
  ext i j
  simp

/-- The lift preserves subtraction. -/
@[simp]
theorem normLift_sub (hP : P.Monic) (f g : (AdjoinRoot P)[X]) :
    normLift hP (f - g) = normLift hP f - normLift hP g := by
  ext i j
  simp

/-- The lift preserves negation. -/
@[simp]
theorem normLift_neg (hP : P.Monic) (f : (AdjoinRoot P)[X]) :
    normLift hP (-f) = -normLift hP f := by
  ext i j
  simp

/-- The lift of a constant is the representative of that constant. -/
@[simp]
theorem normLift_C (hP : P.Monic) (a : AdjoinRoot P) :
    normLift hP (C a) = (AdjoinRoot.modByMonicHom hP a).map C := by
  ext i j
  rw [coeff_coeff_normLift, coeff_map, coeff_C, coeff_C]
  split_ifs <;> simp

/-- The lift has degree less than `deg P` in `y`. -/
theorem degree_normLift_lt [Nontrivial R] (hP : P.Monic) (f : (AdjoinRoot P)[X]) :
    (normLift hP f).degree < P.degree := by
  rw [degree_eq_natDegree hP.ne_zero, degree_lt_iff_coeff_zero]
  intro i hi
  ext j
  obtain ⟨p, hp⟩ := AdjoinRoot.mk_surjective (f.coeff j)
  rw [coeff_coeff_normLift, ← hp, AdjoinRoot.modByMonicHom_mk, coeff_zero]
  exact coeff_eq_zero_of_degree_lt ((degree_modByMonic_lt p hP).trans_le
    (degree_le_of_natDegree_le hi))

/-- Evaluating `y` at a root `β` of `P` in the lift of `f` gives the image of `f` under the ring
homomorphism `AdjoinRoot P → S` that sends the class of `y` to `β`. -/
theorem eval_map_normLift_eq_map (hP : P.Monic) (f : (AdjoinRoot P)[X]) {S : Type*} [CommRing S]
    (φ : R →+* S) {β : S} (hβ : P.eval₂ φ β = 0) :
    ((normLift hP f).map (mapRingHom φ)).eval (C β) = f.map (AdjoinRoot.lift φ β hβ) := by
  have key (a : AdjoinRoot P) :
      (((AdjoinRoot.modByMonicHom hP a).map C).map (mapRingHom φ)).eval (C β) =
        C (AdjoinRoot.lift φ β hβ a) := by
    rw [Polynomial.map_map, eval_map, mapRingHom_comp_C, ← hom_eval₂,
      ← AdjoinRoot.lift_mk (f := P) hβ, AdjoinRoot.mk_leftInverse hP a]
  conv_rhs => rw [f.as_sum_support_C_mul_X_pow]
  simp only [normLift_def, Polynomial.map_sum, eval_finsetSum, Polynomial.map_mul, eval_mul, key,
    Polynomial.map_C, eval_C, coe_mapRingHom, Polynomial.map_pow, map_X]

/-- Evaluating `y` at the class `α` of `y` in the lift of `f` returns `f`. -/
@[simp]
theorem eval_map_normLift (hP : P.Monic) (f : (AdjoinRoot P)[X]) :
    ((normLift hP f).map (mapRingHom (AdjoinRoot.of P))).eval (C (AdjoinRoot.root P)) = f := by
  rw [eval_map_normLift_eq_map hP f _ (AdjoinRoot.eval₂_root P)]
  convert Polynomial.map_id
  ext <;> simp

/-- The isomorphism `(AdjoinRoot P)[X] ≃+* AdjoinRoot (P.map C)` sends `f` to the class of its
lift. -/
theorem _root_.AdjoinRoot.polynomialEquiv_eq_mk_normLift (hP : P.Monic) (f : (AdjoinRoot P)[X]) :
    AdjoinRoot.polynomialEquiv P f = AdjoinRoot.mk (P.map C) (normLift hP f) := by
  rw [← RingEquiv.eq_symm_apply, AdjoinRoot.polynomialEquiv_symm_mk, eval_map_normLift]

/-- **Uniqueness of the lift**: a representative `F ∈ R[x][y]` of `f` of degree less than `deg P`
in `y` is the lift of `f`. -/
theorem normLift_eq_of_degree_lt (hP : P.Monic) {f : (AdjoinRoot P)[X]} {F : R[X][X]}
    (hF : F.degree < P.degree)
    (h : (F.map (mapRingHom (AdjoinRoot.of P))).eval (C (AdjoinRoot.root P)) = f) :
    normLift hP f = F := by
  nontriviality R
  have hdeg : (P.map C).degree = P.degree := degree_map_eq_of_injective C_injective P
  have hmk : AdjoinRoot.mk (P.map C) (normLift hP f) = AdjoinRoot.mk (P.map C) F := by
    rw [← AdjoinRoot.polynomialEquiv_eq_mk_normLift, ← h, ← AdjoinRoot.polynomialEquiv_symm_mk,
      RingEquiv.apply_symm_apply]
  have hlt : (normLift hP f - F).degree < (P.map C).degree := by
    rw [hdeg]
    exact (degree_sub_le _ _).trans_lt (max_lt (degree_normLift_lt hP f) hF)
  rw [← sub_eq_zero, ← (modByMonic_eq_self_iff (hP.map C)).2 hlt]
  exact (modByMonic_eq_zero_iff_dvd (hP.map C)).2 (AdjoinRoot.mk_eq_mk.1 hmk)

/-- A polynomial over the base ring lifts to a constant in `y` when `P` is nonconstant. -/
@[simp]
theorem normLift_map_of (hP : P.Monic) (h : P.natDegree ≠ 0) (g : R[X]) :
    normLift hP (g.map (AdjoinRoot.of P)) = C g := by
  apply normLift_eq_of_degree_lt hP
  · exact degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero h))
  · simp

/-- The variable `x` lifts to itself when `P` is nonconstant. -/
@[simp]
theorem normLift_X (hP : P.Monic) (h : P.natDegree ≠ 0) : normLift hP X = C X := by
  simpa using normLift_map_of hP h X

/-- The norm `N(f) = Res_y(P, F) ∈ R[x]` of `f ∈ (R[y]/(P))[x]`, for `P` monic, where
`F = normLift hP f` represents `f`. -/
noncomputable def adjoinRootNorm (hP : P.Monic) (f : (AdjoinRoot P)[X]) : R[X] :=
  resultant (P.map C) (normLift hP f)

/-- The defining formula of `Polynomial.adjoinRootNorm`. -/
theorem adjoinRootNorm_def (hP : P.Monic) (f : (AdjoinRoot P)[X]) :
    adjoinRootNorm hP f = resultant (P.map C) (normLift hP f) :=
  (rfl)

/-- The norm of `f` is the algebra norm over `R[x]` of the element of `R[x][y]/(P)` that
corresponds to `f`. -/
theorem adjoinRootNorm_eq_norm (hP : P.Monic) (f : (AdjoinRoot P)[X]) :
    adjoinRootNorm hP f = Algebra.norm R[X] (AdjoinRoot.polynomialEquiv P f) := by
  rw [AdjoinRoot.polynomialEquiv_eq_mk_normLift hP, AdjoinRoot.norm_mk_eq_resultant (hP.map C),
    adjoinRootNorm_def]

/-- The norm is multiplicative. -/
@[simp]
theorem adjoinRootNorm_mul (hP : P.Monic) (f g : (AdjoinRoot P)[X]) :
    adjoinRootNorm hP (f * g) = adjoinRootNorm hP f * adjoinRootNorm hP g := by
  simp only [adjoinRootNorm_eq_norm, map_mul]

/-- The norm of `1` is `1`. -/
@[simp]
theorem adjoinRootNorm_one (hP : P.Monic) : adjoinRootNorm hP 1 = 1 := by
  simp only [adjoinRootNorm_eq_norm, map_one]

/-- The norm as a monoid homomorphism `(AdjoinRoot P)[X] →* R[X]`. -/
noncomputable def adjoinRootNormHom (hP : P.Monic) : (AdjoinRoot P)[X] →* R[X] where
  toFun := adjoinRootNorm hP
  map_one' := adjoinRootNorm_one hP
  map_mul' := adjoinRootNorm_mul hP

/-- The bundled norm is the norm. -/
@[simp]
theorem coe_adjoinRootNormHom (hP : P.Monic) : ⇑(adjoinRootNormHom hP) = adjoinRootNorm hP :=
  (rfl)

/-- The norm of a power is the power of the norm. -/
@[simp]
theorem adjoinRootNorm_pow (hP : P.Monic) (f : (AdjoinRoot P)[X]) (n : ℕ) :
    adjoinRootNorm hP (f ^ n) = adjoinRootNorm hP f ^ n :=
  map_pow (adjoinRootNormHom hP) f n

/-- The norm of a multiset product is the product of the norms. -/
@[simp]
theorem adjoinRootNorm_multisetProd (hP : P.Monic) (s : Multiset (AdjoinRoot P)[X]) :
    adjoinRootNorm hP s.prod = (s.map (adjoinRootNorm hP)).prod :=
  map_multiset_prod (adjoinRootNormHom hP) s

/-- The norm of a finite product is the product of the norms. -/
@[simp]
theorem adjoinRootNorm_prod (hP : P.Monic) {ι : Type*} (s : Finset ι)
    (f : ι → (AdjoinRoot P)[X]) :
    adjoinRootNorm hP (∏ i ∈ s, f i) = ∏ i ∈ s, adjoinRootNorm hP (f i) :=
  map_prod (adjoinRootNormHom hP) f s

/-- The norm of a polynomial with coefficients in `R` is its power of exponent `deg P`. -/
theorem adjoinRootNorm_map (hP : P.Monic) (g : R[X]) :
    adjoinRootNorm hP (g.map (algebraMap R (AdjoinRoot P))) = g ^ P.natDegree := by
  nontriviality R
  rw [adjoinRootNorm_eq_norm, AdjoinRoot.algebraMap_eq, AdjoinRoot.polynomialEquiv_map_of,
    ← AdjoinRoot.algebraMap_eq,
    Algebra.norm_algebraMap_of_basis (AdjoinRoot.powerBasisAux' (hP.map C)), Fintype.card_fin,
    hP.natDegree_map]

/-- The norm of a polynomial with coefficients in `R`, written with `AdjoinRoot.of`, the simp-normal
form of `algebraMap R (AdjoinRoot P)`. -/
@[simp]
theorem adjoinRootNorm_map_of (hP : P.Monic) (g : R[X]) :
    adjoinRootNorm hP (g.map (AdjoinRoot.of P)) = g ^ P.natDegree :=
  adjoinRootNorm_map hP g

/-- The norm of the variable is its power of exponent `deg P`. -/
@[simp]
theorem adjoinRootNorm_X (hP : P.Monic) : adjoinRootNorm hP X = X ^ P.natDegree := by
  simpa using adjoinRootNorm_map_of hP X

/-- Negating the input changes the sign of the norm in odd degree. -/
@[simp]
theorem adjoinRootNorm_neg (hP : P.Monic) (f : (AdjoinRoot P)[X]) :
    adjoinRootNorm hP (-f) = (-1) ^ P.natDegree * adjoinRootNorm hP f := by
  have h : adjoinRootNorm hP (-1) = (-1) ^ P.natDegree := by
    simpa using adjoinRootNorm_map_of hP (-1)
  rw [← neg_one_mul f, adjoinRootNorm_mul, h]

/-- The norm of `0` is `0` when `P` is not constant. (For `P = 1` the norm of `0` is `1`.) -/
@[simp]
theorem adjoinRootNorm_zero (hP : P.Monic) (h : P.natDegree ≠ 0) : adjoinRootNorm hP 0 = 0 := by
  rw [← Polynomial.map_zero (algebraMap R (AdjoinRoot P)), adjoinRootNorm_map, zero_pow h]

/-- On constants the norm is the norm of `AdjoinRoot P` over `R`. -/
@[simp]
theorem adjoinRootNorm_C (hP : P.Monic) (a : AdjoinRoot P) :
    adjoinRootNorm hP (C a) = C (Algebra.norm R a) := by
  conv_rhs => rw [← AdjoinRoot.mk_leftInverse hP a, AdjoinRoot.norm_mk_eq_resultant hP]
  rw [adjoinRootNorm_def, normLift_C, resultant_map_map, natDegree_map_eq_of_injective C_injective,
    natDegree_map_eq_of_injective C_injective]

/-- The norm of `x - α` is the defining polynomial `P`. -/
@[simp]
theorem adjoinRootNorm_X_sub_C_root (hP : P.Monic) :
    adjoinRootNorm hP (X - C (AdjoinRoot.root P)) = P := by
  rw [adjoinRootNorm_eq_norm, map_sub, AdjoinRoot.polynomialEquiv_X,
    AdjoinRoot.polynomialEquiv_C, AdjoinRoot.map_root,
    AdjoinRoot.norm_algebraMap_sub_root (hP.map C), eval_map, eval₂_C_X]

/-- Over a domain extension the norm vanishes exactly on the zero polynomial. -/
@[simp]
theorem adjoinRootNorm_eq_zero_iff [IsDomain (AdjoinRoot P)] (hP : P.Monic)
    {f : (AdjoinRoot P)[X]} : adjoinRootNorm hP f = 0 ↔ f = 0 := by
  have hdeg := hP.degree_pos_of_not_isUnit fun hu ↦
    (hu.map (AdjoinRoot.mk P)).ne_zero AdjoinRoot.mk_self
  have := Function.Injective.isDomain (AdjoinRoot.of P)
    (AdjoinRoot.of.injective_of_monic_of_degree_pos hP hdeg)
  have := (hP.map C).free_adjoinRoot
  have := (hP.map C).finite_adjoinRoot
  have := (AdjoinRoot.polynomialEquiv P).symm.isDomain
  rw [adjoinRootNorm_eq_norm, Algebra.norm_eq_zero_iff, EmbeddingLike.map_eq_zero_iff]

/-- **`f` divides its norm**, for every monic `P`. -/
theorem dvd_map_adjoinRootNorm (hP : P.Monic) (f : (AdjoinRoot P)[X]) :
    f ∣ (adjoinRootNorm hP f).map (algebraMap R (AdjoinRoot P)) := by
  have := (hP.map C).free_adjoinRoot
  have := (hP.map C).finite_adjoinRoot
  rw [← map_dvd_iff (AdjoinRoot.polynomialEquiv P), AdjoinRoot.algebraMap_eq,
    AdjoinRoot.polynomialEquiv_map_of, ← AdjoinRoot.algebraMap_eq, adjoinRootNorm_eq_norm]
  exact Algebra.dvd_algebraMap_norm _

/-- A polynomial is a unit exactly when its norm is. -/
@[simp]
theorem isUnit_adjoinRootNorm_iff (hP : P.Monic) {f : (AdjoinRoot P)[X]} :
    IsUnit (adjoinRootNorm hP f) ↔ IsUnit f := by
  have := (hP.map C).free_adjoinRoot
  have := (hP.map C).finite_adjoinRoot
  rw [adjoinRootNorm_eq_norm, Algebra.isUnit_norm_iff, MulEquiv.isUnit_map]

/-- The norm preserves divisibility. -/
theorem adjoinRootNorm_dvd_adjoinRootNorm (hP : P.Monic) {f g : (AdjoinRoot P)[X]} (h : f ∣ g) :
    adjoinRootNorm hP f ∣ adjoinRootNorm hP g := by
  obtain ⟨c, rfl⟩ := h
  exact ⟨_, adjoinRootNorm_mul hP f c⟩

/-- **The norm as a product of conjugates**: if `P` splits in a domain `Ω`, that is, has `deg P`
roots there, counted with multiplicity, then the image of `N(f)` in `Ω[x]` is the product of the
lift of `f` evaluated at `y = β` over these roots `β`. -/
theorem map_adjoinRootNorm_eq_prod (hP : P.Monic) (f : (AdjoinRoot P)[X]) {Ω : Type*}
    [CommRing Ω] [IsDomain Ω] [Algebra R Ω] (hsplit : (P.aroots Ω).card = P.natDegree) :
    (adjoinRootNorm hP f).map (algebraMap R Ω) =
      ((P.aroots Ω).map fun β ↦
        ((normLift hP f).map (mapRingHom (algebraMap R Ω))).eval (C β)).prod := by
  have := (algebraMap R Ω).domain_nontrivial
  have hPΩ : (P.map (algebraMap R Ω)).Splits :=
    splits_iff_card_roots.2 (by rw [hP.natDegree_map, ← hsplit, aroots_def])
  have hm : ((P.map (algebraMap R Ω)).map C).Monic := (hP.map _).map C
  -- move the resultant into `Ω[x]`
  have hres : (adjoinRootNorm hP f).map (algebraMap R Ω) =
      resultant ((P.map (algebraMap R Ω)).map C)
        ((normLift hP f).map (mapRingHom (algebraMap R Ω))) (P.map C).natDegree
        (normLift hP f).natDegree := by
    have h := resultant_map_map (P.map C) (normLift hP f) (P.map C).natDegree
      (normLift hP f).natDegree (mapRingHom (algebraMap R Ω))
    rw [Polynomial.map_map, mapRingHom_comp_C, ← Polynomial.map_map] at h
    exact h.symm
  have hdeg : (P.map C).natDegree = ((P.map (algebraMap R Ω)).map C).natDegree := by
    rw [(hP.map _).natDegree_map, hP.natDegree_map, hP.natDegree_map]
  -- expand the resultant as a product over the roots of `P` in `Ω`
  rw [hres, hdeg, resultant_eq_prod_eval _ _ _ natDegree_map_le (hPΩ.map C), hm.leadingCoeff,
    one_pow, one_mul, hPΩ.roots_map_of_injective C_injective]
  simp [Multiset.map_map, aroots_def]

/-- If a polynomial `f` that is not a unit divides a prime `G ∈ R[x]`, then the norm of `f` is
associated to a positive power of `G`. -/
theorem exists_associated_adjoinRootNorm_pow_of_dvd_map [IsDomain R] (hP : P.Monic)
    {f : (AdjoinRoot P)[X]} (hf : ¬ IsUnit f) {G : R[X]} (hG : Prime G)
    (hfG : f ∣ G.map (algebraMap R (AdjoinRoot P))) :
    ∃ k : ℕ, 0 < k ∧ Associated (adjoinRootNorm hP f) (G ^ k) := by
  have h := adjoinRootNorm_dvd_adjoinRootNorm hP hfG
  rw [adjoinRootNorm_map] at h
  obtain ⟨k, -, hk⟩ := (dvd_prime_pow hG _).1 h
  refine ⟨k, Nat.pos_of_ne_zero ?_, hk⟩
  rintro rfl
  rw [pow_zero, associated_one_iff_isUnit, isUnit_adjoinRootNorm_iff] at hk
  exact hf hk

/-- If a polynomial `f` that is not a unit divides a prime `G ∈ R[x]`, then `G` divides the norm
of `f`. -/
theorem dvd_adjoinRootNorm_of_dvd_map [IsDomain R] (hP : P.Monic) {f : (AdjoinRoot P)[X]}
    (hf : ¬ IsUnit f) {G : R[X]} (hG : Prime G)
    (hfG : f ∣ G.map (algebraMap R (AdjoinRoot P))) : G ∣ adjoinRootNorm hP f := by
  obtain ⟨k, hk, h⟩ := exists_associated_adjoinRootNorm_pow_of_dvd_map hP hf hG hfG
  exact (dvd_pow_self G hk.ne').trans h.symm.dvd

/-- The substitution `x ↦ x - s α` in `f`, seen in the conjugate belonging to the root `β` of
`P`. -/
private theorem map_lift_comp_X_sub_C_mul_root (f : (AdjoinRoot P)[X]) {S : Type*} [CommRing S]
    [Algebra R S] {β : S} (hβ : P.eval₂ (algebraMap R S) β = 0) (s : R) :
    (f.comp (X - C (algebraMap R (AdjoinRoot P) s * AdjoinRoot.root P))).map
        (AdjoinRoot.lift (algebraMap R S) β hβ) =
      (f.map (AdjoinRoot.lift (algebraMap R S) β hβ)).comp
        (X + C (algebraMap R S s * -β)) := by
  rw [Polynomial.map_comp, Polynomial.map_sub, map_X, Polynomial.map_C, map_mul,
    AdjoinRoot.lift_root, AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of, mul_neg, C_neg,
    sub_eq_add_neg]

end CommRing

section Field

variable {K : Type*} [Field K] {P : K[X]}

/-- **Norms of irreducible polynomials**: for `P` irreducible over `K` and `f` irreducible over
`AdjoinRoot P`, the polynomial `f` divides some irreducible `G ∈ K[x]`, and `N(f)` is associated
to a positive power of `G`. -/
theorem exists_irreducible_associated_adjoinRootNorm_pow (hP : P.Monic)
    [Fact (Irreducible P)] {f : (AdjoinRoot P)[X]} (hf : Irreducible f) :
    ∃ (G : K[X]) (k : ℕ), Irreducible G ∧ f ∣ G.map (algebraMap K (AdjoinRoot P)) ∧ 0 < k ∧
      Associated (adjoinRootNorm hP f) (G ^ k) := by
  have hN := (adjoinRootNorm_eq_zero_iff hP).not.2 hf.ne_zero
  obtain ⟨G, hfG⟩ := Factors.exists_dvd_map _ hN hf.prime (dvd_map_adjoinRootNorm hP f)
  obtain ⟨k, hk, h⟩ :=
    exists_associated_adjoinRootNorm_pow_of_dvd_map hP hf.not_isUnit G.irreducible.prime hfG
  exact ⟨G, k, G.irreducible, hfG, hk, h⟩

/-- For irreducible `P`, `f` and `G`, the polynomial `G ∈ K[x]` divides the norm of `f` exactly
when `f` divides `G` over `AdjoinRoot P`. -/
theorem dvd_adjoinRootNorm_iff_dvd_map (hP : P.Monic) [Fact (Irreducible P)]
    {f : (AdjoinRoot P)[X]} (hf : Irreducible f) {G : K[X]} (hG : Irreducible G) :
    G ∣ adjoinRootNorm hP f ↔ f ∣ G.map (algebraMap K (AdjoinRoot P)) := by
  refine ⟨fun h ↦ ?_, dvd_adjoinRootNorm_of_dvd_map hP hf.not_isUnit hG.prime⟩
  obtain ⟨H, k, hH, hfH, -, hN⟩ := exists_irreducible_associated_adjoinRootNorm_pow hP hf
  have hGH := hG.prime.dvd_of_dvd_pow (h.trans hN.dvd)
  exact hfH.trans (Polynomial.map_dvd _ (hG.associated_of_dvd hH hGH).symm.dvd)

/-- **Separable norms after a shift**: for monic separable `P` and separable `f`, the norm of
`f(x - s α)` is separable for all but finitely many `s ∈ K`, where `α` is the class of `y`. -/
theorem finite_setOf_not_separable_adjoinRootNorm_comp (hP : P.Monic) (hPsep : P.Separable)
    {f : (AdjoinRoot P)[X]} (hf : f.Separable) :
    {s : K | ¬ (adjoinRootNorm hP
      (f.comp (X - C (algebraMap K (AdjoinRoot P) s * AdjoinRoot.root P)))).Separable}.Finite := by
  classical
  set Ω := AlgebraicClosure K
  have hsplit : (P.aroots Ω).card = P.natDegree := by
    rw [aroots_def, ← (IsAlgClosed.splits (P.map (algebraMap K Ω))).natDegree_eq_card_roots,
      natDegree_map]
  have hroot (β : (P.aroots Ω).toFinset) : P.eval₂ (algebraMap K Ω) β = 0 := by
    rw [← aeval_def]
    exact (mem_aroots'.1 (Multiset.mem_toFinset.1 β.property)).2
  -- the conjugate of `f` belonging to a root of `P`
  let F (β : (P.aroots Ω).toFinset) : Ω[X] :=
    f.map (AdjoinRoot.lift (algebraMap K Ω) β (hroot β))
  have hF (β) : (F β).Separable := hf.map
  refine (Set.finite_iUnion fun β ↦ Set.finite_iUnion fun β' ↦ Set.finite_iUnion fun h : β ≠ β' ↦
    (finite_setOf_not_isCoprime_comp_X_add_C_mul (hF β).ne_zero (hF β').ne_zero
      (neg_injective.ne (Subtype.coe_ne_coe.2 h))).preimage
        (algebraMap K Ω).injective.injOn).subset fun s hs ↦ ?_
  by_contra hcop
  simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_ofPred_eq, not_exists, not_not] at hcop
  refine hs ((separable_map (algebraMap K Ω)).1 ?_)
  -- the roots of `P` are distinct, so the norm is a product over the set of roots
  have hnd : (P.aroots Ω).Nodup := by
    rw [aroots_def]
    exact nodup_roots hPsep.map
  rw [map_adjoinRootNorm_eq_prod hP _ hsplit, ← hnd.dedup, ← Multiset.toFinset_val,
    ← Finset.prod_eq_multiset_prod, ← Finset.prod_coe_sort]
  simp only [eval_map_normLift_eq_map hP _ _ (hroot _), map_lift_comp_X_sub_C_mul_root]
  exact separable_prod (fun β β' h ↦ hcop β β' h) fun β ↦ (hF β).comp_X_add_C _

/-- **Squarefree norms after a shift**: for monic separable `P` and separable `f`, the norm of
`f(x - s α)` is squarefree for all but finitely many `s ∈ K`, where `α` is the class of `y`. -/
theorem finite_setOf_not_squarefree_adjoinRootNorm_comp (hP : P.Monic) (hPsep : P.Separable)
    {f : (AdjoinRoot P)[X]} (hf : f.Separable) :
    {s : K | ¬ Squarefree (adjoinRootNorm hP
      (f.comp (X - C (algebraMap K (AdjoinRoot P) s * AdjoinRoot.root P))))}.Finite :=
  (finite_setOf_not_separable_adjoinRootNorm_comp hP hPsep hf).subset
    fun _ hs h ↦ hs h.squarefree

variable [DecidableEq K] [DecidableEq (AdjoinRoot P)]

/-- **Factorization by gcds with the factors of the norm**: for `P` irreducible and `N(f)`
squarefree, `f` is associated to the product of the `gcd(f, G)` over the monic irreducible factors
`G` of `N(f)`. -/
theorem associated_prod_gcd_of_squarefree_adjoinRootNorm (hP : P.Monic)
    [Fact (Irreducible P)] {f : (AdjoinRoot P)[X]}
    (hN : Squarefree (adjoinRootNorm hP f)) :
    Associated f ((normalizedFactors (adjoinRootNorm hP f)).map
      fun G ↦ gcd f (G.map (algebraMap K (AdjoinRoot P)))).prod := by
  set φ := algebraMap K (AdjoinRoot P)
  set N := adjoinRootNorm hP f
  refine associated_of_dvd_dvd ?_ ?_
  · -- `f` divides its norm, which is the product of the factors `G`
    have h : f ∣ ((normalizedFactors N).map (mapRingHom φ)).prod := by
      rw [← map_multiset_prod]
      exact (dvd_map_adjoinRootNorm hP f).trans
        (map_dvd _ (prod_normalizedFactors hN.ne_zero).symm.dvd)
    simpa only [Multiset.map_map, Function.comp_def, coe_mapRingHom] using
      (dvd_gcd dvd_rfl h).trans (gcd_multisetProd_dvd_prod_map_gcd f _)
  · -- the distinct factors `G` are pairwise coprime, also over `AdjoinRoot P`
    rw [← ((squarefree_iff_nodup_normalizedFactors hN.ne_zero).1 hN).dedup,
      ← Multiset.toFinset_val, ← Finset.prod_eq_multiset_prod]
    refine Finset.prod_dvd_of_coprime (fun G hG G' hG' hne ↦ ?_) fun G _ ↦ gcd_dvd_left _ _
    have h := pairwise_isCoprime_map_primeFactors φ N
      (mem_primeFactors.2 (Multiset.mem_toFinset.1 hG))
      (mem_primeFactors.2 (Multiset.mem_toFinset.1 hG')) hne
    exact (h.of_isCoprime_of_dvd_left (gcd_dvd_right f _)).of_isCoprime_of_dvd_right
      (gcd_dvd_right f _)

omit [DecidableEq K] in
/-- **Irreducibility of the gcds with the factors of the norm**: for `P` irreducible and `N(f)`
squarefree, `gcd(f, G)` is irreducible for every irreducible divisor `G` of `N(f)`. -/
theorem irreducible_gcd_of_dvd_of_squarefree_adjoinRootNorm (hP : P.Monic)
    [Fact (Irreducible P)] {f : (AdjoinRoot P)[X]} (hN : Squarefree (adjoinRootNorm hP f))
    {G : K[X]} (hG : Irreducible G) (hGN : G ∣ adjoinRootNorm hP f) :
    Irreducible (gcd f (G.map (algebraMap K (AdjoinRoot P)))) := by
  have hf : f ≠ 0 := by
    rintro rfl
    exact hN.ne_zero (adjoinRootNorm_zero hP (Fact.out : Irreducible P).natDegree_pos.ne')
  refine irreducible_iff.2 ⟨fun hu ↦ ?_, fun a b hab ↦ ?_⟩
  · -- `G` divides the norm of some irreducible factor of `f`, and this factor divides the gcd
    have h : G ∣ ((normalizedFactors f).map (adjoinRootNorm hP)).prod := by
      rw [← adjoinRootNorm_multisetProd]
      exact hGN.trans (adjoinRootNorm_dvd_adjoinRootNorm hP (prod_normalizedFactors hf).symm.dvd)
    obtain ⟨q, hq, hGq⟩ := hG.prime.exists_mem_multiset_map_dvd h
    have hqi := irreducible_of_normalized_factor q hq
    exact hqi.not_isUnit (isUnit_of_dvd_unit (dvd_gcd (dvd_of_mem_normalizedFactors hq)
      ((dvd_adjoinRootNorm_iff_dvd_map hP hqi hG).1 hGq)) hu)
  · -- if neither factor were a unit, `G ^ 2` would divide the norm of `f`
    by_contra! hcon
    have hG' : a * b ∣ G.map (algebraMap K (AdjoinRoot P)) := hab ▸ gcd_dvd_right _ _
    have ha := dvd_adjoinRootNorm_of_dvd_map hP hcon.1 hG.prime ((dvd_mul_right a b).trans hG')
    have hb := dvd_adjoinRootNorm_of_dvd_map hP hcon.2 hG.prime ((dvd_mul_left b a).trans hG')
    have h := adjoinRootNorm_dvd_adjoinRootNorm hP (hab ▸ gcd_dvd_left _ _ : a * b ∣ f)
    rw [adjoinRootNorm_mul] at h
    exact hG.not_isUnit (hN G ((mul_dvd_mul ha hb).trans h))

/-- **Irreducibility of the gcds with the factors of the norm**, for the monic irreducible factors
`G` of `N(f)` as listed by `normalizedFactors`. -/
theorem irreducible_gcd_of_squarefree_adjoinRootNorm (hP : P.Monic)
    [Fact (Irreducible P)] {f : (AdjoinRoot P)[X]}
    (hN : Squarefree (adjoinRootNorm hP f)) {G : K[X]}
    (hG : G ∈ normalizedFactors (adjoinRootNorm hP f)) :
    Irreducible (gcd f (G.map (algebraMap K (AdjoinRoot P)))) :=
  irreducible_gcd_of_dvd_of_squarefree_adjoinRootNorm hP hN
    (irreducible_of_normalized_factor G hG) (dvd_of_mem_normalizedFactors hG)

end Field

end Polynomial
