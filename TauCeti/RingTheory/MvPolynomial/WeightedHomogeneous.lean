/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.ENNReal.Operations
public import Mathlib.RingTheory.MvPolynomial.Ideal
public import Mathlib.Algebra.Polynomial.Laurent
public import TauCeti.RingTheory.MvPolynomial.Rescale
import Mathlib.Algebra.MonoidAlgebra.Grading
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.RingTheory.GradedAlgebra.RingHom
import TauCeti.Data.Finsupp.Weight
import TauCeti.RingTheory.GradedAlgebra.Basic

/-!
# Weighted homogeneity under substitution and evaluation

Give the variable `i` the weight `w i`, and substitute for it a polynomial that is weighted
homogeneous of weight `w i` for weights `v` on the target variables. A weighted homogeneous
polynomial of weight `m` then becomes weighted homogeneous of weight `m` for the weights `v`. The
homogeneous case is `v = 1`: substituting polynomials homogeneous of degree `w i` turns a weighted
homogeneous polynomial of weight `m` into a homogeneous polynomial of degree `m`. In this case,
when the substitution is injective, the converse holds: a polynomial whose substitution is
homogeneous of degree `m` is itself weighted homogeneous of weight `m`.

The motivating substitution sends the variable `i` of `MvPolynomial (Fin n) R` to the elementary
symmetric polynomial `eᵢ₊₁`, which is homogeneous of degree `i + 1`
(`MvPolynomial.isHomogeneous_esymm`). By the fundamental theorem of symmetric polynomials it is
injective, so the expression of a homogeneous symmetric polynomial in the elementary symmetric
polynomials is weighted homogeneous for the weights `i + 1`. The coefficients of a product
`∏ (X - C Ψ)` of linear factors with homogeneous constant terms of a common degree `m` supply
such symmetric polynomials (`MvPolynomial.isHomogeneous_coeff_prod_X_sub_C`).

More generally, evaluating a weighted homogeneous polynomial of weight `m` at elements of the
graded pieces of weights `w i` of any graded algebra lands in its graded piece of weight `m`; when
this evaluation is injective, only polynomials of weight `m` land there.
Conversely, the weighted homogeneous components of a polynomial over `R` are read off from the
substitution `X i ↦ X i * T ^ w i` into polynomials in an auxiliary variable `T`: the coefficient
of `T ^ n` is the component of weight `n`. This detects homogeneity of an ideal from its
stability under such substitutions, as for the ideal of relations of the Lazard ring. More
generally, for weights in any additive commutative monoid `M`, substituting `x i * T ^ w i` into
the monoid algebra `A[M]` gives as the coefficient of `T ^ n` the value at `x` of the component of
weight `n`; integer weights give Laurent polynomials. Specialising `T` to an
element `t` with pairwise distinct powers multiplies the coefficient of each monomial by `t` to the
power of its weight, so a polynomial that this substitution multiplies by `t ^ n` is weighted
homogeneous of weight `n`. Conversely, scaling the coordinates `x i` of a point by `c ^ w i`
scales the value of a polynomial of weight `n` by `c ^ n`. Mapping the coefficients preserves
weighted homogeneity, and an injective coefficient map also reflects it.

Evaluating at a point is the substitution of constants. A weighted homogeneous polynomial of
nonzero weight vanishes wherever its variables of nonzero weight vanish, and the value of one of
weight zero (for canonically ordered weights) ignores the variables of nonzero weight. With the
indicator weight of a block `b` of variables `X_{b,l}`, so that weighted homogeneity is
homogeneity in block `b`: a polynomial that does not vanish at a point with zero block `b` has
degree zero in block `b`, and the blocks of degree zero can be replaced simultaneously by
arbitrary vectors without changing the value. The degrees in all the blocks `l` of variables
`X_{a,l}` of the second factor are prescribed at once by the vector-valued weight
`Pi.single l 1 : κ → ℕ` of `X_{a,l}`: a polynomial is weighted homogeneous of weight `d : κ → ℕ`
for it exactly when each of its monomials has degree `d l` in every block `l`.

A polynomial algebra presentation also transports the weighted grading to its target: the
images of the homogeneous pieces form an internal graded algebra. A ring map from an integral
polynomial algebra with this grading preserves degrees exactly when the images of its variables
have the prescribed degrees, allowing additive regrading of the target.

Over a semiring without zero divisors, the lowest weighted homogeneous components of two
polynomials multiply to a nonzero component of their product. So, for weights in `ℝ≥0∞`, the
least weight of a monomial of a product is the sum of the least weights for the factors.

For weights in a sup-semilattice with a bottom element, sums and products satisfy the usual upper
bounds on weighted total degree. For cancellative ordered weights, the component of a product
at the sum of the maximal weights is the product of the maximal-weight components, even when
zero divisors make this component zero. Injective coefficient maps preserve weighted degrees.

For canonically ordered weights with truncated subtraction, the weighted homogeneous component of
weight `n` of a product `p * q` with `q` weighted homogeneous of weight `d` is the component of
weight `n - d` of `p` times `q` when `d ≤ n`, and zero otherwise. This splits an element of an
ideal generated by weighted homogeneous elements into multiples of the generators of matching
weight.

When every variable has positive weight in `ℕ`, every variable occurring in a weighted homogeneous
polynomial of weight `m` that lies in the square of `idealOfVars σ R` has weight strictly less than
`m`.

For nonnegative weights in an ordered monoid, such as `ℤ`, the weighted homogeneous pieces of
negative weight vanish; for positive weights, the piece of weight zero consists of the constants.
So the weighted grading of `MvPolynomial σ R` is concentrated in nonnegative weights, with
degree-zero part `R`.

Renaming variables preserves weighted homogeneity when it preserves the variable weights;
an index equivalence also reflects it for the pulled-back weights. For nonzero natural weights
with a finite degree sublevel, the piece of that degree is a finitely generated module.

## Main results

* `MvPolynomial.IsWeightedHomogeneous.rename`: weight-preserving renaming preserves weighted
  homogeneity.
* `MvPolynomial.isWeightedHomogeneous_rename_equiv_iff`: renaming by an equivalence transports
  weighted homogeneity using the pulled-back weights.
* `MvPolynomial.weightedHomogeneousSubmodule_fg_of_finite_le`: nonzero natural weights with a
  finite sublevel have finitely generated weighted pieces.

* `Ideal.isHomogeneous_weightedHomogeneousSubmodule_iff`: an ideal is homogeneous for the
  weighted grading exactly when it contains the weighted homogeneous components of its elements.
* `MvPolynomial.IsWeightedHomogeneous.eval₂_mem`, `MvPolynomial.IsWeightedHomogeneous.aeval_mem`:
  evaluation at elements of graded pieces of the weights of the variables preserves weighted
  homogeneity, and `MvPolynomial.IsHomogeneous.aeval_mem` is the case of degree one variables.
* `MvPolynomial.IsWeightedHomogeneous.aeval`: substituting polynomials that are weighted
  homogeneous of the weights of the variables preserves weighted homogeneity.
* `MvPolynomial.IsWeightedHomogeneous.polynomial_aeval`: a one-variable polynomial in an element of
  weight `0` has weight `0`.
* `MvPolynomial.weightedHomogeneousComponent_aeval`: such a substitution commutes with taking
  weighted homogeneous components.
* `MvPolynomial.homogeneousComponent_mul_aeval`: substituting forms of a common degree `a > 0`
  carries the homogeneous component of degree `n` to the one of degree `a * n`.
* `MvPolynomial.killCompl_weightedHomogeneousComponent`: setting variables to zero commutes with
  taking weighted homogeneous components.
* `MvPolynomial.weightedHomogeneousComponent_one`: for the weights `1` the weighted homogeneous
  components are the homogeneous components.
* `MvPolynomial.isWeightedHomogeneous_algHom_apply_iff`: an injective algebra homomorphism whose
  values on the variables are weighted homogeneous of the weights of the variables preserves and
  reflects weighted homogeneity.
* `MvPolynomial.aeval_weightedHomogeneousComponent`: evaluation at elements of graded pieces of
  the weights of the variables carries weighted homogeneous components to graded components.
* `MvPolynomial.map_aeval_weightedHomogeneousSubmodule`: a surjective evaluation at elements of
  graded pieces of the weights of the variables maps the weighted homogeneous polynomials of
  weight `m` onto the graded piece of weight `m`.
* `MvPolynomial.isWeightedHomogeneous_of_isHomogeneous_aeval`: the converse of the homogeneous
  case, for an injective substitution.
* `MvPolynomial.isWeightedHomogeneous_of_aeval_mem`: for an injective evaluation at elements of
  graded pieces of the weights of the variables, a polynomial whose value lies in the graded piece
  of weight `m` is weighted homogeneous of weight `m`.
* `MvPolynomial.isWeightedHomogeneous_of_aeval_C_pow_mul_X_eq`: a polynomial that the
  substitution `X i ↦ t ^ w i • X i` multiplies by `t ^ n` is weighted homogeneous of weight `n`,
  when the powers of `t` are pairwise distinct.
* `MvPolynomial.IsWeightedHomogeneous.aeval_pow_mul`: multiplying each coordinate `x i` by
  `c ^ w i` multiplies the value of a polynomial of weight `m` by `c ^ m`.
* `MvPolynomial.IsWeightedHomogeneous.map`, `MvPolynomial.isWeightedHomogeneous_map_iff`:
  coefficient maps preserve weighted homogeneity, and injective ones reflect it.
* `MvPolynomial.coeff_aeval_single`: for weights in an additive commutative monoid `M`, the
  coefficient of `T ^ n` in the substitution `X i ↦ x i * T ^ w i` into `A[M]` is the value at `x`
  of the weighted homogeneous component of weight `n`.
* `MvPolynomial.isWeightedHomogeneous_of_aeval_single_eq`: at a point `x` where evaluation is
  injective, a polynomial that the substitution `X i ↦ x i * T ^ w i` sends to its value at `x`
  times `T ^ n` is weighted homogeneous of weight `n`.
* `MvPolynomial.coeff_aeval_C_X_mul_X_pow`: the coefficient of `T ^ n` in the substitution
  `X i ↦ X i * T ^ w i` is the weighted homogeneous component of weight `n`.
* `MvPolynomial.IsWeightedHomogeneous.comp_weight`: an additive map of the weights preserves
  weighted homogeneity.
* `MvPolynomial.IsWeightedHomogeneous.const_mul_weight`,
  `MvPolynomial.IsWeightedHomogeneous.mul_const_weight`: multiplying all weights and the weight by
  a constant on the left or on the right preserves weighted homogeneity.
* `MvPolynomial.IsHomogeneous.isWeightedHomogeneous_const`: a homogeneous polynomial of degree `k`
  has weight `k • c` when every variable has weight `c`.
* `MvPolynomial.IsWeightedHomogeneous.eval₂_eq_zero`: a polynomial of nonzero weight vanishes at
  a point whose coordinates of nonzero weight vanish.
* `MvPolynomial.IsWeightedHomogeneous.eq_zero_of_eval₂_ne_zero`: the block form, a nonzero value
  at a point with zero block `b` forces degree zero in block `b`.
* `MvPolynomial.IsWeightedHomogeneous.eval₂_congr`: the value of a polynomial of weight zero only
  depends on the coordinates of weight zero.
* `MvPolynomial.eval₂_congr_of_block_isWeightedHomogeneous_zero`: the block form, replacing all
  blocks of degree zero simultaneously preserves the value.
* `MvPolynomial.isWeightedHomogeneous_pi_single_snd_iff`: weighted homogeneity for the weights
  `Pi.single l 1` prescribes the degree of every monomial in every block `l`.
* `MvPolynomial.sum_range_weightedHomogeneousComponent`,
  `MvPolynomial.sum_range_weightedHomogeneousComponent_of_weightedTotalDegree_lt`: for weights in
  `ℕ`, a polynomial is the finite sum of its weighted homogeneous components of weight below any
  strict bound on its weighted total degree.
* `MvPolynomial.weightedHomogeneousComponent_mul_of_weight_le`: for ordered cancellative weights, if
  the monomials of two polynomials have weights at most `m` and `n`, the component of weight `m + n`
  of the product is the product of the components of weights `m` and `n`.
* `MvPolynomial.weightedHomogeneousComponent_pow_of_weight_le`: the same for the component of
  weight `m • n` of an `m`-th power.
* `MvPolynomial.iInf_support_weight_mul`: without zero divisors, the least `ℝ≥0∞`-weight of a
  monomial of a product is the sum of the least weights for the factors.
* `MvPolynomial.IsWeightedHomogeneous.weightedHomogeneousComponent_mul_right`: the weighted
  homogeneous components of a product with a weighted homogeneous factor.
* `MvPolynomial.exists_finsupp_sum_mul_eq_weightedHomogeneousComponent`: a weighted homogeneous
  component of an element of an ideal generated by weighted homogeneous polynomials is a
  combination of the generators with weighted homogeneous coefficients of complementary weight.
* `MvPolynomial.weight_sub_weightedHomogeneousComponent_lt`: subtracting the weight-`δ`
  component of a polynomial whose exponents have weight at most `δ` leaves exponents of weight
  strictly less than `δ`.
* `MvPolynomial.weight_sub_weightedHomogeneousComponent_add_sum_lt`: if every exponent `u` in
  `P.support` has weight at most `δ`, subtracting the weight-`δ` component of `P` and adding
  combinations `∑ j, g j * Q j`, with every exponent `x` of `g j` satisfying
  `Finsupp.weight w x + e j = δ` and every exponent `y` of `Q j` satisfying
  `Finsupp.weight w y < e j`, lowers the support weight bound strictly below `δ`.
* `MvPolynomial.IsWeightedHomogeneous.le_of_mem_vars`: only variables of weight at most `n` occur
  in a weighted homogeneous polynomial of weight `n`, for nonnegative weights;
  `MvPolynomial.IsWeightedHomogeneous.le_of_mem_vars'` is the same for canonically ordered weights.
* `MvPolynomial.vars_weight_lt_of_isWeightedHomogeneous_of_mem_pow_idealOfVars`: for positive
  weights in `ℕ`, every variable occurring in a weighted homogeneous polynomial of weight `m`
  in `idealOfVars σ R ^ 2` has weight strictly less than `m`.
* `MvPolynomial.weightedHomogeneousSubmodule_eq_bot_of_neg` and
  `MvPolynomial.mem_bot_of_mem_weightedHomogeneousSubmodule_zero`: for nonnegative weights the
  pieces of negative weight vanish, and for positive weights the piece of weight zero consists of
  constants (`MvPolynomial.IsWeightedHomogeneous.eq_C_coeff_zero`).

## References

* J.-H. Evertse, *An improvement of the quantitative subspace theorem*, Compositio Math. 101
  (1996), §7, Lemma 26, for the block forms.
-/

public section

namespace MvPolynomial

variable {σ τ R : Type*}

section CommSemiring

variable [CommSemiring R]

attribute [local instance] weightedGradedAlgebra in
/-- For the weighted grading, the component of the direct-sum decomposition, coerced back to
polynomials, is the weighted homogeneous component. -/
@[simp]
theorem coe_decompose_weightedHomogeneousSubmodule {M : Type*} [AddCommMonoid M] [DecidableEq M]
    (w : σ → M) (φ : MvPolynomial σ R) (m : M) :
    (DirectSum.decompose (weightedHomogeneousSubmodule R w) φ m : MvPolynomial σ R) =
      weightedHomogeneousComponent w m φ := by
  -- The weighted grading uses `weightedDecomposition` as its decomposition; rewriting exposes
  -- its `decompose'` field so that the explicit component formula applies.
  rw [← DirectSum.Decomposition.decompose'_eq, weightedDecomposition.decompose'_apply]

attribute [local instance] weightedGradedAlgebra in
/-- An ideal is homogeneous for the weighted grading exactly when it contains the weighted
homogeneous components of its elements. -/
theorem _root_.Ideal.isHomogeneous_weightedHomogeneousSubmodule_iff {M : Type*} [AddCommMonoid M]
    [DecidableEq M] {w : σ → M} {I : Ideal (MvPolynomial σ R)} :
    I.IsHomogeneous (weightedHomogeneousSubmodule R w) ↔
      ∀ p ∈ I, ∀ m, weightedHomogeneousComponent w m p ∈ I :=
  ⟨fun hI _ hp m ↦ weightedHomogeneousComponent_mem_of_mem R w hI hp m, fun h m p hp ↦ by
    simpa only [coe_decompose_weightedHomogeneousSubmodule] using h p hp m⟩

/-- Evaluating a polynomial that is weighted homogeneous of weight `m`, along a ring homomorphism
`f` with values in the graded piece `𝒜 0` of a graded ring, at elements `g i` of the graded pieces
`𝒜 (w i)` gives an element of `𝒜 m`. -/
theorem IsWeightedHomogeneous.eval₂_mem {M A S : Type*} [AddCommMonoid M] [CommSemiring A]
    [SetLike S A] [AddSubmonoidClass S A] {𝒜 : M → S} [SetLike.GradedMonoid 𝒜] {w : σ → M}
    {φ : MvPolynomial σ R} {m : M} (hφ : φ.IsWeightedHomogeneous w m) {f : R →+* A}
    (hf : ∀ r, f r ∈ 𝒜 0) {g : σ → A} (hg : ∀ i, g i ∈ 𝒜 (w i)) :
    eval₂ f g φ ∈ 𝒜 m := by
  induction hφ using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add p q _ _ ihp ihq => simpa using add_mem ihp ihq
  | monomial d r hr =>
    -- Write the weight of `d` as `0 + ∑ i, d i • w i`, matching the product of `f r ∈ 𝒜 0` with
    -- `∏ i, g i ^ d i ∈ 𝒜 (∑ i, d i • w i)`.
    rw [eval₂_monomial, ← hr, Finsupp.weight_apply, Finsupp.sum, ← zero_add (∑ _ ∈ _, _)]
    exact SetLike.mul_mem_graded (hf r) (SetLike.prod_pow_mem_graded 𝒜 w g d fun i _ ↦ hg i)

/-- Evaluating a polynomial that is weighted homogeneous of weight `m` at elements `g i` of the
graded pieces `𝒜 (w i)` of a graded algebra gives an element of `𝒜 m`. -/
theorem IsWeightedHomogeneous.aeval_mem {M A S : Type*} [AddCommMonoid M] [CommSemiring A]
    [Algebra R A] [SetLike S A] [AddSubmonoidClass S A] [SMulMemClass S R A] {𝒜 : M → S}
    [SetLike.GradedMonoid 𝒜] {w : σ → M} {φ : MvPolynomial σ R} {m : M}
    (hφ : φ.IsWeightedHomogeneous w m) {g : σ → A} (hg : ∀ i, g i ∈ 𝒜 (w i)) :
    MvPolynomial.aeval g φ ∈ 𝒜 m := by
  rw [aeval_def]
  refine hφ.eval₂_mem (fun r ↦ ?_) hg
  rw [Algebra.algebraMap_eq_smul_one]
  exact SMulMemClass.smul_mem r SetLike.GradedOne.one_mem

/-- Evaluating a homogeneous polynomial of degree `m` at elements `g i` of the graded piece `𝒜 1`
of an `ℕ`-graded algebra gives an element of `𝒜 m`. -/
theorem IsHomogeneous.aeval_mem {A S : Type*} [CommSemiring A] [Algebra R A] [SetLike S A]
    [AddSubmonoidClass S A] [SMulMemClass S R A] {𝒜 : ℕ → S} [SetLike.GradedMonoid 𝒜]
    {φ : MvPolynomial σ R} {m : ℕ} (hφ : φ.IsHomogeneous m) {g : σ → A} (hg : ∀ i, g i ∈ 𝒜 1) :
    MvPolynomial.aeval g φ ∈ 𝒜 m :=
  -- `IsHomogeneous` is by definition `IsWeightedHomogeneous 1`.
  IsWeightedHomogeneous.aeval_mem (w := 1) hφ hg

/-- Substituting, for each variable `i`, a polynomial that is weighted homogeneous of weight
`w i` for the weights `v` into a polynomial that is weighted homogeneous of weight `m` for the
weights `w` gives a polynomial that is weighted homogeneous of weight `m` for the weights `v`. -/
theorem IsWeightedHomogeneous.aeval {M : Type*} [AddCommMonoid M] {w : σ → M} {v : τ → M}
    {φ : MvPolynomial σ R} {m : M} (hφ : φ.IsWeightedHomogeneous w m) {g : σ → MvPolynomial τ R}
    (hg : ∀ i, (g i).IsWeightedHomogeneous v (w i)) :
    (MvPolynomial.aeval g φ).IsWeightedHomogeneous v m :=
  have := WeightedHomogeneousSubmodule.gradedMonoid (R := R) (w := v)
  hφ.aeval_mem (𝒜 := weightedHomogeneousSubmodule R v) hg

/-- The polynomials in a single element of weight `0` have weight `0`. -/
theorem IsWeightedHomogeneous.polynomial_aeval {M : Type*} [AddCommMonoid M] {w : σ → M}
    {g : MvPolynomial σ R} (hg : g.IsWeightedHomogeneous w 0) (f : Polynomial R) :
    (Polynomial.aeval g f).IsWeightedHomogeneous w 0 := by
  rw [Polynomial.aeval_eq_sum_range]
  refine IsWeightedHomogeneous.sum _ _ _ fun i _ ↦ ?_
  simpa [smul_eq_C_mul] using (isWeightedHomogeneous_C w (f.coeff i)).mul (hg.pow i)

/-- Renaming variables preserves weighted homogeneity when each renamed variable has its
original weight. The renaming need not be injective. -/
theorem IsWeightedHomogeneous.rename {M : Type*} [AddCommMonoid M] {w : σ → M} {v : τ → M}
    {φ : MvPolynomial σ R} {m : M} (hφ : φ.IsWeightedHomogeneous w m) (f : σ → τ)
    (hw : ∀ i, v (f i) = w i) :
    (MvPolynomial.rename f φ).IsWeightedHomogeneous v m := by
  rw [rename_eq_aeval]
  exact hφ.aeval fun i ↦ by
    simpa only [Function.comp_apply, hw i] using isWeightedHomogeneous_X R v (f i)

/-- Renaming variables by an equivalence transports weighted homogeneity by pulling back weights. -/
theorem isWeightedHomogeneous_rename_equiv_iff {M : Type*} [AddCommMonoid M]
    (φ : MvPolynomial σ R) (e : σ ≃ τ) (w : τ → M) {m : M} :
    (rename e φ).IsWeightedHomogeneous w m ↔ φ.IsWeightedHomogeneous (w ∘ e) m := by
  constructor
  · intro hφ
    have h := hφ.rename e.symm (v := w ∘ e) fun i => by
      simp only [Function.comp_apply, Equiv.apply_symm_apply]
    simpa only [rename_rename, Equiv.symm_comp_self, rename_id_apply] using h
  · intro hφ
    exact hφ.rename e fun i => by simp only [Function.comp_apply]

/-- Weighted homogeneity is preserved by an additive map of the weights: if `φ` is weighted
homogeneous of weight `m` for the weights `w`, it is weighted homogeneous of weight `r m` for the
weights `r ∘ w`. For instance `r = Nat.castAddMonoidHom ℤ` turns natural weights into integer
weights. -/
theorem IsWeightedHomogeneous.comp_weight {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    {w : σ → M} {φ : MvPolynomial σ R} {m : M} (hφ : φ.IsWeightedHomogeneous w m) (r : M →+ N) :
    φ.IsWeightedHomogeneous (r ∘ w) (r m) := fun d hd ↦ by
  simp only [← hφ hd, Finsupp.weight_apply, map_finsuppSum, map_nsmul, Function.comp_apply]

/-- Multiplying every weight and the weight on the left by a constant `c` preserves weighted
homogeneity. -/
theorem IsWeightedHomogeneous.const_mul_weight {M : Type*} [NonUnitalNonAssocSemiring M]
    {w : σ → M} {φ : MvPolynomial σ R} {m : M} (hφ : φ.IsWeightedHomogeneous w m) (c : M) :
    φ.IsWeightedHomogeneous (fun i ↦ c * w i) (c * m) := by
  simpa only [AddMonoidHom.coe_mulLeft, Function.comp_def] using
    hφ.comp_weight (AddMonoidHom.mulLeft c)

/-- Multiplying every weight and the weight on the right by a constant `c` preserves weighted
homogeneity. -/
theorem IsWeightedHomogeneous.mul_const_weight {M : Type*} [NonUnitalNonAssocSemiring M]
    {w : σ → M} {φ : MvPolynomial σ R} {m : M} (hφ : φ.IsWeightedHomogeneous w m) (c : M) :
    φ.IsWeightedHomogeneous (fun i ↦ w i * c) (m * c) := by
  simpa only [AddMonoidHom.coe_mulRight, Function.comp_def] using
    hφ.comp_weight (AddMonoidHom.mulRight c)

/-- A homogeneous polynomial of degree `k` is weighted homogeneous of weight `k • c` when every
variable has the common weight `c`. -/
theorem IsHomogeneous.isWeightedHomogeneous_const {M : Type*} [AddCommMonoid M]
    {φ : MvPolynomial σ R} {k : ℕ} (hφ : φ.IsHomogeneous k) (c : M) :
    φ.IsWeightedHomogeneous (fun _ ↦ c) (k • c) := by
  simpa only [Function.comp_def, Pi.one_apply, multiplesHom_apply, one_nsmul] using
    IsWeightedHomogeneous.comp_weight hφ (multiplesHom M c)

/-- Weighted homogeneous components do not change under an injective additive map of the weights:
the component of weight `r m` for the weights `r ∘ w` is the component of weight `m` for the
weights `w`. -/
theorem weightedHomogeneousComponent_comp_weight {M N : Type*} [AddCommMonoid M]
    [AddCommMonoid N] (w : σ → M) {r : M →+ N} (hr : Function.Injective r) (m : M)
    (φ : MvPolynomial σ R) :
    weightedHomogeneousComponent (r ∘ w) (r m) φ = weightedHomogeneousComponent w m φ := by
  classical
  ext d
  simp only [coeff_weightedHomogeneousComponent, Finsupp.weight_comp, hr.eq_iff]

/-- Casting natural variable weights and the degree to integers preserves the weighted
homogeneous submodule. -/
@[simp]
theorem weightedHomogeneousSubmodule_natCast (w : σ → ℕ) (n : ℕ) :
    weightedHomogeneousSubmodule R (fun i ↦ (w i : ℤ)) (n : ℤ) =
      weightedHomogeneousSubmodule R w n := by
  ext p
  have hcast (e : σ →₀ ℕ) :
      Finsupp.weight (fun i ↦ (w i : ℤ)) e = (Finsupp.weight w e : ℤ) :=
    Finsupp.weight_comp (Nat.castAddMonoidHom ℤ) w e
  simp only [mem_weightedHomogeneousSubmodule, IsWeightedHomogeneous, hcast, Nat.cast_inj]

/-- **Evaluation at homogeneous elements is graded.** If `g i ∈ 𝒜 (w i)` for a graded ring `𝒜`,
then evaluating at `g` the weighted homogeneous component of weight `m` of a polynomial `φ`, for
the weights `w`, gives the component of degree `m` of the evaluation of `φ`. -/
theorem aeval_weightedHomogeneousComponent {M A S : Type*} [AddCommMonoid M] [DecidableEq M]
    [CommSemiring A] [Algebra R A] [SetLike S A] [AddSubmonoidClass S A] [SMulMemClass S R A]
    (𝒜 : M → S) [GradedRing 𝒜] {w : σ → M} {g : σ → A} (hg : ∀ i, g i ∈ 𝒜 (w i))
    (φ : MvPolynomial σ R) (m : M) :
    aeval g (weightedHomogeneousComponent w m φ) = DirectSum.decompose 𝒜 (aeval g φ) m := by
  -- Evaluation is a homomorphism of graded rings for the weighted grading.
  let := weightedGradedAlgebra R w
  let F : weightedHomogeneousSubmodule R w →+*ᵍ 𝒜 :=
    ⟨(aeval g).toRingHom, fun hφ ↦ (mem_weightedHomogeneousSubmodule ..).1 hφ |>.aeval_mem hg⟩
  rw [← weightedDecomposition.decompose'_apply]
  -- `DirectSum.decompose` unfolds to the `decompose'` field of `weightedDecomposition`, and
  -- `F φ` unfolds to `aeval g φ`.
  exact F.map_directSumDecompose (weightedHomogeneousSubmodule R w) 𝒜

/-- If evaluation at elements `g i ∈ 𝒜 (w i)` of a graded algebra is surjective, it maps the
polynomials that are weighted homogeneous of weight `m` for the weights `w` onto `𝒜 m`. -/
theorem map_aeval_weightedHomogeneousSubmodule {M A : Type*} [AddCommMonoid M] [DecidableEq M]
    [CommSemiring A] [Algebra R A] (𝒜 : M → Submodule R A) [GradedAlgebra 𝒜] {w : σ → M} {g : σ → A}
    (hg : ∀ i, g i ∈ 𝒜 (w i)) (hsurj : Function.Surjective (aeval (R := R) g)) (m : M) :
    (weightedHomogeneousSubmodule R w m).map (aeval g).toLinearMap = 𝒜 m := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun φ hφ ↦ hφ.aeval_mem hg) fun x hx ↦ ?_
  -- The weight-`m` component of a preimage of `x` maps to the degree-`m` component of `x`.
  obtain ⟨φ, rfl⟩ := hsurj x
  exact ⟨weightedHomogeneousComponent w m φ, weightedHomogeneousComponent_mem w φ m,
    (aeval_weightedHomogeneousComponent 𝒜 hg φ m).trans (DirectSum.decompose_of_mem_same 𝒜 hx)⟩

/-- Substituting, for each variable `i`, a polynomial that is weighted homogeneous of weight
`w i` for the weights `v` commutes with taking weighted homogeneous components: the component of
weight `m` of the substitution is the substitution of the component of weight `m`. -/
theorem weightedHomogeneousComponent_aeval {M : Type*} [AddCommMonoid M] {w : σ → M}
    {v : τ → M} {g : σ → MvPolynomial τ R} (hg : ∀ i, (g i).IsWeightedHomogeneous v (w i))
    (φ : MvPolynomial σ R) (m : M) :
    weightedHomogeneousComponent v m (MvPolynomial.aeval g φ) =
      MvPolynomial.aeval g (weightedHomogeneousComponent w m φ) := by
  classical
  let := weightedGradedAlgebra R v
  rw [aeval_weightedHomogeneousComponent (weightedHomogeneousSubmodule R v) hg]
  -- `DirectSum.decompose` unfolds to the `decompose'` field of `weightedDecomposition`.
  exact (weightedDecomposition.decompose'_apply R v _ m).symm

/-- Let `F` be forms of a common degree `a > 0`. The homogeneous component of degree `a * n` of
`p(F)` is `p_n(F)`, where `p_n` is the homogeneous component of degree `n` of `p`. -/
theorem homogeneousComponent_mul_aeval {a : ℕ} {F : σ → MvPolynomial τ R}
    (hF : ∀ i, (F i).IsHomogeneous a) (ha : 0 < a) (n : ℕ) (p : MvPolynomial σ R) :
    homogeneousComponent (a * n) (MvPolynomial.aeval F p) =
      MvPolynomial.aeval F (homogeneousComponent n p) := by
  have h := weightedHomogeneousComponent_comp_weight (1 : σ → ℕ) (r := AddMonoidHom.mulLeft a)
    (mul_right_injective₀ ha.ne') n p
  have hw : AddMonoidHom.mulLeft a ∘ (1 : σ → ℕ) = fun _ ↦ a := funext fun _ ↦ mul_one a
  rw [hw, AddMonoidHom.coe_mulLeft] at h
  exact (weightedHomogeneousComponent_aeval hF p (a * n)).trans (congrArg (MvPolynomial.aeval F) h)

/-- Setting the variables outside the range of an injection `f` to zero commutes with taking
weighted homogeneous components, for the weights pulled back along `f`. -/
theorem killCompl_weightedHomogeneousComponent {M : Type*} [AddCommMonoid M] {f : σ → τ}
    (hf : Function.Injective f) (w : τ → M) (n : M) (p : MvPolynomial τ R) :
    killCompl hf (weightedHomogeneousComponent w n p) =
      weightedHomogeneousComponent (w ∘ f) n (killCompl hf p) := by
  classical
  ext d
  simp only [coeff_killCompl, coeff_weightedHomogeneousComponent, Finsupp.weight_mapDomain]

/-- For the weights `1`, the weighted homogeneous components are the homogeneous components. -/
@[simp]
theorem weightedHomogeneousComponent_one (n : ℕ) :
    weightedHomogeneousComponent (R := R) (1 : σ → ℕ) n = homogeneousComponent n :=
  -- Mathlib defines homogeneous components as the weighted components for the weights `1`.
  (rfl)

/-- **Weighted homogeneity along an injective homomorphism.** If the values of an injective algebra
homomorphism `φ` on the variables are weighted homogeneous for the weights `v`, each `φ (X i)` of
weight `w i`, then `φ p` is weighted homogeneous of weight `m` for `v` if and only if `p` is for
`w`. -/
theorem isWeightedHomogeneous_algHom_apply_iff {M : Type*} [AddCommMonoid M] {w : σ → M}
    {v : τ → M} (φ : MvPolynomial σ R →ₐ[R] MvPolynomial τ R) (hφ : Function.Injective φ)
    (hw : ∀ i, (φ (X i)).IsWeightedHomogeneous v (w i)) {p : MvPolynomial σ R} {m : M} :
    (φ p).IsWeightedHomogeneous v m ↔ p.IsWeightedHomogeneous w m := by
  classical
  obtain ⟨g, rfl⟩ : ∃ g, φ = MvPolynomial.aeval g := ⟨_, aeval_unique φ⟩
  simp only [aeval_X] at hw
  refine ⟨fun hp ↦ ?_, fun hp ↦ hp.aeval hw⟩
  rw [← hφ ((weightedHomogeneousComponent_aeval hw p m).symm.trans
    (weightedHomogeneousComponent_eq_self hp))]
  exact weightedHomogeneousComponent_isWeightedHomogeneous m p

/-- **Weighted homogeneous components as coefficients.** For weights `w` in an additive
commutative monoid `M`, substituting the monomial `x i * T ^ w i` of the monoid algebra `A[M]` for
each variable `X i` turns a polynomial `φ` into an element of `A[M]` whose coefficient of `Tⁿ` is
the value at `x` of the weighted homogeneous component of `φ` of weight `n`. -/
@[simp]
theorem coeff_aeval_single {M : Type*} [AddCommMonoid M] {A : Type*} [CommSemiring A]
    [Algebra R A] (w : σ → M) (x : σ → A) (φ : MvPolynomial σ R) (n : M) :
    (aeval (fun i ↦ AddMonoidAlgebra.single (w i) (x i) : σ → AddMonoidAlgebra A M) φ).coeff n =
      aeval x (weightedHomogeneousComponent w n φ) := by
  classical
  -- Evaluating at `x i * T ^ w i` is graded for `AddMonoidAlgebra.grade`; the augmentation
  -- `T ↦ 1` then recovers the evaluation at `x`.
  have := SMulMemClass.ofIsScalarTower (Submodule A (AddMonoidAlgebra A M)) R A
    (AddMonoidAlgebra A M)
  have h := congrArg ((AddMonoidAlgebra.lift A A M 1).restrictScalars R) <|
    aeval_weightedHomogeneousComponent (AddMonoidAlgebra.grade A)
      (fun i ↦ AddMonoidAlgebra.single_mem_grade (w i) (x i)) φ n
  rw [← AlgHom.comp_apply, comp_aeval, AddMonoidAlgebra.grade.decompose_apply] at h
  simpa only [AlgHom.coe_restrictScalars', AddMonoidAlgebra.lift_single, one_apply,
    smul_eq_mul, mul_one] using h.symm

/-- For weights `w` in an additive commutative monoid `M`, the substitution
`X i ↦ x i * T ^ w i` into the monoid algebra `A[M]` vanishes exactly when every weighted
homogeneous component of `φ` vanishes at `x`. -/
theorem aeval_single_eq_zero_iff {M : Type*} [AddCommMonoid M] {A : Type*} [CommSemiring A]
    [Algebra R A] (w : σ → M) (x : σ → A) (φ : MvPolynomial σ R) :
    aeval (fun i ↦ AddMonoidAlgebra.single (w i) (x i) : σ → AddMonoidAlgebra A M) φ = 0 ↔
      ∀ n, aeval x (weightedHomogeneousComponent w n φ) = 0 := by
  simp only [← AddMonoidAlgebra.coeff_inj, Finsupp.ext_iff, coeff_aeval_single,
    AddMonoidAlgebra.coeff_zero, FunLike.coe_zero, Pi.zero_apply]

/-- **A scaling identity at an injective point detects weighted homogeneity.** Let `x` be a point
of a commutative `R`-algebra `A` at which the evaluation of polynomials is injective. For weights
`w` in an additive commutative monoid `M`, if the substitution `X i ↦ x i * T ^ w i` into the
monoid algebra `A[M]` sends `φ` to `φ(x) * Tⁿ`, then `φ` is weighted homogeneous of weight `n`. -/
theorem isWeightedHomogeneous_of_aeval_single_eq {M : Type*} [AddCommMonoid M] {A : Type*}
    [CommSemiring A] [Algebra R A] {w : σ → M} {x : σ → A}
    (hx : Function.Injective (aeval (R := R) x)) {φ : MvPolynomial σ R} {n : M}
    (h : aeval (fun i ↦ AddMonoidAlgebra.single (w i) (x i) : σ → AddMonoidAlgebra A M) φ =
      AddMonoidAlgebra.single n (aeval x φ)) :
    φ.IsWeightedHomogeneous w n := by
  have hcomp := congrArg (fun p ↦ p.coeff n) h
  rw [coeff_aeval_single, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at hcomp
  simpa only [hx hcomp] using weightedHomogeneousComponent_isWeightedHomogeneous (w := w) n φ

/-- **Weighted homogeneous components as coefficients.** Substituting `X i * T ^ w i` for each
variable `X i` turns a polynomial into a polynomial in `T` whose coefficient of `Tⁿ` is its
weighted homogeneous component of weight `n`. -/
@[simp]
theorem coeff_aeval_C_X_mul_X_pow (w : σ → ℕ) (φ : MvPolynomial σ R) (n : ℕ) :
    (MvPolynomial.aeval (fun i ↦ Polynomial.C (X i) * Polynomial.X ^ w i) φ).coeff n =
      weightedHomogeneousComponent w n φ := by
  simpa only [Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.single_eq_monomial,
    aeval_X_left_apply] using coeff_aeval_single w (X : σ → MvPolynomial σ R) φ n

/-- A formal scaling identity detects weighted homogeneity over any commutative semiring. -/
theorem isWeightedHomogeneous_of_aeval_C_X_mul_X_pow_eq {w : σ → ℕ}
    {φ : MvPolynomial σ R} {n : ℕ}
    (h : aeval (fun i ↦ Polynomial.C (X i) * Polynomial.X ^ w i) φ =
      Polynomial.C φ * Polynomial.X ^ n) :
    φ.IsWeightedHomogeneous w n := by
  have hcomp := congrArg (fun p => p.coeff n) h
  rw [coeff_aeval_C_X_mul_X_pow, Polynomial.coeff_C_mul_X_pow] at hcomp
  simp only [ite_true] at hcomp
  simpa only [hcomp] using weightedHomogeneousComponent_isWeightedHomogeneous (w := w) n φ

/-- For integer weights `w`, the substitution `X i ↦ x i * T ^ w i` vanishes exactly when every
weighted homogeneous component of `φ` vanishes at `x`. -/
theorem aeval_C_mul_T_eq_zero_iff {A : Type*} [CommSemiring A] [Algebra R A] (w : σ → ℤ)
    (x : σ → A) (φ : MvPolynomial σ R) :
    aeval (fun i ↦
      (LaurentPolynomial.C (x i) * LaurentPolynomial.T (w i) : LaurentPolynomial A)) φ = 0 ↔
      ∀ n, aeval x (weightedHomogeneousComponent w n φ) = 0 := by
  simpa only [← LaurentPolynomial.single_eq_C_mul_T] using aeval_single_eq_zero_iff w x φ

/-- Substituting `t ^ w i • X i` for each variable `X i` multiplies the coefficient of every
monomial by `t` to the power of its weight. -/
theorem coeff_aeval_C_pow_mul_X (t : R) (w : σ → ℕ) (φ : MvPolynomial σ R) (d : σ →₀ ℕ) :
    (aeval (fun i ↦ C (t ^ w i) * X i) φ).coeff d = t ^ Finsupp.weight w d * φ.coeff d := by
  rw [← rescale_eq_aeval, coeff_rescale]
  simp only [Finsupp.prod, Finsupp.weight_apply, Finsupp.sum, ← pow_mul',
    Finset.prod_pow_eq_pow_sum, smul_eq_mul]

/-- **Weighted homogeneity from scaling.** If the powers of `t` are pairwise distinct and
substituting `t ^ w i • X i` for each variable `X i` multiplies `φ` by `t ^ n`, then `φ` is
weighted homogeneous of weight `n`. -/
theorem isWeightedHomogeneous_of_aeval_C_pow_mul_X_eq [IsCancelMulZero R] {t : R}
    (ht : Function.Injective (t ^ · : ℕ → R)) {w : σ → ℕ} {φ : MvPolynomial σ R} {n : ℕ}
    (h : aeval (fun i ↦ C (t ^ w i) * X i) φ = C (t ^ n) * φ) :
    φ.IsWeightedHomogeneous w n := fun d hd ↦ by
  have hd' := congrArg (fun p ↦ p.coeff d) h
  rw [coeff_aeval_C_pow_mul_X, coeff_C_mul] at hd'
  exact ht (mul_right_cancel₀ hd hd')

/-- **Weighted homogeneity from a graded evaluation.** If `g i` lies in the graded piece
`𝒜 (w i)` of a graded ring for every variable `i` and evaluation at `g` is injective, then a
polynomial whose evaluation at `g` lies in `𝒜 m` is weighted homogeneous of weight `m`. -/
theorem isWeightedHomogeneous_of_aeval_mem {M A S : Type*} [AddCommMonoid M] [CommSemiring A]
    [Algebra R A] [SetLike S A] [AddSubmonoidClass S A] [SMulMemClass S R A] (𝒜 : M → S)
    [DecidableEq M] [GradedRing 𝒜] {w : σ → M} {g : σ → A} (hg : ∀ i, g i ∈ 𝒜 (w i))
    (hinj : Function.Injective (aeval (R := R) g)) {φ : MvPolynomial σ R} {m : M}
    (h : aeval g φ ∈ 𝒜 m) : φ.IsWeightedHomogeneous w m := by
  -- Evaluation sends the weight-`m` component of `φ` to the degree-`m` part of `aeval g φ`,
  -- which is all of it.
  have key : aeval g (weightedHomogeneousComponent w m φ) = aeval g φ := by
    rw [aeval_weightedHomogeneousComponent 𝒜 hg, DirectSum.decompose_of_mem_same 𝒜 h]
  rw [← hinj key]
  exact weightedHomogeneousComponent_isWeightedHomogeneous m φ

/-- **Weighted homogeneity from homogeneity of a substitution.** If `g i` is homogeneous of
degree `w i` for every variable `i` and substitution of the `g i` is injective, then a polynomial
whose substitution is homogeneous of degree `m` is weighted homogeneous of weight `m`. This is the
case of `isWeightedHomogeneous_of_aeval_mem` for the grading by total degree. -/
theorem isWeightedHomogeneous_of_isHomogeneous_aeval {w : σ → ℕ} {g : σ → MvPolynomial τ R}
    (hg : ∀ i, (g i).IsHomogeneous (w i)) (hinj : Function.Injective (aeval (R := R) g))
    {φ : MvPolynomial σ R} {m : ℕ} (h : (aeval g φ).IsHomogeneous m) :
    φ.IsWeightedHomogeneous w m :=
  letI := MvPolynomial.gradedAlgebra (σ := τ) (R := R)
  isWeightedHomogeneous_of_aeval_mem (homogeneousSubmodule τ R)
    (fun i ↦ (mem_homogeneousSubmodule _ _).2 (hg i)) hinj ((mem_homogeneousSubmodule _ _).2 h)

/-- **Weighted homogeneity under scaling.** Multiplying each coordinate `x i` by `c ^ w i`
multiplies the value of a polynomial that is weighted homogeneous of weight `m` by `c ^ m`. -/
theorem IsWeightedHomogeneous.aeval_pow_mul {A : Type*} [CommSemiring A] [Algebra R A]
    {w : σ → ℕ} {φ : MvPolynomial σ R} {m : ℕ} (hφ : φ.IsWeightedHomogeneous w m) (c : A)
    (x : σ → A) :
    MvPolynomial.aeval (fun i ↦ c ^ w i * x i) φ = c ^ m * MvPolynomial.aeval x φ := by
  induction hφ using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add p q _ _ ihp ihq => rw [map_add, map_add, ihp, ihq, mul_add]
  | monomial d r hr =>
    -- Each factor `(c ^ w i * x i) ^ d i` contributes `c ^ (d i * w i)`.
    rw [aeval_monomial, aeval_monomial, ← hr]
    simp only [Finsupp.prod, Finsupp.weight_apply, Finsupp.sum, mul_pow, Finset.prod_mul_distrib,
      ← pow_mul', Finset.prod_pow_eq_pow_sum, smul_eq_mul]
    ring

/-- Rescaling the variables can only shrink supports, so it preserves weighted homogeneity. -/
theorem IsWeightedHomogeneous.rescale {M : Type*} [AddCommMonoid M] {w : σ → M}
    {φ : MvPolynomial σ R} {m : M} (hφ : φ.IsWeightedHomogeneous w m) (a : σ → R) :
    (MvPolynomial.rescale a φ).IsWeightedHomogeneous w m :=
  fun _ hd ↦ hφ (mem_support_iff.mp (support_rescale_subset a φ (mem_support_iff.mpr hd)))

/-- Mapping the coefficients can only shrink supports, so it preserves weighted homogeneity. -/
theorem IsWeightedHomogeneous.map {S M : Type*} [CommSemiring S] [AddCommMonoid M] {w : σ → M}
    {φ : MvPolynomial σ R} {m : M} (hφ : φ.IsWeightedHomogeneous w m) (f : R →+* S) :
    (MvPolynomial.map f φ).IsWeightedHomogeneous w m := fun d hd ↦
  hφ fun h ↦ hd (by rw [coeff_map, h, map_zero])

/-- An injective coefficient map preserves and reflects weighted homogeneity. -/
theorem isWeightedHomogeneous_map_iff {S M : Type*} [CommSemiring S] [AddCommMonoid M]
    {w : σ → M} {φ : MvPolynomial σ R} {m : M} {f : R →+* S} (hf : Function.Injective f) :
    (MvPolynomial.map f φ).IsWeightedHomogeneous w m ↔ φ.IsWeightedHomogeneous w m :=
  ⟨fun h d hd ↦ h (by rwa [coeff_map, ne_eq, map_eq_zero_iff f hf]), fun h ↦ h.map f⟩

section Eval

variable {S M : Type*} [CommSemiring S] [AddCommMonoid M] {w : σ → M} {φ : MvPolynomial σ R}

/-- A weighted homogeneous polynomial of nonzero weight vanishes at every point whose
coordinates of nonzero weight vanish: each of its monomials involves a variable of nonzero
weight. -/
theorem IsWeightedHomogeneous.eval₂_eq_zero {m : M} (hφ : φ.IsWeightedHomogeneous w m)
    (hm : m ≠ 0) (f : R →+* S) {g : σ → S} (hg : ∀ i, w i ≠ 0 → g i = 0) :
    eval₂ f g φ = 0 := by
  refine eval₂Hom_eq_zero f g φ fun c hc ↦ ?_
  -- The monomial `X^c` has weight `m ≠ 0`, so it involves a variable of nonzero weight.
  obtain ⟨i, hi, hwi⟩ : ∃ i ∈ c.support, w i ≠ 0 := by
    by_contra! h
    refine hm ?_
    rw [← hφ hc, Finsupp.weight_apply, Finsupp.sum]
    exact Finset.sum_eq_zero fun i hi ↦ by rw [h i hi, smul_zero]
  exact ⟨i, hi, hg i hwi⟩

/-- If `F` is homogeneous of degree `d` in the variables `X_{b,l}` of block `b` and does not
vanish at a point whose block-`b` coordinates all vanish, then `d = 0`. -/
theorem IsWeightedHomogeneous.eq_zero_of_eval₂_ne_zero {ι κ : Type*} [DecidableEq ι]
    {F : MvPolynomial (ι × κ) R} {b : ι} {d : ℕ}
    (hF : F.IsWeightedHomogeneous (fun p : ι × κ ↦ if p.1 = b then 1 else 0) d) (f : R →+* S)
    {g : ι × κ → S} (hg : ∀ l, g (b, l) = 0) (h : eval₂ f g F ≠ 0) : d = 0 := by
  by_contra hd
  refine h (hF.eval₂_eq_zero hd f fun p hp ↦ ?_)
  obtain ⟨i, l⟩ := p
  obtain rfl : i = b := by simpa using hp
  exact hg l

/-- Only variables of weight at most `n` occur in a weighted homogeneous polynomial of weight `n`,
for nonnegative weights. -/
theorem IsWeightedHomogeneous.le_of_mem_vars [PartialOrder M] [IsOrderedAddMonoid M]
    (hw : ∀ i, 0 ≤ w i) {n : M} (hφ : φ.IsWeightedHomogeneous w n) {i : σ} (hi : i ∈ φ.vars) :
    w i ≤ n := by
  obtain ⟨c, hc, hic⟩ := (mem_vars_iff_mem_support i).1 hi
  exact hφ (mem_support_iff.1 hc) ▸ Finsupp.le_weight_of_ne_zero hw (Finsupp.mem_support_iff.1 hic)

variable [PartialOrder M] [CanonicallyOrderedAdd M]

/-- Only variables of weight zero occur in a weighted homogeneous polynomial of weight zero, for
canonically ordered weights. -/
theorem IsWeightedHomogeneous.apply_eq_zero_of_coeff_ne_zero (hφ : φ.IsWeightedHomogeneous w 0)
    {c : σ →₀ ℕ} (hc : φ.coeff c ≠ 0) {i : σ} (hi : c i ≠ 0) : w i = 0 :=
  haveI := CanonicallyOrderedAdd.toIsOrderedAddMonoid (α := M)
  nonpos_iff_eq_zero.mp (hφ hc ▸ Finsupp.le_weight_of_ne_zero' w hi)

/-- Only variables of weight at most `n` occur in a weighted homogeneous polynomial of weight `n`,
for canonically ordered weights. -/
theorem IsWeightedHomogeneous.le_of_mem_vars' {n : M} (hφ : φ.IsWeightedHomogeneous w n) {i : σ}
    (hi : i ∈ φ.vars) : w i ≤ n :=
  have := CanonicallyOrderedAdd.toIsOrderedAddMonoid (α := M)
  hφ.le_of_mem_vars (fun _ ↦ zero_le) hi

/-- A polynomial is weighted homogeneous of weight zero exactly when only variables of weight zero
occur in it, for canonically ordered weights. -/
theorem isWeightedHomogeneous_zero_iff_forall_mem_vars :
    φ.IsWeightedHomogeneous w 0 ↔ ∀ i ∈ φ.vars, w i = 0 := by
  constructor
  · exact fun h i hi ↦ nonpos_iff_eq_zero.mp (h.le_of_mem_vars' hi)
  · intro h c hc
    rw [Finsupp.weight_apply, Finsupp.sum]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [h i ((mem_vars_iff_mem_support i).2 ⟨c, mem_support_iff.2 hc, hi⟩), smul_zero]

/-- The value of a weighted homogeneous polynomial of weight zero only depends on the
coordinates of weight zero, for canonically ordered weights. -/
theorem IsWeightedHomogeneous.eval₂_congr (hφ : φ.IsWeightedHomogeneous w 0) (f : R →+* S)
    {g₁ g₂ : σ → S} (h : ∀ i, w i = 0 → g₁ i = g₂ i) : eval₂ f g₁ φ = eval₂ f g₂ φ :=
  MvPolynomial.eval₂_congr _ _ _ fun hi hc ↦
    h _ (hφ.apply_eq_zero_of_coeff_ne_zero hc (Finsupp.mem_support_iff.mp hi))

end Eval

/-- If `F` is homogeneous of degree `0` in each block `b ∈ Z` of variables `X_{b,l}`, its value
does not change when the coordinates of all the blocks in `Z` are replaced simultaneously by
arbitrary values. -/
theorem eval₂_congr_of_block_isWeightedHomogeneous_zero {S ι κ : Type*} [CommSemiring S]
    [DecidableEq ι] {F : MvPolynomial (ι × κ) R} {Z : Set ι}
    (hF : ∀ b ∈ Z, F.IsWeightedHomogeneous (fun p : ι × κ ↦ if p.1 = b then 1 else 0) 0)
    (f : R →+* S) {g₁ g₂ : ι × κ → S} (h : ∀ p : ι × κ, p.1 ∉ Z → g₁ p = g₂ p) :
    eval₂ f g₁ F = eval₂ f g₂ F :=
  MvPolynomial.eval₂_congr _ _ _ fun {p} {_} hi hc ↦ h p fun hp ↦ by
    simpa using (hF p.1 hp).apply_eq_zero_of_coeff_ne_zero hc (Finsupp.mem_support_iff.mp hi)

/-- **Degrees in all the blocks at once.** Give the variable `X_{a,l}` of block `l` the weight
`Pi.single l 1 : κ → ℕ`. A polynomial is weighted homogeneous of weight `d : κ → ℕ` for these
weights exactly when each of its monomials has degree `d l` in the variables of every block `l`. -/
theorem isWeightedHomogeneous_pi_single_snd_iff {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    {F : MvPolynomial (ι × κ) R} {d : κ → ℕ} :
    F.IsWeightedHomogeneous (fun p : ι × κ ↦ (Pi.single p.2 1 : κ → ℕ)) d ↔
      ∀ m ∈ F.support, ∀ l, ∑ a, m (a, l) = d l := by
  refine ⟨fun hF m hm l ↦ ?_, fun hF m hm ↦ funext fun l ↦ ?_⟩
  · rw [← Finsupp.weight_pi_single_snd_apply, hF (mem_support_iff.mp hm)]
  · rw [Finsupp.weight_pi_single_snd_apply, hF m (mem_support_iff.mpr hm)]

section TopWeight

open Finsupp

section DegreeBounds

variable {M : Type*} [AddCommMonoid M] [SemilatticeSup M] [OrderBot M]
  (w : σ → M) (p q : MvPolynomial σ R)

/-- The weighted total degree of a sum is bounded by the supremum of the degrees. -/
theorem weightedTotalDegree_add_le :
    (p + q).weightedTotalDegree w ≤ p.weightedTotalDegree w ⊔ q.weightedTotalDegree w :=
  AddMonoidAlgebra.sup_support_coeff_add_le (weight w) p q

/-- The weighted total degree of a product is bounded by the sum of the degrees. -/
theorem weightedTotalDegree_mul_le [IsOrderedAddMonoid M] :
    (p * q).weightedTotalDegree w ≤ p.weightedTotalDegree w + q.weightedTotalDegree w :=
  AddMonoidAlgebra.sup_support_coeff_mul_le (fun a b ↦ (map_add (weight w) a b).le) p q

end DegreeBounds

section WeightBounds

variable {M : Type*} [AddCommMonoid M] [PartialOrder M]

/-- Bounds for the weights of the monomials of two polynomials add up to a bound for the monomials
of their product. -/
theorem weight_le_of_mem_support_mul [IsOrderedAddMonoid M] {w : σ → M} {m n : M}
    {p q : MvPolynomial σ R} (hp : ∀ d ∈ p.support, weight w d ≤ m)
    (hq : ∀ d ∈ q.support, weight w d ≤ n) : ∀ d ∈ (p * q).support, weight w d ≤ m + n := by
  classical
  intro d hd
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (support_mul p q hd)
  simpa using add_le_add (hp a ha) (hq b hb)

/-- If the monomials of `p` and `q` have weights at most `m` and `n`, the component of weight
`m + n` of `p * q` is the product of the components of weights `m` and `n`, even when these
vanish. -/
theorem weightedHomogeneousComponent_mul_of_weight_le [IsOrderedCancelAddMonoid M]
    {w : σ → M} {m n : M} {p q : MvPolynomial σ R} (hp : ∀ d ∈ p.support, weight w d ≤ m)
    (hq : ∀ d ∈ q.support, weight w d ≤ n) :
    weightedHomogeneousComponent w (m + n) (p * q) =
      weightedHomogeneousComponent w m p * weightedHomogeneousComponent w n q := by
  classical
  ext d
  simp only [coeff_weightedHomogeneousComponent, coeff_mul, Finset.ite_sum_zero]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  by_cases hxp : p.coeff x.1 = 0
  · simp [hxp]
  by_cases hxq : q.coeff x.2 = 0
  · simp [hxq]
  have h := add_eq_add_iff_eq_and_eq (hp _ (mem_support_iff.2 hxp)) (hq _ (mem_support_iff.2 hxq))
  rw [← map_add, Finset.mem_antidiagonal.1 hx] at h
  by_cases h₁ : weight w x.1 = m <;> by_cases h₂ : weight w x.2 = n <;> simp [h, h₁, h₂]

/-- If the monomials of `p` have weight at most `n`, those of `p ^ m` have weight at most
`m • n`. -/
theorem weight_le_of_mem_support_pow [IsOrderedAddMonoid M] {w : σ → M} {n : M}
    {p : MvPolynomial σ R} (hp : ∀ d ∈ p.support, weight w d ≤ n) (m : ℕ) :
    ∀ d ∈ (p ^ m).support, weight w d ≤ m • n := by
  induction m with
  | zero =>
    intro d hd
    rw [pow_zero] at hd
    rw [zero_nsmul, isWeightedHomogeneous_one R w (mem_support_iff.1 hd)]
  | succ m ih =>
    rw [pow_succ, succ_nsmul]
    exact weight_le_of_mem_support_mul ih hp

/-- If the monomials of `p` have weight at most `n`, the component of weight `m • n` of `p ^ m` is
the `m`-th power of the component of weight `n` of `p`, even when it vanishes. -/
theorem weightedHomogeneousComponent_pow_of_weight_le [IsOrderedCancelAddMonoid M] {w : σ → M}
    {n : M} {p : MvPolynomial σ R} (hp : ∀ d ∈ p.support, weight w d ≤ n) (m : ℕ) :
    weightedHomogeneousComponent w (m • n) (p ^ m) = weightedHomogeneousComponent w n p ^ m := by
  induction m with
  | zero =>
    rw [zero_nsmul, pow_zero, pow_zero]
    exact (isWeightedHomogeneous_one R w).weightedHomogeneousComponent_same
  | succ m ih =>
    rw [pow_succ, pow_succ, succ_nsmul, ← ih]
    exact weightedHomogeneousComponent_mul_of_weight_le (weight_le_of_mem_support_pow hp m) hp

end WeightBounds

variable {M : Type*} [AddCommMonoid M] [LinearOrder M] [OrderBot M]
  (w : σ → M) (p q : MvPolynomial σ R)

/-- At the sum of the maximal weights, the component of a product is the product of the top
components. This holds even when zero divisors make that component vanish. -/
theorem weightedHomogeneousComponent_weightedTotalDegree_add [IsOrderedCancelAddMonoid M] :
    weightedHomogeneousComponent w (p.weightedTotalDegree w + q.weightedTotalDegree w) (p * q) =
      weightedHomogeneousComponent w (p.weightedTotalDegree w) p *
        weightedHomogeneousComponent w (q.weightedTotalDegree w) q :=
  weightedHomogeneousComponent_mul_of_weight_le (fun _ hd ↦ le_weightedTotalDegree w hd)
    (fun _ hd ↦ le_weightedTotalDegree w hd)

end TopWeight

/-- Injective coefficient maps preserve weighted total degrees. -/
theorem weightedTotalDegree_map_of_injective {S M : Type*} [CommSemiring S]
    [AddCommMonoid M] [SemilatticeSup M] [OrderBot M] (w : σ → M) (φ : R →+* S)
    (hφ : Function.Injective φ) (p : MvPolynomial σ R) :
    (map φ p).weightedTotalDegree w = p.weightedTotalDegree w := by
  rw [weightedTotalDegree, support_map_of_injective _ hφ]
  rfl

/-- A polynomial is the sum of its weighted homogeneous components of weight below any strict
upper bound `N` on its weighted total degree. -/
theorem sum_range_weightedHomogeneousComponent_of_weightedTotalDegree_lt (w : σ → ℕ)
    {φ : MvPolynomial σ R} {N : ℕ} (hN : weightedTotalDegree w φ < N) :
    ∑ j ∈ Finset.range N, weightedHomogeneousComponent w j φ = φ := by
  conv_rhs => rw [← sum_weightedHomogeneousComponent w φ]
  refine (finsum_eq_sum_of_support_subset _ fun j hj ↦ ?_).symm
  rw [Finset.coe_range, Set.mem_Iio]
  by_contra h
  exact hj (weightedHomogeneousComponent_eq_zero j φ (by omega))

/-- A polynomial is the sum of its weighted homogeneous components of weight at most its weighted
total degree. -/
theorem sum_range_weightedHomogeneousComponent (w : σ → ℕ) (φ : MvPolynomial σ R) :
    ∑ j ∈ Finset.range (weightedTotalDegree w φ + 1), weightedHomogeneousComponent w j φ = φ :=
  sum_range_weightedHomogeneousComponent_of_weightedTotalDegree_lt w (Nat.lt_succ_self _)

section SupportWeight

open scoped ENNReal

variable [NoZeroDivisors R]

/-- Over a semiring without zero divisors, the least weight of a monomial in the support of a
product is the sum of the least weights in the supports of the factors. The weights take values
in `ℝ≥0∞`, so zero and infinite weights are allowed, and the infimum over the empty support of
`0` is `⊤`. -/
theorem iInf_support_weight_mul (w : σ → ℝ≥0∞) (P Q : MvPolynomial σ R) :
    ⨅ n ∈ (P * Q).support, n.weight w =
      (⨅ n ∈ P.support, n.weight w) + ⨅ n ∈ Q.support, n.weight w := by
  classical
  refine le_antisymm ?_ (le_iInf₂ fun n hn ↦ ?_)
  · by_cases hP : P = 0
    · simp [hP]
    by_cases hQ : Q = 0
    · simp [hQ]
    obtain ⟨d, hd, hdmin⟩ :=
      P.support.exists_min_image (fun n ↦ n.weight w) (support_nonempty.mpr hP)
    obtain ⟨e, he, hemin⟩ :=
      Q.support.exists_min_image (fun n ↦ n.weight w) (support_nonempty.mpr hQ)
    rw [le_antisymm (iInf₂_le d hd) (le_iInf₂ hdmin), le_antisymm (iInf₂_le e he) (le_iInf₂ hemin)]
    by_cases hp : d.weight w = ⊤
    · simp [hp]
    by_cases hq : e.weight w = ⊤
    · simp [hq]
    -- The product of the lowest weighted homogeneous components of `P` and `Q` is nonzero, and
    -- it is the weighted homogeneous component of `P * Q` of weight `d.weight w + e.weight w`.
    set P₀ := weightedHomogeneousComponent w (d.weight w) P
    set Q₀ := weightedHomogeneousComponent w (e.weight w) Q
    have hP₀ : P₀.coeff d ≠ 0 := by
      simpa [P₀, coeff_weightedHomogeneousComponent] using hd
    have hQ₀ : Q₀.coeff e ≠ 0 := by
      simpa [Q₀, coeff_weightedHomogeneousComponent] using he
    obtain ⟨g, hg⟩ := ne_zero_iff.mp
      (mul_ne_zero (ne_zero_iff.mpr ⟨d, hP₀⟩) (ne_zero_iff.mpr ⟨e, hQ₀⟩))
    have hwg : g.weight w = d.weight w + e.weight w :=
      ((weightedHomogeneousComponent_isWeightedHomogeneous _ _).mul
        (weightedHomogeneousComponent_isWeightedHomogeneous _ _)) hg
    have hcoeff : (P₀ * Q₀).coeff g = (P * Q).coeff g := by
      rw [coeff_mul, coeff_mul]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      simp only [P₀, Q₀, coeff_weightedHomogeneousComponent]
      by_cases h0 : P.coeff x.1 * Q.coeff x.2 = 0
      · split_ifs <;> simp [h0]
      have h₁ : d.weight w ≤ x.1.weight w := hdmin _ (mem_support_iff.mpr (left_ne_zero_of_mul h0))
      have h₂ : e.weight w ≤ x.2.weight w :=
        hemin _ (mem_support_iff.mpr (right_ne_zero_of_mul h0))
      have hsum : x.1.weight w + x.2.weight w = d.weight w + e.weight w := by
        rw [← map_add, Finset.mem_antidiagonal.mp hx, hwg]
      have e₁ : x.1.weight w = d.weight w :=
        (ENNReal.le_of_add_le_add_right hq (hsum ▸ add_le_add le_rfl h₂)).antisymm h₁
      have e₂ : x.2.weight w = e.weight w :=
        (ENNReal.le_of_add_le_add_left hp (hsum ▸ add_le_add h₁ le_rfl)).antisymm h₂
      simp [e₁, e₂]
    rw [← hwg]
    exact iInf₂_le g (mem_support_iff.mpr (hcoeff ▸ hg))
  · rw [mem_support_iff, coeff_mul] at hn
    obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
    rw [← Finset.mem_antidiagonal.mp hx, map_add]
    exact add_le_add (iInf₂_le _ (mem_support_iff.mpr (left_ne_zero_of_mul hne)))
      (iInf₂_le _ (mem_support_iff.mpr (right_ne_zero_of_mul hne)))

end SupportWeight

section Component

variable {M : Type*} [AddCommMonoid M] [PartialOrder M] [CanonicallyOrderedAdd M] [Sub M]
  [OrderedSub M] [AddLeftReflectLE M] {w : σ → M}

attribute [local instance] weightedGradedAlgebra in
/-- The weighted homogeneous component of weight `n` of a product `p * q` with `q` weighted
homogeneous of weight `d` is the product of the component of weight `n - d` of `p` with `q` when
`d ≤ n`, and zero otherwise, for canonically ordered weights. -/
theorem IsWeightedHomogeneous.weightedHomogeneousComponent_mul_right
    {p q : MvPolynomial σ R} {d : M} (hq : q.IsWeightedHomogeneous w d) (n : M)
    [Decidable (d ≤ n)] :
    weightedHomogeneousComponent w n (p * q) =
      if d ≤ n then weightedHomogeneousComponent w (n - d) p * q else 0 := by
  classical
  rw [← weightedDecomposition.decompose'_apply, ← weightedDecomposition.decompose'_apply,
    DirectSum.Decomposition.decompose'_eq]
  exact DirectSum.coe_decompose_mul_of_right_mem _ n hq

/-- Let `r j` be weighted homogeneous of weight `e j`. The weighted homogeneous component of
weight `n` of an element `p` of the ideal generated by the `r j` is a combination
`∑ j, h j * r j` in which every exponent `x` of `h j` has weight `n - e j`, that is
`Finsupp.weight w x + e j = n`. -/
theorem exists_finsupp_sum_mul_eq_weightedHomogeneousComponent {J : Type*}
    {r : J → MvPolynomial σ R} {e : J → M} (hr : ∀ j, (r j).IsWeightedHomogeneous w (e j))
    {p : MvPolynomial σ R} (hp : p ∈ Ideal.span (Set.range r)) (n : M) :
    ∃ h : J →₀ MvPolynomial σ R, (h.sum fun j q ↦ q * r j) = weightedHomogeneousComponent w n p ∧
      ∀ j, ∀ x ∈ (h j).support, Finsupp.weight w x + e j = n := by
  classical
  obtain ⟨g, rfl⟩ := Finsupp.mem_ideal_span_range_iff_exists_finsupp.1 hp
  -- Keep the component of weight `n - e j` of each coefficient `g j`.
  set h : J → MvPolynomial σ R := fun j ↦
    if e j ≤ n then weightedHomogeneousComponent w (n - e j) (g j) else 0
  have hh (j : J) (hj : h j ≠ 0) : j ∈ g.support :=
    Finsupp.mem_support_iff.2 fun h0 ↦ hj (by simp [h, h0])
  refine ⟨Finsupp.onFinset g.support h hh, ?_, fun j x hx ↦ ?_⟩
  · rw [Finsupp.onFinset_sum _ fun _ ↦ zero_mul _, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [(hr j).weightedHomogeneousComponent_mul_right]
    split_ifs <;> simp [h, *]
  · rw [Finsupp.onFinset_apply] at hx
    have hle : e j ≤ n := by
      by_contra hle
      simp [h, hle] at hx
    simp only [h, hle, ite_true] at hx
    rw [weightedHomogeneousComponent_isWeightedHomogeneous _ _ (mem_support_iff.1 hx),
      tsub_add_cancel_of_le hle]

end Component

/-- **Positive-weight bound on decomposable monomials.** If every variable has positive weight
`0 < w i`, and `q` is weighted homogeneous of weight `m` and lies in `idealOfVars σ R ^ 2`, then
every variable occurring in `q` has weight strictly less than `m`. -/
theorem vars_weight_lt_of_isWeightedHomogeneous_of_mem_pow_idealOfVars
    {w : σ → ℕ} (hw : ∀ i, 0 < w i) {q : MvPolynomial σ R} {m : ℕ}
    (hq : q.IsWeightedHomogeneous w m) (hq2 : q ∈ idealOfVars σ R ^ 2) {j : σ} (hj : j ∈ q.vars) :
    w j < m := by
  classical
  obtain ⟨d, hd, hjd⟩ := (mem_vars_iff_mem_support j).mp hj
  have hwm : Finsupp.weight w d = m := hq (mem_support_iff.mp hd)
  have hdeg : 2 ≤ d.degree := (mem_pow_idealOfVars_iff 2 q).mp hq2 d hd
  have hdj : 1 ≤ d j := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hjd)
  rw [← hwm, Finsupp.weight_apply, Finsupp.sum]
  rcases le_or_gt 2 (d j) with hdj2 | hdj1
  · have hle : d j • w j ≤ ∑ k ∈ d.support, d k • w k :=
      Finset.single_le_sum (f := fun k ↦ d k • w k) (fun _ _ ↦ Nat.zero_le _) hjd
    have hlt : w j < d j • w j := by
      simpa [nsmul_eq_mul] using (Nat.lt_mul_iff_one_lt_left (hw j)).mpr hdj2
    exact hlt.trans_le hle
  · have hdj_eq : d j = 1 := by omega
    -- Since `∑ k ∈ d.support, d k ≥ 2` and `d j = 1`, another variable `k ≠ j` appears in `d`.
    have hex : ∃ k ∈ d.support.erase j, 0 < d k := by
      by_contra! h0
      have hsum : ∑ k ∈ d.support.erase j, d k = 0 :=
        Finset.sum_eq_zero fun k hk ↦ Nat.le_zero.mp (h0 k hk)
      have hdeg' : d.degree = d j + ∑ k ∈ d.support.erase j, d k := by
        rw [Finsupp.degree_apply, ← Finset.add_sum_erase _ _ hjd]
      omega
    obtain ⟨k, hk_erase, hdk⟩ := hex
    have hpair : d j • w j + d k • w k ≤ ∑ l ∈ d.support, d l • w l := by
      rw [← Finset.add_sum_erase _ _ hjd]
      exact Nat.add_le_add_left
        (Finset.single_le_sum (f := fun l ↦ d l • w l) (fun _ _ ↦ Nat.zero_le _) hk_erase) _
    have hwk : 0 < d k • w k := by
      simpa [nsmul_eq_mul] using Nat.mul_pos hdk (hw k)
    calc w j = d j • w j := by simp [hdj_eq]
      _ < d j • w j + d k • w k := Nat.lt_add_of_pos_right hwk
      _ ≤ ∑ l ∈ d.support, d l • w l := hpair

section NonnegWeight

variable {M : Type*} [AddCommMonoid M] [PartialOrder M] [IsOrderedAddMonoid M] {w : σ → M}

/-- For nonnegative weights, a weighted homogeneous polynomial of negative weight vanishes. -/
theorem IsWeightedHomogeneous.eq_zero_of_neg {φ : MvPolynomial σ R} {n : M}
    (hφ : φ.IsWeightedHomogeneous w n) (hw : ∀ i, 0 ≤ w i) (hn : n < 0) : φ = 0 := by
  ext d
  by_contra hd
  have h0 : 0 ≤ Finsupp.weight w d := by
    rw [Finsupp.weight_apply]
    exact Finsupp.sum_nonneg fun i _ ↦ nsmul_nonneg (hw i) _
  exact (hφ hd ▸ h0).not_gt hn

/-- For positive weights, a weighted homogeneous polynomial of weight zero is a constant. -/
theorem IsWeightedHomogeneous.eq_C_coeff_zero {φ : MvPolynomial σ R}
    (hφ : φ.IsWeightedHomogeneous w 0) (hw : ∀ i, 0 < w i) : φ = C (φ.coeff 0) := by
  classical
  ext d
  rw [coeff_C]
  split_ifs with hd
  · rw [hd]
  by_contra hcoeff
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hd
  have := Finsupp.le_weight_of_ne_zero (fun j ↦ (hw j).le) hi
  rw [hφ hcoeff] at this
  exact (hw i).not_ge this

/-- For nonnegative weights, the weighted homogeneous submodules of negative weight vanish. -/
theorem weightedHomogeneousSubmodule_eq_bot_of_neg (hw : ∀ i, 0 ≤ w i) {n : M} (hn : n < 0) :
    weightedHomogeneousSubmodule R w n = ⊥ :=
  (Submodule.eq_bot_iff _).2 fun _ hφ ↦ IsWeightedHomogeneous.eq_zero_of_neg hφ hw hn

/-- For positive weights, the weighted homogeneous submodule of weight zero consists of
constants. -/
theorem mem_bot_of_mem_weightedHomogeneousSubmodule_zero (hw : ∀ i, 0 < w i)
    {φ : MvPolynomial σ R} (hφ : φ ∈ weightedHomogeneousSubmodule R w 0) :
    φ ∈ (⊥ : Subalgebra R (MvPolynomial σ R)) :=
  Algebra.mem_bot.2 ⟨φ.coeff 0, (IsWeightedHomogeneous.eq_C_coeff_zero hφ hw).symm⟩

end NonnegWeight

/- The finite-generation argument below adapts Mathlib's supported-monomial basis proof by
Antoine Chambert-Loir and María Inés de Frutos-Fernández (original copyright 2022). -/
/-- Positive weights with a finite sublevel set at degree n give a finitely generated piece. -/
theorem weightedHomogeneousSubmodule_fg_of_finite_le (w : σ → ℕ)
    (hw : ∀ x, w x ≠ 0) (n : ℕ) (hfin : {x | w x ≤ n}.Finite) :
    (weightedHomogeneousSubmodule R w n).FG := by
  rw [weightedHomogeneousSubmodule_eq_finsupp_supported, ← Module.Finite.iff_fg]
  have := (Finsupp.finite_of_nat_weight_eq_of_finite_le w hw n hfin).to_subtype
  exact Module.Finite.of_basis (basisRestrictSupport R {d | Finsupp.weight w d = n})

end CommSemiring

section CommRing

variable [CommRing R]

/-- If every exponent of `P` has weight at most `δ`, every exponent of
`P - weightedHomogeneousComponent w δ P` has weight strictly less than `δ`. -/
theorem weight_sub_weightedHomogeneousComponent_lt
    {M ι : Type*} [AddCommMonoid M] [PartialOrder M] (w : ι → M)
    {P : MvPolynomial ι R} {δ : M} (hPδ : ∀ u ∈ P.support, Finsupp.weight w u ≤ δ)
    {u : ι →₀ ℕ} (hu : u ∈ (P - weightedHomogeneousComponent w δ P).support) :
    Finsupp.weight w u < δ := by
  classical
  rw [mem_support_iff, AddMonoidAlgebra.coeff_sub_apply, coeff_weightedHomogeneousComponent]
    at hu
  have huδ : Finsupp.weight w u ≠ δ := fun h ↦ hu (by simp [h])
  have huP : u ∈ P.support := mem_support_iff.2 fun h ↦ hu (by simp [h])
  exact lt_of_le_of_ne (hPδ u huP) huδ

/-- **Support-weight bound after subtracting a top-weight component.** For an ordered additive
weight `Finsupp.weight w`, if every exponent `u` of `P` has weight at most `δ`, every exponent
`x` of `g j` satisfies `Finsupp.weight w x + e j = δ`, and every exponent `y` of `Q j` has
weight strictly less than `e j`, then every exponent `u` of
`(P - weightedHomogeneousComponent w δ P) + ∑ j, g j * Q j` has weight strictly less than `δ`. -/
theorem weight_sub_weightedHomogeneousComponent_add_sum_lt
    {M ι J : Type*} [AddCommMonoid M] [PartialOrder M] [AddLeftStrictMono M]
    (w : ι → M) (e : J → M)
    {P : MvPolynomial ι R} {δ : M} {g : J →₀ MvPolynomial ι R} {Q : J → MvPolynomial ι R}
    (hPδ : ∀ u ∈ P.support, Finsupp.weight w u ≤ δ)
    (hg : ∀ j ∈ g.support, ∀ x ∈ (g j).support, Finsupp.weight w x + e j = δ)
    (hQ : ∀ j ∈ g.support, ∀ y ∈ (Q j).support, Finsupp.weight w y < e j)
    {u : ι →₀ ℕ}
    (hu : u ∈ (P - weightedHomogeneousComponent w δ P + g.sum fun j q ↦ q * Q j).support) :
    Finsupp.weight w u < δ := by
  classical
  rcases Finset.mem_union.1 (support_add hu) with hu | hu
  · exact weight_sub_weightedHomogeneousComponent_lt w hPδ hu
  · -- An exponent of `g j * Q j` is a sum `x + y` with `weight w x + e j = δ` and
    -- `weight w y < e j`.
    obtain ⟨j, hj, hug⟩ := Finset.mem_biUnion.1 (support_sum hu)
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.1 (support_mul _ _ hug)
    rw [map_add, ← hg j hj x hx]
    exact add_lt_add_right (hQ j hj y hy) _

end CommRing

namespace WeightedHomogeneousSubmodule

/-- Transporting the weighted polynomial pieces along an algebra equivalence preserves the
multiplicative grading. -/
theorem gradedMonoid_map {M A : Type*} [AddCommMonoid M] [CommSemiring R]
    [Semiring A] [Algebra R A] (w : σ → M) (e : MvPolynomial σ R ≃ₐ[R] A) :
    SetLike.GradedMonoid (fun n ↦ (weightedHomogeneousSubmodule R w n).map e.toLinearMap) := by
  let := WeightedHomogeneousSubmodule.gradedMonoid (R := R) (w := w)
  exact TauCeti.GradedAlgebra.gradedMonoid_map (weightedHomogeneousSubmodule R w) e.toAlgHom

/-- An algebra equivalence transports the weighted polynomial decomposition to an internal
direct sum decomposition of its target. -/
theorem isInternal_map {M A : Type*} [AddCommMonoid M] [DecidableEq M] [CommRing R]
    [Ring A] [Algebra R A] (w : σ → M) (e : MvPolynomial σ R ≃ₐ[R] A) :
    DirectSum.IsInternal (fun n ↦ (weightedHomogeneousSubmodule R w n).map e.toLinearMap) := by
  classical
  let := MvPolynomial.weightedGradedAlgebra (R := R) (w := w)
  have hW := DirectSum.Decomposition.isInternal (weightedHomogeneousSubmodule R w)
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · exact e.toLinearMap.iSupIndep_map e.injective hW.submodule_iSupIndep
  · rw [← Submodule.map_iSup, hW.submodule_iSup_eq_top, Submodule.map_top,
      LinearMap.range_eq_top]
    exact e.surjective

/-- A ring map from integral polynomials preserves regraded weights exactly when the images
of its variables have the given degrees. The target pieces may be additive subgroups rather
than submodules. -/
theorem map_mem_iff {M A S ι : Type*} [AddCommMonoid M] [CommRing A]
    [SetLike S A] [AddSubgroupClass S A] [AddCommMonoid ι]
    (w : σ → M) (𝒜 : ι → S) [SetLike.GradedMonoid 𝒜] (r : M →+ ι)
    (f : MvPolynomial σ ℤ →+* A) :
    (∀ ⦃n⦄ ⦃p⦄, p.IsWeightedHomogeneous w n → f p ∈ 𝒜 (r n)) ↔
      ∀ i, f (X i) ∈ 𝒜 (r (w i)) := by
  refine ⟨fun h i ↦ h (isWeightedHomogeneous_X _ _ _), ?_⟩
  intro h n p hp
  have := AddSubgroupClass.zsmulMemClass (S := S) (M := A)
  have hp' := (hp.comp_weight r).aeval_mem (𝒜 := 𝒜) h
  have he : f.toIntAlgHom p = aeval (f.toIntAlgHom ∘ X) p :=
    DFunLike.congr_fun (aeval_unique f.toIntAlgHom) p
  simp only [Function.comp_def, RingHom.toIntAlgHom_apply] at he
  rw [he]
  exact hp'

end WeightedHomogeneousSubmodule

end MvPolynomial
