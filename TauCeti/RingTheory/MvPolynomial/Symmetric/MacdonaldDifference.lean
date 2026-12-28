/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.FractionRing
public import TauCeti.RingTheory.MvPolynomial.Rescale
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Symmetrizer
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.MvPolynomial.Tower
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Regular.Basic
import TauCeti.Data.Nat.Choose.Basic
import TauCeti.LinearAlgebra.Lagrange
import TauCeti.RingTheory.GradedAlgebra.Basic
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Macdonald's difference operators: symmetry, the alternant form and the kernel identity

Let `R` be a commutative domain, `q t : R`, and consider the fraction field of the polynomial
ring in the variables `x₀, …, x_{N-1}` over `R`. The variables and their `q`-shifts are defined
over every commutative ring, with values in the total fraction ring of the polynomial ring. For a
set `I` of variables, `τ_I` replaces `xᵢ` by `q xᵢ` for `i ∈ I`. Macdonald's `r`-th difference
operator is
`D_N^r f = t^{r(r-1)/2} ∑_{|I| = r} (∏_{i ∈ I, j ∉ I} (t xᵢ - xⱼ) / (xᵢ - xⱼ)) τ_I f`,
a priori a rational function. We prove that it sends symmetric polynomials to symmetric
polynomials, and homogeneous symmetric polynomials to homogeneous symmetric polynomials of the
same degree, for every `q` and `t`.

We also prove Macdonald's expression of `D_N^r` through the Vandermonde alternant
`a_δ = ∏_{i < j} (xⱼ - xᵢ)` of the exponents `δ = (0, 1, …, N - 1)`. Rescaling the variables in `I`
by `t` multiplies `a_δ` by `t^{r(r-1)/2}` times the coefficient of `I`, where `r = |I|`, so
`a_δ · D_N^r f = ∑_{|I| = r} (τ_{t,I} a_δ) (τ_{q,I} f)`, with `τ_{u,I}` rescaling the variables in
`I` by `u`. For a symmetric polynomial `f = ∑ᵢ cᵢ x^{dᵢ}` this becomes
`a_δ · D_N^r f = ∑ᵢ cᵢ e_r(t^j q^{dᵢ j} : j < N) a_{δ + dᵢ}`. This is the starting point for
the triangularity of `D_N^r` on the monomial symmetric polynomials, since each quotient
`a_{δ + dᵢ} / a_δ` is zero or a Schur polynomial up to sign.

Finally, we prove the kernel identity for the first operator `D_N^1 = ∑ᵢ A_i(x; t) τ_{q, xᵢ}`, whose
coefficients are `A_i(x; t) = ∏_{k ≠ i} (t xᵢ - x_k) / (xᵢ - x_k)` (that is,
`TauCeti.Macdonald.coefficient t {i}`), as an identity between values in a field `K`. Let
`x₁, …, x_N` and `y₁, …, y_M` be two families of distinct elements of `K` with `t xᵢ yⱼ ≠ 1`, and
set `S(x; y) = ∑ᵢ A_i(x; t) ∏ⱼ (1 - xᵢ yⱼ) / (1 - t xᵢ yⱼ)`. For the Cauchy kernel
`Π(x; y) = ∏_{i, j} (t xᵢ yⱼ; q)_∞ / (xᵢ yⱼ; q)_∞` of Macdonald's `(q, t)`-scalar product, the
`q`-shift of `xᵢ` multiplies `Π` by `∏ⱼ (1 - xᵢ yⱼ) / (1 - t xᵢ yⱼ)`, so `D_N^1` applied in the
variables `x` sends `Π` to `S(x; y) Π`. The identity `S(x; y) = S(y; x)` for `N = M` therefore
says that `D_N^1` acts in the same way on `Π` through either set of variables, which makes `D_N^1`
self-adjoint for the scalar product with kernel `Π`. For alphabets of different sizes it reads
`t^M (1 + (t - 1) S(x; y)) = t^N (1 + (t - 1) S(y; x))`.

## Main definitions

* `TauCeti.Macdonald.coordinate i`: the variable `xᵢ` in the total fraction ring.
* `TauCeti.Macdonald.shift q I f`: the image of `f` under `xᵢ ↦ q xᵢ` for `i ∈ I`.
* `TauCeti.Macdonald.coefficient t I`: the product `∏_{i ∈ I, j ∉ I} (t xᵢ - xⱼ) / (xᵢ - xⱼ)`.
* `TauCeti.Macdonald.difference q t r f`: the difference operator `D_N^r` applied to `f`.

## Main results

* `TauCeti.Macdonald.difference_preserves`: for a symmetric polynomial `f`, `D_N^r f` is the
  image of a symmetric polynomial.
* `TauCeti.Macdonald.difference_preserves_isHomogeneous`: for a homogeneous symmetric polynomial
  `f` of degree `d`, `D_N^r f` is the image of a homogeneous symmetric polynomial of degree `d`.
* `TauCeti.Macdonald.difference_zero`, `TauCeti.Macdonald.difference_eq_zero_of_lt`: `D_N^0` is
  the identity and `D_N^r = 0` for `r > N`.
* `TauCeti.Macdonald.algEquivOfAlgEquiv_renameEquiv_coordinate`,
  `TauCeti.Macdonald.algEquivOfAlgEquiv_renameEquiv_coefficient`,
  `TauCeti.Macdonald.algEquivOfAlgEquiv_renameEquiv_shift`: the automorphism of the total
  fraction ring that permutes the variables along `σ` sends `xᵢ` to `x_{σ i}`, and carries the
  coefficient and the shift of `I` to those of `σ I`.
* `TauCeti.Macdonald.difference_self`: `D_N^N = t^{N(N-1)/2} τ_{all}`.
* `TauCeti.Macdonald.difference_t_one_eq_sum_shift`: at `t = 1`, `D_N^r = ∑_{|I| = r} τ_I`.
* `TauCeti.Macdonald.algebraMap_rescale_alternant`: rescaling the variables in `I` by `t`
  multiplies `a_δ` by `t^{|I|(|I|-1)/2}` times the coefficient of `I`.
* `TauCeti.Macdonald.algebraMap_alternant_mul_difference`: the alternant form
  `a_δ · D_N^r f = ∑_{|I| = r} (τ_{t,I} a_δ) (τ_{q,I} f)`.
* `TauCeti.Macdonald.sum_rescale_alternant_mul_rescale`: for symmetric `f = ∑ᵢ cᵢ x^{dᵢ}` and any
  exponent vector `α`,
  `∑_{|I| = r} (τ_{t,I} a_α) (τ_{q,I} f) = ∑ᵢ cᵢ e_r(t^{α j} q^{dᵢ j}) a_{α + dᵢ}`, the counterpart
  of `TauCeti.sum_monomial_mul_alternant` for the rescalings.
* `TauCeti.Macdonald.sum_rescale_alternant`: `∑_{|I| = r} τ_{q,I} a_α = e_r(q^{α j}) a_α`.
* `TauCeti.Macdonald.algebraMap_alternant_mul_difference_sum_monomial`: for symmetric
  `f = ∑ᵢ cᵢ x^{dᵢ}`, `a_δ · D_N^r f = ∑ᵢ cᵢ e_r(t^j q^{dᵢ j} : j < N) a_{δ + dᵢ}`.
* `TauCeti.Macdonald.pow_card_mul_one_add_sub_one_mul_sum_prod_div_comm`: the kernel identity for
  alphabets of sizes `N` and `M`.
* `TauCeti.Macdonald.sum_prod_div_mul_prod_div_comm`: the kernel identity `S(x; y) = S(y; x)` for
  alphabets of the same size.

## Proof

Multiply by the Vandermonde product `V`. Each `V · coefficient t I` is a polynomial `P_I`, since
the denominators `xᵢ - xⱼ` with `i ∈ I`, `j ∉ I` divide `V` jointly, so `V · D_N^r f` is the image
of the polynomial `t^{r(r-1)/2} ∑_I P_I τ_I f`. The product `P_I` is homogeneous of degree
`N (N - 1) / 2`, because `V` is homogeneous of that degree and the cleared denominator product has
degree `|I| (N - |I|) ≤ N (N - 1) / 2`. The sum `∑_I P_I τ_I f` is divisible by each
difference `x_a - x_b`: on the diagonal `x_a = x_b`, the summands with `a` and `b` on the same side
of `I` vanish, since then `x_a - x_b` divides `P_I`, and exchanging `a` and `b` pairs the remaining
summands with opposite values, because `V` changes sign while the coefficients and the shifts are
permuted and `f` is symmetric. So `V` divides the sum, and the quotient, whose image is
`∑_I coefficient t I · τ_I f`, is symmetric because this sum is invariant under every permutation
of the variables. Multiplying by `t^{r(r-1)/2}` gives `D_N^r f`. If `f` is homogeneous of degree
`d`, every summand `P_I τ_I f` has degree `N (N - 1) / 2 + d`, so the quotient is homogeneous of
degree `d`. No hypothesis on the characteristic or on `q` and `t` is needed.

For the alternant form, write `a_α` as the antisymmetrization `TauCeti.antisymmetrization` of the
monomial `x^α`, the signed sum of its renamings along the permutations `w`. Since `f` is symmetric,
renaming the variables along `w` carries `(τ_{t,J} x^α) (τ_{q,J} f)` to
`(τ_{t,w J} (w · x^α)) (τ_{q,w J} f)`, the summand of `I = w J` for the renamed monomial, so
`∑_I (τ_{t,I} a_α) (τ_{q,I} f)` is the antisymmetrization of
`∑_J (τ_{t,J} x^α) (τ_{q,J} f) = ∑ᵢ cᵢ e_r(t^{α j} q^{dᵢ j}) x^{α + dᵢ}`.

For the kernel identity, `Lagrange.sum_prod_mul_sub_div_sub_eq_geom_sum` gives
`∑ᵢ A_i(x; t) = 1 + t + ⋯ + t^{N-1}`, and `Lagrange.prod_sub_mul_div_one_sub_mul` gives the
partial fraction expansion of `∏ⱼ (t - w yⱼ) / (1 - w yⱼ)` in `w`, whose coefficients are
expressed through the `A_j(y; t)`: for `yⱼ ≠ 0` the residue at `w = 1 / yⱼ` is
`-(t - 1) A_j(y; t) / yⱼ`. Taking `w = t xᵢ` and summing against `A_i(x; t)` writes
`t^M S(x; y)` as `t^M ∑ᵢ A_i(x; t)` plus `t - 1` times a double sum that is symmetric in `x` and
`y`, so `t^M (S(x; y) - G_N) = t^N (S(y; x) - G_M)` with `G_n = 1 + t + ⋯ + t^{n-1}`. Both kernel
identities follow from this; at `t = 0` the equal-size identity is a separate Lagrange
interpolation at `0`.

## References

* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford University Press,
  1995, Chapter VI, §3, (3.4)–(3.5), pp. 315–317; the alternant form of `D_N^r` and its action on
  monomials are the computation of the same section proving that `D_N^r` is triangular; §2 (the
  kernel `Π`) and §3, (3.11)–(3.12), pp. 315–318, for the kernel identity.
-/

public section

namespace TauCeti.Macdonald

open MvPolynomial Finset

variable {R : Type*} [CommRing R] {N : ℕ}

/-- The variable `xᵢ`, viewed in the total fraction ring of the polynomial ring. -/
noncomputable def coordinate (i : Fin N) : FractionRing (MvPolynomial (Fin N) R) :=
  algebraMap (MvPolynomial (Fin N) R) _ (X i)

/-- Unfolding `coordinate`. -/
theorem coordinate_def (i : Fin N) :
    (coordinate i : FractionRing (MvPolynomial (Fin N) R)) =
      algebraMap (MvPolynomial (Fin N) R) _ (X i) := (rfl)

/-- Distinct variables are distinct in the total fraction ring. -/
theorem coordinate_injective [Nontrivial R] : Function.Injective
    (coordinate : Fin N → FractionRing (MvPolynomial (Fin N) R)) := fun i j h ↦
  X_injective (IsFractionRing.injective (MvPolynomial (Fin N) R) _
    (by rwa [coordinate_def, coordinate_def] at h))

/-- The simultaneous `q`-shift `xᵢ ↦ q xᵢ` of the variables in `I`, with values in the total
fraction ring. -/
noncomputable def shift (q : R) (I : Finset (Fin N)) (f : MvPolynomial (Fin N) R) :
    FractionRing (MvPolynomial (Fin N) R) :=
  eval₂ (algebraMap R _)
    (fun i ↦ if i ∈ I then algebraMap R _ q * coordinate i else coordinate i) f

/-- Unfolding `shift`. -/
theorem shift_def (q : R) (I : Finset (Fin N)) (f : MvPolynomial (Fin N) R) :
    shift q I f = eval₂ (algebraMap R _)
      (fun i ↦ if i ∈ I then algebraMap R _ q * coordinate i else coordinate i) f := (rfl)

/-- A shift preserves constants. -/
@[simp]
theorem shift_C (q : R) (I : Finset (Fin N)) (a : R) :
    shift q I (C a) = algebraMap R _ a := by
  simp only [shift_def, eval₂_C]

/-- A shift scales exactly the variables indexed by `I` by `q`. -/
@[simp]
theorem shift_X (q : R) (I : Finset (Fin N)) (i : Fin N) :
    shift q I (X i) = if i ∈ I then algebraMap R _ q * coordinate i else coordinate i := by
  simp only [shift_def, eval₂_X]

/-- A shift preserves zero. -/
@[simp]
theorem shift_zero (q : R) (I : Finset (Fin N)) : shift q I 0 = 0 := by
  simp only [shift_def, eval₂_zero]

/-- A shift preserves one. -/
@[simp]
theorem shift_one (q : R) (I : Finset (Fin N)) : shift q I 1 = 1 := by
  simp only [shift_def, eval₂_one]

/-- A shift preserves addition. -/
@[simp]
theorem shift_add (q : R) (I : Finset (Fin N)) (f g : MvPolynomial (Fin N) R) :
    shift q I (f + g) = shift q I f + shift q I g := by
  simp only [shift_def, eval₂_add]

/-- A shift preserves multiplication. -/
@[simp]
theorem shift_mul (q : R) (I : Finset (Fin N)) (f g : MvPolynomial (Fin N) R) :
    shift q I (f * g) = shift q I f * shift q I g := by
  simp only [shift_def, eval₂_mul]

/-- A shift preserves powers. -/
@[simp]
theorem shift_pow (q : R) (I : Finset (Fin N)) (f : MvPolynomial (Fin N) R) (k : ℕ) :
    shift q I (f ^ k) = shift q I f ^ k := by
  simp only [shift_def, eval₂_pow]

/-- A shift preserves finite products. -/
@[simp]
theorem shift_prod {ι : Type*} (q : R) (I : Finset (Fin N)) (s : Finset ι)
    (f : ι → MvPolynomial (Fin N) R) :
    shift q I (∏ i ∈ s, f i) = ∏ i ∈ s, shift q I (f i) := by
  simp only [shift_def, eval₂_prod]

/-- A shift preserves finite sums. -/
@[simp]
theorem shift_sum {ι : Type*} (q : R) (I : Finset (Fin N)) (s : Finset ι)
    (f : ι → MvPolynomial (Fin N) R) :
    shift q I (∑ i ∈ s, f i) = ∑ i ∈ s, shift q I (f i) := by
  simp only [shift_def, eval₂_sum]

/-- The shift of a polynomial is the image of a polynomial: the rescaling of the variables by `q`
for `i ∈ I` and by `1` otherwise. -/
theorem shift_eq_algebraMap (q : R) (I : Finset (Fin N)) (f : MvPolynomial (Fin N) R) :
    shift q I f = algebraMap (MvPolynomial (Fin N) R) _
      (rescale (fun i ↦ if i ∈ I then q else 1) f) := by
  rw [rescale_eq_aeval, ← aeval_algebraMap_apply, aeval_def, shift_def]
  congr 1
  funext i
  split_ifs with h <;>
    simp [h, coordinate_def, IsScalarTower.algebraMap_apply R (MvPolynomial (Fin N) R)]

/-- With the empty set of variables, the shift is the inclusion. -/
@[simp]
theorem shift_empty (q : R) (f : MvPolynomial (Fin N) R) :
    shift q ∅ f = algebraMap (MvPolynomial (Fin N) R) _ f := by
  simp only [shift_eq_algebraMap, notMem_empty, ↓reduceIte, ← Pi.one_def, rescale_one,
    AlgHom.id_apply]

variable [IsDomain R]

/-- The cross-subset coefficient `∏_{i ∈ I, j ∉ I} (t xᵢ - xⱼ) / (xᵢ - xⱼ)`. -/
noncomputable def coefficient (t : R) (I : Finset (Fin N)) :
    FractionRing (MvPolynomial (Fin N) R) :=
  ∏ i ∈ I, ∏ j ∈ univ \ I,
    (algebraMap R _ t * coordinate i - coordinate j) / (coordinate i - coordinate j)

/-- Unfolding `coefficient`. -/
theorem coefficient_def (t : R) (I : Finset (Fin N)) :
    (coefficient t I : FractionRing (MvPolynomial (Fin N) R)) = ∏ i ∈ I, ∏ j ∈ univ \ I,
      (algebraMap R _ t * coordinate i - coordinate j) / (coordinate i - coordinate j) := (rfl)

/-- Macdonald's `r`-th difference operator
`D_N^r f = t^{r(r-1)/2} ∑_{|I| = r} coefficient t I · shift q I f`, with values in the fraction
field. -/
noncomputable def difference (q t : R) (r : ℕ) (f : MvPolynomial (Fin N) R) :
    FractionRing (MvPolynomial (Fin N) R) :=
  algebraMap R _ (t ^ (r * (r - 1) / 2)) *
    ∑ I ∈ (univ : Finset (Fin N)).powersetCard r, coefficient t I * shift q I f

/-- Unfolding `difference`. -/
theorem difference_def (q t : R) (r : ℕ) (f : MvPolynomial (Fin N) R) :
    difference q t r f = algebraMap R _ (t ^ (r * (r - 1) / 2)) *
      ∑ I ∈ (univ : Finset (Fin N)).powersetCard r, coefficient t I * shift q I f := (rfl)

/-- Macdonald difference operators send zero to zero. -/
@[simp]
theorem difference_apply_zero (q t : R) (r : ℕ) :
    difference q t r (0 : MvPolynomial (Fin N) R) = 0 := by
  simp only [difference_def, shift_zero, mul_zero, sum_const_zero]

/-- Macdonald difference operators preserve addition. -/
@[simp]
theorem difference_add (q t : R) (r : ℕ) (f g : MvPolynomial (Fin N) R) :
    difference q t r (f + g) = difference q t r f + difference q t r g := by
  simp only [difference_def, shift_add, mul_add, sum_add_distrib]

/-- Macdonald difference operators commute with multiplication by constants. -/
@[simp]
theorem difference_C_mul (q t : R) (r : ℕ) (a : R) (f : MvPolynomial (Fin N) R) :
    difference q t r (C a * f) = algebraMap R _ a * difference q t r f := by
  simp only [difference_def, shift_mul, shift_C, mul_sum]
  exact sum_congr rfl fun _ _ ↦ by ac_rfl

/-- Macdonald difference operators preserve finite sums. -/
@[simp]
theorem difference_sum {ι : Type*} (q t : R) (r : ℕ) (s : Finset ι)
    (f : ι → MvPolynomial (Fin N) R) :
    difference q t r (∑ i ∈ s, f i) = ∑ i ∈ s, difference q t r (f i) := by
  simp only [difference_def, shift_sum, mul_sum]
  rw [sum_comm]

/-- The coefficient of the empty set is one. -/
@[simp]
theorem coefficient_empty (t : R) :
    (coefficient t ∅ : FractionRing (MvPolynomial (Fin N) R)) = 1 := by
  simp [coefficient_def]

/-- The zeroth difference operator is the inclusion of polynomials. -/
@[simp]
theorem difference_zero (q t : R) (f : MvPolynomial (Fin N) R) :
    difference q t 0 f = algebraMap (MvPolynomial (Fin N) R) _ f := by
  simp [difference_def]

/-- The difference operators of order larger than the number of variables vanish. -/
@[simp]
theorem difference_eq_zero_of_lt (q t : R) {r : ℕ} (hr : N < r) (f : MvPolynomial (Fin N) R) :
    difference q t r f = 0 := by
  rw [difference_def, powersetCard_eq_empty.2 (by simpa using hr), sum_empty, mul_zero]

/-- The coefficient of the set of all variables is one. -/
@[simp]
theorem coefficient_univ (t : R) :
    (coefficient t univ : FractionRing (MvPolynomial (Fin N) R)) = 1 := by
  simp [coefficient_def]

/-- At `t = 1` every coefficient is one. -/
@[simp]
theorem coefficient_one (I : Finset (Fin N)) :
    (coefficient 1 I : FractionRing (MvPolynomial (Fin N) R)) = 1 := by
  rw [coefficient_def]
  refine prod_eq_one fun i hi ↦ prod_eq_one fun j hj ↦ ?_
  have hij : i ≠ j := fun h ↦ (mem_sdiff.1 hj).2 (h ▸ hi)
  rw [map_one, one_mul, div_self (sub_ne_zero.2 (coordinate_injective.ne hij))]

/-- At `t = 1` the operator `D_N^r` is the sum of the `q`-shifts of the sets of `r` variables. -/
theorem difference_t_one_eq_sum_shift (q : R) (r : ℕ) (f : MvPolynomial (Fin N) R) :
    difference q 1 r f = ∑ I ∈ (univ : Finset (Fin N)).powersetCard r, shift q I f := by
  simp [difference_def]

/-- The top difference operator `D_N^N` is `t^{N(N-1)/2}` times the shift of all variables. -/
theorem difference_self (q t : R) (f : MvPolynomial (Fin N) R) :
    difference q t N f = algebraMap R _ (t ^ (N * (N - 1) / 2)) * shift q univ f := by
  have h : (univ : Finset (Fin N)).powersetCard N = {univ} := by
    simpa using powersetCard_self (univ : Finset (Fin N))
  rw [difference_def, h, sum_singleton, coefficient_univ, one_mul]

/-! ### Permuting the variables in the total fraction ring

Renaming the variables along a permutation `σ` extends to the automorphism
`IsFractionRing.algEquivOfAlgEquiv (renameEquiv R σ)` of the total fraction ring over `R`. -/

omit [IsDomain R] in
/-- The automorphism of the total fraction ring induced by renaming along `σ` sends `xᵢ` to
`x_{σ i}`. -/
@[simp]
theorem algEquivOfAlgEquiv_renameEquiv_coordinate (σ : Equiv.Perm (Fin N)) (i : Fin N) :
    IsFractionRing.algEquivOfAlgEquiv (renameEquiv R σ)
      (coordinate i : FractionRing (MvPolynomial (Fin N) R)) =
        (coordinate (σ i) : FractionRing (MvPolynomial (Fin N) R)) := by
  rw [coordinate_def, IsFractionRing.algEquivOfAlgEquiv_algebraMap, renameEquiv_apply, rename_X,
    coordinate_def]

/-- The automorphism of the fraction field induced by renaming along `σ` sends the coefficient
of `I` to the coefficient of `σ I`. -/
@[simp]
theorem algEquivOfAlgEquiv_renameEquiv_coefficient (σ : Equiv.Perm (Fin N)) (t : R)
    (I : Finset (Fin N)) :
    (IsFractionRing.algEquivOfAlgEquiv (renameEquiv R σ) (coefficient t I) :
      FractionRing (MvPolynomial (Fin N) R)) = coefficient t (I.map σ.toEmbedding) := by
  simp only [coefficient_def, map_prod, map_div₀, map_sub, map_mul, AlgEquiv.commutes,
    algEquivOfAlgEquiv_renameEquiv_coordinate, prod_map, Equiv.coe_toEmbedding]
  exact prod_congr rfl fun i _ ↦ (prod_equiv σ (fun j ↦ by simp) fun j _ ↦ rfl)

omit [IsDomain R] in
/-- The automorphism of the total fraction ring induced by renaming along `σ` intertwines the
shifts of `I` and of `σ I`. -/
@[simp]
theorem algEquivOfAlgEquiv_renameEquiv_shift (σ : Equiv.Perm (Fin N)) (q : R)
    (I : Finset (Fin N)) (f : MvPolynomial (Fin N) R) :
    (IsFractionRing.algEquivOfAlgEquiv (renameEquiv R σ) (shift q I f) :
      FractionRing (MvPolynomial (Fin N) R)) = shift q (I.map σ.toEmbedding) (rename σ f) := by
  rw [shift_eq_algebraMap, shift_eq_algebraMap, IsFractionRing.algEquivOfAlgEquiv_algebraMap,
    renameEquiv_apply, rescale_rename]
  simp only [Function.comp_def, mem_map_equiv, Equiv.symm_apply_apply]

/-- For a symmetric polynomial, the sum defining the difference operator is invariant under every
permutation of the variables. -/
private theorem algEquivOfAlgEquiv_renameEquiv_sum (σ : Equiv.Perm (Fin N)) (q t : R) (r : ℕ)
    {f : MvPolynomial (Fin N) R} (hf : f.IsSymmetric) :
    IsFractionRing.algEquivOfAlgEquiv (renameEquiv R σ)
        (∑ I ∈ (univ : Finset (Fin N)).powersetCard r, coefficient t I * shift q I f) =
      ∑ I ∈ (univ : Finset (Fin N)).powersetCard r, coefficient t I * shift q I f := by
  simp only [map_sum, map_mul, algEquivOfAlgEquiv_renameEquiv_coefficient,
    algEquivOfAlgEquiv_renameEquiv_shift, hf σ]
  conv_rhs => rw [← map_univ_equiv σ, powersetCard_map, sum_map]
  simp only [RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply]

/-! ### Clearing the denominators -/

omit [IsDomain R] in
/-- If `V` is the denominator product times `W`, then the clearing polynomial of `I` times `W`
is divisible by every difference of two variables on the same side of `I`. -/
private theorem X_sub_X_dvd_clearing_mul {t : R} {I : Finset (Fin N)}
    {W : MvPolynomial (Fin N) R}
    (hW : (∏ i : Fin N, ∏ j ∈ Ioi i, (X j - X i : MvPolynomial (Fin N) R)) =
      (∏ x ∈ (univ \ I) ×ˢ I, (X x.2 - X x.1 : MvPolynomial (Fin N) R)) * W)
    {a b : Fin N} (hab : a ≠ b) (hI : a ∈ I ↔ b ∈ I) :
    X a - X b ∣ (∏ i ∈ I, ∏ j ∈ univ \ I,
      (C t * X i - X j : MvPolynomial (Fin N) R)) * W := by
  -- Adding the pair `(a, b)` to the denominator indices keeps a product of differences dividing
  -- the Vandermonde product.
  have hab' :
      ∏ x ∈ insert (a, b) ((univ \ I) ×ˢ I), (X x.2 - X x.1 : MvPolynomial (Fin N) R) ∣
        ∏ i : Fin N, ∏ j ∈ Ioi i, (X j - X i : MvPolynomial (Fin N) R) := by
    refine prod_X_sub_X_dvd_of_forall_dvd _ (fun x hx hx' ↦ ?_)
      fun x hx ↦ X_sub_X_dvd_vandermonde fun h ↦ ?_
    · simp only [mem_insert, mem_product, mem_sdiff, mem_univ, true_and, Prod.ext_iff,
        Prod.fst_swap, Prod.snd_swap] at hx hx'
      grind
    · simp only [mem_insert, mem_product, mem_sdiff, mem_univ, true_and, Prod.ext_iff] at hx
      grind
  -- The denominator product is regular, so it can be cancelled from divisibility.
  have hDreg : IsLeftRegular (∏ x ∈ (univ \ I) ×ˢ I,
      (X x.2 - X x.1 : MvPolynomial (Fin N) R)) :=
    (isRegular_vandermonde (R := R) (n := N)).left.of_dvd ⟨W, hW⟩
  rw [prod_insert (by simp only [mem_product, mem_sdiff, mem_univ, true_and]; tauto), hW] at hab'
  rw [mul_comm (X b - X a)] at hab'
  have hdvd : X b - X a ∣ W := hDreg.dvd_cancel_left.mp hab'
  rw [← neg_sub, neg_dvd]
  exact dvd_mul_of_dvd_right hdvd _

omit [IsDomain R] in
/-- The clearing product `∏_{i ∈ I, j ∉ I} (t xᵢ - xⱼ)` is homogeneous of degree
`|I| (N - |I|)`. -/
private theorem isHomogeneous_clearing_prod (t : R) (I : Finset (Fin N)) :
    (∏ i ∈ I, ∏ j ∈ univ \ I,
      (C t * X i - X j : MvPolynomial (Fin N) R)).IsHomogeneous
        (I.card * (univ \ I).card) := by
  have hfac : ∀ i ∈ I,
      (∏ j ∈ univ \ I, (C t * X i - X j : MvPolynomial (Fin N) R)).IsHomogeneous
        (univ \ I).card :=
    fun i _ => by
      simpa using IsHomogeneous.prod (univ \ I)
        (fun j => (C t * X i - X j : MvPolynomial (Fin N) R)) (fun _ => 1)
        (fun j _ => (isHomogeneous_C_mul_X t i).sub (isHomogeneous_X _ _))
  have hprod := IsHomogeneous.prod I
    (fun i => ∏ j ∈ univ \ I, (C t * X i - X j : MvPolynomial (Fin N) R))
    (fun _ => (univ \ I).card) hfac
  have hdeg : (∑ _i ∈ I, (univ \ I).card) = I.card * (univ \ I).card := by
    simp [Finset.sum_const]
  rwa [hdeg] at hprod

omit [IsDomain R] in
/-- If `V` is the denominator product times `W`, then the clearing polynomial of `I` times `W`
is homogeneous of degree `N (N - 1) / 2`. -/
private theorem isHomogeneous_clearing_mul {t : R} {I : Finset (Fin N)}
    {W : MvPolynomial (Fin N) R}
    (hW : (∏ i : Fin N, ∏ j ∈ Ioi i, (X j - X i : MvPolynomial (Fin N) R)) =
      (∏ x ∈ (univ \ I) ×ˢ I, (X x.2 - X x.1 : MvPolynomial (Fin N) R)) * W) :
    ((∏ i ∈ I, ∏ j ∈ univ \ I,
      (C t * X i - X j : MvPolynomial (Fin N) R)) * W).IsHomogeneous
        (N * (N - 1) / 2) := by
  let _ := MvPolynomial.gradedAlgebra (σ := Fin N) (R := R)
  set D : MvPolynomial (Fin N) R :=
    ∏ x ∈ (univ \ I) ×ˢ I, (X x.2 - X x.1 : MvPolynomial (Fin N) R)
  have hIcard : (univ \ I).card = N - I.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, Fintype.card_fin]
  have hscard : ((univ \ I) ×ˢ I).card = I.card * (N - I.card) := by
    rw [Finset.card_product, hIcard, mul_comm]
  have hsle : ((univ \ I) ×ˢ I).card ≤ N * (N - 1) / 2 := by
    rw [hscard]
    simpa [Nat.choose_two_right] using Nat.mul_sub_le_choose_two I.card N
  have hDhom : D.IsHomogeneous ((univ \ I) ×ˢ I).card := by
    unfold D
    simpa using IsHomogeneous.prod ((univ \ I) ×ˢ I)
      (fun x => (X x.2 - X x.1 : MvPolynomial (Fin N) R)) (fun _ => 1)
      (fun _ _ => (isHomogeneous_X _ _).sub (isHomogeneous_X _ _))
  have hDreg : IsLeftRegular D :=
    (isRegular_vandermonde (R := R) (n := N)).left.of_dvd ⟨W, hW⟩
  have hDW : D * W ∈ homogeneousSubmodule (Fin N) R
      (((univ \ I) ×ˢ I).card +
        (N * (N - 1) / 2 - ((univ \ I) ×ˢ I).card)) := by
    rw [Nat.add_sub_cancel' hsle]
    exact (mem_homogeneousSubmodule _ _).mpr (by rw [← hW]; exact isHomogeneous_vandermonde)
  have hWhom : W.IsHomogeneous (N * (N - 1) / 2 - ((univ \ I) ×ˢ I).card) :=
    (mem_homogeneousSubmodule _ _).mp <|
      TauCeti.GradedAlgebra.mem_of_mul_mem_add_of_mem_nonZeroDivisorsLeft
        (homogeneousSubmodule (Fin N) R) (i := ((univ \ I) ×ˢ I).card)
        (j := N * (N - 1) / 2 - ((univ \ I) ×ˢ I).card)
        ((mem_homogeneousSubmodule _ _).mpr hDhom) hDreg.mem_nonZeroDivisorsLeft hDW
  have hNumHom : (∏ i ∈ I, ∏ j ∈ univ \ I,
      (C t * X i - X j : MvPolynomial (Fin N) R)).IsHomogeneous
        ((univ \ I) ×ˢ I).card := by
    have h := isHomogeneous_clearing_prod t I
    rwa [hIcard, ← hscard] at h
  have hhom := hNumHom.mul hWhom
  rwa [Nat.add_sub_cancel' hsle] at hhom

/-- The Vandermonde product times the coefficient of `I` is the image of a polynomial, which is
divisible by every difference of two variables on the same side of `I` and homogeneous of degree
`N (N - 1) / 2`. -/
private theorem exists_algebraMap_eq_vandermonde_mul (t : R) (I : Finset (Fin N)) :
    ∃ P : MvPolynomial (Fin N) R,
      algebraMap _ (FractionRing (MvPolynomial (Fin N) R)) P =
        algebraMap _ _ (∏ i : Fin N, ∏ j ∈ Ioi i, (X j - X i : MvPolynomial (Fin N) R)) *
          coefficient t I ∧
      (∀ a b, a ≠ b → (a ∈ I ↔ b ∈ I) → X a - X b ∣ P) ∧
      P.IsHomogeneous (N * (N - 1) / 2) := by
  classical
  -- The denominators of the coefficient are the differences `xᵢ - xⱼ` with `(j, i)` in
  -- `(univ \ I) ×ˢ I`.
  obtain ⟨W, hW⟩ : (∏ x ∈ (univ \ I) ×ˢ I,
      (X x.2 - X x.1 : MvPolynomial (Fin N) R)) ∣
      ∏ i : Fin N, ∏ j ∈ Ioi i, (X j - X i : MvPolynomial (Fin N) R) :=
    prod_X_sub_X_dvd_of_forall_dvd _ (fun x hx hx' ↦ by simp_all)
      fun x hx ↦ X_sub_X_dvd_vandermonde fun h ↦ by simp_all
  have hDreg : IsLeftRegular (∏ x ∈ (univ \ I) ×ˢ I,
      (X x.2 - X x.1 : MvPolynomial (Fin N) R)) :=
    (isRegular_vandermonde (R := R) (n := N)).left.of_dvd ⟨W, hW⟩
  have hD : ∏ x ∈ (univ \ I) ×ˢ I, (X x.2 - X x.1 : MvPolynomial (Fin N) R) ≠ 0 :=
    hDreg.ne_zero
  refine ⟨(∏ i ∈ I, ∏ j ∈ univ \ I,
      (C t * X i - X j : MvPolynomial (Fin N) R)) * W, ?_, ?_, ?_⟩
  · have hD' := (map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial (Fin N) R)
      (FractionRing (MvPolynomial (Fin N) R)))).2 hD
    have hc : coefficient t I =
        algebraMap _ _ (∏ i ∈ I, ∏ j ∈ univ \ I, (C t * X i - X j : MvPolynomial (Fin N) R)) /
          algebraMap _ _ (∏ x ∈ (univ \ I) ×ˢ I,
            (X x.2 - X x.1 : MvPolynomial (Fin N) R)) := by
      simp only [coefficient_def, prod_product_right, map_prod, map_sub, map_mul,
        ← coordinate_def, prod_div_distrib, ← algebraMap_eq, ← IsScalarTower.algebraMap_apply]
    rw [hc, hW, map_mul, map_mul]
    field_simp
  · intro a b hab hI
    exact X_sub_X_dvd_clearing_mul hW hab hI
  · exact isHomogeneous_clearing_mul hW

/-! ### The difference operators preserve symmetric polynomials -/

/-- Renaming the variables permutes polynomials clearing the denominators of the summands of
`D_N^r f`, up to the sign of the permutation, for symmetric `f`. -/
private theorem rename_eq_sign_smul {q t : R} {f : MvPolynomial (Fin N) R} (hf : f.IsSymmetric)
    {T : Finset (Fin N) → MvPolynomial (Fin N) R}
    (hT : ∀ I, algebraMap _ (FractionRing (MvPolynomial (Fin N) R)) (T I) =
      algebraMap _ _ (∏ i : Fin N, ∏ j ∈ Ioi i, (X j - X i : MvPolynomial (Fin N) R)) *
        (coefficient t I * shift q I f))
    (σ : Equiv.Perm (Fin N)) (I : Finset (Fin N)) :
    rename σ (T I) = Equiv.Perm.sign σ • T (I.map σ.toEmbedding) := by
  apply IsFractionRing.injective (MvPolynomial (Fin N) R) (FractionRing (MvPolynomial (Fin N) R))
  rw [← renameEquiv_apply, ← IsFractionRing.algEquivOfAlgEquiv_algebraMap
    (K := FractionRing (MvPolynomial (Fin N) R)), hT]
  simp only [map_mul, IsFractionRing.algEquivOfAlgEquiv_algebraMap, renameEquiv_apply,
    rename_vandermonde, algEquivOfAlgEquiv_renameEquiv_coefficient,
    algEquivOfAlgEquiv_renameEquiv_shift, hf σ, hT, Units.smul_def, zsmul_eq_mul, map_intCast,
    mul_assoc]

/-- For symmetric `f`, the Vandermonde product divides the sum of polynomials `T I` clearing the
denominators of the summands of `D_N^r f`, if each `T I` is divisible by the differences of two
variables on the same side of `I`. -/
private theorem vandermonde_dvd_sum {q t : R} {f : MvPolynomial (Fin N) R} (hf : f.IsSymmetric)
    {T : Finset (Fin N) → MvPolynomial (Fin N) R}
    (hT : ∀ I, algebraMap _ (FractionRing (MvPolynomial (Fin N) R)) (T I) =
      algebraMap _ _ (∏ i : Fin N, ∏ j ∈ Ioi i, (X j - X i : MvPolynomial (Fin N) R)) *
        (coefficient t I * shift q I f))
    (hdvd : ∀ I a b, a ≠ b → (a ∈ I ↔ b ∈ I) → X a - X b ∣ T I) (r : ℕ) :
    ∏ i : Fin N, ∏ j ∈ Ioi i, (X j - X i : MvPolynomial (Fin N) R) ∣
      ∑ I ∈ (univ : Finset (Fin N)).powersetCard r, T I := by
  refine vandermonde_dvd_of_forall_dvd fun i j hij ↦ X_sub_X_dvd_iff.2 ?_
  -- On the diagonal `xⱼ = xᵢ` the exchange of `i` and `j` acts trivially, and it pairs off the
  -- summands with opposite values; the summands it fixes vanish there.
  have hρ : Function.update id j i ∘ Equiv.swap i j = Function.update id j i := by
    rw [Equiv.comp_swap_eq_update]
    simp [hij.ne]
  rw [map_sum]
  refine sum_involution (fun I _ ↦ I.map (Equiv.swap i j).toEmbedding) (fun I _ ↦ ?_)
    (fun I _ h hI ↦ h (X_sub_X_dvd_iff.1 (hdvd I j i hij.ne' ?_))) (fun I hI ↦ by simpa using hI)
    fun I _ ↦ by ext; simp
  · have := rename_eq_sign_smul hf hT (Equiv.swap i j) I
    rw [Equiv.Perm.sign_swap hij.ne, Units.neg_smul, one_smul] at this
    rw [← neg_neg (T (I.map _)), ← this, map_neg, rename_rename, hρ, add_neg_cancel]
  · nth_rw 1 [← hI]
    simp [mem_map_equiv]

/-- The symmetric polynomial representing `D_N^r f`, with its homogeneity when `f` is
homogeneous. -/
private theorem difference_exists (q t : R) (r : ℕ) (f : MvPolynomial (Fin N) R)
    (hf : f.IsSymmetric) :
    ∃ g : MvPolynomial (Fin N) R, g.IsSymmetric ∧
      algebraMap (MvPolynomial (Fin N) R) (FractionRing (MvPolynomial (Fin N) R)) g =
        difference q t r f ∧
      ∀ ⦃d : ℕ⦄, f.IsHomogeneous d → g.IsHomogeneous d := by
  have hinj := IsFractionRing.injective (MvPolynomial (Fin N) R)
    (FractionRing (MvPolynomial (Fin N) R))
  choose P hP hPdvd hPhom using exists_algebraMap_eq_vandermonde_mul (N := N) t
  -- The polynomials `P I * τ_I f` clear the denominators of the summands.
  have hT (I : Finset (Fin N)) : algebraMap _ (FractionRing (MvPolynomial (Fin N) R))
      (P I * rescale (fun i ↦ if i ∈ I then q else 1) f) =
        algebraMap _ _ (∏ i : Fin N, ∏ j ∈ Ioi i, (X j - X i : MvPolynomial (Fin N) R)) *
          (coefficient t I * shift q I f) := by
    rw [map_mul, hP, shift_eq_algebraMap, mul_assoc]
  obtain ⟨g, hg⟩ := vandermonde_dvd_sum hf hT
    (fun I a b hab hI ↦ dvd_mul_of_dvd_left (hPdvd I a b hab hI) _) r
  -- The quotient `g` is the sum `∑_I coefficient t I · shift q I f`.
  have hgS : algebraMap _ _ g =
      ∑ I ∈ (univ : Finset (Fin N)).powersetCard r, coefficient t I * shift q I f := by
    refine mul_left_cancel₀ ((map_ne_zero_iff _ hinj).2 vandermonde_ne_zero) ?_
    rw [← map_mul, ← hg, map_sum, mul_sum]
    exact sum_congr rfl fun I _ ↦ hT I
  have hsym : (C (t ^ (r * (r - 1) / 2)) * g).IsSymmetric := by
    refine (IsSymmetric.C _).mul fun σ ↦ hinj ?_
    rw [← renameEquiv_apply, ← IsFractionRing.algEquivOfAlgEquiv_algebraMap
      (K := FractionRing (MvPolynomial (Fin N) R)), hgS,
      algEquivOfAlgEquiv_renameEquiv_sum σ q t r hf]
  refine ⟨C (t ^ (r * (r - 1) / 2)) * g, hsym, ?_, ?_⟩
  · rw [map_mul, hgS, difference_def, ← algebraMap_eq, ← IsScalarTower.algebraMap_apply]
  · intro d hdeg
    let _ := MvPolynomial.gradedAlgebra (σ := Fin N) (R := R)
    have hsumhom : (∑ I ∈ (univ : Finset (Fin N)).powersetCard r,
        P I * rescale (fun i ↦ if i ∈ I then q else 1) f).IsHomogeneous
          (N * (N - 1) / 2 + d) :=
      IsHomogeneous.sum _ _ _ fun I _ ↦ (hPhom I).mul
        (IsWeightedHomogeneous.rescale (w := (1 : Fin N → ℕ)) hdeg
          (fun i ↦ if i ∈ I then q else 1))
    have hVg : (∏ i : Fin N, ∏ j ∈ Ioi i, (X j - X i : MvPolynomial (Fin N) R)) * g ∈
        homogeneousSubmodule (Fin N) R (N * (N - 1) / 2 + d) := by
      rw [hg.symm]
      exact (mem_homogeneousSubmodule _ _).mpr hsumhom
    have hgmem := TauCeti.GradedAlgebra.mem_of_mul_mem_add_of_mem_nonZeroDivisorsLeft
        (homogeneousSubmodule (Fin N) R) (i := N * (N - 1) / 2) (j := d)
        ((mem_homogeneousSubmodule _ _).mpr (isHomogeneous_vandermonde (R := R) (n := N)))
        (isRegular_vandermonde (R := R) (n := N)).left.mem_nonZeroDivisorsLeft hVg
    have hghom : g.IsHomogeneous d := (mem_homogeneousSubmodule _ _).mp hgmem
    simpa using (isHomogeneous_C (Fin N) (t ^ (r * (r - 1) / 2))).mul hghom

/-- **Macdonald's difference operators preserve symmetric polynomials**: for a symmetric
polynomial `f`, the rational function `D_N^r f` is the image of a symmetric polynomial. -/
theorem difference_preserves (q t : R) (r : ℕ) (f : MvPolynomial (Fin N) R)
    (hf : f.IsSymmetric) :
    ∃ g : MvPolynomial (Fin N) R, g.IsSymmetric ∧
      algebraMap (MvPolynomial (Fin N) R) (FractionRing (MvPolynomial (Fin N) R)) g =
        difference q t r f := by
  obtain ⟨g, hsym, heq, _⟩ := difference_exists q t r f hf
  exact ⟨g, hsym, heq⟩

/-- **Macdonald's difference operators preserve degree**: for a symmetric homogeneous polynomial
`f` of degree `d`, the rational function `D_N^r f` is the image of a symmetric homogeneous
polynomial of degree `d`. -/
theorem difference_preserves_isHomogeneous (q t : R) (r : ℕ) (f : MvPolynomial (Fin N) R)
    (hf : f.IsSymmetric) {d : ℕ} (hdeg : f.IsHomogeneous d) :
    ∃ g : MvPolynomial (Fin N) R, g.IsSymmetric ∧ g.IsHomogeneous d ∧
      algebraMap (MvPolynomial (Fin N) R) (FractionRing (MvPolynomial (Fin N) R)) g =
        difference q t r f := by
  obtain ⟨g, hsym, heq, hghom⟩ := difference_exists q t r f hf
  exact ⟨g, hsym, hghom hdeg, heq⟩

/-! ### The alternant form of the difference operators -/

/-- Rescaling the variables indexed by `I` by `t` multiplies the Vandermonde alternant
`a_δ = ∏_{i < j} (xⱼ - xᵢ)` by `t^{|I|(|I|-1)/2}` times the coefficient of `I`. -/
theorem algebraMap_rescale_alternant (t : R) (I : Finset (Fin N)) :
    algebraMap (MvPolynomial (Fin N) R) (FractionRing (MvPolynomial (Fin N) R))
        (rescale (fun k ↦ if k ∈ I then t else 1) (TauCeti.alternant (Fin N) R fun j ↦ j)) =
      algebraMap R _ (t ^ (#I * (#I - 1) / 2)) *
        algebraMap _ _ (TauCeti.alternant (Fin N) R fun j ↦ j) * coefficient t I := by
  have hx (i j : Fin N) (h : i ≠ j) :
      (coordinate i : FractionRing (MvPolynomial (Fin N) R)) - coordinate j ≠ 0 :=
    sub_ne_zero.2 (coordinate_injective.ne h)
  -- The factor `(t xᵢ - xⱼ) / (xᵢ - xⱼ)` of the coefficient, for `i ∈ I` and `j ∉ I`.
  set g : Fin N → Fin N → FractionRing (MvPolynomial (Fin N) R) := fun i j ↦
    if i ∈ I ∧ j ∉ I then (algebraMap R _ t * coordinate i - coordinate j) /
      (coordinate i - coordinate j) else 1
  -- Each factor of the rescaled Vandermonde product is the factor of `a_δ` times a ratio.
  have hfactor (i j : Fin N) (hij : i < j) :
      algebraMap R _ (if j ∈ I then t else 1) * coordinate j -
          algebraMap R _ (if i ∈ I then t else 1) * coordinate i =
        (coordinate j - coordinate i) *
          (g j i * g i j * if i ∈ I ∧ j ∈ I then algebraMap R _ t else 1) := by
    have h₁ := hx i j hij.ne
    have h₂ := hx j i hij.ne'
    by_cases hi : i ∈ I <;> by_cases hj : j ∈ I <;>
      simp only [g, hi, hj, not_true_eq_false, not_false_eq_true, and_self, and_true, and_false,
        ↓reduceIte, map_one, one_mul, mul_one]
    · ring
    · field_simp
      ring
    · field_simp
  -- The ratios of the pairs with exactly one index in `I` multiply to the coefficient.
  have hg : ∏ i, ∏ j ∈ Ioi i, g j i * g i j = coefficient t I := by
    have hdiag (i : Fin N) : ∏ j ∈ {i}ᶜ, g j i = ∏ j, g j i :=
      prod_subset (subset_univ _) fun j _ hj ↦ by simp_all [g]
    simp only [prod_prod_Ioi_mul_eq_prod_prod_off_diag, hdiag]
    rw [prod_comm, coefficient_def, ← prod_subset (f := fun j ↦ ∏ i, g j i) (subset_univ I)
      fun j _ hj ↦ prod_eq_one fun i _ ↦ by simp [g, hj]]
    refine prod_congr rfl fun j hj ↦ ?_
    rw [← prod_subset (f := g j) (subset_univ (univ \ I))
      fun i _ hi ↦ by simp [g, show i ∈ I by simpa using hi]]
    exact prod_congr rfl fun i hi ↦ by simp [g, hj, (mem_sdiff.1 hi).2]
  -- The pairs with both indices in `I` contribute `t ^ (|I| choose 2)`.
  have hT : ∏ i, ∏ j ∈ Ioi i, (if i ∈ I ∧ j ∈ I then algebraMap R _ t else 1) =
      (algebraMap R (FractionRing (MvPolynomial (Fin N) R)) t) ^ (#I * (#I - 1) / 2) := by
    rw [← prod_finset_product' {p : Fin N × Fin N | p.1 < p.2} univ Ioi (by simp), prod_ite]
    simp only [prod_const, one_pow, mul_one]
    rw [← Nat.choose_two_right, ← card_product_filter_lt]
    congr 2
    ext p
    simp only [mem_filter, mem_univ, true_and, mem_product]
    exact and_comm
  rw [alternant_fin_val_eq_vandermonde]
  simp only [map_prod, map_sub, rescale_X, map_mul, ← coordinate_def, ← algebraMap_eq,
    ← IsScalarTower.algebraMap_apply]
  rw [prod_congr rfl fun i _ ↦ prod_congr rfl fun j hj ↦ hfactor i j (mem_Ioi.1 hj), map_pow,
    ← hg, ← hT]
  simp only [prod_mul_distrib]
  ring

/-- **The alternant form of the difference operators**: multiplying `D_N^r f` by the Vandermonde
alternant `a_δ` gives the polynomial `∑_{|I| = r} (τ_{t,I} a_δ) (τ_{q,I} f)`, where `τ_{u,I}`
rescales the variables indexed by `I` by `u`. -/
theorem algebraMap_alternant_mul_difference (q t : R) (r : ℕ) (f : MvPolynomial (Fin N) R) :
    algebraMap (MvPolynomial (Fin N) R) (FractionRing (MvPolynomial (Fin N) R))
        (TauCeti.alternant (Fin N) R fun j ↦ j) * difference q t r f =
      algebraMap (MvPolynomial (Fin N) R) _ (∑ I ∈ (univ : Finset (Fin N)).powersetCard r,
        rescale (fun k ↦ if k ∈ I then t else 1) (TauCeti.alternant (Fin N) R fun j ↦ j) *
          rescale (fun k ↦ if k ∈ I then q else 1) f) := by
  simp only [difference_def, map_sum, mul_sum]
  refine sum_congr rfl fun I hI ↦ ?_
  rw [map_mul, algebraMap_rescale_alternant, (mem_powersetCard.1 hI).2, shift_eq_algebraMap]
  ring

section AlternantForm

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

omit [IsDomain R] in
/-- For symmetric `f`, renaming the variables along `w` commutes with the sum
`∑_{|I| = r} (τ_{t,I} g) (τ_{q,I} f)`: the renaming permutes the sets `I`. -/
private theorem sum_rescale_rename_mul_rescale {q t : R} {r : ℕ} {f : MvPolynomial σ R}
    (hf : f.IsSymmetric) (w : Equiv.Perm σ) (g : MvPolynomial σ R) :
    ∑ I ∈ (univ : Finset σ).powersetCard r,
        rescale (fun k ↦ if k ∈ I then t else 1) (rename w g) *
          rescale (fun k ↦ if k ∈ I then q else 1) f =
      rename w (∑ J ∈ (univ : Finset σ).powersetCard r,
        rescale (fun k ↦ if k ∈ J then t else 1) g *
          rescale (fun k ↦ if k ∈ J then q else 1) f) := by
  conv_lhs => rw [← hf w]
  conv_rhs => rw [← map_univ_equiv w.symm, powersetCard_map, sum_map]
  simp [rescale_rename, Function.comp_def, mem_map_equiv]

omit [IsDomain R] in
/-- For a symmetric polynomial `f = ∑_{i ∈ s} cᵢ x^{dᵢ}` and an exponent vector `α`, the sum
`∑_{|I| = r} (τ_{t,I} a_α) (τ_{q,I} f)`, where `τ_{u,I}` rescales the variables indexed by `I` by
`u`, is `∑_{i ∈ s} cᵢ e_r(t^{α j} q^{dᵢ j}) a_{α + dᵢ}`, with `e_r` the `r`-th elementary
symmetric function of the family indexed by the variables `j`. -/
theorem sum_rescale_alternant_mul_rescale (q t : R) (r : ℕ) (α : σ → ℕ) {ι : Type*}
    (s : Finset ι) (d : ι → σ →₀ ℕ) (c : ι → R)
    (hf : (∑ i ∈ s, monomial (d i) (c i)).IsSymmetric) :
    ∑ I ∈ (univ : Finset σ).powersetCard r,
        rescale (fun k ↦ if k ∈ I then t else 1) (TauCeti.alternant σ R α) *
          rescale (fun k ↦ if k ∈ I then q else 1) (∑ i ∈ s, monomial (d i) (c i)) =
      ∑ i ∈ s, (c i * ((univ : Finset σ).val.map fun j ↦ t ^ α j * q ^ d i j).esymm r) •
        TauCeti.alternant σ R fun j ↦ α j + d i j := by
  have halt (β : σ → ℕ) : TauCeti.alternant σ R β =
      antisymmetrization σ R (monomial (Finsupp.equivFunOnFinite.symm β) 1) := by
    rw [antisymmetrization_monomial, C_1, one_mul, Finsupp.coe_equivFunOnFinite_symm]
  -- The sum whose antisymmetrization is the left side.
  have hH : ∑ J ∈ (univ : Finset σ).powersetCard r,
      rescale (fun k ↦ if k ∈ J then t else 1) (monomial (Finsupp.equivFunOnFinite.symm α) 1) *
        rescale (fun k ↦ if k ∈ J then q else 1) (∑ i ∈ s, monomial (d i) (c i)) =
      ∑ i ∈ s, monomial (Finsupp.equivFunOnFinite.symm fun j ↦ α j + d i j)
        (c i * ((univ : Finset σ).val.map fun j ↦ t ^ α j * q ^ d i j).esymm r) := by
    simp only [map_sum, rescale_monomial, mul_sum, monomial_mul_monomial]
    rw [sum_comm]
    refine sum_congr rfl fun i _ ↦ ?_
    have hexp : Finsupp.equivFunOnFinite.symm α + d i =
        Finsupp.equivFunOnFinite.symm fun j ↦ α j + d i j := by
      ext
      simp
    rw [← map_sum, hexp, esymm_map_val, mul_sum]
    refine congrArg _ (sum_congr rfl fun J _ ↦ ?_)
    rw [Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _, Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _]
    simp only [ite_pow, one_pow, prod_ite_mem, univ_inter, prod_mul_distrib,
      Finsupp.coe_equivFunOnFinite_symm]
    ring
  -- Keep `f` folded, so that `map_sum` below does not distribute the rescalings over it.
  set f := ∑ i ∈ s, monomial (d i) (c i)
  rw [halt α, antisymmetrization_apply]
  simp only [map_sum, sum_mul, Units.smul_def, map_zsmul, smul_mul_assoc]
  rw [sum_comm]
  simp only [← smul_sum, sum_rescale_rename_mul_rescale hf, ← Units.smul_def]
  rw [← antisymmetrization_apply, hH]
  simp only [map_sum, antisymmetrization_monomial, Finsupp.coe_equivFunOnFinite_symm, smul_eq_C_mul]

omit [IsDomain R] in
/-- The sum of the `q`-rescalings of the sets of `r` variables multiplies the alternant `a_α` by
`e_r(q^{α j})`, the `r`-th elementary symmetric function of the family `q^{α j}` indexed by the
variables `j`. -/
theorem sum_rescale_alternant (q : R) (r : ℕ) (α : σ → ℕ) :
    ∑ I ∈ (univ : Finset σ).powersetCard r,
        rescale (fun k ↦ if k ∈ I then q else 1) (TauCeti.alternant σ R α) =
      ((univ : Finset σ).val.map fun j ↦ q ^ α j).esymm r • TauCeti.alternant σ R α := by
  simpa using sum_rescale_alternant_mul_rescale 1 q r α {()} (fun _ ↦ 0) (fun _ ↦ (1 : R)) (by simp)

end AlternantForm

/-- **Macdonald's difference operators on a symmetric polynomial**, in alternant form: for a
symmetric polynomial `f = ∑_{i ∈ s} cᵢ x^{dᵢ}`,
`a_δ · D_N^r f = ∑_{i ∈ s} cᵢ e_r(t^j q^{dᵢ j} : j < N) a_{δ + dᵢ}`,
where `a_δ` is the Vandermonde alternant of the exponents `δ = (0, 1, …, N - 1)` and `e_r` is the
`r`-th elementary symmetric function. -/
theorem algebraMap_alternant_mul_difference_sum_monomial (q t : R) (r : ℕ) {ι : Type*}
    (s : Finset ι) (d : ι → Fin N →₀ ℕ) (c : ι → R)
    (hf : (∑ i ∈ s, monomial (d i) (c i)).IsSymmetric) :
    algebraMap (MvPolynomial (Fin N) R) (FractionRing (MvPolynomial (Fin N) R))
        (TauCeti.alternant (Fin N) R fun j ↦ j) *
          difference q t r (∑ i ∈ s, monomial (d i) (c i)) =
      algebraMap (MvPolynomial (Fin N) R) _ (∑ i ∈ s,
        (c i * ((univ : Finset (Fin N)).val.map fun j : Fin N ↦ t ^ (j : ℕ) * q ^ d i j).esymm r) •
          TauCeti.alternant (Fin N) R fun j ↦ j + d i j) := by
  rw [algebraMap_alternant_mul_difference, sum_rescale_alternant_mul_rescale _ _ _ _ s d c hf]

end TauCeti.Macdonald

namespace TauCeti.Macdonald

/-! ### The kernel identity for the first difference operator -/

open Finset Polynomial Lagrange

variable {ι κ K : Type*} [Field K] [DecidableEq ι] [DecidableEq κ]

/-- Summing the partial fractions of `Lagrange.prod_sub_mul_div_one_sub_mul` at `w = t xᵢ` against
the coefficients `A_i(x; t)`. -/
private theorem pow_card_mul_sum_prod {s : Finset ι} {u : Finset κ} {x : ι → K} {y : κ → K}
    (hy : Set.InjOn y u) (t : K) (hxy : ∀ i ∈ s, ∀ j ∈ u, t * x i * y j ≠ 1) :
    t ^ #u * ∑ i ∈ s, (∏ k ∈ s.erase i, (t * x i - x k) / (x i - x k)) *
        ∏ j ∈ u, (1 - x i * y j) / (1 - t * x i * y j) =
      t ^ #u * ∑ i ∈ s, ∏ k ∈ s.erase i, (t * x i - x k) / (x i - x k) + (t - 1) *
        ∑ i ∈ s, ∑ j ∈ u, (∏ k ∈ s.erase i, (t * x i - x k) / (x i - x k)) *
          (∏ k ∈ u.erase j, (t * y j - y k) / (y j - y k)) *
            (t * x i * y j / (1 - t * x i * y j)) := by
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i hi ↦ ?_
  have h := prod_sub_mul_div_one_sub_mul hy t (w := t * x i) (hxy i hi)
  have h' : ∏ j ∈ u, (t - t * x i * y j) / (1 - t * x i * y j) =
      t ^ #u * ∏ j ∈ u, (1 - x i * y j) / (1 - t * x i * y j) := by
    rw [← prod_const, ← prod_mul_distrib]
    exact prod_congr rfl fun j _ ↦ by ring
  rw [h'] at h
  simp only [mul_assoc, ← mul_sum] at h ⊢
  linear_combination (∏ k ∈ s.erase i, (t * x i - x k) / (x i - x k)) * h

/-- The double sum in `pow_card_mul_sum_prod` is symmetric in the two alphabets. -/
private theorem sum_sum_comm_alphabet (s : Finset ι) (u : Finset κ) (x : ι → K) (y : κ → K)
    (t : K) :
    ∑ i ∈ s, ∑ j ∈ u, (∏ k ∈ s.erase i, (t * x i - x k) / (x i - x k)) *
        (∏ k ∈ u.erase j, (t * y j - y k) / (y j - y k)) * (t * x i * y j / (1 - t * x i * y j)) =
      ∑ j ∈ u, ∑ i ∈ s, (∏ k ∈ u.erase j, (t * y j - y k) / (y j - y k)) *
        (∏ k ∈ s.erase i, (t * x i - x k) / (x i - x k)) *
          (t * y j * x i / (1 - t * y j * x i)) := by
  rw [sum_comm]
  exact sum_congr rfl fun j _ ↦ sum_congr rfl fun i _ ↦ by ring

/-- The common form of the kernel identities: with `G_n = 1 + t + ⋯ + t^{n-1}`,
`t ^ #u (S(x; y) - G_{#s}) = t ^ #s (S(y; x) - G_{#u})`. -/
private theorem pow_card_mul_sum_prod_sub_geom_sum_comm {s : Finset ι} {u : Finset κ}
    {x : ι → K} {y : κ → K} (hx : Set.InjOn x s) (hy : Set.InjOn y u) (t : K)
    (hxy : ∀ i ∈ s, ∀ j ∈ u, t * x i * y j ≠ 1) :
    t ^ #u * (∑ i ∈ s, (∏ k ∈ s.erase i, (t * x i - x k) / (x i - x k)) *
        ∏ j ∈ u, (1 - x i * y j) / (1 - t * x i * y j) - ∑ n ∈ range #s, t ^ n) =
      t ^ #s * (∑ j ∈ u, (∏ k ∈ u.erase j, (t * y j - y k) / (y j - y k)) *
        ∏ i ∈ s, (1 - y j * x i) / (1 - t * y j * x i) - ∑ n ∈ range #u, t ^ n) := by
  have hyx (j : κ) (hj : j ∈ u) (i : ι) (hi : i ∈ s) : t * y j * x i ≠ 1 := by
    rw [mul_right_comm]
    exact hxy i hi j hj
  have h₁ := pow_card_mul_sum_prod hy t hxy
  have h₂ := pow_card_mul_sum_prod hx t hyx
  rw [sum_prod_mul_sub_div_sub_eq_geom_sum hx] at h₁
  rw [sum_prod_mul_sub_div_sub_eq_geom_sum hy] at h₂
  linear_combination h₁ - h₂ + (t - 1) * sum_sum_comm_alphabet s u x y t

/-- **Macdonald's kernel identity for alphabets of different sizes.** For distinct `x i`, `i ∈ s`,
distinct `y j`, `j ∈ u`, and `t xᵢ yⱼ ≠ 1`, write
`S(x; y) = ∑ᵢ A_i(x; t) ∏ⱼ (1 - xᵢ yⱼ) / (1 - t xᵢ yⱼ)` with
`A_i(x; t) = ∏_{k ≠ i} (t xᵢ - x_k) / (xᵢ - x_k)`. Then
`t ^ #u (1 + (t - 1) S(x; y)) = t ^ #s (1 + (t - 1) S(y; x))`. -/
theorem pow_card_mul_one_add_sub_one_mul_sum_prod_div_comm {s : Finset ι} {u : Finset κ}
    {x : ι → K} {y : κ → K} (hx : Set.InjOn x s) (hy : Set.InjOn y u) (t : K)
    (hxy : ∀ i ∈ s, ∀ j ∈ u, t * x i * y j ≠ 1) :
    t ^ #u * (1 + (t - 1) * ∑ i ∈ s, (∏ k ∈ s.erase i, (t * x i - x k) / (x i - x k)) *
        ∏ j ∈ u, (1 - x i * y j) / (1 - t * x i * y j)) =
      t ^ #s * (1 + (t - 1) * ∑ j ∈ u, (∏ k ∈ u.erase j, (t * y j - y k) / (y j - y k)) *
        ∏ i ∈ s, (1 - y j * x i) / (1 - t * y j * x i)) := by
  linear_combination (t - 1) * pow_card_mul_sum_prod_sub_geom_sum_comm hx hy t hxy +
    t ^ #u * geom_sum_mul t #s - t ^ #s * geom_sum_mul t #u

omit [DecidableEq κ] in
/-- The kernel sum at `t = 0` for alphabets of the same size:
`∑ᵢ ∏_{k ≠ i} (-x_k) / (xᵢ - x_k) ∏ⱼ (1 - xᵢ yⱼ) = 1 - ∏ⱼ (-yⱼ) ∏ᵢ (-xᵢ)`, by Lagrange
interpolation of `∏ⱼ (1 - yⱼ X)` at `0`. -/
private theorem sum_prod_div_mul_prod_div_zero {s : Finset ι} {u : Finset κ} {x : ι → K}
    (y : κ → K) (hx : Set.InjOn x s) (hcard : #s = #u) :
    ∑ i ∈ s, (∏ k ∈ s.erase i, (0 * x i - x k) / (x i - x k)) *
        ∏ j ∈ u, (1 - x i * y j) / (1 - 0 * x i * y j) =
      1 - (∏ j ∈ u, -y j) * ∏ i ∈ s, -x i := by
  -- Subtract the multiple of the nodal polynomial with the same top coefficient.
  have hdeg : (∏ j ∈ u, (1 - C (y j) * X) - C (∏ j ∈ u, -y j) * nodal s x).degree < #s := by
    have h := degree_prod_sub_C_prod_coeff_mul_nodal_lt (v := x) (f := fun j ↦ 1 - C (y j) * X)
      (fun j _ ↦ by compute_degree) hcard.symm
    beta_reduce at h
    rwa [show ∏ j ∈ u, (1 - C (y j) * X : K[X]).coeff 1 = ∏ j ∈ u, -y j from
      prod_congr rfl fun j _ ↦ by rw [coeff_sub, coeff_one, coeff_C_mul_X]; simp] at h
  have h := sum_aeval_basis_mul_algebraMap_eval hx hdeg (0 : K)
  simp only [coe_aeval_eq_eval, Algebra.algebraMap_self, RingHom.id_apply] at h
  have h₀ : (∏ j ∈ u, (1 - C (y j) * X) - C (∏ j ∈ u, -y j) * nodal s x).eval 0 =
      1 - (∏ j ∈ u, -y j) * ∏ i ∈ s, -x i := by
    simp [eval_prod, eval_nodal]
  rw [← h₀, ← h]
  refine sum_congr rfl fun i hi ↦ ?_
  simp only [eval_basis, eval_sub, eval_mul, eval_C, eval_nodal_at_node hi, mul_zero, sub_zero,
    eval_prod, eval_one, eval_X, zero_mul, zero_sub, div_one]
  exact congrArg _ (prod_congr rfl fun _ _ ↦ by ring)

/-- **Macdonald's kernel identity.** For alphabets of the same size, of distinct `x i`, `i ∈ s`,
and distinct `y j`, `j ∈ u`, with `t xᵢ yⱼ ≠ 1`,
`∑ᵢ A_i(x; t) ∏ⱼ (1 - xᵢ yⱼ) / (1 - t xᵢ yⱼ) = ∑ⱼ A_j(y; t) ∏ᵢ (1 - yⱼ xᵢ) / (1 - t yⱼ xᵢ)`,
where `A_i(x; t) = ∏_{k ≠ i} (t xᵢ - x_k) / (xᵢ - x_k)`. Multiplied by the Cauchy kernel `Π`,
the two sides are Macdonald's first difference operator applied to `Π` in the variables `x` and in
the variables `y`. -/
theorem sum_prod_div_mul_prod_div_comm {s : Finset ι} {u : Finset κ} {x : ι → K} {y : κ → K}
    (hx : Set.InjOn x s) (hy : Set.InjOn y u) (hcard : #s = #u) (t : K)
    (hxy : ∀ i ∈ s, ∀ j ∈ u, t * x i * y j ≠ 1) :
    ∑ i ∈ s, (∏ k ∈ s.erase i, (t * x i - x k) / (x i - x k)) *
        ∏ j ∈ u, (1 - x i * y j) / (1 - t * x i * y j) =
      ∑ j ∈ u, (∏ k ∈ u.erase j, (t * y j - y k) / (y j - y k)) *
        ∏ i ∈ s, (1 - y j * x i) / (1 - t * y j * x i) := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [sum_prod_div_mul_prod_div_zero y hx hcard, sum_prod_div_mul_prod_div_zero x hy hcard.symm,
      mul_comm]
  have h := pow_card_mul_sum_prod_sub_geom_sum_comm hx hy t hxy
  rw [← hcard] at h
  linear_combination mul_left_cancel₀ (pow_ne_zero #s ht) h

end TauCeti.Macdonald
