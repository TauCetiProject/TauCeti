/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import TauCeti.Algebra.MvPolynomial.PDeriv
public import TauCeti.RingTheory.MvPolynomial.Evaluation.Curve
import Mathlib.Algebra.MvPolynomial.Funext
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic

/-!
# Top coefficients of affine line restrictions

Restricting a multivariate polynomial to an affine line does not increase its total degree.
Its coefficient in the original top degree is the top homogeneous component evaluated at
the direction, independently of the starting point. The coefficient homomorphism may take
values in another commutative semiring, so the starting point can itself consist of polynomial
variables. This gives constant leading coefficients for generic shears.

For a polynomial homogeneous of degree `m`, the restriction to the line through `x` in the
direction `a` has degree at most `m`, with coefficient `p(a)` in degree `m`; so it has degree
exactly `m` and leading coefficient `p(a)` when `p(a) ≠ 0`. More generally, if `p` has total
degree `m` and its top homogeneous component `p_m` does not vanish at `a`, the restriction has
degree `m` and leading coefficient `p_m(a)`
(`MvPolynomial.leadingCoeff_aeval_C_add_C_mul_X_of_eval_homogeneousComponent_ne_zero`).
The derivative of the restriction is the restriction of the directional derivative
`D_a p = ∑ᵢ aᵢ ∂p/∂Xᵢ`. Over a ring, substituting `-X` into the
restriction gives the restriction in the direction `-a`
(`MvPolynomial.aeval_C_add_C_mul_X_comp_neg_X`). Mapping the coefficients of the restriction along
a ring homomorphism gives the restriction of the mapped polynomial to the mapped line
(`MvPolynomial.map_aeval_C_add_C_mul_X`).
The derivation form `derivative_aeval_C_add_C_mul_X_eq_aeval_of_derivation` also allows
algebra-valued base points and an arbitrary variable type.

In an affine space `P` with an affine coordinate map `P →ᵃ[R] (σ → R)`, the values of a polynomial
along a line `t ↦ t • v +ᵥ p` are those of a univariate polynomial of degree at most the total
degree (`MvPolynomial.exists_polynomial_eval_eq_eval_line`).

Over a domain, a polynomial that vanishes at more points of a line than its total degree
restricts to zero on the line (`MvPolynomial.aeval_C_add_C_mul_X_eq_zero_of_eval_eq_zero`), so it
vanishes on the whole line (`MvPolynomial.eval_eq_zero_of_eval_eq_zero_on_line`). This is the step
the polynomial method takes on every line, for example in Dvir's bound for Kakeya sets. Over an
infinite domain the restriction is zero exactly when the polynomial vanishes on the whole line
(`MvPolynomial.aeval_C_add_C_mul_X_eq_zero_iff`).

Restricting to lines through the origin also detects homogeneity and bounds the total degree.
Over an infinite domain, `MvPolynomial.isHomogeneous_iff_forall_eval_smul` says that `p` is
homogeneous of degree `n` exactly when `eval (a • x) p = a ^ n • eval x p` for all `a` and `x`.
Over any domain, the scalars `a` may be restricted to an infinite subset
(`MvPolynomial.isHomogeneous_of_forall_eval_smul`), for instance to the integers in
characteristic zero. Over an infinite domain, if the restriction of `p` to every line through the
origin has degree at most `d`, then `p` has total degree at most `d`
(`MvPolynomial.totalDegree_le_of_forall_natDegree_aeval_C_mul_X_le`).
-/

public section

namespace MvPolynomial

open scoped BigOperators

variable {σ R S : Type*} [CommSemiring R] [CommSemiring S]

/-- Restriction to a line through the origin sends a monomial to a monomial of its total
degree, with coefficient given by evaluation at the direction. -/
theorem aeval_C_mul_X_monomial (v : σ → R) (d : σ →₀ ℕ) (r : R) :
    aeval (fun i ↦ Polynomial.C (v i) * Polynomial.X) (monomial d r) =
      Polynomial.monomial d.degree (eval v (monomial d r)) := by
  simp only [aeval_monomial, Polynomial.algebraMap_apply, eval_monomial, Finsupp.prod,
    mul_pow, ← map_pow, Finset.prod_mul_distrib, ← map_prod,
    Finsupp.degree_apply]
  rw [Finset.prod_pow_eq_pow_sum, ← mul_assoc, ← map_mul,
    Algebra.algebraMap_self, RingHom.id_apply, Polynomial.C_mul_X_pow_eq_monomial]

/-- The coefficient of a line restriction is the homogeneous component evaluated at its
direction. -/
@[simp]
theorem coeff_aeval_C_mul_X (p : MvPolynomial σ R) (v : σ → R) (m : ℕ) :
    (aeval (fun i ↦ Polynomial.C (v i) * Polynomial.X) p).coeff m =
      eval v (homogeneousComponent m p) := by
  classical
  rw [p.as_sum]
  simp only [map_sum, Polynomial.finsetSum_coeff]
  simp only [aeval_C_mul_X_monomial, Polynomial.coeff_monomial,
    homogeneousComponent_of_mem (isHomogeneous_monomial _ _)]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  by_cases h : d.degree = m
  · simp [h]
  · simp [Ne.symm h]

/-- Evaluation of the affine-line restriction is evaluation at the corresponding point. -/
@[simp]
theorem eval_aeval_C_add_C_mul_X (p : MvPolynomial σ R) (a v : σ → R) (t : R) :
    (aeval (fun i ↦ Polynomial.C (a i) + Polynomial.C (v i) * Polynomial.X) p).eval t =
      eval (a + t • v) p := by
  have heq :
      (aeval (fun i ↦ Polynomial.C (a i) + Polynomial.C (v i) * Polynomial.X) p).eval t =
        aeval (fun i ↦ a i + v i * t) p := by
    have h := comp_aeval_apply
      (f := fun i ↦ Polynomial.C (a i) + Polynomial.C (v i) * Polynomial.X)
      (Polynomial.aeval t : Polynomial R →ₐ[R] R) p
    simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
      Algebra.algebraMap_self, RingHom.id_apply] at h
    simpa only [Polynomial.coe_aeval_eq_eval] using h
  have hpoint : (fun i ↦ a i + v i * t) = a + t • v := by
    funext i
    simp [mul_comm]
  rw [heq, aeval_eq_eval, hpoint]

/-- Evaluation of the restriction to a line through the origin is evaluation at the corresponding
point. -/
@[simp]
theorem eval_aeval_C_mul_X (p : MvPolynomial σ R) (v : σ → R) (t : R) :
    (aeval (fun i ↦ Polynomial.C (v i) * Polynomial.X) p).eval t = eval (t • v) p := by
  simpa only [Pi.zero_apply, map_zero, zero_add] using eval_aeval_C_add_C_mul_X p 0 v t

/-- Restriction to an affine line, after changing coefficients, has degree at most the original
total degree. -/
theorem natDegree_eval₂_C_add_C_mul_X_le (p : MvPolynomial σ R) (f : R →+* S)
    (a v : σ → S) :
    (eval₂Hom (Polynomial.C.comp f)
      (fun i ↦ Polynomial.C (a i) + Polynomial.C (v i) * Polynomial.X) p).natDegree ≤
        p.totalDegree := by
  simpa only [mul_one] using p.natDegree_eval₂Hom_C_comp_le f
    (fun i ↦ Polynomial.C (a i) + Polynomial.C (v i) * Polynomial.X)
    (d := 1) (fun i ↦ by simpa only [add_comm] using
      (Polynomial.natDegree_linear_le (a := v i) (b := a i)))

/-- At any degree bounding the total degree, an affine line restriction has coefficient equal
to the homogeneous component evaluated at its direction. The starting point does not enter. -/
theorem coeff_eval₂_C_add_C_mul_X_of_totalDegree_le (p : MvPolynomial σ R)
    (f : R →+* S) (a v : σ → S) {n : ℕ} (hn : p.totalDegree ≤ n) :
    (eval₂Hom (Polynomial.C.comp f)
      (fun i ↦ Polynomial.C (a i) + Polynomial.C (v i) * Polynomial.X) p).coeff n =
        eval₂ f v (homogeneousComponent n p) := by
  have h := p.coeff_eval₂Hom_C_comp_of_totalDegree_le f
    (fun i ↦ Polynomial.C (a i) + Polynomial.C (v i) * Polynomial.X)
    (d := 1) (fun i ↦ by simpa only [add_comm] using
      (Polynomial.natDegree_linear_le (a := v i) (b := a i))) Nat.one_pos hn
  rw [mul_one] at h
  refine h.trans (congrArg (fun w ↦ eval₂ f w (homogeneousComponent n p)) ?_)
  funext i
  simp

/-- The restriction of a polynomial homogeneous of degree `m` to an affine line has degree at
most `m`. -/
theorem natDegree_aeval_C_add_C_mul_X_le_of_isHomogeneous {p : MvPolynomial σ R} {m : ℕ}
    (hp : p.IsHomogeneous m) (x a : σ → R) :
    (aeval (fun i ↦ Polynomial.C (x i) + Polynomial.C (a i) * Polynomial.X) p).natDegree ≤ m := by
  simpa [aeval_def, Polynomial.algebraMap_eq] using
    (p.natDegree_eval₂_C_add_C_mul_X_le (RingHom.id R) x a).trans hp.totalDegree_le

/-- The coefficient of degree `m` of the restriction of a polynomial homogeneous of degree `m` to
the affine line through `x` in the direction `a` is `p(a)`, whatever the starting point. -/
theorem coeff_aeval_C_add_C_mul_X_of_isHomogeneous {p : MvPolynomial σ R} {m : ℕ}
    (hp : p.IsHomogeneous m) (x a : σ → R) :
    (aeval (fun i ↦ Polynomial.C (x i) + Polynomial.C (a i) * Polynomial.X) p).coeff m =
      eval a p := by
  simpa [aeval_def, Polynomial.algebraMap_eq, homogeneousComponent_eq_self hp] using
    p.coeff_eval₂_C_add_C_mul_X_of_totalDegree_le (RingHom.id R) x a hp.totalDegree_le

/-- The restriction of a polynomial homogeneous of degree `m` to an affine line in a direction `a`
with `p(a) ≠ 0` has degree exactly `m`. -/
theorem natDegree_aeval_C_add_C_mul_X_of_isHomogeneous {p : MvPolynomial σ R} {m : ℕ}
    (hp : p.IsHomogeneous m) (x : σ → R) {a : σ → R} (ha : eval a p ≠ 0) :
    (aeval (fun i ↦ Polynomial.C (x i) + Polynomial.C (a i) * Polynomial.X) p).natDegree = m :=
  Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_aeval_C_add_C_mul_X_le_of_isHomogeneous hp x a)
    (by rwa [coeff_aeval_C_add_C_mul_X_of_isHomogeneous hp])

/-- The restriction of a polynomial homogeneous of degree `m` to an affine line in a direction `a`
with `p(a) ≠ 0` has leading coefficient `p(a)`. -/
theorem leadingCoeff_aeval_C_add_C_mul_X_of_isHomogeneous {p : MvPolynomial σ R} {m : ℕ}
    (hp : p.IsHomogeneous m) (x : σ → R) {a : σ → R} (ha : eval a p ≠ 0) :
    (aeval (fun i ↦ Polynomial.C (x i) + Polynomial.C (a i) * Polynomial.X) p).leadingCoeff =
      eval a p := by
  rw [Polynomial.leadingCoeff, natDegree_aeval_C_add_C_mul_X_of_isHomogeneous hp x ha,
    coeff_aeval_C_add_C_mul_X_of_isHomogeneous hp]

/-- The restriction of `p`, of total degree `m` with top homogeneous component `p_m`, to an affine
line in a direction `a` with `p_m(a) ≠ 0` has degree exactly `m`. -/
theorem natDegree_aeval_C_add_C_mul_X_of_eval_homogeneousComponent_ne_zero (p : MvPolynomial σ R)
    (x : σ → R) {a : σ → R} (ha : eval a (homogeneousComponent p.totalDegree p) ≠ 0) :
    (aeval (fun i ↦ Polynomial.C (x i) + Polynomial.C (a i) * Polynomial.X) p).natDegree =
      p.totalDegree := by
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · simpa [aeval_def, Polynomial.algebraMap_eq] using
      p.natDegree_eval₂_C_add_C_mul_X_le (RingHom.id R) x a
  · simpa [aeval_def, Polynomial.algebraMap_eq] using
      (p.coeff_eval₂_C_add_C_mul_X_of_totalDegree_le (RingHom.id R) x a le_rfl).trans_ne ha

/-- The restriction of `p`, of total degree `m` with top homogeneous component `p_m`, to an affine
line in a direction `a` with `p_m(a) ≠ 0` has leading coefficient `p_m(a)`. -/
theorem leadingCoeff_aeval_C_add_C_mul_X_of_eval_homogeneousComponent_ne_zero
    (p : MvPolynomial σ R) (x : σ → R) {a : σ → R}
    (ha : eval a (homogeneousComponent p.totalDegree p) ≠ 0) :
    (aeval (fun i ↦ Polynomial.C (x i) + Polynomial.C (a i) * Polynomial.X) p).leadingCoeff =
      eval a (homogeneousComponent p.totalDegree p) := by
  rw [Polynomial.leadingCoeff,
    natDegree_aeval_C_add_C_mul_X_of_eval_homogeneousComponent_ne_zero p x ha]
  simpa [aeval_def, Polynomial.algebraMap_eq] using
    p.coeff_eval₂_C_add_C_mul_X_of_totalDegree_le (RingHom.id R) x a le_rfl

/-- The restriction of a polynomial homogeneous of degree `m` to an affine line in a direction `a`
with `p(a) ≠ 0` is nonzero. -/
theorem aeval_C_add_C_mul_X_ne_zero_of_isHomogeneous {p : MvPolynomial σ R} {m : ℕ}
    (hp : p.IsHomogeneous m) (x : σ → R) {a : σ → R} (ha : eval a p ≠ 0) :
    aeval (fun i ↦ Polynomial.C (x i) + Polynomial.C (a i) * Polynomial.X) p ≠ 0 :=
  Polynomial.leadingCoeff_ne_zero.1 <| by
    rwa [leadingCoeff_aeval_C_add_C_mul_X_of_isHomogeneous hp x ha]

/-- Mapping the coefficients of the restriction of `p` to the affine line through `x` in the
direction `a` along `f`, and evaluating at `z`, is evaluating the mapped polynomial at the mapped
point `f ∘ x + z • f ∘ a`. -/
theorem eval_map_aeval_C_add_C_mul_X (f : R →+* S) (p : MvPolynomial σ R) (x a : σ → R) (z : S) :
    Polynomial.eval z (Polynomial.map f
        (aeval (fun i ↦ Polynomial.C (x i) + Polynomial.C (a i) * Polynomial.X) p)) =
      eval (f ∘ x + z • f ∘ a) (map f p) := by
  rw [Polynomial.eval_map, eval_map, aeval_def, ← Polynomial.coe_eval₂RingHom, eval₂_comp_left]
  congr 1
  · ext r
    simp
  · ext i
    simp only [Function.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_add,
      Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    ring

/-- Mapping the coefficients of the restriction of `p` to the affine line through `x` in the
direction `a` along `f` gives the restriction of the mapped polynomial to the line through `f ∘ x`
in the direction `f ∘ a`. -/
theorem map_aeval_C_add_C_mul_X (f : R →+* S) (p : MvPolynomial σ R) (x a : σ → R) :
    Polynomial.map f (aeval (fun i ↦ Polynomial.C (x i) + Polynomial.C (a i) * Polynomial.X) p) =
      aeval (fun i ↦ Polynomial.C (f (x i)) + Polynomial.C (f (a i)) * Polynomial.X)
        (map f p) := by
  induction p using MvPolynomial.induction_on <;> simp_all

/-- Let `L` be a derivation sending each variable `X i` to the constant `v i`.
Along an affine line with base point in an `R`-algebra and direction `v`, the derivative of
the restriction of `p` is the restriction of `L p`. No finiteness of the variable type is needed. -/
theorem derivative_aeval_C_add_C_mul_X_eq_aeval_of_derivation
    {A : Type*} [CommSemiring A] [Algebra R A]
    (z : σ → A) (v : σ → R)
    (L : Derivation R (MvPolynomial σ R) (MvPolynomial σ R)) (hL : ∀ i, L (X i) = C (v i))
    (p : MvPolynomial σ R) :
    Polynomial.derivative (aeval (fun i ↦ Polynomial.C (z i) +
        Polynomial.C (algebraMap R A (v i)) * Polynomial.X) p) =
      aeval (fun i ↦ Polynomial.C (z i) +
        Polynomial.C (algebraMap R A (v i)) * Polynomial.X) (L p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.derivative_mul, hp, Derivation.leibniz, hL]
    simp [Polynomial.algebraMap_apply]
    ring

/-- The derivative of the restriction of `p` to the affine line through `x` in the direction `a`
is the restriction of the directional derivative `D_a p = ∑ᵢ aᵢ ∂p/∂Xᵢ` to the same line. -/
theorem derivative_aeval_C_add_C_mul_X [Fintype σ] (p : MvPolynomial σ R) (x a : σ → R) :
    Polynomial.derivative
        (aeval (fun i ↦ Polynomial.C (x i) + Polynomial.C (a i) * Polynomial.X) p) =
      aeval (fun i ↦ Polynomial.C (x i) + Polynomial.C (a i) * Polynomial.X)
        (∑ i, a i • pderiv i p) := by
  rw [derivative_aeval, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Polynomial.smul_eq_C_mul]
  ring

/-- Reversing the parameter of the restriction of `p` to the affine line through `x` in the
direction `a`, `t ↦ -t`, gives its restriction to the same line in the direction `-a`. -/
theorem aeval_C_add_C_mul_X_comp_neg_X {A : Type*} [CommRing A] (p : MvPolynomial σ A)
    (x a : σ → A) :
    (aeval (fun i ↦ Polynomial.C (x i) + Polynomial.C (a i) * Polynomial.X) p).comp
        (-Polynomial.X) =
      aeval (fun i ↦ Polynomial.C (x i) + Polynomial.C (-a i) * Polynomial.X) p := by
  rw [Polynomial.comp_eq_aeval, ← AlgHom.comp_apply, comp_aeval]
  congr 1
  ext1 i
  simp

/-- The values of a polynomial `f` along the line `t ↦ t • v +ᵥ p` of an affine space with
coordinates `φ` are those of a polynomial in `t` of degree at most `deg f`. -/
theorem exists_polynomial_eval_eq_eval_line {A V P : Type*} [CommRing A] [AddCommGroup V]
    [Module A V] [AddTorsor V P] (φ : P →ᵃ[A] (σ → A)) (p : P) (v : V) (f : MvPolynomial σ A) :
    ∃ g : Polynomial A, g.natDegree ≤ f.totalDegree ∧
      ∀ t : A, g.eval t = eval (φ (t • v +ᵥ p)) f := by
  refine ⟨aeval (fun i ↦ Polynomial.C (φ p i) + Polynomial.C (φ.linear v i) * Polynomial.X) f, ?_,
    fun t ↦ ?_⟩
  · simpa [aeval_def, Polynomial.algebraMap_eq] using
      f.natDegree_eval₂_C_add_C_mul_X_le (RingHom.id A) (φ p) (φ.linear v)
  · rw [eval_aeval_C_add_C_mul_X, AffineMap.map_vadd, map_smul, vadd_eq_add, add_comm]

section IsDomain

variable {A : Type*} [CommRing A] [IsDomain A]

/-- A polynomial over a domain that vanishes at the points `z + t • y` of an affine line for more
parameters `t` than its total degree restricts to zero on that line. -/
theorem aeval_C_add_C_mul_X_eq_zero_of_eval_eq_zero (p : MvPolynomial σ A) (z y : σ → A)
    (T : Finset A) (hT : p.totalDegree < T.card) (hzero : ∀ t ∈ T, eval (z + t • y) p = 0) :
    aeval (fun i ↦ Polynomial.C (z i) + Polynomial.C (y i) * Polynomial.X) p = 0 := by
  refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ T
    (fun t ht ↦ by rw [eval_aeval_C_add_C_mul_X]; exact hzero t ht) (lt_of_le_of_lt ?_ hT)
  simpa [aeval_def, Polynomial.algebraMap_eq] using
    natDegree_eval₂_C_add_C_mul_X_le p (RingHom.id A) z y

/-- A polynomial over a domain that vanishes at the points `z + t • y` of an affine line for more
parameters `t` than its total degree vanishes at every point of that line. -/
theorem eval_eq_zero_of_eval_eq_zero_on_line (p : MvPolynomial σ A) (z y : σ → A)
    (T : Finset A) (hT : p.totalDegree < T.card) (hzero : ∀ t ∈ T, eval (z + t • y) p = 0)
    (t : A) : eval (z + t • y) p = 0 := by
  rw [← eval_aeval_C_add_C_mul_X, p.aeval_C_add_C_mul_X_eq_zero_of_eval_eq_zero z y T hT hzero,
    Polynomial.eval_zero]

/-- Over a domain, a polynomial `p` is homogeneous of degree `n` as soon as scaling the point by
`a` scales its value by `a ^ n` for every `a` in an infinite set of scalars. -/
theorem isHomogeneous_of_forall_eval_smul (p : MvPolynomial σ A) {n : ℕ} {S : Set A}
    (hS : S.Infinite) (h : ∀ a ∈ S, ∀ x : σ → A, eval (a • x) p = a ^ n • eval x p) :
    p.IsHomogeneous n := by
  have : Infinite A := hS.to_type
  -- The restriction of `p` to the line through `x` agrees with the monomial `eval x p • t ^ n`
  -- at every `t ∈ S`, hence equals it, so its coefficient of degree `m ≠ n`, the degree-`m`
  -- component evaluated at `x`, vanishes.
  have hcomp : ∀ m ≠ n, homogeneousComponent m p = 0 := by
    intro m hm
    refine MvPolynomial.funext fun x => ?_
    have hQ : aeval (fun i ↦ Polynomial.C (x i) * Polynomial.X) p =
        Polynomial.monomial n (eval x p) :=
      Polynomial.eq_of_infinite_eval_eq _ _ <| hS.mono fun a ha => by
        simpa [smul_eq_mul, mul_comm (eval x p)] using h a ha x
    rw [map_zero, ← coeff_aeval_C_mul_X, hQ, Polynomial.coeff_monomial_of_ne _ hm]
  have hp : p = homogeneousComponent n p := by
    conv_lhs => rw [← sum_homogeneousComponent p]
    refine Finset.sum_eq_single n (fun m _ hm => hcomp m hm) fun hn => ?_
    exact homogeneousComponent_eq_zero n p (by simpa [Nat.lt_succ_iff] using hn)
  rw [hp]
  exact homogeneousComponent_isHomogeneous n p

variable [Infinite A]

/-- Over an infinite domain, the restriction of `p` to the affine line through `z` in the direction
`y` is zero exactly when `p` vanishes at every point `z + t • y` of that line. Over a finite field
with `q` elements this fails: `X ^ q - X` vanishes everywhere and restricts to `t ^ q - t` on the
line through `0` in the direction `1`. -/
theorem aeval_C_add_C_mul_X_eq_zero_iff (p : MvPolynomial σ A) (z y : σ → A) :
    aeval (fun i ↦ Polynomial.C (z i) + Polynomial.C (y i) * Polynomial.X) p = 0 ↔
      ∀ t : A, eval (z + t • y) p = 0 := by
  refine ⟨fun h t ↦ ?_, fun h ↦ Polynomial.funext fun t ↦ ?_⟩
  · rw [← eval_aeval_C_add_C_mul_X, h, Polynomial.eval_zero]
  · rw [eval_aeval_C_add_C_mul_X, h, Polynomial.eval_zero]

/-- Over an infinite domain, a polynomial whose restriction to every line through the origin has
degree at most `d` has total degree at most `d`. Over a finite field with `q` elements this fails:
`X₀ ^ q * X₁ - X₀ * X₁ ^ q` restricts to zero on every line through the origin. -/
theorem totalDegree_le_of_forall_natDegree_aeval_C_mul_X_le (p : MvPolynomial σ A) {d : ℕ}
    (h : ∀ v : σ → A, (aeval (fun i ↦ Polynomial.C (v i) * Polynomial.X) p).natDegree ≤ d) :
    p.totalDegree ≤ d := by
  -- The homogeneous components of degree above `d` vanish at every point, hence vanish; the one
  -- in the total degree of a nonzero polynomial does not.
  by_contra! hlt
  refine homogeneousComponent_totalDegree_ne_zero p (by rintro rfl; simp at hlt)
    (MvPolynomial.funext fun v => ?_)
  rw [map_zero, ← coeff_aeval_C_mul_X]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt ((h v).trans_lt hlt)

/-- Over an infinite domain, a polynomial is homogeneous of degree `n` exactly when scaling the
point by `a` scales its value by `a ^ n`. The reverse implication needs infinitely many scalars:
over a finite field with `q` elements, `X ^ q - X` vanishes everywhere without being
homogeneous. -/
theorem isHomogeneous_iff_forall_eval_smul {p : MvPolynomial σ A} {n : ℕ} :
    p.IsHomogeneous n ↔ ∀ (a : A) (x : σ → A), eval (a • x) p = a ^ n • eval x p :=
  ⟨fun hp a x => (hp.eval_smul a x).trans (smul_eq_mul _ _).symm,
    fun h => p.isHomogeneous_of_forall_eval_smul Set.infinite_univ fun a _ x => h a x⟩

end IsDomain

section Shear

variable {n : ℕ}

/-- The algebra homomorphism reading a polynomial in coordinate `i` after the shear that
adds `a j` times that coordinate to each of the other coordinates. The coefficients are
polynomials in those remaining coordinates, indexed by `i.succAbove`. -/
noncomputable def shearToPolynomial (i : Fin (n + 1)) (a : Fin n → R) :
    MvPolynomial (Fin (n + 1)) R →ₐ[R] Polynomial (MvPolynomial (Fin n) R) :=
  aeval (i.insertNth Polynomial.X
    (fun j ↦ Polynomial.C (X j) + Polynomial.C (C (a j)) * Polynomial.X))

/-- The substitution defining the sheared polynomial. -/
theorem shearToPolynomial_def (p : MvPolynomial (Fin (n + 1)) R)
    (i : Fin (n + 1)) (a : Fin n → R) :
    shearToPolynomial i a p = eval₂Hom (Polynomial.C.comp C) (i.insertNth Polynomial.X
      (fun j ↦ Polynomial.C (X j) + Polynomial.C (C (a j)) * Polynomial.X)) p :=
  (rfl)

/-- The distinguished variable becomes the univariate polynomial variable. -/
@[simp]
theorem shearToPolynomial_X (i : Fin (n + 1)) (a : Fin n → R) :
    shearToPolynomial i a (X i : MvPolynomial (Fin (n + 1)) R) = Polynomial.X := by
  simp [shearToPolynomial_def]

/-- Each remaining variable acquires its prescribed multiple of the distinguished variable. -/
@[simp]
theorem shearToPolynomial_X_succAbove (i : Fin (n + 1)) (a : Fin n → R) (j : Fin n) :
    shearToPolynomial i a (X (i.succAbove j) : MvPolynomial (Fin (n + 1)) R) =
      Polynomial.C (X j) + Polynomial.C (C (a j)) * Polynomial.X := by
  simp [shearToPolynomial_def]

/-- Evaluating the sheared polynomial in an `R`-algebra at a base tuple `y` and a height `t`
is evaluation of the original polynomial at the sheared tuple `i.insertNth t (y + a • t)`. -/
@[simp]
theorem eval₂_aeval_shearToPolynomial {A : Type*} [CommSemiring A] [Algebra R A]
    (p : MvPolynomial (Fin (n + 1)) R) (i : Fin (n + 1)) (a : Fin n → R) (y : Fin n → A) (t : A) :
    Polynomial.eval₂ (↑(aeval (R := R) y)) t (shearToPolynomial i a p) =
      aeval (i.insertNth t fun j ↦ y j + a j • t) p := by
  rw [shearToPolynomial_def, ← Polynomial.coe_eval₂RingHom, map_eval₂Hom]
  have hC :
      (Polynomial.eval₂RingHom (↑(aeval (R := R) y) : MvPolynomial (Fin n) R →+* A) t).comp
          (Polynomial.C.comp C) =
        algebraMap R A := by
    ext c
    simp
  rw [hC, aeval_def, coe_eval₂Hom]
  congr 1
  funext k
  refine Fin.succAboveCases i ?_ (fun j ↦ ?_) k
  · simp
  · simp [Algebra.smul_def]

/-- Evaluating the sheared polynomial at a base point and a height is evaluation of the
original polynomial at the sheared point. -/
@[simp]
theorem eval₂_shearToPolynomial (p : MvPolynomial (Fin (n + 1)) R)
    (i : Fin (n + 1)) (a y : Fin n → R) (t : R) :
    Polynomial.eval₂ (eval y) t (shearToPolynomial i a p) =
      eval (i.insertNth t (y + t • a)) p := by
  have heval : eval y = ↑(aeval (R := R) y) :=
    RingHom.ext fun q ↦ by simp [← aeval_eq_eval]
  rw [heval, p.eval₂_aeval_shearToPolynomial, aeval_eq_eval]
  congr 2
  funext k
  refine Fin.succAboveCases i ?_ (fun j ↦ ?_) k <;> simp [mul_comm]

private theorem shear_variables (i : Fin (n + 1)) (a : Fin n → R) :
    i.insertNth Polynomial.X
        (fun j ↦ Polynomial.C (X j) + Polynomial.C (C (a j)) * Polynomial.X) =
      (fun k ↦ Polynomial.C (i.insertNth (α := fun _ ↦ MvPolynomial (Fin n) R) 0 X k) +
        Polynomial.C (C (i.insertNth (α := fun _ ↦ R) 1 a k)) * Polynomial.X) := by
  funext k
  refine Fin.succAboveCases i ?_ (fun j ↦ ?_) k <;> simp

/-- The degree after shearing in the distinguished coordinate is bounded by the original
total degree. -/
theorem natDegree_shearToPolynomial_le (p : MvPolynomial (Fin (n + 1)) R)
    (i : Fin (n + 1)) (a : Fin n → R) :
    (shearToPolynomial i a p).natDegree ≤ p.totalDegree := by
  rw [shearToPolynomial_def, shear_variables]
  exact p.natDegree_eval₂_C_add_C_mul_X_le C _ _

/-- The coefficient in the original total degree after a shear is constant in the remaining
variables: it is the top homogeneous part evaluated at the direction `i.insertNth 1 a`,
with 1 in coordinate `i` and `a` in the remaining coordinates. -/
theorem coeff_shearToPolynomial_totalDegree (p : MvPolynomial (Fin (n + 1)) R)
    (i : Fin (n + 1)) (a : Fin n → R) :
    (shearToPolynomial i a p).coeff p.totalDegree =
      C (eval (i.insertNth 1 a) (homogeneousComponent p.totalDegree p)) := by
  rw [shearToPolynomial_def, shear_variables,
    coeff_eval₂_C_add_C_mul_X_of_totalDegree_le p C _ _ le_rfl]
  simpa only [RingHom.comp_id, eval₂_id] using
    (hom_eval₂ (homogeneousComponent p.totalDegree p) (RingHom.id R) C
      (i.insertNth 1 a)).symm

/-- A nonvanishing top homogeneous part in the shear direction makes the degree in the
distinguished coordinate equal to the original total degree. -/
theorem natDegree_shearToPolynomial_eq_of_eval_ne_zero
    (p : MvPolynomial (Fin (n + 1)) R) (i : Fin (n + 1)) (a : Fin n → R)
    (ha : eval (i.insertNth 1 a) (homogeneousComponent p.totalDegree p) ≠ 0) :
    (shearToPolynomial i a p).natDegree = p.totalDegree := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (p.natDegree_shearToPolynomial_le i a)
  simpa only [coeff_shearToPolynomial_totalDegree, ne_eq, C_eq_zero] using ha

/-- On a good shear direction the leading coefficient is the nonzero constant obtained by
evaluating the top homogeneous component. -/
theorem leadingCoeff_shearToPolynomial_of_eval_ne_zero
    (p : MvPolynomial (Fin (n + 1)) R) (i : Fin (n + 1)) (a : Fin n → R)
    (ha : eval (i.insertNth 1 a) (homogeneousComponent p.totalDegree p) ≠ 0) :
    (shearToPolynomial i a p).leadingCoeff =
      C (eval (i.insertNth 1 a) (homogeneousComponent p.totalDegree p)) := by
  rw [Polynomial.leadingCoeff, p.natDegree_shearToPolynomial_eq_of_eval_ne_zero i a ha,
    coeff_shearToPolynomial_totalDegree]

end Shear

end MvPolynomial
