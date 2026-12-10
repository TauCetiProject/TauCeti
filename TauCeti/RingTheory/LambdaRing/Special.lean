/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LambdaRing.Adams
public import TauCeti.RingTheory.LambdaRing.Binomial
public import TauCeti.RingTheory.LambdaRing.LocallyConstant
public import TauCeti.RingTheory.LambdaRing.MonoidAlgebra
public import TauCeti.RingTheory.LambdaRing.Pi
public import TauCeti.RingTheory.LambdaRing.UniversalPolynomial
import TauCeti.Algebra.Polynomial.Eval.IntCast
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary

/-!
# Special λ-rings

A pre-λ structure is *special* when `λ_t 1 = 1 + t` and the operations on products and on
iterated operations are given by the universal integral polynomials of
`TauCeti.lambdaProductPoly` and `TauCeti.lambdaIterationPoly`:

```text
λⁿ (x y)  = Pₙ(λ¹ x, …, λⁿ x; λ¹ y, …, λⁿ y),
λⁿ (λᵐ x) = P_{n,m}(λ¹ x, …, λⁿᵐ x).
```

These are the identities that hold when `x` and `y` are sums of line elements. Grothendieck called
such structures *special λ-rings*, keeping *λ-ring* for what is here a pre-λ structure; in later
usage they are simply *λ-rings*. Specialness is the hypothesis under which the Adams operations
are ring homomorphisms and the γ-filtration is multiplicative, and the exterior power operations
on `K₀` of a commutative ring are its motivating example.

In a special λ-ring the Adams operations `ψⁿ`, `n ≥ 1`, are ring endomorphisms, and
`ψⁿ ∘ ψᵐ = ψⁿᵐ`. Since `ψⁿ x` is the universal Adams polynomial `TauCeti.lambdaAdamsPoly n` in the
λ-operations of `x`, the product and iteration identities reduce both statements to identities
between universal polynomials, which hold because they hold for power sums of finite multisets.

Specialness transfers along morphisms: it descends along injective morphisms and passes to the
targets of surjective ones. In particular λ-subrings and quotients by λ-ideals of special λ-rings
are special. The componentwise structure on a product of rings (`TauCeti.PreLambdaStructure.pi`)
is special exactly when every factor is; hence the pointwise structure on locally constant
functions with values in a special λ-ring is special.

For a commutative monoid `M`, the line-monomial structure on `ℤ[M]` over the binomial structure
on `ℤ` (`TauCeti.PreLambdaStructure.lineMonomial`), in which every basis monomial `[m]` is a line
element, is special. The operations on a sum of line elements are the elementary symmetric
functions of the summands (`TauCeti.PreLambdaStructure.lambda_multiset_sum_of_isLine`), so on sums
of basis monomials, whose products are again basis monomials, the identities are the defining
identities of the universal polynomials. Both sides of each identity are polynomial functions,
with rational coefficients, of the coefficient at any one monomial: they are the values at that
coefficient of the same expressions in `ℚ[X][M]`, with `X` placed at the monomial. So the
identities pass from natural to integer coefficients, one monomial at a time.

For the trivial monoid this is the binomial structure `λⁿ m = (m choose n)` on `ℤ`, which is
therefore special; it is the only special structure on `ℤ`. Consequently the pointwise binomial
structure on locally constant integer-valued functions, the target of the rank augmentation of
projective `K₀`, is special. The sum-law structure `λ_t m = (1 + t + t²)ᵐ` on `ℤ` is a pre-λ
structure that is not special. (The binomial structure on an arbitrary binomial ring is special as
well, by Elliott's theorem; that case is not treated here.)

## Main definitions

* `TauCeti.PreLambdaStructure.IsSpecial`: special pre-λ structures.
* `TauCeti.PreLambdaStructure.IsSpecial.adamsRingHom`: an Adams operation of a special λ-ring as a
  ring endomorphism.

## Main results

* `TauCeti.PreLambdaStructure.IsSpecial.of_injective` and
  `TauCeti.PreLambdaStructure.IsSpecial.of_surjective`: transport of specialness along morphisms;
  `TauCeti.PreLambdaStructure.IsSpecial.restrict` and
  `TauCeti.PreLambdaStructure.IsSpecial.quotient`: λ-subrings and quotients by λ-ideals.
* `TauCeti.PreLambdaStructure.isSpecial_pi_iff`: a product is special exactly when every factor is.
* `TauCeti.PreLambdaStructure.IsSpecial.locallyConstant`: pointwise structures on locally constant
  functions with values in a special λ-ring are special.
* `TauCeti.PreLambdaStructure.isSpecial_lineMonomial_binomial_int`: the line-monomial structure
  on the integral monoid algebra of a commutative monoid is special.
* `TauCeti.PreLambdaStructure.isSpecial_binomial_int`: the binomial structure on `ℤ` is special.
* `TauCeti.PreLambdaStructure.isSpecial_iff_eq_binomial`: it is the only special structure on `ℤ`.
* `TauCeti.PreLambdaStructure.IsSpecial.adams_mul`,
  `TauCeti.PreLambdaStructure.IsSpecial.adams_apply_one`: the Adams operations of a special λ-ring
  are multiplicative and fix `1`.
* `TauCeti.PreLambdaStructure.IsSpecial.adams_adams`: `ψⁿ (ψᵐ x) = ψⁿᵐ x`.

## References

* C. A. Weibel, *The K-book*, §II.4, 4.3–4.3.2, and pp. 93–94 for the Adams operations.
* M. F. Atiyah, D. O. Tall, *Group representations, λ-rings and the J-homomorphism*,
  Topology 8 (1969), §I.1.
* D. Yau, *Lambda-rings*, Chapter 1.
* J. Elliott, *Binomial rings, integer-valued polynomials, and λ-rings*,
  J. Pure Appl. Algebra 207 (2006).
-/

public noncomputable section

open MvPolynomial

namespace TauCeti

namespace PreLambdaStructure

variable {R S : Type*} [CommRing R] [CommRing S]
variable (Λ : PreLambdaStructure R) {Λ' : PreLambdaStructure S}

/-! ### Special structures -/

/-- A pre-λ structure is *special* if `1` is a line element, `λ_t 1 = 1 + t`, and the operations
on products and on iterated operations are given by the universal polynomials:
`λⁿ (x y) = Pₙ(λ¹ x, …, λⁿ x; λ¹ y, …, λⁿ y)` (`TauCeti.lambdaProductPoly`) and
`λⁿ (λᵐ x) = P_{n,m}(λ¹ x, …, λⁿᵐ x)` (`TauCeti.lambdaIterationPoly`). -/
structure IsSpecial : Prop where
  /-- `λ_t 1 = 1 + t`: `λⁿ 1 = 0` for `n ≥ 2`. -/
  isLine_one : Λ.IsLine 1
  /-- The product identity `λⁿ (x y) = Pₙ(λ¹ x, …, λⁿ x; λ¹ y, …, λⁿ y)`. -/
  lambda_mul (n : ℕ) (x y : R) :
    Λ.lambda n (x * y) =
      aeval (Sum.elim (fun r => Λ.lambda (r + 1) x) fun r => Λ.lambda (r + 1) y)
        (lambdaProductPoly n)
  /-- The iteration identity `λⁿ (λᵐ x) = P_{n,m}(λ¹ x, …, λⁿᵐ x)`. -/
  lambda_lambda (n m : ℕ) (x : R) :
    Λ.lambda n (Λ.lambda m x) = aeval (fun r => Λ.lambda (r + 1) x) (lambdaIterationPoly n m)

variable {Λ}

/-- The product identity is symmetric in its two arguments: if it holds for `x` and `y`, it holds
for `y` and `x`, by the symmetry of the universal product polynomial. -/
private theorem lambda_mul_comm_of {n : ℕ} {x y : R} (h : Λ.lambda n (x * y) =
    aeval (Sum.elim (fun r => Λ.lambda (r + 1) x) fun r => Λ.lambda (r + 1) y)
      (lambdaProductPoly n)) :
    Λ.lambda n (y * x) =
      aeval (Sum.elim (fun r => Λ.lambda (r + 1) y) fun r => Λ.lambda (r + 1) x)
        (lambdaProductPoly n) := by
  rw [mul_comm, h]
  conv_lhs => rw [← rename_swap_lambdaProductPoly n, aeval_rename, Sum.elim_swap]

/-- Specialness descends along injective morphisms. -/
theorem IsSpecial.of_injective (h : Λ'.IsSpecial) (f : PreLambdaHom Λ Λ')
    (hf : Function.Injective f) : Λ.IsSpecial where
  isLine_one := (isLine_iff _).2 fun n hn => hf <| by
    rw [f.map_lambda, map_one, h.isLine_one.lambda_eq_zero hn, map_zero]
  lambda_mul n x y := hf <| by rw [f.map_lambda, map_mul, h.lambda_mul, f.map_aeval_lambda_sumElim]
  lambda_lambda n m x := hf <| by
    rw [f.map_lambda, f.map_lambda, h.lambda_lambda, f.map_aeval_lambda]

/-- Specialness passes to the target of a surjective morphism. -/
theorem IsSpecial.of_surjective (h : Λ.IsSpecial) (f : PreLambdaHom Λ Λ')
    (hf : Function.Surjective f) : Λ'.IsSpecial where
  isLine_one := map_one f ▸ f.map_isLine h.isLine_one
  lambda_mul n x y := by
    obtain ⟨x, rfl⟩ := hf x
    obtain ⟨y, rfl⟩ := hf y
    rw [← map_mul, ← f.map_lambda, h.lambda_mul, f.map_aeval_lambda_sumElim]
  lambda_lambda n m x := by
    obtain ⟨x, rfl⟩ := hf x
    rw [← f.map_lambda, ← f.map_lambda, h.lambda_lambda, f.map_aeval_lambda]

/-- The restriction of a special structure to a λ-subring is special. -/
theorem IsSpecial.restrict (h : Λ.IsSpecial) {A : Subring R} (hA : Λ.IsLambdaSubring A) :
    (Λ.restrict A hA).IsSpecial :=
  h.of_injective (Λ.subtype A hA) <| by
    rw [coe_subtype]
    exact Subtype.val_injective

/-- The quotient of a special structure by a λ-ideal is special. -/
theorem IsSpecial.quotient (h : Λ.IsSpecial) {I : Ideal R} (hI : Λ.IsLambdaIdeal I) :
    (Λ.quotient I hI).IsSpecial :=
  h.of_surjective (Λ.quotientMk I hI) <| by
    rw [coe_quotientMk]
    exact Ideal.Quotient.mk_surjective

/-! ### Products -/

/-- A product of pre-λ structures is special exactly when every factor is. -/
theorem isSpecial_pi_iff {ι : Type*} {A : ι → Type*} [∀ i, CommRing (A i)]
    (Λ : ∀ i, PreLambdaStructure (A i)) :
    (PreLambdaStructure.pi Λ).IsSpecial ↔ ∀ i, (Λ i).IsSpecial := by
  classical
  refine ⟨fun h i => h.of_surjective (piEval Λ i) fun y => ⟨Function.update 0 i y, by simp⟩,
    fun h => ⟨(isLine_pi_iff Λ).2 fun i => (h i).isLine_one,
      fun n x y => funext fun i => ?_,
      fun n m x => funext fun i => ?_⟩⟩
  · rw [pi_lambda_apply, Pi.mul_apply, (h i).lambda_mul]
    simpa using ((piEval Λ i).map_aeval_lambda_sumElim x y _).symm
  · rw [pi_lambda_apply, pi_lambda_apply, (h i).lambda_lambda]
    simpa using ((piEval Λ i).map_aeval_lambda x _).symm

/-- The pointwise structure on locally constant functions with values in a special λ-ring is
special. -/
theorem IsSpecial.locallyConstant (h : Λ.IsSpecial) (X : Type*) [TopologicalSpace X] :
    (Λ.locallyConstant X).IsSpecial :=
  ((isSpecial_pi_iff fun _ : X => Λ).2 fun _ => h).of_injective
    (piLift fun x => Λ.locallyConstantEval X x)
    fun f g hfg => LocallyConstant.ext fun x => by simpa using congrFun hfg x

/-! ### The line-monomial structure on `ℤ[M]` -/

section LineMonomial

open _root_.MonoidAlgebra

variable {M : Type*} [CommMonoid M]

/- The identities of `TauCeti.PreLambdaStructure.IsSpecial` evaluate the universal polynomials
along the canonical `ℤ`-algebra structure `Ring.toIntAlgebra` of an arbitrary commutative ring. For
a monoid algebra over `ℤ` instance search would instead find the coefficientwise structure
`MonoidAlgebra.algebra`, which is equal but not reducibly so; the statements below use the former,
so that they match the identities they prove. -/
attribute [local instance 1100] Ring.toIntAlgebra

/-- In the line-monomial structure on `ℤ[M]`, the operations on a sum of basis monomials are the
elementary symmetric functions of the summands. -/
private theorem lineMonomial_lambda_multiset_sum (s : Multiset M) (k : ℕ) :
    (lineMonomial (binomial ℤ) M).lambda k (s.map (of ℤ M)).sum = (s.map (of ℤ M)).esymm k :=
  lambda_multiset_sum_of_isLine (fun _ hl => by
    obtain ⟨m, -, rfl⟩ := Multiset.mem_map.1 hl
    exact isLine_lineMonomial_of isLine_binomial_one m) k

/-- The product identity of the line-monomial structure on sums of basis monomials: the product
of two such sums is the sum of the products of their summands. -/
private theorem lineMonomial_lambda_mul_multiset_sum (n : ℕ) (s t : Multiset M) :
    (lineMonomial (binomial ℤ) M).lambda n ((s.map (of ℤ M)).sum * (t.map (of ℤ M)).sum) =
      aeval (Sum.elim (fun r => (lineMonomial (binomial ℤ) M).lambda (r + 1) (s.map (of ℤ M)).sum)
        fun r => (lineMonomial (binomial ℤ) M).lambda (r + 1) (t.map (of ℤ M)).sum)
        (lambdaProductPoly n) := by
  simp_rw [lineMonomial_lambda_multiset_sum]
  rw [aeval_lambdaProductPoly]
  rw [← Multiset.esymm_one, ← Multiset.esymm_one, ← Multiset.esymm_one_map_mul_product,
    Multiset.esymm_one]
  refine lambda_multiset_sum_of_isLine (fun l hl => ?_) n
  obtain ⟨⟨_, _⟩, hx, rfl⟩ := Multiset.mem_map.1 hl
  obtain ⟨⟨a, -, rfl⟩, ⟨b, -, rfl⟩⟩ :=
    (Multiset.mem_product.1 hx).imp Multiset.mem_map.1 Multiset.mem_map.1
  rw [← map_mul]
  exact isLine_lineMonomial_of isLine_binomial_one _

/-- The iteration identity of the line-monomial structure on sums of basis monomials: `λᵏ` of
such a sum is the sum of the products of its `k`-element submultisets, which are again basis
monomials. -/
private theorem lineMonomial_lambda_lambda_multiset_sum (n k : ℕ) (s : Multiset M) :
    (lineMonomial (binomial ℤ) M).lambda n
        ((lineMonomial (binomial ℤ) M).lambda k (s.map (of ℤ M)).sum) =
      aeval (fun r => (lineMonomial (binomial ℤ) M).lambda (r + 1) (s.map (of ℤ M)).sum)
        (lambdaIterationPoly n k) := by
  simp_rw [lineMonomial_lambda_multiset_sum]
  rw [aeval_lambdaIterationPoly, Multiset.esymm]
  refine lambda_multiset_sum_of_isLine (fun l hl => ?_) n
  obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 hl
  obtain ⟨m, hm⟩ : w.prod ∈ MonoidHom.mrange (of ℤ M) :=
    Submonoid.multiset_prod_mem _ _ fun x hx => by
      obtain ⟨m, -, rfl⟩ :=
        Multiset.mem_map.1 (Multiset.mem_of_le (Multiset.mem_powersetCard.1 hw).1 hx)
      exact ⟨m, rfl⟩
  rw [← hm]
  exact isLine_lineMonomial_of isLine_binomial_one m

/-- A property of the elements of `ℤ[M]` that holds on sums of basis monomials, and that passes
from all natural values to all integer values of the coefficient at any monomial, holds
everywhere. -/
private theorem forall_of_multiset_sum {Q : MonoidAlgebra ℤ M → Prop}
    (h₀ : ∀ s : Multiset M, Q (s.map (of ℤ M)).sum)
    (h : ∀ w m, (∀ a : ℕ, Q (w + single m (a : ℤ))) → ∀ c : ℤ, Q (w + single m c))
    (x : MonoidAlgebra ℤ M) : Q x := by
  -- prove `Q (x + s)` for every sum `s` of monomials, adding one coefficient of `x` at a time
  suffices ∀ s : Multiset M, Q (x + (s.map (of ℤ M)).sum) by simpa using this 0
  induction x using MonoidAlgebra.induction with
  | zero => simpa using h₀
  | single_add m c x _ _ ih =>
    intro s
    rw [add_assoc, add_comm (single m c)]
    refine h _ m (fun a => ?_) c
    have hm : ((Multiset.replicate a m).map (of ℤ M)).sum = single m (a : ℤ) := by
      simp [Multiset.map_replicate, Multiset.sum_replicate, of_apply, smul_single]
    simpa [Multiset.map_add, Multiset.sum_add, hm, add_assoc] using ih (s + Multiset.replicate a m)

/-- Elements of `ℤ[M]` depending on an integer `c` agree for every `c` as soon as they agree at
the natural numbers, provided both are the values at `c` of elements of `ℚ[X][M]`. -/
private theorem eq_of_forall_natCast {u v : ℤ → MonoidAlgebra ℤ M}
    {U V : MonoidAlgebra (Polynomial ℚ) M}
    (hu : ∀ c : ℤ, lineMonomialMap M (binomialHom (Polynomial.evalRingHom (c : ℚ))) U =
      lineMonomialMap M (binomialHom (Int.castRingHom ℚ)) (u c))
    (hv : ∀ c : ℤ, lineMonomialMap M (binomialHom (Polynomial.evalRingHom (c : ℚ))) V =
      lineMonomialMap M (binomialHom (Int.castRingHom ℚ)) (v c))
    (h : ∀ a : ℕ, u a = v a) (c : ℤ) : u c = v c := by
  ext m
  refine Polynomial.eq_of_eval_intCast_of_forall_natCast (f := fun c => (u c).coeff m)
    (g := fun c => (v c).coeff m) (F := U.coeff m) (G := V.coeff m) (fun z => ?_) (fun z => ?_)
    (fun a => by rw [h a]) c
  · simpa using congrArg (·.coeff m) (hu z)
  · simpa using congrArg (·.coeff m) (hv z)

/-- Evaluating integer coefficients, viewed as constant polynomials, gives the integer
coefficients back. -/
private theorem lineMonomialMap_eval_intCast (c : ℚ) (x : MonoidAlgebra ℤ M) :
    lineMonomialMap M (binomialHom (Polynomial.evalRingHom c))
        (lineMonomialMap M (binomialHom (Int.castRingHom (Polynomial ℚ))) x) =
      lineMonomialMap M (binomialHom (Int.castRingHom ℚ)) x := by
  rw [← PreLambdaHom.comp_apply, ← lineMonomialMap_comp]
  exact congrArg (fun f => lineMonomialMap M f x) (PreLambdaHom.ext fun _ => by simp)

/-- Evaluating the polynomial coefficient `X` at the monomial `[m]` at an integer `c` gives the
coefficient `c` at `[m]`. -/
private theorem lineMonomialMap_eval_single_X (c : ℤ) (m : M) :
    lineMonomialMap M (binomialHom (Polynomial.evalRingHom (c : ℚ))) (single m Polynomial.X) =
      lineMonomialMap M (binomialHom (Int.castRingHom ℚ)) (single m c) := by
  simp

/-- The product identity of the line-monomial structure on `ℤ[M]` passes from all natural values
to all integer values of the coefficient of `x` at a monomial. -/
private theorem lineMonomial_lambda_mul_add_single (n : ℕ) (w y : MonoidAlgebra ℤ M) (m : M)
    (h : ∀ a : ℕ, (lineMonomial (binomial ℤ) M).lambda n ((w + single m (a : ℤ)) * y) =
      aeval (Sum.elim
        (fun r => (lineMonomial (binomial ℤ) M).lambda (r + 1) (w + single m (a : ℤ)))
        fun r => (lineMonomial (binomial ℤ) M).lambda (r + 1) y) (lambdaProductPoly n))
    (c : ℤ) : (lineMonomial (binomial ℤ) M).lambda n ((w + single m c) * y) =
      aeval (Sum.elim (fun r => (lineMonomial (binomial ℤ) M).lambda (r + 1) (w + single m c))
        fun r => (lineMonomial (binomial ℤ) M).lambda (r + 1) y) (lambdaProductPoly n) := by
  -- both sides are the values at `c` of the same expressions with coefficient `X` at `[m]`
  refine eq_of_forall_natCast
    (u := fun c => (lineMonomial (binomial ℤ) M).lambda n ((w + single m c) * y))
    (v := fun c => aeval
      (Sum.elim (fun r => (lineMonomial (binomial ℤ) M).lambda (r + 1) (w + single m c))
        fun r => (lineMonomial (binomial ℤ) M).lambda (r + 1) y) (lambdaProductPoly n))
    (U := (lineMonomial (binomial (Polynomial ℚ)) M).lambda n
      ((lineMonomialMap M (binomialHom (Int.castRingHom (Polynomial ℚ))) w +
        single m Polynomial.X) * lineMonomialMap M (binomialHom (Int.castRingHom _)) y))
    (V := aeval (Sum.elim (fun r => (lineMonomial (binomial (Polynomial ℚ)) M).lambda (r + 1)
        (lineMonomialMap M (binomialHom (Int.castRingHom (Polynomial ℚ))) w +
          single m Polynomial.X))
      fun r => (lineMonomial (binomial (Polynomial ℚ)) M).lambda (r + 1)
        (lineMonomialMap M (binomialHom (Int.castRingHom _)) y)) (lambdaProductPoly n))
    (fun c => ?_) (fun c => ?_) h c
  · simp only [PreLambdaHom.map_lambda, map_mul, map_add, lineMonomialMap_eval_intCast,
      lineMonomialMap_eval_single_X]
  · simp only [PreLambdaHom.map_aeval_lambda_sumElim, map_add, lineMonomialMap_eval_intCast,
      lineMonomialMap_eval_single_X]

/-- The iteration identity of the line-monomial structure on `ℤ[M]` passes from all natural values
to all integer values of the coefficient of `x` at a monomial. -/
private theorem lineMonomial_lambda_lambda_add_single (n k : ℕ) (w : MonoidAlgebra ℤ M) (m : M)
    (h : ∀ a : ℕ, (lineMonomial (binomial ℤ) M).lambda n
        ((lineMonomial (binomial ℤ) M).lambda k (w + single m (a : ℤ))) =
      aeval (fun r => (lineMonomial (binomial ℤ) M).lambda (r + 1) (w + single m (a : ℤ)))
        (lambdaIterationPoly n k))
    (c : ℤ) : (lineMonomial (binomial ℤ) M).lambda n
        ((lineMonomial (binomial ℤ) M).lambda k (w + single m c)) =
      aeval (fun r => (lineMonomial (binomial ℤ) M).lambda (r + 1) (w + single m c))
        (lambdaIterationPoly n k) := by
  -- both sides are the values at `c` of the same expressions with coefficient `X` at `[m]`
  refine eq_of_forall_natCast
    (u := fun c => (lineMonomial (binomial ℤ) M).lambda n
      ((lineMonomial (binomial ℤ) M).lambda k (w + single m c)))
    (v := fun c => aeval (fun r => (lineMonomial (binomial ℤ) M).lambda (r + 1) (w + single m c))
      (lambdaIterationPoly n k))
    (U := (lineMonomial (binomial (Polynomial ℚ)) M).lambda n
      ((lineMonomial (binomial (Polynomial ℚ)) M).lambda k
        (lineMonomialMap M (binomialHom (Int.castRingHom (Polynomial ℚ))) w +
          single m Polynomial.X)))
    (V := aeval (fun r => (lineMonomial (binomial (Polynomial ℚ)) M).lambda (r + 1)
        (lineMonomialMap M (binomialHom (Int.castRingHom (Polynomial ℚ))) w +
          single m Polynomial.X))
      (lambdaIterationPoly n k))
    (fun c => ?_) (fun c => ?_) h c
  · simp only [PreLambdaHom.map_lambda, map_add, lineMonomialMap_eval_intCast,
      lineMonomialMap_eval_single_X]
  · simp only [PreLambdaHom.map_aeval_lambda, map_add, lineMonomialMap_eval_intCast,
      lineMonomialMap_eval_single_X]

/- On sums of basis monomials, which are line elements, the identities of a special structure are
the defining identities of the universal polynomials. Both sides of each identity are polynomial
functions, with rational coefficients, of each integer coefficient of the arguments, so the
identities extend to all of `ℤ[M]`. -/
variable (M) in
/-- **The line-monomial structure on `ℤ[M]` is special**: for every commutative monoid `M`, the
line-monomial structure on `ℤ[M]` over the binomial structure on `ℤ` is special. -/
theorem isSpecial_lineMonomial_binomial_int : (lineMonomial (binomial ℤ) M).IsSpecial where
  isLine_one := map_one (of ℤ M) ▸ isLine_lineMonomial_of isLine_binomial_one 1
  lambda_mul n x y := by
    -- first for sums of monomials `y` and all `x`; then, by symmetry, for all `y`
    have hy (t : Multiset M) (x : MonoidAlgebra ℤ M) :=
      forall_of_multiset_sum (Q := fun x => (lineMonomial (binomial ℤ) M).lambda n
          (x * (t.map (of ℤ M)).sum) =
        aeval (Sum.elim (fun r => (lineMonomial (binomial ℤ) M).lambda (r + 1) x)
          fun r => (lineMonomial (binomial ℤ) M).lambda (r + 1) (t.map (of ℤ M)).sum)
          (lambdaProductPoly n))
        (fun s => lineMonomial_lambda_mul_multiset_sum n s t)
        (fun w m ha c => lineMonomial_lambda_mul_add_single n w _ m ha c) x
    refine lambda_mul_comm_of <| forall_of_multiset_sum (Q := fun y =>
        (lineMonomial (binomial ℤ) M).lambda n (y * x) =
          aeval (Sum.elim (fun r => (lineMonomial (binomial ℤ) M).lambda (r + 1) y)
            fun r => (lineMonomial (binomial ℤ) M).lambda (r + 1) x) (lambdaProductPoly n))
      (fun t => lambda_mul_comm_of (hy t x))
      (fun w m ha c => lineMonomial_lambda_mul_add_single n w x m ha c) y
  lambda_lambda n k x := forall_of_multiset_sum (Q := fun x =>
      (lineMonomial (binomial ℤ) M).lambda n ((lineMonomial (binomial ℤ) M).lambda k x) =
        aeval (fun r => (lineMonomial (binomial ℤ) M).lambda (r + 1) x) (lambdaIterationPoly n k))
    (fun s => lineMonomial_lambda_lambda_multiset_sum n k s)
    (fun w m ha c => lineMonomial_lambda_lambda_add_single n k w m ha c) x

end LineMonomial

/-! ### The binomial structure on `ℤ` -/

/-- The binomial structure on `ℤ` is special. -/
theorem isSpecial_binomial_int : (binomial ℤ).IsSpecial :=
  (isSpecial_lineMonomial_binomial_int Unit).of_injective
    (lineMonomialSingleOneHom (binomial ℤ) Unit) <| by
    rw [coe_lineMonomialSingleOneHom]
    exact _root_.MonoidAlgebra.single_right_injective

/-- The binomial structure is the only special pre-λ structure on `ℤ`: in a special structure `1`
is a line element, which forces `λⁿ m = (m choose n)`. In particular the sum-law structure
`λ_t m = (1 + t + t²)ᵐ` is not special. -/
theorem isSpecial_iff_eq_binomial {Λ : PreLambdaStructure ℤ} : Λ.IsSpecial ↔ Λ = binomial ℤ := by
  refine ⟨fun h => ?_, fun h => h ▸ isSpecial_binomial_int⟩
  ext n m
  simpa using lambda_intCast_of_isLine_one h.isLine_one n m

/-! ### Adams operations -/

/-- In a special λ-ring the Adams operations fix the unit: `ψⁿ 1 = 1` for `n ≠ 0`, since `1` is a
line element. -/
theorem IsSpecial.adams_apply_one (h : Λ.IsSpecial) {n : ℕ} (hn : n ≠ 0) : Λ.adams n 1 = 1 := by
  rw [h.isLine_one.adams_eq_pow hn, one_pow]

/-- **The Adams operations of a special λ-ring are multiplicative**: `ψⁿ (x y) = ψⁿ x ψⁿ y`. -/
theorem IsSpecial.adams_mul (h : Λ.IsSpecial) (n : ℕ) (x y : R) :
    Λ.adams n (x * y) = Λ.adams n x * Λ.adams n y := by
  have hxy : (fun r => Λ.lambda (r + 1) (x * y)) = fun r =>
      aeval (Sum.elim (fun r => Λ.lambda (r + 1) x) fun r => Λ.lambda (r + 1) y)
        (lambdaProductPoly (r + 1)) :=
    funext fun r => h.lambda_mul (r + 1) x y
  rw [adams_eq_aeval_lambdaAdamsPoly, hxy, ← comp_aeval_apply,
    aeval_lambdaProductPoly_lambdaAdamsPoly]
  simp only [map_mul, aeval_rename, Sum.elim_comp_inl, Sum.elim_comp_inr,
    ← adams_eq_aeval_lambdaAdamsPoly]

/-- The `n`th Adams operation of a special λ-ring, for `n ≠ 0`, as a ring endomorphism. -/
def IsSpecial.adamsRingHom (h : Λ.IsSpecial) {n : ℕ} (hn : n ≠ 0) : R →+* R where
  __ := Λ.adams n
  map_one' := h.adams_apply_one hn
  map_mul' := h.adams_mul n

@[simp]
theorem IsSpecial.coe_adamsRingHom (h : Λ.IsSpecial) {n : ℕ} (hn : n ≠ 0) :
    ⇑(h.adamsRingHom hn) = Λ.adams n :=
  (rfl)

/-- **Composition of Adams operations** in a special λ-ring: `ψⁿ (ψᵐ x) = ψⁿᵐ x`. -/
theorem IsSpecial.adams_adams (h : Λ.IsSpecial) (n m : ℕ) (x : R) :
    Λ.adams n (Λ.adams m x) = Λ.adams (n * m) x := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  -- `ψⁿ (λ^(r + 1) x)` is `Nₙ` evaluated at the iteration polynomials `P_(k + 1, r + 1)`
  have hlambda (r : ℕ) : Λ.adams n (Λ.lambda (r + 1) x) = aeval (fun r => Λ.lambda (r + 1) x)
      (aeval (fun k => lambdaIterationPoly (k + 1) (r + 1)) (lambdaAdamsPoly n)) := by
    simp only [adams_eq_aeval_lambdaAdamsPoly, h.lambda_lambda, comp_aeval_apply]
  rw [adams_eq_aeval_lambdaAdamsPoly Λ m, ← h.coe_adamsRingHom hn, ← RingHom.toIntAlgHom_coe,
    comp_aeval_apply]
  simp only [RingHom.toIntAlgHom_coe, h.coe_adamsRingHom hn, hlambda]
  rw [← comp_aeval_apply, aeval_aeval_lambdaIterationPoly_lambdaAdamsPoly,
    ← adams_eq_aeval_lambdaAdamsPoly]

end PreLambdaStructure

end TauCeti
