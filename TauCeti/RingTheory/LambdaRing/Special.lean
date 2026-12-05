/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LambdaRing.Binomial
public import TauCeti.RingTheory.LambdaRing.LocallyConstant
public import TauCeti.RingTheory.LambdaRing.Pi
public import TauCeti.RingTheory.LambdaRing.UniversalPolynomial
import Mathlib.Algebra.Polynomial.Roots
import TauCeti.Algebra.MvPolynomial.Eval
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

Specialness transfers along morphisms: it descends along injective morphisms and passes to the
targets of surjective ones. In particular λ-subrings and quotients by λ-ideals of special λ-rings
are special. The componentwise structure on a product of rings (`TauCeti.PreLambdaStructure.pi`)
is special exactly when every factor is; hence the pointwise structure on locally constant
functions with values in a special λ-ring is special.

The binomial structure `λⁿ m = (m choose n)` on `ℤ` is special, and it is the only special
structure on `ℤ`. For a natural number `m`, `m` is the sum of `m` line elements `1`, so the
identities are the defining identities of the universal polynomials at multisets of ones; both
sides of each identity are polynomial functions of the integer arguments, with rational
coefficients, so they extend from the natural numbers to all integers. Consequently the pointwise
binomial structure on locally constant integer-valued functions, the target of the rank
augmentation of projective `K₀`, is special. The sum-law structure `λ_t m = (1 + t + t²)ᵐ` on `ℤ`
is a pre-λ structure that is not special. (The binomial structure on an arbitrary binomial ring is
special as well, by Elliott's theorem; that case is not treated here.)

## Main definitions

* `TauCeti.PreLambdaStructure.IsSpecial`: special pre-λ structures.

## Main results

* `TauCeti.PreLambdaHom.map_aeval_lambda` and `TauCeti.PreLambdaHom.map_aeval_lambda_sumElim`:
  morphisms commute with integer polynomials in the λ-operations.
* `TauCeti.PreLambdaStructure.IsSpecial.of_injective` and
  `TauCeti.PreLambdaStructure.IsSpecial.of_surjective`: transport of specialness along morphisms;
  `TauCeti.PreLambdaStructure.IsSpecial.restrict` and
  `TauCeti.PreLambdaStructure.IsSpecial.quotient`: λ-subrings and quotients by λ-ideals.
* `TauCeti.PreLambdaStructure.isSpecial_pi_iff`: a product is special exactly when every factor is.
* `TauCeti.PreLambdaStructure.IsSpecial.locallyConstant`: pointwise structures on locally constant
  functions with values in a special λ-ring are special.
* `TauCeti.PreLambdaStructure.isSpecial_binomial_int`: the binomial structure on `ℤ` is special.
* `TauCeti.PreLambdaStructure.isSpecial_iff_eq_binomial`: it is the only special structure on `ℤ`.

## References

* C. A. Weibel, *The K-book*, §II.4, 4.3–4.3.2.
* M. F. Atiyah, D. O. Tall, *Group representations, λ-rings and the J-homomorphism*,
  Topology 8 (1969), §I.1.
* D. Yau, *Lambda-rings*, Chapter 1.
* J. Elliott, *Binomial rings, integer-valued polynomials, and λ-rings*,
  J. Pure Appl. Algebra 207 (2006).
-/

public noncomputable section

open MvPolynomial

namespace TauCeti

/-! ### Morphisms and universal polynomials -/

namespace PreLambdaHom

variable {R S : Type*} [CommRing R] [CommRing S]
variable {Λ : PreLambdaStructure R} {Λ' : PreLambdaStructure S}

/-- A morphism carries an integer polynomial in the operations `λ¹ x, λ² x, …` to the same
polynomial in the operations on `f x`. -/
theorem map_aeval_lambda (f : PreLambdaHom Λ Λ') (x : R) (p : MvPolynomial ℕ ℤ) :
    f (aeval (fun r => Λ.lambda (r + 1) x) p) = aeval (fun r => Λ'.lambda (r + 1) (f x)) p := by
  rw [← f.coe_toRingHom, ← RingHom.toIntAlgHom_coe, comp_aeval_apply]
  simp

/-- A morphism carries an integer polynomial in the operations on `x` and on `y` to the same
polynomial in the operations on `f x` and on `f y`. -/
theorem map_aeval_lambda_sumElim (f : PreLambdaHom Λ Λ') (x y : R)
    (p : MvPolynomial (ℕ ⊕ ℕ) ℤ) :
    f (aeval (Sum.elim (fun r => Λ.lambda (r + 1) x) fun r => Λ.lambda (r + 1) y) p) =
      aeval (Sum.elim (fun r => Λ'.lambda (r + 1) (f x)) fun r => Λ'.lambda (r + 1) (f y)) p := by
  rw [← f.coe_toRingHom, ← RingHom.toIntAlgHom_coe, comp_aeval_apply]
  congr 1
  ext (r | r) <;> simp

end PreLambdaHom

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

/-! ### The binomial structure on `ℤ` -/

/-- The binomial coefficients of a natural number `c` are the elementary symmetric functions of
`c` ones. -/
private theorem choose_natCast_eq_esymm (c r : ℕ) :
    Ring.choose (c : ℤ) r = (Multiset.replicate c (1 : ℤ)).esymm r := by
  simp [Ring.choose_natCast]

/-- The product identity of the binomial structure at natural numbers `a` and `b`: their product
`a b` is the sum of the `a b` products of the line elements `1`. -/
private theorem choose_natCast_mul_natCast (n a b : ℕ) :
    Ring.choose ((a : ℤ) * b) n =
      aeval (Sum.elim (fun r => Ring.choose (a : ℤ) (r + 1)) fun r => Ring.choose (b : ℤ) (r + 1))
        (lambdaProductPoly n) := by
  simp_rw [choose_natCast_eq_esymm, aeval_lambdaProductPoly]
  have hab : ((Multiset.replicate a (1 : ℤ) ×ˢ Multiset.replicate b 1).map fun z => z.1 * z.2) =
      Multiset.replicate (a * b) 1 := by
    refine Multiset.eq_replicate.2 ⟨by simp, fun z hz => ?_⟩
    obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 hz
    obtain ⟨h₁, h₂⟩ := Multiset.mem_product.1 hw
    rw [Multiset.eq_of_mem_replicate h₁, Multiset.eq_of_mem_replicate h₂, mul_one]
  rw [hab, ← choose_natCast_eq_esymm, Nat.cast_mul]

/-- The iteration identity of the binomial structure at a natural number `a`: `λᵐ a` is the sum
of the `(a choose m)` products of `m` of the line elements `1`. -/
private theorem choose_choose_natCast (n m a : ℕ) :
    Ring.choose (Ring.choose (a : ℤ) m) n =
      aeval (fun r => Ring.choose (a : ℤ) (r + 1)) (lambdaIterationPoly n m) := by
  simp_rw [choose_natCast_eq_esymm, aeval_lambdaIterationPoly]
  have ha : ((Multiset.replicate a (1 : ℤ)).powersetCard m).map Multiset.prod =
      Multiset.replicate (a.choose m) 1 := by
    refine Multiset.eq_replicate.2 ⟨by simp, fun z hz => ?_⟩
    obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 hz
    obtain ⟨hwa, -⟩ := Multiset.mem_powersetCard.1 hw
    rw [Multiset.eq_replicate_card.2 fun c hc => Multiset.eq_of_mem_replicate
      (Multiset.mem_of_le hwa hc), Multiset.prod_replicate, one_pow]
  rw [ha, ← choose_natCast_eq_esymm, Multiset.esymm_replicate_one, Ring.choose_natCast,
    Ring.choose_natCast]

/-- An identity between integer-valued functions of an integer that are polynomial functions
with rational coefficients holds as soon as it holds at the natural numbers. This is how the
identities of the binomial structure extend from the natural numbers, the sums of line elements
`1`, to all integers. -/
private theorem eq_of_forall_natCast {f g : ℤ → ℤ} {F G : Polynomial ℚ}
    (hF : ∀ z : ℤ, F.eval (z : ℚ) = f z) (hG : ∀ z : ℤ, G.eval (z : ℚ) = g z)
    (h : ∀ a : ℕ, f a = g a) (x : ℤ) : f x = g x := by
  have hFG : F = G := Polynomial.eq_of_infinite_eval_eq F G <|
    (Set.infinite_range_of_injective Nat.cast_injective).mono <| by
      rintro _ ⟨a, rfl⟩
      simpa using (hF a).trans ((congrArg _ (h a)).trans (hG a).symm)
  exact_mod_cast (hF x).symm.trans (hFG ▸ hG x)

/-- Evaluation at an integer commutes with binomial coefficients of rational polynomials. -/
private theorem eval_ringChoose {P : Polynomial ℚ} {z w : ℤ} (h : P.eval (z : ℚ) = w) (k : ℕ) :
    (Ring.choose P k).eval (z : ℚ) = (Ring.choose w k : ℤ) := by
  rw [← Polynomial.coe_evalRingHom, Ring.map_choose, Polynomial.coe_evalRingHom, h,
    ← eq_intCast (Int.castRingHom ℚ) (Ring.choose w k), Ring.map_choose, eq_intCast]

/-- The value at an integer `z` of an integer polynomial evaluated at rational polynomials `G i`
is the integer polynomial evaluated at the values `G i (z)`. -/
private theorem eval_eval₂_intCastRingHom {σ : Type*} (p : MvPolynomial σ ℤ)
    (G : σ → Polynomial ℚ) (g : σ → ℤ) (z : ℤ) (hG : ∀ i, (G i).eval (z : ℚ) = g i) :
    (eval₂ (Int.castRingHom (Polynomial ℚ)) G p).eval (z : ℚ) = (aeval g p : ℤ) := by
  rw [← Polynomial.coe_evalRingHom, eval₂_comp_left, aeval_eq_eval₂_intCastRingHom]
  conv_rhs => rw [← eq_intCast (Int.castRingHom ℚ), eval₂_comp_left]
  congr 1
  · exact RingHom.ext_int _ _
  · ext i
    simp [hG]

/-- The product identity of the binomial structure on `ℤ` extends from natural numbers to all
integers in the first argument, the second being fixed. -/
private theorem choose_mul_of_natCast (n : ℕ) (v : ℤ) (h : ∀ a : ℕ, Ring.choose ((a : ℤ) * v) n =
    aeval (Sum.elim (fun r => Ring.choose (a : ℤ) (r + 1)) fun r => Ring.choose v (r + 1))
      (lambdaProductPoly n)) (u : ℤ) :
    Ring.choose (u * v) n =
      aeval (Sum.elim (fun r => Ring.choose u (r + 1)) fun r => Ring.choose v (r + 1))
        (lambdaProductPoly n) := by
  -- both sides are polynomial functions of `u`
  have hF (z : ℤ) : Polynomial.eval (z : ℚ)
      (Ring.choose (Polynomial.X * Polynomial.C (v : ℚ) : Polynomial ℚ) n) =
      (Ring.choose (z * v) n : ℤ) :=
    eval_ringChoose (by simp) n
  have hG (z : ℤ) : (eval₂ (Int.castRingHom (Polynomial ℚ))
      (Sum.elim (fun r => Ring.choose Polynomial.X (r + 1))
        fun r => Polynomial.C ((Ring.choose v (r + 1) : ℤ) : ℚ)) (lambdaProductPoly n)).eval
      (z : ℚ) = (aeval (Sum.elim (fun r => Ring.choose z (r + 1))
        fun r => Ring.choose v (r + 1)) (lambdaProductPoly n) : ℤ) := by
    refine eval_eval₂_intCastRingHom _ _ _ z fun i => ?_
    rcases i with r | r
    · exact eval_ringChoose (by simp) (r + 1)
    · simp
  exact eq_of_forall_natCast (f := fun u => Ring.choose (u * v) n) hF hG h u

/-- The product identity of the binomial structure on `ℤ` is symmetric in its two arguments. -/
private theorem choose_mul_comm {n : ℕ} {u v : ℤ} (h : Ring.choose (u * v) n =
    aeval (Sum.elim (fun r => Ring.choose u (r + 1)) fun r => Ring.choose v (r + 1))
      (lambdaProductPoly n)) :
    Ring.choose (v * u) n =
      aeval (Sum.elim (fun r => Ring.choose v (r + 1)) fun r => Ring.choose u (r + 1))
        (lambdaProductPoly n) := by
  rw [mul_comm, h]
  conv_lhs => rw [← rename_swap_lambdaProductPoly n, aeval_rename, Sum.elim_swap]

/-- The binomial structure on `ℤ` is special. -/
theorem isSpecial_binomial_int : (binomial ℤ).IsSpecial where
  isLine_one := isLine_binomial_one
  lambda_mul n x y := by
    simp only [binomial_lambda]
    -- extend from natural numbers to integers one argument at a time, using the symmetry
    exact choose_mul_of_natCast n y (fun a => choose_mul_comm <|
      choose_mul_of_natCast n a (fun b => choose_natCast_mul_natCast n b a) y) x
  lambda_lambda n m x := by
    simp only [binomial_lambda]
    -- both sides are polynomial functions of `x`
    have hF (z : ℤ) : (Ring.choose (Ring.choose (Polynomial.X : Polynomial ℚ) m) n).eval (z : ℚ) =
        (Ring.choose (Ring.choose z m) n : ℤ) :=
      eval_ringChoose (eval_ringChoose (by simp) m) n
    have hG (z : ℤ) : (eval₂ (Int.castRingHom (Polynomial ℚ))
        (fun r => Ring.choose Polynomial.X (r + 1)) (lambdaIterationPoly n m)).eval (z : ℚ) =
        (aeval (fun r => Ring.choose z (r + 1)) (lambdaIterationPoly n m) : ℤ) :=
      eval_eval₂_intCastRingHom _ _ _ z fun r => eval_ringChoose (by simp) (r + 1)
    exact eq_of_forall_natCast (f := fun u => Ring.choose (Ring.choose u m) n) hF hG
      (choose_choose_natCast n m) x

/-- The binomial structure is the only special pre-λ structure on `ℤ`: in a special structure `1`
is a line element, which forces `λⁿ m = (m choose n)`. In particular the sum-law structure
`λ_t m = (1 + t + t²)ᵐ` is not special. -/
theorem isSpecial_iff_eq_binomial {Λ : PreLambdaStructure ℤ} : Λ.IsSpecial ↔ Λ = binomial ℤ := by
  refine ⟨fun h => ?_, fun h => h ▸ isSpecial_binomial_int⟩
  ext n m
  simpa using lambda_intCast_of_isLine_one h.isLine_one n m

end PreLambdaStructure

end TauCeti
