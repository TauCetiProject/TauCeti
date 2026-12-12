/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LambdaRing.Adams
public import TauCeti.RingTheory.LambdaRing.Binomial
public import TauCeti.RingTheory.LambdaRing.LocallyConstant
public import TauCeti.RingTheory.LambdaRing.Pi
public import TauCeti.RingTheory.LambdaRing.UniversalPolynomial
import TauCeti.Algebra.MvPolynomial.Eval
import TauCeti.Algebra.Polynomial.Eval.IntCast
import TauCeti.RingTheory.Binomial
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

Multiplying by a line element `l` scales the operations of a special λ-ring:
`λⁿ (x l) = λⁿ x lⁿ`, the universal product polynomial at the one-letter alphabet `{l}`. So the
line elements of a special λ-ring are closed under products.

In a special λ-ring the Adams operations `ψⁿ`, `n ≥ 1`, are ring endomorphisms, and
`ψⁿ ∘ ψᵐ = ψⁿᵐ`. Since `ψⁿ x` is the universal Adams polynomial `TauCeti.lambdaAdamsPoly n` in the
λ-operations of `x`, the product and iteration identities reduce both statements to identities
between universal polynomials, which hold because they hold for power sums of finite multisets.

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
* `TauCeti.PreLambdaStructure.isSpecial_binomial_int`: the binomial structure on `ℤ` is special.
* `TauCeti.PreLambdaStructure.isSpecial_iff_eq_binomial`: it is the only special structure on `ℤ`.
* `TauCeti.PreLambdaStructure.IsSpecial.lambda_mul_of_isLine`,
  `TauCeti.PreLambdaStructure.IsSpecial.totalSeries_mul_of_isLine`: `λⁿ (x l) = λⁿ x lⁿ` and
  `λ_t (x l) = λ_(l t) x` for a line element `l`.
* `TauCeti.PreLambdaStructure.IsSpecial.isLine_mul`,
  `TauCeti.PreLambdaStructure.IsSpecial.isLine_pow`: products and powers of line elements are
  line elements.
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

/-- The product identity of the binomial structure at natural numbers `a` and `b`: their product
`a b` is the sum of the `a b` products of the line elements `1`. -/
private theorem choose_natCast_mul_natCast (n a b : ℕ) :
    Ring.choose ((a : ℤ) * b) n =
      aeval (Sum.elim (fun r => Ring.choose (a : ℤ) (r + 1)) fun r => Ring.choose (b : ℤ) (r + 1))
        (lambdaProductPoly n) := by
  simp_rw [Ring.choose_natCast, ← Multiset.esymm_replicate_one, aeval_lambdaProductPoly]
  have hab : ((Multiset.replicate a (1 : ℤ) ×ˢ Multiset.replicate b 1).map fun z => z.1 * z.2) =
      Multiset.replicate (a * b) 1 := by
    refine Multiset.eq_replicate.2 ⟨by simp, fun z hz => ?_⟩
    obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 hz
    obtain ⟨h₁, h₂⟩ := Multiset.mem_product.1 hw
    rw [Multiset.eq_of_mem_replicate h₁, Multiset.eq_of_mem_replicate h₂, mul_one]
  rw [hab, Multiset.esymm_replicate_one, ← Nat.cast_mul, Ring.choose_natCast]

/-- The iteration identity of the binomial structure at a natural number `a`: `λᵐ a` is the sum
of the `(a choose m)` products of `m` of the line elements `1`. -/
private theorem choose_choose_natCast (n m a : ℕ) :
    Ring.choose (Ring.choose (a : ℤ) m) n =
      aeval (fun r => Ring.choose (a : ℤ) (r + 1)) (lambdaIterationPoly n m) := by
  simp_rw [Ring.choose_natCast, ← Multiset.esymm_replicate_one, aeval_lambdaIterationPoly]
  have ha : ((Multiset.replicate a (1 : ℤ)).powersetCard m).map Multiset.prod =
      Multiset.replicate (a.choose m) 1 := by
    refine Multiset.eq_replicate.2 ⟨by simp, fun z hz => ?_⟩
    obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 hz
    obtain ⟨hwa, -⟩ := Multiset.mem_powersetCard.1 hw
    rw [Multiset.eq_replicate_card.2 fun c hc => Multiset.eq_of_mem_replicate
      (Multiset.mem_of_le hwa hc), Multiset.prod_replicate, one_pow]
  rw [ha]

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
    Ring.eval_choose_of_eval_eq_intCast (by simp) n
  have hG (z : ℤ) : (eval₂ (Int.castRingHom (Polynomial ℚ))
      (Sum.elim (fun r => Ring.choose Polynomial.X (r + 1))
        fun r => Polynomial.C ((Ring.choose v (r + 1) : ℤ) : ℚ)) (lambdaProductPoly n)).eval
      (z : ℚ) = (aeval (Sum.elim (fun r => Ring.choose z (r + 1))
        fun r => Ring.choose v (r + 1)) (lambdaProductPoly n) : ℤ) := by
    refine eval_eval₂_intCastRingHom _ _ _ _ fun i => ?_
    rcases i with r | r
    · exact Ring.eval_choose_of_eval_eq_intCast (by simp) (r + 1)
    · simp
  exact Polynomial.eq_of_eval_intCast_of_forall_natCast (f := fun u => Ring.choose (u * v) n)
    hF hG h u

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
      Ring.eval_choose_of_eval_eq_intCast (Ring.eval_choose_of_eval_eq_intCast (by simp) m) n
    have hG (z : ℤ) : (eval₂ (Int.castRingHom (Polynomial ℚ))
        (fun r => Ring.choose Polynomial.X (r + 1)) (lambdaIterationPoly n m)).eval (z : ℚ) =
        (aeval (fun r => Ring.choose z (r + 1)) (lambdaIterationPoly n m) : ℤ) :=
      eval_eval₂_intCastRingHom _ _ _ _ fun r =>
        Ring.eval_choose_of_eval_eq_intCast (by simp) (r + 1)
    exact Polynomial.eq_of_eval_intCast_of_forall_natCast
      (f := fun u => Ring.choose (Ring.choose u m) n) hF hG (choose_choose_natCast n m) x

/-- The binomial structure is the only special pre-λ structure on `ℤ`: in a special structure `1`
is a line element, which forces `λⁿ m = (m choose n)`. In particular the sum-law structure
`λ_t m = (1 + t + t²)ᵐ` is not special. -/
theorem isSpecial_iff_eq_binomial {Λ : PreLambdaStructure ℤ} : Λ.IsSpecial ↔ Λ = binomial ℤ := by
  refine ⟨fun h => ?_, fun h => h ▸ isSpecial_binomial_int⟩
  ext n m
  simpa using lambda_intCast_of_isLine_one h.isLine_one n m

/-! ### Line elements -/

/-- **The operations on a multiple of a line element**: in a special λ-ring,
`λⁿ (x l) = λⁿ x lⁿ` for a line element `l`. -/
theorem IsSpecial.lambda_mul_of_isLine (h : Λ.IsSpecial) {l : R} (hl : Λ.IsLine l) (n : ℕ)
    (x : R) : Λ.lambda n (x * l) = Λ.lambda n x * l ^ n := by
  rcases n with _ | n
  · simp
  -- the operations on `l` are the elementary symmetric functions of the alphabet `{l}`
  have hl' : (fun r => Λ.lambda (r + 1) l) = fun r => ({l} : Multiset R).esymm (r + 1) :=
    funext fun r => by
      rcases r with _ | r
      · simp [Multiset.esymm, Multiset.powersetCard_one]
      · rw [hl.lambda_eq_zero (by omega), Multiset.esymm,
          Multiset.powersetCard_eq_empty _ (by simp), Multiset.map_zero, Multiset.sum_zero]
  rw [h.lambda_mul, hl', aeval_lambdaProductPoly_esymm_singleton]

/-- In a special λ-ring, multiplying by a line element `l` rescales the total operation:
`λ_t (x l) = λ_(l t) x`. -/
theorem IsSpecial.totalSeries_mul_of_isLine (h : Λ.IsSpecial) {l : R} (hl : Λ.IsLine l) (x : R) :
    Λ.totalSeries (x * l) = PowerSeries.rescale l (Λ.totalSeries x) := by
  ext n
  rw [coeff_totalSeries, PowerSeries.coeff_rescale, coeff_totalSeries,
    h.lambda_mul_of_isLine hl, mul_comm]

/-- In a special λ-ring the product of two line elements is a line element. -/
theorem IsSpecial.isLine_mul (h : Λ.IsSpecial) {l l' : R} (hl : Λ.IsLine l) (hl' : Λ.IsLine l') :
    Λ.IsLine (l * l') :=
  Λ.isLine_iff.2 fun _ hn => by rw [h.lambda_mul_of_isLine hl', hl.lambda_eq_zero hn, zero_mul]

/-- In a special λ-ring every power of a line element is a line element. -/
theorem IsSpecial.isLine_pow (h : Λ.IsSpecial) {l : R} (hl : Λ.IsLine l) (k : ℕ) :
    Λ.IsLine (l ^ k) := by
  induction k with
  | zero => simpa using h.isLine_one
  | succ k ih => simpa [pow_succ] using h.isLine_mul ih hl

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
