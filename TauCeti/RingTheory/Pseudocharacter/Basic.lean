/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Hom
public import Mathlib.GroupTheory.Perm.Sign
public import TauCeti.GroupTheory.Perm.Cycle.Product
public import TauCeti.RingTheory.TraceFunctional.Radical
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.GroupTheory.Perm.Option
import Mathlib.Tactic.LinearCombination

/-!
# Pseudocharacters

For a commutative ring `A`, a semiring `R` that is an `A`-module (in practice an `A`-algebra) and
`d ∈ ℕ`, a `d`-dimensional `A`-valued pseudocharacter on `R` is an `A`-linear map `T : R → A`
with `T(xy) = T(yx)`, `T(1) = d` and

`∑_{σ ∈ S_{d+1}} sgn(σ) T^σ(x₁, …, x_{d+1}) = 0`

for all `xᵢ ∈ R`, where `T^σ(x) = ∏ T(x_{j₁} ⋯ x_{jₛ})` over the cycles `(j₁ … jₛ)` of `σ`, fixed
points included, is the cycle term `TauCeti.cycleTerm` of
`TauCeti.GroupTheory.Perm.Cycle.Product`. No hypothesis on `d!` is made here.

## Main declarations

* `TauCeti.cycleSum T x`: the alternating sum `∑_σ sgn(σ) T^σ(x)` of the cycle terms.
* `TauCeti.IsPseudocharacter T d`: the predicate.
* `LinearMap.isPseudocharacter_zero_iff`: the only `0`-dimensional pseudocharacter is zero.
* `LinearMap.isPseudocharacter_one_iff`: the `1`-dimensional pseudocharacters are the linear maps
  that preserve `1` and products.
* `TauCeti.cycleSum_fin_three`: the alternating sum over `S₃`, written out.
* `TauCeti.cycleSum_snoc`: for `T(ab) = T(ba)`, the recursion
  `∑ sgn T^σ(x, y) = T(y) ∑ sgn T^σ(x) − ∑ₖ ∑ sgn T^σ(x₀, …, y xₖ, …)` in the last entry.
* `TauCeti.cycleSum_comp_perm`, `TauCeti.cycleSum_cons`: for such `T`, the alternating sum is
  symmetric, and satisfies the same recursion in the first entry.
* `TauCeti.cycleSum_const_of_isIdempotentElem`: the alternating sum at `(e, …, e)`, for an
  idempotent `e`, is a falling factorial of `T(e)`.
* `TauCeti.cycleSum_one`: the alternating sum at `(1, …, 1)` is a falling factorial of `T(1)`.
* `TauCeti.IsPseudocharacter.cycleSum_one`: for a `d`-dimensional pseudocharacter and `d` entries,
  this value is `d!`.
* `TauCeti.IsPseudocharacter.comp`, `TauCeti.isPseudocharacter_comp_iff`: pseudocharacters restrict
  along algebra homomorphisms, and descend along surjective ones; in particular
  `TauCeti.IsPseudocharacter.quotientTrace`, to the quotient by the radical of the trace pairing.
* `TauCeti.IsPseudocharacter.map_mul_mul_add_map_mul_mul`: the rank-two identity
  `T(xyz) + T(xzy) = T(xy)T(z) + T(xz)T(y) + T(x)T(yz) − T(x)T(y)T(z)`.
* `TauCeti.IsPseudocharacter.map_mul_mul_mul_of_isIdempotentElem`: a `2`-dimensional
  pseudocharacter is multiplicative on the corner `e R e` of an idempotent `e` of trace one, and
  `TauCeti.IsPseudocharacter.map_one_sub_eq_one`: `1 - e` then has trace one as well.

## References

* [G. Chenevier, *The p-adic analytic space of pseudocharacters of a profinite group and
  pseudorepresentations over arbitrary rings*, §1.10 and §1.26](https://arxiv.org/abs/0809.0415)
-/

public section

noncomputable section

open Equiv

namespace TauCeti

section CommRing

variable {A : Type*} [CommRing A] {R : Type*} {n : ℕ}

/-- The alternating sum `∑_{σ ∈ S_n} sgn(σ) T^σ(x)` of the cycle terms. -/
def cycleSum [Monoid R] (T : R → A) (x : Fin n → R) : A :=
  ∑ σ : Perm (Fin n), (Perm.sign σ : ℤ) • cycleTerm T σ x

theorem cycleSum_def [Monoid R] (T : R → A) (x : Fin n → R) :
    cycleSum T x = ∑ σ : Perm (Fin n), (Perm.sign σ : ℤ) • cycleTerm T σ x :=
  (rfl)

/-- The alternating sum over the trivial group `S₁` is `T(x₀)`. -/
@[simp]
theorem cycleSum_fin_one [Monoid R] (T : R → A) (x : Fin 1 → R) : cycleSum T x = T (x 0) := by
  simp [cycleSum_def, cycleTerm_one, Subsingleton.elim default (1 : Perm (Fin 1))]

/-- The alternating sum over `S₂` is `T(x₀)T(x₁) − T(x₀x₁)`. -/
theorem cycleSum_fin_two [Monoid R] (T : R → A) (x : Fin 2 → R) :
    cycleSum T x = T (x 0) * T (x 1) - T (x 0 * x 1) := by
  have h : (Finset.univ : Finset (Perm (Fin 2))) = {1, swap 0 1} := by decide
  rw [cycleSum_def, h, Finset.sum_pair (by decide), cycleTerm_one, cycleTerm_swap_fin_two,
    Perm.sign_one, Perm.sign_swap (by decide)]
  simp [Fin.prod_univ_two, sub_eq_add_neg]

/-- The cycle term of a `3`-cycle of `Fin 3` sending `0` to `a` and `a` to `b` is
`T(x₀ xₐ x_b)`: one cycle factor, read from `0`. -/
private theorem cycleTerm_of_isThreeCycle [Monoid R] (T : R → A) (x : Fin 3 → R)
    {σ : Perm (Fin 3)} (hmin : Finset.univ.filter σ.IsCycleMin = {0}) {a b : Fin 3}
    (ha : σ 0 = a) (hb : (σ ^ 2) 0 = b) (h0 : (σ ^ 3) 0 = 0) (ha0 : a ≠ 0) :
    cycleTerm T σ x = T (x 0 * x a * x b) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h : Function.minimalPeriod σ 0 = 3 :=
    Function.minimalPeriod_eq_prime (p := 3)
      (by simpa [Function.IsPeriodicPt, Function.IsFixedPt, ← Perm.iterate_eq_pow] using h0)
      (by simpa [Function.IsFixedPt, ha] using ha0)
  rw [cycleTerm_def, hmin, Finset.prod_singleton, Perm.cycleProduct_def, List.ofFn_congr h]
  simp [List.ofFn_succ, mul_assoc, ha, hb]

/-- The alternating sum over `S₃`: `T(x₀)T(x₁)T(x₂) − T(x₀x₁)T(x₂) − T(x₀x₂)T(x₁) − T(x₀)T(x₁x₂)
+ T(x₀x₁x₂) + T(x₀x₂x₁)`. -/
theorem cycleSum_fin_three [Monoid R] (T : R → A) (x : Fin 3 → R) :
    cycleSum T x = T (x 0) * T (x 1) * T (x 2) - T (x 0 * x 1) * T (x 2) -
      T (x 0 * x 2) * T (x 1) - T (x 0) * T (x 1 * x 2) + T (x 0 * x 1 * x 2) +
      T (x 0 * x 2 * x 1) := by
  have h : (Finset.univ : Finset (Perm (Fin 3))) =
      {1, swap 0 1, swap 0 2, swap 1 2, swap 0 1 * swap 1 2, swap 1 2 * swap 0 1} := by decide
  have h01 : cycleTerm T (swap 0 1) x = T (x 0 * x 1) * T (x 2) := by
    rw [cycleTerm_def, (by decide : Finset.univ.filter (swap 0 1 : Perm (Fin 3)).IsCycleMin =
        {0, 2}), Finset.prod_pair (by decide), Perm.cycleProduct_swap_left x (by decide),
      Perm.cycleProduct_of_isFixedPt x (by decide)]
  have h02 : cycleTerm T (swap 0 2) x = T (x 0 * x 2) * T (x 1) := by
    rw [cycleTerm_def, (by decide : Finset.univ.filter (swap 0 2 : Perm (Fin 3)).IsCycleMin =
        {0, 1}), Finset.prod_pair (by decide), Perm.cycleProduct_swap_left x (by decide),
      Perm.cycleProduct_of_isFixedPt x (by decide)]
  have h12 : cycleTerm T (swap 1 2) x = T (x 0) * T (x 1 * x 2) := by
    rw [cycleTerm_def, (by decide : Finset.univ.filter (swap 1 2 : Perm (Fin 3)).IsCycleMin =
        {0, 1}), Finset.prod_pair (by decide), Perm.cycleProduct_of_isFixedPt x (by decide),
      Perm.cycleProduct_swap_left x (by decide)]
  rw [cycleSum_def, h]
  simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton]
  rw [cycleTerm_one, h01, h02, h12,
    cycleTerm_of_isThreeCycle T x (by decide) (a := 1) (b := 2) (by decide) (by decide)
      (by decide) (by decide),
    cycleTerm_of_isThreeCycle T x (by decide) (a := 2) (b := 1) (by decide) (by decide)
      (by decide) (by decide), Fin.prod_univ_three]
  simp only [(by decide : Perm.sign (1 : Perm (Fin 3)) = 1),
    (by decide : Perm.sign (swap 0 1 : Perm (Fin 3)) = -1),
    (by decide : Perm.sign (swap 0 2 : Perm (Fin 3)) = -1),
    (by decide : Perm.sign (swap 1 2 : Perm (Fin 3)) = -1),
    (by decide : Perm.sign (swap 0 1 * swap 1 2 : Perm (Fin 3)) = 1),
    (by decide : Perm.sign (swap 1 2 * swap 0 1 : Perm (Fin 3)) = 1)]
  simp only [Units.val_one, Units.val_neg, one_smul, neg_smul]
  ring

/-- Applying a monoid homomorphism `f` to the entries before taking the alternating sum of the
cycle terms of `T` is taking the alternating sum of the cycle terms of `T ∘ f`. -/
theorem cycleSum_comp {R' F : Type*} [Monoid R] [Monoid R'] [FunLike F R R']
    [MonoidHomClass F R R'] (T : R' → A) (f : F) (x : Fin n → R) :
    cycleSum T (f ∘ x) = cycleSum (T ∘ f) x := by
  simp [cycleSum_def, cycleTerm_comp]

/-- A ring homomorphism takes the cycle sums of `T` to the cycle sums of its composite with `T`. -/
theorem map_cycleSum {B F : Type*} [CommRing B] [FunLike F A B] [RingHomClass F A B] [Monoid R]
    (f : F) (T : R → A) (x : Fin n → R) : f (cycleSum T x) = cycleSum (f ∘ T) x := by
  simp [cycleSum_def, cycleTerm_def]

/-- **The cycle-sum recursion.** For `T` with `T(ab) = T(ba)`, adjoining a new last entry `y`
to `x` gives `T(y)` times the cycle sum of `x`, minus the cycle sums of the tuples obtained from
`x` by replacing one entry `x k` with `y * x k`. -/
theorem cycleSum_snoc [Monoid R] {T : R → A} (hT : ∀ a b, T (a * b) = T (b * a))
    (x : Fin n → R) (y : R) :
    cycleSum T (Fin.snoc x y) =
      T y * cycleSum T x - ∑ k, cycleSum T (Function.update x k (y * x k)) := by
  -- A permutation of `Fin (n + 1)` is the permutation of `Fin n` left after deleting the last
  -- point from its cycle, together with the image of the last point.
  let e : Perm (Fin (n + 1)) ≃ Option (Fin n) × Perm (Fin n) :=
    finSuccEquivLast.permCongr.trans Perm.decomposeOption
  have he (o : Option (Fin n)) (σ : Perm (Fin n)) (u : Fin (n + 1)) :
      e.symm (o, σ) u =
        finSuccEquivLast.symm ((swap none o * σ.optionCongr) (finSuccEquivLast u)) := by
    simp [e, Equiv.permCongr_apply]
  have hsign (o : Option (Fin n)) (σ : Perm (Fin n)) :
      Perm.sign (e.symm (o, σ)) = (if o = none then 1 else -1) * Perm.sign σ := by
    rw [Equiv.symm_trans_apply, Equiv.permCongr_symm, Perm.sign_permCongr,
      Perm.decomposeOption_symm_apply, Perm.sign_mul, Equiv.optionCongr_sign]
    rcases o with _ | k
    · simp
    · simp [Perm.sign_swap (Option.some_ne_none k).symm]
  have hnone (σ : Perm (Fin n)) :
      cycleTerm T (e.symm (none, σ)) (Fin.snoc x y) = T y * cycleTerm T σ x :=
    cycleTerm_snoc_eq_mul_cycleTerm T (fun i ↦ by simp [he]) (by simp [he]) x y
  have hsome (k : Fin n) (σ : Perm (Fin n)) :
      cycleTerm T (e.symm (some k, σ)) (Fin.snoc x y) =
        cycleTerm T σ (Function.update x k (y * x k)) :=
    cycleTerm_snoc_eq_cycleTerm_update hT (fun i ↦ by
        rw [he]
        simp only [finSuccEquivLast_castSucc, optionCongr_apply, Option.map_some, Perm.mul_apply,
          swap_apply_def]
        split_ifs <;> simp_all)
      (by simp [he]) x y
  rw [cycleSum_def, ← e.symm.sum_comp, Fintype.sum_prod_type, Fintype.sum_option]
  simp only [hsign, hnone, hsome, cycleSum_def, Finset.mul_sum, Finset.sum_neg_distrib,
    sub_eq_add_neg, reduceCtorEq, ite_true, ite_false, one_mul, Units.val_neg, neg_mul, neg_smul,
    mul_smul_comm]

/-- The alternating sum of the empty tuple is `1`. -/
@[simp]
theorem cycleSum_fin_zero [Monoid R] (T : R → A) (x : Fin 0 → R) : cycleSum T x = 1 := by
  simp [cycleSum_def]

/-- For `T` with `T(ab) = T(ba)`, the alternating sum of the cycle terms is symmetric in the
entries. -/
theorem cycleSum_comp_perm [Monoid R] {T : R → A} (hT : ∀ a b, T (a * b) = T (b * a))
    (x : Fin n → R) (τ : Perm (Fin n)) : cycleSum T (x ∘ τ) = cycleSum T x := by
  rw [cycleSum_def, cycleSum_def, ← (MulAut.conj τ⁻¹).toEquiv.sum_comp]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have h := cycleTerm_conj hT σ τ⁻¹ x
  rw [inv_inv] at h
  simp [h, mul_right_comm]

/-- **The cycle-sum recursion in the first entry.** This is `cycleSum_snoc` with the new entry `y`
placed first. -/
theorem cycleSum_cons [Monoid R] {T : R → A} (hT : ∀ a b, T (a * b) = T (b * a))
    (y : R) (x : Fin n → R) :
    cycleSum T (Fin.cons y x) =
      T y * cycleSum T x - ∑ k, cycleSum T (Function.update x k (y * x k)) := by
  rw [← cycleSum_snoc hT, Fin.snoc_eq_cons_rotate]
  exact (cycleSum_comp_perm hT _ (finRotate (n + 1))).symm

/-- The alternating sum at a constant tuple `(e, …, e)` with `e` idempotent is the falling factorial
`T(e) (T(e) - 1) ⋯ (T(e) - n + 1)`. -/
theorem cycleSum_const_of_isIdempotentElem [Monoid R] (T : R → A) {e : R}
    (he : IsIdempotentElem e) (n : ℕ) :
    cycleSum T (fun _ : Fin n ↦ e) = ∏ i ∈ Finset.range n, (T e - i) := by
  -- Only the values of `T` at powers of `e` occur, so `R` may be replaced by a commutative monoid.
  wlog hT : ∀ a b, T (a * b) = T (b * a) generalizing R
  · let f := (Submonoid.powers e).subtype
    have h := this (T ∘ f) (e := ⟨e, Submonoid.mem_powers e⟩) (Subtype.ext he) fun a b ↦ by
      obtain ⟨_, m, rfl⟩ := a
      obtain ⟨_, n, rfl⟩ := b
      simp [f, pow_mul_comm]
    rw [← cycleSum_comp] at h
    simpa [f, Function.comp_def] using h
  induction n with
  | zero => simp
  | succ n ih =>
    have h : (fun _ : Fin (n + 1) ↦ e) = Fin.cons e fun _ ↦ e :=
      (Fin.cons_self_tail fun _ : Fin (n + 1) ↦ e).symm
    rw [h, cycleSum_cons hT, Finset.prod_range_succ, ← ih]
    simp only [he.eq, Function.update_eq_self_iff.mpr, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring

/-- The alternating sum at `(1, …, 1)` is the falling factorial
`T(1) (T(1) - 1) ⋯ (T(1) - n + 1)`. -/
theorem cycleSum_one [Monoid R] (T : R → A) (n : ℕ) :
    cycleSum T (1 : Fin n → R) = ∏ i ∈ Finset.range n, (T 1 - i) := by
  rw [Pi.one_def, cycleSum_const_of_isIdempotentElem T .one]

variable [Semiring R] [Module A R]

/-- A `d`-dimensional `A`-valued pseudocharacter on `R`: an `A`-linear map `T : R → A` with
`T(xy) = T(yx)`, `T(1) = d` and `∑_{σ ∈ S_{d+1}} sgn(σ) T^σ(x) = 0` for all `x ∈ R^(d+1)`. No
hypothesis on `d!` is made. -/
structure IsPseudocharacter (T : R →ₗ[A] A) (d : ℕ) : Prop where
  /-- `T` is central: `T(xy) = T(yx)`. -/
  map_mul_comm : ∀ x y, T (x * y) = T (y * x)
  /-- `T(1) = d`. -/
  map_one : T 1 = d
  /-- The pseudocharacter identity in `d + 1` variables. -/
  cycleSum_eq_zero : ∀ x : Fin (d + 1) → R, cycleSum T x = 0

/-- The alternating cycle sum of a `d`-dimensional pseudocharacter at `(1, …, 1) ∈ R^d` is `d!`. -/
@[simp]
theorem IsPseudocharacter.cycleSum_one {T : R →ₗ[A] A} {d : ℕ} (hT : IsPseudocharacter T d) :
    cycleSum T (1 : Fin d → R) = d.factorial := by
  rw [TauCeti.cycleSum_one, hT.map_one, ← Nat.descFactorial_self,
    Nat.descFactorial_eq_prod_range, Nat.cast_prod]
  exact Finset.prod_congr rfl fun i hi ↦ (Nat.cast_sub (Finset.mem_range.mp hi).le).symm

/-- The only `0`-dimensional pseudocharacter is the zero map. -/
@[simp]
theorem _root_.LinearMap.isPseudocharacter_zero_iff (T : R →ₗ[A] A) :
    IsPseudocharacter T 0 ↔ T = 0 := by
  refine ⟨fun hT ↦ LinearMap.ext fun x ↦ ?_, ?_⟩
  · simpa using hT.cycleSum_eq_zero fun _ ↦ x
  · rintro rfl
    exact ⟨by simp, by simp, fun x ↦ by simp⟩

/-- The `1`-dimensional pseudocharacters are the linear maps preserving `1` and products. -/
theorem _root_.LinearMap.isPseudocharacter_one_iff (T : R →ₗ[A] A) :
    IsPseudocharacter T 1 ↔ T 1 = 1 ∧ ∀ x y, T (x * y) = T x * T y := by
  refine ⟨fun h ↦ ⟨by simpa using h.map_one, fun x y ↦ ?_⟩, fun ⟨h1, hmul⟩ ↦ ⟨?_, ?_, ?_⟩⟩
  · have := h.cycleSum_eq_zero ![x, y]
    rw [cycleSum_fin_two, sub_eq_zero] at this
    simpa using this.symm
  · intro x y
    rw [hmul, hmul, mul_comm]
  · simpa using h1
  · intro x
    rw [cycleSum_fin_two, hmul, sub_self]

end CommRing

section Algebra

variable {A : Type*} [CommRing A] {R S : Type*} [Semiring R] [Algebra A R] [Semiring S]
  [Algebra A S] {d : ℕ}

/-- **Restriction of pseudocharacters**: a `d`-dimensional pseudocharacter composed with an
algebra homomorphism is a `d`-dimensional pseudocharacter. -/
theorem IsPseudocharacter.comp {T : S →ₗ[A] A} (hT : IsPseudocharacter T d) (f : R →ₐ[A] S) :
    IsPseudocharacter (T ∘ₗ f.toLinearMap) d where
  map_mul_comm x y := by simpa using hT.map_mul_comm (f x) (f y)
  map_one := by simpa using hT.map_one
  cycleSum_eq_zero x := by
    rw [LinearMap.coe_comp, AlgHom.coe_toLinearMap, ← cycleSum_comp]
    exact hT.cycleSum_eq_zero (f ∘ x)

/-- Along a surjective algebra homomorphism `f`, the composite `T ∘ f` is a `d`-dimensional
pseudocharacter exactly when `T` is. -/
theorem isPseudocharacter_comp_iff {T : S →ₗ[A] A} {f : R →ₐ[A] S}
    (hf : Function.Surjective f) :
    IsPseudocharacter (T ∘ₗ f.toLinearMap) d ↔ IsPseudocharacter T d := by
  refine ⟨fun h ↦ ⟨fun x y ↦ ?_, by simpa using h.map_one, fun x ↦ ?_⟩, fun h ↦ h.comp f⟩
  · obtain ⟨x, rfl⟩ := hf x
    obtain ⟨y, rfl⟩ := hf y
    simpa using h.map_mul_comm x y
  · have hx : x = f ∘ (Function.surjInv hf ∘ x) := by
      ext i; simp [Function.surjInv_eq hf]
    have := h.cycleSum_eq_zero (Function.surjInv hf ∘ x)
    rwa [LinearMap.coe_comp, AlgHom.coe_toLinearMap, ← cycleSum_comp, ← hx] at this

/-- A pseudocharacter descends to the quotient by the radical of its trace pairing: the induced
trace `LinearMap.quotientTrace` is a pseudocharacter of the same dimension. -/
theorem IsPseudocharacter.quotientTrace {R : Type*} [Ring R] [Algebra A R] {T : R →ₗ[A] A}
    (hT : IsPseudocharacter T d) : IsPseudocharacter (T.quotientTrace hT.map_mul_comm) d := by
  have h : (T.quotientTrace hT.map_mul_comm) ∘ₗ
      (Ideal.Quotient.mkₐ A (T.traceRadical hT.map_mul_comm)).toLinearMap = T := by
    ext x; simp
  rw [← isPseudocharacter_comp_iff (Ideal.Quotient.mkₐ_surjective A _), h]
  exact hT

namespace IsPseudocharacter

variable {T : R →ₗ[A] A} (hT : IsPseudocharacter T 2)
include hT

/-- **The rank-two trace identity**: the `S₃` identity of a `2`-dimensional pseudocharacter,
solved for its two cubic terms, `T(xyz) + T(xzy) = T(xy)T(z) + T(xz)T(y) + T(x)T(yz) −
T(x)T(y)T(z)`. For `2 × 2` matrices it is the trace of the polarized Cayley–Hamilton identity. -/
theorem map_mul_mul_add_map_mul_mul (x y z : R) :
    T (x * y * z) + T (x * z * y) =
      T (x * y) * T z + T (x * z) * T y + T x * T (y * z) - T x * T y * T z := by
  have h := hT.cycleSum_eq_zero ![x, y, z]
  rw [cycleSum_fin_three] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at h
  linear_combination h

/-- For an idempotent `e` of trace one, a `2`-dimensional pseudocharacter is multiplicative on the
corner `e R e`: `T(e x e y) = T(e x) T(e y)`. So `T` identifies `e R e` with the line `A e`
modulo the radical of the trace pairing. -/
theorem map_mul_mul_mul_of_isIdempotentElem {e : R} (he : IsIdempotentElem e) (he1 : T e = 1)
    (x y : R) : T (e * x * e * y) = T (e * x) * T (e * y) := by
  have h := hT.map_mul_mul_add_map_mul_mul e (e * x * e) y
  have hez : e * (e * x * e) = e * x * e := by rw [← mul_assoc, ← mul_assoc, he.eq]
  have hze : e * x * e * e = e * x * e := by rw [mul_assoc, he.eq]
  have h₁ : T (e * y * (e * x * e)) = T (e * x * e * y) := by
    rw [hT.map_mul_comm, ← mul_assoc, hze]
  have h₂ : T (e * x * e) = T (e * x) := by
    rw [hT.map_mul_comm, ← mul_assoc, he.eq]
  rw [hez, h₁, he1, h₂] at h
  linear_combination h

end IsPseudocharacter

/-- Under a `2`-dimensional pseudocharacter, the complement `1 - e` of an element of trace one also
has trace one. -/
theorem IsPseudocharacter.map_one_sub_eq_one {R : Type*} [Ring R] [Algebra A R] {T : R →ₗ[A] A}
    (hT : IsPseudocharacter T 2) {e : R} (he1 : T e = 1) : T (1 - e) = 1 := by
  rw [map_sub, hT.map_one, he1]
  norm_num

end Algebra

end TauCeti
