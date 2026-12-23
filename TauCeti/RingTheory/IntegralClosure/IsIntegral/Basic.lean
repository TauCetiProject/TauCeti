/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
-- Proof-only: supplies integral-closure constructions and integrality transitivity.
-- The statements only need the public imports above.
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.RingTheory.Adjoin.Basic
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Polynomial.ScaleRoots
import Mathlib.Tactic.ComputeDegree
import TauCeti.Algebra.Module.Submodule.MultiplierRing
import TauCeti.LinearAlgebra.End.Aeval

/-!
# Integrality and clearing denominators

Integrality lemmas complementing Mathlib's `IsIntegral` API: clearing denominators of integral
elements by powers of a fixed element, module-finiteness from finitely many integral generators,
integrality over `ℤ` of elements of finite order, and a variant of Mathlib's `isIntegral_trans`
without a scalar tower. Mathlib's lemma transfers integrality down a tower `R → A → B`; the variant
here only requires every element of the middle ring `P` to become integral over `R` once mapped
into the ring `L` where the element lives, which is what happens when `R` and `P` both sit inside
`L` without either being an algebra over the other.

## Main results

* `IsIntegral.pow_add_mul_mul`, `IsIntegral.pow_mul_add`, `IsIntegral.pow_mul_mul_pow`,
  `IsIntegral.pow_mul_of_le`, `IsIntegral.pow_mul_sum`, `IsIntegral.pow_sum_mul_prod`: if
  `δ ^ a * α` is integral, the powers of `δ` that clear the denominators of products, sums
  (over a finite set `s`) and powers of such elements, and every larger power of an integral `δ`.
* `IsIntegral.exists_isIntegral_algebraMap_pow_mul`: if each element of `A` times a power of `r`
  is integral over `P`, every element of an `A`-algebra integral over `A` becomes integral over
  `P` after multiplication by a power of `r`.
* `RingHom.IsIntegralElem.isIntegral_of_range_le`: an element integral over an algebra map
  `ψ : R →ₐ[k] K` is integral over every subalgebra containing the range of `ψ`.
* `RingHom.IsIntegralElem.of_range_le`: integrality along a ring homomorphism `f` implies
  integrality along every ring homomorphism whose range contains that of `f`.
* `AlgHom.finite_of_adjoin_eq_top`: an `R`-algebra morphism `f : B →ₐ[R] A` is module-finite when
  `A` is generated as an `R`-algebra by a finite set of elements integral over `B` via `f`.
* `IsIntegral.natCast_pow_mul_pow`: if `b x` is integral over `R` for a natural number
  `b`, then so is `b ^ n x ^ j` for `j ≤ n`.
* `IsIntegral.star`: the conjugate of an integral element of a commutative star algebra is
  integral.
* `IsOfFinOrder.isIntegral`: a finite-order element of a ring is integral over `ℤ`.
* `IsIntegral.isOfFinOrder`: over a finite commutative ring, a nonzero integral element of a domain
  has finite order.
* `IsOfFinOrder.isAlgebraic`: a finite-order element of an algebra over a nontrivial commutative
  ring `R` is algebraic over `R`.
* `TauCeti.isIntegral_of_pow_eq_self`: an element `x` of an `R`-algebra with `x ^ n = x` for some
  `n ≠ 1` is integral over `R`.
* `TauCeti.isIntegral_int_map_iff`: an injective ring homomorphism preserves and reflects
  integrality over `ℤ`.
* `MonoidHom.isIntegral_coe_apply`: the values of a homomorphism from a finite monoid to the units
  of a ring, such as the values of a character of a finite group, are integral over `ℤ`.
* `Set.Finite.fg_adjoin_of_pairwise_commute`: finitely many pairwise commuting integral
  elements of a possibly noncommutative algebra generate a subalgebra that is a finitely generated
  module.
* `Submodule.isIntegral_of_mem`: an element `x` of a finitely generated submodule `J` of an
  algebra with `x * J ⊆ J`, such as any element of a finite left ideal, is integral.
* `TauCeti.isIntegral_trans_common`: if every element of `P` becomes integral over `R` once
  mapped into `L`, then an element of `L` integral over `P` is integral over `R`.
* `TauCeti.dvd_of_isIntegral_div`: an element of a field extension of `A` that is a quotient of
  elements of `A` and is integral over `A` has its numerator divisible by its denominator, when
  `A` is integrally closed.
* `TauCeti.isIntegral_leadingCoeff_pow_mul_aeval`: at a root `x` of `q`, the power
  `lc(q) ^ d` clears the denominator of `p(x)` for every `p` of degree at most `d`.
* `TauCeti.isIntegral_pow_card_mul_prod_sub`: an integral common denominator for a finite set
  clears the denominators of the product of differences from any one of its elements.
* `TauCeti.isIntegral_rat_of_isIntegral_natCast_mul`: if `b x` is integral over `ℤ` for some
  `b ≠ 0`, then `x` is integral over `ℚ`.
* `TauCeti.isIntegral_of_pow_add_pow_eq_mul_pow`: integrality from a monic power relation
  with integral coefficients.
* `IsIntegral.aeval`: a polynomial with integral coefficients takes integral values at integral
  elements.
* `IsIntegral.of_sq_add_mul_add_eq_zero`: if `y ^ 2 + b * y + c = 0` with `b` and `c` integral over
  `R` and commuting with each other, then `y` is integral over `R`. The algebra need not be
  commutative, and `y` need not commute with `b` or `c`.
* `Algebra.IsIntegral.of_finrank_pos`: a free algebra of positive finite rank over a commutative
  ring with the strong rank condition is integral.
* `Subalgebra.isUnit_iff_isUnit_val_of_isIntegral`: an element of a subalgebra of an integral
  `O`-algebra `B` is a unit in the subalgebra if and only if it is a unit in `B`.
* `Algebra.exists_finset_subset_span_of_isIntegral`: any finite set `G` of elements integral over
  `R` sits inside the `R`-span of a finite set `S` whose pairwise products `S * S` also lie in
  `Submodule.span R S`.

## Integrality from a monic quadratic relation

In a commutative algebra, a root of a monic quadratic with integral coefficients is integral; this
is a case of Mathlib's `IsIntegral.of_aeval_monic_of_isIntegral_coeff`.
`IsIntegral.of_sq_add_mul_add_eq_zero` extends this to noncommutative algebras, provided that the
two coefficients commute with each other. The root itself need not commute with the coefficients.
The relation is stated as an equation rather than through `Polynomial.aeval`, which is the form a
caller actually holds: a change-of-variables identity or a curve equation, rearranged by
`linear_combination`.

The subalgebra `S` generated by `b` and `c` is commutative because `b` and `c` commute. Since it
is commutative and generated by finitely many elements that are integral over `R`, it is a finitely
generated `R`-module (`Set.Finite.fg_adjoin_of_pairwise_commute`, which applies Mathlib's
`fg_adjoin_of_finite` inside `S`). Right multiplication by `y` maps the finitely generated
`R`-module `M = S + S * y`, which contains `1`, into itself, so `y` is integral over `R` by
`Submodule.FG.isIntegral_of_forall_mul_mem` (Cayley–Hamilton, applied in the opposite algebra).

For a Weierstrass equation over `R`, read in a commutative `R`-algebra, the equation is monic
quadratic in `y`. When `x` is integral over `R`, its remaining coefficients are integral as well,
so this criterion proves integrality of `y`. It also applies to the quadratic relations for `s` and
`t` in a change of variables between integral Weierstrass models. Tau Ceti's original commutative
version of this lemma was extracted from the proof of
`WeierstrassCurve.isIntegral_y_of_equation_of_isIntegral_x` in
`TauCeti/AlgebraicGeometry/EllipticCurve/Integrality.lean`.
-/

public section

/-! ### Clearing denominators of sums, products and powers

If `δ ^ a * α` is integral, then `δ ^ a` clears the denominator of `α`. The lemmas below give
exponents that clear the denominators of sums, products and powers of such elements. They isolate
and generalize the integrality half of the bundled size predicate `AlgSize` in Michail
Karatarakis's formalization of Baker's theorem (`mkaratarakis/mathlib4`, branch `baker`, commit
`1d51891b5be7ceeca95b4583cad39e0681c5e453`,
`Mathlib/NumberTheory/Transcendental/Baker/AlgSize.lean`, Apache 2.0). -/

section Denominators

variable {R A : Type*} [CommRing R]

/-- If `δ ^ a` clears the denominator of `α` and `δ` commutes with `α`, then `δ ^ (a * k)` clears
that of `α ^ k`. -/
theorem IsIntegral.pow_mul_mul_pow [Ring A] [Algebra R A] {δ α : A} {a : ℕ}
    (hα : IsIntegral R (δ ^ a * α)) (h : Commute δ α) (k : ℕ) :
    IsIntegral R (δ ^ (a * k) * α ^ k) := by
  rw [pow_mul, ← (h.pow_left a).mul_pow]
  exact hα.pow k

variable [CommRing A] [Algebra R A] {δ α β : A} {a b : ℕ}

/-- If `δ` is integral and `δ ^ a` clears the denominator of `α`, then so does every larger power
of `δ`. -/
theorem IsIntegral.pow_mul_of_le (hα : IsIntegral R (δ ^ a * α)) (hδ : IsIntegral R δ) {c : ℕ}
    (hac : a ≤ c) : IsIntegral R (δ ^ c * α) := by
  rw [← Nat.sub_add_cancel hac, pow_add, mul_assoc]
  exact (hδ.pow _).mul hα

/-- If `δ ^ a` clears the denominator of `f i` for every `i ∈ s`, then it clears that of
`∑ i ∈ s, f i`. -/
theorem IsIntegral.pow_mul_sum {ι : Type*} {s : Finset ι} {f : ι → A}
    (hf : ∀ i ∈ s, IsIntegral R (δ ^ a * f i)) : IsIntegral R (δ ^ a * ∑ i ∈ s, f i) := by
  rw [Finset.mul_sum]
  exact IsIntegral.sum _ hf

/-- If `δ ^ a` clears the denominators of `α` and of `β`, then it clears that of `α + β`. -/
theorem IsIntegral.pow_mul_add (hα : IsIntegral R (δ ^ a * α)) (hβ : IsIntegral R (δ ^ a * β)) :
    IsIntegral R (δ ^ a * (α + β)) := by
  simpa [Fin.sum_univ_two] using
    IsIntegral.pow_mul_sum (s := Finset.univ) (f := ![α, β]) (by simp [Fin.forall_fin_two, hα, hβ])

/-- If `δ ^ a i` clears the denominator of `f i` for every `i ∈ s`, then `δ ^ (∑ i ∈ s, a i)`
clears that of `∏ i ∈ s, f i`. -/
theorem IsIntegral.pow_sum_mul_prod {ι : Type*} {s : Finset ι} {f : ι → A} {a : ι → ℕ}
    (hf : ∀ i ∈ s, IsIntegral R (δ ^ a i * f i)) :
    IsIntegral R (δ ^ (∑ i ∈ s, a i) * ∏ i ∈ s, f i) := by
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  exact IsIntegral.prod _ hf

/-- If `δ ^ a` clears the denominator of `α` and `δ ^ b` that of `β`, then `δ ^ (a + b)` clears
the denominator of `α * β`. -/
theorem IsIntegral.pow_add_mul_mul (hα : IsIntegral R (δ ^ a * α))
    (hβ : IsIntegral R (δ ^ b * β)) : IsIntegral R (δ ^ (a + b) * (α * β)) := by
  simpa [Fin.sum_univ_two, Fin.prod_univ_two] using
    IsIntegral.pow_sum_mul_prod (s := Finset.univ) (f := ![α, β]) (a := ![a, b])
      (by simp [Fin.forall_fin_two, hα, hβ])

end Denominators

section

open Polynomial

variable {P A B : Type*} [CommRing P] [CommRing A] [Ring B] [Algebra P A] [Algebra A B]
  [Algebra P B] [IsScalarTower P A B]

/-- Let `r ∈ A` be such that every element of `A` times a power of `r` is integral over `P`. Then
every element `c` of an `A`-algebra that is integral over `A` becomes integral over `P` after
multiplication by a power of `r`. -/
theorem IsIntegral.exists_isIntegral_algebraMap_pow_mul {c : B} (hc : IsIntegral A c) {r : A}
    (H : ∀ a : A, ∃ m, IsIntegral P (r ^ m * a)) :
    ∃ n, IsIntegral P (algebraMap A B r ^ n * c) := by
  -- If `f` is a monic equation of `c` over `A` and `rᴺ` clears its coefficients, then `rᴺ c` is
  -- a root of `f.scaleRoots rᴺ`, a monic polynomial with coefficients integral over `P`.
  obtain ⟨f, hfm, hfc⟩ := hc
  choose m hm using H
  have hr : IsIntegral P r := .of_pow (Nat.succ_pos _) (by simpa [pow_succ] using hm r)
  -- A common exponent `N` clearing all the coefficients of `f`.
  set N := ∑ i ∈ Finset.range (f.natDegree + 1), m (f.coeff i)
  have hcoeff (i : ℕ) : IsIntegral P (r ^ N * f.coeff i) := by
    rcases le_or_gt i f.natDegree with hi | hi
    · have : m (f.coeff i) ≤ N := Finset.single_le_sum (f := fun i ↦ m (f.coeff i))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
      exact (hm _).pow_mul_of_le hr this
    · rw [f.coeff_eq_zero_of_natDegree_lt hi, mul_zero]
      exact isIntegral_zero
  -- The coefficients of `f.scaleRoots rᴺ` lie in the integral closure `S` of `P` in `A`.
  let S := integralClosure P A
  have hg (i : ℕ) : (f.scaleRoots (r ^ N)).coeff i ∈ S := by
    rw [coeff_scaleRoots, mem_integralClosure_iff]
    rcases lt_or_ge i f.natDegree with hi | hi
    · obtain ⟨k, hk⟩ : ∃ k, f.natDegree - i = k + 1 := ⟨f.natDegree - i - 1, by omega⟩
      rw [hk, pow_succ, mul_comm, mul_assoc]
      exact ((hr.pow N).pow k).mul (hcoeff i)
    · rw [Nat.sub_eq_zero_of_le hi, pow_zero, mul_one]
      rcases hi.eq_or_lt with h | h
      · rw [← h, hfm.coeff_natDegree]
        exact isIntegral_one
      · rw [f.coeff_eq_zero_of_natDegree_lt h]
        exact isIntegral_zero
  obtain ⟨g, hgf, -, hgm⟩ := lifts_and_natDegree_eq_and_monic
    ((lifts_iff_coeff_lifts (f := algebraMap S A) _).mpr fun i ↦ ⟨⟨_, hg i⟩, rfl⟩)
    ((monic_scaleRoots_iff _).mpr hfm)
  -- So `rᴺ c` is integral over `S`, which is integral over `P`.
  have : IsIntegral S (algebraMap A B r ^ N * c) := ⟨g, hgm, by
    rw [IsScalarTower.algebraMap_eq S A B, ← eval₂_map, hgf, ← map_pow, ← aeval_def]
    exact scaleRoots_aeval_eq_zero hfc⟩
  exact ⟨N, isIntegral_trans _ this⟩

end

/-- An element integral over an algebra map `ψ : R →ₐ[k] K` is integral over every subalgebra of
`K` containing the range of `ψ`. -/
theorem RingHom.IsIntegralElem.isIntegral_of_range_le {k R K : Type*} [CommRing k]
    [CommRing R] [CommRing K] [Algebra k R] [Algebra k K] {ψ : R →ₐ[k] K} {z : K}
    (hz : ψ.toRingHom.IsIntegralElem z) {S : Subalgebra k K} (hS : ψ.range ≤ S) :
    _root_.IsIntegral S z :=
  RingHom.IsIntegralElem.of_comp (f := (ψ.codRestrict S fun p ↦ hS (ψ.mem_range_self p)).toRingHom)
    hz

open Polynomial in
/-- Integrality along a ring homomorphism depends only on its range: an element integral along
`f` is integral along every `g` whose range contains that of `f`. -/
theorem RingHom.IsIntegralElem.of_range_le {R S T : Type*} [CommRing R] [CommRing S] [Ring T]
    {f : R →+* T} {g : S →+* T} {x : T} (hx : f.IsIntegralElem x) (h : f.range ≤ g.range) :
    g.IsIntegralElem x := by
  obtain ⟨p, hp, hpx⟩ := hx
  obtain ⟨q, hq, -, hqm⟩ := lifts_and_natDegree_eq_and_monic (f := g) (p := p.map f)
    ((lifts_iff_coeff_lifts _).mpr fun n ↦ h ⟨p.coeff n, by simp [coeff_map]⟩) (hp.map f)
  exact ⟨q, hqm, by rw [eval₂_eq_eval_map, hq, ← eval₂_eq_eval_map, hpx]⟩

/-- If a finite set `s ⊆ A` generates `A` as an `R`-algebra and every element of `s` is integral
over `B` along `f : B →ₐ[R] A`, then `f` is module-finite. -/
theorem AlgHom.finite_of_adjoin_eq_top {R B A : Type*} [CommRing R] [CommRing B] [CommRing A]
    [Algebra R B] [Algebra R A] (f : B →ₐ[R] A) {s : Set A} (hs : s.Finite)
    (hx : Algebra.adjoin R s = ⊤) (hint : ∀ a ∈ s, f.toRingHom.IsIntegralElem a) :
    f.Finite := by
  let := f.toRingHom.toAlgebra
  have := IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
  have htop : Algebra.adjoin B s = ⊤ :=
    Subalgebra.restrictScalars_injective R (by simp [Algebra.Subalgebra.restrictScalars_adjoin, hx])
  refine Module.finite_def.mpr ?_
  rw [← Algebra.top_toSubmodule, ← htop]
  exact fg_adjoin_of_finite hs hint

/-- An algebra homomorphism is integral-valued if its values on a set of algebra generators
are integral over the base ring. -/
theorem AlgHom.isIntegral_of_adjoin_eq_top {R A B : Type*} [CommRing R] [Semiring A] [CommRing B]
    [Algebra R A] [Algebra R B] (φ : A →ₐ[R] B) {s : Set A} (hgen : Algebra.adjoin R s = ⊤)
    (hs : ∀ x ∈ s, IsIntegral R (φ x)) (a : A) : IsIntegral R (φ a) := by
  have hle : Algebra.adjoin R s ≤ (integralClosure R B).comap φ := by
    apply Algebra.adjoin_le
    intro x hx
    rw [SetLike.mem_coe, Subalgebra.mem_comap, mem_integralClosure_iff]
    exact hs x hx
  rw [hgen] at hle
  have ha := hle (Algebra.mem_top : a ∈ (⊤ : Subalgebra R A))
  rwa [Subalgebra.mem_comap, mem_integralClosure_iff] at ha

/-- If `b x` is integral over `R` for a natural number `b`, then so is `b ^ n x ^ j` for
`j ≤ n`. -/
theorem IsIntegral.natCast_pow_mul_pow {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {x : A} {b : ℕ} (hbx : IsIntegral R ((b : A) * x)) {j n : ℕ} (hj : j ≤ n) :
    IsIntegral R ((b : A) ^ n * x ^ j) := by
  -- Write `b ^ n x ^ j` as the natural-number multiple `b ^ l • (b x) ^ j`, using that the cast
  -- of `b` commutes with `x`.
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' hj
  rw [pow_add, mul_assoc, ← (Nat.cast_commute b x).mul_pow, ← Nat.cast_pow, ← nsmul_eq_mul]
  exact (hbx.pow j).smul _

/-- In a commutative star algebra over a commutative star ring, the conjugate of an integral
element is integral: conjugating the coefficients of a monic polynomial killing `x` gives a monic
polynomial killing `star x`. -/
theorem IsIntegral.star {R A : Type*} [CommRing R] [StarRing R] [CommRing A]
    [StarRing A] [Algebra R A] [StarModule R A] {x : A} (hx : IsIntegral R x) :
    IsIntegral R (star x) :=
  hx.map_of_comp_eq (starRingEnd R) (starRingEnd A)
    (RingHom.ext fun r ↦ algebraMap_star_comm r)

/-- Every finite-order element of a ring is integral over `ℤ`: it is a root of the monic
polynomial `X ^ orderOf x - 1`. -/
theorem IsOfFinOrder.isIntegral {A : Type*} [Ring A] {x : A} (hx : IsOfFinOrder x) :
    IsIntegral ℤ x :=
  .of_pow hx.orderOf_pos (by simpa [pow_orderOf_eq_one] using isIntegral_one)

/-- Every finite-order element of an algebra over a nontrivial commutative ring `R` is algebraic
over `R`, being integral over `ℤ`. -/
theorem IsOfFinOrder.isAlgebraic (R : Type*) {A : Type*} [CommRing R] [Nontrivial R] [Ring A]
    [Algebra R A] {x : A} (hx : IsOfFinOrder x) : IsAlgebraic R x :=
  hx.isIntegral.tower_top.isAlgebraic

/-- Over a finite commutative ring `R`, a nonzero element of a domain that is integral over `R`
has finite order: the subalgebra it generates is a finite `R`-module, hence a finite set, so two
distinct powers of the element coincide. This is the converse of `IsOfFinOrder.isAlgebraic` over
a finite field. -/
theorem IsIntegral.isOfFinOrder {R A : Type*} [CommRing R] [Finite R] [Ring A] [IsDomain A]
    [Algebra R A] {x : A} (hx : IsIntegral R x) (hx0 : x ≠ 0) : IsOfFinOrder x := by
  have := Algebra.finite_adjoin_simple_of_isIntegral hx
  have := Module.finite_of_finite R (M := Algebra.adjoin R {x})
  obtain ⟨a, b, hab, he⟩ := Finite.exists_ne_map_eq_of_infinite fun n : ℕ ↦
    (⟨x ^ n, pow_mem (Algebra.self_mem_adjoin_singleton R x) n⟩ : Algebra.adjoin R {x})
  have he : x ^ a = x ^ b := congrArg Subtype.val he
  -- From `x ^ m = x ^ n` with `m < n`, cancel `x ^ m` to get `x ^ (n - m) = 1`.
  have key {m n : ℕ} (hmn : m < n) (h : x ^ m = x ^ n) : IsOfFinOrder x := by
    refine isOfFinOrder_iff_pow_eq_one.2 ⟨n - m, Nat.sub_pos_of_lt hmn,
      mul_left_cancel₀ (pow_ne_zero m hx0) ?_⟩
    rw [← pow_add, Nat.add_sub_cancel' hmn.le, mul_one, h]
  exact hab.lt_or_gt.elim (fun h ↦ key h he) fun h ↦ key h he.symm

/-- An element `x` of an `R`-algebra with `x ^ n = x` for some `n ≠ 1` is integral over `R`: for
`n > 1` it is a root of the monic polynomial `X ^ n - X`, and for `n = 0` it is `1`, a root of
`X - 1`. -/
theorem TauCeti.isIntegral_of_pow_eq_self {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {x : A}
    {n : ℕ} (hn : n ≠ 1) (h : x ^ n = x) : IsIntegral R x := by
  rcases Nat.lt_or_gt_of_ne hn with hn | hn
  · rw [Nat.lt_one_iff.mp hn, pow_zero] at h
    exact h ▸ isIntegral_one
  · exact ⟨Polynomial.X ^ n - Polynomial.X,
      Polynomial.monic_X_pow_sub (Polynomial.degree_X_le.trans_lt (by exact_mod_cast hn)),
      by simp [h]⟩

/-- The values of a homomorphism from a finite monoid to the units of a ring are integral
over `ℤ`. -/
theorem MonoidHom.isIntegral_coe_apply {A G : Type*} [Ring A] [Monoid G] [Finite G]
    (χ : G →* Aˣ) (g : G) : IsIntegral ℤ ((χ g : Aˣ) : A) :=
  -- The powers of `χ g` lie in the finite range of `χ`, so `χ g` has finite order.
  ((Units.coeHom A).isOfFinOrder <| finite_powers.1 <| (Set.finite_range χ).subset <| by
    rintro _ ⟨k, rfl⟩
    exact ⟨g ^ k, map_pow χ g k⟩).isIntegral

open scoped IsMulCommutative in
/-- **Finitely many commuting integral elements generate a finite subalgebra.** If `s` is a finite
set of pairwise commuting elements of an `R`-algebra `A`, each integral over `R`, then the
subalgebra they generate is a finitely generated `R`-module. The algebra `A` need not be
commutative. This extends Mathlib's `fg_adjoin_of_finite`, which requires `A` to be
commutative. -/
theorem Set.Finite.fg_adjoin_of_pairwise_commute {R A : Type*} [CommRing R] [Ring A]
    [Algebra R A] {s : Set A} (hfs : s.Finite) (hcomm : s.Pairwise Commute)
    (his : ∀ x ∈ s, IsIntegral R x) :
    (Subalgebra.toSubmodule (Algebra.adjoin R s)).FG := by
  -- Apply Mathlib's `fg_adjoin_of_finite` inside the subalgebra `S` generated by `s`, which is
  -- commutative, and map the result back to `A`.
  let S := Algebra.adjoin R s
  have : IsMulCommutative S := Algebra.isMulCommutative_adjoin R hcomm
  have := fg_adjoin_of_finite (R := R) (hfs.preimage Subtype.val_injective.injOn) fun x hx ↦ by
    rw [← isIntegral_algHom_iff S.val Subtype.val_injective, Subalgebra.coe_val]
    exact his x (Set.mem_preimage.mp hx)
  rw [Algebra.adjoin_adjoin_coe_preimage] at this
  simpa only [← Subalgebra.map_toSubmodule, Algebra.map_top, Subalgebra.range_val] using
    this.map S.val.toLinearMap

namespace TauCeti

/-- An injective ring homomorphism preserves and reflects integrality over `ℤ`. -/
theorem isIntegral_int_map_iff {A B F : Type*} [Ring A] [Ring B] [FunLike F A B]
    [RingHomClass F A B] (f : F) (hf : Function.Injective f) {x : A} :
    IsIntegral ℤ (f x) ↔ IsIntegral ℤ x :=
  isIntegral_algHom_iff (f : A →+* B).toIntAlgHom hf

/-- If every element of `P` maps to an element of `L` integral over `R`, then every element of `L`
integral over `P` is integral over `R`. No algebra structure between `R` and `P` is needed. -/
theorem isIntegral_trans_common {R P L : Type*} [CommRing R] [CommRing P]
    [CommRing L] [Algebra R L] [Algebra P L]
    (hP : ∀ x : P, IsIntegral R (algebraMap P L x)) {x : L}
    (hx : IsIntegral P x) : IsIntegral R x := by
  -- Lift the monic equation of `x` over `P` to the integral closure of `R` in `L`, following the
  -- proof of Mathlib's `IsIntegral.of_aeval_monic_of_isIntegral_coeff`.
  obtain ⟨p, hpm, hpx⟩ := hx
  obtain ⟨q, hqp, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    (f := algebraMap (integralClosure R L) L) (p := p.map (algebraMap P L))
    ((Polynomial.lifts_iff_coeff_lifts _).mpr fun i ↦
      ⟨⟨_, hP (p.coeff i)⟩, (Polynomial.coeff_map _ i).symm⟩) (hpm.map _)
  exact isIntegral_trans x ⟨q, hqm, by rw [← Polynomial.eval_map, hqp, Polynomial.eval_map, hpx]⟩

/-- An element of a field extension of `A` that is a quotient of elements of `A` and is integral
over `A` has its numerator divisible by its denominator, when `A` is integrally closed. -/
theorem dvd_of_isIntegral_div
    {A L : Type*} [CommRing A]
    [IsIntegrallyClosed A] [Field L] [Algebra A L] [FaithfulSMul A L] {a d : A} (hd : d ≠ 0)
    (h : IsIntegral A (algebraMap A L a / algebraMap A L d)) : d ∣ a := by
  have hinj : Function.Injective (algebraMap A L) := FaithfulSMul.algebraMap_injective A L
  have : IsDomain A := hinj.isDomain (algebraMap A L)
  let f : FractionRing A →ₐ[A] L := IsFractionRing.liftAlgHom (g := Algebra.ofId A L) hinj
  have hf : Function.Injective f := (f : FractionRing A →+* L).injective
  have hdF : algebraMap A (FractionRing A) d ≠ 0 := fun h' =>
    hd (IsFractionRing.injective A (FractionRing A) (by rw [h', map_zero]))
  have hw : f (algebraMap A (FractionRing A) a / algebraMap A (FractionRing A) d) =
      algebraMap A L a / algebraMap A L d := by
    rw [map_div₀, AlgHom.commutes, AlgHom.commutes]
  obtain ⟨e, he⟩ := IsIntegrallyClosed.isIntegral_iff.mp ((isIntegral_algHom_iff f hf).mp (hw ▸ h))
  refine ⟨e, IsFractionRing.injective A (FractionRing A) ?_⟩
  rw [map_mul, he, mul_div_cancel₀ _ hdF]

/-- **Clearing the denominators of a polynomial at a root.** If `x` is a root of `q`, then
`lc(q) ^ d * p(x)` is integral over `R` for every `p` of degree at most `d`. For `p = X` and
`d = 1` this is Mathlib's `isIntegral_leadingCoeff_smul`. -/
theorem isIntegral_leadingCoeff_pow_mul_aeval {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] {q p : Polynomial R} {x : A} (hx : Polynomial.aeval x q = 0) {d : ℕ}
    (hp : p.natDegree ≤ d) :
    IsIntegral R (algebraMap R A q.leadingCoeff ^ d * Polynomial.aeval x p) := by
  have hqx : IsIntegral R (algebraMap R A q.leadingCoeff ^ 1 * x) := by
    simpa [Algebra.smul_def] using isIntegral_leadingCoeff_smul q x hx
  rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hp)]
  refine IsIntegral.pow_mul_sum fun i hi ↦ ?_
  rw [Algebra.smul_def, mul_left_comm]
  refine isIntegral_algebraMap.mul ?_
  simpa using (hqx.pow_mul_mul_pow (Commute.all _ _) i).pow_mul_of_le isIntegral_algebraMap
    (by simpa using Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))

/-- If `l` and every `l x` for `x ∈ S` are integral over `R`, then
`l ^ S.card * ∏ x ∈ S.erase a, (a - x)` is integral over `R` for every `a ∈ S`. -/
theorem isIntegral_pow_card_mul_prod_sub {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [DecidableEq A] {S : Finset A} {l a : A} (ha : a ∈ S) (hl : IsIntegral R l)
    (hS : ∀ x ∈ S, IsIntegral R (l * x)) :
    IsIntegral R (l ^ S.card * ∏ x ∈ S.erase a, (a - x)) := by
  rw [← Finset.card_erase_add_one ha, pow_succ', mul_assoc, Finset.pow_card_mul_prod]
  refine hl.mul (IsIntegral.prod _ fun x hx ↦ ?_)
  rw [mul_sub]
  exact (hS a ha).sub (hS x (Finset.mem_of_mem_erase hx))

/-- If `b x` is integral over `ℤ` for a nonzero natural number `b`, then `x` is integral over
`ℚ`. -/
theorem isIntegral_rat_of_isIntegral_natCast_mul {A : Type*} [Ring A] [Algebra ℚ A] {x : A}
    {b : ℕ} (hb : b ≠ 0) (hbx : IsIntegral ℤ ((b : A) * x)) : IsIntegral ℚ x := by
  -- `b` becomes a unit over `ℚ`, with inverse `algebraMap ℚ A b⁻¹`.
  refine .of_mul_unit (y := (b : A)) (r := (b : ℚ)⁻¹) ?_ ?_
  · rw [← map_natCast (algebraMap ℚ A), ← map_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hb),
      map_one]
  · rw [← Nat.cast_comm]
    exact hbx.tower_top

/-- If `(g ^ n + c) ^ m = z * (g ^ n) ^ k` with `0 < n`, `k < m`, and both `c` and `z`
integral over `R`, then `g` is integral over `R`. The degree bound makes the relation monic
in `g ^ n` over the integral closure, and integrality descends from this positive power. -/
theorem isIntegral_of_pow_add_pow_eq_mul_pow {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] {z c g : A} (hz : IsIntegral R z) (hc : IsIntegral R c)
    {n m k : ℕ} (hn : 0 < n) (hk : k < m)
    (hg : (g ^ n + c) ^ m = z * (g ^ n) ^ k) : IsIntegral R g := by
  let z' : integralClosure R A := ⟨z, hz⟩
  let c' : integralClosure R A := ⟨c, hc⟩
  have hpow : IsIntegral (integralClosure R A) (g ^ n) := by
    refine ⟨(Polynomial.X + Polynomial.C c') ^ m -
      Polynomial.C z' * Polynomial.X ^ k, ?_, ?_⟩
    · monicity!; simp [hk.le, hk.not_ge]
    · simpa only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_add,
        Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X,
        Subalgebra.algebraMap_apply] using sub_eq_zero.mpr hg
  exact isIntegral_trans g (hpow.of_pow hn)

end TauCeti

open Polynomial in
/-- **A polynomial with integral coefficients takes integral values at integral elements.** If
`x` is integral over `R` and the coefficients of `p ∈ S[X]` become integral over `R` in `A`, then
`p(x)` is integral over `R`. -/
theorem IsIntegral.aeval {R S A : Type*} [CommRing R] [CommSemiring S] [CommRing A] [Algebra R A]
    [Algebra S A] {x : A} (hx : IsIntegral R x) {p : S[X]}
    (hp : ∀ i, IsIntegral R (algebraMap S A (p.coeff i))) : IsIntegral R (aeval x p) := by
  rw [aeval_eq_sum_range]
  exact IsIntegral.sum _ fun i _ ↦ by
    rw [Algebra.smul_def]
    exact (hp i).mul (hx.pow i)

/-- **If `y ^ 2 + b * y + c = 0` with `b` and `c` integral over `R` and commuting with each other,
then `y` is integral over `R`.**
`y`, `b` and `c` live in an arbitrary `R`-algebra `A`, which need not be commutative, and `y`
need not commute with `b` or `c`. The relation is an equation in `A` rather than a statement about
`Polynomial.aeval`, so a caller supplies whatever identity it already holds. -/
theorem IsIntegral.of_sq_add_mul_add_eq_zero {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {b c y : A} (hb : IsIntegral R b) (hc : IsIntegral R c) (hbc : Commute b c)
    (h : y ^ 2 + b * y + c = 0) : IsIntegral R y := by
  -- The subalgebra `S` generated by `b` and `c` is finite over `R`, because `b` and `c` are
  -- integral and commute with each other.
  let S := Algebra.adjoin R {b, c}
  have hS : (Subalgebra.toSubmodule S).FG :=
    (Set.toFinite {b, c}).fg_adjoin_of_pairwise_commute
      (Set.pairwise_pair_of_symm_of_refl.mpr hbc)
      (by simpa only [Set.forall_mem_insert, Set.forall_mem_singleton] using And.intro hb hc)
  have hbS : b ∈ S := Algebra.subset_adjoin (Set.mem_insert b {c})
  have hcS : c ∈ S := Algebra.subset_adjoin (Set.mem_insert_of_mem b (Set.mem_singleton c))
  -- Right multiplication by `y` preserves the finitely generated `R`-module `M = S + S * y`,
  -- which contains `1`.
  let M := Subalgebra.toSubmodule S ⊔ (Subalgebra.toSubmodule S).map (LinearMap.mulRight R y)
  refine (hS.sup (hS.map _)).isIntegral_of_forall_mul_mem (M := M)
    (Submodule.mem_sup_left (S.mem_toSubmodule.mpr S.one_mem)) fun m hm ↦ ?_
  obtain ⟨s, hs, _, hty, rfl⟩ := Submodule.mem_sup.mp hm
  obtain ⟨t, ht, rfl⟩ := Submodule.mem_map.mp hty
  rw [Subalgebra.mem_toSubmodule] at hs ht
  have hy : y * y = -c - b * y := by
    rw [← pow_two]; exact eq_sub_of_add_eq (eq_neg_of_add_eq_zero_left h)
  have : (s + t * y) * y = -(t * c) + (s - t * b) * y := by
    simp only [add_mul, sub_mul, mul_sub, mul_neg, mul_assoc, hy]; abel
  rw [LinearMap.mulRight_apply, this]
  refine Submodule.add_mem_sup (S.mem_toSubmodule.mpr (neg_mem (S.mul_mem ht hcS))) ?_
  simpa only [LinearMap.mulRight_apply] using Submodule.mem_map_of_mem
    (f := LinearMap.mulRight R y) (S.mem_toSubmodule.mpr (sub_mem hs (S.mul_mem ht hbS)))

/-- **A positive finite rank forces integrality**: if `0 < Module.finrank K L` for a commutative
ring `K` with the strong rank condition (for example a nontrivial commutative ring) and a free
`K`-algebra `L` (automatic over a field), then `L` is integral over `K`.

This is the composition of Mathlib's `Module.finite_of_finrank_pos` (positive rank gives a finite
module) and `Algebra.IsIntegral.of_finite` (finite algebras are integral). -/
theorem Algebra.IsIntegral.of_finrank_pos {K L : Type*} [CommRing K] [Ring L] [Algebra K L]
    [StrongRankCondition K] [Module.Free K L] (h : 0 < Module.finrank K L) :
    Algebra.IsIntegral K L :=
  haveI := Module.finite_of_finrank_pos h
  Algebra.IsIntegral.of_finite K L

/-- **Units in a subalgebra of an integral algebra**: if `B` is integral over `O` and
`A : Subalgebra O B`, an element `y ∈ A` is a unit in `A` if and only if `(y : B)` is a unit in
`B`. -/
theorem Subalgebra.isUnit_iff_isUnit_val_of_isIntegral {O B : Type*} [CommRing O] [CommRing B]
    [Algebra O B] [Algebra.IsIntegral O B] {A : Subalgebra O B} {y : A} :
    IsUnit y ↔ IsUnit (y : B) := by
  have hint : (A.val : A →+* B).IsIntegral :=
    RingHom.IsIntegral.tower_top (algebraMap O A) (A.val : A →+* B) <| by
      simpa [A.val.comp_algebraMap] using
        (algebraMap_isIntegral_iff.mpr (inferInstance : Algebra.IsIntegral O B))
  have : IsLocalHom (A.val : A →+* B) := hint.isLocalHom Subtype.val_injective
  exact (isUnit_map_iff (A.val : A →+* B) y).symm

open scoped Pointwise in
/-- For a finite set `G` of elements of a commutative `R`-algebra `D` that are integral over `R`,
there is a finite set `S : Finset D` whose `R`-span contains `insert 1 G` and `S * S`. -/
theorem Algebra.exists_finset_subset_span_of_isIntegral {R D : Type*} [CommRing R] [CommRing D]
    [Algebra R D] (G : Set D) [Finite G] (hD : ∀ g ∈ G, IsIntegral R g) :
    ∃ S : Finset D, insert 1 G ∪ (S : Set D) * (S : Set D) ⊆ ↑(Submodule.span R (S : Set D)) := by
  classical
  obtain ⟨S, hS⟩ : (Algebra.adjoin R G).toSubmodule.FG := fg_adjoin_of_finite G.toFinite hD
  refine ⟨S, ?_⟩
  have hS_sub : (S : Set D) ⊆ (Algebra.adjoin R G).toSubmodule := by
    rw [← hS]
    exact Submodule.subset_span
  rw [hS]
  refine Set.union_subset (Set.insert_subset (Algebra.adjoin R G).one_mem Algebra.subset_adjoin) ?_
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact (Algebra.adjoin R G).mul_mem (hS_sub ha) (hS_sub hb)

open Polynomial in
/-- An element `x` of a finitely generated submodule `J` of an algebra over a commutative ring `R`
with `x * J ⊆ J` is integral over `R`. This applies to every element of a finite left ideal, given
as a scalar submodule closed under left multiplication. -/
theorem Submodule.isIntegral_of_mem {R B : Type*} [CommRing R] [Ring B] [Algebra R B]
    (J : Submodule R B) [Module.Finite R J] {x : B} (hxJ : x ∈ J) (hJ : ∀ y ∈ J, x * y ∈ J) :
    IsIntegral R x := by
  -- By Cayley–Hamilton, a monic `p` kills left multiplication by `x` on `J`; evaluating at
  -- `x ∈ J` gives `p (x) * x = 0`.
  obtain ⟨p, hp, hpf⟩ :=
    LinearMap.exists_monic_and_aeval_eq_zero R ((Algebra.lmul R B x).restrict hJ)
  have hpx : aeval x p * x = 0 := by
    have h := Module.End.coe_aeval_restrict_apply (Algebra.lmul R B x) hJ p ⟨x, hxJ⟩
    rw [aeval_algHom_apply, hpf] at h
    simpa using h.symm
  exact ⟨p * X, hp.mul monic_X, by rwa [← aeval_def, map_mul, aeval_X]⟩
