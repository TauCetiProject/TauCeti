/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.RingTheory.PowerSeries.Ideal
public import TauCeti.RingTheory.Polynomial.Cyclotomic.PrimePow

import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Multiplicity
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import TauCeti.RingTheory.PowerSeries.Evaluation
import TauCeti.RingTheory.PowerSeries.Jacobson

/-!
# Quotients of power series rings by cyclotomic factors of `(1 + X) ^ p ^ r - 1`

Let `O` be a commutative ring and `p` a prime. In `O⟦X⟧`, the series `(1 + X) ^ p ^ r - 1`
factors as `X * ∏_{j < r} Φ_{p ^ (j + 1)}(1 + X)`. This file studies the quotients by these
cyclotomic factors, and the quotient by `(1 + X) ^ p ^ r - 1` after `X` is inverted, for instance
in the Laurent series ring `O⸨X⸩`.

For `O = ℤ` this is the algebra behind the Tate construction for the cyclic group of order `p ^ r`
acting on periodic complex K-theory: the coefficient ring of `KU^{tC_{p ^ r}}` is, up to the Bott
periodicity grading, `ℤ⸨X⸩ ⧸ ((1 + X) ^ p ^ r - 1)`. Inverting `X` forces `p` to become
invertible, and the cyclotomic factors become pairwise coprime, so the Chinese remainder theorem
splits the quotient into one factor for each `j < r`; each factor is a field, and every nonzero
integer is a unit in the quotient.

## Main results

* `TauCeti.CyclotomicQuotient.associated_mk_X_pow_totient`: in `O⟦X⟧ ⧸ (Φ_{p ^ (n + 1)}(1 + X))`,
  the class of `X ^ φ(p ^ (n + 1))` is associated to `p`.
* `TauCeti.CyclotomicQuotient.isPrime_span`, `TauCeti.CyclotomicQuotient.isDiscreteValuationRing`:
  if `O` is a noetherian domain with `p ≠ 0` and `(p)` maximal, then `Φ_{p ^ (n + 1)}(1 + X)`
  generates a prime ideal of `O⟦X⟧`, and the quotient is a discrete valuation ring with uniformizer
  the class of `X`.
* `TauCeti.CyclotomicQuotient.isMaximal_span`: under the same hypotheses, after inverting `X` the
  factor `Φ_{p ^ (n + 1)}(1 + X)` generates a maximal ideal.
* `TauCeti.CyclotomicQuotient.isCoprime_algebraMap`: after inverting `X`, distinct factors
  `Φ_{p ^ (i + 1)}(1 + X)` and `Φ_{p ^ (j + 1)}(1 + X)` are coprime.
* `TauCeti.CyclotomicQuotient.quotientEquivPi`: the Chinese remainder decomposition
  `S ⧸ ((1 + X) ^ p ^ r - 1) ≃+* Π_{j < r} S ⧸ (Φ_{p ^ (j + 1)}(1 + X))` for `S` the localization of
  `O⟦X⟧` away from `X`.
* `TauCeti.CyclotomicQuotient.isUnit_mk_intCast`: for `O = ℤ`, every nonzero integer is a unit in
  `S ⧸ ((1 + X) ^ p ^ r - 1)`.

## Implementation notes

The cyclotomic factor is written `((cyclotomic (p ^ (n + 1)) O).comp (X + 1) : O⟦X⟧)`, the image of
the polynomial `Φ_{p ^ (n + 1)}(X + 1)` in `O⟦X⟧`. The discrete valuation ring structure is proved
without Weierstrass preparation: every element is a constant plus a multiple of `X`, constants
outside `(p)` are units because `X` lies in the Jacobson radical, `p` is a unit times a power of
`X`, and Krull's intersection theorem bounds the `X`-adic valuation of nonzero elements.

Identifying the fields `S ⧸ (Φ_{p ^ (j + 1)}(1 + X))` for `O = ℤ` with the cyclotomic fields
`ℚ_p(ζ_{p ^ (j + 1)})` is not done here.

## References

* T. Nikolaus and P. Scholze, *On topological cyclic homology*, Acta Math. 221 (2018), no. 2,
  203–409, for Tate constructions of periodic K-theory.
* L. C. Washington, *Introduction to cyclotomic fields*, 2nd ed., Graduate Texts in Mathematics
  83, Springer (1997), Chapter 7, for `ℤ_p⟦X⟧` and its quotients by `Φ_{p ^ n}(1 + X)`.
-/

public section

open Polynomial

open scoped PowerSeries

namespace TauCeti.CyclotomicQuotient

variable {O : Type*} [CommRing O] (p : ℕ) [hp : Fact p.Prime]

section PowerSeries

/-- In every quotient of `O⟦X⟧`, the class of `X` lies in the Jacobson radical. -/
private theorem mk_X_mem_jacobson (J : Ideal O⟦X⟧) :
    Ideal.Quotient.mk J PowerSeries.X ∈ Ring.jacobson (O⟦X⟧ ⧸ J) :=
  Ring.le_comap_jacobson (Ideal.Quotient.mk J) (PowerSeries.mem_jacobson_iff.mpr (by simp))

private theorem mk_coe (J : Ideal O⟦X⟧) (g : O[X]) :
    Ideal.Quotient.mk J (g : O⟦X⟧) = aeval (Ideal.Quotient.mk J PowerSeries.X) g := by
  simpa only [Ideal.Quotient.mkₐ_eq_mk] using
    PowerSeries.algHom_coe_eq_aeval (Ideal.Quotient.mkₐ O J) g

/-- In a quotient of `O⟦X⟧`, the class of `f` is its constant coefficient plus a multiple of the
class of `X`. -/
private theorem exists_mk_eq_algebraMap_add_mk_X_mul (J : Ideal O⟦X⟧) (f : O⟦X⟧) :
    ∃ g, Ideal.Quotient.mk J f = algebraMap O (O⟦X⟧ ⧸ J) (PowerSeries.constantCoeff f) +
      Ideal.Quotient.mk J PowerSeries.X * Ideal.Quotient.mk J g := by
  obtain ⟨g, hg⟩ := PowerSeries.X_dvd_iff.2 (show PowerSeries.constantCoeff
    (f - PowerSeries.C (PowerSeries.constantCoeff f)) = 0 by simp)
  refine ⟨g, ?_⟩
  have := congrArg (Ideal.Quotient.mk J) hg
  rw [map_sub, map_mul] at this
  rw [← this, ← Ideal.Quotient.mk_algebraMap]
  simp

/-- **`X ^ φ(p ^ (n + 1))` and `p` are associated in `O⟦X⟧ ⧸ (Φ_{p ^ (n + 1)}(1 + X))`.** -/
theorem associated_mk_X_pow_totient (n : ℕ) :
    Associated
      (Ideal.Quotient.mk (Ideal.span {((cyclotomic (p ^ (n + 1)) O).comp (X + 1) : O⟦X⟧)})
        PowerSeries.X ^ (p ^ (n + 1)).totient)
      (p : O⟦X⟧ ⧸ Ideal.span {((cyclotomic (p ^ (n + 1)) O).comp (X + 1) : O⟦X⟧)}) := by
  set J := Ideal.span {((cyclotomic (p ^ (n + 1)) O).comp (X + 1) : O⟦X⟧)}
  set t := Ideal.Quotient.mk J PowerSeries.X
  have hroot : (cyclotomic (p ^ (n + 1)) (O⟦X⟧ ⧸ J)).IsRoot (t + 1) := by
    have h := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self
      ((cyclotomic (p ^ (n + 1)) O).comp (X + 1) : O⟦X⟧))
    rwa [mk_coe, aeval_comp, map_add, aeval_X, map_one, aeval_def, eval₂_eq_eval_map,
      map_cyclotomic] at h
  have h := associated_sub_one_pow_totient_of_isRoot_cyclotomic_prime_pow p hroot
    (by rw [add_sub_cancel_right]; exact mk_X_mem_jacobson J)
  rwa [add_sub_cancel_right] at h

/-- `p` is a multiple of the class of `X` in `O⟦X⟧ ⧸ (Φ_{p ^ (n + 1)}(1 + X))`. -/
private theorem exists_natCast_eq_mk_X_mul (n : ℕ) :
    ∃ w, (p : O⟦X⟧ ⧸ Ideal.span {((cyclotomic (p ^ (n + 1)) O).comp (X + 1) : O⟦X⟧)}) =
      Ideal.Quotient.mk (Ideal.span {((cyclotomic (p ^ (n + 1)) O).comp (X + 1) : O⟦X⟧)})
        PowerSeries.X * w := by
  set J := Ideal.span {((cyclotomic (p ^ (n + 1)) O).comp (X + 1) : O⟦X⟧)}
  obtain ⟨u, hu⟩ := associated_mk_X_pow_totient (O := O) p n
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_one_of_ne_zero
    (Nat.totient_pos.2 (pow_pos hp.out.pos (n + 1))).ne'
  rw [hk, pow_succ _ k] at hu
  refine ⟨Ideal.Quotient.mk J PowerSeries.X ^ k * u, ?_⟩
  rw [← hu]
  ring

/-- **Units of `O⟦X⟧ ⧸ (Φ_{p ^ (n + 1)}(1 + X))`.** If `(p)` is a maximal ideal of `O`, the class
of a power series whose constant coefficient does not lie in `(p)` is a unit. -/
theorem isUnit_mk_of_constantCoeff_notMem (hpm : (Ideal.span {(p : O)}).IsMaximal) (n : ℕ)
    {f : O⟦X⟧} (hf : PowerSeries.constantCoeff f ∉ Ideal.span {(p : O)}) :
    IsUnit (Ideal.Quotient.mk
      (Ideal.span {((cyclotomic (p ^ (n + 1)) O).comp (X + 1) : O⟦X⟧)}) f) := by
  set J := Ideal.span {((cyclotomic (p ^ (n + 1)) O).comp (X + 1) : O⟦X⟧)}
  set t := Ideal.Quotient.mk J PowerSeries.X
  obtain ⟨y, i, hi, hyi⟩ := hpm.exists_inv hf
  obtain ⟨m, rfl⟩ := Ideal.mem_span_singleton'.1 hi
  obtain ⟨w, hw⟩ := exists_natCast_eq_mk_X_mul (O := O) p n
  obtain ⟨g, hf'⟩ := exists_mk_eq_algebraMap_add_mk_X_mul J f
  have hyi' := congrArg (algebraMap O (O⟦X⟧ ⧸ J)) hyi
  rw [map_add, map_mul, map_mul, map_natCast, map_one, hw] at hyi'
  refine isUnit_of_mul_isUnit_left (y := algebraMap O _ y)
    (Ideal.isUnit_of_sub_one_mem_jacobson _ ?_)
  have heq : Ideal.Quotient.mk J f * algebraMap O _ y - 1 =
      t * (Ideal.Quotient.mk J g * algebraMap O _ y - algebraMap O _ m * w) := by
    rw [hf']
    linear_combination hyi'
  rw [heq]
  exact Ideal.mul_mem_right _ _ (mk_X_mem_jacobson J)

/-- Every element of `O⟦X⟧ ⧸ (Φ_{p ^ (n + 1)}(1 + X))` is a multiple of the class of `X` or a
unit, when `(p)` is a maximal ideal of `O`. -/
theorem mem_span_mk_X_or_isUnit (hpm : (Ideal.span {(p : O)}).IsMaximal) (n : ℕ)
    (b : O⟦X⟧ ⧸ Ideal.span {((cyclotomic (p ^ (n + 1)) O).comp (X + 1) : O⟦X⟧)}) :
    b ∈ Ideal.span {(Ideal.Quotient.mk
      (Ideal.span {((cyclotomic (p ^ (n + 1)) O).comp (X + 1) : O⟦X⟧)}) PowerSeries.X)} ∨
      IsUnit b := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective b
  by_cases hf : PowerSeries.constantCoeff f ∈ Ideal.span {(p : O)}
  · left
    obtain ⟨m, hm⟩ := Ideal.mem_span_singleton'.1 hf
    obtain ⟨w, hw⟩ := exists_natCast_eq_mk_X_mul (O := O) p n
    obtain ⟨g, hg⟩ := exists_mk_eq_algebraMap_add_mk_X_mul
      (Ideal.span {((cyclotomic (p ^ (n + 1)) O).comp (X + 1) : O⟦X⟧)}) f
    rw [Ideal.mem_span_singleton', hg, ← hm, map_mul, map_natCast, hw]
    exact ⟨algebraMap O _ m * w + Ideal.Quotient.mk _ g, by ring⟩
  · exact Or.inr (isUnit_mk_of_constantCoeff_notMem p hpm n hf)

/-- If `O` is a domain in which `p` is a nonzero nonunit, no power of `X` is divisible by
`Φ_{p ^ (n + 1)}(1 + X)` in `O⟦X⟧`. -/
theorem mk_X_pow_ne_zero [IsDomain O] (hp0 : (p : O) ≠ 0) (hpu : ¬IsUnit (p : O)) (n k : ℕ) :
    Ideal.Quotient.mk (Ideal.span {((cyclotomic (p ^ (n + 1)) O).comp (X + 1) : O⟦X⟧)})
      PowerSeries.X ^ k ≠ 0 := by
  rw [← map_pow, Ne, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  intro h
  obtain ⟨i, -, hi⟩ := (dvd_prime_pow PowerSeries.prime_X k).1 h
  have hc : PowerSeries.constantCoeff
      ((cyclotomic (p ^ (n + 1)) O).comp (X + 1) : O⟦X⟧) = p := by
    simp [Polynomial.constantCoeff_coe]
  rcases i with _ | i
  · rw [pow_zero, associated_one_iff_isUnit] at hi
    exact hpu (hc ▸ hi.map PowerSeries.constantCoeff)
  · have hX : PowerSeries.X ∣ ((cyclotomic (p ^ (n + 1)) O).comp (X + 1) : O⟦X⟧) :=
      (dvd_pow_self _ i.succ_ne_zero).trans hi.symm.dvd
    rw [PowerSeries.X_dvd_iff, hc] at hX
    exact hp0 hX

/-- **The `X`-adic factorization in `O⟦X⟧ ⧸ (Φ_{p ^ (n + 1)}(1 + X))`.** If `O` is noetherian
and `(p)` is a maximal ideal of `O`, every nonzero element is a power of the class of `X` times a
unit. -/
theorem exists_eq_mk_X_pow_mul_of_ne_zero [IsNoetherianRing O]
    (hpm : (Ideal.span {(p : O)}).IsMaximal) (n : ℕ)
    {b : O⟦X⟧ ⧸ Ideal.span {((cyclotomic (p ^ (n + 1)) O).comp (X + 1) : O⟦X⟧)}}
    (hb : b ≠ 0) :
    ∃ (k : ℕ) (u : O⟦X⟧ ⧸ Ideal.span {((cyclotomic (p ^ (n + 1)) O).comp (X + 1) : O⟦X⟧)}),
      IsUnit u ∧ b = Ideal.Quotient.mk
        (Ideal.span {((cyclotomic (p ^ (n + 1)) O).comp (X + 1) : O⟦X⟧)})
          PowerSeries.X ^ k * u := by
  set t := Ideal.Quotient.mk (Ideal.span {((cyclotomic (p ^ (n + 1)) O).comp (X + 1) : O⟦X⟧)})
    PowerSeries.X
  -- Krull's intersection theorem, for the ideal `(t)` inside the Jacobson radical.
  have hK : ⨅ i : ℕ, Ideal.span {t} ^ i = ⊥ := by
    have := Ideal.iInf_pow_smul_eq_bot_of_le_jacobson
      (M := O⟦X⟧ ⧸ Ideal.span {((cyclotomic (p ^ (n + 1)) O).comp (X + 1) : O⟦X⟧)})
      (Ideal.span {t}) (Ideal.span_le.2 (Set.singleton_subset_iff.2 (mk_X_mem_jacobson _)))
    simpa only [smul_eq_mul, Ideal.mul_top] using this
  have hfin : FiniteMultiplicity t b := by
    by_contra h
    simp only [FiniteMultiplicity, not_exists, not_not] at h
    refine hb (Ideal.mem_bot.1 (hK ▸ Ideal.mem_iInf.2 fun i ↦ ?_))
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact (pow_dvd_pow t i.le_succ).trans (h i)
  obtain ⟨u, hu, hut⟩ := hfin.exists_eq_pow_mul_and_not_dvd
  refine ⟨_, u, ?_, hu⟩
  rcases mem_span_mk_X_or_isUnit p hpm n u with h | h
  · exact absurd (Ideal.mem_span_singleton.1 h) hut
  · exact h

/-- **`Φ_{p ^ (n + 1)}(1 + X)` generates a prime ideal of `O⟦X⟧`** when `O` is a noetherian
domain in which `p` is nonzero and generates a maximal ideal, for instance `O = ℤ` or `O = ℤ_p`. -/
theorem isPrime_span [IsDomain O] [IsNoetherianRing O] (hp0 : (p : O) ≠ 0)
    (hpm : (Ideal.span {(p : O)}).IsMaximal) (n : ℕ) :
    (Ideal.span {((cyclotomic (p ^ (n + 1)) O).comp (X + 1) : O⟦X⟧)}).IsPrime := by
  have hpu : ¬IsUnit (p : O) := fun h ↦ hpm.ne_top (Ideal.span_singleton_eq_top.2 h)
  have hne := mk_X_pow_ne_zero p hp0 hpu n
  rw [← Ideal.Quotient.isDomain_iff_prime]
  have : Nontrivial
      (O⟦X⟧ ⧸ Ideal.span {((cyclotomic (p ^ (n + 1)) O).comp (X + 1) : O⟦X⟧)}) :=
    ⟨⟨1, 0, by simpa using hne 0⟩⟩
  have : NoZeroDivisors
      (O⟦X⟧ ⧸ Ideal.span {((cyclotomic (p ^ (n + 1)) O).comp (X + 1) : O⟦X⟧)}) := by
    refine ⟨fun {a b} hab ↦ ?_⟩
    by_contra! h
    obtain ⟨k, u, hu, rfl⟩ := exists_eq_mk_X_pow_mul_of_ne_zero p hpm n h.1
    obtain ⟨l, v, hv, rfl⟩ := exists_eq_mk_X_pow_mul_of_ne_zero p hpm n h.2
    refine hne (k + l) ((hu.mul hv).mul_left_eq_zero.1 ?_)
    rw [← hab]
    ring
  exact NoZeroDivisors.to_isDomain _

/-- The class of `X` is irreducible in `O⟦X⟧ ⧸ (Φ_{p ^ (n + 1)}(1 + X))`. -/
theorem irreducible_mk_X [IsDomain O] [IsNoetherianRing O] (hp0 : (p : O) ≠ 0)
    (hpm : (Ideal.span {(p : O)}).IsMaximal) (n : ℕ) :
    Irreducible (Ideal.Quotient.mk
      (Ideal.span {((cyclotomic (p ^ (n + 1)) O).comp (X + 1) : O⟦X⟧)}) PowerSeries.X) := by
  have := isPrime_span p hp0 hpm n
  set t := Ideal.Quotient.mk (Ideal.span {((cyclotomic (p ^ (n + 1)) O).comp (X + 1) : O⟦X⟧)})
    PowerSeries.X
  have ht0 : t ≠ 0 := by
    simpa using mk_X_pow_ne_zero p hp0 (fun h ↦ hpm.ne_top (Ideal.span_singleton_eq_top.2 h)) n 1
  -- `t` lies in the Jacobson radical, so it is not a unit.
  have htu : ¬IsUnit t := by
    intro h
    obtain ⟨s, hs⟩ := h.exists_right_inv
    have h1 := Ideal.isUnit_of_sub_one_mem_jacobson (1 - t * s) (by
      rw [sub_sub_cancel_left]
      exact neg_mem (Ideal.mul_mem_right s _ (mk_X_mem_jacobson _)))
    rw [hs, sub_self] at h1
    exact not_isUnit_zero h1
  refine ⟨htu, fun a b hab ↦ ?_⟩
  obtain ⟨ha, hb⟩ : a ≠ 0 ∧ b ≠ 0 := by
    constructor <;> rintro rfl <;> exact ht0 (by simpa using hab)
  obtain ⟨i, u, hu, rfl⟩ := exists_eq_mk_X_pow_mul_of_ne_zero p hpm n ha
  obtain ⟨j, v, hv, rfl⟩ := exists_eq_mk_X_pow_mul_of_ne_zero p hpm n hb
  rcases i with _ | i
  · exact Or.inl (by simpa using hu)
  rcases j with _ | j
  · exact Or.inr (by simpa using hv)
  -- Otherwise `t = t ^ (i + j + 2) u v`, so `t` would divide `1`.
  refine absurd (IsUnit.of_mul_eq_one (t ^ (i + j) * u * v) (mul_left_cancel₀ ht0 ?_)) htu
  rw [mul_one]
  conv_rhs => rw [hab]
  ring

/-- **`O⟦X⟧ ⧸ (Φ_{p ^ (n + 1)}(1 + X))` is a discrete valuation ring with uniformizer `X`**
when `O` is a noetherian domain in which `p` is nonzero and generates a maximal ideal. -/
theorem isDiscreteValuationRing [IsDomain O] [IsNoetherianRing O] (hp0 : (p : O) ≠ 0)
    (hpm : (Ideal.span {(p : O)}).IsMaximal) (n : ℕ) :
    have := isPrime_span p hp0 hpm n
    IsDiscreteValuationRing
      (O⟦X⟧ ⧸ Ideal.span {((cyclotomic (p ^ (n + 1)) O).comp (X + 1) : O⟦X⟧)}) := by
  have := isPrime_span p hp0 hpm n
  exact IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
    ⟨_, irreducible_mk_X p hp0 hpm n, fun hb ↦ by
      obtain ⟨k, u, hu, rfl⟩ := exists_eq_mk_X_pow_mul_of_ne_zero p hpm n hb
      exact ⟨k, hu.unit, rfl⟩⟩

end PowerSeries

section Localization

variable {S : Type*} [CommRing S] [Algebra O⟦X⟧ S]

omit hp in
private theorem map_span_singleton (f : O⟦X⟧) :
    Ideal.map (algebraMap O⟦X⟧ S) (Ideal.span {f}) = Ideal.span {algebraMap O⟦X⟧ S f} := by
  rw [Ideal.map_span, Set.image_singleton]

omit hp in
private theorem span_le_comap (f : O⟦X⟧) :
    Ideal.span {f} ≤ (Ideal.span {algebraMap O⟦X⟧ S f}).comap (algebraMap O⟦X⟧ S) :=
  Ideal.map_le_iff_le_comap.1 (map_span_singleton f).le

/-- The image of an element of `O` outside the maximal ideal `(p)` is a unit modulo
`Φ_{p ^ (n + 1)}(1 + X)` in every `O⟦X⟧`-algebra. -/
private theorem isUnit_mk_algebraMap_C_of_notMem (hpm : (Ideal.span {(p : O)}).IsMaximal)
    (n : ℕ) {a : O} (ha : a ∉ Ideal.span {(p : O)}) :
    IsUnit (Ideal.Quotient.mk
      (Ideal.span {algebraMap O⟦X⟧ S ((cyclotomic (p ^ (n + 1)) O).comp (X + 1) : O⟦X⟧)})
      (algebraMap O⟦X⟧ S (PowerSeries.C a))) := by
  have h := (isUnit_mk_of_constantCoeff_notMem p hpm n
    (f := PowerSeries.C a) (by simpa using ha)).map
    (Ideal.quotientMap _ (algebraMap O⟦X⟧ S) (span_le_comap _))
  rwa [Ideal.quotientMap_mk] at h

variable [IsLocalization.Away (PowerSeries.X : O⟦X⟧) S]

/-- After inverting `X`, `p` becomes a unit modulo `Φ_{p ^ (n + 1)}(1 + X)`. -/
theorem isUnit_mk_natCast (n : ℕ) :
    IsUnit (Ideal.Quotient.mk
      (Ideal.span {algebraMap O⟦X⟧ S ((cyclotomic (p ^ (n + 1)) O).comp (X + 1) : O⟦X⟧)})
      (p : S)) := by
  obtain ⟨u, hu⟩ := associated_mk_X_pow_totient (O := O) p n
  have h := congrArg (Ideal.quotientMap _ (algebraMap O⟦X⟧ S) (span_le_comap _)) hu
  rw [map_mul, map_pow, Ideal.quotientMap_mk, map_natCast] at h
  rw [map_natCast, ← h]
  exact (((IsLocalization.Away.algebraMap_isUnit _).map _).pow _).mul (u.isUnit.map _)

/-- **After inverting `X`, `Φ_{p ^ (n + 1)}(1 + X)` generates a maximal ideal**, when `O` is a
noetherian domain in which `p` is nonzero and generates a maximal ideal. The quotient is then
obtained from the discrete valuation ring `O⟦X⟧ ⧸ (Φ_{p ^ (n + 1)}(1 + X))` by inverting its
uniformizer, so it is a field. -/
theorem isMaximal_span [IsDomain O] [IsNoetherianRing O] (hp0 : (p : O) ≠ 0)
    (hpm : (Ideal.span {(p : O)}).IsMaximal) (n : ℕ) :
    (Ideal.span {(algebraMap O⟦X⟧ S
      ((cyclotomic (p ^ (n + 1)) O).comp (X + 1) : O⟦X⟧))}).IsMaximal := by
  set P := Ideal.span {((cyclotomic (p ^ (n + 1)) O).comp (X + 1) : O⟦X⟧)}
  have hpu : ¬IsUnit (p : O) := fun h ↦ hpm.ne_top (Ideal.span_singleton_eq_top.2 h)
  have hdisj : Disjoint (Submonoid.powers (PowerSeries.X : O⟦X⟧) : Set O⟦X⟧) P := by
    rw [Set.disjoint_left]
    rintro _ ⟨k, rfl⟩ hk
    exact mk_X_pow_ne_zero p hp0 hpu n k
      (by rw [← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.2 hk)
  rw [← map_span_singleton]
  have hprime :=
    IsLocalization.isPrime_of_isPrime_disjoint _ S P (isPrime_span p hp0 hpm n) hdisj
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hprime.ne_top
  suffices hq : m.comap (algebraMap O⟦X⟧ S) ≤ P by
    rwa [le_antisymm hle
      ((IsLocalization.map_under (Submonoid.powers PowerSeries.X) S m).symm.le.trans
        (Ideal.map_mono hq))]
  -- An element `f ∉ P` of `m.comap` would make `X ^ k ≡ f v` modulo `P`, so `X ^ k` would lie
  -- in the proper ideal `m.comap`, although `X` becomes a unit in `S`.
  intro f hf
  by_contra hfP
  obtain ⟨k, u, hu, hfu⟩ := exists_eq_mk_X_pow_mul_of_ne_zero p hpm n
    (b := Ideal.Quotient.mk P f) (by rwa [Ne, Ideal.Quotient.eq_zero_iff_mem])
  obtain ⟨v, hv⟩ := Ideal.Quotient.mk_surjective (hu.unit⁻¹ : (O⟦X⟧ ⧸ P)ˣ).val
  have hXk : PowerSeries.X ^ k - f * v ∈ P := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_pow, hfu, hv, mul_assoc,
      IsUnit.mul_val_inv, mul_one, sub_self]
  have hPm : P ≤ m.comap (algebraMap O⟦X⟧ S) := Ideal.map_le_iff_le_comap.1 hle
  have hmem : PowerSeries.X ^ k ∈ m.comap (algebraMap O⟦X⟧ S) := by
    simpa using Ideal.add_mem _ (hPm hXk) (Ideal.mul_mem_right v _ hf)
  rw [Ideal.mem_comap, map_pow] at hmem
  exact hm.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem
    ((IsLocalization.Away.algebraMap_isUnit _).pow k))

/-- **Distinct cyclotomic factors are coprime after inverting `X`**: for `i ≠ j`, the images of
`Φ_{p ^ (i + 1)}(1 + X)` and `Φ_{p ^ (j + 1)}(1 + X)` are coprime. -/
theorem isCoprime_algebraMap {i j : ℕ} (hij : i ≠ j) :
    IsCoprime (algebraMap O⟦X⟧ S ((cyclotomic (p ^ (i + 1)) O).comp (X + 1) : O⟦X⟧))
      (algebraMap O⟦X⟧ S ((cyclotomic (p ^ (j + 1)) O).comp (X + 1) : O⟦X⟧)) := by
  wlog h : i < j generalizing i j
  · exact (this hij.symm (lt_of_le_of_ne (not_lt.1 h) hij.symm)).symm
  -- Modulo `Φ_{p ^ (i + 1)}(1 + X)`, the other factor is `p`, which becomes a unit.
  obtain ⟨c, hc⟩ := map_dvd (coeToPowerSeries.ringHom.comp (compRingHom (X + 1 : O[X])))
    (cyclotomic_prime_pow_dvd_cyclotomic_prime_pow_sub (R := O) p h)
  simp only [RingHom.comp_apply, coe_compRingHom_apply, map_sub, map_natCast,
    coeToPowerSeries.ringHom_apply] at hc
  obtain ⟨y, hy⟩ := (isUnit_mk_natCast (O := O) (S := S) p i).exists_right_inv
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [← map_mul, ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq,
    Ideal.mem_span_singleton'] at hy
  obtain ⟨z, hz⟩ := hy
  have hc' := congrArg (algebraMap O⟦X⟧ S) hc
  rw [map_sub, map_mul, map_natCast] at hc'
  exact ⟨-(z + algebraMap O⟦X⟧ S c * y), y, by linear_combination y * hc' - hz⟩

/-- **The cyclotomic factorization of `(1 + X) ^ p ^ r - 1` after inverting `X`**: the ideal it
generates is the intersection of the ideals generated by `Φ_{p ^ (j + 1)}(1 + X)`, `j < r`. The
remaining factor `Φ_1(1 + X) = X` has become a unit. -/
theorem span_one_add_X_pow_sub_one_eq_iInf (r : ℕ) :
    Ideal.span {algebraMap O⟦X⟧ S ((1 + PowerSeries.X) ^ p ^ r - 1)} =
      ⨅ j : Fin r, Ideal.span
        {algebraMap O⟦X⟧ S ((cyclotomic (p ^ ((j : ℕ) + 1)) O).comp (X + 1) : O⟦X⟧)} := by
  rw [Ideal.iInf_span_singleton fun i j h ↦ isCoprime_algebraMap p (Fin.val_injective.ne h),
    ← map_prod]
  have h := congrArg coeToPowerSeries.ringHom
    (prod_range_cyclotomic_prime_pow_comp_X_add_one (R := O) p r)
  rw [Finset.prod_range_succ', map_mul, map_prod, ← Fin.prod_univ_eq_prod_range] at h
  simp only [pow_zero, cyclotomic_one, sub_comp, X_comp, one_comp, add_sub_cancel_right,
    coeToPowerSeries.ringHom_apply, coe_X, map_sub, map_pow, map_add, map_one] at h
  rw [← h, mul_comm, map_mul, Ideal.span_singleton_mul_left_unit
    (IsLocalization.Away.algebraMap_isUnit (PowerSeries.X : O⟦X⟧))]

/-- **The Chinese remainder decomposition of `S ⧸ ((1 + X) ^ p ^ r - 1)`**, for `S` the ring
obtained from `O⟦X⟧` by inverting `X`, such as the Laurent series ring `O⸨X⸩`: it is the product
of the quotients by the cyclotomic factors `Φ_{p ^ (j + 1)}(1 + X)`, `j < r`. -/
noncomputable def quotientEquivPi (r : ℕ) :
    S ⧸ Ideal.span {algebraMap O⟦X⟧ S ((1 + PowerSeries.X) ^ p ^ r - 1)} ≃+*
      ((j : Fin r) → S ⧸ Ideal.span
        {algebraMap O⟦X⟧ S ((cyclotomic (p ^ ((j : ℕ) + 1)) O).comp (X + 1) : O⟦X⟧)}) :=
  (Ideal.quotEquivOfEq (span_one_add_X_pow_sub_one_eq_iInf p r)).trans
    (Ideal.quotientInfRingEquivPiQuotient _ fun _ _ h ↦
      (Ideal.isCoprime_span_singleton_iff _ _).2
        (isCoprime_algebraMap p (Fin.val_injective.ne h)))

/-- The `j`-th component of `quotientEquivPi` sends the class of `s` to the class of `s`. -/
@[simp]
theorem quotientEquivPi_mk (r : ℕ) (s : S) (j : Fin r) :
    quotientEquivPi (O := O) p r (Ideal.Quotient.mk _ s) j = Ideal.Quotient.mk _ s := by
  rw [quotientEquivPi, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk]
  exact Ideal.quotientInfRingEquivPiQuotient_mk_apply _ _ _

end Localization

section Int

variable {S : Type*} [CommRing S] [Algebra ℤ⟦X⟧ S]
  [IsLocalization.Away (PowerSeries.X : ℤ⟦X⟧) S]

/-- **`S ⧸ ((1 + X) ^ p ^ r - 1)` is rational** when `S` is obtained from `ℤ⟦X⟧` by inverting
`X`, such as `ℤ⸨X⸩`: every nonzero integer becomes a unit. -/
theorem isUnit_mk_intCast (r : ℕ) {m : ℤ} (hm : m ≠ 0) :
    IsUnit (Ideal.Quotient.mk
      (Ideal.span {algebraMap ℤ⟦X⟧ S ((1 + PowerSeries.X) ^ p ^ r - 1)}) (m : S)) := by
  rw [← isUnit_map_iff (quotientEquivPi (O := ℤ) (S := S) p r), Pi.isUnit_iff]
  intro j
  rw [quotientEquivPi_mk]
  obtain ⟨m', hm', hpm'⟩ := (Int.finiteMultiplicity_iff.2
    ⟨by simpa using hp.out.ne_one, hm⟩).exists_eq_pow_mul_and_not_dvd (a := (p : ℤ))
  rw [hm', Int.cast_mul, Int.cast_pow, Int.cast_natCast, map_mul, map_pow]
  refine ((isUnit_mk_natCast p j).pow _).mul ?_
  simpa using isUnit_mk_algebraMap_C_of_notMem (S := S) p (Int.ideal_span_isMaximal_of_prime p)
    j (a := m') (by rwa [Ideal.mem_span_singleton])

end Int

end TauCeti.CyclotomicQuotient
