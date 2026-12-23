/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.PowerSeries.Ideal

import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import Mathlib.RingTheory.Multiplicity
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import TauCeti.RingTheory.PowerSeries.Jacobson

/-!
# Quotients of `O⟦X⟧` that are discrete valuation rings

Let `O` be a commutative ring and `f : O⟦X⟧` a power series whose constant coefficient `ϖ`
generates a maximal ideal of `O`. In `O⟦X⟧ ⧸ (f)` every element is a constant plus a multiple of
the class of `X`, the class of `X` lies in the Jacobson radical, and `ϖ` is a multiple of the
class of `X`. Hence constants outside `(ϖ)` are units, and every element is a multiple of the class
of `X` or a unit. If moreover `O` is a noetherian domain and `ϖ ≠ 0`, Krull's intersection theorem
bounds the `X`-adic valuation of nonzero elements, and `O⟦X⟧ ⧸ (f)` is a discrete valuation ring
with uniformizer the class of `X`; after `X` is inverted, `f` generates a maximal ideal. That `f`
generates a prime ideal needs only `(ϖ)` to be prime, since the class of `X` is then a regular
element generating a prime ideal of the quotient. Examples
are `f = ϖ` (the quotient is `(O ⧸ (ϖ))⟦X⟧`), `f = X ^ 2 + ϖ`, and the cyclotomic factors
`Φ_{p ^ (n + 1)}(1 + X)` over `ℤ` or `ℤ_p`, whose constant coefficient is `p`.

## Main results

* `PowerSeries.exists_mk_eq_algebraMap_add_mk_X_mul`: in every quotient of `O⟦X⟧`, the class of
  `f` is its constant coefficient plus a multiple of the class of `X`.
* `PowerSeries.isUnit_mk_of_constantCoeff_notMem`: in `O⟦X⟧ ⧸ (f)`, the class of a power series
  whose constant coefficient lies outside the maximal ideal `(ϖ)` is a unit.
* `PowerSeries.finiteMultiplicity_mk_X`: if `O` is noetherian, every nonzero element of
  `O⟦X⟧ ⧸ (f)` is divisible by only finitely many powers of the class of `X`.
* `PowerSeries.exists_eq_mk_X_pow_mul_of_ne_zero`: if `O` is noetherian, every nonzero element of
  `O⟦X⟧ ⧸ (f)` is a power of the class of `X` times a unit.
* `PowerSeries.isPrime_span_singleton`: if `O` is a noetherian domain, `ϖ ≠ 0` and `(ϖ)` is prime,
  then `f` generates a prime ideal.
* `PowerSeries.isDiscreteValuationRing_quotient`: if `O` is a noetherian domain, `ϖ ≠ 0` and `(ϖ)`
  is maximal, then `O⟦X⟧ ⧸ (f)` is a discrete valuation ring, with uniformizer the class of `X`
  (`PowerSeries.irreducible_mk_X`).
* `PowerSeries.isMaximal_span_singleton_algebraMap`: under the same hypotheses, after `X` is
  inverted `f` generates a maximal ideal.

## Implementation notes

The discrete valuation ring structure is proved without Weierstrass preparation, through
`IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization`.

## References

* L. C. Washington, *Introduction to cyclotomic fields*, 2nd ed., Graduate Texts in Mathematics
  83, Springer (1997), Chapter 7, for `ℤ_p⟦X⟧` and its quotients.
-/

public section

open scoped PowerSeries

namespace PowerSeries

variable {O : Type*} [CommRing O]

/-- In a quotient of `O⟦X⟧`, the class of `f` is its constant coefficient plus a multiple of the
class of `X`. -/
theorem exists_mk_eq_algebraMap_add_mk_X_mul (J : Ideal O⟦X⟧) (f : O⟦X⟧) :
    ∃ g, Ideal.Quotient.mk J f = algebraMap O (O⟦X⟧ ⧸ J) (constantCoeff f) +
      Ideal.Quotient.mk J X * Ideal.Quotient.mk J g := by
  obtain ⟨g, hg⟩ := X_dvd_iff.2 (show constantCoeff (f - C (constantCoeff f)) = 0 by simp)
  refine ⟨g, ?_⟩
  have := congrArg (Ideal.Quotient.mk J) hg
  rw [map_sub, map_mul] at this
  rw [← this, ← Ideal.Quotient.mk_algebraMap]
  simp

variable {ϖ : O} {f : O⟦X⟧}

/-- If `f` has constant coefficient `ϖ`, then `ϖ` is a multiple of the class of `X` in
`O⟦X⟧ ⧸ (f)`. -/
theorem exists_algebraMap_eq_mk_X_mul (hf : constantCoeff f = ϖ) :
    ∃ w, algebraMap O (O⟦X⟧ ⧸ Ideal.span {f}) ϖ = Ideal.Quotient.mk (Ideal.span {f}) X * w := by
  obtain ⟨g, hg⟩ := exists_mk_eq_algebraMap_add_mk_X_mul (Ideal.span {f}) f
  rw [Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self f), hf] at hg
  exact ⟨-Ideal.Quotient.mk _ g, by linear_combination -hg⟩

/-- If `f` has constant coefficient `ϖ`, the class of `X` divides the class of `g` in
`O⟦X⟧ ⧸ (f)` exactly when the constant coefficient of `g` lies in `(ϖ)`. -/
theorem mk_X_dvd_mk_iff (hf : constantCoeff f = ϖ) {g : O⟦X⟧} :
    Ideal.Quotient.mk (Ideal.span {f}) X ∣ Ideal.Quotient.mk (Ideal.span {f}) g ↔
      constantCoeff g ∈ Ideal.span {ϖ} := by
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨h, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton] at hy
    obtain ⟨k, hk⟩ := hy
    have hc := congrArg constantCoeff hk
    rw [map_sub, map_mul, map_mul, constantCoeff_X, zero_mul, sub_zero, hf] at hc
    exact Ideal.mem_span_singleton'.2 ⟨constantCoeff k, by rw [hc, mul_comm]⟩
  · intro hg
    obtain ⟨m, hm⟩ := Ideal.mem_span_singleton'.1 hg
    obtain ⟨w, hw⟩ := exists_algebraMap_eq_mk_X_mul hf
    obtain ⟨g', hg'⟩ := exists_mk_eq_algebraMap_add_mk_X_mul (Ideal.span {f}) g
    rw [hg', ← hm, map_mul, hw]
    exact ⟨algebraMap O _ m * w + Ideal.Quotient.mk _ g', by ring⟩

/-- **Units of `O⟦X⟧ ⧸ (f)`.** If `f` has constant coefficient `ϖ` and `(ϖ)` is a maximal ideal of
`O`, the class of a power series whose constant coefficient does not lie in `(ϖ)` is a unit. -/
theorem isUnit_mk_of_constantCoeff_notMem (hf : constantCoeff f = ϖ)
    (hϖm : (Ideal.span {ϖ}).IsMaximal) {g : O⟦X⟧} (hg : constantCoeff g ∉ Ideal.span {ϖ}) :
    IsUnit (Ideal.Quotient.mk (Ideal.span {f}) g) := by
  set J := Ideal.span {f}
  set t := Ideal.Quotient.mk J X
  obtain ⟨y, i, hi, hyi⟩ := hϖm.exists_inv hg
  obtain ⟨m, rfl⟩ := Ideal.mem_span_singleton'.1 hi
  obtain ⟨w, hw⟩ := exists_algebraMap_eq_mk_X_mul hf
  obtain ⟨g', hg'⟩ := exists_mk_eq_algebraMap_add_mk_X_mul J g
  have hyi' := congrArg (algebraMap O (O⟦X⟧ ⧸ J)) hyi
  rw [map_add, map_mul, map_mul, map_one, hw] at hyi'
  refine isUnit_of_mul_isUnit_left (y := algebraMap O _ y)
    (Ideal.isUnit_of_sub_one_mem_jacobson _ ?_)
  have heq : Ideal.Quotient.mk J g * algebraMap O _ y - 1 =
      t * (Ideal.Quotient.mk J g' * algebraMap O _ y - algebraMap O _ m * w) := by
    rw [hg']
    linear_combination hyi'
  rw [heq]
  exact Ideal.mul_mem_right _ _ (mk_X_mem_jacobson J)

/-- Every element of `O⟦X⟧ ⧸ (f)` is a multiple of the class of `X` or a unit, when the constant
coefficient of `f` generates a maximal ideal of `O`. -/
theorem mem_span_mk_X_or_isUnit (hf : constantCoeff f = ϖ) (hϖm : (Ideal.span {ϖ}).IsMaximal)
    (b : O⟦X⟧ ⧸ Ideal.span {f}) :
    b ∈ Ideal.span {Ideal.Quotient.mk (Ideal.span {f}) X} ∨ IsUnit b := by
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective b
  by_cases hg : constantCoeff g ∈ Ideal.span {ϖ}
  · exact Or.inl (Ideal.mem_span_singleton.2 ((mk_X_dvd_mk_iff hf).2 hg))
  · exact Or.inr (isUnit_mk_of_constantCoeff_notMem hf hϖm hg)

/-- If `O` is a domain and the constant coefficient of `f` is a nonzero nonunit, no power of `X`
is divisible by `f` in `O⟦X⟧`. -/
theorem mk_X_pow_ne_zero [IsDomain O] (hf : constantCoeff f = ϖ) (hϖ0 : ϖ ≠ 0)
    (hϖu : ¬IsUnit ϖ) (k : ℕ) : Ideal.Quotient.mk (Ideal.span {f}) X ^ k ≠ 0 := by
  rw [← map_pow, Ne, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  intro h
  obtain ⟨i, -, hi⟩ := (dvd_prime_pow prime_X k).1 h
  rcases i with _ | i
  · rw [pow_zero, associated_one_iff_isUnit] at hi
    exact hϖu (hf ▸ hi.map constantCoeff)
  · have hX : X ∣ f := (dvd_pow_self _ i.succ_ne_zero).trans hi.symm.dvd
    rw [X_dvd_iff, hf] at hX
    exact hϖ0 hX

/-- If `O` is a domain and the constant coefficient of `f` is nonzero, the class of `X` is a
regular element of `O⟦X⟧ ⧸ (f)`. -/
theorem isRegular_mk_X [IsDomain O] (hf : constantCoeff f = ϖ) (hϖ0 : ϖ ≠ 0) :
    IsRegular (Ideal.Quotient.mk (Ideal.span {f}) X) := by
  rw [Commute.isRegular_iff (Commute.all _)]
  intro a b hab
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨h, rfl⟩ := Ideal.Quotient.mk_surjective b
  simp only [← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton] at hab ⊢
  obtain ⟨k, hk⟩ := hab
  rw [← mul_sub] at hk
  -- `X` divides `f * k` but not `f`, so it divides `k`, and `X` cancels.
  obtain ⟨k', rfl⟩ := (prime_X.dvd_or_dvd (hk ▸ dvd_mul_right X _)).resolve_left
    (by rwa [X_dvd_iff, hf])
  exact ⟨k', mul_left_cancel₀ X_ne_zero (by rw [hk]; ring)⟩

/-- **Krull's intersection theorem in `O⟦X⟧ ⧸ (f)`.** If `O` is noetherian, every nonzero element
is divisible by only finitely many powers of the class of `X`. -/
theorem finiteMultiplicity_mk_X [IsNoetherianRing O] {b : O⟦X⟧ ⧸ Ideal.span {f}} (hb : b ≠ 0) :
    FiniteMultiplicity (Ideal.Quotient.mk (Ideal.span {f}) X) b := by
  set t := Ideal.Quotient.mk (Ideal.span {f}) X
  -- Krull's intersection theorem, for the ideal `(t)` inside the Jacobson radical.
  have hK : ⨅ i : ℕ, Ideal.span {t} ^ i = ⊥ := by
    have := Ideal.iInf_pow_smul_eq_bot_of_le_jacobson (M := O⟦X⟧ ⧸ Ideal.span {f})
      (Ideal.span {t}) (Ideal.span_le.2 (Set.singleton_subset_iff.2 (mk_X_mem_jacobson _)))
    simpa only [smul_eq_mul, Ideal.mul_top] using this
  by_contra h
  simp only [FiniteMultiplicity, not_exists, not_not] at h
  refine hb (Ideal.mem_bot.1 (hK ▸ Ideal.mem_iInf.2 fun i ↦ ?_))
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  exact (pow_dvd_pow t i.le_succ).trans (h i)

/-- **The `X`-adic factorization in `O⟦X⟧ ⧸ (f)`.** If `O` is noetherian and the constant
coefficient of `f` generates a maximal ideal of `O`, every nonzero element is a power of the class
of `X` times a unit. -/
theorem exists_eq_mk_X_pow_mul_of_ne_zero [IsNoetherianRing O] (hf : constantCoeff f = ϖ)
    (hϖm : (Ideal.span {ϖ}).IsMaximal) {b : O⟦X⟧ ⧸ Ideal.span {f}} (hb : b ≠ 0) :
    ∃ (k : ℕ) (u : O⟦X⟧ ⧸ Ideal.span {f}),
      IsUnit u ∧ b = Ideal.Quotient.mk (Ideal.span {f}) X ^ k * u := by
  obtain ⟨u, hu, hut⟩ := (finiteMultiplicity_mk_X hb).exists_eq_pow_mul_and_not_dvd
  refine ⟨_, u, ?_, hu⟩
  rcases mem_span_mk_X_or_isUnit hf hϖm u with h | h
  · exact absurd (Ideal.mem_span_singleton.1 h) hut
  · exact h

variable [IsDomain O] [IsNoetherianRing O]

/-- **`f` generates a prime ideal of `O⟦X⟧`** when `O` is a noetherian domain and the constant
coefficient of `f` is nonzero and generates a prime ideal of `O`. -/
theorem isPrime_span_singleton (hf : constantCoeff f = ϖ) (hϖ0 : ϖ ≠ 0)
    (hϖp : (Ideal.span {ϖ}).IsPrime) : (Ideal.span {f}).IsPrime := by
  have hϖu : ¬IsUnit ϖ := fun h ↦ hϖp.ne_top (Ideal.span_singleton_eq_top.2 h)
  rw [← Ideal.Quotient.isDomain_iff_prime]
  have : Nontrivial (O⟦X⟧ ⧸ Ideal.span {f}) :=
    ⟨⟨1, 0, by simpa using mk_X_pow_ne_zero hf hϖ0 hϖu 0⟩⟩
  have : NoZeroDivisors (O⟦X⟧ ⧸ Ideal.span {f}) := by
    refine ⟨fun {a b} hab ↦ ?_⟩
    by_contra! h
    -- Write `a = t ^ i * g` and `b = t ^ j * h` with `t` the class of `X` dividing neither
    -- `g` nor `h`; cancelling `t ^ (i + j)` gives `g * h = 0`, against the primality of `(ϖ)`.
    obtain ⟨a', ha, ha'⟩ := (finiteMultiplicity_mk_X h.1).exists_eq_pow_mul_and_not_dvd
    obtain ⟨b', hb, hb'⟩ := (finiteMultiplicity_mk_X h.2).exists_eq_pow_mul_and_not_dvd
    set i := multiplicity (Ideal.Quotient.mk (Ideal.span {f}) X) a
    set j := multiplicity (Ideal.Quotient.mk (Ideal.span {f}) X) b
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective a'
    obtain ⟨h, rfl⟩ := Ideal.Quotient.mk_surjective b'
    rw [mk_X_dvd_mk_iff hf] at ha' hb'
    have hgh : Ideal.Quotient.mk (Ideal.span {f}) (g * h) = 0 := by
      refine ((isRegular_mk_X hf hϖ0).pow (i + j)).left ?_
      dsimp only
      rw [mul_zero, ← hab, ha, hb, map_mul]
      ring
    refine (hϖp.mem_or_mem ?_).elim ha' hb'
    rw [← map_mul, ← mk_X_dvd_mk_iff hf, hgh]
    exact dvd_zero _
  exact NoZeroDivisors.to_isDomain _

/-- The class of `X` is irreducible in `O⟦X⟧ ⧸ (f)` when `O` is a noetherian domain and the
constant coefficient of `f` is nonzero and generates a maximal ideal of `O`. -/
theorem irreducible_mk_X (hf : constantCoeff f = ϖ) (hϖ0 : ϖ ≠ 0)
    (hϖm : (Ideal.span {ϖ}).IsMaximal) :
    Irreducible (Ideal.Quotient.mk (Ideal.span {f}) X) := by
  have := isPrime_span_singleton hf hϖ0 hϖm.isPrime
  set t := Ideal.Quotient.mk (Ideal.span {f}) X
  have ht0 : t ≠ 0 := by
    simpa using mk_X_pow_ne_zero hf hϖ0 (fun h ↦ hϖm.ne_top (Ideal.span_singleton_eq_top.2 h)) 1
  -- `t` lies in the Jacobson radical, so it is not a unit.
  have htu : ¬IsUnit t := fun h ↦
    (Ring.jacobson_lt_top _).ne (Ideal.eq_top_of_isUnit_mem _ (mk_X_mem_jacobson _) h)
  refine ⟨htu, fun a b hab ↦ ?_⟩
  obtain ⟨ha, hb⟩ : a ≠ 0 ∧ b ≠ 0 := by
    constructor <;> rintro rfl <;> exact ht0 (by simpa using hab)
  obtain ⟨i, u, hu, rfl⟩ := exists_eq_mk_X_pow_mul_of_ne_zero hf hϖm ha
  obtain ⟨j, v, hv, rfl⟩ := exists_eq_mk_X_pow_mul_of_ne_zero hf hϖm hb
  rcases i with _ | i
  · exact Or.inl (by simpa using hu)
  rcases j with _ | j
  · exact Or.inr (by simpa using hv)
  -- Otherwise `t = t ^ (i + j + 2) u v`, so `t` would divide `1`.
  refine absurd (IsUnit.of_mul_eq_one (t ^ (i + j) * u * v) (mul_left_cancel₀ ht0 ?_)) htu
  rw [mul_one]
  conv_rhs => rw [hab]
  ring

/-- **`O⟦X⟧ ⧸ (f)` is a discrete valuation ring with uniformizer `X`** when `O` is a noetherian
domain and the constant coefficient of `f` is nonzero and generates a maximal ideal of `O`. -/
theorem isDiscreteValuationRing_quotient (hf : constantCoeff f = ϖ) (hϖ0 : ϖ ≠ 0)
    (hϖm : (Ideal.span {ϖ}).IsMaximal) :
    have := isPrime_span_singleton hf hϖ0 hϖm.isPrime
    IsDiscreteValuationRing (O⟦X⟧ ⧸ Ideal.span {f}) := by
  have := isPrime_span_singleton hf hϖ0 hϖm.isPrime
  exact IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
    ⟨_, irreducible_mk_X hf hϖ0 hϖm, fun hb ↦ by
      obtain ⟨k, u, hu, rfl⟩ := exists_eq_mk_X_pow_mul_of_ne_zero hf hϖm hb
      exact ⟨k, hu.unit, rfl⟩⟩

/-- **After inverting `X`, `f` generates a maximal ideal**, when `O` is a noetherian domain and the
constant coefficient of `f` is nonzero and generates a maximal ideal of `O`. The quotient is then
obtained from the discrete valuation ring `O⟦X⟧ ⧸ (f)` by inverting its uniformizer, so it is a
field. -/
theorem isMaximal_span_singleton_algebraMap {S : Type*} [CommRing S] [Algebra O⟦X⟧ S]
    [IsLocalization.Away (X : O⟦X⟧) S] (hf : constantCoeff f = ϖ) (hϖ0 : ϖ ≠ 0)
    (hϖm : (Ideal.span {ϖ}).IsMaximal) :
    (Ideal.span {algebraMap O⟦X⟧ S f}).IsMaximal := by
  set P := Ideal.span {f}
  have hϖu : ¬IsUnit ϖ := fun h ↦ hϖm.ne_top (Ideal.span_singleton_eq_top.2 h)
  have hdisj : Disjoint (Submonoid.powers (X : O⟦X⟧) : Set O⟦X⟧) P := by
    rw [Set.disjoint_left]
    rintro _ ⟨k, rfl⟩ hk
    exact mk_X_pow_ne_zero hf hϖ0 hϖu k
      (by rw [← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.2 hk)
  rw [← Set.image_singleton, ← Ideal.map_span]
  have hprime := IsLocalization.isPrime_of_isPrime_disjoint _ S P
    (isPrime_span_singleton hf hϖ0 hϖm.isPrime) hdisj
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hprime.ne_top
  suffices hq : m.comap (algebraMap O⟦X⟧ S) ≤ P by
    rwa [le_antisymm hle
      ((IsLocalization.map_under (Submonoid.powers X) S m).symm.le.trans
        (Ideal.map_mono hq))]
  -- An element `g ∉ P` of `m.comap` would make `X ^ k ≡ g v` modulo `P`, so `X ^ k` would lie
  -- in the proper ideal `m.comap`, although `X` becomes a unit in `S`.
  intro g hg
  by_contra hgP
  obtain ⟨k, u, hu, hgu⟩ := exists_eq_mk_X_pow_mul_of_ne_zero hf hϖm
    (b := Ideal.Quotient.mk P g) (by rwa [Ne, Ideal.Quotient.eq_zero_iff_mem])
  obtain ⟨v, hv⟩ := Ideal.Quotient.mk_surjective (hu.unit⁻¹ : (O⟦X⟧ ⧸ P)ˣ).val
  have hXk : X ^ k - g * v ∈ P := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_pow, hgu, hv, mul_assoc,
      IsUnit.mul_val_inv, mul_one, sub_self]
  have hPm : P ≤ m.comap (algebraMap O⟦X⟧ S) := Ideal.map_le_iff_le_comap.1 hle
  have hmem : X ^ k ∈ m.comap (algebraMap O⟦X⟧ S) := by
    simpa using Ideal.add_mem _ (hPm hXk) (Ideal.mul_mem_right v _ hg)
  rw [Ideal.mem_comap, map_pow] at hmem
  exact hm.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem
    ((IsLocalization.Away.algebraMap_isUnit _).pow k))

end PowerSeries
