/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Order.Fin.Basic
public import TauCeti.RingTheory.BasedRing.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.UniqueFactorizationDomain.Nat
import TauCeti.Data.Fin.Tuple.Sort
import TauCeti.NumberTheory.EgyptianFraction.SquareDenominators

/-!
# The dimensions of an integral fusion ring

A fusion ring is **integral** if the dimensions of its basis elements are integers. This file proves
the arithmetic restrictions which the dimensions `d i` of an integral fusion ring satisfy.

*Half-Frobenius fusion rings.* For an integral fusion ring, half-Frobenius means that every
`d i ^ 2` divides `D = ∑ j, d j ^ 2`. Write `D = q * s ^ 2` with `q` squarefree. Then each `d i`
divides `s`, and the quotients `t i = s / d i` represent `q` as a sum of unit fractions with square
denominators, `∑ i, 1 / t i ^ 2 = q`; conversely such a representation gives back the half-Frobenius
property. Since the unit has dimension `1`, its denominator is `s`, which is the largest one, and
all the others divide it. If `k` of the `r` basis elements have dimension `s`, then
`q - k ≤ (r - k) / 4`.

*Self-dual products.* The product `b i * b i*` contains the unit once, so `d i ^ 2 - 1` is a
combination of the dimensions of the other basis elements which it contains. So `d i ^ 2` is `1`
modulo the greatest common divisor `g` of those dimensions, and `d i` is coprime to `g`.

*Perfect fusion rings.* If the unit is the only basis element of dimension `1`, then, for every
`i ≠ e`, the dimensions of the `j ≠ e` with `d j < d i ^ 2` have greatest common divisor `1`: they
include `d i` and the dimensions of the constituents of `b i * b i*`. In particular the dimensions
of all the basis elements other than the unit have greatest common divisor `1`.

## Main definitions

* `Module.Basis.IsBasedRing.IsIntegralDim`: a family of natural numbers is the family of dimensions
  of a fusion ring. The fusion ring is integral if there is one.

## Main results

* `Module.Basis.IsBasedRing.isIntegralDim_iff`: the dimensions are characterized by
  `d e = 1` and `d i * d j = ∑ k, N_{ij}^k d k`.
* `Module.Basis.IsBasedRing.exists_isIntegralDim_iff`: a fusion ring is integral exactly when it has
  a character to `ℤ` which is nonnegative on the basis.
* `Module.Basis.IsBasedRing.IsIntegralDim.isHalfFrobenius_iff`: the half-Frobenius property in terms
  of divisibility.
* `Module.Basis.IsBasedRing.IsIntegralDim.isHalfFrobenius_iff_exists_sum_one_div_sq_eq`: the
  half-Frobenius property in terms of unit fractions with square denominators.
* `Module.Basis.IsBasedRing.IsIntegralDim.sum_one_div_div_sq_ne_eq`,
  `Module.Basis.IsBasedRing.IsIntegralDim.sub_card_le`: splitting off the unit denominators, and the
  bound on `q` in terms of the rank.
* `Module.Basis.IsBasedRing.IsIntegralDim.sq_modEq_one` and
  `Module.Basis.IsBasedRing.IsIntegralDim.coprime_gcd`: the restrictions coming from `b i * b i*`.
* `Module.Basis.IsBasedRing.IsIntegralDim.gcd_lt_sq_eq_one` and
  `Module.Basis.IsBasedRing.IsIntegralDim.gcd_ne_unit_eq_one`: the restrictions for perfect fusion
  rings.
* `MonoidAlgebra.isIntegralDim_basis`, `MonoidAlgebra.isHalfFrobenius_basis`: integral group rings
  of finite groups are integral and half-Frobenius.

## References

* M. A. Alekseyev, W. Bruns, S. Palcoux, F. V. Petrov, *Classification of integral modular data up
  to rank 13*, arXiv:2302.01613v10, Proposition 4.1, Lemma 5.3 and Proposition 5.4.
-/

public section

namespace Module.Basis.IsBasedRing

variable {ι R : Type*} [Ring R] {b : Basis ι ℤ R} {e : ι} {dual : ι → ι}
  (h : b.IsBasedRing e dual)

include h in
/-- If `d e = 1` and `d i * d j = ∑ k, N_{ij}^k d k`, then the linear map with values `d i` on the
basis is a ring homomorphism. -/
private theorem exists_ringHom_of_mul [Fintype ι] {d : ι → ℕ} (h1 : d e = 1)
    (hmul : ∀ i j, (d i * d j : ℤ) = ∑ k, b.repr (b i * b j) k * d k) :
    ∃ χ : R →+* ℤ, ∀ i, χ (b i) = d i := by
  let φ : R →ₗ[ℤ] ℤ := b.constr ℤ fun i ↦ (d i : ℤ)
  have hφ (i : ι) : φ (b i) = d i := b.constr_basis ℤ _ i
  have hφmul : (LinearMap.mul ℤ R).compr₂ φ = (LinearMap.mul ℤ ℤ).compl₁₂ φ φ :=
    b.ext fun i ↦ b.ext fun j ↦ by
      rw [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
        LinearMap.mul_apply', hφ, hφ, hmul, b.apply_eq_sum_repr_zsmul φ]
      simp [hφ]
  exact ⟨{ φ.toAddMonoidHom with
    map_one' := by simpa [h1, h.apply_unit] using hφ e
    map_mul' := LinearMap.congr_fun₂ hφmul }, hφ⟩

section Finite

variable [Finite ι]

/-- The family `d` of natural numbers is the family of dimensions of the fusion ring: `d i` is the
value at `b i` of the Frobenius–Perron character. A fusion ring for which there is such a family is
**integral**. -/
def IsIntegralDim (d : ι → ℕ) : Prop :=
  ∀ i, h.frobeniusPerronChar (b i) = d i

/-- The defining property of the dimensions: a family `d` of natural numbers is the family of
dimensions of a fusion ring exactly when the Frobenius–Perron character takes the value `d i` at
`b i`. -/
theorem isIntegralDim_iff_frobeniusPerronChar_eq {d : ι → ℕ} :
    h.IsIntegralDim d ↔ ∀ i, h.frobeniusPerronChar (b i) = d i :=
  Iff.rfl

variable {h} in
/-- The value of the Frobenius–Perron character of an integral fusion ring at a basis element. -/
theorem IsIntegralDim.frobeniusPerronChar_eq {d : ι → ℕ} (hd : h.IsIntegralDim d) (i : ι) :
    h.frobeniusPerronChar (b i) = d i :=
  hd i

/-- If a character to `ℤ` takes the values `d i` on the basis, then `d` is the family of dimensions
of the fusion ring. -/
theorem isIntegralDim_of_ringHom (χ : R →+* ℤ) {d : ι → ℕ} (hχ : ∀ i, χ (b i) = d i) :
    h.IsIntegralDim d := by
  have hval (i : ι) : (Int.castRingHom ℝ).comp χ (b i) = d i := by simp [hχ]
  intro i
  rw [← h.eq_frobeniusPerronChar (χ := (Int.castRingHom ℝ).comp χ) fun j ↦
    (hval j).symm ▸ Nat.cast_nonneg (d j), hval]

/-- **Characterization of integral dimensions.** A family `d` of natural numbers is the family of
dimensions of a fusion ring exactly when `d e = 1` and `d i * d j = ∑ k, N_{ij}^k d k`. -/
theorem isIntegralDim_iff [Fintype ι] {d : ι → ℕ} :
    h.IsIntegralDim d ↔
      d e = 1 ∧ ∀ i j, (d i * d j : ℤ) = ∑ k, b.repr (b i * b j) k * d k := by
  refine ⟨fun hd ↦ ⟨?_, fun i j ↦ ?_⟩, fun ⟨h1, hmul⟩ ↦
    let ⟨χ, hχ⟩ := h.exists_ringHom_of_mul h1 hmul
    h.isIntegralDim_of_ringHom χ hχ⟩
  · have := h.frobeniusPerronChar_unit
    rw [hd e] at this
    exact_mod_cast this
  · have := h.frobeniusPerronChar_mul_frobeniusPerronChar_eq_sum i j
    simp only [hd _] at this
    exact_mod_cast this

/-- **Integral fusion rings.** The dimensions of a fusion ring are integers exactly when the fusion
ring has a character to `ℤ` which is nonnegative on the basis. -/
theorem exists_isIntegralDim_iff :
    (∃ d, h.IsIntegralDim d) ↔ ∃ χ : R →+* ℤ, ∀ i, 0 ≤ χ (b i) := by
  refine ⟨fun ⟨d, hd⟩ ↦ ?_, fun ⟨χ, hχ⟩ ↦ ⟨fun i ↦ (χ (b i)).toNat,
    h.isIntegralDim_of_ringHom χ fun i ↦ (Int.toNat_of_nonneg (hχ i)).symm⟩⟩
  have := Fintype.ofFinite ι
  obtain ⟨h1, hmul⟩ := h.isIntegralDim_iff.1 hd
  obtain ⟨χ, hχ⟩ := h.exists_ringHom_of_mul h1 hmul
  exact ⟨χ, fun i ↦ hχ i ▸ Int.natCast_nonneg _⟩

end Finite

namespace IsIntegralDim

variable {h}

section Finite

variable [Finite ι] {d : ι → ℕ} (hd : h.IsIntegralDim d)

include hd

/-- The dimensions are determined by the fusion ring. -/
protected theorem unique {d' : ι → ℕ} (hd' : h.IsIntegralDim d') : d = d' :=
  funext fun i ↦ Nat.cast_injective (R := ℝ) ((hd i).symm.trans (hd' i))

/-- The unit has dimension `1`. -/
theorem apply_unit : d e = 1 :=
  have := Fintype.ofFinite ι
  (h.isIntegralDim_iff.1 hd).1

/-- If `d i * t i = s` for all `i`, then the quotient `t e` of `s` by the dimension of the unit is
`s`. -/
theorem apply_unit_eq_of_mul_eq {s : ℕ} {t : ι → ℕ} (ht : ∀ i, d i * t i = s) : t e = s := by
  rw [← ht e, hd.apply_unit, one_mul]

/-- If `d i * t i = s` for all `i`, then all the quotients `t i` divide the quotient `t e` of the
unit. -/
theorem dvd_apply_unit_of_mul_eq {s : ℕ} {t : ι → ℕ} (ht : ∀ i, d i * t i = s) (i : ι) :
    t i ∣ t e :=
  hd.apply_unit_eq_of_mul_eq ht ▸ Dvd.intro_left _ (ht i)

/-- The product of two dimensions, expanded in the structure constants. -/
theorem mul_eq_sum [Fintype ι] (i j : ι) :
    (d i * d j : ℤ) = ∑ k, b.repr (b i * b j) k * d k :=
  (h.isIntegralDim_iff.1 hd).2 i j

/-- The dimensions are positive. -/
protected theorem pos (i : ι) : 0 < d i := by
  have := h.frobeniusPerronChar_pos i
  rw [hd i] at this
  exact_mod_cast this

/-- Dual basis elements have the same dimension. -/
theorem apply_dual (i : ι) : d (dual i) = d i := by
  have := h.frobeniusPerronChar_dual i
  rw [hd, hd] at this
  exact_mod_cast this

/-- The square of a dimension is `1` plus the contribution of the constituents of `b i * b i*`
other than the unit. -/
theorem sq_eq [Fintype ι] [DecidableEq ι] (i : ι) :
    (d i ^ 2 : ℤ) = 1 + ∑ k ∈ Finset.univ.erase e, b.repr (b i * b (dual i)) k * d k := by
  have := h.frobeniusPerronChar_sq i
  simp only [hd _] at this
  exact_mod_cast this

/-- The constituents of `b i * b i*` other than the unit have dimension less than `d i ^ 2`. -/
theorem lt_sq_of_repr_ne_zero {i j : ι} (hj : j ≠ e) (hij : b.repr (b i * b (dual i)) j ≠ 0) :
    d j < d i ^ 2 := by
  classical
  have := Fintype.ofFinite ι
  have hnn (k : ι) : 0 ≤ b.repr (b i * b (dual i)) k := h.repr_mul_nonneg _ _ _
  have h1 : (d j : ℤ) ≤ b.repr (b i * b (dual i)) j * d j :=
    le_mul_of_one_le_left (Int.natCast_nonneg _) ((hnn j).lt_of_ne' hij)
  have h2 := Finset.single_le_sum (f := fun k ↦ b.repr (b i * b (dual i)) k * d k)
    (fun k _ ↦ mul_nonneg (hnn k) (Int.natCast_nonneg _))
    (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)
  have h3 := hd.sq_eq i
  zify
  lia

/-- If the dimension of `b i` is not `1`, then `b i * b i*` has a constituent other than the
unit. -/
theorem exists_repr_ne_zero {i : ι} (hi : d i ≠ 1) :
    ∃ j ≠ e, b.repr (b i * b (dual i)) j ≠ 0 := by
  classical
  have := Fintype.ofFinite ι
  by_contra! hc
  have h1 := hd.sq_eq i
  rw [Finset.sum_eq_zero fun k hk ↦ by rw [hc k (Finset.ne_of_mem_erase hk), zero_mul],
    add_zero] at h1
  exact hi (Nat.pow_eq_one.1 (by exact_mod_cast h1) |>.resolve_right two_ne_zero)

end Finite

variable [Fintype ι] {d : ι → ℕ} (hd : h.IsIntegralDim d)

include hd

section Gcd

variable [DecidableEq ι]

/-- The square of the dimension of `b i` is congruent to `1` modulo the greatest common divisor of
the dimensions of the constituents of `b i * b i*` other than the unit. If `d i ≠ 1`, there is at
least one such constituent, by
`Module.Basis.IsBasedRing.IsIntegralDim.exists_repr_ne_zero`. -/
theorem sq_modEq_one (i : ι) :
    d i ^ 2 ≡ 1 [MOD Finset.gcd {j | j ≠ e ∧ b.repr (b i * b (dual i)) j ≠ 0} d] := by
  rw [← Int.natCast_modEq_iff, Int.modEq_comm, Int.modEq_iff_dvd]
  push_cast
  rw [hd.sq_eq, add_sub_cancel_left]
  refine Finset.dvd_sum fun k hk ↦ ?_
  by_cases hk0 : b.repr (b i * b (dual i)) k = 0
  · simp [hk0]
  · exact Dvd.dvd.mul_left (Int.natCast_dvd_natCast.2 (Finset.gcd_dvd (by simp_all))) _

/-- The dimension of `b i` is coprime to the greatest common divisor of the dimensions of the
constituents of `b i * b i*` other than the unit. -/
theorem coprime_gcd (i : ι) :
    (d i).Coprime (Finset.gcd {j | j ≠ e ∧ b.repr (b i * b (dual i)) j ≠ 0} d) := by
  have h1 := (hd.sq_modEq_one i).gcd_eq
  rw [Nat.gcd_one_left] at h1
  exact (Nat.coprime_pow_left_iff two_pos _ _).1 h1

/-- **Perfect fusion rings.** Let the unit be the only basis element of dimension `1`. For every
`i ≠ e`, the dimensions of the basis elements `b j`, with `j ≠ e` and `d j < d i ^ 2`, have greatest
common divisor `1`. -/
theorem gcd_lt_sq_eq_one (hperf : ∀ i, d i = 1 → i = e) {i : ι} (hi : i ≠ e) :
    Finset.gcd {j | j ≠ e ∧ d j < d i ^ 2} d = 1 := by
  have hi1 : 1 < d i := Nat.lt_of_le_of_ne (hd.pos i) (Ne.symm (mt (hperf i) hi))
  -- The divisor `g` divides `d i`, and the dimensions of the constituents of `b i * b i*`.
  refine Nat.eq_one_of_dvd_coprimes (hd.coprime_gcd i) (Finset.gcd_dvd ?_)
    (Finset.dvd_gcd fun j hj ↦ Finset.gcd_dvd ?_)
  · simpa [hi] using lt_self_pow₀ hi1 one_lt_two
  · have hj' := (Finset.mem_filter.1 hj).2
    simpa [hj'.1] using hd.lt_sq_of_repr_ne_zero hj'.1 hj'.2

/-- In a fusion ring of rank at least two in which the unit is the only basis element of dimension
`1`, the dimensions of the basis elements other than the unit have greatest common divisor `1`. -/
theorem gcd_ne_unit_eq_one [Nontrivial ι] (hperf : ∀ i, d i = 1 → i = e) :
    Finset.gcd {j | j ≠ e} d = 1 := by
  obtain ⟨i, hi⟩ := exists_ne e
  refine Nat.dvd_one.1 (hd.gcd_lt_sq_eq_one hperf hi ▸ Finset.gcd_mono fun j hj ↦ ?_)
  simpa using (Finset.mem_filter.1 hj).2.1

end Gcd

section HalfFrobenius

/-- The Frobenius–Perron dimension of an integral fusion ring is the sum of the squares of the
dimensions. -/
theorem frobeniusPerronGlobalDim_eq : h.frobeniusPerronGlobalDim = (∑ i, d i ^ 2 : ℕ) := by
  rw [h.frobeniusPerronGlobalDim_def]
  push_cast
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hd i]

/-- An integral fusion ring is half-Frobenius exactly when the square of every dimension divides the
sum of the squares of the dimensions. -/
theorem isHalfFrobenius_iff : h.IsHalfFrobenius ↔ ∀ i, d i ^ 2 ∣ ∑ j, d j ^ 2 := by
  rw [h.isHalfFrobenius_iff]
  refine forall_congr' fun i ↦ ?_
  have hi : (d i ^ 2 : ℚ) ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.2 (hd.pos i).ne')
  -- The quotient is a rational number, which is an algebraic integer exactly when it is an integer.
  have hcast : h.frobeniusPerronGlobalDim / h.frobeniusPerronChar (b i) ^ 2 =
      ((((∑ j, d j ^ 2 : ℕ) : ℚ) / (d i ^ 2 : ℚ) : ℚ) : ℝ) := by
    rw [hd.frobeniusPerronGlobalDim_eq, hd i]
    push_cast
    ring
  rw [hcast, isIntegral_ratCast_iff, IsIntegrallyClosed.isIntegral_iff, ← Int.natCast_dvd_natCast]
  refine exists_congr fun y ↦ ?_
  rw [eq_intCast, eq_div_iff hi, eq_comm, mul_comm]
  exact_mod_cast Iff.rfl

/-- If the squares of the dimensions add up to `q * s ^ 2`, then `s ≠ 0`, since the dimensions are
positive. -/
private theorem ne_zero_of_sum_sq_eq {q s : ℕ} (hsum : ∑ i, d i ^ 2 = q * s ^ 2) : s ≠ 0 := by
  rintro rfl
  refine (Finset.sum_pos (fun i _ ↦ pow_pos (hd.pos i) 2) ⟨e, Finset.mem_univ e⟩).ne' ?_
  rw [hsum, zero_pow two_ne_zero, mul_zero]

/-- **The reduction to unit fractions.** An integral fusion ring with dimensions `d i` is
half-Frobenius exactly when there are a squarefree `q` and `s ≠ 0`, `t` with `d i * t i = s` for all
`i` and `∑ i, 1 / t i ^ 2 = q`. In that case `∑ i, d i ^ 2 = q * s ^ 2`
(`TauCeti.sum_one_div_sq_eq_iff`). -/
theorem isHalfFrobenius_iff_exists_sum_one_div_sq_eq :
    h.IsHalfFrobenius ↔ ∃ (q s : ℕ) (t : ι → ℕ), Squarefree q ∧ s ≠ 0 ∧ (∀ i, d i * t i = s) ∧
      ∑ i, (1 : ℚ) / t i ^ 2 = q := by
  rw [hd.isHalfFrobenius_iff]
  refine ⟨fun hdvd ↦ ?_, fun ⟨q, s, t, _, hs, ht, hsum⟩ ↦
    TauCeti.sq_dvd_sum_sq_of_sum_one_div_sq_eq hs ht hsum⟩
  obtain ⟨s, q, hsum, hq⟩ := exists_sq_mul_squarefree (∑ i, d i ^ 2)
  rw [mul_comm, eq_comm] at hsum
  have hs := hd.ne_zero_of_sum_sq_eq hsum
  obtain ⟨hds, ht⟩ := hq.dvd_and_sum_one_div_div_sq_eq hs hdvd hsum
  exact ⟨q, s, fun i ↦ s / d i, hq, hs, fun i ↦ Nat.mul_div_cancel' (hds i), ht⟩

/-- In a half-Frobenius integral fusion ring with `∑ i, d i ^ 2 = q * s ^ 2` and `q` squarefree,
every dimension divides `s`. -/
theorem dvd_of_isHalfFrobenius (hh : h.IsHalfFrobenius) {q s : ℕ} (hq : Squarefree q)
    (hsum : ∑ i, d i ^ 2 = q * s ^ 2) (i : ι) : d i ∣ s :=
  (hq.dvd_and_sum_one_div_div_sq_eq (hd.ne_zero_of_sum_sq_eq hsum)
    (hd.isHalfFrobenius_iff.1 hh) hsum).1 i

/-- In a half-Frobenius integral fusion ring with `∑ i, d i ^ 2 = q * s ^ 2` and `q` squarefree, the
quotients `s / d i` represent `q` as a sum of unit fractions with square denominators. -/
theorem sum_one_div_div_sq_eq (hh : h.IsHalfFrobenius) {q s : ℕ} (hq : Squarefree q)
    (hsum : ∑ i, d i ^ 2 = q * s ^ 2) : ∑ i, (1 : ℚ) / (s / d i : ℕ) ^ 2 = q :=
  (hq.dvd_and_sum_one_div_div_sq_eq (hd.ne_zero_of_sum_sq_eq hsum)
    (hd.isHalfFrobenius_iff.1 hh) hsum).2

/-- The denominators `t i`, where `d i * t i = s`, can be listed in decreasing order starting with
the denominator of the unit. -/
theorem exists_equiv_antitone {s : ℕ} {t : ι → ℕ} (ht : ∀ i, d i * t i = s) {n : ℕ}
    (hn : Fintype.card ι = n + 1) :
    ∃ σ : Fin (n + 1) ≃ ι, Antitone (t ∘ σ) ∧ σ 0 = e :=
  TauCeti.exists_equiv_antitone_apply_zero_eq hn t fun i ↦
    (Nat.le_mul_of_pos_left (t i) (hd.pos i)).trans_eq
      ((ht i).trans (hd.apply_unit_eq_of_mul_eq ht).symm)

/-- With `∑ i, d i ^ 2 = q * s ^ 2` and `q` squarefree, the basis elements of dimension `s` of a
half-Frobenius integral fusion ring are those with denominator `s / d i = 1`. -/
theorem div_eq_one_iff (hh : h.IsHalfFrobenius) {q s : ℕ} (hq : Squarefree q)
    (hsum : ∑ i, d i ^ 2 = q * s ^ 2) (i : ι) : s / d i = 1 ↔ d i = s := by
  rw [Nat.div_eq_iff_eq_mul_left (hd.pos i) (hd.dvd_of_isHalfFrobenius hh hq hsum i), one_mul,
    eq_comm]

/-- **Splitting off the unit denominators.** In a half-Frobenius integral fusion ring with
`∑ i, d i ^ 2 = q * s ^ 2` and `q` squarefree, let `k` be the number of basis elements of dimension
`s`. The quotients `s / d i` for the other basis elements represent `q - k` as a sum of unit
fractions with square denominators. -/
theorem sum_one_div_div_sq_ne_eq (hh : h.IsHalfFrobenius) {q s : ℕ} (hq : Squarefree q)
    (hsum : ∑ i, d i ^ 2 = q * s ^ 2) :
    ∑ i with d i ≠ s, (1 : ℚ) / (s / d i : ℕ) ^ 2 = q - Finset.card {i | d i = s} := by
  simp only [← hd.div_eq_one_iff hh hq hsum, ne_eq]
  exact (TauCeti.sum_one_div_sq_ne_one_eq_iff _ _).2 (hd.sum_one_div_div_sq_eq hh hq hsum)

/-- **The rank bound.** In a half-Frobenius integral fusion ring of rank `r` with
`∑ i, d i ^ 2 = q * s ^ 2` and `q` squarefree, let `k` be the number of basis elements of dimension
`s`. Then `q - k ≤ (r - k) / 4`. -/
theorem sub_card_le (hh : h.IsHalfFrobenius) {q s : ℕ} (hq : Squarefree q)
    (hsum : ∑ i, d i ^ 2 = q * s ^ 2) :
    (q : ℚ) - Finset.card {i | d i = s} ≤
      (Fintype.card ι - Finset.card {i | d i = s}) / 4 := by
  simp only [← hd.div_eq_one_iff hh hq hsum]
  exact TauCeti.sub_card_le_of_sum_one_div_sq_eq _ (hd.sum_one_div_div_sq_eq hh hq hsum)

end HalfFrobenius

end IsIntegralDim

end Module.Basis.IsBasedRing

namespace MonoidAlgebra

variable (G : Type*) [Group G]

/-- The integral group ring of a finite group is an integral fusion ring, with all dimensions equal
to `1`. -/
theorem isIntegralDim_basis [Finite G] : (isBasedRing_basis G).IsIntegralDim fun _ ↦ 1 := fun g ↦ by
  simp

/-- The integral group ring of a finite group is half-Frobenius. -/
theorem isHalfFrobenius_basis [Fintype G] : (isBasedRing_basis G).IsHalfFrobenius :=
  (isIntegralDim_basis G).isHalfFrobenius_iff.2 fun _ ↦ by rw [one_pow]; exact one_dvd _

end MonoidAlgebra
