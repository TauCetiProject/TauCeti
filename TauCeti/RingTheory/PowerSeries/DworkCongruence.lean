/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.RingTheory.PowerSeries.Trunc
public import TauCeti.RingTheory.PowerSeries.Cartier
import TauCeti.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Ring.Int.Units

/-!
# Dwork's congruences and their signed `2`-adic refinement

Let `R` be a commutative ring, `K` a commutative `R`-algebra and `p > 1`. A *Dwork datum* is a
family of sequences `B⁽ⁱ⁾ : ℕ → K`, `i ≥ 0`, together with ratios `r⁽ⁱ⁾_a(n) ∈ R` such that

  `B⁽ⁱ⁾(a + p n) = r⁽ⁱ⁾_a(n) B⁽ⁱ⁺¹⁾(n)` for `0 ≤ a < p`, and `B⁽ⁱ⁾(0) ∈ R`,

and such that each ratio sequence satisfies Dwork's congruences
`r⁽ⁱ⁾_a(n + m p^t) ≡ r⁽ⁱ⁾_a(n) (mod p^{t+1})`. At `p = 2` the *signed* condition allows a sign at
`t = 1`: `r⁽ⁱ⁾_a(n + 2m) ≡ ε_i^m r⁽ⁱ⁾_a(n) (mod 4)` with `ε_i = ±1`. Both cases are covered by
elements `ε_i ∈ R` with `ε_i ^ p = 1` and `p ∣ ε_i - 1`: the ordinary case is `ε_i = 1`.

For the power series `F⁽ⁱ⁾ = ∑ B⁽ⁱ⁾(j) X^j` and their block truncations
`F⁽ⁱ⁾_{m,s} = ∑_{m p^s ≤ j < (m + 1) p^s} B⁽ⁱ⁾(j) X^j` (`TauCeti.dworkBlock`), Dwork's congruence
(Dwork, *p-adic cycles*, Theorem 2) is

  `F⁽⁰⁾(X) F⁽¹⁾_{m,s}(X^p) - F⁽⁰⁾_{m,s+1}(X) F⁽¹⁾(X^p) ∈ p^{s+1} B⁽ˢ⁺¹⁾(m) R⟦X⟧`.

Under the signed condition the same difference lies in `p^s B⁽ˢ⁺¹⁾(m) R⟦X⟧` (Xu–Zhu, Theorem
A.5(i′)). This file also shows that it lies in `p^{s+1} B⁽ˢ⁺¹⁾(m) R⟦X⟧` again as soon as the sign
`ε_0` of the first sequence is trivial; this refinement is not stated by Xu–Zhu, and Dwork's
congruence is its special case with all signs trivial. These congruences are the input to Dwork's
proof that the ratios `F⁽⁰⁾_{s+1}(X) / F⁽¹⁾_s(X^p)` converge `p`-adically, which is not done here.
The signed version is needed at `p = 2`: the constant datum `B⁽ⁱ⁾(j) = (-2)^{3j} / (j!)^3`, for
instance, satisfies the signed condition with `ε_i = -1` and not the ordinary one.

## Main definitions

* `TauCeti.dworkBlock p B m s`: the block truncation `∑_{m p^s ≤ j < (m + 1) p^s} B(j) X^j`.

## Main statements

* `TauCeti.cartier_dworkBlock`: the Cartier components of a block are blocks of the sections.
* `TauCeti.dworkBlock_succ_eq_sum`: a block of length `p^{s+1}` is the sum of the expanded blocks
  of length `p^s` of its sections.
* `TauCeti.sum_range_dworkBlock`: the first `M` blocks of length `p^s` add up to the truncation
  of `∑ B(j) X^j` at `M p^s`; in particular `TauCeti.dworkBlock_zero_left_eq_trunc`: the block
  `m = 0` is the truncation `F_s` at `p^s`.
* `TauCeti.dwork_congruence_of_sign`: the congruence modulo `p^s B⁽ˢ⁺¹⁾(m)` for a signed datum.
* `TauCeti.dwork_congruence_of_sign_of_eq_one`: the congruence modulo `p^{s+1} B⁽ˢ⁺¹⁾(m)` when
  the sign of the first sequence is trivial.
* `TauCeti.dwork_congruence`: Dwork's congruence for sequences in the fraction field of `R`.
* `TauCeti.signed_dwork_congruence`: the signed `2`-adic congruence modulo `2^s B⁽ˢ⁺¹⁾(m)`
  (Xu–Zhu, Theorem A.5(i′)).

## Implementation notes

The proof is by induction on `s`. The difference above, split by the residue of the exponent
modulo `p`, is a sum of the antisymmetric expressions
`D_{m,s}(f, g) = f(X) g_{m,s}(X) - f_{m,s}(X) g(X)` in the weighted sequences
`f = α B⁽ⁱ⁾`, `g = β B⁽ⁱ⁾`, where the weights `α`, `β` satisfy the same (signed) congruences
as the ratios. Splitting `D_{m,s+1}` by residues modulo `p` (`PowerSeries.cartier`) writes it
through `D_{m,s}` one level up, with weights multiplied by the ratios. When both weights satisfy
the congruences with the same sign `η`, the extra factor `p` comes from subtracting the leading
term `α(0) η^{⌊k/p⌋}` of each weight: the leading terms cancel because `D_{m,s+1}(f, f) = 0`, and
the remainders have sections divisible by `p`. At the top level the weights are the ratio
`r⁽⁰⁾_a`, with sign `ε_0`, and the constant `1`; when `ε_0 ≠ 1` the first step loses this factor,
and only that step.

## References

* B. Dwork, *p-adic cycles*, Publ. Math. IHÉS 37 (1969), 27–115, §1, Theorem 2.
* D. Xu and X. Zhu, *Bessel F-isocrystals for reductive groups*, Invent. Math. 227 (2022),
  997–1092, Appendix A.4–A.5.
-/

public section

open PowerSeries Finset

namespace TauCeti

section Block

variable {K : Type*} [Semiring K]

/-- The block truncation `∑_{m p^s ≤ j < (m + 1) p^s} B(j) X^j` of the power series with
coefficient sequence `B`: it keeps the indices `j` with `⌊j / p^s⌋ = m`. -/
noncomputable def dworkBlock (p : ℕ) (B : ℕ → K) (m s : ℕ) : K⟦X⟧ :=
  mk fun j ↦ if m * p ^ s ≤ j ∧ j < (m + 1) * p ^ s then B j else 0

@[simp]
theorem coeff_dworkBlock (p : ℕ) (B : ℕ → K) (m s j : ℕ) :
    coeff j (dworkBlock p B m s) = if m * p ^ s ≤ j ∧ j < (m + 1) * p ^ s then B j else 0 :=
  coeff_mk _ _

/-- A block of length `p ^ 0 = 1` is a single monomial. -/
@[simp]
theorem dworkBlock_zero (p : ℕ) (B : ℕ → K) (m : ℕ) :
    dworkBlock p B m 0 = monomial m (B m) := by
  ext j
  rw [coeff_dworkBlock, coeff_monomial, pow_zero, mul_one, mul_one]
  by_cases h : j = m
  · subst h
    simp
  · rw [ite_eq_right (by omega), ite_eq_right h]

/-- For a residue `a < p`, the `a`-th Cartier component of a block of length `p ^ (s + 1)` is the
block of length `p ^ s` of the section `n ↦ B (p * n + a)`. -/
@[simp]
theorem cartier_dworkBlock {p a : ℕ} (ha : a < p) (B : ℕ → K) (m s : ℕ) :
    cartier K p a (dworkBlock p B m (s + 1)) = dworkBlock p (fun n ↦ B (p * n + a)) m s := by
  ext n
  have hp : 0 < p := by omega
  have hdiv : (p * n + a) / p = n := by
    rw [Nat.mul_add_div hp, Nat.div_eq_of_lt ha, add_zero]
  have h₁ : m * p ^ s ≤ n ↔ m * p ^ s * p ≤ p * n + a := by
    rw [← Nat.le_div_iff_mul_le hp, hdiv]
  have h₂ : n < (m + 1) * p ^ s ↔ p * n + a < (m + 1) * p ^ s * p := by
    rw [← Nat.div_lt_iff_lt_mul hp, hdiv]
  simp only [coeff_cartier, coeff_dworkBlock, pow_succ, ← mul_assoc, ← h₁, ← h₂]

/-- The block truncation is additive in the coefficient sequence. -/
@[simp]
theorem dworkBlock_add (p : ℕ) (f g : ℕ → K) (m s : ℕ) :
    dworkBlock p (fun n ↦ f n + g n) m s = dworkBlock p f m s + dworkBlock p g m s := by
  ext n
  simp only [coeff_dworkBlock, map_add]
  split_ifs <;> simp

/-- Multiplying a block by a constant `c` multiplies its coefficient sequence on the left by `c`. -/
theorem C_mul_dworkBlock (p : ℕ) (c : K) (f : ℕ → K) (m s : ℕ) :
    C c * dworkBlock p f m s = dworkBlock p (fun n ↦ c * f n) m s := by
  ext n
  simp only [coeff_dworkBlock, coeff_C_mul]
  split_ifs <;> simp

/-- The first `M` blocks of length `p ^ s` add up to the truncation of `mk B` at `M p^s`. -/
theorem sum_range_dworkBlock (p : ℕ) (B : ℕ → K) (M s : ℕ) :
    ∑ m ∈ range M, dworkBlock p B m s = (trunc (M * p ^ s) (mk B) : K⟦X⟧) := by
  induction M with
  | zero => simp
  | succ M ih =>
    ext j
    simp only [sum_range_succ, map_add, ih, Polynomial.coeff_coe, coeff_trunc, coeff_dworkBlock,
      coeff_mk, add_mul, one_mul]
    generalize M * p ^ s = a
    split_ifs <;> first | omega | simp

/-- The block `m = 0` of length `p ^ s` is the truncation `F_s` of `mk B` at `p ^ s`. -/
theorem dworkBlock_zero_left_eq_trunc (p : ℕ) (B : ℕ → K) (s : ℕ) :
    dworkBlock p B 0 s = (trunc (p ^ s) (mk B) : K⟦X⟧) := by
  simpa using sum_range_dworkBlock p B 1 s

end Block

section BlockCommRing

variable {K : Type*} [CommRing K]

/-- A block of length `p ^ (s + 1)` is the sum over residues `a < p` of `X ^ a` times the expanded
block of length `p ^ s` of the section `n ↦ B (p * n + a)`. -/
theorem dworkBlock_succ_eq_sum {p : ℕ} (hp : p ≠ 0) (B : ℕ → K) (m s : ℕ) :
    dworkBlock p B m (s + 1) =
      ∑ a ∈ range p, X ^ a * expand p hp (dworkBlock p (fun n ↦ B (p * n + a)) m s) := by
  conv_lhs => rw [sum_X_pow_mul_expand_cartier p hp (dworkBlock p B m (s + 1))]
  refine sum_congr rfl fun a ha ↦ ?_
  rw [cartier_dworkBlock (mem_range.mp ha)]

end BlockCommRing

section Congruence

variable {R K : Type*} [CommRing R] [CommRing K] [Algebra R K]

/-! ### Weights satisfying the signed congruences -/

/-- The (signed) Dwork congruences `α(ν + j p^t) ≡ ε^j α(ν)` modulo `p^{t+1}` for `t = 1`, and
`α(ν + j p^t) ≡ α(ν)` modulo `p^{t+1}` for `t ≠ 1`. -/
private def IsDworkCongruent (p : ℕ) (ε : R) (α : ℕ → R) : Prop :=
  ∀ t ν j : ℕ, (p : R) ^ (t + 1) ∣ α (ν + j * p ^ t) - (if t = 1 then ε ^ j else 1) * α ν

private lemma IsDworkCongruent.dvd_sub_zero {p : ℕ} {ε : R} {α : ℕ → R}
    (hα : IsDworkCongruent p ε α) (k : ℕ) : (p : R) ∣ α k - α 0 := by
  simpa using hα 0 0 k

private lemma IsDworkCongruent.mul {p : ℕ} {ε ε' : R} {α β : ℕ → R}
    (hα : IsDworkCongruent p ε α) (hβ : IsDworkCongruent p ε' β) :
    IsDworkCongruent p (ε * ε') (fun n ↦ α n * β n) := by
  intro t ν j
  have key : α (ν + j * p ^ t) * β (ν + j * p ^ t) - (if t = 1 then (ε * ε') ^ j else 1) *
      (α ν * β ν) = α (ν + j * p ^ t) * (β (ν + j * p ^ t) - (if t = 1 then ε' ^ j else 1) * β ν) +
      (if t = 1 then ε' ^ j else 1) * β ν *
        (α (ν + j * p ^ t) - (if t = 1 then ε ^ j else 1) * α ν) := by
    split_ifs <;> ring
  rw [key]
  exact dvd_add (dvd_mul_of_dvd_right (hβ t ν j) _) (dvd_mul_of_dvd_right (hα t ν j) _)

/-- For `t ≠ 1` the congruence carries no sign. -/
private lemma IsDworkCongruent.dvd_of_ne_one {p : ℕ} {ε : R} {α : ℕ → R}
    (hα : IsDworkCongruent p ε α) {t : ℕ} (ht : t ≠ 1) (ν j : ℕ) :
    (p : R) ^ (t + 1) ∣ α (ν + j * p ^ t) - α ν := by
  simpa [ht] using hα t ν j

/-- For `t = 1` the congruence carries the sign `ε ^ j`. -/
private lemma IsDworkCongruent.dvd_one {p : ℕ} {ε : R} {α : ℕ → R}
    (hα : IsDworkCongruent p ε α) (ν j : ℕ) :
    (p : R) ^ 2 ∣ α (ν + j * p) - ε ^ j * α ν := by
  simpa using hα 1 ν j

private lemma isDworkCongruent_one (p : ℕ) : IsDworkCongruent p (1 : R) (fun _ ↦ 1) := by
  intro t ν j
  simp

private lemma IsDworkCongruent.unsigned_mul {p : ℕ} {ε : R} {Z α : ℕ → R}
    (hZ : IsDworkCongruent p 1 Z) (hα : IsDworkCongruent p ε α) :
    IsDworkCongruent p ε (fun n ↦ Z n * α n) := by
  simpa only [one_mul] using hZ.mul hα

/-- `ε ^ (ν + j p^t) = ε ^ ν` for `t ≠ 0` when `ε ^ p = 1`. -/
private lemma pow_add_mul_pow_eq {p : ℕ} {ε : R} (hεp : ε ^ p = 1) {t : ℕ} (ht : t ≠ 0)
    (ν j : ℕ) : ε ^ (ν + j * p ^ t) = ε ^ ν := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht
  rw [show j * p ^ (t + 1) = p * (j * p ^ t) by ring, pow_add, pow_mul, hεp, one_pow, mul_one]

private lemma isDworkCongruent_pow {p : ℕ} {ε : R} (hεp : ε ^ p = 1) (hε : (p : R) ∣ ε - 1) :
    IsDworkCongruent p 1 (fun n ↦ ε ^ n) := by
  intro t ν j
  simp only [one_pow, ite_self, one_mul]
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · rw [pow_zero, mul_one, zero_add, pow_one, pow_add, ← mul_sub_one]
    exact dvd_mul_of_dvd_right (hε.trans (sub_one_dvd_pow_sub_one ε j)) _
  · rw [pow_add_mul_pow_eq hεp ht.ne', sub_self]
    exact dvd_zero _

/-- The sections `n ↦ α (p n + a)` of a signed weight satisfy the unsigned congruences. -/
private lemma IsDworkCongruent.section {p : ℕ} {ε : R} {α : ℕ → R}
    (hα : IsDworkCongruent p ε α) (hε : (p : R) ∣ ε - 1) (a : ℕ) :
    IsDworkCongruent p 1 (fun n ↦ α (p * n + a)) := by
  intro t ν j
  simp only [one_pow, ite_self, one_mul]
  rw [show p * (ν + j * p ^ t) + a = p * ν + a + j * p ^ (t + 1) by ring]
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · have h := hα.dvd_one (p * ν + a) j
    rw [zero_add, pow_one, pow_one, show α (p * ν + a + j * p) - α (p * ν + a) =
      (α (p * ν + a + j * p) - ε ^ j * α (p * ν + a)) + (ε ^ j - 1) * α (p * ν + a) by ring]
    exact dvd_add ((dvd_pow_self _ two_ne_zero).trans h)
      (dvd_mul_of_dvd_left (hε.trans (sub_one_dvd_pow_sub_one ε j)) _)
  · exact (pow_dvd_pow _ (by omega)).trans (hα.dvd_of_ne_one (by omega) (p * ν + a) j)

/-- The section `n ↦ α (p n + a)` of a signed weight differs from `α 0 ε^n` by `p` times a weight
satisfying the unsigned congruences. -/
private lemma IsDworkCongruent.exists_section_sub {p : ℕ} (hpR : IsLeftRegular (p : R))
    {ε : R} {α : ℕ → R} (hα : IsDworkCongruent p ε α) (hεp : ε ^ p = 1)
    (hε : (p : R) ∣ ε - 1) (a : ℕ) :
    ∃ Z : ℕ → R, IsDworkCongruent p 1 Z ∧ ∀ n, α (p * n + a) - α 0 * ε ^ n = p * Z n := by
  have hdvd : ∀ n, (p : R) ∣ α (p * n + a) - α 0 * ε ^ n := by
    intro n
    have h₁ := hα.dvd_one a n
    rw [show α (p * n + a) - α 0 * ε ^ n =
      (α (a + n * p) - ε ^ n * α a) + ε ^ n * (α a - α 0) by
        rw [show p * n + a = a + n * p by ring]; ring]
    exact dvd_add ((dvd_pow_self _ two_ne_zero).trans h₁)
      (dvd_mul_of_dvd_right (hα.dvd_sub_zero a) _)
  choose Z hZ using hdvd
  refine ⟨Z, fun t ν j ↦ ?_, fun n ↦ hZ n⟩
  simp only [one_pow, ite_self, one_mul]
  have hmul : (p : R) * (Z (ν + j * p ^ t) - Z ν) =
      (α (p * ν + a + j * p ^ (t + 1)) - α (p * ν + a)) -
        α 0 * (ε ^ (ν + j * p ^ t) - ε ^ ν) := by
    rw [mul_sub, ← hZ, ← hZ, show p * (ν + j * p ^ t) + a = p * ν + a + j * p ^ (t + 1) by ring]
    ring
  suffices h : (p : R) ^ (t + 2) ∣ (p : R) * (Z (ν + j * p ^ t) - Z ν) by
    obtain ⟨c, hc⟩ := h
    refine ⟨c, hpR ?_⟩
    beta_reduce
    rw [hc]
    ring
  rw [hmul]
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · have h₁ := hα.dvd_one (p * ν + a) j
    rw [zero_add, pow_one, pow_zero, mul_one, show α (p * ν + a + j * p) - α (p * ν + a) -
        α 0 * (ε ^ (ν + j) - ε ^ ν) = (α (p * ν + a + j * p) - ε ^ j * α (p * ν + a)) +
        (ε ^ j - 1) * (α (p * ν + a) - α 0 * ε ^ ν) by ring, hZ ν]
    exact dvd_add h₁ (pow_two (p : R) ▸ mul_dvd_mul (hε.trans (sub_one_dvd_pow_sub_one ε j))
      (dvd_mul_right _ _))
  · rw [pow_add_mul_pow_eq hεp ht.ne', sub_self, mul_zero, sub_zero]
    exact hα.dvd_of_ne_one (by omega) (p * ν + a) j

/-! ### Coefficientwise membership -/

/-- Every coefficient of `F` lies in the `R`-submodule `M` of `K`. -/
private def CoeffMem (M : Submodule R K) (F : K⟦X⟧) : Prop :=
  ∀ n, coeff n F ∈ M

private lemma CoeffMem.add {M : Submodule R K} {F G : K⟦X⟧} (hF : CoeffMem M F)
    (hG : CoeffMem M G) : CoeffMem M (F + G) := fun n ↦ by
  rw [map_add]
  exact M.add_mem (hF n) (hG n)

private lemma CoeffMem.sum {ι : Type*} {M : Submodule R K} (s : Finset ι) {F : ι → K⟦X⟧}
    (hF : ∀ i ∈ s, CoeffMem M (F i)) : CoeffMem M (∑ i ∈ s, F i) := fun n ↦ by
  rw [map_sum]
  exact M.sum_mem fun i hi ↦ hF i hi n

private lemma CoeffMem.C_algebraMap_mul {M : Submodule R K} {F : K⟦X⟧} (hF : CoeffMem M F)
    (c : R) : CoeffMem M (C (algebraMap R K c) * F) := fun n ↦ by
  rw [coeff_C_mul, ← Algebra.smul_def]
  exact M.smul_mem c (hF n)

private lemma CoeffMem.C_mul {y : K} {F : K⟦X⟧} (hF : CoeffMem (R ∙ y) F) (x : K) :
    CoeffMem (R ∙ (x * y)) (C x * F) := fun n ↦ by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hF n)
  rw [coeff_C_mul, ← hc]
  exact Submodule.mem_span_singleton.mpr ⟨c, (mul_smul_comm c x y).symm⟩

private lemma CoeffMem.X_pow_mul_expand {M : Submodule R K} {F : K⟦X⟧} (hF : CoeffMem M F)
    {p : ℕ} (hp : p ≠ 0) (k : ℕ) : CoeffMem M (X ^ k * expand p hp F) := fun n ↦ by
  rw [coeff_X_pow_mul', coeff_expand]
  split_ifs
  · exact hF _
  · exact M.zero_mem
  · exact M.zero_mem

/-! ### The antisymmetric block differences -/

/-- The antisymmetric difference `f(X) g_{m,s}(X) - f_{m,s}(X) g(X)`. -/
private noncomputable def blockDiff (p m s : ℕ) (f g : ℕ → K) : K⟦X⟧ :=
  mk f * dworkBlock p g m s - dworkBlock p f m s * mk g

private lemma blockDiff_self (p m s : ℕ) (f : ℕ → K) : blockDiff p m s f f = 0 := by
  rw [blockDiff, mul_comm, sub_self]

private lemma blockDiff_comm (p m s : ℕ) (f g : ℕ → K) :
    blockDiff p m s f g = -blockDiff p m s g f := by
  rw [blockDiff, blockDiff]
  ring

private lemma blockDiff_add_mul_left (p m s : ℕ) (f g h : ℕ → K) (c : K) :
    blockDiff p m s (fun n ↦ f n + c * g n) h =
      blockDiff p m s f h + C c * blockDiff p m s g h := by
  simp only [blockDiff, mk_add, dworkBlock_add, ← C_mul_mk, ← C_mul_dworkBlock]
  ring

private lemma blockDiff_add_mul_right (p m s : ℕ) (f g h : ℕ → K) (c : K) :
    blockDiff p m s h (fun n ↦ f n + c * g n) =
      blockDiff p m s h f + C c * blockDiff p m s h g := by
  simp only [blockDiff, mk_add, dworkBlock_add, ← C_mul_mk, ← C_mul_dworkBlock]
  ring

private lemma blockDiff_mul_left (p m s : ℕ) (f g : ℕ → K) (c : K) :
    blockDiff p m s (fun n ↦ c * f n) g = C c * blockDiff p m s f g := by
  rw [blockDiff, blockDiff, ← C_mul_mk, ← C_mul_dworkBlock]
  ring

private lemma blockDiff_mul_right (p m s : ℕ) (f g : ℕ → K) (c : K) :
    blockDiff p m s f (fun n ↦ c * g n) = C c * blockDiff p m s f g := by
  rw [blockDiff_comm, blockDiff_mul_left, blockDiff_comm p m s g f]
  ring

private lemma coeff_blockDiff_zero (p m n : ℕ) (f g : ℕ → K) :
    coeff n (blockDiff p m 0 f g) = if m ≤ n then f (n - m) * g m - f m * g (n - m) else 0 := by
  simp only [blockDiff, dworkBlock_zero, monomial_eq_C_mul_X_pow, map_sub, mul_left_comm (mk f),
    mul_assoc (C (f m)), coeff_C_mul, coeff_mul_X_pow', coeff_X_pow_mul', coeff_mk]
  split_ifs <;> ring

private lemma blockDiff_succ {p : ℕ} (hp : p ≠ 0) (m s : ℕ) (f g : ℕ → K) :
    blockDiff p m (s + 1) f g = ∑ a ∈ range p, ∑ b ∈ range p, X ^ (a + b) *
      expand p hp (blockDiff p m s (fun n ↦ f (p * n + a)) (fun n ↦ g (p * n + b))) := by
  rw [blockDiff, mk_eq_sum_X_pow_mul_expand p hp f, mk_eq_sum_X_pow_mul_expand p hp g,
    dworkBlock_succ_eq_sum hp f, dworkBlock_succ_eq_sum hp g, sum_mul_sum, sum_mul_sum,
    ← sum_sub_distrib]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [blockDiff, map_sub, map_mul, map_mul, pow_add]
  ring

/-- The difference in Dwork's congruence is the sum over residues `a` of the expanded block
differences of the sections of the first sequence against the second. -/
private lemma mk_mul_expand_dworkBlock_sub {p : ℕ} (hp : p ≠ 0) (m s : ℕ) (f g : ℕ → K) :
    mk f * expand p hp (dworkBlock p g m s) - dworkBlock p f m (s + 1) * expand p hp (mk g) =
      ∑ a ∈ range p, X ^ a * expand p hp (blockDiff p m s (fun n ↦ f (p * n + a)) g) := by
  rw [mk_eq_sum_X_pow_mul_expand p hp f, dworkBlock_succ_eq_sum hp f, sum_mul, sum_mul,
    ← sum_sub_distrib]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [blockDiff, map_sub, map_mul, map_mul]
  ring

/-! ### The induction -/

variable {p : ℕ} {B : ℕ → ℕ → K} {r : ℕ → ℕ → ℕ → R}

/-- The values of a Dwork datum lie in `R`. -/
private lemma exists_algebraMap_eq (hp : 1 < p)
    (hBr : ∀ i a n, a < p → B i (p * n + a) = algebraMap R K (r i a n) * B (i + 1) n)
    (hB0 : ∀ i, ∃ c : R, B i 0 = algebraMap R K c) (j : ℕ) :
    ∀ i, ∃ c : R, B i j = algebraMap R K c := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro i
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact hB0 i
    · obtain ⟨c, hc⟩ := ih (j / p) (Nat.div_lt_self hj hp) (i + 1)
      refine ⟨r i (j % p) (j / p) * c, ?_⟩
      conv_lhs => rw [← Nat.div_add_mod j p]
      rw [hBr i _ _ (Nat.mod_lt j (by omega)), hc, map_mul]

/-- The case `s = 0`: the weights are constant modulo `p`. -/
private lemma blockDiff_zero_mem {C : ℕ → K} (hC : ∀ j, ∃ c : R, C j = algebraMap R K c)
    {α β : ℕ → R} (hα : ∀ k, (p : R) ∣ α k - α 0) (hβ : ∀ k, (p : R) ∣ β k - β 0) (m : ℕ) :
    CoeffMem (R ∙ ((p : K) * C m))
      (blockDiff p m 0 (fun k ↦ algebraMap R K (α k) * C k)
        (fun k ↦ algebraMap R K (β k) * C k)) := fun n ↦ by
  rw [coeff_blockDiff_zero]
  split_ifs
  · obtain ⟨x₁, hx₁⟩ := hα (n - m)
    obtain ⟨x₂, hx₂⟩ := hα m
    obtain ⟨y₁, hy₁⟩ := hβ m
    obtain ⟨y₂, hy₂⟩ := hβ (n - m)
    obtain ⟨c, hc⟩ := hC (n - m)
    have hd : α (n - m) * β m - α m * β (n - m) =
        p * (α 0 * (y₁ - y₂) + x₁ * β m - x₂ * β (n - m)) := by
      linear_combination β m * hx₁ - β (n - m) * hx₂ + α 0 * hy₁ - α 0 * hy₂
    refine Submodule.mem_span_singleton.mpr
      ⟨(α 0 * (y₁ - y₂) + x₁ * β m - x₂ * β (n - m)) * c, ?_⟩
    have hd' : algebraMap R K (α (n - m)) * algebraMap R K (β m) -
        algebraMap R K (α m) * algebraMap R K (β (n - m)) =
        (p : K) * algebraMap R K (α 0 * (y₁ - y₂) + x₁ * β m - x₂ * β (n - m)) := by
      rw [← map_mul, ← map_mul, ← map_sub, hd, map_mul, map_natCast]
    rw [Algebra.smul_def, hc, map_mul]
    linear_combination (-(algebraMap R K c * C m)) * hd'
  · exact Submodule.zero_mem _

/-- One step of the induction: the block difference of length `p ^ (s + 1)` at level `i` is
controlled by the block differences of length `p ^ s` at level `i + 1` of the sections of the
weights, multiplied by the ratios. -/
private lemma blockDiff_succ_mem (hp : p ≠ 0)
    (hBr : ∀ i a n, a < p → B i (p * n + a) = algebraMap R K (r i a n) * B (i + 1) n)
    {M : Submodule R K} {i m s : ℕ} {γ δ : ℕ → R}
    (h : ∀ a < p, ∀ b < p, CoeffMem M (blockDiff p m s
      (fun n ↦ algebraMap R K (γ (p * n + a) * r i a n) * B (i + 1) n)
      (fun n ↦ algebraMap R K (δ (p * n + b) * r i b n) * B (i + 1) n))) :
    CoeffMem M (blockDiff p m (s + 1) (fun k ↦ algebraMap R K (γ k) * B i k)
      (fun k ↦ algebraMap R K (δ k) * B i k)) := by
  have hsec : ∀ (ζ : ℕ → R) a, a < p → (fun n ↦ algebraMap R K (ζ (p * n + a)) * B i (p * n + a))
      = fun n ↦ algebraMap R K (ζ (p * n + a) * r i a n) * B (i + 1) n := fun ζ a ha ↦
    funext fun n ↦ by rw [hBr i a n ha, map_mul, mul_assoc]
  rw [blockDiff_succ hp]
  refine CoeffMem.sum _ fun a ha ↦ CoeffMem.sum _ fun b hb ↦ CoeffMem.X_pow_mul_expand ?_ hp _
  rw [hsec γ a (mem_range.mp ha), hsec δ b (mem_range.mp hb)]
  exact h a (mem_range.mp ha) b (mem_range.mp hb)

/-- The statement of the main induction at block length `p ^ s`: for weights `α`, `β` satisfying
the congruences with a common sign, the block difference at level `i` has coefficients in
`p^{s+1} B⁽ⁱ⁺ˢ⁾(m) R`. -/
private def BlockDiffBound (p : ℕ) (B : ℕ → ℕ → K) (m s : ℕ) : Prop :=
  ∀ (i : ℕ) (η : R), η ^ p = 1 → (p : R) ∣ η - 1 → ∀ α β : ℕ → R,
    IsDworkCongruent p η α → IsDworkCongruent p η β →
    CoeffMem (R ∙ ((p : K) ^ (s + 1) * B (i + s) m))
      (blockDiff p m s (fun k ↦ algebraMap R K (α k) * B i k)
        (fun k ↦ algebraMap R K (β k) * B i k))

/-- The inductive step of the main induction. Each weight is split into its leading term
`α(0) η^{⌊k/p⌋}` and a remainder whose sections are divisible by `p`; the leading terms cancel
by antisymmetry. -/
private lemma blockDiff_bound_succ (hp : 1 < p) (hpR : IsLeftRegular (p : R))
    (hBr : ∀ i a n, a < p → B i (p * n + a) = algebraMap R K (r i a n) * B (i + 1) n)
    {ε : ℕ → R} (hεp : ∀ i, ε i ^ p = 1) (hε : ∀ i, (p : R) ∣ ε i - 1)
    (hr : ∀ i a, a < p → IsDworkCongruent p (ε i) (r i a)) {m s : ℕ}
    (ih : BlockDiffBound (R := R) p B m s) : BlockDiffBound (R := R) p B m (s + 1) := by
  intro i η hηp hη α β hα hβ
  have hp0 : p ≠ 0 := by omega
  have hrs : ∀ a < p, ∀ {Z : ℕ → R}, IsDworkCongruent p 1 Z →
      IsDworkCongruent p (ε i) (fun n ↦ Z n * r i a n) := fun a ha _ hZ ↦
    hZ.unsigned_mul (hr i a ha)
  -- Subtract from each weight its leading term `E k = η ^ ⌊k / p⌋`; the remainders have
  -- sections divisible by `p`, and the leading terms cancel by antisymmetry.
  set E : ℕ → R := fun k ↦ η ^ (k / p) with hE
  have hEsec : ∀ a < p, ∀ n, E (p * n + a) = η ^ n := fun a ha n ↦ by
    simp only [hE, Nat.mul_add_div (by omega : 0 < p), Nat.div_eq_of_lt ha, add_zero]
  have hidx : (p : K) * ((p : K) ^ (s + 1) * B (i + 1 + s) m) =
      (p : K) ^ (s + 1 + 1) * B (i + (s + 1)) m := by
    rw [show i + 1 + s = i + (s + 1) by omega]
    ring
  have hsplit : ∀ γ : ℕ → R, (fun k ↦ algebraMap R K (γ k) * B i k) = fun k ↦
      algebraMap R K (γ k - γ 0 * E k) * B i k +
        algebraMap R K (γ 0) * (algebraMap R K (E k) * B i k) := fun γ ↦ funext fun k ↦ by
    rw [map_sub, map_mul]
    ring
  have hscale : ∀ {γ : ℕ → R}, IsDworkCongruent p η γ → ∀ a < p, ∃ Z : ℕ → R,
      IsDworkCongruent p 1 Z ∧
      (fun n ↦ algebraMap R K ((γ (p * n + a) - γ 0 * E (p * n + a)) * r i a n) * B (i + 1) n) =
        fun n ↦ (p : K) * (algebraMap R K (Z n * r i a n) * B (i + 1) n) := by
    intro γ hγ a ha
    obtain ⟨Z, hZ, hZeq⟩ := hγ.exists_section_sub hpR hηp hη a
    refine ⟨Z, hZ, funext fun n ↦ ?_⟩
    rw [hEsec a ha, hZeq]
    simp only [map_mul, map_natCast]
    ring
  have hEB : blockDiff p m (s + 1) (fun k ↦ algebraMap R K (E k) * B i k)
      (fun k ↦ algebraMap R K (β k) * B i k) =
      blockDiff p m (s + 1) (fun k ↦ algebraMap R K (E k) * B i k)
        (fun k ↦ algebraMap R K (β k - β 0 * E k) * B i k) := by
    rw [hsplit β, blockDiff_add_mul_right, blockDiff_self, mul_zero, add_zero]
  rw [hsplit α, blockDiff_add_mul_left, hEB]
  refine CoeffMem.add ?_ (CoeffMem.C_algebraMap_mul ?_ _)
  · refine blockDiff_succ_mem hp0 hBr fun a ha b hb ↦ ?_
    obtain ⟨Z, hZ, heq⟩ := hscale hα a ha
    rw [heq, blockDiff_mul_left, ← hidx]
    exact (ih (i + 1) (ε i) (hεp i) (hε i) _ _ (hrs a ha hZ)
      (hrs b hb (hβ.section hη b))).C_mul _
  · refine blockDiff_succ_mem hp0 hBr fun a ha b hb ↦ ?_
    obtain ⟨Z, hZ, heq⟩ := hscale hβ b hb
    have hEa : (fun n ↦ algebraMap R K (E (p * n + a) * r i a n) * B (i + 1) n) =
        fun n ↦ algebraMap R K (η ^ n * r i a n) * B (i + 1) n :=
      funext fun n ↦ by rw [hEsec a ha]
    rw [heq, hEa, blockDiff_mul_right, ← hidx]
    exact (ih (i + 1) (ε i) (hεp i) (hε i) _ _ (hrs a ha (isDworkCongruent_pow hηp hη))
      (hrs b hb hZ)).C_mul _

/-- The main induction: for weights `α`, `β` satisfying the congruences with a common sign, the
block difference of length `p ^ s` at level `i` has coefficients in `p^{s+1} B⁽ⁱ⁺ˢ⁾(m) R`. -/
private lemma blockDiff_bound (hp : 1 < p) (hpR : IsLeftRegular (p : R))
    (hBr : ∀ i a n, a < p → B i (p * n + a) = algebraMap R K (r i a n) * B (i + 1) n)
    (hint : ∀ j i, ∃ c : R, B i j = algebraMap R K c)
    {ε : ℕ → R} (hεp : ∀ i, ε i ^ p = 1) (hε : ∀ i, (p : R) ∣ ε i - 1)
    (hr : ∀ i a, a < p → IsDworkCongruent p (ε i) (r i a)) (m s : ℕ) :
    BlockDiffBound (R := R) p B m s := by
  induction s with
  | zero =>
    intro i η _ _ α β hα hβ
    simpa using blockDiff_zero_mem (fun j ↦ hint j i) hα.dvd_sub_zero hβ.dvd_sub_zero m
  | succ s ih => exact blockDiff_bound_succ hp hpR hBr hεp hε hr ih

private lemma CoeffMem.mono {M M' : Submodule R K} (hM : M ≤ M') {F : K⟦X⟧}
    (hF : CoeffMem M F) : CoeffMem M' F := fun n ↦ hM (hF n)

/-- The reduction of Dwork's congruence to block differences at level `1`. -/
private lemma exists_coeff_eq_of_coeffMem (hp : 1 < p)
    (hBr : ∀ i a n, a < p → B i (p * n + a) = algebraMap R K (r i a n) * B (i + 1) n)
    {y : K} {m s : ℕ}
    (h : ∀ a < p, CoeffMem (R ∙ y) (blockDiff p m s
      (fun n ↦ algebraMap R K (r 0 a n) * B 1 n) (fun n ↦ algebraMap R K 1 * B 1 n))) (N : ℕ) :
    ∃ c : R, coeff N (mk (B 0) * expand p (Nat.ne_zero_of_lt hp) (dworkBlock p (B 1) m s) -
      dworkBlock p (B 0) m (s + 1) * expand p (Nat.ne_zero_of_lt hp) (mk (B 1))) =
        y * algebraMap R K c := by
  have hB1 : B 1 = fun n ↦ algebraMap R K 1 * B 1 n := funext fun n ↦ by rw [map_one, one_mul]
  rw [mk_mul_expand_dworkBlock_sub]
  have hmem : CoeffMem (R ∙ y) (∑ a ∈ range p, X ^ a * expand p (Nat.ne_zero_of_lt hp)
      (blockDiff p m s (fun n ↦ B 0 (p * n + a)) (B 1))) := by
    refine CoeffMem.sum _ fun a ha ↦ CoeffMem.X_pow_mul_expand ?_ _ _
    have hsec : (fun n ↦ B 0 (p * n + a)) = fun n ↦ algebraMap R K (r 0 a n) * B 1 n :=
      funext fun n ↦ hBr 0 a n (mem_range.mp ha)
    have key := h a (mem_range.mp ha)
    rwa [← hB1, ← hsec] at key
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hmem N)
  exact ⟨c, by rw [← hc, Algebra.smul_def, mul_comm]⟩

/-- The hypotheses of Dwork's congruence in the form used by the induction: the recursion with
the residue on the right, integrality of all values, and the congruences of the ratios. -/
private lemma dwork_hyps_normalize (hp : 1 < p) (hB0 : ∀ i, ∃ c : R, B i 0 = algebraMap R K c)
    (hBr : ∀ i a n, a < p → B i (a + p * n) = algebraMap R K (r i a n) * B (i + 1) n)
    {ε : ℕ → R} (hr : ∀ i a n m t, a < p →
      (p : R) ^ (t + 1) ∣ r i a (n + m * p ^ t) - (if t = 1 then ε i ^ m else 1) * r i a n) :
    (∀ i a n, a < p → B i (p * n + a) = algebraMap R K (r i a n) * B (i + 1) n) ∧
      (∀ j i, ∃ c : R, B i j = algebraMap R K c) ∧
      ∀ i a, a < p → IsDworkCongruent p (ε i) (r i a) := by
  have hBr' : ∀ i a n, a < p → B i (p * n + a) = algebraMap R K (r i a n) * B (i + 1) n :=
    fun i a n ha ↦ by rw [add_comm]; exact hBr i a n ha
  exact ⟨hBr', exists_algebraMap_eq hp hBr' hB0, fun i a ha t ν j ↦ hr i a ν j t ha⟩

/-- **Dwork's congruence with signs.** Let `p > 1` be a non-zero-divisor of `R`, and let
`B⁽ⁱ⁾ : ℕ → K` satisfy `B⁽ⁱ⁾(0) ∈ R` and
`B⁽ⁱ⁾(a + p n) = r⁽ⁱ⁾_a(n) B⁽ⁱ⁺¹⁾(n)` for `a < p`, where the ratios `r⁽ⁱ⁾_a : ℕ → R` satisfy
`r⁽ⁱ⁾_a(n + m p^t) ≡ ε_i^m r⁽ⁱ⁾_a(n)` modulo `p^{t+1}` for `t = 1` and
`r⁽ⁱ⁾_a(n + m p^t) ≡ r⁽ⁱ⁾_a(n)` modulo `p^{t+1}` otherwise, for signs `ε_i` with `ε_i ^ p = 1` and
`p ∣ ε_i - 1`. Then every coefficient of
`F⁽⁰⁾(X) F⁽¹⁾_{m,s}(X^p) - F⁽⁰⁾_{m,s+1}(X) F⁽¹⁾(X^p)` lies in `p^s B⁽ˢ⁺¹⁾(m) R`. -/
theorem dwork_congruence_of_sign (hp : 1 < p) (hpR : IsLeftRegular (p : R))
    (hB0 : ∀ i, ∃ c : R, B i 0 = algebraMap R K c)
    (hBr : ∀ i a n, a < p → B i (a + p * n) = algebraMap R K (r i a n) * B (i + 1) n)
    (ε : ℕ → R) (hεp : ∀ i, ε i ^ p = 1) (hε : ∀ i, (p : R) ∣ ε i - 1)
    (hr : ∀ i a n m t, a < p →
      (p : R) ^ (t + 1) ∣ r i a (n + m * p ^ t) - (if t = 1 then ε i ^ m else 1) * r i a n)
    (m s N : ℕ) :
    ∃ c : R, coeff N (mk (B 0) * expand p (Nat.ne_zero_of_lt hp) (dworkBlock p (B 1) m s) -
      dworkBlock p (B 0) m (s + 1) * expand p (Nat.ne_zero_of_lt hp) (mk (B 1))) =
        (p : K) ^ s * B (s + 1) m * algebraMap R K c := by
  obtain ⟨hBr', hint, hr'⟩ := dwork_hyps_normalize hp hB0 hBr hr
  refine exists_coeff_eq_of_coeffMem hp hBr' (fun a ha ↦ ?_) N
  cases s with
  | zero =>
    refine (blockDiff_zero_mem (fun j ↦ hint j 1) (hr' 0 a ha).dvd_sub_zero
      (fun _ ↦ by simp) m).mono ?_
    rw [Submodule.span_singleton_le_iff_mem, pow_zero, one_mul]
    exact Submodule.mem_span_singleton.mpr ⟨p, by rw [Algebra.smul_def, map_natCast]⟩
  | succ s =>
    refine blockDiff_succ_mem (Nat.ne_zero_of_lt hp) hBr' fun a' ha' b hb ↦ ?_
    have h := blockDiff_bound hp hpR hBr' hint hεp hε hr' m s (1 + 1) (ε 1) (hεp 1) (hε 1)
      (fun n ↦ r 0 a (p * n + a') * r 1 a' n) (fun n ↦ 1 * r 1 b n)
      (((hr' 0 a ha).section (hε 0) a').unsigned_mul (hr' 1 a' ha'))
      ((isDworkCongruent_one p).unsigned_mul (hr' 1 b hb))
    rwa [show 1 + 1 + s = s + 1 + 1 by omega] at h

/-- **Dwork's congruence with signs, trivial first sign.** Under the hypotheses of
`TauCeti.dwork_congruence_of_sign`, if the first sign `ε_0` is `1` then every coefficient of
`F⁽⁰⁾(X) F⁽¹⁾_{m,s}(X^p) - F⁽⁰⁾_{m,s+1}(X) F⁽¹⁾(X^p)` lies in `p^{s+1} B⁽ˢ⁺¹⁾(m) R`. -/
theorem dwork_congruence_of_sign_of_eq_one (hp : 1 < p) (hpR : IsLeftRegular (p : R))
    (hB0 : ∀ i, ∃ c : R, B i 0 = algebraMap R K c)
    (hBr : ∀ i a n, a < p → B i (a + p * n) = algebraMap R K (r i a n) * B (i + 1) n)
    (ε : ℕ → R) (hεp : ∀ i, ε i ^ p = 1) (hε : ∀ i, (p : R) ∣ ε i - 1) (hε0 : ε 0 = 1)
    (hr : ∀ i a n m t, a < p →
      (p : R) ^ (t + 1) ∣ r i a (n + m * p ^ t) - (if t = 1 then ε i ^ m else 1) * r i a n)
    (m s N : ℕ) :
    ∃ c : R, coeff N (mk (B 0) * expand p (Nat.ne_zero_of_lt hp) (dworkBlock p (B 1) m s) -
      dworkBlock p (B 0) m (s + 1) * expand p (Nat.ne_zero_of_lt hp) (mk (B 1))) =
        (p : K) ^ (s + 1) * B (s + 1) m * algebraMap R K c := by
  obtain ⟨hBr', hint, hr'⟩ := dwork_hyps_normalize hp hB0 hBr hr
  refine exists_coeff_eq_of_coeffMem hp hBr' (fun a ha ↦ ?_) N
  have h := blockDiff_bound hp hpR hBr' hint hεp hε hr' m s 1 1 (one_pow p) (by simp) _ _
    (hε0 ▸ hr' 0 a ha) (isDworkCongruent_one p)
  rwa [show 1 + s = s + 1 by omega] at h

/-! ### Sequences in the fraction field -/

section FractionRing

variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] {B : ℕ → ℕ → K}

/-- The fraction-field hypotheses make `p` left regular in `R` and give the ratios
`r⁽ⁱ⁾_a(n) = B⁽ⁱ⁾(a + p n) / B⁽ⁱ⁺¹⁾(n)` as elements of `R`, with the recursion
`B⁽ⁱ⁾(a + p n) = r⁽ⁱ⁾_a(n) B⁽ⁱ⁺¹⁾(n)`. -/
private lemma exists_ratio {p : ℕ} (hpR : (p : R) ≠ 0) (hB : ∀ i j, B i j ≠ 0)
    (hb : ∀ i a n, a < p → ∃ c : R, B i (a + p * n) / B (i + 1) n = algebraMap R K c) :
    IsLeftRegular (p : R) ∧ ∃ r : ℕ → ℕ → ℕ → R,
      (∀ i a n, a < p → B i (a + p * n) / B (i + 1) n = algebraMap R K (r i a n)) ∧
      ∀ i a n, a < p → B i (a + p * n) = algebraMap R K (r i a n) * B (i + 1) n := by
  have : NoZeroDivisors R := (IsFractionRing.injective R K).noZeroDivisors _ (map_zero _)
    (map_mul _)
  refine ⟨IsLeftCancelMulZero.mul_left_cancel_of_ne_zero hpR, ?_⟩
  have hb' : ∀ i a n, ∃ c : R, a < p → B i (a + p * n) / B (i + 1) n = algebraMap R K c :=
    fun i a n ↦ if ha : a < p then (hb i a n ha).imp fun _ h _ ↦ h else ⟨0, fun h ↦ (ha h).elim⟩
  choose r hr using hb'
  exact ⟨r, hr, fun i a n hap ↦ by rw [← hr i a n hap, div_mul_cancel₀ _ (hB _ _)]⟩

/-- A congruence between ratios in the fraction field gives the congruence between the ratios
in `R`. -/
private lemma dvd_ratio_sub {p : ℕ} {r : ℕ → ℕ → ℕ → R}
    (hr : ∀ i a n, a < p → B i (a + p * n) / B (i + 1) n = algebraMap R K (r i a n))
    {i a n m t : ℕ} (ha : a < p) (v : R)
    (h : ∃ c : R, B i (a + p * n + m * p ^ (t + 1)) / B (i + 1) (n + m * p ^ t) -
      algebraMap R K v * (B i (a + p * n) / B (i + 1) n) = (p : K) ^ (t + 1) * algebraMap R K c) :
    (p : R) ^ (t + 1) ∣ r i a (n + m * p ^ t) - v * r i a n := by
  obtain ⟨c, hc⟩ := h
  rw [show a + p * n + m * p ^ (t + 1) = a + p * (n + m * p ^ t) by ring, hr i a _ ha,
    hr i a n ha] at hc
  refine ⟨c, IsFractionRing.injective R K ?_⟩
  simpa only [map_sub, map_mul, map_pow, map_natCast] using hc

/-- **Dwork's congruence** (Dwork, *p-adic cycles*, Theorem 2). Let `R` have fraction field `K`,
`p > 1` with `p ≠ 0` in `R`, and let `B⁽ⁱ⁾ : ℕ → Kˣ` satisfy `B⁽ⁱ⁾(0) ∈ R`,
`B⁽ⁱ⁾(a + p n) / B⁽ⁱ⁺¹⁾(n) ∈ R` for `a < p`, and
`B⁽ⁱ⁾(a + p n + m p^{s+1}) / B⁽ⁱ⁺¹⁾(n + m p^s) ≡ B⁽ⁱ⁾(a + p n) / B⁽ⁱ⁺¹⁾(n)` modulo `p^{s+1} R`.
Then `F⁽⁰⁾(X) F⁽¹⁾_{m,s}(X^p) - F⁽⁰⁾_{m,s+1}(X) F⁽¹⁾(X^p)` lies in `p^{s+1} B⁽ˢ⁺¹⁾(m) R⟦X⟧`. -/
theorem dwork_congruence {p : ℕ} (hp : 1 < p) (hpR : (p : R) ≠ 0) (hB : ∀ i j, B i j ≠ 0)
    (ha : ∀ i, ∃ c : R, B i 0 = algebraMap R K c)
    (hb : ∀ i a n, a < p → ∃ c : R, B i (a + p * n) / B (i + 1) n = algebraMap R K c)
    (hc : ∀ i a n m s, a < p → ∃ c : R,
      B i (a + p * n + m * p ^ (s + 1)) / B (i + 1) (n + m * p ^ s) -
        B i (a + p * n) / B (i + 1) n = (p : K) ^ (s + 1) * algebraMap R K c)
    (m s N : ℕ) :
    ∃ c : R, coeff N (mk (B 0) * expand p (Nat.ne_zero_of_lt hp) (dworkBlock p (B 1) m s) -
      dworkBlock p (B 0) m (s + 1) * expand p (Nat.ne_zero_of_lt hp) (mk (B 1))) =
        (p : K) ^ (s + 1) * B (s + 1) m * algebraMap R K c := by
  obtain ⟨hpR, r, hr, hBr⟩ := exists_ratio hpR hB hb
  have hcR : ∀ i a n m t, a < p → (p : R) ^ (t + 1) ∣
      r i a (n + m * p ^ t) - (if t = 1 then (1 : R) ^ m else 1) * r i a n :=
    fun i a n m t hap ↦ by
      simpa only [one_pow, ite_self] using
        dvd_ratio_sub hr hap 1 (by simpa only [map_one, one_mul] using hc i a n m t hap)
  exact dwork_congruence_of_sign_of_eq_one hp hpR ha hBr (fun _ ↦ 1) (fun _ ↦ one_pow p)
    (fun _ ↦ by simp) rfl hcR m s N

/-- Two signs `x, y ∈ ℤˣ` that are congruent modulo `4` in `R` are equal, when `2` is a
non-unit and a non-zero-divisor of `R`. -/
private lemma units_eq_of_four_dvd (h2 : ¬IsUnit (2 : R)) (h2R : IsLeftRegular (2 : R))
    {x y : ℤˣ} (h : (4 : R) ∣ ((x : ℤ) : R) - ((y : ℤ) : R)) : x = y := by
  have key : ∀ c : R, (2 : R) = 4 * c → False := fun c hc ↦
    h2 (IsUnit.of_mul_eq_one c (h2R (by linear_combination (-1 : R) * hc)))
  rcases Int.units_eq_one_or x with rfl | rfl <;> rcases Int.units_eq_one_or y with rfl | rfl
  · rfl
  · obtain ⟨c, hc⟩ := h
    exact (key c (by simpa [one_add_one_eq_two] using hc)).elim
  · obtain ⟨c, hc⟩ := h
    exact (key (-c) (by linear_combination (-1 : R) * (by simpa using hc :
      (-1 : R) - 1 = 4 * c))).elim
  · rfl

/-- Under the signed condition, the signs at `t = 1` form a character: `u(i, 1, m) = u(i, 1, 1)^m`.
This uses that `r⁽ⁱ⁾_0(0) = B⁽ⁱ⁾(0) / B⁽ⁱ⁺¹⁾(0)` is a unit. -/
private lemma units_eq_pow (h2 : ¬IsUnit (2 : R)) (h2R : IsLeftRegular (2 : R))
    {ρ : ℕ → R} (hρ : IsUnit (ρ 0)) {u : ℕ → ℤˣ}
    (hc : ∀ n m, (4 : R) ∣ ρ (n + m * 2) - ((u m : ℤ) : R) * ρ n) (m : ℕ) :
    u m = u 1 ^ m := by
  induction m with
  | zero =>
    refine units_eq_of_four_dvd h2 h2R ?_
    have h := hc 0 0
    simp only [zero_mul, add_zero] at h
    rw [show ρ 0 - ((u 0 : ℤ) : R) * ρ 0 = -((((u 0 : ℤ) : R) - ((1 : ℤˣ) : ℤ)) * ρ 0) by
      push_cast; ring, dvd_neg, hρ.dvd_mul_right] at h
    rwa [pow_zero]
  | succ m ih =>
    refine units_eq_of_four_dvd h2 h2R ?_
    have h₁ := hc (m * 2) 1
    have h₂ := hc 0 m
    have h₃ := hc 0 (m + 1)
    simp only [zero_add, one_mul] at h₁ h₂ h₃
    rw [show m * 2 + 2 = (m + 1) * 2 by ring] at h₁
    have h₄ : (4 : R) ∣ (((u (m + 1) : ℤ) : R) - ((u 1 : ℤ) : R) * ((u m : ℤ) : R)) * ρ 0 := by
      have := dvd_sub (dvd_add h₁ (dvd_mul_of_dvd_right h₂ ((u 1 : ℤ) : R))) h₃
      convert this using 1
      ring
    rw [hρ.dvd_mul_right] at h₄
    rwa [pow_succ, ← ih, Units.val_mul, Int.cast_mul, mul_comm (((u m : ℤ) : R))]

/-- **The signed `2`-adic Dwork congruence** (Xu–Zhu, Theorem A.5(i′)). Let `R` have fraction
field `K`, with `2` nonzero and not a unit in `R`, and let `B⁽ⁱ⁾ : ℕ → Kˣ` satisfy:
`B⁽ⁱ⁾(0)` is a unit of `R`; `B⁽ⁱ⁾(a + 2n) / B⁽ⁱ⁺¹⁾(n) ∈ R` for `a ∈ {0, 1}`; and the signed
congruence `B⁽ⁱ⁾(a + 2n + m 2^{s+1}) / B⁽ⁱ⁺¹⁾(n + m 2^s) ≡ u(i,s,m) B⁽ⁱ⁾(a + 2n) / B⁽ⁱ⁺¹⁾(n)`
modulo `2^{s+1} R`, with signs `u(i,s,m) = ±1` independent of `a, n` and equal to `1` for `s ≠ 1`.
Then `F⁽⁰⁾(X) F⁽¹⁾_{m,s}(X²) - F⁽⁰⁾_{m,s+1}(X) F⁽¹⁾(X²)` lies in `2^s B⁽ˢ⁺¹⁾(m) R⟦X⟧`. -/
theorem signed_dwork_congruence (h2R : (2 : R) ≠ 0) (h2 : ¬IsUnit (2 : R))
    (hB : ∀ i j, B i j ≠ 0)
    (u : ℕ → ℕ → ℕ → ℤˣ) (hu : ∀ i s m, s ≠ 1 → u i s m = 1)
    (ha : ∀ i, ∃ r : Rˣ, B i 0 = algebraMap R K r)
    (hb : ∀ i a n, a < 2 → ∃ r : R, B i (a + 2 * n) / B (i + 1) n = algebraMap R K r)
    (hc : ∀ i a n m s, a < 2 → ∃ r : R,
      B i (a + 2 * n + m * 2 ^ (s + 1)) / B (i + 1) (n + m * 2 ^ s)
        - ((u i s m : ℤ) : K) * (B i (a + 2 * n) / B (i + 1) n)
        = 2 ^ (s + 1) * algebraMap R K r)
    (m s N : ℕ) :
    ∃ r : R, coeff N
        (mk (B 0) * expand 2 two_ne_zero (dworkBlock 2 (B 1) m s)
          - dworkBlock 2 (B 0) m (s + 1) * expand 2 two_ne_zero (mk (B 1)))
      = 2 ^ s * B (s + 1) m * algebraMap R K r := by
  obtain ⟨h2R, r, hr, hBr⟩ := exists_ratio (p := 2) (by exact_mod_cast h2R) hB hb
  rw [Nat.cast_ofNat] at h2R
  -- The congruences of the ratios in `R`, with the signs `u`.
  have hcR : ∀ i a n m t, a < 2 →
      (2 : R) ^ (t + 1) ∣ r i a (n + m * 2 ^ t) - ((u i t m : ℤ) : R) * r i a n := by
    intro i a n m t hap
    have h := hc i a n m t hap
    rw [← map_intCast (algebraMap R K)] at h
    simpa using dvd_ratio_sub (p := 2) hr hap ((u i t m : ℤ) : R) (by simpa using h)
  -- `r⁽ⁱ⁾_0(0) = B⁽ⁱ⁾(0) / B⁽ⁱ⁺¹⁾(0)` is a unit, so the signs at `t = 1` form a character.
  have hunit : ∀ i, IsUnit (r i 0 0) := fun i ↦ by
    obtain ⟨c, hc⟩ := ha i
    obtain ⟨c', hc'⟩ := ha (i + 1)
    have h := hBr i 0 0 two_pos
    rw [hc, hc', ← map_mul] at h
    exact isUnit_of_mul_isUnit_left ((IsFractionRing.injective R K h) ▸ c.isUnit)
  have hpow : ∀ i m, u i 1 m = u i 1 1 ^ m := fun i ↦
    units_eq_pow h2 h2R (hunit i) fun n m ↦ by
      have h := hcR i 0 n m 1 two_pos
      norm_num at h
      exact h
  have ha' : ∀ i, ∃ c : R, B i 0 = algebraMap R K c := fun i ↦
    let ⟨c, hc⟩ := ha i
    ⟨c, hc⟩
  have hεp : ∀ i, ((u i 1 1 : ℤ) : R) ^ 2 = 1 := fun i ↦ by
    rcases Int.units_eq_one_or (u i 1 1) with h | h <;> simp [h]
  have hε : ∀ i, ((2 : ℕ) : R) ∣ ((u i 1 1 : ℤ) : R) - 1 := fun i ↦ by
    rcases Int.units_eq_one_or (u i 1 1) with h | h <;> rw [h] <;> norm_num
  have hrε : ∀ i a n m t, a < 2 → ((2 : ℕ) : R) ^ (t + 1) ∣ r i a (n + m * 2 ^ t) -
      (if t = 1 then ((u i 1 1 : ℤ) : R) ^ m else 1) * r i a n := by
    intro i a n m t hap
    split_ifs with ht
    · subst ht
      rw [← Int.cast_pow, ← Units.val_pow_eq_pow_val, ← hpow]
      simpa using hcR i a n m 1 hap
    · simpa [hu i t m ht] using hcR i a n m t hap
  obtain ⟨c, hc⟩ := dwork_congruence_of_sign (p := 2) one_lt_two (by simpa using h2R) ha' hBr
    (fun i ↦ ((u i 1 1 : ℤ) : R)) hεp hε hrε m s N
  rw [Nat.cast_ofNat] at hc
  exact ⟨c, hc⟩

end FractionRing

end Congruence

end TauCeti
