/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Polynomial.Div
import TauCeti.Algebra.Polynomial.Map.Basic
import TauCeti.Algebra.Polynomial.Map.ZMod

/-!
# Hensel lifting of factorizations modulo powers

Let `R` be a commutative ring and `m ∈ R`. A congruence `a ≡ b` modulo `m` between polynomials,
coefficient by coefficient, is written `C m ∣ a - b`. This file lifts factorizations `f ≡ g h`
modulo `m`, with `h` monic and a Bézout relation `s g + t h ≡ 1` modulo `m`, to factorizations
modulo powers of `m`, and specializes to integer polynomials modulo powers of a natural number `p`,
where the Bézout relation is coprimality in `(ZMod p)[X]`.

The polynomials `f` and `g` need not be monic. Division by the monic lift `h'` corrects the other
factor: if `f ≡ g' h'` modulo `n`, then the quotient `f /ₘ h'` is congruent to `g'` modulo `n`, and
its degree and leading coefficient are determined by those of `f`
(`Polynomial.C_dvd_divByMonic_sub_of_dvd_sub_mul`). Uniqueness uses that a Bézout relation modulo
`m` gives one modulo every power of `m`, so it holds for zero divisors `m` as well.

Factorizations of a monic polynomial into coprime monic factors along a Henselian pair are treated
in `TauCeti.RingTheory.Henselian.Factorization`.

## Main results

Over a commutative ring `R`, for `m : R`:

* `Polynomial.exists_hensel_step`: the quadratic step from `m` to `m ^ 2`, with Bézout cofactors.
* `Polynomial.exists_hensel_lift`, `Polynomial.hensel_lift_unique`: existence and uniqueness of
  the lift of a factorization into two factors modulo `m ^ k`.
* `Polynomial.exists_hensel_lift_prod`: lifting of `f ≡ lc(f) ∏ i, u i`, for `lc(f)` a unit modulo
  `m` and finitely many pairwise coprime monic factors.
* `Polynomial.exists_C_pow_dvd_mul_add_mul_sub_one`: Bézout relations modulo `m` lift to powers.
* `Polynomial.exists_C_pow_dvd_sub_mul_of_dvd_mul`: if `u` divides `g q` modulo `m ^ l` and is
  coprime to `q` modulo `m`, then it divides `g` modulo `m ^ l`.

For integer polynomials and a natural number `p`:

* `Polynomial.exists_hensel_lift_int`, `Polynomial.hensel_lift_int_unique`: Hensel's lemma and its
  uniqueness, for every `p`, prime or not.
* `Polynomial.exists_hensel_lift_int_prod`: several factors, for a prime `p ∤ lc(f)`.
* `Polynomial.exists_C_pow_dvd_sub_mul_of_dvd`: for `f` squarefree modulo a prime `p` and `g ∣ f`,
  a polynomial dividing `f` modulo `p ^ l` and `g` modulo `p` divides `g` modulo `p ^ l`.

## References

* J. von zur Gathen and J. Gerhard, *Modern Computer Algebra*, 3rd ed., Cambridge University Press,
  2013, Algorithm 15.10, pp. 445–446, Theorem 15.11, p. 446, Theorem 15.12, p. 447,
  Theorem 15.14, p. 448, Corollary 15.15, p. 449, Algorithm 15.17, p. 450, and Theorem 15.18,
  p. 451.
* B. Braams, `lean-POLY` (<https://github.com/bjbraams/lean-POLY>),
  `POLY/FactorizationAlgorithms/Hensel.lean` and
  `POLY/FactorizationAlgorithms/Recombination.lean`: the Hensel steps and the statements over `ℤ`
  for two factors and for the transfer of divisibility are adapted from there.
-/

public section

namespace Polynomial

section CommRing

variable {R : Type*} [CommRing R] {m : R}

/-- One Hensel step for the factors alone: a factorization `f ≡ g h` modulo a multiple `n` of `m`,
with `h` monic and `g`, `h` satisfying a Bézout relation modulo `m`, lifts modulo `n m`. -/
private theorem exists_hensel_step_aux {n : R} (hmn : m ∣ n) {f g h s t : R[X]}
    (hfgh : C n ∣ f - g * h) (hst : C m ∣ s * g + t * h - 1) (hh : h.Monic) :
    ∃ g' h' : R[X], C (n * m) ∣ f - g' * h' ∧ C n ∣ g' - g ∧ C n ∣ h' - h ∧ h'.Monic ∧
      h'.natDegree = h.natDegree := by
  nontriviality R
  obtain ⟨e, he⟩ := hfgh
  obtain ⟨w, hw⟩ := hst
  obtain ⟨c, rfl⟩ := hmn
  have hdiv := modByMonic_add_div (s * e) h
  have hlt : (C (m * c) * (s * e %ₘ h)).degree < h.degree := by
    rw [← smul_eq_C_mul]
    exact (degree_smul_le _ _).trans_lt (degree_modByMonic_lt _ hh)
  refine ⟨g + C (m * c) * (t * e + s * e /ₘ h * g), h + C (m * c) * (s * e %ₘ h),
    ⟨-(e * w) - C c * (t * e + s * e /ₘ h * g) * (s * e %ₘ h), ?_⟩, ⟨_, add_sub_cancel_left _ _⟩,
    ⟨_, add_sub_cancel_left _ _⟩, hh.add_of_left hlt, natDegree_add_eq_left_of_degree_lt hlt⟩
  simp only [C_mul] at he ⊢
  linear_combination he - C m * C c * e * hw - C m * C c * g * hdiv

/-- If `f ≡ g₁ h'` modulo `n` with `h'` monic, then `g₁` may be replaced by the quotient `f /ₘ h'`;
and if `f ≡ g h` and `h' ≡ h` modulo `m`, this quotient is congruent to `g` modulo `m`. -/
private theorem C_dvd_sub_divByMonic_mul_and {n : R} {f g g₁ h h' : R[X]} (hh' : h'.Monic)
    (hf : C n ∣ f - g₁ * h') (hfgh : C m ∣ f - g * h) (hh : C m ∣ h' - h) :
    C n ∣ f - f /ₘ h' * h' ∧ C m ∣ f /ₘ h' - g := by
  constructor
  · rw [mul_comm, ← modByMonic_eq_sub_mul_div]
    exact C_dvd_modByMonic_of_dvd_sub_mul hh' (mul_comm g₁ h' ▸ hf)
  · refine C_dvd_divByMonic_sub_of_dvd_sub_mul hh' ?_
    convert dvd_sub hfgh (hh.mul_left g) using 1
    ring

/-- **Quadratic Hensel step**: over a commutative ring, let `f ≡ g h` and `s g + t h ≡ 1` modulo
`m`, with `h` monic and `deg f = deg g + deg h`. Then there are `g', h', s', t'` congruent to
`g, h, s, t` modulo `m` with `f ≡ g' h'` and `s' g' + t' h' ≡ 1` modulo `m ^ 2`, with `h'` monic,
`deg g' = deg g` and `deg h' = deg h`. The leading coefficient of `f` may be divisible by `m`, and
nothing is assumed on the degrees of `s` and `t`. -/
theorem exists_hensel_step (m : R) {f g h s t : R[X]}
    (hfgh : C m ∣ f - g * h) (hst : C m ∣ s * g + t * h - 1) (hh : h.Monic)
    (hdeg : f.natDegree = g.natDegree + h.natDegree) :
    ∃ g' h' s' t' : R[X], C (m ^ 2) ∣ f - g' * h' ∧ C (m ^ 2) ∣ s' * g' + t' * h' - 1 ∧
      C m ∣ g' - g ∧ C m ∣ h' - h ∧ C m ∣ s' - s ∧ C m ∣ t' - t ∧ h'.Monic ∧
      g'.natDegree = g.natDegree ∧ h'.natDegree = h.natDegree := by
  obtain ⟨g₁, h', hf, -, hh'h, hh', hd⟩ := exists_hensel_step_aux dvd_rfl hfgh hst hh
  rw [← pow_two] at hf
  obtain ⟨hf', a, ha⟩ := C_dvd_sub_divByMonic_mul_and hh' hf hfgh hh'h
  obtain ⟨b, hb⟩ := hh'h
  obtain ⟨w, hw⟩ := hst
  -- the error in the Bézout relation for `f /ₘ h'` and `h'`
  set β := w + s * a + t * b
  have hβ : s * (f /ₘ h') + t * h' - 1 = C m * β := by
    linear_combination hw + s * ha + t * hb
  refine ⟨f /ₘ h', h', s - s * (C m * β), t - t * (C m * β), hf', ⟨-β ^ 2, ?_⟩, ⟨a, ha⟩, ⟨b, hb⟩,
    ⟨-(s * β), by ring⟩, ⟨-(t * β), by ring⟩, hh', ?_, hd⟩
  · rw [C_pow]
    linear_combination (1 - C m * β) * hβ
  · rw [natDegree_divByMonic _ hh', hd, hdeg, Nat.add_sub_cancel]

/-- A Bézout relation `s g + t h ≡ 1` modulo `m` survives replacing `g` and `h` by polynomials
congruent to them modulo `m`. -/
private theorem C_dvd_mul_add_mul_sub_one_of_dvd_sub {g h g' h' s t : R[X]}
    (hst : C m ∣ s * g + t * h - 1) (hg : C m ∣ g' - g) (hh : C m ∣ h' - h) :
    C m ∣ s * g' + t * h' - 1 := by
  convert dvd_add hst (dvd_add (hg.mul_left s) (hh.mul_left t)) using 1
  ring

/-- **Hensel lifting over a commutative ring**: if `f ≡ g h` and `s g + t h ≡ 1` modulo `m`, with
`h` monic, then for every `k` there are `gₖ ≡ g` and `hₖ ≡ h` modulo `m` with `f ≡ gₖ hₖ` modulo
`m ^ k`, `hₖ` monic and `deg hₖ = deg h`. The degree of `gₖ` may exceed that of `g`. -/
theorem exists_hensel_lift {f g h s t : R[X]} (hfgh : C m ∣ f - g * h)
    (hst : C m ∣ s * g + t * h - 1) (hh : h.Monic) (k : ℕ) :
    ∃ gₖ hₖ : R[X], C (m ^ k) ∣ f - gₖ * hₖ ∧ C m ∣ gₖ - g ∧ C m ∣ hₖ - h ∧ hₖ.Monic ∧
      hₖ.natDegree = h.natDegree := by
  rcases k with _ | k
  · exact ⟨g, h, by simp, by simp, by simp, hh, rfl⟩
  induction k with
  | zero => exact ⟨g, h, by simpa using hfgh, by simp, by simp, hh, rfl⟩
  | succ k ih =>
    obtain ⟨gₖ, hₖ, hf, hg, hh', hm, hd⟩ := ih
    have hst' : C m ∣ s * gₖ + t * hₖ - 1 := C_dvd_mul_add_mul_sub_one_of_dvd_sub hst hg hh'
    have hmk : m ∣ m ^ (k + 1) := dvd_pow_self m k.succ_ne_zero
    have hCmk : C m ∣ C (m ^ (k + 1)) := _root_.map_dvd C hmk
    obtain ⟨g', h', hf', hg'', hh'', hm', hd'⟩ := exists_hensel_step_aux hmk hf hst' hm
    exact ⟨g', h', by rwa [pow_succ], by simpa using dvd_add (hCmk.trans hg'') hg,
      by simpa using dvd_add (hCmk.trans hh'') hh', hm', hd'.trans hd⟩

/-- A Bézout relation modulo `m` gives one modulo every power of `m`. -/
theorem exists_C_pow_dvd_mul_add_mul_sub_one {a b s t : R[X]} (hst : C m ∣ s * a + t * b - 1)
    (k : ℕ) : ∃ s' t' : R[X], C (m ^ k) ∣ s' * a + t' * b - 1 := by
  obtain ⟨w, hw⟩ := hst
  obtain ⟨u, v, huv⟩ : IsCoprime (s * a + t * b) (C (m ^ k)) := by
    rw [C_pow]
    exact IsCoprime.pow_right ⟨1, -w, by linear_combination hw⟩
  exact ⟨u * s, u * t, -v, by linear_combination huv⟩

/-- If `u` and `q` satisfy a Bézout relation modulo `m` and `u` divides `g q` modulo `m ^ l`, then
`u` divides `g` modulo `m ^ l`. -/
theorem exists_C_pow_dvd_sub_mul_of_dvd_mul {g q u s t : R[X]}
    (hst : C m ∣ s * u + t * q - 1) {l : ℕ} (h : ∃ w : R[X], C (m ^ l) ∣ g * q - u * w) :
    ∃ w : R[X], C (m ^ l) ∣ g - u * w := by
  obtain ⟨s', t', c, hc⟩ := exists_C_pow_dvd_mul_add_mul_sub_one hst l
  obtain ⟨w, d, hd⟩ := h
  exact ⟨s' * g + t' * w, t' * d - g * c, by linear_combination t' * hd - g * hc⟩

/-- **Uniqueness of Hensel lifting over a commutative ring**: if `g₁ h₁ ≡ g₂ h₂` modulo `m ^ k`
with `h₁`, `h₂` monic and congruent modulo `m`, and `g₁`, `h₂` satisfy a Bézout relation modulo
`m`, then `g₁ ≡ g₂` and `h₁ ≡ h₂` modulo `m ^ k`. The element `m` may be a zero divisor. -/
theorem hensel_lift_unique {g₁ h₁ g₂ h₂ s t : R[X]} (hst : C m ∣ s * g₁ + t * h₂ - 1)
    (hh : C m ∣ h₁ - h₂) (hm₁ : h₁.Monic) (hm₂ : h₂.Monic) {k : ℕ}
    (hgh : C (m ^ k) ∣ g₁ * h₁ - g₂ * h₂) :
    C (m ^ k) ∣ g₁ - g₂ ∧ C (m ^ k) ∣ h₁ - h₂ := by
  by_cases hu : IsUnit m
  · exact ⟨((hu.pow k).map C).dvd, ((hu.pow k).map C).dvd⟩
  have hdeg : h₁.natDegree = h₂.natDegree := by
    refine le_antisymm ?_ ?_
    · refine (hm₂.isUnit_or_natDegree_le_of_C_dvd_sub_mul hm₁ (a := 1) ?_).resolve_left hu
      rwa [mul_one, dvd_sub_comm]
    · refine (hm₁.isUnit_or_natDegree_le_of_C_dvd_sub_mul hm₂ (a := 1) ?_).resolve_left hu
      rwa [mul_one]
  -- A Bézout relation modulo `m ^ k` shows that `h₂` divides `h₁` modulo `m ^ k`; the remainder
  -- is `h₁ - h₂`.
  have key : C (m ^ k) ∣ h₁ - h₂ := by
    obtain ⟨w, hw⟩ : ∃ w : R[X], C (m ^ k) ∣ h₁ - h₂ * w :=
      exists_C_pow_dvd_sub_mul_of_dvd_mul (q := g₁) (s := t) (t := s) (by rwa [add_comm])
        ⟨g₂, by rwa [mul_comm h₁, mul_comm h₂]⟩
    have hrem : h₁ %ₘ h₂ = h₁ - h₂ := by
      nontriviality R
      have hdeg' : h₁.degree = h₂.degree := by
        rw [degree_eq_natDegree hm₁.ne_zero, degree_eq_natDegree hm₂.ne_zero, hdeg]
      exact (div_modByMonic_unique 1 (h₁ - h₂) hm₂ ⟨by ring, hdeg' ▸
        degree_sub_lt_left hdeg' hm₁.ne_zero (hm₁.trans hm₂.symm)⟩).2
    exact hrem ▸ C_dvd_modByMonic_of_dvd_sub_mul hm₂ hw
  refine ⟨?_, key⟩
  have hdvd : C (m ^ k) ∣ h₁ * (g₁ - g₂) - h₁ * 0 := by
    convert dvd_sub hgh (key.mul_left g₂) using 1
    ring
  simpa [mul_divByMonic_cancel_left _ hm₁] using C_dvd_divByMonic_sub_of_dvd_sub_mul hm₁ hdvd

/-- If `f ≡ lc(f) P u` modulo `m` with `lc(f)` a unit modulo `m`, `u` monic and `P`, `u` coprime
modulo `m`, then `u` lifts to a monic `h` with `f ≡ g h` modulo `m ^ k`, where `g ≡ lc(f) P` modulo
`m` has the same leading coefficient as `f`. -/
private theorem exists_hensel_lift_leadingCoeff {f P u s t : R[X]}
    (hlc : IsCoprime f.leadingCoeff m) (hum : u.Monic) (hst : C m ∣ s * P + t * u - 1)
    (hfac : C m ∣ f - C f.leadingCoeff * P * u) (k : ℕ) :
    ∃ g h : R[X], C (m ^ k) ∣ f - g * h ∧ C m ∣ g - C f.leadingCoeff * P ∧ C m ∣ h - u ∧
      h.Monic ∧ h.natDegree = u.natDegree ∧ g.leadingCoeff = f.leadingCoeff := by
  by_cases hu : IsUnit m
  · exact ⟨C f.leadingCoeff, u, ((hu.pow k).map C).dvd, (hu.map C).dvd, (hu.map C).dvd, hum, rfl,
      leadingCoeff_C _⟩
  obtain ⟨s', hst'⟩ : ∃ s' : R[X], C m ∣ s' * (C f.leadingCoeff * P) + t * u - 1 := by
    obtain ⟨x, y, hxy⟩ := hlc
    obtain ⟨w, hw⟩ := hst
    have hC : C x * C f.leadingCoeff + C y * C m = 1 := by rw [← C_mul, ← C_mul, ← C_add, hxy, C_1]
    exact ⟨s * C x, w - C y * s * P, by linear_combination hw + s * P * hC⟩
  obtain ⟨g', h, hf, -, hhu, hh, hd⟩ := exists_hensel_lift hfac hst' hum k
  obtain ⟨hf', hg⟩ := C_dvd_sub_divByMonic_mul_and hh hf hfac hhu
  refine ⟨f /ₘ h, h, hf', hg, hhu, hh, hd,
    leadingCoeff_divByMonic_of_monic hh (not_lt.1 fun hlt => hu ?_)⟩
  -- If `deg f < deg h`, then `f /ₘ h = 0`, so `m` divides `lc(f) P`, hence `f` and `lc(f)`.
  nontriviality R
  rw [(divByMonic_eq_zero_iff hh).2 hlt, zero_sub, dvd_neg] at hg
  have hmf : C m ∣ f := (dvd_sub_left (hg.mul_right u)).1 hfac
  exact hlc.isUnit_of_dvd' ((C_dvd_iff_dvd_coeff _ _).1 hmf f.natDegree) dvd_rfl

/-- **Hensel lifting of several factors over a commutative ring**: let `f ≡ lc(f) ∏ i ∈ I, u i`
modulo `m`, with `lc(f)` a unit modulo `m` and the `u i` monic with pairwise Bézout relations
modulo `m`. Then for every `k` there are monic `v i ≡ u i` modulo `m`, of the same degrees, with
`f ≡ lc(f) ∏ i ∈ I, v i` modulo `m ^ k`. -/
theorem exists_hensel_lift_prod {f : R[X]} (hlc : IsCoprime f.leadingCoeff m) {ι : Type*}
    {I : Finset ι} {u : ι → R[X]} (hmon : ∀ i ∈ I, (u i).Monic)
    (hcop : (I : Set ι).Pairwise fun i j => ∃ s t : R[X], C m ∣ s * u i + t * u j - 1)
    (hfac : C m ∣ f - C f.leadingCoeff * ∏ i ∈ I, u i) (k : ℕ) :
    ∃ v : ι → R[X], (∀ i ∈ I, (v i).Monic ∧ C m ∣ v i - u i ∧ (v i).natDegree = (u i).natDegree) ∧
      C (m ^ k) ∣ f - C f.leadingCoeff * ∏ i ∈ I, v i := by
  classical
  by_cases hu : IsUnit m
  · exact ⟨u, fun i hi => ⟨hmon i hi, by simp, rfl⟩, ((hu.pow k).map C).dvd⟩
  induction I using Finset.induction_on generalizing f with
  | empty =>
    refine ⟨u, by simp, ?_⟩
    rw [Finset.prod_empty, mul_one] at hfac ⊢
    -- `f` is constant, since otherwise `m` divides `lc(f)`.
    have h0 : f.natDegree = 0 := by
      by_contra h0
      have := (C_dvd_iff_dvd_coeff _ _).1 hfac f.natDegree
      rw [coeff_sub, coeff_C_of_ne_zero h0, sub_zero] at this
      exact hu (hlc.isUnit_of_dvd' this dvd_rfl)
    rw [leadingCoeff, h0, ← eq_C_of_natDegree_eq_zero h0, sub_self]
    exact dvd_zero _
  | insert a I ha ih =>
    obtain ⟨s, t, hst⟩ : ∃ s t : R[X], C m ∣ s * ∏ i ∈ I, u i + t * u a - 1 := by
      have hiff (g h : R[X]) := isCoprime_map_iff_exists_C_dvd (m := m) (g := g) (h := h)
        Ideal.Quotient.mk_surjective
        fun _ => Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
      rw [← hiff, Polynomial.map_prod]
      exact IsCoprime.prod_left fun i hi => (hiff _ _).2 <|
        hcop (by simp [hi]) (by simp) (by rintro rfl; exact ha hi)
    rw [Finset.prod_insert ha, mul_comm (u a), ← mul_assoc] at hfac
    obtain ⟨g, h, hf, hg, hha, hh, hd, hlcg⟩ := exists_hensel_lift_leadingCoeff hlc
      (hmon a (by simp)) hst hfac k
    rw [← hlcg] at hlc hg
    obtain ⟨v, hv, hgv⟩ := ih hlc (fun i hi => hmon i (by simp [hi])) (hcop.mono (by simp)) hg
    refine ⟨Function.update v a h, fun i hi => ?_, ?_⟩
    · rcases eq_or_ne i a with rfl | hia
      · rw [Function.update_self]
        exact ⟨hh, hha, hd⟩
      · rw [Function.update_of_ne hia]
        exact hv i ((Finset.mem_insert.1 hi).resolve_left hia)
    · rw [Finset.prod_insert ha, Function.update_self, Finset.prod_update_of_notMem ha, ← hlcg]
      convert dvd_add hf (hgv.mul_right h) using 1
      ring

end CommRing

/-! ### Integer polynomials modulo powers of `p` -/

section Int

variable {p : ℕ}

/-- **Hensel's lemma over `ℤ`**: let `f ≡ g h` modulo a natural number `p`, with `h` monic and
`g`, `h` coprime modulo `p`. For every `k` there are `gₖ ≡ g` and `hₖ ≡ h` modulo `p` with
`f ≡ gₖ hₖ` modulo `p ^ k`, `hₖ` monic and `deg hₖ = deg h`. Here `p` need not be prime and may
divide `lc(f)`, and `g` need not be monic; the degree of `gₖ` may exceed that of `g`. -/
theorem exists_hensel_lift_int {f g h : ℤ[X]}
    (hfgh : C (p : ℤ) ∣ f - g * h) (hh : h.Monic)
    (hcop : IsCoprime (g.map (Int.castRingHom (ZMod p))) (h.map (Int.castRingHom (ZMod p))))
    (k : ℕ) :
    ∃ gₖ hₖ : ℤ[X], C ((p : ℤ) ^ k) ∣ f - gₖ * hₖ ∧ C (p : ℤ) ∣ gₖ - g ∧
      C (p : ℤ) ∣ hₖ - h ∧ hₖ.Monic ∧ hₖ.natDegree = h.natDegree := by
  obtain ⟨s, t, hst⟩ := isCoprime_map_intCastRingHom_zmod_iff.1 hcop
  exact exists_hensel_lift hfgh hst hh k

/-- **Uniqueness of Hensel lifting over `ℤ`**: let `g`, `h` be coprime modulo a natural number `p`,
prime or not. If `f ≡ g₁ h₁ ≡ g₂ h₂` modulo `p ^ k`, where `h₁`, `h₂` are monic and congruent to
`h` modulo `p` and `g₁ ≡ g` modulo `p`, then `g₁ ≡ g₂` and `h₁ ≡ h₂` modulo `p ^ k`. -/
theorem hensel_lift_int_unique {f g h : ℤ[X]}
    (hcop : IsCoprime (g.map (Int.castRingHom (ZMod p))) (h.map (Int.castRingHom (ZMod p))))
    {k : ℕ} {g₁ h₁ g₂ h₂ : ℤ[X]}
    (h₁f : C ((p : ℤ) ^ k) ∣ f - g₁ * h₁) (h₁g : C (p : ℤ) ∣ g₁ - g) (h₁h : C (p : ℤ) ∣ h₁ - h)
    (h₁m : h₁.Monic)
    (h₂f : C ((p : ℤ) ^ k) ∣ f - g₂ * h₂) (h₂h : C (p : ℤ) ∣ h₂ - h) (h₂m : h₂.Monic) :
    C ((p : ℤ) ^ k) ∣ g₁ - g₂ ∧ C ((p : ℤ) ^ k) ∣ h₁ - h₂ := by
  obtain ⟨s, t, hst⟩ := isCoprime_map_intCastRingHom_zmod_iff.1 hcop
  have hst' : C (p : ℤ) ∣ s * g₁ + t * h₂ - 1 := C_dvd_mul_add_mul_sub_one_of_dvd_sub hst h₁g h₂h
  exact hensel_lift_unique hst' (by simpa using dvd_sub h₁h h₂h) h₁m h₂m
    (by simpa using dvd_sub h₂f h₁f)

/-- **Multifactor Hensel lifting over `ℤ`**: let `p` be a prime not dividing `lc(f)` and
`f ≡ lc(f) ∏ i, u i` modulo `p`, with the `u i` monic and pairwise coprime modulo `p`. For every
`k` there are monic `v i ≡ u i` modulo `p`, of the same degrees, with `f ≡ lc(f) ∏ i, v i` modulo
`p ^ k`. -/
theorem exists_hensel_lift_int_prod (hp : p.Prime) {f : ℤ[X]}
    (hlc : ¬ (p : ℤ) ∣ f.leadingCoeff) {ι : Type*} [Fintype ι] {u : ι → ℤ[X]}
    (hmon : ∀ i, (u i).Monic)
    (hcop : Pairwise fun i j ↦ IsCoprime ((u i).map (Int.castRingHom (ZMod p)))
      ((u j).map (Int.castRingHom (ZMod p))))
    (hfac : C (p : ℤ) ∣ f - C f.leadingCoeff * ∏ i, u i) (k : ℕ) :
    ∃ v : ι → ℤ[X], (∀ i, (v i).Monic) ∧ (∀ i, C (p : ℤ) ∣ v i - u i) ∧
      (∀ i, (v i).natDegree = (u i).natDegree) ∧
      C ((p : ℤ) ^ k) ∣ f - C f.leadingCoeff * ∏ i, v i := by
  have hlc' : IsCoprime f.leadingCoeff (p : ℤ) :=
    ((Nat.prime_iff_prime_int.1 hp).coprime_iff_not_dvd.2 hlc).symm
  obtain ⟨v, hv, hfv⟩ := exists_hensel_lift_prod hlc' (fun i _ => hmon i)
    (fun i _ j _ hij => isCoprime_map_intCastRingHom_zmod_iff.1 (hcop hij)) hfac k
  exact ⟨v, fun i => (hv i (Finset.mem_univ i)).1, fun i => (hv i (Finset.mem_univ i)).2.1,
    fun i => (hv i (Finset.mem_univ i)).2.2, hfv⟩

/-- **Transfer of divisibility from `p` to `p ^ l`**: let `p` be prime, `f` squarefree modulo `p`
and `g ∣ f`. If `u` divides `f` modulo `p ^ l` and divides `g` modulo `p`, then `u` divides `g`
modulo `p ^ l`. The polynomial `u` need not be monic, and `p` may divide `lc(f)`. -/
theorem exists_C_pow_dvd_sub_mul_of_dvd (hp : p.Prime) {f g u : ℤ[X]}
    (hsq : Squarefree (f.map (Int.castRingHom (ZMod p)))) (hgf : g ∣ f) {l : ℕ}
    (huf : ∃ w : ℤ[X], C ((p : ℤ) ^ l) ∣ f - u * w)
    (hug : ∃ w : ℤ[X], C (p : ℤ) ∣ g - u * w) :
    ∃ w : ℤ[X], C ((p : ℤ) ^ l) ∣ g - u * w := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨q, rfl⟩ := hgf
  obtain ⟨w, hw⟩ := hug
  have hdvd : u.map (Int.castRingHom (ZMod p)) ∣ g.map (Int.castRingHom (ZMod p)) := by
    rw [C_eq_natCast, ← map_intCastRingHom_zmod_eq_zero_iff, Polynomial.map_sub,
      Polynomial.map_mul, sub_eq_zero] at hw
    exact ⟨_, hw⟩
  rw [Polynomial.map_mul] at hsq
  obtain ⟨s, t, hst⟩ := isCoprime_map_intCastRingHom_zmod_iff.1
    ((squarefree_mul_iff.1 hsq).1.of_dvd_left hdvd).isCoprime
  exact exists_C_pow_dvd_sub_mul_of_dvd_mul hst huf

end Int

end Polynomial
