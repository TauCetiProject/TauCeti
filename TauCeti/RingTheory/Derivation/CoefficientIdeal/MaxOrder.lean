/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Derivation.CoefficientIdeal.Basic
public import TauCeti.RingTheory.Derivation.Order.Basic
public import Mathlib.RingTheory.Ideal.Colon
import TauCeti.RingTheory.RegularLocalRing.AssociatedGraded

/-!
# Coefficient filtrations of ideals of maximal order at most `a`

Let `R` be a commutative `k`-algebra, `I` an ideal of `R`, `D = Ideal.derivativeIdeal k` and
`G_j = G_j(I, a)` the pieces of the coefficient filtration (`Ideal.coefficientFiltration`). Always
`D(G_{s + 1}) ≤ G_s`. This file proves that equality holds when `I` has maximal order at most
`a`, in the ring-theoretic form `D^a(I) = R`, and `R` is a `ℚ`-algebra:

`D(G_{s + 1}(I, a)) = G_s(I, a)` for every `s`.

On a smooth variety over a field of characteristic zero, `D^a(I)` is the unit ideal exactly when
the order of `I` is at most `a` at every point; the hypothesis `a = max-ord(I)` of the sources
enters only through this bound. Characteristic zero is needed: over `𝔽_p`, `I = (x)` has
`D(I) = R` while `G_j((x), 1) = (x^j)` and `D((x^p)) = (x^p) ≠ (x^{p - 1})`.

The proof is local in nature. If `x ∈ G_1 = D^{a - 1}(I)` and `δ` is a `k`-derivation, then
differentiating `x^{n + 1} f ∈ G_{t + n + 1}` for `f ∈ G_t` and inducting on `t` puts
`(δ x)^{t + 1} x^n f` in `D(G_{t + n + 1})` (Kollár's proof of Proposition 99 (3)). So the ideal
of elements `r` with `r G_s ≤ D(G_{s + 1})` contains `G_1` and a power of every `δ x`; its
radical therefore contains `D(G_1) = D^a(I) = R`, so it is the unit ideal.

Consequently `D^t(G_{s + t}) = G_s`. In particular `D^s(G_s) = R`, so `G_s` again has maximal
order at most `s`, and `D^{s - 1}(G_s) = D^{a - 1}(I)` for `s ≥ 1`: the ideal whose order-one
elements are the maximal contact elements is the same for `(G_s, s)` as for `(I, a)`. Also
`D^{s - 1}(G_s) · D(G_s) ≤ G_s`, which says that `G_s` is *MC-invariant*: by Kollár's
Proposition 94 this is what makes `G_s` invariant under the coordinate changes `x ↦ x + b` with
`b` in the maximal contact ideal, the basis of the independence of the weighted resolution
invariant from the choice of a hypersurface of maximal contact.

Finally, at a prime `p` with regular localization, over a field of characteristic zero and with
finitely generated projective differentials, if `I` has order exactly `a ≥ 1` at `p` then
`G_s(I, a)` has order exactly `s` at `p`.

## Main results

* `Ideal.derivativeIdeal_coefficientFiltration_ideal_succ`: `D(G_{s + 1}) = G_s` when
  `D^a(I) = R`, `a ≠ 0` and `R` is a `ℚ`-algebra.
* `Ideal.iterate_derivativeIdeal_coefficientFiltration_ideal_add`: `D^t(G_{s + t}) = G_s`.
* `Ideal.iterate_derivativeIdeal_coefficientFiltration_ideal_self`: `D^s(G_s) = R`.
* `Ideal.iterate_derivativeIdeal_coefficientFiltration_ideal_sub_one`:
  `D^{s - 1}(G_s) = D^{a - 1}(I)` for `s ≠ 0`.
* `Ideal.iterate_derivativeIdeal_sub_one_mul_derivativeIdeal_coefficientFiltration_ideal_le`:
  `D^{s - 1}(G_s) · D(G_s) ≤ G_s`.
* `Ideal.orderAt_coefficientFiltration_ideal`: at a regular prime where `I` has order `a ≠ 0`,
  `G_s(I, a)` has order `s`.

## References

* J. Kollár, *Resolution of singularities – Seattle lecture*, arXiv:math/0508332, Proposition 94
  and Proposition 99 with its proof.
* M. H. Quek, *Logarithmic resolution via weighted toroidal blow-ups*, Algebr. Geom. 9 (2022),
  Lemma 5.4 (iii)–(v) and (viii).
* D. Abramovich, M. Temkin and J. Włodarczyk, *Functorial embedded resolution via weighted
  blowings up*, Algebra Number Theory (2024), §4.1–4.2.
-/

public section

namespace Ideal

section RatAlgebra

variable {k R : Type*} [CommSemiring k] [CommRing R] [Algebra k R] [Algebra ℚ R]
  {I : Ideal R} {a : ℕ}

/-- One step of the induction behind `Ideal.coefficientFiltration_ideal_le_derivativeIdeal`: for
`x ∈ G_1` and `f ∈ G_t`, differentiating `x^{n + 1} f ∈ G_{t + n + 1}` shows that
`(δ x)^{t + 1} x^n f ∈ D(G_{t + n + 1})` as soon as `(δ x)^t x^{n + 1} δ f` lies there. -/
private theorem pow_mul_pow_mul_mem_derivativeIdeal_of_mem {x f : R}
    (hx : x ∈ (I.coefficientFiltration k a).ideal 1) (δ : Derivation k R R) {t n : ℕ}
    (hf : f ∈ (I.coefficientFiltration k a).ideal t)
    (h : δ x ^ t * x ^ (n + 1) * δ f ∈
      ((I.coefficientFiltration k a).ideal (t + n + 1)).derivativeIdeal k) :
    δ x ^ (t + 1) * x ^ n * f ∈
      ((I.coefficientFiltration k a).ideal (t + n + 1)).derivativeIdeal k := by
  set F := I.coefficientFiltration k a
  have hmem : x ^ (n + 1) * f ∈ F.ideal (t + n + 1) := by
    rw [show t + n + 1 = (n + 1) + t by omega]
    exact F.ideal_mul_le _ _ (mul_mem_mul (F.ideal_one_pow_le _ (pow_mem_pow hx _)) hf)
  have hδ := mul_mem_left _ (δ x ^ t) (apply_mem_derivativeIdeal k δ hmem)
  have hexp : δ x ^ t * δ (x ^ (n + 1) * f) =
      δ x ^ t * x ^ (n + 1) * δ f + ((n + 1 : ℕ) : R) * (δ x ^ (t + 1) * x ^ n * f) := by
    rw [Derivation.leibniz, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, add_tsub_cancel_right]
    ring
  rw [hexp] at hδ
  have hunit : IsUnit ((n + 1 : ℕ) : R) := by
    simpa using (IsUnit.mk0 ((n + 1 : ℕ) : ℚ) (by positivity)).map (algebraMap ℚ R)
  exact (unit_mul_mem_iff_mem _ hunit).mp ((Submodule.add_mem_iff_right _ h).mp hδ)

/-- For `x ∈ G_1(I, a)`, a `k`-derivation `δ` and `f ∈ G_t(I, a)`,
`(δ x)^{t + 1} x^n f ∈ D(G_{t + n + 1}(I, a))` (Kollár's proof of Proposition 99 (3)). -/
private theorem pow_mul_pow_mul_mem_derivativeIdeal {x : R}
    (hx : x ∈ (I.coefficientFiltration k a).ideal 1) (δ : Derivation k R R) (t : ℕ) :
    ∀ (n : ℕ) {f : R}, f ∈ (I.coefficientFiltration k a).ideal t →
      δ x ^ (t + 1) * x ^ n * f ∈
        ((I.coefficientFiltration k a).ideal (t + n + 1)).derivativeIdeal k := by
  set F := I.coefficientFiltration k a
  induction t with
  | zero =>
    intro n f hf
    refine pow_mul_pow_mul_mem_derivativeIdeal_of_mem hx δ hf (le_derivativeIdeal k _ ?_)
    rw [pow_zero, one_mul, zero_add]
    exact mul_mem_right _ _ (F.ideal_one_pow_le _ (pow_mem_pow hx _))
  | succ t ih =>
    intro n f hf
    refine pow_mul_pow_mul_mem_derivativeIdeal_of_mem hx δ hf ?_
    have := ih (n + 1) (derivativeIdeal_coefficientFiltration_ideal_succ_le t
      (apply_mem_derivativeIdeal k δ hf))
    rwa [show t + (n + 1) + 1 = t + 1 + n + 1 by omega] at this

/-- If `D^a(I) = R` with `a ≠ 0`, in a `ℚ`-algebra, then `G_s(I, a) ≤ D(G_{s + 1}(I, a))`: the
nontrivial half of `Ideal.derivativeIdeal_coefficientFiltration_ideal_succ`. -/
private theorem coefficientFiltration_ideal_le_derivativeIdeal (ha : a ≠ 0)
    (hI : (derivativeIdeal k)^[a] I = ⊤) (s : ℕ) :
    (I.coefficientFiltration k a).ideal s ≤
      ((I.coefficientFiltration k a).ideal (s + 1)).derivativeIdeal k := by
  set F := I.coefficientFiltration k a
  -- The elements `r` with `r G_s ≤ D(G_{s + 1})`; its radical contains `D(G_1) = D^a(I)`.
  set Q := (F.ideal (s + 1)).derivativeIdeal k |>.colon (F.ideal s : Set R)
  have hJ : (derivativeIdeal k)^[a - 1] I ≤ F.ideal 1 := (coefficientFiltration_ideal_one ha).ge
  have hQ : (derivativeIdeal k)^[a - 1 + 1] I ≤ Q.radical := by
    rw [Function.iterate_succ_apply']
    refine (derivativeIdeal_le_iff k).mpr ⟨fun x hx ↦ le_radical ?_, fun δ x hx ↦ ⟨s + 1, ?_⟩⟩
    · refine Submodule.mem_colon.mpr fun f hf ↦ le_derivativeIdeal k _ ?_
      rw [smul_eq_mul, add_comm]
      exact F.ideal_mul_le _ _ (mul_mem_mul (hJ hx) hf)
    · refine Submodule.mem_colon.mpr fun f hf ↦ ?_
      simpa using pow_mul_pow_mul_mem_derivativeIdeal (hJ hx) δ s 0 hf
  rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr ha), hI, top_le_iff, radical_eq_top] at hQ
  intro f hf
  simpa using Submodule.mem_colon.mp (hQ ▸ Submodule.mem_top : (1 : R) ∈ Q) f hf

/-- **The derivative ideal lowers the coefficient filtration by exactly one.** If `D^a(I) = R`
with `a ≠ 0`, in a `ℚ`-algebra, then `D(G_{s + 1}(I, a)) = G_s(I, a)` for every `s`. -/
theorem derivativeIdeal_coefficientFiltration_ideal_succ (ha : a ≠ 0)
    (hI : (derivativeIdeal k)^[a] I = ⊤) (s : ℕ) :
    ((I.coefficientFiltration k a).ideal (s + 1)).derivativeIdeal k =
      (I.coefficientFiltration k a).ideal s :=
  le_antisymm (derivativeIdeal_coefficientFiltration_ideal_succ_le s)
    (coefficientFiltration_ideal_le_derivativeIdeal ha hI s)

/-- If `D^a(I) = R` with `a ≠ 0`, in a `ℚ`-algebra, then `D^t(G_{s + t}(I, a)) = G_s(I, a)`. -/
theorem iterate_derivativeIdeal_coefficientFiltration_ideal_add (ha : a ≠ 0)
    (hI : (derivativeIdeal k)^[a] I = ⊤) (s t : ℕ) :
    (derivativeIdeal k)^[t] ((I.coefficientFiltration k a).ideal (s + t)) =
      (I.coefficientFiltration k a).ideal s := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply, ← add_assoc,
      derivativeIdeal_coefficientFiltration_ideal_succ ha hI, ih]

/-- If `D^a(I) = R` with `a ≠ 0`, in a `ℚ`-algebra, then `D^s(G_s(I, a)) = R`: the ideal
`G_s(I, a)` has maximal order at most `s`. -/
theorem iterate_derivativeIdeal_coefficientFiltration_ideal_self (ha : a ≠ 0)
    (hI : (derivativeIdeal k)^[a] I = ⊤) (s : ℕ) :
    (derivativeIdeal k)^[s] ((I.coefficientFiltration k a).ideal s) = ⊤ := by
  simpa using iterate_derivativeIdeal_coefficientFiltration_ideal_add ha hI 0 s

/-- If `D^a(I) = R` with `a ≠ 0`, in a `ℚ`-algebra, then for `s ≠ 0`
`D^{s - 1}(G_s(I, a)) = D^{a - 1}(I)`: the maximal contact ideal of `(G_s(I, a), s)` is that of
`(I, a)`. -/
theorem iterate_derivativeIdeal_coefficientFiltration_ideal_sub_one (ha : a ≠ 0)
    (hI : (derivativeIdeal k)^[a] I = ⊤) {s : ℕ} (hs : s ≠ 0) :
    (derivativeIdeal k)^[s - 1] ((I.coefficientFiltration k a).ideal s) =
      (derivativeIdeal k)^[a - 1] I := by
  have h := iterate_derivativeIdeal_coefficientFiltration_ideal_add ha hI 1 (s - 1)
  rwa [Nat.add_sub_cancel' (Nat.one_le_iff_ne_zero.mpr hs), coefficientFiltration_ideal_one ha]
    at h

/-- **The pieces of the coefficient filtration are MC-invariant.** If `D^a(I) = R` with `a ≠ 0`,
in a `ℚ`-algebra, then `D^{s - 1}(G_s(I, a)) · D(G_s(I, a)) ≤ G_s(I, a)`. -/
theorem iterate_derivativeIdeal_sub_one_mul_derivativeIdeal_coefficientFiltration_ideal_le
    (ha : a ≠ 0) (hI : (derivativeIdeal k)^[a] I = ⊤) (s : ℕ) :
    (derivativeIdeal k)^[s - 1] ((I.coefficientFiltration k a).ideal s) *
        ((I.coefficientFiltration k a).ideal s).derivativeIdeal k ≤
      (I.coefficientFiltration k a).ideal s := by
  set F := I.coefficientFiltration k a
  rcases s with _ | s
  · simp [F]
  · rw [iterate_derivativeIdeal_coefficientFiltration_ideal_sub_one ha hI s.succ_ne_zero,
      ← coefficientFiltration_ideal_one ha, derivativeIdeal_coefficientFiltration_ideal_succ ha hI,
      add_comm s 1]
    exact F.ideal_mul_le 1 s

end RatAlgebra

section SmoothCharZero

variable (k : Type*) [Field k] [CharZero k] {R : Type*} [CommRing R] [Algebra k R]

/-- Over a characteristic-zero field, at a prime `p` with regular localization of an algebra with
finitely generated projective differentials, if `I` has order `a ≠ 0` at `p` then `G_s(I, a)` has
order `s` at `p`. -/
theorem orderAt_coefficientFiltration_ideal [Module.Projective R Ω[R⁄k]]
    [Module.Finite R Ω[R⁄k]] {I : Ideal R} {a : ℕ} (ha : a ≠ 0) {p : PrimeSpectrum R}
    [IsRegularLocalRing (Localization.AtPrime p.asIdeal)] (h : I.orderAt p = a) (s : ℕ) :
    ((I.coefficientFiltration k a).ideal s).orderAt p = s := by
  set F := I.coefficientFiltration k a
  refine le_antisymm ?_ (natCast_le_orderAt_coefficientFiltration_ideal h.ge s)
  -- `D^{a - 1}(I)` has order one at `p`, and its `s`-th power lies in `G_s`.
  have hJ : ((derivativeIdeal k)^[a - 1] I).orderAt p = 1 := by
    rw [orderAt_derivativeIdeal_iterate k, h, ← ENat.natCast_sub,
      Nat.sub_sub_self (Nat.one_le_iff_ne_zero.mpr ha), Nat.cast_one]
  have hle : ((derivativeIdeal k)^[a - 1] I) ^ s ≤ F.ideal s :=
    (pow_right_mono (coefficientFiltration_ideal_one ha).ge s).trans (F.ideal_one_pow_le s)
  have := orderAt_anti hle p
  rwa [orderAt_pow, hJ, nsmul_one] at this

end SmoothCharZero

end Ideal
