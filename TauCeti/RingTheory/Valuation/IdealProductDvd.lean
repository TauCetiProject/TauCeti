/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Spectrum.Prime.Basic
public import Mathlib.RingTheory.Valuation.ValuationRing
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Divisibility of ideal products in a valuation ring

Let `φ : T →+* V` map a commutative semiring `T` into a cancellative commutative semiring `V`
with total divisibility (for instance, any valuation domain), and let `x : V` be a non-unit. If
`∏ l ∈ s, q l ≤ α` and `x ^ (∑ l ∈ s, e l + 1)` divides `φ(α)`, then `x ^ e l` divides `φ(q l)`
for some `l ∈ s`. Combining this with the Noetherian prime-product containment
(`PrimeSpectrum.exists_primeSpectrum_prod_le_and_le`) yields a fixed finite multiset of primes `Z`
above `α`, depending only on `(T, α)`, such that for every homomorphism `φ : T →+* V` into any
valuation domain `V` and every non-unit `x : V`, divisibility of `φ(α)` by `x ^ (Z.card + 1)`
forces divisibility of `φ(p)` by `x` for some `p ∈ Z`.

## Main results

* `TauCeti.PreValuationRing.exists_mem_forall_pow_dvd`, `exists_mem_forall_dvd_of_prod_le`,
  `exists_forall_dvd_of_prod_le`, `exists_mem_multiset_forall_dvd`: ideal-product divisibility in
  a cancellative ring with total divisibility over `Finset`, `Fintype`, and `Multiset`.
* `TauCeti.PreValuationRing.exists_mem_map_le_span_pow`: ideal-extension formulation for
  `α.map φ ≤ Ideal.span {x ^ (∑ l ∈ s, e l + 1)}`.
* `PrimeSpectrum.exists_primeSpectrum_prod_le_and_le`: every ideal of a Noetherian commutative
  ring contains a product of finitely many primes each containing it.
* `TauCeti.PreValuationRing.exists_primeSpectrum_forall_dvd_of_isNoetherianRing`: uniform finite
  prime-divisibility bound for maps from a Noetherian ring into arbitrary valuation rings.

## Provenance

Adapted and generalized from `New.Variety.exists_factor_forall_dvd` and
`New.Variety.exists_primes_over_prod_le` in `src/Lib/PadicComparison/CrystallineFrobenius.lean` of
`grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

namespace TauCeti.PreValuationRing

section ValuationDvd

variable {T V J : Type*} [CommSemiring T] [CommSemiring V] [IsCancelMulZero V]
  [PreValuationRing V]

/-- If `φ : T →+* V` maps into a cancellative commutative semiring with total divisibility,
`x : V` is not a unit, `∏ l ∈ s, q l ≤ α`, and `x ^ (∑ l ∈ s, e l + 1)` divides `φ r` for all
`r ∈ α`, then `x ^ e l` divides `φ r` for all `r ∈ q l` for some `l ∈ s`. -/
theorem exists_mem_forall_pow_dvd (φ : T →+* V) {s : Finset J} {α : Ideal T} {q : J → Ideal T}
    (hq : ∏ l ∈ s, q l ≤ α) {x : V} (hx_nonunit : ¬IsUnit x) (e : J → ℕ)
    (hα : ∀ r ∈ α, x ^ (∑ l ∈ s, e l + 1) ∣ φ r) :
    ∃ l ∈ s, ∀ r ∈ q l, x ^ e l ∣ φ r := by
  by_contra! h_none
  have h_none' (l : s) : ∃ r ∈ q l.val, ¬x ^ e l.val ∣ φ r := h_none l.val l.property
  choose r hr_mem hr_ndvd using h_none'
  have h_prod_mem : ∏ l ∈ s.attach, r l ∈ α := by
    refine hq ?_
    rw [← Finset.prod_attach s q]
    exact Ideal.prod_mem_prod fun l _ ↦ hr_mem l
  by_cases hx_ne : x = 0
  · subst hx_ne
    have : Nontrivial V := ⟨⟨1, 0, fun h ↦ hx_nonunit (h ▸ isUnit_one)⟩⟩
    have h_ne : φ (∏ l ∈ s.attach, r l) ≠ 0 := by
      rw [map_prod]
      exact Finset.prod_ne_zero_iff.mpr fun l _ h0 ↦ hr_ndvd l (by rw [h0]; exact dvd_zero _)
    exact h_ne (by simpa using hα _ h_prod_mem)
  · have h_prod_dvd : φ (∏ l ∈ s.attach, r l) ∣ x ^ ∑ l ∈ s, e l := by
      rw [map_prod, ← Finset.sum_attach s e, ← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_dvd_prod_of_dvd _ _ fun l _ ↦
        (ValuationRing.dvd_total _ _).resolve_left (hr_ndvd l)
    have h_pow : x ^ (∑ l ∈ s, e l + 1) ∣ x ^ ∑ l ∈ s, e l :=
      (hα _ h_prod_mem).trans h_prod_dvd
    exact Nat.not_succ_le_self _ ((pow_dvd_pow_iff hx_ne hx_nonunit).mp h_pow)

/-- Unit-exponent specialization of `exists_mem_forall_pow_dvd`: if `∏ l ∈ s, q l ≤ α` and
`x ^ (s.card + 1)` divides `φ(α)`, then `x` divides `φ(q l)` for some `l ∈ s`. -/
theorem exists_mem_forall_dvd_of_prod_le (φ : T →+* V) {s : Finset J} {α : Ideal T}
    {q : J → Ideal T} (hq : ∏ l ∈ s, q l ≤ α) {x : V} (hx_nonunit : ¬IsUnit x)
    (hα : ∀ r ∈ α, x ^ (s.card + 1) ∣ φ r) :
    ∃ l ∈ s, ∀ r ∈ q l, x ∣ φ r := by
  simpa using exists_mem_forall_pow_dvd φ hq hx_nonunit (fun _ ↦ 1) (by simpa using hα)

/-- `Fintype`-indexed version of `exists_mem_forall_dvd_of_prod_le`: if `∏ l : J, q l ≤ α` and
`x ^ (Fintype.card J + 1)` divides `φ(α)`, then `x` divides `φ(q l)` for some `l : J`. -/
theorem exists_forall_dvd_of_prod_le [Fintype J] (φ : T →+* V) {α : Ideal T} {q : J → Ideal T}
    (hq : ∏ l : J, q l ≤ α) {x : V} (hx_nonunit : ¬IsUnit x)
    (hα : ∀ r ∈ α, x ^ (Fintype.card J + 1) ∣ φ r) :
    ∃ l : J, ∀ r ∈ q l, x ∣ φ r := by
  obtain ⟨l, -, hl⟩ := exists_mem_forall_dvd_of_prod_le φ hq hx_nonunit (by simpa using hα)
  exact ⟨l, hl⟩

/-- Ideal-extension form of `exists_mem_forall_pow_dvd`: if `∏ l ∈ s, q l ≤ α` and
`α.map φ ≤ Ideal.span {x ^ (∑ l ∈ s, e l + 1)}`, then `(q l).map φ ≤ Ideal.span {x ^ e l}` for
some `l ∈ s`. -/
theorem exists_mem_map_le_span_pow (φ : T →+* V) {s : Finset J} {α : Ideal T} {q : J → Ideal T}
    (hq : ∏ l ∈ s, q l ≤ α) {x : V} (hx_nonunit : ¬IsUnit x) (e : J → ℕ)
    (hα : α.map φ ≤ Ideal.span {x ^ (∑ l ∈ s, e l + 1)}) :
    ∃ l ∈ s, (q l).map φ ≤ Ideal.span {x ^ e l} := by
  simp_rw [Ideal.map_le_iff_le_comap, IsConcreteLE.le_iff, Ideal.mem_comap,
    Ideal.mem_span_singleton] at hα ⊢
  exact exists_mem_forall_pow_dvd φ hq hx_nonunit e hα

/-- `Multiset`-indexed version of `exists_mem_forall_dvd_of_prod_le`: if `Z.prod ≤ α` and
`x ^ (Z.card + 1)` divides `φ(α)`, then `x` divides `φ(q)` for some `q ∈ Z`. -/
theorem exists_mem_multiset_forall_dvd (φ : T →+* V) {Z : Multiset (Ideal T)} {α : Ideal T}
    (hZ : Z.prod ≤ α) {x : V} (hx_nonunit : ¬IsUnit x)
    (hα : ∀ r ∈ α, x ^ (Z.card + 1) ∣ φ r) :
    ∃ q ∈ Z, ∀ r ∈ q, x ∣ φ r := by
  induction Z using Quot.inductionOn with
  | h L =>
    have hL : (∏ i : Fin L.length, L[i]) ≤ α := by
      simpa [Fin.prod_univ_getElem] using hZ
    have hα' : ∀ r ∈ α, x ^ (Fintype.card (Fin L.length) + 1) ∣ φ r := by
      simpa using hα
    obtain ⟨i, hi⟩ := exists_forall_dvd_of_prod_le φ hL hx_nonunit hα'
    exact ⟨L[i], Multiset.mem_coe.mpr (List.getElem_mem i.isLt), hi⟩

end ValuationDvd

end TauCeti.PreValuationRing

namespace PrimeSpectrum

/-- In a Noetherian commutative ring, every ideal `α` contains a product of finitely many prime
ideals each containing `α`. -/
theorem exists_primeSpectrum_prod_le_and_le {T : Type*} [CommRing T] [IsNoetherianRing T]
    (α : Ideal T) :
    ∃ Z : Multiset (PrimeSpectrum T),
      (∀ p ∈ Z, α ≤ p.asIdeal) ∧ (Z.map PrimeSpectrum.asIdeal).prod ≤ α := by
  let f : T →+* T ⧸ α := Ideal.Quotient.mk α
  obtain ⟨Z₀, hZ₀⟩ := PrimeSpectrum.exists_primeSpectrum_prod_le (T ⧸ α) ⊥
  refine ⟨Z₀.map fun q ↦ ⟨q.asIdeal.comap f, inferInstance⟩, ?_, ?_⟩
  · intro p hp
    obtain ⟨q, -, rfl⟩ := Multiset.mem_map.mp hp
    exact Ideal.mk_ker.ge.trans (Ideal.ker_le_comap f)
  · refine le_trans (Ideal.le_comap_of_map_le ?_) ((Ideal.comap_mono hZ₀).trans Ideal.mk_ker.le)
    rw [Multiset.map_map]
    refine (map_multiset_prod (Ideal.mapHom f) _).trans_le ?_
    rw [Multiset.map_map]
    clear hZ₀
    induction Z₀ using Multiset.induction_on with
    | empty => simp
    | cons q s ih =>
      simpa only [Multiset.map_cons, Multiset.prod_cons, Function.comp_apply,
        Ideal.mapHom_apply] using mul_le_mul' Ideal.map_comap_le ih

end PrimeSpectrum

namespace TauCeti.PreValuationRing

/-- Uniform prime-divisibility bound for maps from a Noetherian ring into arbitrary valuation
rings: for any ideal `α` of a Noetherian commutative ring `T`, there is a finite multiset `Z` of
primes above `α` such that for every homomorphism `φ : T →+* V` into a cancellative commutative
semiring with total divisibility and every non-unit `x : V`, if `x ^ (Z.card + 1)` divides
`φ(α)`, then `x` divides `φ(p)` for some `p ∈ Z`. -/
theorem exists_primeSpectrum_forall_dvd_of_isNoetherianRing {T : Type*} [CommRing T]
    [IsNoetherianRing T] (α : Ideal T) :
    ∃ Z : Multiset (PrimeSpectrum T),
      (∀ p ∈ Z, α ≤ p.asIdeal) ∧
      ∀ {V : Type*} [CommSemiring V] [IsCancelMulZero V] [PreValuationRing V]
        (φ : T →+* V) {x : V}, ¬IsUnit x →
        (∀ r ∈ α, x ^ (Z.card + 1) ∣ φ r) →
        ∃ p ∈ Z, ∀ r ∈ p.asIdeal, x ∣ φ r := by
  obtain ⟨Z, hle, hprod⟩ := PrimeSpectrum.exists_primeSpectrum_prod_le_and_le α
  refine ⟨Z, hle, fun φ x hx_nonunit hα ↦ ?_⟩
  obtain ⟨q, hq, hdvd⟩ :=
    exists_mem_multiset_forall_dvd φ hprod hx_nonunit (by simpa using hα)
  obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp hq
  exact ⟨p, hp, hdvd⟩

end TauCeti.PreValuationRing
