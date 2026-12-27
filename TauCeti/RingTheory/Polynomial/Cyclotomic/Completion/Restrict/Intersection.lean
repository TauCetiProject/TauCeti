/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Map

import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.FiniteSubset
import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Restrict.Injective
import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Restrict.Localization

/-!
# The full cyclotomic completion as an intersection of divisor completions

The positive integers are the directed union of the divisor sets of the positive integers `N`, so
Habiro's completion `R[q]^{ℕ_{>0}}` at all positive orders maps to each completion `R[q]^{D(N)}` at
the divisors of `N`. Fix a finite set `T` of positive orders. Inside `R[q]^T`, the image of
`R[q]^{ℕ_{>0}}` is the intersection of the images of the `R[q]^{D(N)}` for the `N` divisible by all
orders of `T` (`TauCeti.CycloCompletion.range_restrict_pos_eq_iInf`). It is only assumed that each
prime is invertible in `R` or that `R` is separated for it; this covers `ℤ`, the localizations
`ℤ[1/Δ]` and `ℚ`.

If `R` is separated at every prime, the restrictions `R[q]^{D(N)} → R[q]^T` are injective for
nonempty `T`, and the theorem is the gluing of compatible elements along a directed union of sets
of orders (`TauCeti.CycloCompletion.existsUnique_restrict_eq_of_directed`), stated for images as
`TauCeti.CycloCompletion.range_eq_iInf_range_of_directed`. In general these restrictions are not
injective. The proof then replaces the positive integers by the set `C` of the orders that have, at
the primes invertible in `R`, the same factorization as some order of `T`:

* the cyclotomic polynomials of the orders in `C` are coprime to those of the other orders, so
  `R[q]^{ℕ_{>0}} → R[q]^C` is surjective and both rings have the same image in `R[q]^T`;
* an order `n ∈ C` is joined to some `t ∈ T` through `gcd t n` by adjacent orders of `C` dividing
  `t` or `n`, so the restriction `R[q]^{C ∩ D(N)} → R[q]^T` is injective.

The finiteness of `T` cannot be dropped: no divisor set contains an infinite `T`, so the
intersection is then all of `R[q]^T`, but the restriction from all positive orders need not be
surjective.

## Main results

* `TauCeti.CycloCompletion.range_eq_iInf_range_of_directed`: the image of `R[q]^S` in an algebra in
  which the completions at the members of a directed cover of `S` embed is the intersection of their
  images.
* `TauCeti.CycloCompletion.range_restrict_pos_eq_iInf`: the image of the full completion in the
  completion at a finite set of positive orders is the intersection of the images of the divisor
  completions.

## References

* K. Habiro, *Cyclotomic completions of polynomial rings*, Publ. Res. Inst. Math. Sci. **40**
  (2004), 1127–1146, §3.2, Theorem 4.1 and Corollary 4.1, pp. 1135–1136, for the restriction maps
  and their injectivity.
-/

public section

open Polynomial Relation

namespace TauCeti

namespace CycloCompletion

variable {R : Type*} [CommRing R]

/-! ### Images along a directed union -/

section Directed

variable {S : Set ℕ} {ι : Type*} {U : ι → Set ℕ}

/-- **The image of a completion at a directed union.** Let `S` be the union of a directed family of
sets of orders `U i`, and let the completions `R[q]^{U i}` embed in an algebra `A` compatibly with
restriction. Then the image in `A` of `R[q]^S` is the intersection of the images of the
`R[q]^{U i}`. -/
theorem range_eq_iInf_range_of_directed {A : Type*} [Semiring A] [Algebra R A]
    (hU : Directed (· ⊆ ·) U) (hUS : ∀ i, U i ⊆ S) (hSU : S ⊆ ⋃ i, U i)
    (φ : CycloCompletion R S →ₐ[R] A) (ψ : ∀ i, CycloCompletion R (U i) →ₐ[R] A)
    (hψ : ∀ i, Function.Injective (ψ i)) (hφ : ∀ i x, ψ i (restrict R (hUS i) x) = φ x)
    (hcomp : ∀ i j (h : U i ⊆ U j) x, ψ i (restrict R h x) = ψ j x) :
    φ.range = ⨅ i, (ψ i).range := by
  refine le_antisymm (le_iInf fun i ↦ ?_) fun a ha ↦ ?_
  · rintro _ ⟨x, rfl⟩
    exact ⟨restrict R (hUS i) x, hφ i x⟩
  choose x hx using fun i ↦ Algebra.mem_iInf.1 ha i
  obtain ⟨y, hy, -⟩ := existsUnique_restrict_eq_of_directed hU hUS hSU x fun i j h ↦
    hψ i ((hcomp i j h _).trans ((hx j).trans (hx i).symm))
  obtain _ | ⟨⟨i⟩⟩ := isEmpty_or_nonempty ι
  · -- The empty union: the completion is the zero ring, and so is `A`.
    have := subsingleton_of_subset_zero (R := R) (S := S) (hSU.trans (by simp))
    have := φ.toRingHom.codomain_trivial
    exact ⟨0, Subsingleton.elim _ _⟩
  · exact ⟨y, by rw [← hx i, ← hy i]; exact (hφ i y).symm⟩

end Directed

/-! ### The divisor completions -/

/-- The positive orders that have, at every prime invertible in `R`, the same factorization as some
order of `T`. -/
private def unitClosure (R : Type*) [CommRing R] (T : Set ℕ) : Set ℕ :=
  {n | 0 < n ∧ ∃ t ∈ T, ∀ p : ℕ, p.Prime → IsUnit (p : R) → n.factorization p = t.factorization p}

variable {T : Set ℕ}

private theorem subset_unitClosure (hT : T ⊆ {n | 0 < n}) : T ⊆ unitClosure R T :=
  fun t ht ↦ ⟨hT ht, t, ht, fun _ _ _ ↦ rfl⟩

private theorem unitClosure_subset : unitClosure R T ⊆ {n | 0 < n} :=
  fun _ hn ↦ hn.1

private theorem restrict_unitClosure_surjective :
    Function.Surjective (restrict R (unitClosure_subset (R := R) (T := T))) := by
  refine restrict_surjective _ ?_
  rintro m ⟨-, t, ht, hmt⟩ n ⟨hn, hnT⟩
  obtain ⟨p, hp, hpR, hne⟩ : ∃ p : ℕ, p.Prime ∧ IsUnit (p : R) ∧
      n.factorization p ≠ t.factorization p := by
    by_contra! h
    exact hnT ⟨hn, t, ht, h⟩
  exact isCoprime_cyclotomic_of_factorization_ne hpR (hmt p hp hpR ▸ hne.symm)

/-- If `a ∣ b` have the same factorization at the primes invertible in `R`, then so has every order
between them, and these orders are connected. -/
private theorem factorization_eq_and_isCycloAdjConnected
    (hR : ∀ p : ℕ, p.Prime → IsUnit (p : R) ∨ IsHausdorff (Ideal.span {(p : R)}) R) {a b : ℕ}
    (hab : a ∣ b) (hb : b ≠ 0)
    (h : ∀ p : ℕ, p.Prime → IsUnit (p : R) → a.factorization p = b.factorization p) :
    (∀ x, a ∣ x → x ∣ b → ∀ p : ℕ, p.Prime → IsUnit (p : R) →
      x.factorization p = b.factorization p) ∧ IsCycloAdjConnected R {x | a ∣ x ∧ x ∣ b} := by
  have ha : a ≠ 0 := ne_zero_of_dvd_ne_zero hb hab
  refine ⟨fun x hax hxb p hp hpR ↦ ?_,
    (isCycloAdjConnected_setOf_dvd_dvd_iff (R := R) hab hb).2 fun p hp ↦ ?_⟩
  · have hx : x ≠ 0 := ne_zero_of_dvd_ne_zero hb hxb
    exact le_antisymm ((Nat.factorization_le_iff_dvd hx hb).2 hxb p)
      (h p hp hpR ▸ (Nat.factorization_le_iff_dvd ha hx).2 hax p)
  · -- An invertible prime does not divide `b / a`.
    have hpp := Nat.prime_of_mem_primeFactors hp
    refine (hR p hpp).resolve_left fun hpR ↦ ?_
    have hpos := hpp.factorization_pos_of_dvd (Nat.mem_primeFactors.1 hp).2.2
      (Nat.dvd_of_mem_primeFactors hp)
    rw [Nat.factorization_div hab, Finsupp.tsub_apply, h p hpp hpR, Nat.sub_self] at hpos
    exact hpos.false

/-- Restriction to `T` from the orders of `unitClosure R T` dividing `N` is injective: such an order
`n` is joined to an order `t ∈ T` through `gcd t n`. -/
private theorem restrict_unitClosure_inter_divisors_injective
    (hR : ∀ p : ℕ, p.Prime → IsUnit (p : R) ∨ IsHausdorff (Ideal.span {(p : R)}) R) {N : ℕ}
    (hTN : T ⊆ unitClosure R T ∩ N.divisors) :
    Function.Injective (restrict R hTN) := by
  refine restrict_injective_of_chain hTN ?_
  rintro n ⟨⟨hn, t, ht, hnt⟩, hnN⟩
  obtain ⟨⟨ht0, -⟩, htN⟩ := hTN ht
  have hg (p : ℕ) (hp : p.Prime) (hpR : IsUnit (p : R)) :
      (t.gcd n).factorization p = t.factorization p := by
    rw [Nat.factorization_gcd ht0.ne' hn.ne', Finsupp.inf_apply, hnt p hp hpR, inf_idem]
  -- Chains between orders `x`, `y` with `gcd t n ∣ x, y ∣ b`, used for `b = t` and for `b = n`.
  have key {b : ℕ} (hgb : t.gcd n ∣ b) (hbN : b ∈ N.divisors)
      (hbt : ∀ p : ℕ, p.Prime → IsUnit (p : R) → b.factorization p = t.factorization p)
      {x y : ℕ} (hx : t.gcd n ∣ x ∧ x ∣ b) (hy : t.gcd n ∣ y ∧ y ∣ b) :
      ReflTransGen (fun a c ↦ a ∈ unitClosure R T ∩ N.divisors ∧
        c ∈ unitClosure R T ∩ N.divisors ∧ CycloAdjacent R a c) x y := by
    obtain ⟨hbN, hN⟩ := Nat.mem_divisors.1 hbN
    have hb := ne_zero_of_dvd_ne_zero hN hbN
    obtain ⟨hfac, hc⟩ := factorization_eq_and_isCycloAdjConnected hR hgb hb
      fun p hp hpR ↦ (hg p hp hpR).trans (hbt p hp hpR).symm
    have hsub {z : ℕ} (hz : t.gcd n ∣ z ∧ z ∣ b) : z ∈ unitClosure R T ∩ N.divisors :=
      ⟨⟨Nat.pos_of_dvd_of_pos hz.2 (Nat.pos_of_ne_zero hb), t, ht, fun p hp hpR ↦
        (hfac z hz.1 hz.2 p hp hpR).trans (hbt p hp hpR)⟩,
        Nat.mem_divisors.2 ⟨hz.2.trans hbN, hN⟩⟩
    exact ReflTransGen.mono (fun _ _ h ↦ ⟨hsub h.1, hsub h.2.1, h.2.2⟩) _ _ (hc.reflTransGen hx hy)
  have hgt := Nat.gcd_dvd_left t n
  have hgn := Nat.gcd_dvd_right t n
  exact ⟨t, ht, (key hgt htN (fun _ _ _ ↦ rfl) ⟨hgt, dvd_rfl⟩ ⟨dvd_rfl, hgt⟩).trans
    (key hgn hnN hnt ⟨dvd_rfl, hgn⟩ ⟨hgn, dvd_rfl⟩)⟩

/-- **The full completion is the intersection of the divisor completions.** Let every prime be
invertible in `R` or `R` be separated for it, and let `T` be a finite set of positive orders. Then
the image in `R[q]^T` of the completion at all positive orders is the intersection of the images of
the completions at the divisors of `N`, over the `N` whose divisors contain `T`. -/
theorem range_restrict_pos_eq_iInf
    (hR : ∀ p : ℕ, p.Prime → IsUnit (p : R) ∨ IsHausdorff (Ideal.span {(p : R)}) R)
    (hT : T.Finite) (hTpos : T ⊆ {n | 0 < n}) :
    (restrict R hTpos).range =
      ⨅ N : {N : ℕ // T ⊆ (N.divisors : Set ℕ)}, (restrict R N.property).range := by
  let U (N : {N : ℕ // T ⊆ (N.divisors : Set ℕ)}) : Set ℕ := unitClosure R T ∩ N.val.divisors
  have hTC := subset_unitClosure (R := R) hTpos
  have hTU N : T ⊆ U N := Set.subset_inter hTC N.property
  -- Every positive order divides some `N` whose divisors contain `T`.
  have hcover {n : ℕ} (hn : n ≠ 0) :
      ∃ N : {N : ℕ // T ⊆ (N.divisors : Set ℕ)}, n ∣ N ∧ N.val ≠ 0 := by
    have hprod : ∏ t ∈ hT.toFinset, t ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun s hs ↦ (hTpos (hT.mem_toFinset.1 hs)).ne'
    exact ⟨⟨n * ∏ t ∈ hT.toFinset, t, fun t ht ↦ Nat.mem_divisors.2
      ⟨(Finset.dvd_prod_of_mem _ (hT.mem_toFinset.2 ht)).mul_left n, mul_ne_zero hn hprod⟩⟩,
      dvd_mul_right _ _, mul_ne_zero hn hprod⟩
  have hdir : Directed (· ⊆ ·) U := fun M N ↦ by
    by_cases h : M.val * N.val = 0
    · -- One of the divisor sets is empty, hence so is its part in `U`.
      rcases mul_eq_zero.1 h with h | h
      · exact ⟨N, by simp [U, h], subset_rfl⟩
      · exact ⟨M, subset_rfl, by simp [U, h]⟩
    · have hM := Nat.divisors_subset_of_dvd h (dvd_mul_right M.val N.val)
      have hN := Nat.divisors_subset_of_dvd h (dvd_mul_left N.val M.val)
      exact ⟨⟨M.val * N.val, M.property.trans (Finset.coe_subset.2 hM)⟩,
        Set.inter_subset_inter_right _ (Finset.coe_subset.2 hM),
        Set.inter_subset_inter_right _ (Finset.coe_subset.2 hN)⟩
  have hsurj : (restrict R hTpos).range = (restrict R hTC).range := by
    rw [← restrict_comp hTC unitClosure_subset, AlgHom.range_comp,
      (AlgHom.range_eq_top _).2 restrict_unitClosure_surjective, Algebra.map_top]
  have hglue : (restrict R hTC).range = ⨅ N, (restrict R (hTU N)).range := by
    refine range_eq_iInf_range_of_directed hdir (fun N ↦ Set.inter_subset_left) (fun n hn ↦ ?_) _ _
      (fun N ↦ restrict_unitClosure_inter_divisors_injective hR (hTU N))
      (fun N x ↦ restrict_restrict _ _ x) (fun M N h x ↦ restrict_restrict _ _ x)
    obtain ⟨N, hnN, hN⟩ := hcover (unitClosure_subset hn).ne'
    exact Set.mem_iUnion.2 ⟨N, hn, Nat.mem_divisors.2 ⟨hnN, hN⟩⟩
  refine le_antisymm (le_iInf fun N ↦ ?_) ?_
  · rw [← restrict_comp N.property (Nat.coe_divisors_subset_setOf_pos N)]
    exact AlgHom.range_comp_le_range _ _
  · rw [hsurj, hglue]
    refine iInf_mono fun N ↦ ?_
    rw [← restrict_comp (hTU N) Set.inter_subset_right]
    exact AlgHom.range_comp_le_range _ _

end CycloCompletion

end TauCeti
