/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Cyclotomic.Adjacency
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Basic
import TauCeti.RingTheory.AdicCompletion.Noetherian
import TauCeti.RingTheory.AdicCompletion.Pi
import TauCeti.RingTheory.Algebraic.IntegerDivisors
import TauCeti.RingTheory.Localization.Away.Units
import TauCeti.RingTheory.Polynomial.Cyclotomic.Basic
import TauCeti.RingTheory.Polynomial.Cyclotomic.Comaximal
import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Restrict.Injective

/-!
# Evaluation uniqueness for cyclotomic completions

Let `R` be a domain algebraic over `ℤ`: for instance a subring of an algebraic closure of `ℚ`, or
any domain of positive characteristic. Let `S` be a set of orders connected over `R`
(`TauCeti.IsCycloAdjConnected`). Habiro's evaluation uniqueness theorem says that an element of the
cyclotomic completion `R[q]^S` is determined by its universal values at a set of orders `T ⊆ S`
(`TauCeti.CycloCompletion.universalValues`), its residues modulo the `Φ_m`, `m ∈ T`, as soon as
some `n ∈ S` is adjacent to infinitely many orders of `T`
(`TauCeti.CycloCompletion.universalValues_injective`). Over a nonzero ring, finitely many
orders never suffice when `S` contains a positive order
(`TauCeti.CycloCompletion.universalValues_not_injective_of_finite`).

By the restriction theorem (`TauCeti.CycloCompletion.restrict_injective_of_isCycloAdjConnected`)
it suffices that every power of `Φ_n` divides an element `x` all of whose universal values at `T`
vanish. In characteristic `p` the other primes are units, so an order adjacent to `n` is some
`n p ^ a` or divides `n` (`TauCeti.cycloAdjacent_iff_of_charP`), and `Φ_n ^ (p ^ e)` divides
`Φ_{n p ^ (e + 1)}` (`Polynomial.cyclotomic_pow_dvd_cyclotomic_mul_prime_pow`). So every power of
`Φ_n` divides `Φ_m` for some `m ∈ T` (`TauCeti.exists_cyclotomic_pow_dvd_cyclotomic_of_charP`).

In characteristic zero, suppose `Φ_n ^ k` divides `x`. The orders `m` of `T` adjacent to `n` that
do not divide `n` are the `n p ^ a` with `a > 0` and `R` separated at the prime `p`, their
adjacency index, and modulo `Φ_n` the polynomial `Φ_m` is a multiple of `p`
(`TauCeti.natCast_cycloAdjIndex_dvd_mk_cyclotomic`). For finitely many such orders, a representative
`g` of `x` is divisible by `Φ_n ^ k` and by each `Φ_m`. These polynomials are pairwise coprime
over the fraction field, so `g = Φ_n ^ k ∏ Φ_m h`, and modulo `Φ_n ^ (k + 1)` the residue of `x`
is divisible by the product of the primes `p` (`TauCeti.natCast_prod_dvd_mk_of_cyclotomic_dvd`).
The residue lies in a free `R`-module, so its coordinates are divisible by arbitrarily long such
products, and over a domain algebraic over `ℤ` they vanish
(`Set.Infinite.eq_zero_of_forall_prod_dvd_of_isAlgebraic`). So `Φ_n ^ (k + 1)` divides `x`.

The three facts about cyclotomic polynomials cited above are in
`TauCeti.RingTheory.Polynomial.Cyclotomic.Comaximal`.

Connectivity of `S` can be replaced by adjacency of every order. Suppose every nonzero order
`n ∈ S` is adjacent to infinitely many orders of `T`. The argument above shows that every power of
every such `Φ_n` divides an element `x` whose universal values at `T` vanish. Let `F` be the
product of the `Φ_n ^ N` over the orders `n ∈ S` with `1 ≤ n ≤ N`, at most `N` factors. A
representative `g` of `x` modulo `F ^ (N + 1)` is divisible by the `(N + 1)`-st power of each
factor, so `F ^ (N + 1)` divides `g ^ (N + 1)`. Over the fraction field, where polynomials factor
uniquely, `F` divides `g`, and as `F` is monic it divides `g` over `R`. So `x` vanishes modulo
every `F`, and `x = 0` (`TauCeti.CycloCompletion.universalValues_injective_of_forall_infinite`).

The vanishing step in characteristic zero needs only that an element of `R` divisible by
arbitrarily long products of the adjacency indices is zero. If `R` is separated at a single prime
`p`, every positive order `n` is adjacent to the orders `n p ^ (a + 1)`, all of adjacency index
`p`, and separation at `p` gives this. So over every domain separated at some prime, for instance
`ℤ[X]`, which is not algebraic over `ℤ`, the universal values at all positive orders determine the
elements of `R[q]^{n > 0}` (`TauCeti.CycloCompletion.universalValues_pos_injective`). This holds
over `ℤ[1/Δ]`, although its positive orders are not connected when `Δ > 1`
(`TauCeti.CycloCompletion.universalValues_pos_injective_of_isLocalizationAway`).

## Main results

* `TauCeti.CycloCompletion.universalValues_injective`: **Habiro's evaluation uniqueness
  theorem**.
* `TauCeti.CycloCompletion.universalValues_injective_of_forall_infinite`: over a domain algebraic
  over `ℤ`, the universal values at `T` determine the elements of `R[q]^S` when every nonzero order
  of `S` is adjacent to infinitely many orders of `T`, whether or not `S` is connected.
* `TauCeti.CycloCompletion.universalValues_pos_injective`: over a domain separated at some prime,
  the universal values at all positive orders determine the elements of `R[q]^{n > 0}`.
* `TauCeti.CycloCompletion.universalValues_pos_injective_of_isLocalizationAway`: the same over
  every localization of `ℤ` away from `Δ`, such as `ℤ[1/Δ]`.

## References

* K. Habiro, *Cyclotomic completions of polynomial rings*, Publ. Res. Inst. Math. Sci. **40**
  (2004), 1127–1146, Theorem 6.1 and its proof, pp. 1139–1140.
-/

public section

open Polynomial

namespace TauCeti

variable {R : Type*} [CommRing R]

namespace CycloCompletion

open PolyFamilyLimit

variable {S T : Set ℕ}

/-- In characteristic zero, let `x ∈ R[q]^S` be divisible by `Φ_n ^ k`, with vanishing universal
values at `T`, and let `t` be a finite set of orders of `T` not dividing `n`. Modulo
`Φ_n ^ (k + 1)`, the residue of `x` is divisible by `∏_{m ∈ t} cycloAdjIndex n m`. -/
private theorem exists_proj_eq_prod_cycloAdjIndex_nsmul [IsDomain R] [CharZero R] (hTS : T ⊆ S)
    {n : ℕ} (hn : n ∈ S) {x : CycloCompletion R S} (hx : universalValues R hTS x = 0) {k : ℕ}
    (hk : fromPoly R S (cyclotomic n R ^ k) ∣ x) {t : Finset ℕ} (ht : ∀ m ∈ t, m ∈ T ∧ ¬m ∣ n) :
    ∃ w, proj (⟨_, cyclotomic_pow_mem_cycloIndex hn (k + 1)⟩ : cycloIndex R S) x =
      (∏ m ∈ t, cycloAdjIndex n m) • w := by
  -- A representative `g` of `x` modulo `Φ_n ^ (k + 1) ∏_{m ∈ t} Φ_m` is divisible by `Φ_n ^ k`
  -- and by each `Φ_m`.
  have hg : cyclotomic n R ^ (k + 1) * ∏ m ∈ t, cyclotomic m R ∈ cycloIndex R S :=
    mul_mem (cyclotomic_pow_mem_cycloIndex hn (k + 1))
      (prod_mem fun m hm ↦ cyclotomic_mem_cycloIndex (hTS (ht m hm).1))
  obtain ⟨g, hgx⟩ := AdjoinRoot.mk_surjective (proj ⟨_, hg⟩ x)
  have hrep {f : cycloIndex R S} (h : (f : R[X]) ∣ _) :=
    proj_eq_mk_of_dvd (f := f) (g := ⟨_, hg⟩) h hgx.symm
  have hgk : cyclotomic n R ^ k ∣ g := by
    rw [← AdjoinRoot.mk_eq_zero, ← hrep (f := ⟨_, cyclotomic_pow_mem_cycloIndex hn k⟩)
      (dvd_mul_of_dvd_left (pow_dvd_pow _ k.le_succ) _)]
    exact (proj_eq_zero_iff_dvd _ x).2 hk
  have hgt (m : ℕ) (hm : m ∈ t) : cyclotomic m R ∣ g := by
    rw [← AdjoinRoot.mk_eq_zero,
      ← hrep (f := ⟨_, cyclotomic_mem_cycloIndex (hTS (ht m hm).1)⟩)
        (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hm) _)]
    simpa using congrFun hx ⟨m, (ht m hm).1⟩
  obtain ⟨w, hw⟩ := natCast_prod_dvd_mk_of_cyclotomic_dvd (fun h ↦ (ht n h).2 dvd_rfl)
    (fun m hm ↦ natCast_cycloAdjIndex_dvd_mk_cyclotomic (ht m hm).2) hgk hgt
  exact ⟨w, by rw [hrep (dvd_mul_right _ _), hw, nsmul_eq_mul]⟩

/-- Let `R` be a domain, and `n ∈ S` an order adjacent to infinitely many orders of `T`. Suppose
that an element of `R` divisible by `∏_{m ∈ t} cycloAdjIndex n m` for every finite set `t` of these
orders not dividing `n` vanishes. Then every power of `Φ_n` divides an element of `R[q]^S` whose
universal values at `T` vanish. -/
private theorem cyclotomic_pow_dvd_of_universalValues_eq_zero_of_forall_prod_dvd [IsDomain R]
    (hTS : T ⊆ S) {n : ℕ} (hn : n ∈ S) (hadj : {m | m ∈ T ∧ CycloAdjacent R n m}.Infinite)
    (hvan : ∀ a : R, (∀ t : Finset ℕ, ↑t ⊆ {m | m ∈ T ∧ CycloAdjacent R n m} \ n.divisors →
      ((∏ m ∈ t, cycloAdjIndex n m : ℕ) : R) ∣ a) → a = 0)
    {x : CycloCompletion R S} (hx : universalValues R hTS x = 0) (k : ℕ) :
    fromPoly R S (cyclotomic n R ^ k) ∣ x := by
  obtain ⟨p, _⟩ := CharP.exists R
  rcases CharP.char_is_prime_or_zero R p with hp | rfl
  · -- In characteristic `p`, every power of `Φ_n` divides some `Φ_m` with `m ∈ T`.
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨m, hm, h⟩ := exists_cyclotomic_pow_dvd_cyclotomic_of_charP hadj k
    exact (map_dvd (fromPoly R S) h).trans
      ((proj_eq_zero_iff_dvd _ x).1 (by simpa using congrFun hx ⟨m, hm⟩))
  have : CharZero R := CharP.charP_to_charZero R
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  -- In characteristic zero, by induction on `k`: if `Φ_n ^ k ∣ x`, the coordinates of the residue
  -- of `x` modulo `Φ_n ^ (k + 1)` in the power basis are divisible by the products of the
  -- adjacency indices, so they vanish.
  induction k with
  | zero => simp
  | succ k hk =>
  refine (proj_eq_zero_iff_dvd ⟨_, cyclotomic_pow_mem_cycloIndex hn (k + 1)⟩ x).1 ?_
  let b := (AdjoinRoot.powerBasis' ((cyclotomic.monic n R).pow (k + 1))).basis
  refine b.repr.injective (Finsupp.ext fun j ↦ ?_)
  rw [map_zero, Finsupp.zero_apply]
  refine hvan _ fun t ht ↦ ?_
  obtain ⟨w, hw⟩ := exists_proj_eq_prod_cycloAdjIndex_nsmul hTS hn hx hk fun m hm ↦
    ⟨(ht hm).1.1, fun h ↦ (ht hm).2 (Nat.mem_divisors.2 ⟨h, hn0⟩)⟩
  exact ⟨b.repr w j, by rw [hw, map_nsmul, Finsupp.smul_apply, nsmul_eq_mul]⟩

/-- Over a domain algebraic over `ℤ`, every power of `Φ_n` divides an element of `R[q]^S` whose
universal values at `T` vanish, once `n ∈ S` is adjacent to infinitely many orders of `T`. -/
private theorem cyclotomic_pow_dvd_of_universalValues_eq_zero [IsDomain R]
    [Algebra.IsAlgebraic ℤ R] (hTS : T ⊆ S) {n : ℕ} (hn : n ∈ S)
    (hadj : {m | m ∈ T ∧ CycloAdjacent R n m}.Infinite) {x : CycloCompletion R S}
    (hx : universalValues R hTS x = 0) (k : ℕ) : fromPoly R S (cyclotomic n R ^ k) ∣ x :=
  -- Over a domain algebraic over `ℤ`, an element divisible by arbitrarily long products of the
  -- adjacency indices vanishes.
  cyclotomic_pow_dvd_of_universalValues_eq_zero_of_forall_prod_dvd hTS hn hadj
    (fun _ ↦ (hadj.sdiff (Finset.finite_toSet _)).eq_zero_of_forall_prod_dvd_of_isAlgebraic
      (P := cycloAdjIndex n) fun _ hm ↦ cycloAdjacent_iff_isHausdorff.1 hm.1.2) hx k

/-- Over a domain, an element of `R[q]^S` divisible by every power of every `Φ_n`, `n ∈ S` nonzero,
vanishes. -/
private theorem eq_zero_of_forall_cyclotomic_pow_dvd [IsDomain R] {x : CycloCompletion R S}
    (hx : ∀ n ∈ S, n ≠ 0 → ∀ k, fromPoly R S (cyclotomic n R ^ k) ∣ x) : x = 0 := by
  classical
  refine ext_of_cycloChain fun N ↦ ?_
  -- `F = cycloChain R S N` is the product of the `Φ_n ^ N` over the orders `n ∈ S` with
  -- `1 ≤ n ≤ N`. A representative `g` of `x` modulo `F ^ (N + 1)` is divisible by each
  -- `(Φ_n ^ N) ^ (N + 1)`, so `F ^ (N + 1) ∣ g ^ (N + 1)`, and `F ∣ g` over the fraction field.
  set F := cycloChainIndex R S N with hF
  obtain ⟨g, hg⟩ := AdjoinRoot.mk_surjective (proj (F ^ (N + 1)) x)
  have hrep {f : cycloIndex R S} (h : (f : R[X]) ∣ (F : R[X]) ^ (N + 1)) :=
    proj_eq_mk_of_dvd (f := f) (g := F ^ (N + 1)) (by simpa using h) hg.symm
  rw [map_zero, hrep (dvd_pow_self _ N.succ_ne_zero), AdjoinRoot.mk_eq_zero]
  have hdvd : (F : R[X]) ^ (N + 1) ∣ g ^ (N + 1) := by
    rw [coe_cycloChainIndex, cycloChain_def, ← Finset.prod_pow]
    refine (Finset.prod_dvd_prod_of_dvd _ (fun _ ↦ g) fun n hn ↦ ?_).trans ?_
    · obtain ⟨hnN, hnS⟩ := Finset.mem_filter.1 hn
      have h : cyclotomic n R ^ (N * (N + 1)) ∣ (F : R[X]) ^ (N + 1) := by
        rw [pow_mul, hF, coe_cycloChainIndex]
        exact pow_dvd_pow_of_dvd (cyclotomic_pow_dvd_cycloChain hnS (Finset.mem_Icc.1 hnN).1
          (Finset.mem_Icc.1 hnN).2 le_rfl) _
      rw [← pow_mul, ← AdjoinRoot.mk_eq_zero,
        ← hrep (f := ⟨_, cyclotomic_pow_mem_cycloIndex hnS _⟩) h]
      exact (proj_eq_zero_iff_dvd _ x).2
        (hx n hnS (Nat.one_le_iff_ne_zero.1 (Finset.mem_Icc.1 hnN).1) _)
    · rw [Finset.prod_const]
      exact pow_dvd_pow g ((Finset.card_filter_le _ _).trans (by simp))
  let φ := algebraMap R (FractionRing R)
  rw [← map_dvd_map φ (IsFractionRing.injective R _) (cycloIndex.monic F)]
  refine (IsIntegrallyClosed.pow_dvd_pow_iff N.succ_ne_zero).1 ?_
  simpa only [Polynomial.map_pow] using Polynomial.map_dvd φ hdvd

/-- **Habiro's evaluation uniqueness theorem.** Over a domain `R` algebraic over `ℤ`, for instance
a subring of an algebraic closure of `ℚ` or a domain of positive characteristic, let `S` be
connected over `R` and `T ⊆ S`. If some `n ∈ S` is adjacent to infinitely many orders of `T`, an
element of `R[q]^S` is determined by its universal values at `T`, its residues modulo the `Φ_m`,
`m ∈ T`. -/
theorem universalValues_injective [IsDomain R] [Algebra.IsAlgebraic ℤ R]
    (hS : IsCycloAdjConnected R S) (hTS : T ⊆ S) {n : ℕ} (hn : n ∈ S)
    (hadj : {m | m ∈ T ∧ CycloAdjacent R n m}.Infinite) :
    Function.Injective (universalValues R hTS) := by
  refine (injective_iff_map_eq_zero (universalValues R hTS)).2 fun x hx ↦ ?_
  -- Every power of `Φ_n` divides `x`, so its restriction to `{n}` vanishes, and restriction from
  -- `S` to `{n}` is injective.
  refine restrict_injective_of_isCycloAdjConnected hS (Set.singleton_nonempty n)
    (Set.singleton_subset_iff.2 hn) ((ext_of_cycloChain fun N ↦ ?_).trans (map_zero _).symm)
  rw [map_zero, proj_restrict]
  refine (proj_eq_zero_iff_dvd _ x).2 ((map_dvd (fromPoly R S) ?_).trans
    (cyclotomic_pow_dvd_of_universalValues_eq_zero hTS hn hadj hx N))
  classical
  rw [Submonoid.coe_inclusion, coe_cycloChainIndex, cycloChain_def]
  calc _ ∣ ∏ m ∈ {n}, cyclotomic m R ^ N :=
        Finset.prod_dvd_prod_of_subset _ _ _ fun m hm ↦ by simpa using (Finset.mem_filter.1 hm).2
    _ = cyclotomic n R ^ N := Finset.prod_singleton _ _

/-! ### Evaluation uniqueness without connectivity -/

/-- **Evaluation uniqueness without connectivity.** Over a domain `R` algebraic over `ℤ`, let
`T ⊆ S` be sets of orders such that every nonzero order of `S` is adjacent to infinitely many
orders of `T`. Then an element of `R[q]^S` is determined by its universal values at `T`, even if
`S` is not connected. -/
theorem universalValues_injective_of_forall_infinite [IsDomain R] [Algebra.IsAlgebraic ℤ R]
    (hTS : T ⊆ S) (hadj : ∀ n ∈ S, n ≠ 0 → {m | m ∈ T ∧ CycloAdjacent R n m}.Infinite) :
    Function.Injective (universalValues R hTS) :=
  (injective_iff_map_eq_zero _).2 fun _ hx ↦ eq_zero_of_forall_cyclotomic_pow_dvd fun n hn hn0 ↦
    cyclotomic_pow_dvd_of_universalValues_eq_zero hTS hn (hadj n hn hn0) hx

/-- **All universal values.** Over a domain `R` separated at some prime `p`, for instance `ℤ`,
`ℤ[X]`, `ℤ[1/Δ]` for `p ∤ Δ`, or `ℤ` localized at `(p)`, an element of `R[q]^{n > 0}` is
determined by its universal values at all positive orders. -/
theorem universalValues_pos_injective [IsDomain R] {p : ℕ} (hp : p.Prime)
    (hR : IsHausdorff (Ideal.span {(p : R)}) R) :
    Function.Injective (universalValues R (S := {n | 0 < n}) subset_rfl) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦
    eq_zero_of_forall_cyclotomic_pow_dvd fun n hn hn0 ↦ ?_
  -- Each positive order `n` is adjacent to the orders `n p ^ (a + 1)`, with adjacency index `p`.
  have hinj : Function.Injective fun a : ℕ ↦ n * p ^ (a + 1) := fun _ _ h ↦
    Nat.succ_injective (Nat.pow_right_injective hp.two_le (Nat.eq_of_mul_eq_mul_left hn h))
  have hmem (a : ℕ) : n * p ^ (a + 1) ∈ {m | m ∈ {m | 0 < m} ∧ CycloAdjacent R n m} \ n.divisors :=
    ⟨⟨Nat.mul_pos hn (pow_pos hp.pos _),
      (cycloAdjacent_self_mul_prime_pow_iff hn0 hp a.succ_ne_zero).2 hR⟩,
      fun h ↦ (lt_mul_of_one_lt_right hn (Nat.one_lt_pow a.succ_ne_zero hp.one_lt)).not_ge
        (Nat.divisor_le h)⟩
  refine cyclotomic_pow_dvd_of_universalValues_eq_zero_of_forall_prod_dvd subset_rfl hn
    ((Set.infinite_of_injective_forall_mem hinj hmem).mono Set.sdiff_subset) (fun a ha ↦ ?_) hx
  -- An element divisible by `∏_{m ∈ t} p = p ^ r` for every `r` vanishes.
  have := hR
  refine IsHausdorff.eq_zero_of_forall_pow_dvd (p : R) fun r ↦ ?_
  have h := ha ((Finset.range r).image fun a ↦ n * p ^ (a + 1)) fun _ hm ↦ by
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hm
    exact hmem a
  rwa [Finset.prod_image fun a _ b _ h ↦ hinj h, Finset.prod_congr rfl fun a _ ↦
    cycloAdjIndex_self_mul_prime_pow hn0 hp a.succ_ne_zero, Finset.prod_const, Finset.card_range,
    Nat.cast_pow] at h

/-- **All universal values over `ℤ[1/Δ]`.** Over a localization `R` of `ℤ` away from `Δ`, such as
`Localization.Away (Δ : ℤ)`, an element of `R[q]^{n > 0}` is determined by its universal values at
all positive orders. -/
theorem universalValues_pos_injective_of_isLocalizationAway [Algebra ℤ R] (Δ : ℕ)
    [IsLocalization.Away (Δ : ℤ) R] :
    Function.Injective (universalValues R (S := {n | 0 < n}) subset_rfl) := by
  rcases eq_or_ne Δ 0 with rfl | hΔ
  · -- Away from `0`, `R` is the zero ring.
    have : Subsingleton R := IsLocalization.subsingleton (Submonoid.mem_powers (0 : ℤ))
    exact Function.injective_of_subsingleton _
  have hΔ' : (Δ : ℤ) ≠ 0 := by exact_mod_cast hΔ
  have := IsLocalization.Away.isDomain R hΔ'
  have := IsLocalization.isNoetherianRing (Submonoid.powers (Δ : ℤ)) R inferInstance
  -- A prime `p > Δ` does not divide `Δ`, so it is not a unit of `R`, and `R` is separated at `p`.
  obtain ⟨p, hΔp, hp⟩ := Nat.exists_infinite_primes (Δ + 1)
  refine universalValues_pos_injective hp ?_
  rw [isHausdorff_span_singleton_iff_not_isUnit, ← map_natCast (algebraMap ℤ R),
    IsLocalization.Away.algebraMap_isUnit_iff_dvd_of_prime (Δ : ℤ) (Nat.prime_iff_prime_int.1 hp),
    Int.natCast_dvd_natCast]
  exact Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hΔ) hΔp

end CycloCompletion

end TauCeti
