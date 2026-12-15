/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Cyclotomic.Adjacency
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Basic
import TauCeti.RingTheory.AdicCompletion.Noetherian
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
The residue lies in a free `R`-module, and over a domain algebraic over `ℤ` an element divisible
by arbitrarily long such products vanishes
(`Set.Infinite.eq_zero_of_forall_prod_nsmul_of_isAlgebraic`).
So `Φ_n ^ (k + 1)` divides `x`.

The three facts about cyclotomic polynomials cited above are in
`TauCeti.RingTheory.Polynomial.Cyclotomic.Comaximal`.

In characteristic zero, connectivity of `S` can be replaced by adjacency of every order. Suppose
every nonzero order `n ∈ S` is adjacent to infinitely many orders of `T`. The argument above shows
that every power of every such `Φ_n` divides an element `x` whose universal values at `T` vanish.
Distinct cyclotomic polynomials are coprime over the fraction field, so `x` vanishes modulo every
product of their powers, and `x = 0`
(`TauCeti.CycloCompletion.universalValues_injective_of_charZero`). If `R` is separated at a single
prime `p`, every positive order `n` is adjacent to the orders `n p ^ a`, `a > 0`. So the universal
values at all positive orders determine the elements of `R[q]^{n > 0}`
(`TauCeti.CycloCompletion.universalValues_pos_injective`). This holds over `ℤ[1/Δ]`, although its
positive orders are not connected when `Δ > 1`
(`TauCeti.CycloCompletion.universalValues_pos_injective_of_isLocalizationAway`).

## Main results

* `TauCeti.CycloCompletion.universalValues_injective`: **Habiro's evaluation uniqueness
  theorem**.
* `TauCeti.CycloCompletion.universalValues_injective_of_charZero`: in characteristic zero, the
  universal values at `T` determine the elements of `R[q]^S` when every nonzero order of `S` is
  adjacent to infinitely many orders of `T`, whether or not `S` is connected.
* `TauCeti.CycloCompletion.universalValues_pos_injective`: over a domain of characteristic zero
  algebraic over `ℤ` and separated at some prime, the universal values at all positive orders
  determine the elements of `R[q]^{n > 0}`.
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

/-- Over a domain algebraic over `ℤ`, every power of `Φ_n` divides an element of `R[q]^S` whose
universal values at `T` vanish, once `n ∈ S` is adjacent to infinitely many orders of `T`. -/
private theorem cyclotomic_pow_dvd_of_universalValues_eq_zero [IsDomain R]
    [Algebra.IsAlgebraic ℤ R] (hTS : T ⊆ S) {n : ℕ} (hn : n ∈ S)
    (hadj : {m | m ∈ T ∧ CycloAdjacent R n m}.Infinite) {x : CycloCompletion R S}
    (hx : universalValues R hTS x = 0) (k : ℕ) : fromPoly R S (cyclotomic n R ^ k) ∣ x := by
  have hT {m : ℕ} (hm : m ∈ T) :
      proj (⟨_, cyclotomic_mem_cycloIndex (hTS hm)⟩ : cycloIndex R S) x = 0 := by
    simpa using congrFun hx ⟨m, hm⟩
  obtain ⟨p, _⟩ := CharP.exists R
  rcases CharP.char_is_prime_or_zero R p with hp | rfl
  · have : Fact p.Prime := ⟨hp⟩
    obtain ⟨m, hm, h⟩ := exists_cyclotomic_pow_dvd_cyclotomic_of_charP hadj k
    exact (map_dvd (fromPoly R S) h).trans ((proj_eq_zero_iff_dvd _ x).1 (hT hm))
  have : CharZero R := CharP.charP_to_charZero R
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  -- In characteristic zero, by induction on `k`: if `Φ_n ^ k ∣ x`, the residue of `x` modulo
  -- `Φ_n ^ (k + 1)` is divisible by `∏_{m ∈ t} cycloAdjIndex n m` for every finite set `t` of
  -- orders of `T` adjacent to `n` and not dividing `n`, and these orders are `n p ^ a`, `a > 0`.
  induction k with
  | zero => simp
  | succ k hk =>
  set s := {m | m ∈ T ∧ CycloAdjacent R n m} \ n.divisors
  have hs {m : ℕ} (hm : m ∈ s) : ¬m ∣ n := fun h ↦ hm.2 (Nat.mem_divisors.2 ⟨h, hn0⟩)
  let f : cycloIndex R S := ⟨_, cyclotomic_pow_mem_cycloIndex hn (k + 1)⟩
  refine (proj_eq_zero_iff_dvd f x).1 ?_
  have : Module.Free R (AdjoinRoot (cyclotomic n R ^ (k + 1))) :=
    .of_basis (AdjoinRoot.powerBasis' ((cyclotomic.monic n R).pow (k + 1))).basis
  refine (hadj.sdiff (Finset.finite_toSet _)).eq_zero_of_forall_prod_nsmul_of_isAlgebraic
    (s := s) (P := cycloAdjIndex n) (fun m hm ↦ cycloAdjacent_iff_isHausdorff.1 hm.1.2)
    fun t hts ↦ ?_
  -- A representative `g` of `x` modulo `Φ_n ^ (k + 1) ∏_{m ∈ t} Φ_m`.
  have hg : cyclotomic n R ^ (k + 1) * ∏ m ∈ t, cyclotomic m R ∈ cycloIndex R S :=
    mul_mem f.property (prod_mem fun m hm ↦ cyclotomic_mem_cycloIndex (hTS (hts hm).1.1))
  obtain ⟨g, hgx⟩ := AdjoinRoot.mk_surjective (proj ⟨_, hg⟩ x)
  have hrep {f' : cycloIndex R S} (h : (f' : R[X]) ∣ _) :=
    proj_eq_mk_of_dvd (f := f') (g := ⟨_, hg⟩) h hgx.symm
  have hgk : cyclotomic n R ^ k ∣ g := by
    rw [← AdjoinRoot.mk_eq_zero, ← hrep (f' := ⟨_, cyclotomic_pow_mem_cycloIndex hn k⟩)
      (dvd_mul_of_dvd_left (pow_dvd_pow _ k.le_succ) _)]
    exact (proj_eq_zero_iff_dvd _ x).2 hk
  have hgt (m : ℕ) (hm : m ∈ t) : cyclotomic m R ∣ g := by
    rw [← AdjoinRoot.mk_eq_zero,
      ← hrep (f' := ⟨_, cyclotomic_mem_cycloIndex (hTS (hts hm).1.1)⟩)
        (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hm) _)]
    exact hT (hts hm).1.1
  obtain ⟨w, hw⟩ := natCast_prod_dvd_mk_of_cyclotomic_dvd (fun h ↦ hs (hts h) dvd_rfl)
    (fun m hm ↦ natCast_cycloAdjIndex_dvd_mk_cyclotomic (hs (hts hm))) hgk hgt
  exact ⟨w, by rw [hrep (dvd_mul_right _ _), hw, nsmul_eq_mul]⟩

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

/-! ### Characteristic zero -/

/-- **Evaluation uniqueness in characteristic zero.** Over a domain `R` of characteristic zero
algebraic over `ℤ`, let `T ⊆ S` be sets of orders such that every nonzero order of `S` is adjacent
to infinitely many orders of `T`. Then an element of `R[q]^S` is determined by its universal values
at `T`, even if `S` is not connected. -/
theorem universalValues_injective_of_charZero [IsDomain R] [CharZero R]
    [Algebra.IsAlgebraic ℤ R] (hTS : T ⊆ S)
    (hadj : ∀ n ∈ S, n ≠ 0 → {m | m ∈ T ∧ CycloAdjacent R n m}.Infinite) :
    Function.Injective (universalValues R hTS) := by
  classical
  refine (injective_iff_map_eq_zero (universalValues R hTS)).2 fun x hx ↦
    ext_of_cycloChain fun N ↦ ?_
  -- A representative `g` of `x` modulo `cycloChain R S N`, the product of the `Φ_n ^ N` over the
  -- orders `n ∈ S` with `1 ≤ n ≤ N`.
  obtain ⟨g, hg⟩ := AdjoinRoot.mk_surjective (proj (cycloChainIndex R S N) x)
  rw [map_zero, ← hg, AdjoinRoot.mk_eq_zero, coe_cycloChainIndex, cycloChain_def]
  -- These powers are pairwise coprime over the fraction field, so it suffices that each one
  -- divides `g`.
  let φ := algebraMap R (FractionRing R)
  rw [← map_dvd_map φ (IsFractionRing.injective R _)
    (monic_prod_of_monic _ _ fun n _ ↦ (cyclotomic.monic n R).pow N), Polynomial.map_prod]
  refine Finset.prod_dvd_of_coprime (fun a _ b _ hab ↦ ?_) fun n hn ↦ Polynomial.map_dvd φ ?_
  · simpa using (isCoprime_cyclotomic (R := FractionRing R) hab).pow (m := N) (n := N)
  -- Every power of `Φ_n` divides `x`, as `n` is adjacent to infinitely many orders of `T`.
  obtain ⟨hnN, hnS⟩ := Finset.mem_filter.1 hn
  rw [← AdjoinRoot.mk_eq_zero, ← proj_eq_mk_of_dvd (f := ⟨_, cyclotomic_pow_mem_cycloIndex hnS N⟩)
    (by rw [coe_cycloChainIndex, cycloChain_def]; exact Finset.dvd_prod_of_mem _ hn) hg.symm]
  exact (proj_eq_zero_iff_dvd _ x).2 (cyclotomic_pow_dvd_of_universalValues_eq_zero hTS hnS
    (hadj n hnS (Nat.one_le_iff_ne_zero.1 (Finset.mem_Icc.1 hnN).1)) hx N)

/-- **All universal values.** Over a domain `R` of characteristic zero algebraic over `ℤ` and
separated at some prime `p`, for instance `ℤ`, `ℤ[1/Δ]` for `p ∤ Δ`, or `ℤ` localized at `(p)`, an
element of `R[q]^{n > 0}` is determined by its universal values at all positive orders. -/
theorem universalValues_pos_injective [IsDomain R] [CharZero R] [Algebra.IsAlgebraic ℤ R]
    {p : ℕ} (hp : p.Prime) (hR : IsHausdorff (Ideal.span {(p : R)}) R) :
    Function.Injective (universalValues R (S := {n | 0 < n}) subset_rfl) :=
  -- Each positive order `n` is adjacent to the orders `n p ^ (a + 1)`.
  universalValues_injective_of_charZero _ fun n hn _ ↦ Set.infinite_of_injective_forall_mem
    (f := fun a : ℕ ↦ n * p ^ (a + 1))
    (fun _ _ h ↦ Nat.succ_injective (Nat.pow_right_injective hp.two_le
      (Nat.eq_of_mul_eq_mul_left hn h)))
    fun a ↦ ⟨Nat.mul_pos hn (pow_pos hp.pos _),
      (cycloAdjacent_self_mul_prime_pow_iff hn.ne' hp a.succ_ne_zero).2 hR⟩

/-- **All universal values over `ℤ[1/Δ]`.** Over a localization `R` of `ℤ` away from `Δ`, such as
`Localization.Away (Δ : ℤ)`, an element of `R[q]^{n > 0}` is determined by its universal values at
all positive orders. -/
theorem universalValues_pos_injective_of_isLocalizationAway [Algebra ℤ R] (Δ : ℕ)
    [IsLocalization.Away (Δ : ℤ) R] :
    Function.Injective (universalValues R (S := {n | 0 < n}) subset_rfl) := by
  -- There is only one `ℤ`-algebra structure on `R`; use the canonical one.
  obtain rfl : ‹Algebra ℤ R› = Ring.toIntAlgebra R := Subsingleton.elim _ _
  rcases eq_or_ne Δ 0 with rfl | hΔ
  · -- Away from `0`, `R` is the zero ring.
    have : Subsingleton R :=
      IsLocalization.subsingleton (M := Submonoid.powers ((0 : ℕ) : ℤ)) ⟨1, by simp⟩
    have := Module.subsingleton R (CycloCompletion R {n : ℕ | 0 < n})
    exact Function.injective_of_subsingleton _
  have hΔ' : (Δ : ℤ) ≠ 0 := by exact_mod_cast hΔ
  have := IsLocalization.Away.isDomain R hΔ'
  have := IsLocalization.isNoetherianRing (Submonoid.powers (Δ : ℤ)) R inferInstance
  have := IsLocalization.isAlgebraic R (Submonoid.powers (Δ : ℤ))
  have : CharZero R := charZero_of_injective_algebraMap
    (IsLocalization.injective R (powers_le_nonZeroDivisors_of_noZeroDivisors hΔ'))
  -- A prime `p > Δ` does not divide `Δ`, so it is not a unit of `R`, and `R` is separated at `p`.
  obtain ⟨p, hΔp, hp⟩ := Nat.exists_infinite_primes (Δ + 1)
  refine universalValues_pos_injective hp ?_
  rw [isHausdorff_span_singleton_iff_not_isUnit, ← map_natCast (algebraMap ℤ R),
    IsLocalization.Away.algebraMap_isUnit_iff_dvd_of_prime (Δ : ℤ) (Nat.prime_iff_prime_int.1 hp),
    Int.natCast_dvd_natCast]
  exact fun h ↦ (Nat.le_of_dvd (Nat.pos_of_ne_zero hΔ) h).not_gt hΔp

end CycloCompletion

end TauCeti
