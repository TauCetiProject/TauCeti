/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Cyclotomic.Adjacency
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Basic
import TauCeti.RingTheory.Algebraic.IntegerDivisors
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
(`TauCeti.CycloCompletion.universalValues_injective`). Finitely many orders never suffice
(`TauCeti.CycloCompletion.universalValues_not_injective_of_finite`): when `S` contains a positive
order, the nonzero polynomial `∏_{m ∈ T} Φ_m` has universal values `0`.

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
is divisible by the product of the primes `p` (`TauCeti.prod_natCast_dvd_mk_of_cyclotomic_dvd`).
The residue lies in a free `R`-module, and over a domain algebraic over `ℤ` an element divisible
by arbitrarily long such products vanishes (`Algebra.IsAlgebraic.eq_zero_of_forall_prod_nsmul`).
So `Φ_n ^ (k + 1)` divides `x`.

## Main results

* `TauCeti.natCast_cycloAdjIndex_dvd_mk_cyclotomic`: if `m` does not divide `n`, then modulo
  `Φ_n` the polynomial `Φ_m` is a multiple of the adjacency index of `n` and `m`.
* `TauCeti.prod_natCast_dvd_mk_of_cyclotomic_dvd`: over a domain of characteristic zero, a
  polynomial divisible by `Φ_n ^ k` and by `Φ_m` for finitely many orders `m ≠ n`, with `Φ_m` a
  multiple of `P m` modulo `Φ_n`, is divisible by `∏ P m` modulo `Φ_n ^ (k + 1)`.
* `TauCeti.exists_cyclotomic_pow_dvd_cyclotomic_of_charP`: in characteristic `p`, if infinitely
  many orders of `T` are adjacent to `n`, every power of `Φ_n` divides some `Φ_m`, `m ∈ T`.
* `TauCeti.CycloCompletion.universalValues_injective`: **Habiro's evaluation uniqueness
  theorem**.
* `TauCeti.CycloCompletion.universalValues_not_injective_of_finite`: finitely many orders never
  determine an element.

## References

* K. Habiro, *Cyclotomic completions of polynomial rings*, Publ. Res. Inst. Math. Sci. **40**
  (2004), 1127–1146, Theorem 6.1 and its proof, pp. 1139–1140.
-/

public section

open Polynomial

namespace TauCeti

variable {R : Type*} [CommRing R]

/-- If `m` does not divide `n`, then modulo `Φ_n` the cyclotomic polynomial `Φ_m` is a multiple of
the adjacency index of `n` and `m`. -/
theorem natCast_cycloAdjIndex_dvd_mk_cyclotomic {m n : ℕ} (h : ¬m ∣ n) :
    (cycloAdjIndex n m : AdjoinRoot (cyclotomic n R)) ∣ AdjoinRoot.mk _ (cyclotomic m R) := by
  by_cases h1 : cycloAdjIndex n m = 1
  · simp [h1]
  -- Otherwise `m = n p ^ a` for a prime `p` and `a > 0`, the index is `p`, and `Φ_m ∈ (p, Φ_n)`.
  have hn : n ≠ 0 := by rintro rfl; exact h (dvd_zero m)
  obtain rfl | ⟨p, a, hp, ha, rfl | rfl⟩ := cycloAdjIndex_ne_one_iff.1 h1
  · exact absurd dvd_rfl h
  · exact absurd (dvd_mul_right m _) h
  obtain ⟨u, v, huv⟩ := Ideal.mem_span_pair.1 (cyclotomic_mul_prime_pow_mem_span (R := R) n hp a)
  rw [cycloAdjIndex_self_mul_prime_pow hn hp ha.ne', ← huv]
  exact ⟨AdjoinRoot.mk _ u, by simp [mul_comm]⟩

/-- Over a domain of characteristic zero, let `g` be divisible by `Φ_n ^ k` and by `Φ_m` for every
`m` in a finite set `F` of orders other than `n`, where modulo `Φ_n` each `Φ_m` is a multiple of
`P m`. Then modulo `Φ_n ^ (k + 1)` the class of `g` is divisible by `∏_{m ∈ F} P m`. -/
theorem prod_natCast_dvd_mk_of_cyclotomic_dvd [IsDomain R] [CharZero R] {n k : ℕ}
    {F : Finset ℕ} (hnF : n ∉ F) {P : ℕ → ℕ}
    (hP : ∀ m ∈ F, (P m : AdjoinRoot (cyclotomic n R)) ∣ AdjoinRoot.mk _ (cyclotomic m R))
    {g : R[X]}
    (hk : cyclotomic n R ^ k ∣ g) (hF : ∀ m ∈ F, cyclotomic m R ∣ g) :
    ((∏ m ∈ F, P m : ℕ) : AdjoinRoot (cyclotomic n R ^ (k + 1))) ∣ AdjoinRoot.mk _ g := by
  let φ := algebraMap R (FractionRing R)
  -- Distinct cyclotomic polynomials are coprime over the fraction field, so
  -- `Φ_n ^ k ∏_{m ∈ F} Φ_m` divides `g`.
  have hcop {a b : ℕ} (hab : a ≠ b) :
      IsCoprime ((cyclotomic a R).map φ) ((cyclotomic b R).map φ) := by
    simpa using isCoprime_cyclotomic (R := FractionRing R) hab
  obtain ⟨h, rfl⟩ : cyclotomic n R ^ k * ∏ m ∈ F, cyclotomic m R ∣ g := by
    rw [← map_dvd_map φ (IsFractionRing.injective R _) (((cyclotomic.monic n R).pow k).mul
      (monic_prod_of_monic _ _ fun m _ ↦ cyclotomic.monic m R)), Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_prod]
    exact IsCoprime.mul_dvd
      (IsCoprime.prod_right fun m hm ↦ (hcop (ne_of_mem_of_not_mem hm hnF).symm).pow_left)
      (by simpa using Polynomial.map_dvd φ hk)
      (Finset.prod_dvd_of_coprime (fun a _ b _ hab ↦ hcop hab) fun m hm ↦
        Polynomial.map_dvd φ (hF m hm))
  -- Modulo `Φ_n`, the product `∏_{m ∈ F} Φ_m` is a multiple of `∏_{m ∈ F} P m`.
  have hQ : ((∏ m ∈ F, P m : ℕ) : AdjoinRoot (cyclotomic n R)) ∣
      AdjoinRoot.mk _ (∏ m ∈ F, cyclotomic m R) := by
    rw [Nat.cast_prod, map_prod]
    exact Finset.prod_dvd_prod_of_dvd _ _ hP
  obtain ⟨v, hv⟩ := hQ
  obtain ⟨v, rfl⟩ := AdjoinRoot.mk_surjective v
  rw [← map_natCast (AdjoinRoot.mk _), ← map_mul, AdjoinRoot.mk_eq_mk] at hv
  obtain ⟨w, hw⟩ := hv
  refine ⟨AdjoinRoot.mk _ (cyclotomic n R ^ k * v * h), ?_⟩
  rw [← map_natCast (AdjoinRoot.mk _), ← map_mul, AdjoinRoot.mk_eq_mk]
  exact ⟨w * h, by linear_combination (cyclotomic n R ^ k * h) * hw⟩

/-- In characteristic `p`, if infinitely many orders of `T` are adjacent to `n`, every power of
`Φ_n` divides `Φ_m` for some `m ∈ T`. -/
theorem exists_cyclotomic_pow_dvd_cyclotomic_of_charP {p : ℕ} [hp : Fact p.Prime] [CharP R p]
    {T : Set ℕ} {n : ℕ} (hadj : {m | m ∈ T ∧ CycloAdjacent R n m}.Infinite) (k : ℕ) :
    ∃ m ∈ T, cyclotomic n R ^ k ∣ cyclotomic m R := by
  -- Some order `m > n p ^ k` of `T` adjacent to `n` is `n p ^ (e + 1)` with `k ≤ e`, and then
  -- `Φ_n ^ k ∣ Φ_n ^ (p ^ e) ∣ Φ_m`.
  obtain ⟨m, ⟨hmT, hm⟩, hkm⟩ := hadj.exists_gt (n * p ^ k)
  have hnm : n < m := (Nat.le_mul_of_pos_right n (pow_pos hp.out.pos k)).trans_lt hkm
  obtain ⟨a, -, h | rfl⟩ := (cycloAdjacent_iff_of_charP hp.out hnm.ne).1 hm
  · exact (hnm.not_ge (h ▸ Nat.le_mul_of_pos_right m (pow_pos hp.out.pos a))).elim
  have hka : k < a :=
    (pow_lt_pow_iff_right₀ hp.out.one_lt).1 (Nat.lt_of_mul_lt_mul_left hkm)
  obtain ⟨e, rfl⟩ : ∃ e, a = e + 1 := ⟨a - 1, by omega⟩
  exact ⟨_, hmT, (pow_dvd_pow _ ((Nat.lt_succ_iff.1 hka).trans
    (Nat.lt_pow_self hp.out.one_lt).le)).trans (cyclotomic_pow_dvd_cyclotomic_mul_prime_pow R n e)⟩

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
  refine Algebra.IsAlgebraic.eq_zero_of_forall_prod_nsmul (s := s) (P := cycloAdjIndex n)
    (hadj.sdiff (Finset.finite_toSet _)) (fun m hm ↦ cycloAdjacent_iff_isHausdorff.1 hm.1.2)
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
  obtain ⟨w, hw⟩ := prod_natCast_dvd_mk_of_cyclotomic_dvd (fun h ↦ hs (hts h) dvd_rfl)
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

/-- Finitely many orders never determine an element: if `S` contains a positive order and `T ⊆ S`
is finite, the universal values at `T` are not injective on `R[q]^S`. -/
theorem universalValues_not_injective_of_finite [Nontrivial R] (hTS : T ⊆ S) (hT : T.Finite)
    {n : ℕ} (hn : n ∈ S) (hn0 : 0 < n) : ¬Function.Injective (universalValues R hTS) := by
  -- The nonzero polynomial `∏_{m ∈ T} Φ_m` has universal values `0` at `T`.
  intro h
  refine (monic_prod_of_monic hT.toFinset _ fun m _ ↦ cyclotomic.monic m R).ne_zero
    (fromPoly_injective hn hn0 (h (funext fun m ↦ ?_)))
  rw [map_zero, map_zero, Pi.zero_apply, universalValues_apply, proj_fromPoly,
    AdjoinRoot.mk_eq_zero]
  exact Finset.dvd_prod_of_mem _ (hT.mem_toFinset.2 m.property)

end CycloCompletion

end TauCeti
