/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ENat.Lattice
public import Mathlib.RingTheory.Filtration
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Defs
public import TauCeti.RingTheory.Ideal.AssociatedGraded
public import TauCeti.RingTheory.Ideal.Order.Adic
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.LocalRing.RingHom.Basic

/-!
# Local order of an ideal

The order of an ideal in a local ring is the supremum of the natural numbers `n` for which
it is contained in the `n`-th power of the maximal ideal. Its value lies in `ℕ∞`.
The threshold characterization gives formulas for sums and generating families, including
empty families. No Noetherian hypothesis is needed for these formulas; Krull intersection
is needed to characterize infinite order by vanishing.

The local order of a principal ideal `(x)` is the `𝔪`-adic order of `x`
(`Ideal.localOrder_span_singleton`).

`Ideal.orderAt` applies this construction after localization at a prime. It is the local
algebraic order used in order-threshold loci of marked ideals, rather than the order of their
reduced supports.

Order is superadditive on products and powers of ideals. It is additive on products, and so
multiplies by `n` on `n`-th powers, when the associated graded ring `gr_𝔪 R` has no zero divisors,
in particular in a regular local ring, where `gr_𝔪 R` is a polynomial ring over the residue field
(`TauCeti.IsRegularLocalRing.isDomain_associatedGraded`).
It is not multiplicative in an arbitrary local ring: in `k[ε] ⧸ (ε²)` the maximal ideal has
order one while its square is zero, of order `∞`.

For an arbitrary ideal `I` of a commutative ring, the `I`-adic order of elements multiplies by `k`
on `k`-th powers, for `k ≠ 0`, when `gr_I R` is reduced (`Ideal.adicOrder_pow`).

This is the order convention of Bierstone–Milman, *Canonical desingularization in
characteristic zero by blowing up the maximum strata of a local invariant* (1997),
Remark 1.8 and §4.1.
-/

public section

namespace Ideal

open IsLocalRing

section AdicOrder

variable {R : Type*} [CommRing R] (I : Ideal R) [IsReduced I.AssociatedGraded]

/-- If the associated graded ring of `I` is reduced, the `I`-adic order is homogeneous:
`ord_I(xᵏ) = k · ord_I(x)` for `k ≠ 0`. For `k = 0` it fails when `I = R`, where
`ord_I(1) = ∞`. -/
@[simp]
theorem adicOrder_pow (x : R) {k : ℕ} (hk : k ≠ 0) : I.adicOrder (x ^ k) = k • I.adicOrder x := by
  refine le_antisymm ?_ (nsmul_adicOrder_le_adicOrder_pow I x k)
  cases hx : I.adicOrder x with
  | top => simp [hk]
  | coe r =>
    obtain ⟨hr, hr'⟩ := (adicOrder_eq_natCast_iff I r).mp hx
    -- the `k`-th power of the initial form of `x` is the class of `x ^ k` in degree `k * r`
    have h := (pow_eq_zero_iff hk).not.mpr ((AssociatedGraded.mk_eq_zero_iff ⟨x, hr⟩).not.mpr hr')
    rw [AssociatedGraded.mk_pow, AssociatedGraded.mk_eq_zero_iff,
      ← natCast_le_adicOrder_iff, not_le] at h
    rw [nsmul_eq_mul, ← Nat.cast_mul]
    exact Order.le_of_lt_add_one (by exact_mod_cast h)

end AdicOrder

section Local

variable {R : Type*} [CommRing R] [IsLocalRing R]

/-- The order of an ideal in a local ring, with value `∞` if it lies in every power of
the maximal ideal. -/
noncomputable def localOrder (I : Ideal R) : ℕ∞ :=
  ⨆ (n : ℕ) (_ : I ≤ maximalIdeal R ^ n), (n : ℕ∞)

/-- The defining supremum for local ideal order. -/
theorem localOrder_def (I : Ideal R) :
    I.localOrder = ⨆ (n : ℕ) (_ : I ≤ maximalIdeal R ^ n), (n : ℕ∞) := (rfl)

/-- An ideal has order at least `n` exactly when it lies in the `n`-th maximal-ideal power. -/
@[simp]
theorem natCast_le_localOrder_iff (I : Ideal R) (n : ℕ) :
    (n : ℕ∞) ≤ I.localOrder ↔ I ≤ maximalIdeal R ^ n := by
  constructor
  · intro h
    cases n with
    | zero => simp
    | succ n =>
      have hlt : (n : ℕ∞) < I.localOrder := by
        simpa only [Nat.cast_add, Nat.cast_one, ENat.natCast_add_one_le_iff] using h
      obtain ⟨k, hk⟩ := lt_iSup_iff.mp hlt
      obtain ⟨hI, hk⟩ := lt_iSup_iff.mp hk
      exact hI.trans (Ideal.pow_le_pow_right (Nat.succ_le_of_lt (Nat.cast_lt.mp hk)))
  · intro h
    exact le_iSup_of_le n (le_iSup_of_le h le_rfl)

/-- An ideal has finite order `n` exactly when it lies in `𝔪^n` and not in `𝔪^(n + 1)`. -/
theorem localOrder_eq_natCast_iff (I : Ideal R) (n : ℕ) :
    I.localOrder = n ↔ I ≤ maximalIdeal R ^ n ∧ ¬ I ≤ maximalIdeal R ^ (n + 1) := by
  refine ⟨fun h ↦ ⟨(natCast_le_localOrder_iff I n).mp h.ge, fun h1 ↦ ?_⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  · have hle := (natCast_le_localOrder_iff I (n + 1)).mpr h1
    rw [h, Nat.cast_le] at hle
    omega
  · have hlt : I.localOrder < (n : ℕ∞) + 1 := by
      refine lt_of_not_ge fun hge ↦ h2 ?_
      rw [← Nat.cast_add_one, natCast_le_localOrder_iff] at hge
      exact hge
    exact le_antisymm (Order.le_of_lt_add_one hlt) ((natCast_le_localOrder_iff I n).mpr h1)

/-- Each nonzero power of a finitely generated maximal ideal in a local ring has order
equal to its exponent. -/
theorem localOrder_maximalIdeal_pow_of_ne_bot
    (hfg : (maximalIdeal R).FG) {n : ℕ}
    (h : maximalIdeal R ^ n ≠ ⊥) : (maximalIdeal R ^ n).localOrder = n := by
  rw [localOrder_eq_natCast_iff]
  refine ⟨le_rfl, fun hle ↦ h ?_⟩
  rw [pow_succ'] at hle
  exact Submodule.eq_bot_of_le_smul_of_le_jacobson _ _ hfg.pow hle
    (by rw [ringJacobson_eq_maximalIdeal])

/-- A finitely generated maximal ideal of a local ring that is not a field has order one. -/
theorem localOrder_maximalIdeal_eq_one_of_not_isField
    (hfg : (maximalIdeal R).FG)
    (h : ¬ IsField R) : (maximalIdeal R).localOrder = 1 := by
  have hm : maximalIdeal R ^ 1 ≠ ⊥ := by
    rwa [pow_one, ne_eq, ← isField_iff_maximalIdeal_eq]
  simpa only [pow_one, Nat.cast_one] using localOrder_maximalIdeal_pow_of_ne_bot hfg hm

/-- A principal ideal has order `1` exactly when its generator lies in `𝔪 \ 𝔪²`. -/
theorem localOrder_span_singleton_eq_one_iff (x : R) :
    (span {x}).localOrder = 1 ↔ x ∈ maximalIdeal R ∧ x ∉ maximalIdeal R ^ 2 := by
  simpa only [Nat.cast_one, pow_one, span_singleton_le_iff_mem] using
    localOrder_eq_natCast_iff (span {x}) 1

/-- The local order of a principal ideal `(x)` is the `𝔪`-adic order of `x`. -/
theorem localOrder_span_singleton (x : R) :
    (span {x}).localOrder = (maximalIdeal R).adicOrder x :=
  ENat.eq_of_forall_natCast_le_iff fun n ↦ by simp

/-- Inclusion of ideals reverses their local orders. -/
theorem localOrder_anti {I J : Ideal R} (h : I ≤ J) : J.localOrder ≤ I.localOrder := by
  apply ENat.forall_natCast_le_iff_le.mp
  intro n hn
  exact (natCast_le_localOrder_iff I n).mpr
    (h.trans ((natCast_le_localOrder_iff J n).mp hn))

/-- Infinite order means containment in every maximal-ideal power, without a separation
hypothesis on the local ring. -/
theorem localOrder_eq_top_iff (I : Ideal R) :
    I.localOrder = ⊤ ↔ ∀ n : ℕ, I ≤ maximalIdeal R ^ n := by
  constructor
  · intro h n
    exact (natCast_le_localOrder_iff I n).mp (by simp [h])
  · intro h
    apply top_unique
    rw [← ENat.iSup_natCast]
    exact iSup_le fun n ↦ (natCast_le_localOrder_iff I n).mpr (h n)

/-- The zero ideal has infinite order, even without Noetherianity. -/
@[simp]
theorem localOrder_bot : (⊥ : Ideal R).localOrder = ⊤ :=
  (localOrder_eq_top_iff _).mpr fun _ ↦ bot_le

/-- The unit ideal has order zero. -/
@[simp]
theorem localOrder_top : (⊤ : Ideal R).localOrder = 0 := by
  apply le_antisymm _ zero_le
  apply le_of_not_gt
  intro h
  have hm : (⊤ : Ideal R) ≤ maximalIdeal R := by
    simpa using (natCast_le_localOrder_iff (⊤ : Ideal R) 1).mp
      (Order.one_le_iff_pos.mpr h)
  exact (maximalIdeal.isMaximal R).ne_top (top_unique hm)

/-- Order zero is equivalent to being the unit ideal. -/
@[simp]
theorem localOrder_eq_zero_iff (I : Ideal R) : I.localOrder = 0 ↔ I = ⊤ := by
  constructor
  · intro h
    by_contra hI
    have hn := (natCast_le_localOrder_iff I 1).mpr (by
      simpa using le_maximalIdeal hI)
    simp [h] at hn
  · rintro rfl
    exact localOrder_top

/-- The order of a sum is the smaller of the two orders. -/
@[simp]
theorem localOrder_sup (I J : Ideal R) :
    (I ⊔ J).localOrder = min I.localOrder J.localOrder := by
  apply ENat.eq_of_forall_natCast_le_iff
  intro n
  simp

/-- The order of an ideal generated by a family of ideals is the infimum of their orders. -/
@[simp]
theorem localOrder_iSup {ι : Sort*} (I : ι → Ideal R) :
    (⨆ i, I i).localOrder = ⨅ i, (I i).localOrder := by
  apply ENat.eq_of_forall_natCast_le_iff
  intro n
  simp

/-- The order of a generated ideal is the infimum of the orders of the principal ideals
of its generators. The empty infimum is `∞`. -/
theorem localOrder_span (s : Set R) :
    (span s).localOrder = ⨅ x ∈ s, (span {x}).localOrder := by
  apply ENat.eq_of_forall_natCast_le_iff
  intro n
  simp [span_le, Set.subset_def]

/-- The generator-order formula for an indexed family; in particular a finite family's
order is its minimum generator order. -/
theorem localOrder_span_range {ι : Type*} (f : ι → R) :
    (span (Set.range f)).localOrder = ⨅ i, (span {f i}).localOrder := by
  rw [span_range_eq_iSup, localOrder_iSup]

/-- An ideal of finite order `r` contains an element outside the `(r + 1)`-st power of the
maximal ideal. -/
theorem exists_mem_notMem_maximalIdeal_pow_succ {I : Ideal R} {r : ℕ}
    (h : I.localOrder = r) : ∃ x ∈ I, x ∉ maximalIdeal R ^ (r + 1) :=
  Set.not_subset.mp ((localOrder_eq_natCast_iff I r).mp h).2

/-- Local order is superadditive on products. Equality holds in a regular local ring, but not
in general: in `k[ε] ⧸ (ε²)` the maximal ideal has order one and its square has order `∞`. -/
theorem localOrder_add_le_localOrder_mul (I J : Ideal R) :
    I.localOrder + J.localOrder ≤ (I * J).localOrder := by
  cases hI : I.localOrder with
  | top => rw [top_add, ← hI]; exact localOrder_anti mul_le_left
  | coe r =>
    cases hJ : J.localOrder with
    | top => rw [add_top, ← hJ]; exact localOrder_anti mul_le_right
    | coe s =>
      rw [← Nat.cast_add, natCast_le_localOrder_iff, pow_add]
      exact mul_mono ((natCast_le_localOrder_iff I r).mp hI.ge)
        ((natCast_le_localOrder_iff J s).mp hJ.ge)

/-- The `n`-th power of an ideal has at least `n` times its order. -/
theorem nsmul_localOrder_le_localOrder_pow (I : Ideal R) (n : ℕ) :
    n • I.localOrder ≤ (I ^ n).localOrder := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul, pow_succ]
    exact (add_le_add ih le_rfl).trans (localOrder_add_le_localOrder_mul _ _)

/-- **Ideal order is multiplicative when initial forms multiply.** If the associated graded ring
`gr_𝔪 R` has no zero divisors, as for a regular local ring, then the order of a product of ideals
is the sum of their orders. -/
@[simp]
theorem localOrder_mul [NoZeroDivisors (maximalIdeal R).AssociatedGraded] (I J : Ideal R) :
    (I * J).localOrder = I.localOrder + J.localOrder := by
  have hlower := localOrder_add_le_localOrder_mul I J
  cases hI : I.localOrder with
  | top => simpa [hI] using hlower
  | coe r =>
    cases hJ : J.localOrder with
    | top => simpa [hJ] using hlower
    | coe s =>
      obtain ⟨x, hxI, hx⟩ := exists_mem_notMem_maximalIdeal_pow_succ hI
      obtain ⟨y, hyJ, hy⟩ := exists_mem_notMem_maximalIdeal_pow_succ hJ
      have hxy := AssociatedGraded.mul_notMem_pow_succ
        ((natCast_le_localOrder_iff I r).mp hI.ge hxI) hx
        ((natCast_le_localOrder_iff J s).mp hJ.ge hyJ) hy
      rw [← Nat.cast_add, localOrder_eq_natCast_iff]
      refine ⟨(natCast_le_localOrder_iff _ _).mp ?_, fun h ↦ hxy (h (mul_mem_mul hxI hyJ))⟩
      simpa only [hI, hJ, Nat.cast_add] using hlower

/-- **Ideal order of a power.** If `gr_𝔪 R` has no zero divisors, as for a regular local ring, the
`n`-th power of an ideal has exactly `n` times its order. This includes `n = 0`, where both sides
vanish, and the zero ideal, of order `∞`. -/
@[simp]
theorem localOrder_pow [NoZeroDivisors (maximalIdeal R).AssociatedGraded] (I : Ideal R) (n : ℕ) :
    (I ^ n).localOrder = n • I.localOrder := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, localOrder_mul, ih, succ_nsmul]

/-- If `gr_𝔪 R` has no zero divisors, as for a regular local ring, the local order of a finite
product of ideals is the sum of their local orders. -/
@[simp]
theorem localOrder_prod [NoZeroDivisors (maximalIdeal R).AssociatedGraded]
    {ι : Type*} (s : Finset ι) (I : ι → Ideal R) :
    (∏ i ∈ s, I i).localOrder = ∑ i ∈ s, (I i).localOrder := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, localOrder_mul, ih]

/-- Over a Noetherian local ring, only the zero ideal has infinite order. -/
@[simp]
theorem localOrder_eq_top_iff_eq_bot [IsNoetherianRing R] (I : Ideal R) :
    I.localOrder = ⊤ ↔ I = ⊥ := by
  rw [localOrder_eq_top_iff, ← le_iInf_iff,
    Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal R).ne_top, le_bot_iff]

end Local

/-- A local homomorphism of local rings does not decrease ideal order. -/
theorem localOrder_le_localOrder_map {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (I : Ideal R) (f : R →+* S) [IsLocalHom f] :
    I.localOrder ≤ (I.map f).localOrder := by
  refine ENat.forall_natCast_le_iff_le.mp fun n hn ↦ ?_
  rw [natCast_le_localOrder_iff] at hn ⊢
  calc
    I.map f ≤ (maximalIdeal R ^ n).map f := Ideal.map_mono hn
    _ = (maximalIdeal R).map f ^ n := Ideal.map_pow f _ n
    _ ≤ maximalIdeal S ^ n := Ideal.pow_right_mono (IsLocalRing.map_maximalIdeal_le f) n

/-- A ring equivalence between local rings preserves ideal order. -/
@[simp]
theorem localOrder_map_equiv {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (I : Ideal R) (e : R ≃+* S) :
    (I.map (e : R →+* S)).localOrder = I.localOrder := by
  apply ENat.eq_of_forall_natCast_le_iff
  intro n
  rw [natCast_le_localOrder_iff, natCast_le_localOrder_iff,
    ← IsLocalRing.map_ringEquiv_maximalIdeal e, ← Ideal.map_pow,
    Ideal.map_le_iff_le_comap, Ideal.comap_map_of_bijective _ e.bijective]

section AtPrime

variable {R : Type*} [CommRing R]

/-- The order of an ideal at a prime, computed in the local ring at that prime. -/
noncomputable def orderAt (I : Ideal R) (p : PrimeSpectrum R) : ℕ∞ :=
  (I.map (algebraMap R (Localization.AtPrime p.asIdeal))).localOrder

/-- Localizing the ideal computes its order at a prime. -/
theorem orderAt_def (I : Ideal R) (p : PrimeSpectrum R) :
    I.orderAt p = (I.map (algebraMap R (Localization.AtPrime p.asIdeal))).localOrder := (rfl)

/-- Order thresholds at a prime are exactly containment in powers of the localized
maximal ideal. -/
@[simp]
theorem natCast_le_orderAt_iff (I : Ideal R) (p : PrimeSpectrum R) (n : ℕ) :
    (n : ℕ∞) ≤ I.orderAt p ↔
      I.map (algebraMap R (Localization.AtPrime p.asIdeal)) ≤
        maximalIdeal (Localization.AtPrime p.asIdeal) ^ n :=
  natCast_le_localOrder_iff _ _

/-- An ideal contained in the `n`-th power of a prime has order at least `n` there. -/
theorem natCast_le_orderAt_of_le_pow {I : Ideal R} {p : PrimeSpectrum R} {n : ℕ}
    (h : I ≤ p.asIdeal ^ n) : (n : ℕ∞) ≤ I.orderAt p := by
  rw [natCast_le_orderAt_iff, ← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow]
  exact map_mono h

/-- If the associated graded ring of a prime has no zero divisors, order thresholds at that
prime are given by containment in its ordinary powers. -/
theorem natCast_le_orderAt_iff_of_noZeroDivisors (I : Ideal R) (p : PrimeSpectrum R)
    [NoZeroDivisors p.asIdeal.AssociatedGraded] (n : ℕ) :
    (n : ℕ∞) ≤ I.orderAt p ↔ I ≤ p.asIdeal ^ n := by
  rw [natCast_le_orderAt_iff, ← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow,
    Ideal.map_le_iff_le_comap,
    p.asIdeal.comap_map_pow_eq_of_isLocalization (M := p.asIdeal.primeCompl)
      (fun _ ha ↦ Ideal.mem_primeCompl_iff.mp ha)]

/-- Inclusion reverses orders at every prime. -/
theorem orderAt_anti {I J : Ideal R} (h : I ≤ J) (p : PrimeSpectrum R) :
    J.orderAt p ≤ I.orderAt p :=
  localOrder_anti (map_mono h)

/-- The zero ideal has infinite order at every prime. -/
@[simp]
theorem orderAt_bot (p : PrimeSpectrum R) : (⊥ : Ideal R).orderAt p = ⊤ := by
  simp [orderAt]

/-- The unit ideal has order zero at every prime. -/
@[simp]
theorem orderAt_top (p : PrimeSpectrum R) : (⊤ : Ideal R).orderAt p = 0 := by
  simp [orderAt, map_top]

/-- An ideal has positive order at a prime exactly when it is contained in that prime. -/
@[simp]
theorem one_le_orderAt_iff (I : Ideal R) (p : PrimeSpectrum R) :
    1 ≤ I.orderAt p ↔ I ≤ p.asIdeal := by
  simpa only [Nat.cast_one, pow_one, map_le_iff_le_comap,
    Localization.AtPrime.under_maximalIdeal] using
    natCast_le_orderAt_iff I p 1

/-- Order zero at a prime means that the ideal is not contained in that prime. -/
@[simp]
theorem orderAt_eq_zero_iff (I : Ideal R) (p : PrimeSpectrum R) :
    I.orderAt p = 0 ↔ ¬ I ≤ p.asIdeal := by
  rw [← one_le_orderAt_iff, Order.one_le_iff_ne_zero, not_not]

/-- The order of a sum at a prime is the smaller of the two orders. -/
@[simp]
theorem orderAt_sup (I J : Ideal R) (p : PrimeSpectrum R) :
    (I ⊔ J).orderAt p = min (I.orderAt p) (J.orderAt p) := by
  simp [orderAt, map_sup]

/-- The order at a prime of an ideal generated by a family of ideals is the infimum of their
orders. -/
@[simp]
theorem orderAt_iSup {ι : Sort*} (I : ι → Ideal R) (p : PrimeSpectrum R) :
    (⨆ i, I i).orderAt p = ⨅ i, (I i).orderAt p := by
  simp only [orderAt, map_iSup, localOrder_iSup]

/-- At a prime, generator orders compute the ideal order, including for an empty family. -/
theorem orderAt_span_range {ι : Type*} (f : ι → R) (p : PrimeSpectrum R) :
    (span (Set.range f)).orderAt p = ⨅ i, (span {f i}).orderAt p := by
  rw [span_range_eq_iSup, orderAt_iSup]

/-- Order at a prime is superadditive on products. -/
theorem orderAt_add_le_orderAt_mul (I J : Ideal R) (p : PrimeSpectrum R) :
    I.orderAt p + J.orderAt p ≤ (I * J).orderAt p := by
  simpa only [orderAt, Ideal.map_mul] using localOrder_add_le_localOrder_mul _ _

/-- In a localization at a prime `p` not containing `J`, the factor `J` becomes the unit ideal, so
`I J` and `I` have the same extension. -/
theorem map_mul_of_not_le (I : Ideal R) {J p : Ideal R} [p.IsPrime] (S : Type*) [CommRing S]
    [Algebra R S] [IsLocalization.AtPrime S p] (h : ¬ J ≤ p) :
    (I * J).map (algebraMap R S) = I.map (algebraMap R S) := by
  rw [Ideal.map_mul, IsLocalization.AtPrime.map_eq_top_of_not_le S h, Ideal.mul_top]

/-- At a prime not containing `J`, the factor `J` becomes the unit ideal after localization, so
multiplying by `J` does not change the order. No regularity is needed. -/
theorem orderAt_mul_of_not_le (I : Ideal R) {J : Ideal R} {p : PrimeSpectrum R}
    (h : ¬ J ≤ p.asIdeal) : (I * J).orderAt p = I.orderAt p := by
  rw [orderAt_def, orderAt_def, map_mul_of_not_le I _ h]

/-- At a prime, the `n`-th power of an ideal has at least `n` times its order. -/
theorem nsmul_orderAt_le_orderAt_pow (I : Ideal R) (n : ℕ) (p : PrimeSpectrum R) :
    n • I.orderAt p ≤ (I ^ n).orderAt p := by
  simpa only [orderAt, Ideal.map_pow] using nsmul_localOrder_le_localOrder_pow _ n

/-- At a prime whose local ring has an associated graded ring without zero divisors, for instance
a prime with regular localization, ideal order is multiplicative. -/
@[simp]
theorem orderAt_mul (I J : Ideal R) (p : PrimeSpectrum R)
    [NoZeroDivisors (maximalIdeal (Localization.AtPrime p.asIdeal)).AssociatedGraded] :
    (I * J).orderAt p = I.orderAt p + J.orderAt p := by
  simp only [orderAt_def, Ideal.map_mul, localOrder_mul]

/-- At a prime whose local ring has an associated graded ring without zero divisors, for instance
a prime with regular localization, the `n`-th power of an ideal has exactly `n` times its
order. -/
@[simp]
theorem orderAt_pow (I : Ideal R) (n : ℕ) (p : PrimeSpectrum R)
    [NoZeroDivisors (maximalIdeal (Localization.AtPrime p.asIdeal)).AssociatedGraded] :
    (I ^ n).orderAt p = n • I.orderAt p := by
  simp only [orderAt_def, Ideal.map_pow, localOrder_pow]

/-- At a prime whose local ring has an associated graded ring without zero divisors, for instance
a prime with regular localization, the order of a finite product of ideals is the sum of their
orders. -/
@[simp]
theorem orderAt_prod {ι : Type*} (s : Finset ι) (I : ι → Ideal R) (p : PrimeSpectrum R)
    [NoZeroDivisors (maximalIdeal (Localization.AtPrime p.asIdeal)).AssociatedGraded] :
    (∏ i ∈ s, I i).orderAt p = ∑ i ∈ s, (I i).orderAt p := by
  simp only [orderAt_def, ← Ideal.mapHom_apply, map_prod, localOrder_prod]

/-- At a prime whose local ring has an associated graded ring without zero divisors, for instance
a prime with regular localization, if each `x i` lying in `p` has order one there, the order of
the monomial `∏ i ∈ s, x i ^ e i` at `p` is the sum of the exponents of the `x i` lying in `p`. -/
theorem orderAt_span_singleton_prod_pow {ι : Type*} (s : Finset ι) (x : ι → R) (e : ι → ℕ)
    {p : PrimeSpectrum R} [DecidablePred fun i ↦ x i ∈ p.asIdeal]
    [NoZeroDivisors (maximalIdeal (Localization.AtPrime p.asIdeal)).AssociatedGraded]
    (hx : ∀ i ∈ s, x i ∈ p.asIdeal → (span {x i}).orderAt p = 1) :
    (span {∏ i ∈ s, x i ^ e i}).orderAt p = ∑ i ∈ s with x i ∈ p.asIdeal, (e i : ℕ∞) := by
  rw [← prod_span_singleton, orderAt_prod, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [← span_singleton_pow, orderAt_pow]
  split_ifs with hp
  · rw [hx i hi hp, nsmul_one]
  · rw [(orderAt_eq_zero_iff _ _).2 (by rwa [span_singleton_le_iff_mem]), smul_zero]

end AtPrime

end Ideal
