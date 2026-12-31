/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.RingTheory.PowerSeries.WellKnown
public import Mathlib.RingTheory.PrincipalIdealDomain
public import TauCeti.RingTheory.Polynomial.Monic.Irreducible
public import TauCeti.RingTheory.Polynomial.Monic.OfCoeff.Basic
public import TauCeti.RingTheory.Polynomial.Monic.Squarefree
public import TauCeti.RingTheory.PowerSeries.Expand
import TauCeti.FieldTheory.Finite.Irreducible.Count
import TauCeti.NumberTheory.Divisors
import TauCeti.RingTheory.Polynomial.Factors
import TauCeti.RingTheory.Polynomial.Monic.Factorization
import TauCeti.RingTheory.Polynomial.Monic.Multiplicative
import TauCeti.RingTheory.PowerSeries.Binomial.Basic
import TauCeti.RingTheory.PowerSeries.EulerTransform
import TauCeti.RingTheory.PowerSeries.Rescale
import TauCeti.Topology.Algebra.InfiniteSum.Sigma

/-!
# Euler products over the monic irreducible polynomials

Over a finite field, weighting a monic squarefree polynomial with `k` irreducible factors
by `c ^ k` gives the generating series `∏_P (1 + c X ^ deg P)`, indexed by the monic
irreducibles. Each coefficient only uses prime polynomials up to that degree. This is the
first Euler product in the proof of Lemma 7.4 of T. Browning and W. Sawin, *A geometric
version of the circle method*, Ann. of Math. 191 (2020). Gauss’s formula for the number
of irreducibles in each degree and the integral cyclotomic identity give the ordinary
Euler product and all its integer powers.

A family `c f k`, for `f` a monic irreducible polynomial and `k` a natural number, with `c f 0 = 1`,
defines the function `p ↦ ∏_f c f (v_f(p))` of monic polynomials, where `v_f(p)` is the multiplicity
of `f` in `p` (see `TauCeti.RingTheory.Polynomial.Monic.Multiplicative`). Its generating series is
the Euler product
`∑_{p monic} (∏_f c f (v_f(p))) X ^ deg p = ∏_f ∑_k c f k X ^ (k deg f)`, for every topology on the
coefficients.

## Main results

* `TauCeti.hasProd_weightedSquarefreeSeries`: the product `∏_P (1 + c X ^ deg P)`.
* `TauCeti.hasProd_expand_invOneSubPow_monicIrreducible`: the integer powers of the ordinary Euler
  product.
* `TauCeti.Polynomial.hasProd_expand_monicIrreducible`: the Euler product of a function given by
  local factors.
-/

public section

open Finset PowerSeries UniqueFactorizationMonoid
open scoped ArithmeticFunction.Moebius PowerSeries.WithPiTopology

namespace TauCeti

open _root_.TauCeti.Polynomial (MonicIrreducible)

/-- The coefficient of degree `m` sums `c ^ k` over the monic squarefree polynomials of degree
`m`, with `k` the number of monic irreducible factors. Normalization preserves this count. -/
noncomputable def weightedSquarefreeSeries (F : Type*) [Field F] [Finite F]
    {R : Type*} [Semiring R] (c : R) : R⟦X⟧ :=
  PowerSeries.mk fun m ↦
    ∑ f ∈ (Polynomial.finite_monicSquarefreePolysOfDegree F m).toFinset,
      c ^ (factors f).card

/-- The degree-`m` coefficient is the finite weighted sum over monic squarefree polynomials. -/
@[simp]
theorem coeff_weightedSquarefreeSeries (F : Type*) [Field F] [Finite F]
    {R : Type*} [Semiring R] (c : R) (m : ℕ) :
    coeff m (weightedSquarefreeSeries F c) =
      ∑ f ∈ (Polynomial.finite_monicSquarefreePolysOfDegree F m).toFinset,
        c ^ (factors f).card := by
  rw [weightedSquarefreeSeries, coeff_mk]

variable {F : Type*} [Field F]

section Weighted

private theorem weightedSum_eq_sum_powerset [Finite F] {R : Type*} [Semiring R]
    (c : R) (m : ℕ) :
    (∑ s ∈ ((finite_monicIrreducible_natDegree_le F m).toFinset.powerset.filter
      fun s : Finset (MonicIrreducible F) ↦ ∑ p ∈ s, (p : Polynomial F).natDegree = m),
      c ^ s.card) =
    ∑ f ∈ (Polynomial.finite_monicSquarefreePolysOfDegree F m).toFinset,
      c ^ (factors f).card := by
  classical
  have hfac (s : Finset (MonicIrreducible F)) :
      (∏ p ∈ s, (p : Polynomial F)).Monic ∧ Squarefree (∏ p ∈ s, (p : Polynomial F)) ∧
        normalizedFactors (∏ p ∈ s, (p : Polynomial F)) = s.val.map Subtype.val := by
    simp only [Finset.prod_eq_multiset_prod]
    exact Polynomial.monic_squarefree_normalizedFactors_prod
      (fun _ hp ↦ by obtain ⟨p, _, rfl⟩ := Multiset.mem_map.mp hp; exact p.property.1)
      (fun _ hp ↦ by obtain ⟨p, _, rfl⟩ := Multiset.mem_map.mp hp; exact p.property.2)
      (s.nodup.map Subtype.val_injective)
  refine sum_bij (fun s _ ↦ ∏ p ∈ s, (p : Polynomial F)) ?_ ?_ ?_ ?_
  · intro s hs
    refine (Set.Finite.mem_toFinset _).mpr (Polynomial.mem_monicSquarefreePolysOfDegree_iff.mpr
      ⟨(hfac s).1, (hfac s).2.1, ?_⟩)
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun p _ ↦ p.property.1), (mem_filter.mp hs).2]
  · intro a _ b _ hab
    have he := congrArg normalizedFactors hab
    rw [(hfac a).2.2, (hfac b).2.2] at he
    exact Finset.val_injective (Multiset.map_injective Subtype.val_injective he)
  · intro f hf
    obtain ⟨hm, hsf, hd⟩ := Polynomial.mem_monicSquarefreePolysOfDegree_iff.mp
      ((Set.Finite.mem_toFinset _).mp hf)
    let s := (finite_monicIrreducible_natDegree_le F m).toFinset.filter
      fun p : MonicIrreducible F ↦ (p : Polynomial F) ∈ normalizedFactors f
    have hmap : s.map (Function.Embedding.subtype _) = (normalizedFactors f).toFinset := by
      ext p
      simp only [s, mem_map, mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
        Function.Embedding.subtype_apply, Multiset.mem_toFinset]
      refine ⟨fun ⟨q, hq, he⟩ ↦ he ▸ hq.2, fun hp ↦ ?_⟩
      refine ⟨⟨p, hm.monic_of_mem_normalizedFactors hp,
        irreducible_of_normalized_factor p hp⟩, ⟨?_, hp⟩, rfl⟩
      exact hd ▸ Polynomial.natDegree_le_of_dvd (dvd_of_mem_normalizedFactors hp) hm.ne_zero
    refine ⟨s, mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _), ?_⟩, ?_⟩
    · simpa only [sum_map, Function.Embedding.subtype_apply] using
        (congrArg (fun t : Finset (Polynomial F) ↦ ∑ p ∈ t, p.natDegree) hmap).trans
          ((Polynomial.sum_natDegree_toFinset_normalizedFactors hsf).trans hd)
    · simpa only [prod_map, Function.Embedding.subtype_apply] using
        (congrArg (fun t : Finset (Polynomial F) ↦ ∏ p ∈ t, p) hmap).trans
          (hm.prod_toFinset_normalizedFactors_of_squarefree hsf)
  · intro s _
    have hcard := congrArg Multiset.card (hfac s).2.2
    simp only [normalizedFactors, Multiset.card_map] at hcard
    rw [hcard, Finset.card_def]

/-- The weighted generating series is the coefficientwise product of
`1 + c X ^ p.natDegree` over all monic irreducible polynomials `p`. -/
theorem hasProd_weightedSquarefreeSeries (F : Type*) [Field F] [Finite F]
    {R : Type*} [CommSemiring R] [TopologicalSpace R] (c : R) :
    HasProd (fun p : {p : Polynomial F // p.Monic ∧ Irreducible p} ↦
      1 + C c * X ^ (p : Polynomial F).natDegree) (weightedSquarefreeSeries F c) := by
  classical
  rw [HasProd, WithPiTopology.tendsto_iff_coeff_tendsto]
  refine fun m ↦ tendsto_atTop_of_eventually_const
    (i₀ := (finite_monicIrreducible_natDegree_le F m).toFinset) fun s hs ↦ ?_
  rw [coeff_weightedSquarefreeSeries, ← weightedSum_eq_sum_powerset, prod_one_add, map_sum]
  simp only [Finset.prod_mul_distrib, Finset.prod_const, ← map_pow, Finset.prod_pow_eq_pow_sum,
    coeff_C_mul_X_pow, Finset.sum_filter, eq_comm (a := m)]
  symm
  refine Finset.sum_subset (powerset_mono.mpr hs) fun t _ ht ↦ ?_
  have hnot : ¬ t ⊆ (finite_monicIrreducible_natDegree_le F m).toFinset := by
    simpa only [mem_powerset] using ht
  obtain ⟨p, hpt, hp⟩ := Finset.not_subset.mp hnot
  have hdeg : m < (p : Polynomial F).natDegree := by
    simpa only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_le] using hp
  have hlt : m < ∑ q ∈ t, (q : Polynomial F).natDegree :=
    lt_of_lt_of_le hdeg (Finset.single_le_sum
      (f := fun q : MonicIrreducible F ↦ (q : Polynomial F).natDegree)
      (fun q _ ↦ Nat.zero_le _) hpt)
  simp [ne_of_gt hlt]

end Weighted

private def monicIrreducibleDegree (p : MonicIrreducible F) : ℕ+ :=
  ⟨_, p.property.2.natDegree_pos⟩

private theorem neg_moebius_div_eq_neg_ncard [Finite F] (r : ℕ+) :
    -(∑ d ∈ (r : ℕ).divisors, μ d * (Nat.card F : ℤ) ^ ((r : ℕ) / d)) / (r : ℤ) =
      -((Polynomial.monicIrreduciblesOfDegree F r).ncard : ℤ) := by
  have h := Polynomial.natCast_mul_ncard_monicIrreduciblesOfDegree (K := F) (r : ℕ)
  rw [Nat.sum_divisors_apply_div_left _ fun a b ↦ μ a * (Nat.card F : ℤ) ^ b] at h
  rw [← h, ← mul_neg, Int.mul_ediv_cancel_left _ (by exact_mod_cast r.ne_zero)]

private theorem natCard_monicIrreducibleDegree_fiber (r : ℕ+) :
    Nat.card (monicIrreducibleDegree (F := F) ⁻¹' {r}) =
      (Polynomial.monicIrreduciblesOfDegree F r).ncard := by
  rw [Nat.card_coe_set_eq, ← ncard_setOf_monicIrreducible_natDegree_eq]
  congr 1
  ext p
  rw [Set.mem_preimage, Set.mem_singleton_iff, ← PNat.coe_inj, monicIrreducibleDegree, PNat.mk_coe,
    Set.mem_ofPred_eq]

private theorem multipliable_monicIrreducible_one_sub_X_pow [Finite F] :
    Multipliable (fun p : MonicIrreducible F ↦
      (1 - X ^ (p : Polynomial F).natDegree : ℤ⟦X⟧)) := by
  let d : MonicIrreducible F → ℕ+ := monicIrreducibleDegree
  have hexpand (p : MonicIrreducible F) :
      expand (d p) (d p).ne_zero (1 - X : ℤ⟦X⟧) = 1 - X ^ (p : Polynomial F).natDegree := by
    rw [map_sub, map_one, expand_X]
    rfl
  have h := multipliable_expand (m := d) (finite_monicIrreducible_natDegree_le F)
    (f := fun _ ↦ (1 - X : ℤ⟦X⟧)) (fun _ ↦ by simp)
  simp only [hexpand] at h
  exact h

/-- The Euler product `∏_P (1 - X ^ deg P) = 1 - q X` with integer coefficients. -/
private theorem hasProd_monicIrreducible_one_sub_X_pow_int [Finite F] :
    HasProd (fun p : MonicIrreducible F ↦ 1 - X ^ (p : Polynomial F).natDegree)
      (1 - C (Nat.card F : ℤ) * X) := by
  let g : MonicIrreducible F → ℤ⟦X⟧ := fun p ↦ 1 - X ^ (p : Polynomial F).natDegree
  have hp : Multipliable g := multipliable_monicIrreducible_one_sub_X_pow
  have h' : HasProd (fun r : ℕ+ ↦ expand r r.ne_zero
      (↑(invOneSubPow ℤ 1 ^
        (-((Polynomial.monicIrreduciblesOfDegree F r).ncard : ℤ))) : ℤ⟦X⟧))
      (1 - C (Nat.card F : ℤ) * X) := by
    exact (hasProd_expand_invOneSubPow_zpow_one_sub_C_mul_X (Nat.card F : ℤ)).congr_fun
      fun r ↦ by rw [neg_moebius_div_eq_neg_ncard (F := F) r]
  have hfib (r : ℕ+) : (monicIrreducibleDegree (F := F) ⁻¹' {r}).Finite :=
    (finite_monicIrreducible_natDegree_le F r).subset fun p hp ↦
      (congrArg PNat.val (Set.mem_singleton_iff.mp hp)).le
  have hf : HasProd (fun r : ℕ+ ↦ expand r r.ne_zero
      (↑(invOneSubPow ℤ 1 ^
        (-((Polynomial.monicIrreduciblesOfDegree F r).ncard : ℤ))) : ℤ⟦X⟧)) (∏' p, g p) :=
    (hp.hasProd.pow_natCard_fiber (F := fun r : ℕ+ ↦ (1 - X ^ (r : ℕ) : ℤ⟦X⟧)) hfib).congr_fun
      fun r ↦ by rw [expand_invOneSubPow_zpow_neg_natCast, natCard_monicIrreducibleDegree_fiber]
  have he : (∏' p, g p) = 1 - C (Nat.card F : ℤ) * X := hf.unique h'
  exact he ▸ hp.hasProd

/-- The Euler product `∏_P (1 - X ^ deg P) = 1 - q X` over the monic irreducibles of a finite field
with `q` elements, the reciprocal of the generating series of the monic polynomials. The
coefficients lie in any commutative ring, with any topology. -/
theorem hasProd_monicIrreducible_one_sub_X_pow [Finite F] (R : Type*) [CommRing R]
    [TopologicalSpace R] :
    HasProd (fun p : MonicIrreducible F ↦ (1 - X ^ (p : Polynomial F).natDegree : R⟦X⟧))
      (1 - C (Nat.card F : R) * X) := by
  simpa [Function.comp_def] using (hasProd_monicIrreducible_one_sub_X_pow_int (F := F)).map
    (PowerSeries.map (Int.castRingHom R))
    (WithPiTopology.continuous_map continuous_of_discreteTopology)

/-- The ordinary Euler product over the monic irreducibles of a finite field, raised to any
integer power. Every factor is expanded at its degree, and the product is the corresponding
power of the geometric series in `q X`, with `q` the cardinality of the field. -/
theorem hasProd_expand_invOneSubPow_monicIrreducible [Finite F] (k : ℤ) :
    HasProd (fun p : {p : Polynomial F // p.Monic ∧ Irreducible p} ↦
      expand (p : Polynomial F).natDegree p.property.2.natDegree_pos.ne'
        (↑(invOneSubPow ℤ 1 ^ k) : ℤ⟦X⟧))
      (rescale (Nat.card F : ℤ) ↑(invOneSubPow ℤ 1 ^ k)) := by
  let d : MonicIrreducible F → ℕ+ := monicIrreducibleDegree
  let u := Units.map (rescale (Nat.card F : ℤ)).toMonoidHom (invOneSubPow ℤ 1)
  have hu :
      (↑(u ^ k) : ℤ⟦X⟧) = rescale (Nat.card F : ℤ) ↑(invOneSubPow ℤ 1 ^ k) := by
    simp only [u, ← map_zpow, Units.coe_map]
    rfl
  rw [← hu]
  have huinv : (↑u⁻¹ : ℤ⟦X⟧) = 1 - C (Nat.card F : ℤ) * X := by
    simp [u, rescale_X]
  have hneg : HasProd (fun p ↦ expand (d p) (d p).ne_zero (↑(invOneSubPow ℤ 1)⁻¹ : ℤ⟦X⟧))
      (↑u⁻¹ : ℤ⟦X⟧) := by
    simpa [d, monicIrreducibleDegree, invOneSubPow_inv_eq_one_sub_pow, expand_X, huinv] using
      hasProd_monicIrreducible_one_sub_X_pow (F := F) ℤ
  -- The inverse factors also converge, and their product inverts the ordinary Euler product.
  have hm := multipliable_expand (m := d) (finite_monicIrreducible_natDegree_le F)
    (f := fun _ ↦ (↑(invOneSubPow ℤ 1) : ℤ⟦X⟧))
    (fun _ ↦ by simpa using constantCoeff_invOneSubPow_zpow (R := ℤ) 1)
  have hmul := hm.hasProd.mul hneg
  have hone :
      (∏' p, expand (d p) (d p).ne_zero ↑(invOneSubPow ℤ 1)) * (↑u⁻¹ : ℤ⟦X⟧) = 1 := by
    exact hmul.unique (hasProd_one.congr_fun fun p ↦ by
      rw [← map_mul, Units.mul_inv, map_one])
  have hpos : HasProd (fun p ↦ expand (d p) (d p).ne_zero (↑(invOneSubPow ℤ 1) : ℤ⟦X⟧))
      (↑u : ℤ⟦X⟧) := by
    have h := congrArg (fun x : ℤ⟦X⟧ ↦ x * u) hone
    have h' : (∏' p, expand (d p) (d p).ne_zero ↑(invOneSubPow ℤ 1)) = (↑u : ℤ⟦X⟧) :=
      by simpa [mul_assoc] using h
    exact h' ▸ hm.hasProd
  cases k with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val, map_pow]
    exact (hpos.pow n).congr_fun fun _ ↦ rfl
  | negSucc n =>
    simp only [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val, map_pow]
    exact (hneg.pow (n + 1)).congr_fun fun _ ↦ rfl

end TauCeti

namespace TauCeti.Polynomial

open _root_.Polynomial

/-- **The Euler product of a multiplicative function of monic polynomials.** Over a finite field,
let `G f` be a power series with constant coefficient `1` for every monic irreducible polynomial
`f`. Then `∏_f (G f)(X ^ deg f)` converges coefficientwise, for every topology on the coefficients,
and the coefficient of `X ^ n` in the product is the sum over the monic polynomials `p` of degree
`n` of `∏_f [X ^ v_f(p)] (G f)`, with `v_f(p)` the multiplicity of `f` in `p`. -/
theorem hasProd_expand_monicIrreducible {F R : Type*} [Field F] [Finite F] [CommRing R]
    [TopologicalSpace R] {G : MonicIrreducible F → PowerSeries R}
    (hG : ∀ f, PowerSeries.constantCoeff (G f) = 1) :
    HasProd (fun f : MonicIrreducible F ↦
        PowerSeries.expand f.val.natDegree f.property.2.natDegree_pos.ne' (G f))
      (PowerSeries.mk fun n ↦ ∑ p ∈ monicsOfDegree F n,
        ∏ᶠ f : MonicIrreducible F, PowerSeries.coeff (multiplicity f.val p) (G f)) := by
  classical
  let m (f : MonicIrreducible F) : ℕ+ := ⟨f.val.natDegree, f.property.2.natDegree_pos⟩
  have hm (n : ℕ) : {f | (m f : ℕ) ≤ n}.Finite := finite_monicIrreducible_natDegree_le F n
  have hG0 (f : MonicIrreducible F) : PowerSeries.coeff 0 (G f) = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hG]
  have hsupp {n : ℕ} {t : MonicIrreducible F →₀ ℕ} :
      t ∈ (hm n).toFinset.weightedFinsuppAntidiag m n ↔
        (t.prod fun g k ↦ g.val ^ k).natDegree = n := by
    rw [mem_weightedFinsuppAntidiag_iff_weight_eq fun f hf ↦ (hm n).mem_toFinset.mpr hf,
      natDegree_finsuppMonicFactorization, Finsupp.weight_apply]
    simp only [smul_eq_mul, mul_comm, m, PNat.mk_coe]
  suffices h : (PowerSeries.mk fun n ↦ ∑ p ∈ monicsOfDegree F n,
      ∏ᶠ f : MonicIrreducible F, PowerSeries.coeff (multiplicity f.val p) (G f)) =
        PowerSeries.mk fun n ↦ PowerSeries.coeff n
          (∏ f ∈ (hm n).toFinset, PowerSeries.expand (m f) (m f).ne_zero (G f)) by
    rw [h]
    exact PowerSeries.hasProd_expand hm hG
  ext n
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_prod_expand]
  symm
  refine sum_bij (fun t _ ↦ t.prod fun g k ↦ g.val ^ k) (fun t ht ↦ ?_)
    (fun t _ u _ h ↦ finsupp_prod_pow_injective h) (fun p hp ↦ ?_) fun t ht ↦ ?_
  · rw [mem_monicsOfDegree]
    exact ⟨t.monic_prod_pow, hsupp.mp ht⟩
  · obtain ⟨hp, hn⟩ := mem_monicsOfDegree.mp hp
    obtain ⟨t, rfl⟩ := hp.exists_finsupp_prod_pow_eq
    exact ⟨t, hsupp.mpr hn, rfl⟩
  · rw [finprod_multiplicity_finsupp_prod_pow (c := fun f k ↦ PowerSeries.coeff k (G f)) hG0]
    exact (Finsupp.prod_of_support_subset t (mem_weightedFinsuppAntidiag.mp ht).1
      (fun f k ↦ PowerSeries.coeff k (G f)) fun f _ ↦ hG0 f).symm

end TauCeti.Polynomial
