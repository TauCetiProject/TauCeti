/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.Away.Basic
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Topology

import TauCeti.Algebra.Polynomial.RingDivision
import TauCeti.RingTheory.AdjoinRoot.Basic
import TauCeti.RingTheory.Polynomial.Cyclotomic.Basic
import TauCeti.RingTheory.Polynomial.Cyclotomic.Comaximal
import TauCeti.Topology.Algebra.Nonarchimedean.AdicTopology.Basic
import TauCeti.Topology.Algebra.Nonarchimedean.GeometricSeries

/-!
# Units of cyclotomic completions

An element of the cyclotomic completion `R[q]^S` is a unit exactly when its residue modulo `Φ_n`
is a unit for every order `n ∈ S`
(`TauCeti.CycloCompletion.isUnit_iff_forall_isUnit_proj_cyclotomic`): a polynomial representing
the residue modulo an index is then coprime to every cyclotomic factor of the index, hence to the
index, so every residue is a unit. For the image of a polynomial `p`, this says that `p` is
coprime to `Φ_n` for every `n ∈ S` (`TauCeti.CycloCompletion.isUnit_fromPoly_iff_forall_isCoprime`).
Together with
the comaximality of cyclotomic polynomials, this gives Habiro's examples of units:

* `TauCeti.CycloCompletion.isUnit_fromPoly_one_sub_X_iff`: over a nonzero ring, `1 - q` is a unit
  of `R[q]^S` exactly when `S` does not contain one and, for every positive power `p ^ a ∈ S` of a
  prime `p`, the prime `p` is a unit of `R`. Over `ℤ` this says that `S` contains neither one nor a
  prime power.
* `TauCeti.CycloCompletion.isUnit_fromPoly_sum_neg_X_pow`: for odd `m`, the alternating sum
  `∑_{i < m} (-q) ^ i` is a unit of `R[q]^S` whenever every order in `S` is coprime to `2 m`. Its
  cyclotomic factors are the `Φ_{2 d}` for the divisors `d ≠ 1` of `m`
  (`Odd.prod_cyclotomic_two_mul_eq_sum_neg_X_pow`). The order `2 d` has two distinct prime
  factors and is coprime to every order of `S`, so `Φ_{2 d}` is comaximal with every `Φ_n`, `n ∈ S`.

For a finite set `S` of orders, with `Φ_S = ∏_{n ∈ S} Φ_n`, a polynomial `p` is a unit exactly when
it is coprime to `Φ_S` (`TauCeti.CycloCompletion.isUnit_fromPoly_iff_isCoprime_cycloProd`), and its
inverse is an explicit convergent series. If `p b + Φ_S g = 1` then `p⁻¹ = ∑ b (Φ_S g) ^ k` in
`R[q]^S` (`TauCeti.CycloCompletion.hasSum_ringInverse_fromPoly`), and a partial sum gives the
inverse modulo a power of `Φ_S` (`TauCeti.CycloCompletion.proj_ringInverse_fromPoly`). For `a : R`,
the element `a - q` is a unit exactly when every value `Φ_n(a)`, `n ∈ S`, is a unit
(`TauCeti.CycloCompletion.isUnit_fromPoly_C_sub_X_iff`), and for finite `S` its inverse is
`∑ b Φ_S ^ k / Φ_S(a) ^ (k + 1)`, where `b` is the quotient of `Φ_S` by `q - a`
(`TauCeti.CycloCompletion.hasSum_ringInverse_fromPoly_C_sub_X`).

Conversely, a polynomial `p` that is not coprime to `Φ_m` for some order `m ∈ T` is not a unit of
`R[q]^T`. So no ring map from a localization of `R[q]^S` away from `p` to `R[q]^T` keeps `p`
(`TauCeti.CycloCompletion.apply_algebraMap_fromPoly_ne`): inverting such a `p` does not give the
restriction `R[q]^S → R[q]^T`.

## References

* K. Habiro, *Cyclotomic completions of polynomial rings*, Publ. Res. Inst. Math. Sci. **40**
  (2004), 1127–1146, §7.1, Proposition 7.1 and Remark 7.1, pp. 1141–1142.
-/

public section

open Polynomial
open scoped Ring

namespace TauCeti.CycloCompletion

open PolyFamilyLimit

variable {R : Type*} [CommRing R] {S : Set ℕ}

/-- An element of `R[q]^S` is a unit exactly when its residue modulo `Φ_n` is a unit for every order
`n ∈ S`. -/
theorem isUnit_iff_forall_isUnit_proj_cyclotomic {x : CycloCompletion R S} :
    IsUnit x ↔ ∀ n (hn : n ∈ S),
      IsUnit (proj ⟨cyclotomic n R, cyclotomic_mem_cycloIndex hn⟩ x) := by
  refine ⟨fun h n hn ↦ h.map _, fun h ↦ isUnit_iff_forall_isUnit_proj.2 fun f ↦ ?_⟩
  -- The residue of `x` modulo an index `f` is the class of a polynomial `p`. By hypothesis `p` is
  -- coprime to every cyclotomic factor of `f`, hence to `f`.
  obtain ⟨p, hp⟩ := AdjoinRoot.mk_surjective (proj f x)
  rw [← hp, AdjoinRoot.isUnit_mk_iff_isCoprime]
  suffices ∀ g ∈ cycloIndex R S, g ∣ (f : R[X]) → IsCoprime g p from this _ f.property dvd_rfl
  intro g hg
  induction hg using cycloIndex_induction with
  | one => exact fun _ ↦ isCoprime_one_left
  | gen n hn =>
    intro hdvd
    have hn' := h n hn
    rwa [← algHomOfDvd_proj (g := fun f : cycloIndex R S ↦ (f : R[X]))
      (i := ⟨cyclotomic n R, cyclotomic_mem_cycloIndex hn⟩) (j := f) hdvd, ← hp,
      AdjoinRoot.algHomOfDvd_mk, AdjoinRoot.isUnit_mk_iff_isCoprime] at hn'
  | mul g₁ g₂ _ _ ih₁ ih₂ =>
    exact fun hdvd ↦ (ih₁ (dvd_of_mul_right_dvd hdvd)).mul_left (ih₂ (dvd_of_mul_left_dvd hdvd))

/-- Over a nonzero ring, `1 - q` is a unit of `R[q]^S` exactly when `S` does not contain one and,
for every positive power `p ^ a ∈ S` of a prime `p`, the prime `p` is a unit of `R`. Indeed `Φ_n`
and `q - 1 = Φ₁` are coprime exactly when the adjacency index of `n` and one is a unit. -/
theorem isUnit_fromPoly_one_sub_X_iff [Nontrivial R] :
    IsUnit (fromPoly R S (1 - X)) ↔ ∀ n ∈ S, n ≠ 1 ∧ (IsPrimePow n → IsUnit (n.minFac : R)) := by
  rw [isUnit_fromPoly_iff_forall_isCoprime]
  refine forall₂_congr fun n _ ↦ ?_
  rw [← neg_sub, IsCoprime.neg_right_iff, ← cyclotomic_one,
    isCoprime_cyclotomic_iff_isUnit_cycloAdjIndex (.inr one_ne_zero), cycloAdjIndex_comm,
    cycloAdjIndex_one_left]
  split_ifs with h1 hpp
  · simp [h1]
  · simp [h1, hpp]
  · simp [h1, hpp]

/-- For `a : R`, the element `a - q` is a unit of `R[q]^S` exactly when `Φ_n(a)` is a unit for every
order `n ∈ S`. -/
theorem isUnit_fromPoly_C_sub_X_iff {a : R} :
    IsUnit (fromPoly R S (C a - X)) ↔ ∀ n ∈ S, IsUnit ((cyclotomic n R).eval a) := by
  simp_rw [isUnit_fromPoly_iff_forall_isCoprime, ← neg_sub X (C a), IsCoprime.neg_right_iff,
    isCoprime_comm (y := X - C a), isCoprime_X_sub_C_iff_isUnit_eval]

/-- For a finite set `S` of orders, a polynomial `p` is a unit of `R[q]^S` exactly when it is
coprime to `Φ_S = ∏_{n ∈ S} Φ_n`, that is, when `p b + Φ_S g = 1` for some polynomials `b` and `g`.
-/
theorem isUnit_fromPoly_iff_isCoprime_cycloProd (hS : S.Finite) {p : R[X]} :
    IsUnit (fromPoly R S p) ↔ IsCoprime (cycloProd R hS) p := by
  simp [isUnit_fromPoly_iff_forall_isCoprime, cycloProd_def, IsCoprime.prod_left_iff]

/-- **Inverses as convergent series.** Let `S` be a finite set of orders and `Φ_S = ∏_{n ∈ S} Φ_n`.
If `p b + Φ_S g = 1`, then the inverse of `p` in `R[q]^S` is `∑ b (Φ_S g) ^ k`. Such `b` and `g`
exist for every unit `p` (`TauCeti.CycloCompletion.isUnit_fromPoly_iff_isCoprime_cycloProd`). -/
theorem hasSum_ringInverse_fromPoly (hS : S.Finite) {p b g : R[X]}
    (h : p * b + cycloProd R hS * g = 1) :
    HasSum (fun k : ℕ ↦ fromPoly R S (b * (cycloProd R hS * g) ^ k)) (fromPoly R S p)⁻¹ʳ := by
  have ht : IsTopologicallyNilpotent (fromPoly R S (cycloProd R hS * g)) := by
    rw [map_mul]
    exact ((isAdic_span_cycloProd hS).isTopologicallyNilpotent_of_mem
      (Ideal.mem_span_singleton_self _)).mul_right _
  have hp : fromPoly R S p * fromPoly R S b = 1 - fromPoly R S (cycloProd R hS * g) := by
    rw [← map_mul, eq_sub_of_add_eq h, map_sub, map_one]
  simpa only [map_mul, map_pow] using ht.hasSum_ringInverse_of_mul_eq_one_sub
    (isUnit_of_mul_isUnit_left (hp ▸ ht.isUnit_one_sub)) hp

/-- If `p` is a unit of `R[q]^S` and `p b + f g = 1` for an index `f`, then modulo `f ^ K` the
inverse of `p` is the finite sum `∑_{k < K} b (f g) ^ k`. -/
theorem proj_ringInverse_fromPoly {p b f g : R[X]} (hp : IsUnit (fromPoly R S p))
    (hf : f ∈ cycloIndex R S) (h : p * b + f * g = 1) (K : ℕ) :
    proj (⟨f ^ K, pow_mem hf K⟩ : cycloIndex R S) (fromPoly R S p)⁻¹ʳ =
      AdjoinRoot.mk _ (∑ k ∈ Finset.range K, b * (f * g) ^ k) := by
  have hinv := congrArg (proj (⟨f ^ K, pow_mem hf K⟩ : cycloIndex R S))
    (Ring.inverse_mul_cancel _ hp)
  rw [map_mul, map_one, proj_fromPoly] at hinv
  refine left_inv_eq_right_inv hinv ?_
  rw [← map_mul, ← Finset.mul_sum, ← mul_assoc, eq_sub_of_add_eq h, mul_neg_geom_sum, mul_pow,
    map_sub, map_one, map_mul, AdjoinRoot.mk_self, zero_mul, sub_zero]

/-- **The inverse of `a - q`.** Let `S` be a finite set of orders and `Φ_S = ∏_{n ∈ S} Φ_n`. If
`Φ_S(a)` is a unit `u`, then the inverse of `a - q` in `R[q]^S` is `∑ b Φ_S ^ k / u ^ (k + 1)`,
where `b` is the quotient of `Φ_S` by `q - a`. -/
theorem hasSum_ringInverse_fromPoly_C_sub_X (hS : S.Finite) {a : R} {u : Rˣ}
    (hu : (cycloProd R hS).eval a = u) :
    HasSum (fun k : ℕ ↦ fromPoly R S
        (C (↑u⁻¹ ^ (k + 1) : R) * (cycloProd R hS /ₘ (X - C a)) * cycloProd R hS ^ k))
      (fromPoly R S (C a - X))⁻¹ʳ := by
  have hC : C (u : R) * C (↑u⁻¹ : R) = 1 := by rw [← C_mul, u.mul_inv, C_1]
  have hdiv := X_sub_C_mul_divByMonic_eq_sub_modByMonic (cycloProd R hS) a
  rw [modByMonic_X_sub_C_eq_C_eval, hu] at hdiv
  convert hasSum_ringInverse_fromPoly hS (p := C a - X)
    (b := C (↑u⁻¹ : R) * (cycloProd R hS /ₘ (X - C a))) (g := C (↑u⁻¹ : R)) ?_ using 3 with k
  · rw [C_pow]
    ring
  · linear_combination hC - C (↑u⁻¹ : R) * hdiv

/-- For odd `m`, the alternating sum `∑_{i < m} (-q) ^ i` is a unit of `R[q]^S` whenever every
order in `S` is coprime to `2 m`. -/
theorem isUnit_fromPoly_sum_neg_X_pow {m : ℕ} (hm : Odd m) (hS : ∀ n ∈ S, n.Coprime (2 * m)) :
    IsUnit (fromPoly R S (∑ i ∈ Finset.range m, (-X) ^ i)) := by
  rw [← hm.prod_cyclotomic_two_mul_eq_sum_neg_X_pow, isUnit_fromPoly_iff_forall_isCoprime]
  refine fun n hn ↦ IsCoprime.prod_right fun d hd ↦ isCoprime_cyclotomic_of_cycloAdjIndex_eq_one ?_
  obtain ⟨hd1, hdm, -⟩ : d ≠ 1 ∧ d ∣ m ∧ m ≠ 0 := by simpa using hd
  rcases eq_or_ne n 1 with rfl | hn1
  · -- `2 d` is not a prime power: `2` and the least prime factor of the odd `d > 1` divide it.
    have hpp : ¬IsPrimePow (2 * d) := fun hpp ↦ by
      obtain ⟨p, -, huniq⟩ := isPrimePow_iff_unique_prime_dvd.1 hpp
      have h2 := huniq 2 ⟨Nat.prime_two, dvd_mul_right 2 d⟩
      have hq := huniq d.minFac ⟨Nat.minFac_prime hd1, (Nat.minFac_dvd d).mul_left 2⟩
      exact Nat.not_even_iff_odd.2 (hm.of_dvd_nat hdm)
        (even_iff_two_dvd.2 (h2.trans hq.symm ▸ Nat.minFac_dvd d))
    simp [cycloAdjIndex_one_left, hpp, show 2 * d ≠ 1 by omega]
  · exact cycloAdjIndex_eq_one_of_coprime
      (Nat.Coprime.coprime_dvd_right (mul_dvd_mul_left 2 hdm) (hS n hn)) hn1 (by omega)

/-- If some order `m ∈ T` has `Φ_m` not coprime to the polynomial `p`, then no ring map from a
localization `L` of `R[q]^S` away from `p` to `R[q]^T` keeps `p`: `p` is a unit of `L` but not of
`R[q]^T`. -/
theorem apply_algebraMap_fromPoly_ne {T : Set ℕ} {L : Type*} [CommRing L]
    [Algebra (CycloCompletion R S) L] {p : R[X]} [IsLocalization.Away (fromPoly R S p) L]
    {m : ℕ} (hm : m ∈ T) (h : ¬IsCoprime (cyclotomic m R) p) (f : L →+* CycloCompletion R T) :
    f (algebraMap _ L (fromPoly R S p)) ≠ fromPoly R T p :=
  fun hf ↦ h <| isUnit_fromPoly_iff_forall_isCoprime.1
    (hf ▸ (IsLocalization.Away.algebraMap_isUnit (fromPoly R S p)).map f) m hm

end TauCeti.CycloCompletion
