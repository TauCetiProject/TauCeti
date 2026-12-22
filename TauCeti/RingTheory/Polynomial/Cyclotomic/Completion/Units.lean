/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.Away.Basic
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Basic

import TauCeti.RingTheory.AdjoinRoot.Basic
import TauCeti.RingTheory.Polynomial.Cyclotomic.Basic
import TauCeti.RingTheory.Polynomial.Cyclotomic.Comaximal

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
