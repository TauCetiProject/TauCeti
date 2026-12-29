/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Henselian
public import TauCeti.RingTheory.FormalGroup.LubinTate.DivisionField
import TauCeti.RingTheory.Henselian.Integral
import TauCeti.RingTheory.Henselian.Newton
import TauCeti.RingTheory.LocalRing.MaximalIdeal.Generator
import TauCeti.RingTheory.LocalRing.ResidueField.Quotient

/-!
# Lubin–Tate division fields of congruent uniformizers

Let `O` be a complete discrete valuation ring with maximal ideal `𝔪` and residue field of
cardinality `q`, and `K` a field over `O`, for instance the fraction field of `O`. The `m`-th
Lubin–Tate division field `K_{π,m}` depends on the uniformizer `π`. This file proves that it depends
only on `π` modulo `𝔪 ^ (m + 1)`: if `ϖ ≡ π mod 𝔪 ^ (m + 1)`, then `K_{ϖ,m} = K_{π,m}`
(`TauCeti.IsLubinTatePolynomial.divisionField_eq_divisionField_of_sub_mem`).

As the division fields do not depend on the Lubin–Tate polynomial, one may take `X ^ q + π X` and
`X ^ q + ϖ X`. Let `t` be a root of the `m`-th iterate of the first and not of the `(m - 1)`-st. The
integral closure `B` of `O` in `K(t)` is a Henselian local ring. In `B` one finds a root `t'` close
to `t` of the `m`-th iterate of the second polynomial, again not a root of the `(m - 1)`-st, by
solving the equations `x ^ q + ϖ x = c` step by step with Newton's lemma. So `K(t') ⊆ K(t)`, that
is, `K_{ϖ,m} ⊆ K_{π,m}`, and the other inclusion follows by exchanging `π` and `ϖ`.

## Main results

* `TauCeti.IsLubinTatePolynomial.divisionField_eq_divisionField_of_sub_mem`: congruent uniformizers
  have the same division fields.

## References

* J. Lubin and J. Tate, *Formal complex multiplication in local fields*, Ann. of Math. 81
  (1965), 380–387.
-/

public section

open Polynomial IsLocalRing IntermediateField

namespace TauCeti

/-! ### Approximating torsion points -/

section Approximation

variable {B : Type*} [CommRing B] [HenselianLocalRing B] {q : ℕ} {a b : B}

/-- Newton's lemma for the equation `x ^ q + b x = c`: an approximate solution `t` in the maximal
ideal, with error in `b ^ (k + 2) 𝔪`, is congruent to a solution modulo `b ^ (k + 1) 𝔪`. -/
private theorem exists_pow_add_mul_eq (hq : 2 ≤ q) (hbq : b ∣ (q : B)) {k : ℕ} {t c e : B}
    (ht : t ∈ maximalIdeal B) (he : e ∈ maximalIdeal B)
    (h : t ^ q + b * t - c = b ^ (k + 2) * e) :
    ∃ t' : B, t' ^ q + b * t' = c ∧ ∃ e' ∈ maximalIdeal B, t' - t = b ^ (k + 1) * e' := by
  obtain ⟨r, hr⟩ := hbq
  -- The derivative at `t` is `b` times the unit `v`.
  obtain ⟨v, hv⟩ : IsUnit (1 + r * t ^ (q - 1)) := by
    simpa using isUnit_one_sub_self_of_mem_nonunits _ <|
      neg_mem (Ideal.mul_mem_left _ r (Ideal.pow_mem_of_mem _ ht _ (by lia : 0 < q - 1)))
  have hd : (X ^ q + C b * X - C c).derivative.eval t = b * v := by
    simp [hv, hr, derivative_X_pow]
    ring
  obtain ⟨s, -, hs⟩ := HenselianRing.exists_isRoot_add_mul_of_eval_eq_mul (J := maximalIdeal B)
    (f := X ^ q + C b * X - C c) (a := t) (c := b ^ k * (↑v⁻¹ ^ 2 * e))
    (Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ he)) <| by
      rw [hd]
      simp only [eval_sub, eval_add, eval_pow, eval_X, eval_mul, eval_C, h]
      linear_combination (-b ^ (k + 2) * e * (v * ↑v⁻¹ + 1)) * v.mul_inv
  rw [hd] at hs
  refine ⟨_, by simpa [IsRoot, sub_eq_zero] using hs, ↑v⁻¹ * e * s,
    Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ he), ?_⟩
  linear_combination (b ^ (k + 1) * ↑v⁻¹ * e * s) * v.mul_inv

/-- Let `b ≡ a mod b ^ (m + 1)` and `j < m`. A root `t` of exact level `j + 1` for `x ^ q + a x`
is congruent modulo `b ^ (m - j) 𝔪` to a root of exact level `j + 1` for `x ^ q + b x`. -/
private theorem exists_iterate_pow_add_mul_eq_zero [IsDomain B] (hq : 2 ≤ q) (hb₀ : b ≠ 0)
    (hb : b ∈ maximalIdeal B) (hbq : b ∣ (q : B)) {m : ℕ} (hab : b ^ (m + 1) ∣ b - a) {j : ℕ}
    (hj : j < m) {t : B} (ht : t ∈ maximalIdeal B) (h : (fun x ↦ x ^ q + a * x)^[j + 1] t = 0)
    (h' : (fun x ↦ x ^ q + a * x)^[j] t ≠ 0) :
    ∃ t' : B, (fun x ↦ x ^ q + b * x)^[j + 1] t' = 0 ∧ (fun x ↦ x ^ q + b * x)^[j] t' ≠ 0 ∧
      ∃ e ∈ maximalIdeal B, t' - t = b ^ (m - j) * e := by
  obtain ⟨d, hd⟩ := hab
  induction j generalizing t with
  | zero =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
    rw [zero_add, Function.iterate_one] at h
    obtain ⟨t', ht', e, he, hte⟩ := exists_pow_add_mul_eq (k := m) (c := 0) hq hbq ht
      (Ideal.mul_mem_left _ d ht) (by linear_combination h + t * hd)
    refine ⟨t', ht', ?_, e, he, hte⟩
    rintro rfl
    -- If `t' = 0` then `b` divides `t`, but `t ^ (q - 1) = -a` is `b` times a unit.
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hq
    have ht₀ : t ^ (n + 1) + a = 0 := (mul_eq_zero.mp
      (by linear_combination h : t * (t ^ (n + 1) + a) = 0)).resolve_left h'
    have hu : b * (1 - (b ^ (m + 1) * d - b ^ n * (b ^ m * -e) ^ (n + 1))) = 0 := by
      have hte' : t = b * (b ^ m * -e) := by linear_combination -hte
      rw [hte', mul_pow] at ht₀
      linear_combination ht₀ + hd
    refine (isUnit_one_sub_self_of_mem_nonunits _ ?_).ne_zero
      ((mul_eq_zero.mp hu).resolve_left hb₀)
    exact Ideal.sub_mem _ (Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ hb _ m.succ_pos))
      (Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _
        (Ideal.mul_mem_left _ _ (neg_mem he)) _ n.succ_pos))
  | succ j ih =>
    rw [Function.iterate_succ_apply] at h h'
    have hs : t ^ q + a * t ∈ maximalIdeal B :=
      add_mem (Ideal.pow_mem_of_mem _ ht _ (by lia)) (Ideal.mul_mem_left _ _ ht)
    obtain ⟨s', hs', hs'', e, he, hse⟩ := ih (by lia) hs h h'
    obtain ⟨k, hk⟩ : ∃ k, m = k + 2 + j := ⟨m - 2 - j, by lia⟩
    rw [show m - j = k + 2 by lia] at hse
    obtain ⟨t', ht', e', he', hte⟩ := exists_pow_add_mul_eq (k := k) (c := s')
      (e := b ^ (j + 1) * d * t - e) hq hbq ht (sub_mem (Ideal.mul_mem_left _ _ ht) he) (by
        rw [hk] at hd
        linear_combination t * hd - hse)
    refine ⟨t', ?_, ?_, e', he', by rwa [show m - (j + 1) = k + 1 by lia]⟩ <;>
      rwa [Function.iterate_succ_apply, ht']

/-- A root of an iterate of `X ^ q + a X` with `a` in the maximal ideal is in the maximal
ideal. -/
private theorem mem_maximalIdeal_of_iterate_eq_zero (ha : a ∈ maximalIdeal B) {j : ℕ}
    {t : B} (h : (fun x ↦ x ^ q + a * x)^[j] t = 0) : t ∈ maximalIdeal B := by
  induction j generalizing t with
  | zero =>
    rw [Function.iterate_zero_apply] at h
    exact h ▸ zero_mem _
  | succ j ih =>
    rw [Function.iterate_succ_apply] at h
    exact (maximalIdeal.isMaximal B).isPrime.mem_of_pow_mem q <|
      (Ideal.add_mem_iff_left _ (Ideal.mul_mem_right t _ ha)).mp (ih h)

end Approximation

/-! ### Division fields -/

namespace IsLubinTatePolynomial

open LubinTate

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (maximalIdeal O) O] {π ϖ : O} {f g : O[X]} (K : Type*) {L : Type*} [Field K]
  [Algebra O K] [Field L] [Algebra O L] [Algebra K L] [IsScalarTower O K L]

/-- If `ϖ ≡ π mod 𝔪 ^ (m + 2)` and `t` is a root of exact level `m + 1` for `X ^ q + π X`, then
`K(t)` contains a root of exact level `m + 1` for `X ^ q + ϖ X`. -/
private theorem exists_mem_adjoin_simple (hπ : Irreducible π) (hϖ : Irreducible ϖ)
    (hq : 2 ≤ Nat.card (ResidueField O)) {m : ℕ} (h : ϖ - π ∈ maximalIdeal O ^ (m + 2)) {t : L}
    (ht : aeval t ((uniformizerPolynomial π (Nat.card (ResidueField O))).comp^[m + 1] X) = 0)
    (ht' : aeval t ((uniformizerPolynomial π (Nat.card (ResidueField O))).comp^[m] X) ≠ 0) :
    ∃ t' ∈ K⟮t⟯,
      aeval t' ((uniformizerPolynomial ϖ (Nat.card (ResidueField O))).comp^[m + 1] X) = 0 ∧
      aeval t' ((uniformizerPolynomial ϖ (Nat.card (ResidueField O))).comp^[m] X) ≠ 0 := by
  let B := integralClosure O K⟮t⟯
  have : FaithfulSMul O L := (isLubinTatePolynomial_uniformizerPolynomial hπ.not_isUnit
    hq).faithfulSMul_of_aeval_iterate_ne_zero ht ht'
  have : FaithfulSMul O K := .tower_bot O K L
  have : FaithfulSMul O K⟮t⟯ := .trans O K _
  have : IsLocalHom (algebraMap O B) := Algebra.IsIntegral.isLocalHom O B
  have hmem {a : O} (ha : Irreducible a) : algebraMap O B a ∈ maximalIdeal B := by
    rw [mem_maximalIdeal, map_mem_nonunits_iff]
    exact ha.not_isUnit
  have hdvd : algebraMap O B ϖ ∣ (Nat.card (ResidueField O) : B) :=
    algebraMap_dvd_natCard_residueField hϖ.maximalIdeal_eq.le
  set q := Nat.card (ResidueField O)
  rw [← hϖ.span_pow_eq_maximalIdeal_pow, Ideal.mem_span_singleton] at h
  let ψ : B →ₐ[O] L := (K⟮t⟯.val.restrictScalars O).comp B.val
  -- `ψ` is by definition the composite of the two inclusions.
  have hψ_apply (x : B) : ψ x = ((x : K⟮t⟯) : L) := rfl
  have hψ : Function.Injective ψ := fun x y h ↦ by
    rwa [hψ_apply, hψ_apply, Subtype.coe_inj, Subtype.coe_inj] at h
  obtain ⟨s, hs⟩ : ∃ s : B, ψ s = t :=
    ⟨⟨AdjoinSimple.gen K t, (isIntegral_algHom_iff (K⟮t⟯.val.restrictScalars O)
      Subtype.val_injective).mp ⟨_, ((isLubinTatePolynomial_uniformizerPolynomial
        hπ.not_isUnit hq).isMonicOfDegree_iterate (m + 1)).monic, ht⟩⟩, hψ_apply _⟩
  -- On `B`, the iterates are iterates of the function `x ↦ x ^ q + a x`.
  have hψ_iff (a : O) (n : ℕ) (x : B) :
      aeval (ψ x) ((uniformizerPolynomial a q).comp^[n] X) = 0 ↔
        (fun x ↦ x ^ q + algebraMap O B a * x)^[n] x = 0 := by
    rw [aeval_algHom_apply, map_eq_zero_iff ψ hψ, aeval_def, iterate_comp_eval₂, eval₂_X]
    simp [uniformizerPolynomial_def]
  rw [← hs, hψ_iff] at ht
  rw [← hs, Ne, hψ_iff] at ht'
  obtain ⟨s', hs', hs'', -⟩ := exists_iterate_pow_add_mul_eq_zero hq
    ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective O B)).mpr hϖ.ne_zero) (hmem hϖ)
    hdvd (by simpa using map_dvd (algebraMap O B) h)
    m.lt_succ_self (mem_maximalIdeal_of_iterate_eq_zero (hmem hπ) ht) ht ht'
  exact ⟨ψ s', hψ_apply s' ▸ (s' : K⟮t⟯).property, (hψ_iff ϖ _ s').mpr hs',
    (hψ_iff ϖ _ s').not.mpr hs''⟩

/-- The division fields of level `m + 1` for `X ^ q + π X` and `X ^ q + ϖ X` agree if `L` contains a
root of exact level `m + 1` for the first. -/
private theorem divisionField_uniformizerPolynomial_eq_of_ne_zero (hπ : Irreducible π)
    (hϖ : Irreducible ϖ) (hq : 2 ≤ Nat.card (ResidueField O)) {m : ℕ}
    (h : ϖ - π ∈ maximalIdeal O ^ (m + 2)) {t : L}
    (ht : aeval t ((uniformizerPolynomial π (Nat.card (ResidueField O))).comp^[m + 1] X) = 0)
    (ht' : aeval t ((uniformizerPolynomial π (Nat.card (ResidueField O))).comp^[m] X) ≠ 0) :
    divisionField K L (uniformizerPolynomial π (Nat.card (ResidueField O))) (m + 1) =
      divisionField K L (uniformizerPolynomial ϖ (Nat.card (ResidueField O))) (m + 1) := by
  have hf := isLubinTatePolynomial_uniformizerPolynomial hπ.not_isUnit hq
  have hg := isLubinTatePolynomial_uniformizerPolynomial hϖ.not_isUnit hq
  obtain ⟨t', hmem, hs, hs'⟩ := exists_mem_adjoin_simple K hπ hϖ hq h ht ht'
  obtain ⟨t'', hmem', hr, hr'⟩ :=
    exists_mem_adjoin_simple K hϖ hπ hq (sub_mem_comm_iff.mp h) hs hs'
  rw [hg.divisionField_eq_adjoin_simple K hϖ hs hs']
  apply le_antisymm
  · rw [hf.divisionField_eq_adjoin_simple K hπ hr hr']
    exact adjoin_simple_le_iff.mpr hmem'
  · rw [hf.divisionField_eq_adjoin_simple K hπ ht ht']
    exact adjoin_simple_le_iff.mpr hmem

/-- **Congruent uniformizers have the same division fields.** If `f` and `g` are Lubin–Tate
polynomials for `π` and `ϖ`, where `π` is a uniformizer and `ϖ ≡ π mod 𝔪 ^ (m + 1)`, then their
`m`-th division fields in any extension `L/K` are equal. -/
theorem divisionField_eq_divisionField_of_sub_mem (hπ : Irreducible π)
    (hf : IsLubinTatePolynomial π (Nat.card (ResidueField O)) f)
    (hg : IsLubinTatePolynomial ϖ (Nat.card (ResidueField O)) g) {m : ℕ}
    (h : ϖ - π ∈ maximalIdeal O ^ (m + 1)) : divisionField K L f m = divisionField K L g m := by
  induction m with
  | zero => simp
  | succ m ih =>
    -- As `ϖ ≡ π mod 𝔪 ^ 2`, also `ϖ` is a uniformizer.
    have h2 : ϖ - π ∈ maximalIdeal O ^ 2 := Ideal.pow_le_pow_right (by lia) h
    have hϖ : Irreducible ϖ := by
      rw [IsDiscreteValuationRing.irreducible_iff_uniformizer]
      refine (IsLocalRing.span_singleton_eq_maximalIdeal_of_notMem_sq hπ.maximalIdeal_eq ?_ ?_).symm
      · exact (Submodule.sub_mem_iff_left _ ((mem_maximalIdeal π).mpr hπ.not_isUnit)).mp
          (Ideal.pow_le_self two_ne_zero h2)
      · exact fun hϖ ↦ hπ.notMem_maximalIdeal_sq ((Submodule.sub_mem_iff_right _ hϖ).mp h2)
    have hq := hf.two_le hπ.not_isUnit
    have hf' := isLubinTatePolynomial_uniformizerPolynomial hπ.not_isUnit hq
    have hg' := isLubinTatePolynomial_uniformizerPolynomial hϖ.not_isUnit hq
    rw [hf.divisionField_eq_divisionField K L hπ hf', hg.divisionField_eq_divisionField K L hϖ hg']
    -- If `L` has a primitive root of level `m + 1` for one of the two, use the previous lemma.
    by_cases H : ∃ t : L,
        aeval t ((uniformizerPolynomial π (Nat.card (ResidueField O))).comp^[m + 1] X) = 0 ∧
        aeval t ((uniformizerPolynomial π (Nat.card (ResidueField O))).comp^[m] X) ≠ 0
    · obtain ⟨t, ht, ht'⟩ := H
      exact divisionField_uniformizerPolynomial_eq_of_ne_zero K hπ hϖ hq h ht ht'
    by_cases H' : ∃ t : L,
        aeval t ((uniformizerPolynomial ϖ (Nat.card (ResidueField O))).comp^[m + 1] X) = 0 ∧
        aeval t ((uniformizerPolynomial ϖ (Nat.card (ResidueField O))).comp^[m] X) ≠ 0
    · obtain ⟨t, ht, ht'⟩ := H'
      exact (divisionField_uniformizerPolynomial_eq_of_ne_zero K hϖ hπ hq
        (sub_mem_comm_iff.mp h) ht ht').symm
    -- Otherwise both division fields already occur at level `m`.
    push Not at H H'
    rw [hf'.divisionField_succ_eq_of_forall K H, hg'.divisionField_succ_eq_of_forall K H',
      hf'.divisionField_eq_divisionField K L hπ hf, hg'.divisionField_eq_divisionField K L hϖ hg]
    exact ih (Ideal.pow_le_pow_right (Nat.le_succ _) h)

end IsLubinTatePolynomial

end TauCeti
