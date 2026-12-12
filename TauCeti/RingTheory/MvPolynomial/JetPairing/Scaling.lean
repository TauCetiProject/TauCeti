/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.JetPairing.Basic
public import TauCeti.RingTheory.MvPowerSeries.Derivative
public import Mathlib.Algebra.Regular.Defs

/-!
# Jets with a common scale in the logarithmic derivatives

An iterated derivative of a series with logarithmic derivatives of the form `c A + B`
has a common scalar factor `c` for each differentiation. Reducing the normalized multiplier
where the inverse scale vanishes retains exactly the product of the leading terms `A`.
Evaluating the jet on a monomial in a disjoint block of variables recovers the coefficient
with the product of the factorials of the derivative orders.

The normalized jet calculation adapts `New.exists_pderiv_mul_eq_smul` and
`New.exists_jet_mul_prod_X` from
[`Couplings.lean`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Derivatives/Sharpness/Couplings.lean#L119-L164)
in `grh-lean` (Apache 2.0, copyright 2026 Anthropic, PBC).
-/

public section

open Finset
namespace MvPowerSeries

variable {R K k Y ι : Type*} [CommSemiring R] [CommSemiring K] [CommSemiring k]
  (f : R →+* K) (r : R →+* k) {t : R} {c : K}

private theorem exists_normalized_pderiv {G : MvPowerSeries Y K} {A B : MvPowerSeries Y R}
    (ht : r t = 0) (hc : c * f t = 1) {y : Y}
    (hG : pderiv y G = (c • A.map f + B.map f) * G) (g : MvPowerSeries Y R) :
    ∃ g' : MvPowerSeries Y R, pderiv y (g.map f * G) = c • (g'.map f * G) ∧
      g'.map r = g.map r * A.map r := by
  let g' := g * A + C t * (pderiv y g + g * B)
  refine ⟨g', ?_, by simp [g', ht]⟩
  have hct : (C c : MvPowerSeries Y K) * C (f t) = 1 := by
    rw [← map_mul, hc, map_one]
  simp only [g', Derivation.leibniz, hG, pderiv_map, map_add, map_mul, map_C, smul_eq_C_mul]
  calc
    _ = (C c * C (f t) * ((pderiv y g).map f + g.map f * B.map f) +
        C c * (g.map f * A.map f)) * G := by rw [hct]; ring
    _ = _ := by ring

/-- If the logarithmic derivatives have common scale `c` and integral correction terms, and
the inverse scale reduces to zero, then an iterated jet factors by the corresponding power
of `c`. The remaining multiplier reduces to the product of the leading logarithmic derivatives. -/
theorem exists_normalized_jet_mul_prod_X
    (ht : r t = 0) (hc : c * f t = 1) {G : MvPowerSeries Y K} (y : ι → Y)
    (A : ι → MvPowerSeries Y R)
    (s : Finset ι)
    (hG : ∀ i ∈ s, ∃ B : MvPowerSeries Y R, pderiv (y i) G = (c • (A i).map f + B.map f) * G) :
    ∃ g : MvPowerSeries Y R, g.map r = ∏ i ∈ s, (A i).map r ∧
      ∀ q : MvPolynomial Y K, MvPolynomial.jetPairing (q * ∏ i ∈ s, MvPolynomial.X (y i)) G =
        c ^ s.card * MvPolynomial.jetPairing q (g.map f * G) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨1, by simp, by simp⟩
  | cons i s hi ih =>
    obtain ⟨g, hgr, hj⟩ := ih fun j hj ↦ hG j (Finset.mem_cons_of_mem hj)
    obtain ⟨B, hB⟩ := hG i (Finset.mem_cons_self ..)
    obtain ⟨g', hd, hr⟩ := exists_normalized_pderiv f r ht hc hB g
    refine ⟨g', by rw [hr, hgr, Finset.prod_cons, mul_comm], fun q ↦ ?_⟩
    rw [Finset.prod_cons, ← mul_assoc, hj, MvPolynomial.jetPairing_mul_X, hd, map_smul,
      card_cons, pow_succ, smul_eq_mul, mul_assoc]

end MvPowerSeries

open Finsupp Finset MvPolynomial Function
namespace MvPowerSeries

variable {X I K : Type*} [CommSemiring K]

/-- Read the selected two-block coefficient from the jet pairing. -/
theorem factorial_mul_coeff_of_jetPairing_mul_prod_X
    (s : Finset I) (y : I → X) (α : X →₀ ℕ)
    (hα : IsLeftRegular (α.prod fun _ n ↦ (n.factorial : K))) (c : K)
    (G V : MvPowerSeries (X × Fin 2) K)
    (hj : let q := MvPolynomial.monomial (α.embDomain (Embedding.sectL X (0 : Fin 2))) (1 : K)
      jetPairing (q * ∏ i ∈ s, MvPolynomial.X (y i, (1 : Fin 2))) G = c * jetPairing q V) :
    let β := ∑ i ∈ s, single (y i) 1
    (β.prod fun _ n ↦ (n.factorial : K)) *
        coeff (α.embDomain (Embedding.sectL X (0 : Fin 2)) + β.embDomain (Embedding.sectL X 1)) G =
      c * coeff α (killCompl (Embedding.sectL X 0) V) := by
  classical
  intro β
  let e₀ := Embedding.sectL X (0 : Fin 2)
  let e₁ := Embedding.sectL X (1 : Fin 2)
  have hm : ∏ i ∈ s, MvPolynomial.X (y i, (1 : Fin 2)) =
      MvPolynomial.monomial (β.embDomain e₁) (1 : K) := by
    simp [β, Finsupp.embDomain_eq_mapDomain, Finsupp.mapDomain_finsetSum,
      MvPolynomial.monomial_sum_one, e₁, MvPolynomial.X]
  have hd : Disjoint (α.embDomain e₀).support (β.embDomain e₁).support := by
    simp only [support_embDomain, Finset.disjoint_left, Finset.mem_map]
    rintro _ ⟨a, _, rfl⟩ ⟨b, _, hb⟩
    exact absurd (congrArg Prod.snd hb) (by decide : (1 : Fin 2) ≠ 0)
  dsimp only at hj
  rw [hm, MvPolynomial.monomial_mul_monomial, one_mul, jetPairing_monomial, jetPairing_monomial,
    prod_add_index_of_disjoint hd, Finsupp.prod_embDomain, Finsupp.prod_embDomain] at hj
  apply hα
  rw [coeff_killCompl]
  simpa only [one_mul, mul_one, mul_assoc, mul_left_comm, mul_comm] using hj

end MvPowerSeries
