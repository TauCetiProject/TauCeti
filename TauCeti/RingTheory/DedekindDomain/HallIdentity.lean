/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.Basic
public import TauCeti.RingTheory.QCalculus.Series
import Mathlib.RingTheory.DedekindDomain.Dvr
import TauCeti.Algebra.Category.ModuleCat.FiniteLength.Mass
import TauCeti.RingTheory.Localization.AtPrime.AutCard

/-!
# Hall's identity over a Dedekind domain

Let `P` be a nonzero prime ideal of a Dedekind domain `R` whose residue field `R ⧸ P` has `Q`
elements. The finite `P`-primary modules of length `n` are the modules `∏ i, R ⧸ P ^ μ i`, one for
each partition `μ` of `n`. This file computes the sum of their inverse automorphism counts:

`∑_{μ ⊢ n} 1 / |Aut_R (∏ i, R ⧸ P ^ μ i)| = Q ^ (n choose 2) / ∏_{i=1}^{n} (Q ^ i - 1)`,

which is also `Q⁻ⁿ / (Q⁻¹; Q⁻¹)ₙ`. For `R = ℤ` and `P = (p)` this is P. Hall's identity for abelian
`p`-groups (`TauCeti.FinAbPGroupClass.sum_inv_natCard_addEquiv_toGroup`). For `R = F[X]` over a
finite field `F` and `P = (f)` it is the sum of the inverse orders of the centralizers of the
matrices whose characteristic polynomial is `f ^ n`, one for each similarity class.

The proof passes to the localization of `R` at `P`, a discrete valuation ring with the same residue
field, where the sum is the mass of the modules of length `n` (`ModuleCat.groupoidMass_hasLength`).

## Main results

* `Ideal.sum_inv_natCard_linearEquiv_eq_qPochhammer`, `Ideal.sum_inv_natCard_linearEquiv`: Hall's
  identity at a nonzero prime ideal of a Dedekind domain, in the two forms above.
* `Ideal.mk_sum_inv_natCard_linearEquiv`: the generating series of these sums over `n` is
  `U(Q⁻¹ X)`, where `U = ∑ₙ Xⁿ / (Q⁻¹; Q⁻¹)ₙ`.
* `Irreducible.sum_inv_natCard_linearEquiv`, `Irreducible.mk_sum_inv_natCard_linearEquiv`: the same
  for an irreducible element of a principal ideal domain.

## References

* P. Hall, *A partition formula connected with Abelian groups*, Comment. Math. Helv. 11 (1938),
  126–129.
* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Cambridge University Press, 2012,
  Lemma 1.10.9, the case `R = F[X]`.
* C. Defant, `hasProd_inv_centralizerCount` in
  `EnumerativeCombinatorics/FiniteFieldMatrix/CentralizerCount.lean` of
  [AxiomMath/EnumerativeCombinatorics](https://github.com/AxiomMath/EnumerativeCombinatorics),
  commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa` (Apache-2.0): an earlier formalization of the
  case `R = F[X]`, by the product formula for the automorphism counts and successive Durfee squares.
-/

public section

open Finset TauCeti

namespace Ideal

variable {R : Type*} [CommRing R] [IsDedekindDomain R] (P : Ideal R) [P.IsPrime]
  [Finite (R ⧸ P)]

/-- **Hall's identity** at a nonzero prime ideal `P` of a Dedekind domain `R` whose residue field
has `Q` elements: the modules `∏ i, R ⧸ P ^ μ i`, one for each partition `μ` of `n`, satisfy
`∑ 1 / |Aut| = Q⁻ⁿ / (Q⁻¹; Q⁻¹)ₙ`. -/
theorem sum_inv_natCard_linearEquiv_eq_qPochhammer (hP : P ≠ ⊥) (n : ℕ) :
    ∑ μ : n.Partition, (Nat.card
        ((Π i : Fin μ.parts.toList.length, R ⧸ P ^ μ.parts.toList.get i) ≃ₗ[R]
          Π i : Fin μ.parts.toList.length, R ⧸ P ^ μ.parts.toList.get i) : ℚ)⁻¹ =
      (Nat.card (R ⧸ P) : ℚ)⁻¹ ^ n /
        qPochhammer (Nat.card (R ⧸ P) : ℚ)⁻¹ (Nat.card (R ⧸ P) : ℚ)⁻¹ n := by
  have : P.IsMaximal := IsPrime.isMaximal ‹_› hP
  let O := Localization.AtPrime P
  have : IsDiscreteValuationRing O :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain R hP O
  let e : (R ⧸ P) ≃ IsLocalRing.ResidueField O :=
    (IsLocalization.AtPrime.equivQuotMaximalIdeal P O).toEquiv
  have : Finite (IsLocalRing.ResidueField O) := .of_equiv _ e
  rw [Nat.card_congr e, ← ModuleCat.groupoidMass_hasLength O n,
    ModuleCat.groupoidMass_hasLength_eq_sum_inv_natCard_linearEquiv]
  exact sum_congr rfl fun μ _ ↦ by
    rw [IsLocalization.AtPrime.natCard_linearEquiv_pi_quotient_pow P O]

/-- **Hall's identity** at a nonzero prime ideal `P` of a Dedekind domain `R` whose residue field
has `Q` elements: the modules `∏ i, R ⧸ P ^ μ i`, one for each partition `μ` of `n`, satisfy
`∑ 1 / |Aut| = Q ^ (n choose 2) / ∏_{i=1}^{n} (Q ^ i - 1)`. -/
theorem sum_inv_natCard_linearEquiv (hP : P ≠ ⊥) (n : ℕ) :
    ∑ μ : n.Partition, (Nat.card
        ((Π i : Fin μ.parts.toList.length, R ⧸ P ^ μ.parts.toList.get i) ≃ₗ[R]
          Π i : Fin μ.parts.toList.length, R ⧸ P ^ μ.parts.toList.get i) : ℚ)⁻¹ =
      (Nat.card (R ⧸ P) : ℚ) ^ n.choose 2 /
        ∏ i ∈ range n, ((Nat.card (R ⧸ P) : ℚ) ^ (i + 1) - 1) := by
  rw [P.sum_inv_natCard_linearEquiv_eq_qPochhammer hP]
  have hQ : (Nat.card (R ⧸ P) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  generalize (Nat.card (R ⧸ P) : ℚ) = Q at hQ
  have h := prod_div_pow_sub_one_eq hQ n
  rw [prod_div_distrib, prod_const, card_range] at h
  have hc (m : ℕ) : Q ^ m * Q⁻¹ ^ m = 1 := by rw [← mul_pow, mul_inv_cancel₀ hQ, one_pow]
  calc Q⁻¹ ^ n / qPochhammer Q⁻¹ Q⁻¹ n
      = Q ^ n.choose 2 * Q⁻¹ ^ n.choose 2 * (Q⁻¹ ^ n / qPochhammer Q⁻¹ Q⁻¹ n) := by
        rw [hc, one_mul]
    _ = Q ^ n * Q⁻¹ ^ n * (Q ^ n.choose 2 / ∏ i ∈ range n, (Q ^ (i + 1) - 1)) := by
        linear_combination -(Q ^ n.choose 2 * Q⁻¹ ^ n) * h
    _ = Q ^ n.choose 2 / ∏ i ∈ range n, (Q ^ (i + 1) - 1) := by rw [hc, one_mul]

/-- **The generating series of Hall's identity.** At a nonzero prime ideal `P` of a Dedekind domain
`R` whose residue field has `Q` elements, the sums `∑_{μ ⊢ n} 1 / |Aut (∏ i, R ⧸ P ^ μ i)|` have the
generating series `U(Q⁻¹ X)`, where `U = ∑ₙ Xⁿ / (Q⁻¹; Q⁻¹)ₙ` is the formal reciprocal
`Q⁻¹`-Pochhammer series. -/
theorem mk_sum_inv_natCard_linearEquiv (hP : P ≠ ⊥) :
    PowerSeries.mk (fun n ↦ ∑ μ : n.Partition, (Nat.card
        ((Π i : Fin μ.parts.toList.length, R ⧸ P ^ μ.parts.toList.get i) ≃ₗ[R]
          Π i : Fin μ.parts.toList.length, R ⧸ P ^ μ.parts.toList.get i) : ℚ)⁻¹) =
      PowerSeries.rescale (Nat.card (R ⧸ P) : ℚ)⁻¹
        (qPochhammerInvSeries (Nat.card (R ⧸ P) : ℚ)⁻¹) := by
  ext n
  rw [PowerSeries.coeff_mk, P.sum_inv_natCard_linearEquiv_eq_qPochhammer hP,
    PowerSeries.coeff_rescale, coeff_qPochhammerInvSeries, Ring.inverse_eq_inv', div_eq_mul_inv]

end Ideal

namespace Irreducible

/-- The modules `∏ i, R ⧸ (f ^ e i)` and `∏ i, R ⧸ (f) ^ e i` have the same automorphisms. -/
private theorem natCard_linearEquiv_pi_quotient_span_pow {R : Type*} [CommRing R] (f : R)
    {ι : Type*} (e : ι → ℕ) :
    Nat.card ((Π i, R ⧸ Ideal.span {f ^ e i}) ≃ₗ[R] Π i, R ⧸ Ideal.span {f ^ e i}) =
      Nat.card ((Π i, R ⧸ Ideal.span {f} ^ e i) ≃ₗ[R] Π i, R ⧸ Ideal.span {f} ^ e i) :=
  congrArg (fun I : ι → Ideal R ↦ Nat.card ((Π i, R ⧸ I i) ≃ₗ[R] Π i, R ⧸ I i)) <|
    funext fun i ↦ (Ideal.span_singleton_pow f (e i)).symm

variable {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] {f : R}
  [Finite (R ⧸ Ideal.span {f})]

/-- **Hall's identity over a principal ideal domain.** For an irreducible element `f` whose residue
field `R ⧸ (f)` has `Q` elements, the modules `∏ i, R ⧸ (f ^ μ i)`, one for each partition `μ` of
`n`, satisfy `∑ 1 / |Aut| = Q ^ (n choose 2) / ∏_{i=1}^{n} (Q ^ i - 1)`. -/
theorem sum_inv_natCard_linearEquiv (hf : Irreducible f) (n : ℕ) :
    ∑ μ : n.Partition, (Nat.card
        ((Π i : Fin μ.parts.toList.length, R ⧸ Ideal.span {f ^ μ.parts.toList.get i}) ≃ₗ[R]
          Π i : Fin μ.parts.toList.length, R ⧸ Ideal.span {f ^ μ.parts.toList.get i}) : ℚ)⁻¹ =
      (Nat.card (R ⧸ Ideal.span {f}) : ℚ) ^ n.choose 2 /
        ∏ i ∈ range n, ((Nat.card (R ⧸ Ideal.span {f}) : ℚ) ^ (i + 1) - 1) := by
  have : (Ideal.span {f}).IsPrime := (Ideal.span_singleton_prime hf.ne_zero).mpr hf.prime
  simp only [natCard_linearEquiv_pi_quotient_span_pow]
  exact (Ideal.span {f}).sum_inv_natCard_linearEquiv
    (Ideal.span_singleton_eq_bot.not.mpr hf.ne_zero) n

/-- **The generating series of Hall's identity over a principal ideal domain.** For an irreducible
element `f` whose residue field `R ⧸ (f)` has `Q` elements, the sums
`∑_{μ ⊢ n} 1 / |Aut (∏ i, R ⧸ (f ^ μ i))|` have the generating series `U(Q⁻¹ X)`, where
`U = ∑ₙ Xⁿ / (Q⁻¹; Q⁻¹)ₙ` is the formal reciprocal `Q⁻¹`-Pochhammer series. -/
theorem mk_sum_inv_natCard_linearEquiv (hf : Irreducible f) :
    PowerSeries.mk (fun n ↦ ∑ μ : n.Partition, (Nat.card
        ((Π i : Fin μ.parts.toList.length, R ⧸ Ideal.span {f ^ μ.parts.toList.get i}) ≃ₗ[R]
          Π i : Fin μ.parts.toList.length, R ⧸ Ideal.span {f ^ μ.parts.toList.get i}) : ℚ)⁻¹) =
      PowerSeries.rescale (Nat.card (R ⧸ Ideal.span {f}) : ℚ)⁻¹
        (qPochhammerInvSeries (Nat.card (R ⧸ Ideal.span {f}) : ℚ)⁻¹) := by
  have : (Ideal.span {f}).IsPrime := (Ideal.span_singleton_prime hf.ne_zero).mpr hf.prime
  simp only [natCard_linearEquiv_pi_quotient_span_pow]
  exact (Ideal.span {f}).mk_sum_inv_natCard_linearEquiv
    (Ideal.span_singleton_eq_bot.not.mpr hf.ne_zero)

end Irreducible
