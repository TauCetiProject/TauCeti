/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Basic
import TauCeti.Algebra.BigOperators.FinsumAntidiagonal
import TauCeti.Algebra.Group.Submonoid.PositiveDegree
import TauCeti.Data.Set.Finite
import TauCeti.RingTheory.MvPowerSeries.Inverse
import TauCeti.RingTheory.PowerSeries.Basic

/-!
# Level sums of multivariate power series

An additive map `L : (σ →₀ ℕ) →+ ℤ` grades the exponents of a power series `F` in the variables
`σ` by their *level* `L d`. This file studies the sums of the coefficients of `F` over the exponents
of each level. If `F` has finitely many exponents below each level, these sums are the coefficients
of the Laurent series obtained from `F` by the specialization `x^d ↦ λ^(L d)`. The levels of the
variables may be zero or negative, so this is not a substitution into arbitrary power series. For
real-valued weights, the same finiteness condition defines the Novikov series
`TauCeti.NovikovSeries`; here it is a condition on a given multivariate power series.

Multiplying `F` by `1 - x^β` multiplies this Laurent series by `1 - λ^(L β)`. For `L β > 0` the
finiteness condition holds for `F (1 - x^β)` exactly when it holds for `F`. Hence if
`F ∏ₖ (1 - x^(βₖ))` is a polynomial for finitely many `βₖ` of positive level, then `F` satisfies the
finiteness condition, and its specialization has the denominator `∏ₖ (1 - λ^(L βₖ))`. The result is
stated for the part in degrees `r ≥ 0` of the specialization, which is a power series.

## Main definitions

* `MvPowerSeries.levelSum F L r`: the sum of the coefficients of `F` over the exponents of level
  `r`.
* `MvPowerSeries.HasFiniteSublevels F L`: the condition that `F` has finitely many exponents below
  each level.

## Main results

* `MvPowerSeries.HasFiniteSublevels.mul`: the finiteness condition is preserved by products.
* `MvPowerSeries.levelSum_mul_monomial`: multiplication by `x^β` shifts the level sums by `L β`.
* `MvPowerSeries.hasFiniteSublevels_mul_prod_one_sub_monomial_iff`: multiplication by factors
  `1 - x^β` with `L β > 0` does not affect the finiteness condition.
* `MvPowerSeries.exists_mk_levelSum_mul_prod_eq_coe`: if `F ∏ₖ (1 - x^(βₖ))` is a polynomial, then
  the series of the level sums of `F` in degrees `r ≥ 0` multiplied by `∏ₖ (1 - λ^(L βₖ))` is a
  polynomial, where a factor with `L βₖ ≤ 0` is understood to be `0`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, 2nd ed., Cambridge University Press, 2012,
  §4.5.
* C. Defant, the repository `AxiomMath/EnumerativeCombinatorics`
  (<https://github.com/AxiomMath/EnumerativeCombinatorics>), commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, Apache-2.0. Its file
  `EnumerativeCombinatorics/Polyhedral/LevelSpecialization.lean` proves the specialization of the
  generating function of a subset of a monoid along a positive grading, over `ℤ`
  (`exists_levelSpec_presentation`). The proof here shares its comparison of the series after
  multiplication by `x^β`, applies to arbitrary coefficients, and removes the factors one at a time.
-/

public section

open Finset Function Polynomial

namespace MvPowerSeries

variable {R σ : Type*} {L : (σ →₀ ℕ) →+ ℤ}

section Semiring

variable [Semiring R] {F G : MvPowerSeries σ R}

/-- The sum of the coefficients of `F` over the exponents of level `r`. It is `0` if infinitely many
of these coefficients are nonzero. -/
noncomputable def levelSum (F : MvPowerSeries σ R) (L : (σ →₀ ℕ) →+ ℤ) (r : ℤ) : R :=
  ∑ᶠ d, if L d = r then coeff d F else 0

theorem levelSum_def (F : MvPowerSeries σ R) (L : (σ →₀ ℕ) →+ ℤ) (r : ℤ) :
    F.levelSum L r = ∑ᶠ d, if L d = r then coeff d F else 0 :=
  (rfl)

/-- The condition that `F` has finitely many exponents below each level. -/
def HasFiniteSublevels (F : MvPowerSeries σ R) (L : (σ →₀ ℕ) →+ ℤ) : Prop :=
  ∀ r : ℤ, {d | coeff d F ≠ 0 ∧ L d ≤ r}.Finite

theorem hasFiniteSublevels_def :
    F.HasFiniteSublevels L ↔ ∀ r : ℤ, {d | coeff d F ≠ 0 ∧ L d ≤ r}.Finite :=
  Iff.rfl

/-- The sums defining the level sums are finite under the finiteness condition. -/
theorem HasFiniteSublevels.hasFiniteSupport (hF : F.HasFiniteSublevels L) (r : ℤ) :
    (fun d => if L d = r then coeff d F else 0).HasFiniteSupport :=
  (hF r).subset fun d hd => by
    simp only [mem_support, ne_eq, ite_eq_right_iff, not_forall] at hd
    exact ⟨hd.2, hd.1.le⟩

@[simp]
theorem levelSum_zero (r : ℤ) : (0 : MvPowerSeries σ R).levelSum L r = 0 := by
  simp [levelSum_def]

@[simp]
theorem levelSum_monomial (d : σ →₀ ℕ) (c : R) (r : ℤ) :
    (monomial d c).levelSum L r = if L d = r then c else 0 := by
  classical
  rw [levelSum_def, finsum_eq_single _ d fun e he => by simp [coeff_monomial, he]]
  simp

theorem HasFiniteSublevels.add (hF : F.HasFiniteSublevels L) (hG : G.HasFiniteSublevels L) :
    (F + G).HasFiniteSublevels L := fun r =>
  ((hF r).union (hG r)).subset fun d ⟨hd, hdr⟩ => by
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, hdr, and_true, not_or, not_not] at h
    exact hd (by rw [map_add, h.1, h.2, add_zero])

theorem levelSum_add (hF : F.HasFiniteSublevels L) (hG : G.HasFiniteSublevels L) (r : ℤ) :
    (F + G).levelSum L r = F.levelSum L r + G.levelSum L r := by
  simp only [levelSum_def, ← finsum_add_distrib (hF.hasFiniteSupport r) (hG.hasFiniteSupport r)]
  exact finsum_congr fun d => by split_ifs <;> simp

/-- The finiteness condition is preserved by products. -/
theorem HasFiniteSublevels.mul (hF : F.HasFiniteSublevels L) (hG : G.HasFiniteSublevels L) :
    (F * G).HasFiniteSublevels L := by
  classical
  intro r
  refine ((Set.Finite.setOf_and_add_lt (fun C => (hF C).subset fun d hd => ⟨hd.1, hd.2.le⟩)
    (fun C => (hG C).subset fun d hd => ⟨hd.1, hd.2.le⟩) (r + 1)).image
      fun z => z.1 + z.2).subset fun d ⟨hd, hdr⟩ => ?_
  rw [coeff_mul] at hd
  obtain ⟨z, hz, hne⟩ := exists_ne_zero_of_sum_ne_zero hd
  obtain rfl := mem_antidiagonal.1 hz
  rw [map_add] at hdr
  exact ⟨z, ⟨⟨left_ne_zero_of_mul hne, right_ne_zero_of_mul hne⟩, by lia⟩, rfl⟩

@[simp]
theorem hasFiniteSublevels_monomial (d : σ →₀ ℕ) (c : R) : (monomial d c).HasFiniteSublevels L :=
  fun _ => (Set.finite_singleton d).subset fun _ he => eq_of_coeff_monomial_ne_zero he.1

/-- Multiplication by `x^β` shifts the level sums by the level of `β`. -/
@[simp]
theorem levelSum_mul_monomial (F : MvPowerSeries σ R) (β : σ →₀ ℕ) (r : ℤ) :
    (F * monomial β 1).levelSum L r = F.levelSum L (r - L β) := by
  classical
  rw [levelSum_def, levelSum_def,
    ← TauCeti.finsum_ite_le_tsub (fun e => if L e = r - L β then coeff e F else 0) β]
  refine finsum_congr fun d => ?_
  by_cases hβ : β ≤ d
  · obtain ⟨e, rfl⟩ := exists_add_of_le hβ
    simp [coeff_mul_monomial, eq_sub_iff_add_eq']
  · simp [coeff_mul_monomial, hβ]

end Semiring

/-- A polynomial has only finitely many exponents. -/
@[simp]
theorem hasFiniteSublevels_coe [CommSemiring R] (P : MvPolynomial σ R) :
    (P : MvPowerSeries σ R).HasFiniteSublevels L := fun _ =>
  P.support.finite_toSet.subset fun d hd => by
    simpa [MvPolynomial.coeff_coe, MvPolynomial.mem_support_iff] using hd.1

section Ring

variable [Ring R] {F G : MvPowerSeries σ R}

@[simp]
theorem hasFiniteSublevels_neg : (-F).HasFiniteSublevels L ↔ F.HasFiniteSublevels L := by
  simp [hasFiniteSublevels_def]

@[simp]
theorem levelSum_neg (F : MvPowerSeries σ R) (L : (σ →₀ ℕ) →+ ℤ) (r : ℤ) :
    (-F).levelSum L r = -F.levelSum L r := by
  simp only [levelSum_def, ← finsum_neg_distrib]
  exact finsum_congr fun d => by split_ifs <;> simp

theorem HasFiniteSublevels.sub (hF : F.HasFiniteSublevels L) (hG : G.HasFiniteSublevels L) :
    (F - G).HasFiniteSublevels L :=
  sub_eq_add_neg F G ▸ hF.add (hasFiniteSublevels_neg.2 hG)

theorem levelSum_sub (hF : F.HasFiniteSublevels L) (hG : G.HasFiniteSublevels L) (r : ℤ) :
    (F - G).levelSum L r = F.levelSum L r - G.levelSum L r := by
  rw [sub_eq_add_neg, levelSum_add hF (hasFiniteSublevels_neg.2 hG), levelSum_neg, sub_eq_add_neg]

/-- Multiplication by `1 - x^β`, for `β` of positive level, does not affect whether a power series
has finitely many exponents below each level. -/
theorem hasFiniteSublevels_mul_one_sub_monomial_iff {β : σ →₀ ℕ} (hβ : 0 < L β) :
    (F * (1 - monomial β 1)).HasFiniteSublevels L ↔ F.HasFiniteSublevels L := by
  classical
  refine ⟨fun h => ?_, fun h => by simpa [mul_sub] using h.sub (h.mul (by simp))⟩
  have hβ0 : β ≠ 0 := by
    rintro rfl
    simp at hβ
  -- The inverse `g` of `1 - x^β` is the sum of the monomials `x^(k β)`.
  let g : MvPowerSeries σ R := fun u => if u ∈ AddSubmonoid.multiples β then 1 else 0
  have hg (u) : coeff u g = if u ∈ AddSubmonoid.multiples β then 1 else 0 := coeff_apply _ _
  have hpos : ∀ u ∈ AddSubmonoid.multiples β, u ≠ 0 → 0 < L u := by
    rintro _ ⟨k, rfl⟩ hk
    have hk0 : k ≠ 0 := by
      rintro rfl
      simp at hk
    simpa using nsmul_pos hβ hk0
  have hgL : g.HasFiniteSublevels L := fun r =>
    ((AddSubmonoid.multiples_fg β).finite_degree_le L hpos r.toNat).subset fun u ⟨hu, hur⟩ =>
      ⟨by_contra fun h => hu (by rw [hg, ite_eq_right h]), hur.trans r.self_le_toNat⟩
  have hF : F * (1 - monomial β 1) * g = F := by
    have hcomm : Commute g (1 - monomial β 1) :=
      (Commute.one_right g).sub_right ((commute_monomial g).2 fun _ => Commute.one_right _)
    rw [mul_assoc, ← hcomm.eq, (mul_one_sub_monomial_eq_one_iff hβ0).2 hg, mul_one]
  exact hF ▸ h.mul hgL

/-- Let `F` have finitely many exponents below each level. Multiplication by `1 - x^β`, for `β` of
level at least `0`, multiplies the series of the level sums in degrees `r ≥ 0` by `1 - λ^(L β)`, up
to a polynomial: the exponents `d` of `F` with `L d < 0 ≤ L (d + β)` contribute to finitely many
coefficients. -/
theorem HasFiniteSublevels.exists_mk_levelSum_mul_one_sub_X_pow_eq_add_coe
    (hF : F.HasFiniteSublevels L) {β : σ →₀ ℕ} (hβ : 0 ≤ L β) :
    ∃ Q : R[X], (PowerSeries.mk fun r : ℕ => F.levelSum L r) * (1 - PowerSeries.X ^ (L β).toNat) =
      (PowerSeries.mk fun r : ℕ => (F * (1 - monomial β 1)).levelSum L r) +
        (Q : PowerSeries R) := by
  have hsub (r : ℤ) :
      (F * (1 - monomial β 1)).levelSum L r = F.levelSum L r - F.levelSum L (r - L β) := by
    rw [mul_sub, mul_one, levelSum_sub hF (hF.mul (by simp)), levelSum_mul_monomial]
  obtain ⟨Q, -, hQ⟩ := PowerSeries.exists_degree_lt_coe_eq (d₀ := (L β).toNat)
    ((PowerSeries.mk fun r : ℕ => F.levelSum L r) * (1 - PowerSeries.X ^ (L β).toNat) -
      PowerSeries.mk fun r : ℕ => (F * (1 - monomial β 1)).levelSum L r)
    fun r hr => by
      have hrβ : ((r - (L β).toNat : ℕ) : ℤ) = r - L β := by lia
      rw [mul_sub, mul_one, map_sub, map_sub, PowerSeries.coeff_mul_X_pow', ite_eq_left hr]
      simp only [PowerSeries.coeff_mk, hsub, hrβ, sub_self]
  exact ⟨Q, by rw [hQ, add_sub_cancel]⟩

end Ring

section CommRing

variable [CommRing R] {F : MvPowerSeries σ R}

/-- Multiplication by finitely many factors `1 - x^(βₖ)`, for `βₖ` of positive level, does not
affect whether a power series has finitely many exponents below each level. -/
theorem hasFiniteSublevels_mul_prod_one_sub_monomial_iff {κ : Type*} {C : Finset κ}
    {β : κ → σ →₀ ℕ} (hβ : ∀ k ∈ C, 0 < L (β k)) :
    (F * ∏ k ∈ C, (1 - monomial (β k) 1)).HasFiniteSublevels L ↔ F.HasFiniteSublevels L := by
  classical
  induction C using Finset.induction_on generalizing F with
  | empty => simp
  | insert k C hk ih =>
    rw [forall_mem_insert] at hβ
    rw [prod_insert hk, ← mul_assoc, ih hβ.2, hasFiniteSublevels_mul_one_sub_monomial_iff hβ.1]

/-- **Specialization of denominators**: if `F ∏ₖ (1 - x^(βₖ))` is a polynomial, for finitely many
exponents `βₖ`, then the series of the level sums of `F` in degrees `r ≥ 0` multiplied by
`∏ₖ (1 - λ^(L βₖ))` is a polynomial.

The factor `1 - λ^(L βₖ)` is understood to be `0` if `L βₖ ≤ 0`, so the statement has content only
if all `βₖ` have positive level. In that case `F` has finitely many exponents below each level by
`MvPowerSeries.hasFiniteSublevels_mul_prod_one_sub_monomial_iff`. -/
theorem exists_mk_levelSum_mul_prod_eq_coe (L : (σ →₀ ℕ) →+ ℤ) {κ : Type*} {C : Finset κ}
    {β : κ → σ →₀ ℕ} {P : MvPolynomial σ R} (h : F * ∏ k ∈ C, (1 - monomial (β k) 1) = P) :
    ∃ Q : R[X], (PowerSeries.mk fun r : ℕ => F.levelSum L r) *
      ((∏ k ∈ C, (1 - Polynomial.X ^ (L (β k)).toNat) : R[X]) : PowerSeries R) = Q := by
  classical
  by_cases! hβ : ∃ k ∈ C, L (β k) ≤ 0
  · obtain ⟨k, hk, hk0⟩ := hβ
    exact ⟨0, by rw [prod_eq_zero hk (by simp [Int.toNat_of_nonpos hk0])]; simp⟩
  induction C using Finset.induction_on generalizing F with
  | empty =>
    rw [prod_empty, mul_one] at h
    subst h
    obtain ⟨Q, -, hQ⟩ := PowerSeries.exists_degree_lt_coe_eq
      (PowerSeries.mk fun r : ℕ => (P : MvPowerSeries σ R).levelSum L r)
      (d₀ := P.support.sup (fun d => (L d).toNat) + 1) fun r hr => by
        rw [PowerSeries.coeff_mk, levelSum_def]
        refine finsum_eq_zero_of_forall_eq_zero fun d => ?_
        rw [ite_eq_right_iff, MvPolynomial.coeff_coe]
        refine fun hdr => by_contra fun hd => ?_
        have := le_sup (f := fun d => (L d).toNat) (MvPolynomial.mem_support_iff.2 hd)
        lia
    exact ⟨Q, by rw [prod_empty, Polynomial.coe_one, mul_one, hQ]⟩
  | insert k C hk ih =>
    have hF : F.HasFiniteSublevels L :=
      (hasFiniteSublevels_mul_prod_one_sub_monomial_iff hβ).1 (h ▸ hasFiniteSublevels_coe P)
    rw [forall_mem_insert] at hβ
    rw [prod_insert hk, ← mul_assoc] at h
    obtain ⟨Q, hQ⟩ := ih h hβ.2
    obtain ⟨Q', hQ'⟩ := hF.exists_mk_levelSum_mul_one_sub_X_pow_eq_add_coe hβ.1.le
    refine ⟨Q + Q' * ∏ k ∈ C, (1 - Polynomial.X ^ (L (β k)).toNat), ?_⟩
    have hk1 : ((1 - Polynomial.X ^ (L (β k)).toNat : R[X]) : PowerSeries R) =
        1 - PowerSeries.X ^ (L (β k)).toNat := by simp
    rw [prod_insert hk, Polynomial.coe_mul, hk1, ← mul_assoc, hQ', add_mul, hQ]
    simp

end CommRing

end MvPowerSeries
