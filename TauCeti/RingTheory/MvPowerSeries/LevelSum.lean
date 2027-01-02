/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.RingTheory.NovikovSeries.Functoriality
public import TauCeti.RingTheory.NovikovSeries.MvPowerSeries
import TauCeti.Algebra.BigOperators.FinsumAntidiagonal
import TauCeti.RingTheory.PowerSeries.Basic

/-!
# Level sums of multivariate power series

An additive map `L : (σ →₀ ℕ) →+ ℤ` grades the exponents of a power series `F` in the variables
`σ` by their *level* `L d`. This file studies the sums of the coefficients of `F` over the exponents
of each level. If `F` has finitely many exponents below each level, these sums are the coefficients
of the Laurent series obtained from `F` by the specialization `x^d ↦ λ^(L d)`. The levels of the
variables may be zero or negative, so this is not a substitution into arbitrary power series.

The power series with finitely many exponents below each level are the Novikov series
`TauCeti.NovikovSeries` for the period map `L`, and the specialization is the pushforward of Novikov
series along `L`, which is a ring homomorphism. The behaviour of the finiteness condition and of the
level sums under sums and products is deduced from this. The level sums are also defined without the
finiteness condition, as they are needed for generating functions of arbitrary sets.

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
* `MvPowerSeries.hasFiniteSublevels_iff_mem_rangeS`,
  `TauCeti.NovikovSeries.levelSum_toMvPowerSeries`: the comparison with Novikov series and their
  pushforward along `L`.
* `MvPowerSeries.levelSum_mul`: the level sums of a product are the convolution of the level sums.
* `MvPowerSeries.levelSum_mul_monomial_one`: multiplication by `x^β` shifts the level sums by `L β`.
* `MvPowerSeries.hasFiniteSublevels_mul_prod_one_sub_monomial_iff`: multiplication by factors
  `1 - c x^β` with `L β > 0` does not affect the finiteness condition.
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

open Finset Polynomial TauCeti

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

/-- The finiteness condition is the one of the Novikov series for the period map `L`. -/
theorem hasFiniteSublevels_iff_mem_rangeS :
    F.HasFiniteSublevels L ↔ F ∈ (NovikovSeries.toMvPowerSeries :
      NovikovSeries R (σ →₀ ℕ) ((Int.castAddHom ℝ).comp L) →+* MvPowerSeries σ R).rangeS := by
  rw [hasFiniteSublevels_def, NovikovSeries.mem_rangeS_toMvPowerSeries_iff]
  refine ⟨fun h C => (h ⌈C⌉).subset fun d hd => ⟨hd.1, ?_⟩,
    fun h r => (h (r + 1)).subset fun d hd => ⟨hd.1, ?_⟩⟩
  · exact (Int.lt_ceil.2 (by simpa using hd.2)).le
  · simpa using Int.cast_lt (R := ℝ).2 (Int.lt_add_one_of_le hd.2)

@[simp]
theorem _root_.TauCeti.NovikovSeries.hasFiniteSublevels_toMvPowerSeries
    (a : NovikovSeries R (σ →₀ ℕ) ((Int.castAddHom ℝ).comp L)) :
    a.toMvPowerSeries.HasFiniteSublevels L :=
  hasFiniteSublevels_iff_mem_rangeS.2 ⟨a, rfl⟩

/-- The level sums of a Novikov series for the period map `L` are the coefficients of its
pushforward along `L`, which is a Novikov series on `ℤ`. -/
theorem _root_.TauCeti.NovikovSeries.levelSum_toMvPowerSeries
    (a : NovikovSeries R (σ →₀ ℕ) ((Int.castAddHom ℝ).comp L)) (r : ℤ) :
    a.toMvPowerSeries.levelSum L r = (NovikovSeries.mapRingHom (RingHom.id R) L
      (N' := Int.castAddHom ℝ) ⟨1, one_pos, fun _ => (one_mul _).symm⟩ a).coeff r := by
  rw [NovikovSeries.mapRingHom_apply, NovikovSeries.coeff_map, levelSum_def]
  exact finsum_congr fun d => by simp [finsum_eq_if]

@[simp]
theorem levelSum_zero (r : ℤ) : (0 : MvPowerSeries σ R).levelSum L r = 0 := by
  simp [levelSum_def]

@[simp]
theorem levelSum_monomial (d : σ →₀ ℕ) (c : R) (r : ℤ) :
    (monomial d c).levelSum L r = if L d = r then c else 0 := by
  rw [← NovikovSeries.toMvPowerSeries_single, NovikovSeries.levelSum_toMvPowerSeries]
  simp [NovikovSeries.coeff_single, Pi.single_apply, eq_comm]

@[simp]
theorem hasFiniteSublevels_monomial (d : σ →₀ ℕ) (c : R) : (monomial d c).HasFiniteSublevels L :=
  hasFiniteSublevels_iff_mem_rangeS.2 ⟨.single d c, NovikovSeries.toMvPowerSeries_single d c⟩

@[simp]
theorem hasFiniteSublevels_C (c : R) : (C c : MvPowerSeries σ R).HasFiniteSublevels L :=
  hasFiniteSublevels_monomial 0 c

@[simp]
theorem levelSum_C (c : R) (r : ℤ) :
    (C c : MvPowerSeries σ R).levelSum L r = if r = 0 then c else 0 := by
  simpa [eq_comm] using levelSum_monomial (L := L) 0 c r

@[simp]
theorem hasFiniteSublevels_zero : (0 : MvPowerSeries σ R).HasFiniteSublevels L := by
  simpa using hasFiniteSublevels_C (σ := σ) (L := L) (0 : R)

@[simp]
theorem hasFiniteSublevels_one : (1 : MvPowerSeries σ R).HasFiniteSublevels L := by
  simpa using hasFiniteSublevels_C (σ := σ) (L := L) (1 : R)

@[simp]
theorem levelSum_one (r : ℤ) :
    (1 : MvPowerSeries σ R).levelSum L r = if r = 0 then 1 else 0 := by
  simpa using levelSum_C (σ := σ) (L := L) (1 : R) r

theorem HasFiniteSublevels.add (hF : F.HasFiniteSublevels L) (hG : G.HasFiniteSublevels L) :
    (F + G).HasFiniteSublevels L := by
  rw [hasFiniteSublevels_iff_mem_rangeS] at hF hG ⊢
  exact add_mem hF hG

theorem levelSum_add (hF : F.HasFiniteSublevels L) (hG : G.HasFiniteSublevels L) (r : ℤ) :
    (F + G).levelSum L r = F.levelSum L r + G.levelSum L r := by
  obtain ⟨a, rfl⟩ := hasFiniteSublevels_iff_mem_rangeS.1 hF
  obtain ⟨b, rfl⟩ := hasFiniteSublevels_iff_mem_rangeS.1 hG
  rw [← map_add, NovikovSeries.levelSum_toMvPowerSeries, map_add]
  simp only [NovikovSeries.levelSum_toMvPowerSeries, NovikovSeries.coeff_add]

/-- The finiteness condition is preserved by products. -/
theorem HasFiniteSublevels.mul (hF : F.HasFiniteSublevels L) (hG : G.HasFiniteSublevels L) :
    (F * G).HasFiniteSublevels L := by
  rw [hasFiniteSublevels_iff_mem_rangeS] at hF hG ⊢
  exact mul_mem hF hG

/-- The level sums of a product are the convolution of the level sums of the factors. Finitely many
levels `s` contribute. -/
theorem levelSum_mul (hF : F.HasFiniteSublevels L) (hG : G.HasFiniteSublevels L) (r : ℤ) :
    (F * G).levelSum L r = ∑ᶠ s, F.levelSum L s * G.levelSum L (r - s) := by
  obtain ⟨a, rfl⟩ := hasFiniteSublevels_iff_mem_rangeS.1 hF
  obtain ⟨b, rfl⟩ := hasFiniteSublevels_iff_mem_rangeS.1 hG
  rw [← map_mul, NovikovSeries.levelSum_toMvPowerSeries, map_mul, NovikovSeries.coeff_mul_eq_finsum]
  simp only [NovikovSeries.levelSum_toMvPowerSeries, neg_add_eq_sub]

/-- Multiplication by `c x^β` on the right shifts the level sums by the level of `β` and multiplies
them by `c` on the right. For `c = 1` the finiteness condition is not needed
(`MvPowerSeries.levelSum_mul_monomial_one`). -/
theorem levelSum_mul_monomial (hF : F.HasFiniteSublevels L) (β : σ →₀ ℕ) (c : R) (r : ℤ) :
    (F * monomial β c).levelSum L r = F.levelSum L (r - L β) * c := by
  rw [levelSum_mul hF (hasFiniteSublevels_monomial β c), finsum_eq_single _ (r - L β)]
  · simp
  · exact fun s hs => by simp [show L β ≠ r - s by lia]

/-- Multiplication by `c x^β` on the left shifts the level sums by the level of `β` and multiplies
them by `c` on the left. For `c = 1` the finiteness condition is not needed
(`MvPowerSeries.levelSum_monomial_one_mul`). -/
theorem levelSum_monomial_mul (hF : F.HasFiniteSublevels L) (β : σ →₀ ℕ) (c : R) (r : ℤ) :
    (monomial β c * F).levelSum L r = c * F.levelSum L (r - L β) := by
  rw [levelSum_mul (hasFiniteSublevels_monomial β c) hF, finsum_eq_single _ (L β)]
  · simp
  · exact fun s hs => by simp [hs.symm]

theorem HasFiniteSublevels.smul (hF : F.HasFiniteSublevels L) (c : R) :
    (c • F).HasFiniteSublevels L :=
  smul_eq_C_mul F c ▸ (hasFiniteSublevels_monomial 0 c).mul hF

theorem levelSum_smul (hF : F.HasFiniteSublevels L) (c : R) (r : ℤ) :
    (c • F).levelSum L r = c * F.levelSum L r := by
  rw [smul_eq_C_mul, ← monomial_zero_eq_C_apply, levelSum_monomial_mul hF, map_zero, sub_zero]

/-- Multiplication by `x^β` on the right shifts the level sums by the level of `β`. No finiteness is
needed. -/
@[simp]
theorem levelSum_mul_monomial_one (F : MvPowerSeries σ R) (β : σ →₀ ℕ) (r : ℤ) :
    (F * monomial β 1).levelSum L r = F.levelSum L (r - L β) := by
  classical
  rw [levelSum_def, levelSum_def,
    ← TauCeti.finsum_ite_le_tsub (fun e => if L e = r - L β then coeff e F else 0) β]
  refine finsum_congr fun d => ?_
  by_cases hβ : β ≤ d
  · obtain ⟨e, rfl⟩ := exists_add_of_le hβ
    simp [coeff_mul_monomial, eq_sub_iff_add_eq']
  · simp [coeff_mul_monomial, hβ]

/-- Multiplication by `x^β` on the left shifts the level sums by the level of `β`. No finiteness is
needed. -/
@[simp]
theorem levelSum_monomial_one_mul (F : MvPowerSeries σ R) (β : σ →₀ ℕ) (r : ℤ) :
    (monomial β 1 * F).levelSum L r = F.levelSum L (r - L β) := by
  rw [← ((commute_monomial F).2 fun _ => Commute.one_right _).eq, levelSum_mul_monomial_one]

end Semiring

/-- A polynomial has only finitely many exponents. -/
@[simp]
theorem _root_.MvPolynomial.hasFiniteSublevels_coe [CommSemiring R] (P : MvPolynomial σ R) :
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

/-- Multiplication by `1 - c x^β`, for `β` of positive level, does not affect whether a power series
has finitely many exponents below each level, because `1 - c x^β` is a unit in the ring of Novikov
series. -/
theorem hasFiniteSublevels_mul_one_sub_monomial_iff {β : σ →₀ ℕ} (hβ : 0 < L β) (c : R) :
    (F * (1 - monomial β c)).HasFiniteSublevels L ↔ F.HasFiniteSublevels L := by
  obtain ⟨u, hu⟩ := NovikovSeries.isUnit_one_sub_single (R := R)
    (N := (Int.castAddHom ℝ).comp L) (g := β) (by simpa using hβ) c
  have huF : 1 - monomial β c = u.val.toMvPowerSeries := by simp [hu]
  rw [huF]
  refine ⟨fun h => ?_, fun h => h.mul (by simp)⟩
  simpa [mul_assoc, ← map_mul] using h.mul u⁻¹.val.hasFiniteSublevels_toMvPowerSeries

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
    rw [mul_sub, mul_one, levelSum_sub hF (hF.mul (by simp)), levelSum_mul_monomial_one]
  obtain ⟨Q, -, hQ⟩ := PowerSeries.exists_degree_lt_coe_eq (d₀ := (L β).toNat)
    ((PowerSeries.mk fun r : ℕ => F.levelSum L r) * (1 - PowerSeries.X ^ (L β).toNat) -
      PowerSeries.mk fun r : ℕ => (F * (1 - monomial β 1)).levelSum L r)
    fun r hr => by
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hr
      have hn : ((n + (L β).toNat : ℕ) : ℤ) - L β = n := by lia
      rw [mul_sub, mul_one, map_sub, map_sub, PowerSeries.coeff_mul_X_pow]
      simp only [PowerSeries.coeff_mk, hsub, hn, sub_self]
  exact ⟨Q, by rw [hQ, add_sub_cancel]⟩

end Ring

section CommRing

variable [CommRing R] {F : MvPowerSeries σ R}

/-- Multiplication by finitely many factors `1 - cₖ x^(βₖ)`, for `βₖ` of positive level, does not
affect whether a power series has finitely many exponents below each level. -/
theorem hasFiniteSublevels_mul_prod_one_sub_monomial_iff {κ : Type*} {C : Finset κ}
    {β : κ → σ →₀ ℕ} (hβ : ∀ k ∈ C, 0 < L (β k)) (c : κ → R) :
    (F * ∏ k ∈ C, (1 - monomial (β k) (c k))).HasFiniteSublevels L ↔ F.HasFiniteSublevels L := by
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
      (hasFiniteSublevels_mul_prod_one_sub_monomial_iff hβ 1).1 (h ▸ P.hasFiniteSublevels_coe)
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
