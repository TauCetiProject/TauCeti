/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ReidemeisterTorsion.Componentwise.GradedMatrix
public import TauCeti.RingTheory.NovikovSeries.LaurentSeries
public import TauCeti.RingTheory.NovikovSeries.TorsionClass
public import TauCeti.RingTheory.NovikovSeries.TotalQuotient

/-!
# Mixed field components of a Novikov ring with torsion and a nonzero period

Let `K = ℤ × ℤ/2` with the period homomorphism `(n, ε) ↦ n` (`TauCeti.NovikovSeries.
MixedComponentsExample.period`), which vanishes on the torsion factor, and let
`Λ = Nov(ℤ, K, period)`. Write `g = e^(0, 1)` for the deck monomial of the torsion factor
(`TauCeti.NovikovSeries.MixedComponentsExample.torsionDeck`) and `t = e^(1, 0)` for that of the
free factor (`TauCeti.NovikovSeries.MixedComponentsExample.freeDeck`). Since `g² = 1`, the ring `Λ`
is not a domain: `(1 + g) (1 - g) = 0`.

For each sign `s = ±1` the character `χ_s : Λ → ℚ⸨X⸩` sending `e^(n, ε)` to `s ^ ε Xⁿ`
(`TauCeti.NovikovSeries.MixedComponentsExample.character`) is a ring homomorphism to the field of
Laurent series, the twist of the coefficients by the sign character followed by the pushforward
along `(n, ε) ↦ n` and the comparison `TauCeti.NovikovSeries.toLaurentSeries`. Its coefficient of
`Xⁿ` is `a(n, 0) + s a(n, 1)`. If `χ_s a = 0`, then `a (1 + s g) = 0`, so `χ_s` does not vanish on
non-zero-divisors and extends to the total ring of fractions `Q(Λ)`
(`TauCeti.NovikovSeries.MixedComponentsExample.fractionCharacter`). The two characters together
embed `Q(Λ)` into `ℚ⸨X⸩ × ℚ⸨X⸩`
(`TauCeti.NovikovSeries.MixedComponentsExample.fractionCharacter_prod_injective`), since
`a(n, 0) ± a(n, 1) = 0` forces `a = 0`. So `Q(Λ)` is reduced, as well as Artinian, and it has at
least two field components, the kernels of the two characters
(`TauCeti.NovikovSeries.MixedComponentsExample.nontrivial_maximalSpectrum`): `1 + g` lies in the
kernel of `χ₋₁` and not in that of `χ₁`. Over `ℚ` these components come from the idempotents
`(1 ± g) / 2` of `ℚ[ℤ/2] ≅ ℚ × ℚ`.

The elementary complex `0 → Λ → Λ → 0` whose odd generator is sent to `a` times its even
generator has torsion class the class of the componentwise inverse of `a` in `Q(Λ)`
(`TauCeti.gradedMatrixTorsionClass_elementary`), whose components are the inverses `(χ_s a)⁻¹`, with
`0⁻¹ = 0` (`TauCeti.NovikovSeries.MixedComponentsExample.fractionCharacter_componentwiseInv`). For
`a = (1 + g) (1 - t)` (`TauCeti.NovikovSeries.MixedComponentsExample.mixedDifferential`) the
characters give `χ₁ a = 2 (1 - X)` and `χ₋₁ a = 0`, so the torsion has the components
`((2 (1 - X))⁻¹, 0)`
(`MixedComponentsExample.prod_fractionCharacter_componentwiseInv_mixedDifferential`):
the complex is acyclic on the first component and not on the second. Its torsion class is
therefore neither zero nor a unit
(`MixedComponentsExample.gradedMatrixTorsionClass_mixedDifferential_ne_zero`,
`MixedComponentsExample.not_isUnit_gradedMatrixTorsionClass_mixedDifferential`),
which is why the torsion of a based complex over a Novikov ring with torsion in its deck group is
read in the whole total ring of fractions, not in its units. Unlike the Novikov ring of `ℤ/2` with
the zero period (`TauCeti.RingTheory.NovikovSeries.Examples.PartialAcyclicity`), whose total ring
of fractions is `ℚ × ℚ`, here the period is nonzero and the characters `χ_s` embed the
components into the Laurent series field `ℚ⸨X⸩`, where the series `1 - X` of the free factor
becomes invertible.

## Main definitions

* `TauCeti.NovikovSeries.MixedComponentsExample.character`: the characters `χ_s : Λ → ℚ⸨X⸩`.
* `TauCeti.NovikovSeries.MixedComponentsExample.fractionCharacter`: their extensions to the total
  ring of fractions.
* `TauCeti.NovikovSeries.MixedComponentsExample.mixedDifferential`: the series `(1 + g) (1 - t)`.

## Main results

* `TauCeti.NovikovSeries.MixedComponentsExample.coeff_character`: the coefficients of `χ_s a`.
* `TauCeti.NovikovSeries.MixedComponentsExample.fractionCharacter_prod_injective`: the total ring of
  fractions embeds into `ℚ⸨X⸩ × ℚ⸨X⸩`.
* `TauCeti.NovikovSeries.MixedComponentsExample.nontrivial_maximalSpectrum`: it has at least two
  field components.
* `MixedComponentsExample.prod_fractionCharacter_componentwiseInv_mixedDifferential`:
  the components `((2 (1 - X))⁻¹, 0)` of the torsion of the elementary complex of
  `(1 + g) (1 - t)`.
* `MixedComponentsExample.gradedMatrixTorsionClass_mixedDifferential_ne_zero`,
  `MixedComponentsExample.not_isUnit_gradedMatrixTorsionClass_mixedDifferential`:
  that torsion class is neither zero nor a unit.

## References

* M. Hutchings, *Reidemeister torsion in generalized Morse theory*, Forum Math. 14 (2002),
  Section 2 (torsion in the total ring of fractions of a Novikov ring, with zero components on the
  components where the complex is not acyclic).
* Y.-J. Lee, *Reidemeister torsion in Floer–Novikov theory and counting pseudo-holomorphic tori,
  I*, J. Symplectic Geom. 3 (2005), §2.
-/

public section

noncomputable section

open Module

open scoped LaurentSeries

namespace TauCeti.NovikovSeries.MixedComponentsExample

/-- The period homomorphism `(n, ε) ↦ n` of `ℤ × ℤ/2`, vanishing on the torsion factor. -/
def period : ℤ × ZMod 2 →+ ℝ :=
  (Int.castAddHom ℝ).comp (AddMonoidHom.fst ℤ (ZMod 2))

/-- The period of `(n, ε)` is `n`. -/
@[simp]
theorem period_apply (h : ℤ × ZMod 2) : period h = h.1 :=
  (rfl)

/-- The deck monomial `g = e^(0, 1)` of the generator of the torsion factor `ℤ/2`. -/
def torsionDeck : NovikovSeries ℤ (ℤ × ZMod 2) period :=
  single (0, 1) 1

/-- The deck monomial `g` is the monomial `e^(0, 1)`. -/
theorem torsionDeck_def : torsionDeck = single (0, 1) 1 :=
  (rfl)

/-- The deck monomial `t = e^(1, 0)` of the generator of the free factor `ℤ`, of period `1`. -/
def freeDeck : NovikovSeries ℤ (ℤ × ZMod 2) period :=
  single (1, 0) 1

/-- The deck monomial `t` is the monomial `e^(1, 0)`. -/
theorem freeDeck_def : freeDeck = single (1, 0) 1 :=
  (rfl)

/-- The deck monomial `g` of the torsion factor squares to `1`. -/
@[simp]
theorem torsionDeck_mul_torsionDeck : torsionDeck * torsionDeck = 1 := by
  rw [torsionDeck_def, single_mul_single, mul_one]
  rfl

/-- The sign character `(n, ε) ↦ s ^ ε` of `ℤ × ℤ/2`, for a sign `s`. -/
private def sign (s : ℤˣ) : Multiplicative (ℤ × ZMod 2) →* ℤ :=
  (Units.coeHom ℤ).comp (AddMonoidHom.toMultiplicativeLeft ((ZMod.lift 2
    ⟨zmultiplesHom (Additive ℤˣ) (Additive.ofMul s), by
      simp [← ofMul_zpow, Int.units_sq]⟩).comp (AddMonoidHom.snd ℤ (ZMod 2))))

private theorem sign_intCast (s : ℤˣ) (n k : ℤ) :
    sign s (.ofAdd (n, (k : ZMod 2))) = ((s ^ k : ℤˣ) : ℤ) := by
  simp [sign, ZMod.lift_coe]

private theorem sign_zero (s : ℤˣ) (n : ℤ) : sign s (.ofAdd (n, 0)) = 1 := by
  simpa using sign_intCast s n 0

private theorem sign_one (s : ℤˣ) (n : ℤ) : sign s (.ofAdd (n, 1)) = s := by
  simpa using sign_intCast s n 1

/-- The exponent map `(n, ε) ↦ n` preserves periods. -/
private theorem period_fst :
    ∃ c > 0, ∀ h, Int.castAddHom ℝ (AddMonoidHom.fst ℤ (ZMod 2) h) = c * period h :=
  ⟨1, one_pos, fun h ↦ by simp⟩

/-- The **character** `χ_s` of `Nov(ℤ, ℤ × ℤ/2, period)` to the Laurent series `ℚ⸨X⸩`, for a
sign `s`: it sends `e^(n, ε)` to `s ^ ε Xⁿ`, so the deck monomial `g` of the torsion factor to `s`
and the deck monomial `t` of the free factor to `X`. -/
def character (s : ℤˣ) : NovikovSeries ℤ (ℤ × ZMod 2) period →+* ℚ⸨X⸩ :=
  (toLaurentSeries (R := ℚ)).toRingHom.comp
    ((mapRingHom (Int.castRingHom ℚ) (AddMonoidHom.fst ℤ (ZMod 2)) period_fst).comp
      (twist (sign s)))

/-- The coefficient of `Xⁿ` in `χ_s a` is `a(n, 0) + s a(n, 1)`. -/
theorem coeff_character (s : ℤˣ) (a : NovikovSeries ℤ (ℤ × ZMod 2) period) (n : ℤ) :
    (character s a).coeff n = ((a.coeff (n, 0) + s * a.coeff (n, 1) : ℤ) : ℚ) := by
  classical
  have hs : (twist (sign s) a).support ∩ AddMonoidHom.fst ℤ (ZMod 2) ⁻¹' {n} ⊆
      (({(n, 0), (n, 1)} : Finset (ℤ × ZMod 2)) : Set (ℤ × ZMod 2)) := by
    rintro ⟨m, ε⟩ ⟨-, rfl⟩
    fin_cases ε
    exacts [Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)]
  simp only [character, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    coeff_toLaurentSeries, mapRingHom_apply]
  rw [coeff_map_eq_sum _ _ _ _ _ hs (by simp), Finset.sum_pair (by simp)]
  simp [sign_zero, sign_one]

/-- The character `χ_s` vanishes on `a` exactly when `a(n, 0) + s a(n, 1) = 0` for every `n`. -/
theorem character_eq_zero_iff {s : ℤˣ} {a : NovikovSeries ℤ (ℤ × ZMod 2) period} :
    character s a = 0 ↔ ∀ n, a.coeff (n, 0) + s * a.coeff (n, 1) = 0 := by
  simp only [HahnSeries.ext_iff, funext_iff, coeff_character, HahnSeries.coeff_zero,
    Int.cast_eq_zero]

/-- The character `χ_s` sends the deck monomial `g` of the torsion factor to the sign `s`. -/
@[simp]
theorem character_torsionDeck (s : ℤˣ) : character s torsionDeck = HahnSeries.C (s : ℚ) := by
  ext n
  rw [coeff_character, HahnSeries.C_apply, HahnSeries.coeff_single]
  by_cases hn : n = 0 <;> simp [torsionDeck, hn]

/-- The character `χ_s` sends the deck monomial `t` of the free factor to `X`. -/
@[simp]
theorem character_freeDeck (s : ℤˣ) : character s freeDeck = HahnSeries.single 1 1 := by
  ext n
  rw [coeff_character, HahnSeries.coeff_single]
  by_cases hn : n = 1 <;> simp [freeDeck, hn]

private theorem two_ne_zero_laurentSeries : (2 : ℚ⸨X⸩) ≠ 0 := by
  rw [← map_ofNat (algebraMap ℚ ℚ⸨X⸩) 2]
  exact (map_ne_zero _).2 two_ne_zero

/-- If `χ_s a = 0`, then `a (1 + s g) = 0`: the coefficients of `a (1 + s g)` at `(n, 0)` and
`(n, 1)` are `a(n, 0) + s a(n, 1)` and `s` times it. -/
private theorem mul_one_add_eq_zero_of_character_eq_zero {s : ℤˣ}
    {a : NovikovSeries ℤ (ℤ × ZMod 2) period} (h : character s a = 0) :
    a * (1 + single (0, 1) (s : ℤ)) = 0 := by
  have hn := character_eq_zero_iff.1 h
  have hs : (s : ℤ) * s = 1 := by rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  ext ⟨n, ε⟩
  simp only [mul_add, mul_one, coeff_add, coeff_mul_single, coeff_zero, Prod.mk_sub_mk, sub_zero,
    CharTwo.sub_eq_add]
  obtain rfl | rfl : ε = 0 ∨ ε = 1 := by decide +revert
  · simpa [mul_comm] using hn n
  · rw [CharTwo.add_self_eq_zero]
    linear_combination (s : ℤ) * hn n - a.coeff (n, 1) * hs

/-- The character `χ_s` does not vanish on a non-zero-divisor. -/
theorem character_ne_zero_of_mem_nonZeroDivisors (s : ℤˣ)
    {a : NovikovSeries ℤ (ℤ × ZMod 2) period} (ha : a ∈ nonZeroDivisors _) :
    character s a ≠ 0 := fun h ↦ by
  have := congrArg (fun b : NovikovSeries ℤ (ℤ × ZMod 2) period ↦ b.coeff (0, 0))
    ((mul_left_mem_nonZeroDivisors_eq_zero_iff ha).1 (mul_one_add_eq_zero_of_character_eq_zero h))
  simp [coeff_add] at this

/-- A series on which both characters vanish is zero: its coefficients satisfy
`a(n, 0) + a(n, 1) = 0` and `a(n, 0) - a(n, 1) = 0`. -/
theorem eq_zero_of_character_eq_zero {a : NovikovSeries ℤ (ℤ × ZMod 2) period}
    (h₁ : character 1 a = 0) (h₂ : character (-1) a = 0) : a = 0 := by
  ext ⟨n, ε⟩
  have e₁ := character_eq_zero_iff.1 h₁ n
  have e₂ := character_eq_zero_iff.1 h₂ n
  obtain rfl | rfl : ε = 0 ∨ ε = 1 := by decide +revert
  all_goals push_cast at e₁ e₂; simp only [coeff_zero]; omega

/-- The extension of the character `χ_s` to the total ring of fractions of
`Nov(ℤ, ℤ × ℤ/2, period)`, which exists because `χ_s` sends non-zero-divisors to nonzero elements
of the field `ℚ⸨X⸩`. -/
def fractionCharacter (s : ℤˣ) :
    FractionRing (NovikovSeries ℤ (ℤ × ZMod 2) period) →+* ℚ⸨X⸩ :=
  IsLocalization.lift (M := nonZeroDivisors _) fun d ↦
    isUnit_iff_ne_zero.2 (character_ne_zero_of_mem_nonZeroDivisors s d.property)

/-- On series, the extended character is the character. -/
@[simp]
theorem fractionCharacter_algebraMap (s : ℤˣ) (a : NovikovSeries ℤ (ℤ × ZMod 2) period) :
    fractionCharacter s (algebraMap _ _ a) = character s a :=
  IsLocalization.lift_eq _ _

/-- On a fraction `a / d`, the extended character is `χ_s a / χ_s d`. -/
theorem fractionCharacter_mk' (s : ℤˣ) (a : NovikovSeries ℤ (ℤ × ZMod 2) period)
    (d : nonZeroDivisors (NovikovSeries ℤ (ℤ × ZMod 2) period)) :
    fractionCharacter s (IsLocalization.mk' _ a d) = character s a / character s d := by
  rw [eq_div_iff (character_ne_zero_of_mem_nonZeroDivisors s d.property),
    ← fractionCharacter_algebraMap, ← _root_.map_mul, IsLocalization.mk'_spec,
    fractionCharacter_algebraMap]

/-- The two characters together embed the total ring of fractions of `Nov(ℤ, ℤ × ℤ/2, period)`
into the product `ℚ⸨X⸩ × ℚ⸨X⸩` of two Laurent series fields. -/
theorem fractionCharacter_prod_injective :
    Function.Injective ((fractionCharacter 1).prod (fractionCharacter (-1))) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  obtain ⟨⟨a, d⟩, rfl⟩ :=
    IsLocalization.mk'_surjective (nonZeroDivisors (NovikovSeries ℤ (ℤ × ZMod 2) period)) x
  simp only [RingHom.prod_apply, Prod.mk_eq_zero] at hx
  have key (s : ℤˣ) (hs : fractionCharacter s (IsLocalization.mk' _ a d) = 0) :
      character s a = 0 := by
    rw [← fractionCharacter_algebraMap, ← IsLocalization.mk'_spec _ a d, _root_.map_mul, hs,
      zero_mul]
  rw [eq_zero_of_character_eq_zero (key 1 hx.1) (key (-1) hx.2)]
  exact IsLocalization.mk'_zero d

/-- The total ring of fractions of `Nov(ℤ, ℤ × ℤ/2, period)` is reduced, since it embeds into a
product of fields. -/
instance : IsReduced (FractionRing (NovikovSeries ℤ (ℤ × ZMod 2) period)) :=
  isReduced_of_injective _ fractionCharacter_prod_injective

/-- The total ring of fractions of `Nov(ℤ, ℤ × ℤ/2, period)` is Artinian, as is that of every
Novikov ring over a domain on a finitely generated abelian group. -/
instance : IsArtinianRing (FractionRing (NovikovSeries ℤ (ℤ × ZMod 2) period)) :=
  isArtinianRing_of_isFractionRing ℤ period _

/-- The kernel of `fractionCharacter s`, a maximal ideal of the Artinian total ring of
fractions. -/
private def kerFractionCharacter (s : ℤˣ) :
    MaximalSpectrum (FractionRing (NovikovSeries ℤ (ℤ × ZMod 2) period)) :=
  have := RingHom.ker_isPrime (fractionCharacter s)
  ⟨RingHom.ker (fractionCharacter s), IsArtinianRing.isMaximal_of_isPrime _⟩

/-- **Two field components.** The total ring of fractions of `Nov(ℤ, ℤ × ℤ/2, period)` has at least
two maximal ideals, the kernels of the two characters: `1 + g` lies in the kernel of `χ₋₁` but not
in that of `χ₁`. -/
theorem nontrivial_maximalSpectrum :
    Nontrivial (MaximalSpectrum (FractionRing (NovikovSeries ℤ (ℤ × ZMod 2) period))) := by
  refine ⟨kerFractionCharacter 1, kerFractionCharacter (-1), fun h ↦ ?_⟩
  have h' := congrArg (fun m : MaximalSpectrum _ ↦
    algebraMap (NovikovSeries ℤ (ℤ × ZMod 2) period) _ (1 + torsionDeck) ∈ m.asIdeal) h
  simp only [kerFractionCharacter, RingHom.mem_ker, fractionCharacter_algebraMap, map_add,
    character_torsionDeck] at h'
  norm_num at h'
  exact two_ne_zero_laurentSeries h'

/-- The components of the componentwise inverse of an element of the Novikov ring are the inverses
of its components: `χ_s (a⁺) = (χ_s a)⁻¹`, which is `0` when `χ_s a = 0`. -/
@[simp]
theorem fractionCharacter_componentwiseInv (s : ℤˣ) (a : NovikovSeries ℤ (ℤ × ZMod 2) period) :
    fractionCharacter s (IsArtinianRing.componentwiseInv (algebraMap _ _ a)) =
      (character s a)⁻¹ := by
  rw [IsArtinianRing.map_componentwiseInv, fractionCharacter_algebraMap,
    IsArtinianRing.componentwiseInv_eq_inv]

/-! ### An elementary complex acyclic on one component only -/

/-- The series `(1 + g) (1 - t)`, which vanishes on the component where `g = -1` and not on the
component where `g = 1`. -/
def mixedDifferential : NovikovSeries ℤ (ℤ × ZMod 2) period :=
  (1 + torsionDeck) * (1 - freeDeck)

/-- The series `mixedDifferential` is `(1 + g) (1 - t)`. -/
theorem mixedDifferential_def : mixedDifferential = (1 + torsionDeck) * (1 - freeDeck) :=
  (rfl)

/-- On the component where `g = 1`, the series `(1 + g) (1 - t)` is `2 (1 - X)`. -/
@[simp]
theorem character_one_mixedDifferential :
    character 1 mixedDifferential = 2 * (1 - HahnSeries.single 1 1) := by
  simp [mixedDifferential, one_add_one_eq_two]

/-- On the component where `g = -1`, the series `(1 + g) (1 - t)` vanishes. -/
@[simp]
theorem character_neg_one_mixedDifferential : character (-1) mixedDifferential = 0 := by
  simp [mixedDifferential]

/-- **Mixed components.** The representative of the torsion of the elementary complex
`0 → Λ → Λ → 0` with differential `(1 + g) (1 - t)` from its odd to its even generator, the
componentwise inverse of `(1 + g) (1 - t)` (`TauCeti.gradedMatrixTorsionClass_elementary`), has the
components `((2 (1 - X))⁻¹, 0)`: the complex is acyclic on the component where `g = 1`, with torsion
the inverse of `2 (1 - X)`, and not acyclic on the component where `g = -1`. -/
theorem prod_fractionCharacter_componentwiseInv_mixedDifferential :
    ((fractionCharacter 1).prod (fractionCharacter (-1)))
        (IsArtinianRing.componentwiseInv (algebraMap _ _ mixedDifferential)) =
      ((2 * (1 - HahnSeries.single 1 1))⁻¹, 0) := by
  simp

variable {G : Type*} [Group G]
  (m' : G →* (FractionRing (NovikovSeries ℤ (ℤ × ZMod 2) period))ˣ)
  {hD : ∀ i k, !![0, mixedDifferential; 0, 0] i k ≠ 0 → ![(1 : ZMod 2), 0] k = ![1, 0] i + 1}
  {hDD : !![0, mixedDifferential; 0, 0] * !![0, mixedDifferential; 0, 0] = 0}

/-- The torsion of the elementary complex with differential `(1 + g) (1 - t)` is not zero. -/
theorem gradedMatrixTorsionClass_mixedDifferential_ne_zero :
    gradedMatrixTorsionClass ![1, 0] !![0, mixedDifferential; 0, 0] hD hDD (algebraMap _ _) m' ≠
      0 := by
  rw [gradedMatrixTorsionClass_elementary, Ne, TauCeti.TorsionClass.mk_eq_zero_iff]
  intro h
  have := congrArg (fractionCharacter 1) h
  rw [fractionCharacter_componentwiseInv, map_zero, character_one_mixedDifferential, inv_eq_zero,
    mul_eq_zero, sub_eq_zero] at this
  rcases this with h | h
  · exact two_ne_zero_laurentSeries h
  · simpa using congrArg (HahnSeries.coeff · 0) h

/-- The torsion of the elementary complex with differential `(1 + g) (1 - t)` is not a unit. -/
theorem not_isUnit_gradedMatrixTorsionClass_mixedDifferential :
    ¬IsUnit (gradedMatrixTorsionClass ![1, 0] !![0, mixedDifferential; 0, 0] hD hDD
      (algebraMap _ _) m') := by
  rw [gradedMatrixTorsionClass_elementary, TauCeti.TorsionClass.isUnit_mk_iff]
  intro h
  have := (h.map (fractionCharacter (-1)))
  rw [fractionCharacter_componentwiseInv, character_neg_one_mixedDifferential, inv_zero] at this
  exact not_isUnit_zero this

end TauCeti.NovikovSeries.MixedComponentsExample
