/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Order.Hom.Basic
public import TauCeti.RingTheory.NovikovSeries.Grading
public import TauCeti.RingTheory.NovikovSeries.TorsionClass

/-!
# Inclusions between Novikov completions

Let `N, N' : H →+ ℝ` be period maps such that every exponent of positive `N`-period has positive
`N'`-period. Then a coefficient function satisfying the Novikov condition for `N` satisfies it for
`N'` (`TauCeti.NovikovSeries.range_coeff_subset_range_coeff_iff`), and keeping the coefficients is
a ring homomorphism `Nov(R, H, N) →+* Nov(R, H, N')`
(`TauCeti.NovikovSeries.inclusion`). By `AddMonoidHom.forall_pos_imp_pos_iff` the hypothesis says
that `N` vanishes or that `N'` is a positive multiple of `N`.

The case `N = 0` is the group ring. For the zero period map every Novikov series is finitely
supported, so the group ring is all of `Nov(R, H, 0)`
(`TauCeti.NovikovSeries.addMonoidAlgebraRingEquiv`), and the inclusion of `Nov(R, H, 0)` into
`Nov(R, H, N')` is the inclusion of the group ring into its completion along `N'`
(`TauCeti.NovikovSeries.inclusion_addMonoidAlgebraRingEquiv`). Different period maps give different
completions of the same group ring (`TauCeti.NovikovSeries.range_coeff_eq_range_coeff_iff`), and the
inclusions of `Nov(R, H, 0)` are what compares them. The torsion of a Floer–Novikov complex is
computed in the total ring of fractions of a completion, so this comparison is needed at the level
of total rings of fractions: for a finitely generated `H` and coefficients without zero divisors,
the inclusion sends non-zero-divisors to non-zero-divisors
(`TauCeti.NovikovSeries.nonZeroDivisors_le_comap_inclusion`), and induces an injective map of total
rings of fractions (`TauCeti.NovikovSeries.map_inclusion_injective`). A map of algebras compatible
with the inclusion sends deck units to deck units
(`TauCeti.NovikovSeries.units_map_deckUnitsHom_of_comp_inclusion`), so it descends to torsion
classes modulo signed deck monomials.

## Main definitions

* `TauCeti.NovikovSeries.inclusion`: the coefficient-preserving ring homomorphism
  `Nov(R, H, N) →+* Nov(R, H, N')` when every exponent of positive `N`-period has positive
  `N'`-period.
* `TauCeti.NovikovSeries.addMonoidAlgebraRingEquiv`: for the zero period map, the group ring
  `R[H]` is isomorphic to `Nov(R, H, 0)`.

## Main results

* `TauCeti.NovikovSeries.coeff_inclusion`, `TauCeti.NovikovSeries.inclusion_injective`: the
  inclusion keeps the coefficients and is injective.
* `TauCeti.NovikovSeries.inclusion_mem_gradeBy_iff`: it preserves every grading by the exponents.
* `TauCeti.NovikovSeries.inclusion_bijective`: it is bijective when the two period maps have the
  same exponents of positive period.
* `TauCeti.NovikovSeries.inclusion_addMonoidAlgebraRingEquiv`: from the zero period map it is the
  inclusion of the group ring.
* `TauCeti.NovikovSeries.nonZeroDivisors_le_comap_inclusion`,
  `TauCeti.NovikovSeries.map_inclusion_injective`: it preserves non-zero-divisors and induces an
  injective map of total rings of fractions.
* `TauCeti.NovikovSeries.units_map_deckUnitsHom_of_comp_inclusion`: a map compatible with it
  respects the deck units.

## References

* M. Hutchings, *Reidemeister torsion in generalized Morse theory*, Forum Math. 14 (2002),
  Section 2.
* A. Pajitnov, *Circle-valued Morse Theory*, de Gruyter 2006, Chapter 3.
-/

public section

noncomputable section

open Function

open scoped nonZeroDivisors

/-- **Nested positive sets restrict.** If `N'` is positive wherever `N` is, the same holds for
their composites with any homomorphism `f`, for instance for their restrictions to a subgroup. -/
theorem AddMonoidHom.forall_pos_imp_pos_comp {H K : Type*} [AddZeroClass H] [AddZeroClass K]
    {N N' : H →+ ℝ} (hN : ∀ h, 0 < N h → 0 < N' h) (f : K →+ H) :
    ∀ k, 0 < N.comp f k → 0 < N'.comp f k :=
  fun k ↦ hN (f k)

namespace TauCeti.NovikovSeries

variable {R H : Type*}

section Inclusion

variable [AddGroup H] {N N' N'' : H →+ ℝ}

/-- If every exponent of positive `N`-period has positive `N'`-period, the coefficients of a
Novikov series for `N` satisfy the Novikov condition for `N'`. -/
private theorem finite_lt_of_forall_pos_imp_pos [Zero R] (hN : ∀ h, 0 < N h → 0 < N' h)
    (a : NovikovSeries R H N) (C : ℝ) : {h | a.coeff h ≠ 0 ∧ N' h < C}.Finite := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · -- Over a trivial coefficient type no coefficient is nonzero.
    exact Set.finite_empty.subset fun h hh => hh.1 (Subsingleton.elim _ _)
  · obtain ⟨b, hb⟩ := range_coeff_subset_range_coeff_iff.2 hN ⟨a, rfl⟩
    simpa only [hb] using b.finite_lt C

variable [Semiring R]

/-- **The inclusion of Novikov completions.** If every exponent of positive `N`-period has positive
`N'`-period, every Novikov series for `N` is one for `N'`, with the same coefficients, and this is
a ring homomorphism `Nov(R, H, N) →+* Nov(R, H, N')`. For `N = 0` it is the inclusion of the group
ring `R[H] ≅ Nov(R, H, 0)` into its completion along `N'`
(`TauCeti.NovikovSeries.inclusion_addMonoidAlgebraRingEquiv`). -/
def inclusion (hN : ∀ h, 0 < N h → 0 < N' h) : NovikovSeries R H N →+* NovikovSeries R H N' where
  toFun a := ⟨a.coeff, finite_lt_of_forall_pos_imp_pos hN a⟩
  map_one' := by
    classical
    ext h
    simp only [one_def, coeff_single]
  map_mul' a b := by
    ext h
    -- The pairs of support exponents adding up to `h` are the same for both period maps.
    rw [coeff_mul, coeff_mul]
  map_zero' := rfl
  map_add' _ _ := rfl

variable (hN : ∀ h, 0 < N h → 0 < N' h)

/-- The inclusion keeps the coefficients. -/
@[simp]
theorem coeff_inclusion (a : NovikovSeries R H N) : (inclusion hN a).coeff = a.coeff :=
  (rfl)

/-- The inclusion keeps the support. -/
@[simp]
theorem support_inclusion (a : NovikovSeries R H N) : (inclusion hN a).support = a.support := by
  ext
  rw [mem_support, mem_support, coeff_inclusion]

theorem inclusion_injective : Injective (inclusion hN : NovikovSeries R H N → _) :=
  fun _ _ hab => coeff_injective (by simpa using congrArg coeff hab)

/-- The inclusion sends the monomial `r e^h` to the monomial `r e^h`. -/
@[simp]
theorem inclusion_single (h : H) (r : R) : inclusion hN (single h r : NovikovSeries R H N) =
    single h r :=
  coeff_injective (by classical rw [coeff_inclusion, coeff_single, coeff_single])

/-- The inclusion is compatible with the inclusions of the group ring. -/
@[simp]
theorem inclusion_ofAddMonoidAlgebra (x : AddMonoidAlgebra R H) :
    inclusion hN (ofAddMonoidAlgebra x : NovikovSeries R H N) = ofAddMonoidAlgebra x :=
  coeff_injective (by rw [coeff_inclusion, coeff_ofAddMonoidAlgebra, coeff_ofAddMonoidAlgebra])

theorem inclusion_comp_ofAddMonoidAlgebra :
    (inclusion hN).comp (ofAddMonoidAlgebra : AddMonoidAlgebra R H →+* NovikovSeries R H N) =
      ofAddMonoidAlgebra :=
  RingHom.ext (inclusion_ofAddMonoidAlgebra hN)

/-- A series and its image under the inclusion have the same degrees. -/
@[simp]
theorem inclusion_mem_gradeBy_iff {ι : Type*} {f : H → ι} {i : ι} {a : NovikovSeries R H N} :
    inclusion hN a ∈ gradeBy R N' f i ↔ a ∈ gradeBy R N f i := by
  rw [mem_gradeBy_iff, mem_gradeBy_iff, support_inclusion]

/-- The inclusion of a completion into itself is the identity. -/
@[simp]
theorem inclusion_self : inclusion (fun _ hh => hh) = RingHom.id (NovikovSeries R H N) :=
  RingHom.ext fun _ => coeff_injective rfl

/-- Two inclusions compose to the inclusion. -/
@[simp]
theorem inclusion_inclusion (hN' : ∀ h, 0 < N' h → 0 < N'' h) (a : NovikovSeries R H N) :
    inclusion hN' (inclusion hN a) = inclusion (fun h hh => hN' h (hN h hh)) a :=
  coeff_injective rfl

/-- When the two period maps have the same exponents of positive period, for instance when `N'` is
a positive multiple of `N`, the inclusion is bijective. -/
theorem inclusion_bijective (hN' : ∀ h, 0 < N' h → 0 < N h) :
    Bijective (inclusion hN : NovikovSeries R H N → _) :=
  ⟨inclusion_injective hN, fun b => ⟨inclusion hN' b, coeff_injective rfl⟩⟩

end Inclusion

section ZeroPeriod

variable [Semiring R]

section AddMonoid

variable [AddMonoid H] {N : H →+ ℝ}

/-- For the zero period map every Novikov series is finitely supported, so the inclusion of the
group ring is bijective. -/
theorem ofAddMonoidAlgebra_bijective_of_eq_zero (hN : N = 0) :
    Bijective (ofAddMonoidAlgebra : AddMonoidAlgebra R H → NovikovSeries R H N) :=
  ⟨ofAddMonoidAlgebra_injective, fun a => mem_range_ofAddMonoidAlgebra_iff.2 <|
    (a.finite_lt 1).subset fun _ hh => ⟨mem_support.1 hh, by simp [hN]⟩⟩

/-- **The group ring as the Novikov series of the zero period map.** For `N = 0`, the inclusion of
the group ring `R[H]` into `Nov(R, H, N)` is a ring isomorphism. -/
def addMonoidAlgebraRingEquiv (hN : N = 0) :
    AddMonoidAlgebra R H ≃+* NovikovSeries R H N :=
  RingEquiv.ofBijective ofAddMonoidAlgebra (ofAddMonoidAlgebra_bijective_of_eq_zero hN)

@[simp]
theorem addMonoidAlgebraRingEquiv_apply (hN : N = 0) (x : AddMonoidAlgebra R H) :
    addMonoidAlgebraRingEquiv hN x = ofAddMonoidAlgebra x :=
  (rfl)

end AddMonoid

/-- From the zero period map, the inclusion of Novikov completions is the inclusion of the group
ring. -/
theorem inclusion_addMonoidAlgebraRingEquiv [AddGroup H] {N N' : H →+ ℝ} (hN : N = 0)
    (hN' : ∀ h, 0 < N h → 0 < N' h)
    (x : AddMonoidAlgebra R H) :
    inclusion hN' (addMonoidAlgebraRingEquiv hN x) = ofAddMonoidAlgebra x := by
  rw [addMonoidAlgebraRingEquiv_apply, inclusion_ofAddMonoidAlgebra]

end ZeroPeriod

section NonZeroDivisors

variable [CommRing R] [NoZeroDivisors R] [AddCommGroup H] [AddGroup.FG H] {N N' : H →+ ℝ}
  (hN : ∀ h, 0 < N h → 0 < N' h)

/-- **The inclusion of Novikov completions preserves non-zero-divisors**, for a finitely generated
exponent group and coefficients without zero divisors. From the zero period map this is the
corresponding statement for the group ring
(`TauCeti.NovikovSeries.ofAddMonoidAlgebra_mem_nonZeroDivisors`); otherwise the inclusion is a ring
isomorphism. -/
theorem nonZeroDivisors_le_comap_inclusion :
    (NovikovSeries R H N)⁰ ≤ (NovikovSeries R H N')⁰.comap (inclusion hN) := by
  intro a ha
  rcases AddMonoidHom.forall_pos_imp_pos_iff.1 hN with rfl | ⟨c, hc, rfl⟩
  · -- From the zero period map, `a` comes from a non-zero-divisor of the group ring.
    let e := addMonoidAlgebraRingEquiv (R := R) (H := H) (N := 0) rfl
    rw [Submonoid.mem_comap, ← e.apply_symm_apply a, inclusion_addMonoidAlgebraRingEquiv]
    exact ofAddMonoidAlgebra_mem_nonZeroDivisors
      (MulEquivClass.map_nonZeroDivisors e.symm ▸ Submonoid.mem_map_of_mem e.symm ha)
  · -- For a positive multiple of `N` the inclusion is a ring isomorphism.
    let e := RingEquiv.ofBijective (inclusion (R := R) hN) (inclusion_bijective hN fun h hh => by
      simpa [hc] using hh)
    exact MulEquivClass.map_nonZeroDivisors e ▸ Submonoid.mem_map_of_mem e ha

/-- The inclusion of Novikov completions induces an injective map of total rings of fractions, for
a finitely generated exponent group and coefficients without zero divisors. -/
theorem map_inclusion_injective (Q Q' : Type*) [CommRing Q] [CommRing Q']
    [Algebra (NovikovSeries R H N) Q] [IsFractionRing (NovikovSeries R H N) Q]
    [Algebra (NovikovSeries R H N') Q'] [IsFractionRing (NovikovSeries R H N') Q'] :
    Injective (IsLocalization.map Q' (inclusion (R := R) hN)
      (nonZeroDivisors_le_comap_inclusion hN) : Q →+* Q') :=
  IsLocalization.map_injective_of_injective_of_le_nonZeroDivisors Q Q' (inclusion_injective hN) _
    le_rfl

end NonZeroDivisors

section DeckUnits

variable [CommRing R] [AddCommGroup H] {N N' : H →+ ℝ} (hN : ∀ h, 0 < N h → 0 < N' h)
  {Q Q' : Type*} [CommRing Q] [Algebra (NovikovSeries R H N) Q] [CommRing Q']
  [Algebra (NovikovSeries R H N') Q']

/-- **The inclusion respects the deck units.** If a ring homomorphism `φ : Q →+* Q'` between
algebras over `Nov(R, H, N)` and `Nov(R, H, N')` is compatible with the inclusion, it sends the deck
unit `e^h` of `Q` to the deck unit `e^h` of `Q'`. So it descends to torsion classes
(`TauCeti.TorsionClass.map`). -/
theorem units_map_deckUnitsHom_of_comp_inclusion {φ : Q →+* Q'}
    (hφ : φ.comp (algebraMap (NovikovSeries R H N) Q) =
      (algebraMap (NovikovSeries R H N') Q').comp (inclusion hN))
    (h : Multiplicative H) :
    Units.map (φ : Q →* Q')
        (AddMonoidAlgebra.deckUnitsHom R
          ((algebraMap (NovikovSeries R H N) Q).comp ofAddMonoidAlgebra) h) =
      AddMonoidAlgebra.deckUnitsHom R
        ((algebraMap (NovikovSeries R H N') Q').comp ofAddMonoidAlgebra) h := by
  rw [AddMonoidAlgebra.units_map_deckUnitsHom, ← RingHom.comp_assoc, hφ, RingHom.comp_assoc,
    inclusion_comp_ofAddMonoidAlgebra]

end DeckUnits

end TauCeti.NovikovSeries
