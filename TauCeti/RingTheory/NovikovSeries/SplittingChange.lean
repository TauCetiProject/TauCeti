/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import TauCeti.RingTheory.NovikovSeries.PeriodKernel
import TauCeti.RingTheory.Ideal.MinimalPrime.Basic
import TauCeti.RingTheory.Localization.FractionRing
import TauCeti.Algebra.MonoidAlgebra.Units
import Mathlib.Topology.Algebra.Group.Neighborhood

/-!
# The field components of a Novikov total quotient do not depend on the splitting

Let `N : H →+ ℝ` be a period homomorphism. A splitting `e : H ≃+ F × T` whose second factor lies
in the period kernel and whose period map `splitPeriod N e` on `F` is injective identifies
`Nov(R, H, N)` with `Nov(R[T], F, N|F)` (`TauCeti.NovikovSeries.splitRingEquiv`). When `R[T]` is
reduced with finitely many minimal primes, it embeds a total ring of fractions `Q` of
`Nov(R, H, N)` into the product, over the minimal primes `𝔭` of `R[T]`, of the Novikov fields
`Nov(Frac(R[T] ⧸ 𝔭), F, N|F)` (`TauCeti.NovikovSeries.splitFractionReduction`). The orders of these
Novikov fields give the period topology of the total quotient, in which torsion is cutoff
continuous. This file proves that these orders, and so that topology, do not depend on the
splitting.

For two such splittings `e : H ≃+ F × T` and `e' : H ≃+ F' × T'`, both second factors are the
period kernel, so `e' ∘ e⁻¹` sends `(x, t)` to `(β x, φ x + α t)`
(`TauCeti.NovikovSeries.apply_symm_eq_splitBaseEquiv_splitShift_add_splitKernelEquiv`):
`α : T ≃+ T'` (`TauCeti.NovikovSeries.splitKernelEquiv`) and `β : F ≃+ F'`
(`TauCeti.NovikovSeries.splitBaseEquiv`) are additive equivalences, `β` preserves periods
(`TauCeti.NovikovSeries.splitPeriod_splitBaseEquiv`), and `φ : F →+ T'`
(`TauCeti.NovikovSeries.splitShift`) is a homomorphism. The two splittings of a series therefore
differ by the relabelling `α` of the coefficients in the group ring, the relabelling `β` of the
exponents and the multiplication of the coefficient at `x` by the unit `e^{φ x}` of `R[T']`
(`TauCeti.NovikovSeries.coeff_splitRingEquiv_splitBaseEquiv`).

Through the ring isomorphism `R[T] ≃ R[T']` induced by `α`, the minimal primes of `R[T']`
correspond to those of `R[T]` (`TauCeti.NovikovSeries.splitMinimalPrimesEquiv`), with isomorphic
residue fields (`TauCeti.NovikovSeries.splitResidueEquiv`). For each minimal prime `𝔭'` of `R[T']`
the comparison `TauCeti.NovikovSeries.splitComparison` from the Novikov field of the corresponding
minimal prime of `R[T]` to that of `𝔭'` relabels the coefficients and the exponents and twists by
the units `e^{φ x}`. It carries the component of the first embedding to the component of the
second, on series (`TauCeti.NovikovSeries.minimalPrimeReduction_splitRingEquiv`) and on the whole
total ring of fractions (`TauCeti.NovikovSeries.splitFractionReduction_eq_splitComparison`). Since
it preserves the period filtrations exactly
(`TauCeti.NovikovSeries.splitComparison_mem_periodFiltration_iff`), the two splittings give

* the same period filtration on each component
  (`TauCeti.NovikovSeries.splitFractionReduction_mem_periodFiltration_iff_splitMinimalPrimesEquiv`),
  the same order (`TauCeti.NovikovSeries.order_splitFractionReduction_splitMinimalPrimesEquiv`) and
  the same zero components
  (`TauCeti.NovikovSeries.splitFractionReduction_eq_zero_iff_splitMinimalPrimesEquiv`);
* the same topology on the total ring of fractions
  (`TauCeti.NovikovSeries.induced_splitFractionReduction`).

## Main definitions

* `TauCeti.NovikovSeries.splitKernelEquiv`, `TauCeti.NovikovSeries.splitBaseEquiv`,
  `TauCeti.NovikovSeries.splitShift`: the components of the change of splitting.
* `TauCeti.NovikovSeries.splitMinimalPrimesEquiv`: the bijection of the minimal primes of the two
  kernel group rings.
* `TauCeti.NovikovSeries.splitComparison`: the comparison of the corresponding Novikov fields.

## Main results

* `TauCeti.NovikovSeries.splitFractionReduction_eq_splitComparison`: the components of the two
  embeddings correspond under the comparison.
* `TauCeti.NovikovSeries.splitFractionReduction_mem_periodFiltration_iff_splitMinimalPrimesEquiv`,
  `TauCeti.NovikovSeries.order_splitFractionReduction_splitMinimalPrimesEquiv`,
  `TauCeti.NovikovSeries.splitFractionReduction_eq_zero_iff_splitMinimalPrimesEquiv`: the period
  filtrations, orders and zero components do not depend on the splitting.
* `TauCeti.NovikovSeries.induced_splitFractionReduction`: the topology induced on the total ring of
  fractions does not depend on the splitting.

## References

* M. Hutchings, *Reidemeister torsion in generalized Morse theory*, Forum Math. 14 (2002),
  §2.1 (the field components of the total ring of fractions of a Novikov ring, their embeddings
  into Novikov rings over fields and the order of Definition 2.6).
-/

public section

noncomputable section

open Function Topology

namespace TauCeti

namespace NovikovSeries

/-! ### Two splittings of the exponent group -/

section Splittings

variable {H F T F' T' : Type*} [AddCommGroup H] [AddCommGroup F] [AddCommGroup T]
  [AddCommGroup F'] [AddCommGroup T'] {N : H →+ ℝ} {e : H ≃+ F × T} {e' : H ≃+ F' × T'}
  (hN : ∀ t, N (e.symm (0, t)) = 0) (hN' : ∀ t, N (e'.symm (0, t)) = 0)
  (hinj : Injective (splitPeriod N e)) (hinj' : Injective (splitPeriod N e'))

include hN hN' hinj' in
/-- If both second factors lie in the period kernel and the period map on `F'` is injective, then
`e'` sends the second factor of `e` into its own second factor. -/
theorem fst_apply_symm_zero (t : T) : (e' (e.symm (0, t))).1 = 0 :=
  hinj' <| by rw [← apply_eq_splitPeriod hN', hN, map_zero]

include hN hN' hinj' in
/-- Going from the second factor of `e` to that of `e'` and back is the identity. -/
private theorem snd_apply_symm_zero_snd_apply_symm_zero (t : T) :
    (e (e'.symm (0, (e' (e.symm (0, t))).2))).2 = t := by
  have h : e' (e.symm (0, t)) = (0, (e' (e.symm (0, t))).2) :=
    Prod.ext (fst_apply_symm_zero hN hN' hinj' t) rfl
  rw [← h]
  simp

include hN hN' hinj in
/-- Going from the first factor of `e` to that of `e'` and back is the identity. -/
private theorem fst_apply_symm_fst_apply_symm (x : F) :
    (e (e'.symm ((e' (e.symm (x, 0))).1, 0))).1 = x := by
  have h : ((e' (e.symm (x, 0))).1, (0 : T')) =
      e' (e.symm (x, 0)) - (0, (e' (e.symm (x, 0))).2) := by
    ext <;> simp
  rw [h, map_sub, map_sub]
  simp [fst_apply_symm_zero hN' hN hinj]

/-- The identification `α : T ≃+ T'` of the second factors of two splittings whose second factors
are the period kernel: `e' (e⁻¹ (0, t)) = (0, α t)`. -/
def splitKernelEquiv : T ≃+ T' where
  toFun t := (e' (e.symm (0, t))).2
  invFun t' := (e (e'.symm (0, t'))).2
  left_inv := snd_apply_symm_zero_snd_apply_symm_zero hN hN' hinj'
  right_inv := snd_apply_symm_zero_snd_apply_symm_zero hN' hN hinj
  map_add' t u := by
    have h : ((0 : F), t + u) = (0, t) + (0, u) := by rw [Prod.mk_add_mk, add_zero]
    rw [h, map_add, map_add, Prod.snd_add]

@[simp]
theorem splitKernelEquiv_apply (t : T) :
    splitKernelEquiv hN hN' hinj hinj' t = (e' (e.symm (0, t))).2 :=
  (rfl)

@[simp]
theorem splitKernelEquiv_symm_apply (t' : T') :
    (splitKernelEquiv hN hN' hinj hinj').symm t' = (e (e'.symm (0, t'))).2 :=
  (rfl)

/-- The identification `β : F ≃+ F'` of the first factors of two splittings whose second factors
are the period kernel: the first component of `e' (e⁻¹ (x, 0))`. -/
def splitBaseEquiv : F ≃+ F' where
  toFun x := (e' (e.symm (x, 0))).1
  invFun x' := (e (e'.symm (x', 0))).1
  left_inv := fst_apply_symm_fst_apply_symm hN hN' hinj
  right_inv := fst_apply_symm_fst_apply_symm hN' hN hinj'
  map_add' x y := by
    have h : (x + y, (0 : T)) = (x, 0) + (y, 0) := by rw [Prod.mk_add_mk, add_zero]
    rw [h, map_add, map_add, Prod.fst_add]

theorem splitBaseEquiv_apply (x : F) :
    splitBaseEquiv hN hN' hinj hinj' x = (e' (e.symm (x, 0))).1 :=
  (rfl)

@[simp]
theorem splitBaseEquiv_symm_apply (x' : F') :
    (splitBaseEquiv hN hN' hinj hinj').symm x' = (e (e'.symm (x', 0))).1 :=
  (rfl)

/-- The **period of the identification of the first factors**: `β` preserves periods. -/
theorem splitPeriod_splitBaseEquiv (x : F) :
    splitPeriod N e' (splitBaseEquiv hN hN' hinj hinj' x) = splitPeriod N e x := by
  rw [splitBaseEquiv_apply, ← apply_eq_splitPeriod hN', splitPeriod_apply]

variable (e e') in
/-- The shift `φ : F →+ T'` between two splittings: the second component of `e' (e⁻¹ (x, 0))`. -/
def splitShift : F →+ T' :=
  (AddMonoidHom.snd F' T').comp
    ((e'.toAddMonoidHom.comp e.symm.toAddMonoidHom).comp (AddMonoidHom.inl F T))

@[simp]
theorem splitShift_apply (x : F) : splitShift e e' x = (e' (e.symm (x, 0))).2 :=
  (rfl)

/-- **The change of splitting**: `e' (e⁻¹ (x, t)) = (β x, φ x + α t)`. -/
theorem apply_symm_eq_splitBaseEquiv_splitShift_add_splitKernelEquiv (x : F) (t : T) :
    e' (e.symm (x, t)) =
      (splitBaseEquiv hN hN' hinj hinj' x,
        splitShift e e' x + splitKernelEquiv hN hN' hinj hinj' t) := by
  have h : (x, t) = (x, (0 : T)) + (0, t) := by rw [Prod.mk_add_mk, add_zero, zero_add]
  rw [h, map_add, map_add]
  ext <;> simp [fst_apply_symm_zero hN hN' hinj', splitBaseEquiv_apply]

/-- **The inverse change of splitting**: `e'⁻¹ (β x, t') = e⁻¹ (x, α⁻¹ (t' - φ x))`. -/
private theorem symm_apply_splitBaseEquiv (x : F) (t' : T') :
    e'.symm (splitBaseEquiv hN hN' hinj hinj' x, t') =
      e.symm (x, (splitKernelEquiv hN hN' hinj hinj').symm (t' - splitShift e e' x)) := by
  apply e'.injective
  rw [AddEquiv.apply_symm_apply,
    apply_symm_eq_splitBaseEquiv_splitShift_add_splitKernelEquiv hN hN' hinj hinj',
    AddEquiv.apply_symm_apply, add_sub_cancel]

end Splittings

/-! ### The change of splitting on series -/

section Series

variable {R H F T F' T' : Type*} [CommRing R] [AddCommGroup H] [AddCommGroup F] [AddCommGroup T]
  [AddCommGroup F'] [AddCommGroup T'] {N : H →+ ℝ} {e : H ≃+ F × T} {e' : H ≃+ F' × T'}
  (hN : ∀ t, N (e.symm (0, t)) = 0) (hN' : ∀ t, N (e'.symm (0, t)) = 0)
  (hinj : Injective (splitPeriod N e)) (hinj' : Injective (splitPeriod N e'))

/-- **The two splittings of a series.** The coefficient at `β x` of the second splitting is the
coefficient at `x` of the first one, relabelled along `α` and multiplied by `e^{φ x}`. -/
theorem coeff_splitRingEquiv_splitBaseEquiv (a : NovikovSeries R H N) (x : F) :
    (splitRingEquiv e' hN' a).coeff (splitBaseEquiv hN hN' hinj hinj' x) =
      AddMonoidAlgebra.mapDomainRingEquiv R (splitKernelEquiv hN hN' hinj hinj')
          ((splitRingEquiv e hN a).coeff x) *
        AddMonoidAlgebra.single (splitShift e e' x) 1 := by
  refine AddMonoidAlgebra.ext <| Finsupp.ext fun t' => ?_
  simp only [coeff_coeff_splitRingEquiv, AddMonoidAlgebra.coeff_mul_single_apply,
    AddMonoidAlgebra.coeff_mapDomainRingEquiv, Finsupp.equivMapDomain_apply, mul_one,
    AddEquiv.coe_toEquiv_symm, symm_apply_splitBaseEquiv hN hN' hinj hinj', sub_eq_add_neg]

/-- The ring isomorphism `R[T] ≃+* R[T']` induced by `α`. -/
abbrev splitKernelRingEquiv :
    AddMonoidAlgebra R T ≃+* AddMonoidAlgebra R T' :=
  AddMonoidAlgebra.mapDomainRingEquiv R (splitKernelEquiv hN hN' hinj hinj')

/-- The **minimal primes of the two kernel group rings** correspond: a minimal prime `𝔭'` of
`R[T']` pulls back along the isomorphism `R[T] ≃+* R[T']` induced by `α` to a minimal prime of
`R[T]`. -/
def splitMinimalPrimesEquiv :
    minimalPrimes (AddMonoidAlgebra R T') ≃ minimalPrimes (AddMonoidAlgebra R T) :=
  (minimalPrimes.equivOfRingEquiv (splitKernelRingEquiv hN hN' hinj hinj')).symm

@[simp]
theorem coe_splitMinimalPrimesEquiv (𝔭' : minimalPrimes (AddMonoidAlgebra R T')) :
    (splitMinimalPrimesEquiv hN hN' hinj hinj' 𝔭').val =
      𝔭'.val.comap (splitKernelRingEquiv (R := R) hN hN' hinj hinj') :=
  (rfl)

@[simp]
theorem coe_splitMinimalPrimesEquiv_symm (𝔭 : minimalPrimes (AddMonoidAlgebra R T)) :
    ((splitMinimalPrimesEquiv hN hN' hinj hinj').symm 𝔭).val =
      𝔭.val.comap (splitKernelRingEquiv (R := R) hN hN' hinj hinj').symm :=
  (rfl)

/-- The isomorphism of the residue fields of corresponding minimal primes of the two kernel group
rings. -/
def splitResidueEquiv (𝔭' : minimalPrimes (AddMonoidAlgebra R T')) :
    FractionRing (AddMonoidAlgebra R T ⧸ (splitMinimalPrimesEquiv hN hN' hinj hinj' 𝔭').val) ≃+*
      FractionRing (AddMonoidAlgebra R T' ⧸ 𝔭'.val) :=
  (splitKernelRingEquiv hN hN' hinj hinj').fractionRingQuotientComap 𝔭'.val

/-- The isomorphism of residue fields reduces `α`. -/
@[simp]
theorem splitResidueEquiv_algebraMap_mk (𝔭' : minimalPrimes (AddMonoidAlgebra R T'))
    (c : AddMonoidAlgebra R T) :
    splitResidueEquiv hN hN' hinj hinj' 𝔭'
        (algebraMap _ _ (Ideal.Quotient.mk (splitMinimalPrimesEquiv hN hN' hinj hinj' 𝔭').val c)) =
      algebraMap _ _ (Ideal.Quotient.mk 𝔭'.val (splitKernelRingEquiv hN hN' hinj hinj' c)) :=
  RingEquiv.fractionRingQuotientComap_algebraMap_mk _ _ c

/-- The character `x' ↦ e^{φ (β⁻¹ x')}` of `F'` in the residue field of a minimal prime of
`R[T']`, by which the comparison of Novikov fields twists. -/
private def splitShiftCharacter (𝔭' : minimalPrimes (AddMonoidAlgebra R T')) :
    Multiplicative F' →* FractionRing (AddMonoidAlgebra R T' ⧸ 𝔭'.val) :=
  ((algebraMap _ (FractionRing (AddMonoidAlgebra R T' ⧸ 𝔭'.val))).toMonoidHom.comp
      (Ideal.Quotient.mk 𝔭'.val).toMonoidHom).comp
    ((AddMonoidAlgebra.of R T').comp (AddMonoidHom.toMultiplicative
      ((splitShift e e').comp (splitBaseEquiv hN hN' hinj hinj').symm.toAddMonoidHom)))

private theorem splitShiftCharacter_ofAdd (𝔭' : minimalPrimes (AddMonoidAlgebra R T'))
    (x : F) :
    splitShiftCharacter hN hN' hinj hinj' 𝔭' (.ofAdd (splitBaseEquiv hN hN' hinj hinj' x)) =
      algebraMap _ _
        (Ideal.Quotient.mk 𝔭'.val (AddMonoidAlgebra.single (splitShift e e' x) 1)) := by
  simp [splitShiftCharacter]

/-- The **comparison of the Novikov fields** of corresponding minimal primes `𝔭` of `R[T]` and
`𝔭'` of `R[T']`: relabel the coefficients along the isomorphism of residue fields and the exponents
along `β`, and multiply the coefficient at `β x` by `e^{φ x}`. -/
def splitComparison (𝔭' : minimalPrimes (AddMonoidAlgebra R T')) :
    NovikovSeries
        (FractionRing (AddMonoidAlgebra R T ⧸ (splitMinimalPrimesEquiv hN hN' hinj hinj' 𝔭').val))
        F (splitPeriod N e) →+*
      NovikovSeries (FractionRing (AddMonoidAlgebra R T' ⧸ 𝔭'.val)) F' (splitPeriod N e') :=
  (twist (splitShiftCharacter hN hN' hinj hinj' 𝔭')).comp
    (mapRingHom (splitResidueEquiv hN hN' hinj hinj' 𝔭').toRingHom
      (splitBaseEquiv hN hN' hinj hinj').toAddMonoidHom
      ⟨1, one_pos, fun x => by
        simp only [AddEquiv.coe_toAddMonoidHom, splitPeriod_splitBaseEquiv, one_mul]⟩)

/-- The coefficient at `β x` of the comparison is `e^{φ x}` times the image of the coefficient at
`x`. -/
@[simp]
theorem coeff_splitComparison (𝔭' : minimalPrimes (AddMonoidAlgebra R T'))
    (b : NovikovSeries
      (FractionRing (AddMonoidAlgebra R T ⧸ (splitMinimalPrimesEquiv hN hN' hinj hinj' 𝔭').val))
      F (splitPeriod N e)) (x : F) :
    (splitComparison hN hN' hinj hinj' 𝔭' b).coeff (splitBaseEquiv hN hN' hinj hinj' x) =
      algebraMap _ _ (Ideal.Quotient.mk 𝔭'.val (AddMonoidAlgebra.single (splitShift e e' x) 1)) *
        splitResidueEquiv hN hN' hinj hinj' 𝔭' (b.coeff x) := by
  rw [splitComparison, RingHom.comp_apply, coeff_twist, splitShiftCharacter_ofAdd, mapRingHom_apply]
  congr 1
  exact coeff_map_of_injective _ (splitBaseEquiv hN hN' hinj hinj').toAddMonoidHom _
    (splitBaseEquiv hN hN' hinj hinj').injective b x

/-- **The comparison preserves the period filtrations exactly**: the comparison of `b` vanishes
below the period `C` exactly when `b` does. -/
theorem splitComparison_mem_periodFiltration_iff (𝔭' : minimalPrimes (AddMonoidAlgebra R T'))
    {b : NovikovSeries
      (FractionRing (AddMonoidAlgebra R T ⧸ (splitMinimalPrimesEquiv hN hN' hinj hinj' 𝔭').val))
      F (splitPeriod N e)} {C : ℝ} :
    splitComparison hN hN' hinj hinj' 𝔭' b ∈ periodFiltration _ (splitPeriod N e') C ↔
      b ∈ periodFiltration _ (splitPeriod N e) C := by
  have hu (x : F) : IsUnit (algebraMap _ (FractionRing (AddMonoidAlgebra R T' ⧸ 𝔭'.val))
      (Ideal.Quotient.mk 𝔭'.val (AddMonoidAlgebra.single (splitShift e e' x) (1 : R)))) :=
    ((IsUnit.of_mul_eq_one _ (AddMonoidAlgebra.single_mul_single_neg _)).map _).map _
  simp only [mem_periodFiltration]
  constructor
  · intro h x hx
    have h' := h (splitBaseEquiv hN hN' hinj hinj' x) (by rwa [splitPeriod_splitBaseEquiv])
    rwa [coeff_splitComparison, (hu x).mul_right_eq_zero,
      map_eq_zero_iff _ (RingEquiv.injective _)] at h'
  · intro h x' hx'
    obtain ⟨x, rfl⟩ := (splitBaseEquiv hN hN' hinj hinj').surjective x'
    rw [splitPeriod_splitBaseEquiv] at hx'
    rw [coeff_splitComparison, h x hx', map_zero, mul_zero]

/-- The comparison vanishes exactly at `0`. -/
theorem splitComparison_eq_zero_iff (𝔭' : minimalPrimes (AddMonoidAlgebra R T'))
    {b : NovikovSeries
      (FractionRing (AddMonoidAlgebra R T ⧸ (splitMinimalPrimesEquiv hN hN' hinj hinj' 𝔭').val))
      F (splitPeriod N e)} :
    splitComparison hN hN' hinj hinj' 𝔭' b = 0 ↔ b = 0 := by
  refine ⟨fun h => eq_zero_of_forall_mem_periodFiltration fun C => ?_, fun h => by simp [h]⟩
  exact (splitComparison_mem_periodFiltration_iff hN hN' hinj hinj' 𝔭').1
    (h ▸ (periodFiltration _ _ C).zero_mem)

/-- **The comparison preserves orders.** -/
@[simp]
theorem order_splitComparison (𝔭' : minimalPrimes (AddMonoidAlgebra R T'))
    (b : NovikovSeries
      (FractionRing (AddMonoidAlgebra R T ⧸ (splitMinimalPrimesEquiv hN hN' hinj hinj' 𝔭').val))
      F (splitPeriod N e)) :
    (splitComparison hN hN' hinj hinj' 𝔭' b).order = b.order := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  have hb' : splitComparison hN hN' hinj hinj' 𝔭' b ≠ 0 :=
    (splitComparison_eq_zero_iff hN hN' hinj hinj' 𝔭').not.2 hb
  refine eq_of_forall_le_iff fun C => ?_
  rw [← mem_periodFiltration_iff_le_order hb', ← mem_periodFiltration_iff_le_order hb,
    splitComparison_mem_periodFiltration_iff]

/-- The comparison is an embedding for the period topologies. -/
theorem isInducing_splitComparison (𝔭' : minimalPrimes (AddMonoidAlgebra R T')) :
    IsInducing (splitComparison hN hN' hinj hinj' 𝔭') := by
  rw [IsTopologicalAddGroup.isInducing_iff_nhds_zero]
  refine hasBasis_nhds_zero.eq_of_same_basis ?_
  convert hasBasis_nhds_zero.comap (splitComparison hN hN' hinj hinj' 𝔭') using 1
  ext C b
  exact (splitComparison_mem_periodFiltration_iff hN hN' hinj hinj' 𝔭').symm

/-- **The components of the two splittings of a series correspond**: the component at `𝔭'` of
the reduction of the second splitting is the comparison of the component at the corresponding
minimal prime of the reduction of the first one. -/
theorem minimalPrimeReduction_splitRingEquiv (a : NovikovSeries R H N)
    (𝔭' : minimalPrimes (AddMonoidAlgebra R T')) :
    minimalPrimeReduction _ _ (splitRingEquiv e' hN' a) 𝔭' =
      splitComparison hN hN' hinj hinj' 𝔭'
        (minimalPrimeReduction _ _ (splitRingEquiv e hN a)
          (splitMinimalPrimesEquiv hN hN' hinj hinj' 𝔭')) := by
  ext x'
  obtain ⟨x, rfl⟩ := (splitBaseEquiv hN hN' hinj hinj').surjective x'
  simp [coeff_splitRingEquiv_splitBaseEquiv hN hN' hinj hinj', mul_comm]

end Series

/-! ### The total ring of fractions -/

section Fraction

variable {R H F T F' T' : Type*} [CommRing R] [AddCommGroup H] [AddCommGroup F] [AddCommGroup T]
  [AddCommGroup F'] [AddCommGroup T'] {N : H →+ ℝ} {e : H ≃+ F × T} {e' : H ≃+ F' × T'}
  (hN : ∀ t, N (e.symm (0, t)) = 0) (hN' : ∀ t, N (e'.symm (0, t)) = 0)
  [IsReduced (AddMonoidAlgebra R T)] (hfin : (minimalPrimes (AddMonoidAlgebra R T)).Finite)
  [IsReduced (AddMonoidAlgebra R T')] (hfin' : (minimalPrimes (AddMonoidAlgebra R T')).Finite)
  (hinj : Injective (splitPeriod N e)) (hinj' : Injective (splitPeriod N e'))
  (Q : Type*) [CommRing Q] [Algebra (NovikovSeries R H N) Q]
  [IsFractionRing (NovikovSeries R H N) Q]

/-- **The field components of the two splittings correspond**: the component at `𝔭'` of the
embedding of the total ring of fractions through the second splitting is the comparison of the
component at the corresponding minimal prime of the embedding through the first one. -/
theorem splitFractionReduction_eq_splitComparison (q : Q)
    (𝔭' : minimalPrimes (AddMonoidAlgebra R T')) :
    splitFractionReduction hN' hfin' hinj' Q q 𝔭' =
      splitComparison hN hN' hinj hinj' 𝔭'
        (splitFractionReduction hN hfin hinj Q q
          (splitMinimalPrimesEquiv hN hN' hinj hinj' 𝔭')) := by
  have h : (Pi.evalRingHom _ 𝔭').comp (splitFractionReduction hN' hfin' hinj' Q) =
      (splitComparison hN hN' hinj hinj' 𝔭').comp
        ((Pi.evalRingHom _ (splitMinimalPrimesEquiv hN hN' hinj hinj' 𝔭')).comp
          (splitFractionReduction hN hfin hinj Q)) :=
    IsLocalization.ringHom_ext (nonZeroDivisors (NovikovSeries R H N)) <| RingHom.ext fun a => by
      simp [minimalPrimeReduction_splitRingEquiv hN hN' hinj hinj']
  exact RingHom.congr_fun h q

/-- **The period filtration of each field component does not depend on the splitting.** -/
theorem splitFractionReduction_mem_periodFiltration_iff_splitMinimalPrimesEquiv (q : Q)
    (𝔭' : minimalPrimes (AddMonoidAlgebra R T')) {C : ℝ} :
    splitFractionReduction hN' hfin' hinj' Q q 𝔭' ∈ periodFiltration _ (splitPeriod N e') C ↔
      splitFractionReduction hN hfin hinj Q q (splitMinimalPrimesEquiv hN hN' hinj hinj' 𝔭') ∈
        periodFiltration _ (splitPeriod N e) C := by
  rw [splitFractionReduction_eq_splitComparison hN hN' hfin hfin' hinj hinj',
    splitComparison_mem_periodFiltration_iff]

/-- **The order of each field component does not depend on the splitting.** -/
theorem order_splitFractionReduction_splitMinimalPrimesEquiv (q : Q)
    (𝔭' : minimalPrimes (AddMonoidAlgebra R T')) :
    (splitFractionReduction hN' hfin' hinj' Q q 𝔭').order =
      (splitFractionReduction hN hfin hinj Q q
        (splitMinimalPrimesEquiv hN hN' hinj hinj' 𝔭')).order := by
  rw [splitFractionReduction_eq_splitComparison hN hN' hfin hfin' hinj hinj', order_splitComparison]

/-- **The vanishing components do not depend on the splitting.** -/
theorem splitFractionReduction_eq_zero_iff_splitMinimalPrimesEquiv (q : Q)
    (𝔭' : minimalPrimes (AddMonoidAlgebra R T')) :
    splitFractionReduction hN' hfin' hinj' Q q 𝔭' = 0 ↔
      splitFractionReduction hN hfin hinj Q q
        (splitMinimalPrimesEquiv hN hN' hinj hinj' 𝔭') = 0 := by
  rw [splitFractionReduction_eq_splitComparison hN hN' hfin hfin' hinj hinj',
    splitComparison_eq_zero_iff]

/-- **The period topology of the total ring of fractions does not depend on the splitting**: the
topologies induced by the embeddings into the products of Novikov fields agree. -/
theorem induced_splitFractionReduction :
    TopologicalSpace.induced (splitFractionReduction hN' hfin' hinj' Q) inferInstance =
      TopologicalSpace.induced (splitFractionReduction hN hfin hinj Q) inferInstance := by
  rw [induced_to_pi, induced_to_pi, ← (splitMinimalPrimesEquiv hN hN' hinj hinj').iInf_comp]
  refine iInf_congr fun 𝔭' => ?_
  have h : (fun q => splitFractionReduction hN' hfin' hinj' Q q 𝔭') =
      splitComparison hN hN' hinj hinj' 𝔭' ∘
        fun q => splitFractionReduction hN hfin hinj Q q
          (splitMinimalPrimesEquiv hN hN' hinj hinj' 𝔭') :=
    funext fun q => splitFractionReduction_eq_splitComparison hN hN' hfin hfin' hinj hinj' Q q 𝔭'
  rw [h, ← induced_compose, ← (isInducing_splitComparison hN hN' hinj hinj' 𝔭').eq_induced]

end Fraction

end NovikovSeries

end TauCeti
