/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CompletedIdeal
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Residue
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
public import TauCeti.RingTheory.DedekindDomain.Ideal.Squarefree
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Divisibility
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.FiniteIndexIdeal
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic

/-!
# Squarefree congruences on integral finite adeles

Reduction of an integral adele at a place has kernel the completion of the corresponding prime
ideal. Thus congruence modulo a squarefree product of primes can be tested in the individual
residue fields, and congruence modulo any ideal `N` depends only on the components at the places
dividing `N`. In valuation form, an integral adele lies in the completion of a prime power `vᵉ`
exactly when its `v`-component has valuation at most `exp (-e)`
(`IsDedekindDomain.FiniteAdeleRing.mem_completedIdeal_pow_iff` in `CompletedIdeal.lean`); for a
general `N` see `IsDedekindDomain.FiniteAdeleRing.mem_completedIdeal_iff_forall_valued_le`.

On everywhere-integral finite ideles, reduction at `v` is `1` exactly on the components congruent
to `1` modulo the maximal ideal, so its kernel is open and every character of the residue units,
read through it, is continuous.

For a place `v` dividing a nonzero ideal `𝔪`, reducing the class of `x ∈ Ô` in `R ⧸ 𝔪 ≃ Ô ⧸ 𝔪Ô`
at `v` gives the residue of the component `x_v`. Both facts use that the component at `v` of the
diagonal image of `r ∈ R` is the image of `r` in `𝒪_v`
(`IsDedekindDomain.FiniteAdeleRing.integralProj_algebraMap`). The residue map `Ô ⧸ 𝔪Ô → k_v` itself
is `IsDedekindDomain.HeightOneSpectrum.quotientCompletedIdealResidue`, defined for every ideal `𝔪`.

## References

`IsDedekindDomain.HeightOneSpectrum.quotientCompletedIdealResidue` plays the role of
`New.modulusResidue`, and
`IsDedekindDomain.FiniteAdeleRing.quotientMk_completedIdeal_eq_of_forall_integralProj_eq` is
adapted from a step of `New.Exchange.exists_semilocalModReduction`, both as used in
`src/New/Determinant/Exchange/TheoremForPartners.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean).

The deduction of `integralAdelesToQuotient_eq_of_forall_integralProj_eq` from the corresponding
equality modulo the completed ideal is from Tau Ceti PR #65190.
-/

public section

namespace IsDedekindDomain.FiniteAdeleRing

variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
  [Algebra R K] [IsFractionRing R K]

/-- The component at `v` of the diagonal image of `r ∈ R` in `Ô` is the image of `r` in `𝒪_v`. -/
@[simp]
theorem integralProj_algebraMap (v : HeightOneSpectrum R) (r : R) :
    integralProj K v (algebraMap R (integralAdeles R K) r) =
      algebraMap R (v.adicCompletionIntegers K) r := by
  apply Subtype.ext
  rw [coe_integralProj_apply, Subalgebra.coe_algebraMap, IsScalarTower.algebraMap_apply R K,
    FiniteAdeleRing.algebraMap_apply (R := R) (K := K),
    v.algebraMap_adicCompletionIntegers_apply (K := K)]

end IsDedekindDomain.FiniteAdeleRing

namespace IsDedekindDomain.HeightOneSpectrum

open FiniteAdeleRing

variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
  [Algebra R K] [IsFractionRing R K]

/-- An integral adele lies in the completed prime ideal precisely when its local residue is zero. -/
theorem residue_integralProj_eq_zero_iff (v : HeightOneSpectrum R) (x : integralAdeles R K) :
    IsLocalRing.residue _ (integralProj K v x) = 0 ↔ x ∈ completedIdeal K v.asIdeal := by
  have hzero (y : integralAdeles R K) (hy : y ∈ completedIdeal K v.asIdeal) :
      IsLocalRing.residue _ (integralProj K v y) = 0 := by
    rw [IsLocalRing.residue_eq_zero_iff, ← pow_one (IsLocalRing.maximalIdeal _),
      v.mem_maximalIdeal_pow_iff, coe_integralProj_apply]
    exact valued_le_of_mem_completedIdeal (by rw [pow_one]) hy
  refine ⟨fun hx ↦ ?_, hzero x⟩
  -- Replace the adele modulo the completed ideal by a diagonal integer, whose residue is known.
  obtain ⟨r, hr⟩ := exists_sub_mem_completedIdeal v.ne_bot x
  have he := hzero _ hr
  rw [map_sub, map_sub, hx, zero_sub, neg_eq_zero, integralProj_algebraMap] at he
  have hr' : r ∈ v.asIdeal := by
    simpa only [map_zero, sub_zero] using
      (v.residue_algebraMap_adicCompletionIntegers_eq_iff (K := K) (x := r) (y := 0)).mp
        (by simpa only [map_zero] using he)
  simpa using add_mem hr (algebraMap_mem_completedIdeal (K := K) hr')

variable (K) in
/-- For a place `v` dividing the ideal `N`, the residue map `Ô ⧸ NÔ → 𝒪_v ⧸ 𝔭_v` at `v`. -/
noncomputable def quotientCompletedIdealResidue (v : HeightOneSpectrum R) {N : Ideal R}
    (h : N ≤ v.asIdeal) :
    integralAdeles R K ⧸ completedIdeal K N →+*
      IsLocalRing.ResidueField (v.adicCompletionIntegers K) :=
  Ideal.Quotient.lift _ ((IsLocalRing.residue _).comp (integralProj K v)) fun x hx ↦
    (v.residue_integralProj_eq_zero_iff x).2 (completedIdeal_mono K h hx)

/-- The residue at `v` of the class of `x ∈ Ô` is the residue of the component `x_v`. -/
@[simp]
theorem quotientCompletedIdealResidue_mk (v : HeightOneSpectrum R) {N : Ideal R}
    (h : N ≤ v.asIdeal) (x : integralAdeles R K) :
    v.quotientCompletedIdealResidue K h (Ideal.Quotient.mk _ x) =
      IsLocalRing.residue _ (integralProj K v x) :=
  Ideal.Quotient.lift_mk _ _ _

/-- For ideals `N₂ ≤ N₁ ≤ v.asIdeal`, the residue map `Ô ⧸ N₂Ô → k_v` factors through
`Ô ⧸ N₁Ô`. -/
@[simp]
theorem quotientCompletedIdealResidue_factor (v : HeightOneSpectrum R) {N₁ N₂ : Ideal R}
    (h₁ : N₁ ≤ v.asIdeal) (h₂ : N₂ ≤ N₁) (x : integralAdeles R K ⧸ completedIdeal K N₂) :
    v.quotientCompletedIdealResidue K h₁
        (Ideal.Quotient.factor (completedIdeal_mono K h₂) x) =
      v.quotientCompletedIdealResidue K (h₂.trans h₁) x := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [Ideal.Quotient.factor_mk, quotientCompletedIdealResidue_mk,
    quotientCompletedIdealResidue_mk]

/-- For a unit of the integral adeles, congruence to `1` modulo the completed prime `v`
is equivalent to reduction of its finite idele to `1` at `v`. -/
theorem sub_one_mem_completedIdeal_iff_integralUnitsReduction_eq_one
    (v : HeightOneSpectrum R) (a : (integralAdeles R K)ˣ) (z : integralUnits R K)
    (hz : Units.map (integralAdeles R K).val.toRingHom a = z.val) :
    (a : integralAdeles R K) - 1 ∈ completedIdeal K v.asIdeal ↔
      v.integralUnitsReduction z = 1 := by
  rw [← v.residue_integralProj_eq_zero_iff, map_sub, map_sub, map_one, map_one,
    sub_eq_zero, v.residue_integralProj_units a z hz, Units.ext_iff, Units.val_one]

/-- An everywhere-integral finite idele reduces to `1` at `v` exactly when its component at `v`
is congruent to `1` modulo the maximal ideal of `𝒪_v`. -/
theorem integralUnitsReduction_eq_one_iff (v : HeightOneSpectrum R) (x : integralUnits R K) :
    v.integralUnitsReduction x = 1 ↔
      Valued.v ((unitsProj K v x : v.adicCompletion K) - 1) ≤ WithZero.exp (-1) := by
  have hu : unitsProj K v x ∈ (v.adicCompletionIntegers K).unitGroup :=
    (Valuation.mem_unitGroup_iff _ Valued.v _).2 (by
      simpa only [coe_unitsProj_apply] using mem_integralUnits_iff.1 x.property v)
  rw [v.integralUnitsReduction_eq_of_unitsProj_eq x ⟨_, hu⟩ rfl, Units.ext_iff,
    ValuationSubring.coe_unitGroupToResidueFieldUnits_apply, Units.val_one]
  refine (Ideal.Quotient.mk_eq_one_iff_sub_mem _).trans ?_
  rw [← pow_one (IsLocalRing.maximalIdeal _), v.mem_maximalIdeal_pow_iff]
  simp

/-- The everywhere-integral finite ideles reducing to `1` at `v` form an open subgroup. -/
theorem isOpen_ker_integralUnitsReduction (v : HeightOneSpectrum R) :
    IsOpen ((v.integralUnitsReduction (K := K)).ker : Set (integralUnits R K)) := by
  have h : ((v.integralUnitsReduction (K := K)).ker : Set (integralUnits R K)) =
      (fun x : integralUnits R K ↦ (unitsProj K v x : v.adicCompletion K) - 1) ⁻¹'
        {z | Valued.v z ≤ WithZero.exp (-1)} := by
    ext x
    simp only [SetLike.mem_coe, MonoidHom.mem_ker, Set.mem_preimage, Set.mem_ofPred_eq,
      integralUnitsReduction_eq_one_iff]
  rw [h]
  exact (v.isOpen_setOf_valued_le (K := K) WithZero.exp_ne_zero).preimage
    ((Units.continuous_val.comp ((continuous_unitsProj v).comp continuous_subtypeVal)).sub
      continuous_const)

/-- A homomorphism out of the residue units at `v`, read on the everywhere-integral finite
ideles through reduction at `v`, is continuous for every topology on its target. -/
theorem continuous_comp_integralUnitsReduction {M : Type*} [MulOneClass M] [TopologicalSpace M]
    (v : HeightOneSpectrum R)
    (φ : (IsLocalRing.ResidueField (v.adicCompletionIntegers K))ˣ →* M) :
    Continuous (φ.comp (v.integralUnitsReduction (K := K))) :=
  (φ.comp v.integralUnitsReduction).continuous_of_isOpen_ker <|
    Subgroup.isOpen_mono (fun _ hx ↦ by simp [MonoidHom.mem_ker.mp hx])
      (isOpen_ker_integralUnitsReduction v)

/-- For a place `v` dividing a nonzero ideal `𝔪`, the residue maps at `v` of `R ⧸ 𝔪` and of
`Ô ⧸ 𝔪Ô` agree under `R ⧸ 𝔪 ≃ Ô ⧸ 𝔪Ô`. -/
@[simp]
theorem quotientResidue_quotientEquivQuotientCompletedIdeal_symm (v : HeightOneSpectrum R)
    {𝔪 : Ideal R} (h𝔪 : 𝔪 ≠ ⊥) (h : 𝔪 ≤ v.asIdeal)
    (x : integralAdeles R K ⧸ completedIdeal K 𝔪) :
    v.quotientResidue K h ((quotientEquivQuotientCompletedIdeal K h𝔪).symm x) =
      v.quotientCompletedIdealResidue K h x := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [quotientCompletedIdealResidue_mk]
  obtain ⟨r, hr⟩ := exists_sub_mem_completedIdeal h𝔪 x
  have hx : Ideal.Quotient.mk _ x =
      quotientEquivQuotientCompletedIdeal K h𝔪 (Ideal.Quotient.mk 𝔪 r) := by
    rw [quotientEquivQuotientCompletedIdeal_mk]
    exact Ideal.Quotient.eq.2 hr
  rw [hx, RingEquiv.symm_apply_apply, v.quotientResidue_mk]
  -- `x` and the diagonal image of `r` are congruent modulo `𝔪Ô ⊆ 𝔭_v Ô`.
  have hv := completedIdeal_mono K h hr
  rw [← v.residue_integralProj_eq_zero_iff, map_sub, map_sub, sub_eq_zero] at hv
  rw [hv, integralProj_algebraMap]

end IsDedekindDomain.HeightOneSpectrum

namespace IsDedekindDomain.FiniteAdeleRing

/-- An integral adele belongs to the completion of a squarefree product of prime ideals
if and only if its residue at each specified place is zero. -/
theorem mem_completedIdeal_prod_asIdeal_iff {R K : Type*} [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] (S : Finset (HeightOneSpectrum R))
    (x : integralAdeles R K) :
    x ∈ completedIdeal K (∏ v ∈ S, v.asIdeal) ↔
      ∀ v ∈ S, IsLocalRing.residue _ (integralProj K v x) = 0 := by
  rw [completedIdeal_prod_eq_iInf K (fun v _ w _ hvw ↦ v.isCoprime_of_ne w hvw)]
  simp only [Submodule.mem_iInf, HeightOneSpectrum.residue_integralProj_eq_zero_iff]

/-- Two elements of `Ô ⧸ NÔ`, where `N = ∏ v ∈ S, v` is a squarefree product of prime ideals,
agree if their residues at every place `v ∈ S` agree. -/
theorem eq_of_forall_quotientCompletedIdealResidue_eq {R K : Type*} [CommRing R]
    [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    {N : Ideal R} {S : Finset (HeightOneSpectrum R)} (hN : N = ∏ v ∈ S, v.asIdeal)
    {x y : integralAdeles R K ⧸ completedIdeal K N}
    (h : ∀ v (hv : v ∈ S),
      v.quotientCompletedIdealResidue K
        (hN.le.trans (HeightOneSpectrum.prod_asIdeal_le_asIdeal_iff.mpr hv)) x =
      v.quotientCompletedIdealResidue K
        (hN.le.trans (HeightOneSpectrum.prod_asIdeal_le_asIdeal_iff.mpr hv)) y) : x = y := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [Ideal.Quotient.eq, hN, mem_completedIdeal_prod_asIdeal_iff]
  intro v hv
  have hv' := h v hv
  simp only [HeightOneSpectrum.quotientCompletedIdealResidue_mk] at hv'
  rw [map_sub, map_sub, hv', sub_self]

/-- An integral adele whose components vanish at every place dividing the ideal `N` lies in the
completion `NÔ` of `N`. -/
theorem mem_completedIdeal_of_forall_integralProj_eq_zero {R K : Type*} [CommRing R]
    [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K] {N : Ideal R}
    {x : integralAdeles R K}
    (hx : ∀ v : HeightOneSpectrum R, N ≤ v.asIdeal → integralProj K v x = 0) :
    x ∈ completedIdeal K N := by
  rcases eq_or_ne N ⊥ with rfl | hN
  · -- For `N = 0` every component of `x` vanishes.
    have hx0 : x = 0 := (integralAdelesEquivPi K).injective <| funext fun v ↦ by
      rw [integralAdelesEquivPi_apply, hx v bot_le, map_zero, Pi.zero_apply]
    rw [hx0]
    exact zero_mem _
  -- `NÔ` is generated by a finite idele `t` that is a unit at every place not dividing `N`.
  obtain ⟨t, ht⟩ := toFractionalIdeal_surjective (R := R) (K := K)
    (FractionalIdeal.mk0 K ⟨N, mem_nonZeroDivisors_of_ne_zero hN⟩)
  rw [completedIdeal_eq_span_singleton hN ht, Ideal.mem_span_singleton,
    dvd_iff_forall_integralProj_dvd]
  intro v
  by_cases hv : N ≤ v.asIdeal
  · rw [hx v hv]
    exact dvd_zero _
  refine IsUnit.dvd (not_not.mp fun hu ↦ hv ?_)
  rw [← comap_completedIdeal (K := K) (.inl hN),
    ← comap_completedIdeal (K := K) (.inl v.ne_bot), completedIdeal_eq_span_singleton hN ht]
  refine Ideal.comap_mono ((Ideal.span_singleton_le_iff_mem _).2 ?_)
  exact (v.residue_integralProj_eq_zero_iff _).1 ((IsLocalRing.residue_eq_zero_iff _).2
    ((IsLocalRing.mem_maximalIdeal _).2 (mem_nonunits_iff.2 hu)))

/-- Two integral finite adeles with the same components at the places dividing `N` are congruent
modulo `NÔ`. -/
theorem quotientMk_completedIdeal_eq_of_forall_integralProj_eq {R K : Type*} [CommRing R]
    [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K] {N : Ideal R}
    {x y : integralAdeles R K}
    (h : ∀ v : HeightOneSpectrum R, N ≤ v.asIdeal → integralProj K v x = integralProj K v y) :
    Ideal.Quotient.mk (completedIdeal K N) x = Ideal.Quotient.mk _ y :=
  Ideal.Quotient.eq.2 <| mem_completedIdeal_of_forall_integralProj_eq_zero fun v hv ↦ by
    rw [map_sub, h v hv, sub_self]

/-- Reduction modulo a nonzero ideal depends only on the components at its prime divisors. -/
theorem integralAdelesToQuotient_eq_of_forall_integralProj_eq {R K : Type*} [CommRing R]
    [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K] {N : Ideal R}
    (hN : N ≠ ⊥) {x y : integralAdeles R K}
    (h : ∀ v : HeightOneSpectrum R, N ≤ v.asIdeal → integralProj K v x = integralProj K v y) :
    integralAdelesToQuotient K hN x = integralAdelesToQuotient K hN y := by
  rw [integralAdelesToQuotient_apply, integralAdelesToQuotient_apply,
    quotientMk_completedIdeal_eq_of_forall_integralProj_eq h]

end IsDedekindDomain.FiniteAdeleRing
