/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Norm.AbsNorm

public import TauCeti.NumberTheory.LocalField.NormalizedValuation
public import TauCeti.NumberTheory.LocalField.Uniformizer
public import TauCeti.NumberTheory.LocalField.UnitFiltration.Basic
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ResidueField.Basic
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Transport
import TauCeti.Algebra.Group.Submonoid.Units
import TauCeti.Algebra.Order.GroupWithZero.WithZeroInt
import TauCeti.Topology.Algebra.Valued.DiscreteValuationRing

/-!
# The valuative relation on an adic completion

Let `R` be a Dedekind domain with fraction field `K` and let `v` be a height-one prime of `R`. The
completion `K_v` already carries the adic valuation `Valued.v`, with values in `ℤᵐ⁰`. This file
equips `K_v` with the valuative relation that valuation induces (Mathlib's instance
`IsDedekindDomain.HeightOneSpectrum.adicCompletion.instIsValuativeTopology` says that its existing
topology is the valuative topology), checks that the relation is nontrivial, and identifies the
ring of integers and the residue field of the valuative relation with the ones `K_v` already has.
When `K_v` is a nonarchimedean local field, the steps of its unit filtration are read off from
`Valued.v`.

## Main results

* `IsDedekindDomain.HeightOneSpectrum.not_isSquare_adicCompletion_of_valuation_eq_exp_of_not_even`:
  an element of odd order of vanishing at `v` is a nonsquare in the completion, which is the form a
  prime of a prescribed modulus supplies; the value of an element in the multiplicative value group
  of the adic valuation is read off through
  `IsDedekindDomain.HeightOneSpectrum.neg_log_valuation_eq_one_iff` in
  `TauCeti.RingTheory.DedekindDomain.AdicValuation.Basic`.

* `IsDedekindDomain.HeightOneSpectrum.integer_eq_adicCompletionIntegers`: the ring of integers of
  the valuative relation is `𝒪_v`; `coe_adicCompletionIntegers_eq_integer` is the set form and
  `mem_adicCompletionIntegers_iff_valuation_le_one` is the membership form,
  `isDiscreteValuationRing_integer_adicCompletion` records its unconditional discrete valuation
  ring structure, `valuation_integers_adicCompletionIntegers` packages it as
  `Valuation.Integers`, and `mem_maximalIdeal_integer_pow_iff` reads the powers of its maximal
  ideal as valuation bounds. `isUnit_natCast_integer_adicCompletion_iff` says a natural number is
  a unit of that ring exactly when it lies outside `v`.
* `IsDedekindDomain.HeightOneSpectrum.exists_mem_unitGroup_of_zpowers_residue_eq_top`: a unit of
  `𝒪[K_v]` with generating residue, read in the unit group of `𝒪_v`.
* `IsDedekindDomain.HeightOneSpectrum.residueFieldEquivAdicCompletion`: the residue field of the
  valuative relation is `R ⧸ v`; `residueFieldEquivAdicCompletion_apply_mk` describes it on a
  quotient representative.
* `IsDedekindDomain.HeightOneSpectrum.ringChar_residueField_adicCompletion_dvd_iff`: the residue
  characteristic of `K_v` divides `n` exactly when `n ∈ v`;
  `natCast_residueField_adicCompletion_eq_zero_iff` states `(n : 𝓀[K_v]) = 0 ↔ (n : R) ∈ v.asIdeal`,
  and `intCast_residueField_adicCompletion_eq_zero_iff` the same for an integer `n`.
* `IsDedekindDomain.HeightOneSpectrum.natCard_residueField_adicCompletion_eq_absNorm`: the
  `Nat.card` of that residue field is `Ideal.absNorm v.asIdeal`, both being `0` when the residue
  field is infinite.
* `IsDedekindDomain.HeightOneSpectrum.isNonarchimedeanLocalField_adicCompletion`: an adic
  completion with finite residue field is a nonarchimedean local field.
* `IsDedekindDomain.HeightOneSpectrum.normalizedValuationWithZero_adicCompletion`: the
  zero-preserving normalized valuation of such a completion is the inverse of its adic valuation;
  consequently a unit of `K_v` is a uniformizer exactly when its adic valuation is `exp (-1)`
  (`isUniformizer_iff_valued_eq_exp_neg_one`), an element of `K` of valuation `exp (-1)` is a
  uniformizer of `K_v` (`isUniformizer_unitsMap_algebraMap_iff`,
  `exists_isUniformizer_coe_eq_algebraMap`), `adicCompletionCongr` preserves
  uniformizers (`isUniformizer_unitsMap_adicCompletionCongr_iff`), and the fractional ideal `𝓂 ^ m`
  of the valuative relation is the ball `Valued.v x ≤ exp (-m)`
  (`valuation_le_uniformizer_zpow_iff_valued_le`).
* `IsDedekindDomain.HeightOneSpectrum.compactSpace_adicCompletionIntegers`: the local integer ring
  of an adic completion carrying a nonarchimedean local-field structure is compact;
  `compactSpace_valuationSubring_adicCompletion` is the form `(Valued.v).valuationSubring` used by
  the lemmas on `GL_n` over a valued field.
* `IsDedekindDomain.HeightOneSpectrum.mem_unitFiltration_adicCompletion_iff`: the unit filtration
  `U(K_v, n)` consists of the units `u` of `𝒪_v` with `Valued.v (u - 1) ≤ exp (-n)`; its
  depth-zero step is `Valued.v u = 1` (`mem_unitFiltration_zero_adicCompletion_iff`), which
  `unitsMap_algebraMap_mem_unitFiltration_zero_iff` reads on the units of `K`, and it is the
  subgroup of units of `𝒪_v` (`units_adicCompletionIntegers_eq_unitFiltration_zero`), the image of
  `𝒪_vˣ` in `K_vˣ` (`range_unitsMap_adicCompletionIntegers_eq_unitFiltration_zero`).
* `IsDedekindDomain.HeightOneSpectrum.coe_normalizedValuation_unitsMap_algebraMap`: on the units
  of `K`, the normalized valuation of `K_v` is the inverse of the `v`-adic valuation.
* `IsDedekindDomain.HeightOneSpectrum.toAdd_normalizedValuation_unitsMap_algebraMap`: additively,
  the normalized valuation of `a ∈ Kˣ` in `K_v` is the order of `a` at `v`.
* `IsDedekindDomain.HeightOneSpectrum.unitsMap_algebraMap_div_mem_unitFiltration_one_iff`: for a
  `v`-adic unit `t`, the quotient `s / t` is a principal unit of `K_v` exactly when `s ≡ t`
  modulo `v`.
* `IsDedekindDomain.HeightOneSpectrum.exists_forall_div_unitsMap_algebraMap_mem_unitFiltration`: a
  `v`-adic unit of `K_v` is congruent modulo `v ^ n` to all elements of a residue class of `R`.
* `IsDedekindDomain.HeightOneSpectrum.normalizedAbsoluteValue_adicCompletion_eq_nnnorm`: when `R`
  has finite quotients, the normalized absolute value of `K_v` coincides with its pinned `nnnorm`.

## Implementation notes

The valuative relation is the one induced by `Valued.v`, so `Valued.v` is `Valuation.Compatible`
with it and the generic comparison lemmas `Valuation.vle_iff_le` and `Valuation.vle_one_iff`
translate between the two languages; no comparison API specific to `K_v` is introduced.

The residue-field comparison rests on `residueFieldEquivAdicCompletionIntegers`, which compares
`R ⧸ v` with the residue field of `𝒪_v`; only the passage from `𝒪_v` to the ring of integers of the
valuative relation is added here.
-/

public section
noncomputable section

open ValuativeRel Valued.integer

open scoped WithZero

namespace IsDedekindDomain.HeightOneSpectrum

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] (v : HeightOneSpectrum R)

/-- The valuative relation on an adic completion induced by its canonical adic valuation. -/
noncomputable instance instValuativeRelAdicCompletion : ValuativeRel (v.adicCompletion K) :=
  .ofValuation Valued.v

/-- The canonical adic valuation is compatible with the valuative relation it induces. -/
instance instCompatibleValuedAdicCompletion :
    (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰).Compatible :=
  .ofValuation _

/-- The canonical valuative relation on an adic completion is nontrivial. -/
instance isNontrivialAdicCompletion : ValuativeRel.IsNontrivial (v.adicCompletion K) :=
  ValuativeRel.isNontrivial_iff_isNontrivial
    (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰) |>.mpr inferInstance

/-- The ring of integers of the valuative relation is the canonical ring of integers `𝒪_v`. -/
theorem integer_eq_adicCompletionIntegers :
    𝒪[v.adicCompletion K] = (v.adicCompletionIntegers K).toSubring := by
  ext x
  rw [ValuationSubring.mem_toSubring, mem_adicCompletionIntegers, Valuation.mem_integer_iff]
  exact (Valuation.vle_one_iff (ValuativeRel.valuation (v.adicCompletion K))).symm.trans
    (Valuation.vle_one_iff (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰))

/-- The canonical ring of integers `𝒪_v`, as a set, is the ring of integers of the valuative
relation; this is the set form of `integer_eq_adicCompletionIntegers`. -/
theorem coe_adicCompletionIntegers_eq_integer :
    (v.adicCompletionIntegers K : Set (v.adicCompletion K)) = 𝒪[v.adicCompletion K] :=
  Set.ext fun x ↦ by
    rw [SetLike.mem_coe, SetLike.mem_coe, integer_eq_adicCompletionIntegers,
      ValuationSubring.mem_toSubring]

/-- The ring of integers of the valuative relation of `K_v` is the canonical ring of integers
`𝒪_v`, as a ring isomorphism: the two are the same subring of `K_v`, carrying different
instances. The codomain is written as `v.adicCompletionIntegers K` and not as its `toSubring`,
whose coercion is the same type but carries no `IsLocalRing` instance. -/
def integerEquivAdicCompletionIntegers :
    𝒪[v.adicCompletion K] ≃+* v.adicCompletionIntegers K :=
  RingEquiv.subringCongr (integer_eq_adicCompletionIntegers v)

/-- The identification of the two rings of integers is the identity on elements of `K_v`. -/
@[simp]
theorem coe_integerEquivAdicCompletionIntegers (x : 𝒪[v.adicCompletion K]) :
    (v.integerEquivAdicCompletionIntegers (K := K) x : v.adicCompletion K) =
      (x : v.adicCompletion K) := (rfl)

/-- The inverse identification of the two rings of integers is the identity on elements of
`K_v`. -/
@[simp]
theorem coe_integerEquivAdicCompletionIntegers_symm (x : v.adicCompletionIntegers K) :
    ((v.integerEquivAdicCompletionIntegers (K := K)).symm x : v.adicCompletion K) =
      (x : v.adicCompletion K) := (rfl)

/-- The ring of integers of the valuative relation on `K_v` is unconditionally a discrete valuation
ring, via `integerEquivAdicCompletionIntegers` and the discrete valuation ring structure on
`v.adicCompletionIntegers K`. -/
instance isDiscreteValuationRing_integer_adicCompletion :
    IsDiscreteValuationRing 𝒪[v.adicCompletion K] :=
  IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing
    (v.integerEquivAdicCompletionIntegers (K := K)).symm

/-- **Generating residues in both rings of integers.** A unit `u` of the ring of integers of the
valuative relation on `K_v` whose residue generates `𝓀[K_v]ˣ` is, read in the canonical ring of
integers `𝒪_v` through `integer_eq_adicCompletionIntegers`, an element of its unit group whose
residue generates the units of its residue field. -/
theorem exists_mem_unitGroup_of_zpowers_residue_eq_top {u : 𝒪[v.adicCompletion K]ˣ}
    (hu : Subgroup.zpowers (Units.map (IsLocalRing.residue 𝒪[v.adicCompletion K] :
      𝒪[v.adicCompletion K] →* 𝓀[v.adicCompletion K]) u) = ⊤) :
    ∃ (w : (v.adicCompletion K)ˣ)
      (hw : w ∈ (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰).valuationSubring.unitGroup),
      w = Units.map (algebraMap 𝒪[v.adicCompletion K] (v.adicCompletion K) :
        𝒪[v.adicCompletion K] →* v.adicCompletion K) u ∧
      ∀ z, z ∈ Subgroup.zpowers ((Valued.v : Valuation (v.adicCompletion K)
        ℤᵐ⁰).valuationSubring.unitGroupToResidueFieldUnits ⟨w, hw⟩) := by
  set A := (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰).valuationSubring
  -- the canonical ring of integers is, by definition, the valuation subring `A` of `Valued.v`
  let f : 𝒪[v.adicCompletion K] ≃+* A := v.integerEquivAdicCompletionIntegers (K := K)
  have hf (x : 𝒪[v.adicCompletion K]) : ((f x : A) : v.adicCompletion K) = x :=
    v.coe_integerEquivAdicCompletionIntegers x
  let w := A.unitGroupMulEquiv.symm (Units.map (f : 𝒪[v.adicCompletion K] →* A) u)
  -- the residue of `w` is the image of the residue of `u` under the isomorphism of residue fields
  have hres : A.unitGroupToResidueFieldUnits w = Units.map
      (IsLocalRing.ResidueField.mapEquiv f : 𝓀[v.adicCompletion K] →* IsLocalRing.ResidueField A)
      (Units.map (IsLocalRing.residue 𝒪[v.adicCompletion K] :
        𝒪[v.adicCompletion K] →* 𝓀[v.adicCompletion K]) u) := by
    ext
    simp only [w, ValuationSubring.coe_unitGroupToResidueFieldUnits_apply,
      MulEquiv.apply_symm_apply, Units.coe_map, MonoidHom.coe_ofClass,
      IsLocalRing.ResidueField.mapEquiv_apply]
    -- `IsLocalRing.residue` is the quotient map by the maximal ideal
    exact (IsLocalRing.ResidueField.map_residue (f : 𝒪[v.adicCompletion K] →+* A)
      (u : 𝒪[v.adicCompletion K])).symm
  refine ⟨w, w.property,
    Units.ext (by simp [w, hf, Algebra.algebraMap_ofSubsemiring_apply]), fun z ↦ ?_⟩
  rw [Subtype.coe_eta, hres, ← MonoidHom.map_zpowers, hu, Subgroup.map_top_of_surjective]
  · exact Subgroup.mem_top z
  · exact (Units.mapEquiv (IsLocalRing.ResidueField.mapEquiv f).toMulEquiv).surjective

/-- An element of the ring of integers of the valuative relation on `K_v` lies in the `n`-th power
of its maximal ideal exactly when its valuation is at most `exp (-n)`. This is
`mem_maximalIdeal_pow_iff`, read through `integerEquivAdicCompletionIntegers`. -/
theorem mem_maximalIdeal_integer_pow_iff {x : 𝒪[v.adicCompletion K]} {n : ℕ} :
    x ∈ IsLocalRing.maximalIdeal 𝒪[v.adicCompletion K] ^ n ↔
      Valued.v (x : v.adicCompletion K) ≤ WithZero.exp (-(n : ℤ)) := by
  let e := v.integerEquivAdicCompletionIntegers (K := K)
  rw [← coe_integerEquivAdicCompletionIntegers v x, ← mem_maximalIdeal_pow_iff,
    ← IsLocalRing.map_ringEquiv_maximalIdeal e, ← Ideal.map_pow, ← RingHom.coe_coe,
    ← Ideal.mem_comap, Ideal.comap_map_of_bijective (RingHomClass.toRingHom e) e.bijective]

/-- An element of `K_v` lies in `𝒪_v` exactly when the valuation of the valuative relation is at
most `1`. This is Mathlib's `mem_adicCompletionIntegers`, which is stated for the adic valuation
`Valued.v`, read through the valuative relation. -/
-- This is intentionally not a simp lemma: it would make the theorem
-- `adicCompletionExtension_mem_adicCompletionIntegers` fail the simp-normal-form linter.
theorem mem_adicCompletionIntegers_iff_valuation_le_one (x : v.adicCompletion K) :
    x ∈ v.adicCompletionIntegers K ↔
      ValuativeRel.valuation (v.adicCompletion K) x ≤ 1 := by
  rw [← Valuation.mem_integer_iff, integer_eq_adicCompletionIntegers,
    ValuationSubring.mem_toSubring]

/-- **`𝒪_v` is a ring of integers of `K_v`.** The canonical ring of integers satisfies
`Valuation.Integers` for the valuation of the valuative relation of `K_v`, which is the form in
which the theory of local fields consumes a ring of integers. -/
theorem valuation_integers_adicCompletionIntegers :
    (ValuativeRel.valuation (v.adicCompletion K)).Integers (v.adicCompletionIntegers K) where
  hom_inj := Subtype.val_injective
  map_le_one x := (v.mem_adicCompletionIntegers_iff_valuation_le_one (K := K) x.val).mp x.property
  exists_of_le_one {r} hr :=
    ⟨⟨r, (v.mem_adicCompletionIntegers_iff_valuation_le_one (K := K) r).mpr hr⟩, rfl⟩

/-- An element of `R` lands in the ring of integers of the valuative relation on `K_v`. -/
theorem algebraMap_mem_integer_adicCompletion (a : R) :
    algebraMap R (v.adicCompletion K) a ∈ 𝒪[v.adicCompletion K] := by
  rw [integer_eq_adicCompletionIntegers, ValuationSubring.mem_toSubring]
  exact coe_mem_adicCompletionIntegers v a

/-- A natural number is a unit in the ring of integers of `K_v` exactly when it lies outside `v`. -/
theorem isUnit_natCast_integer_adicCompletion_iff (n : ℕ) :
    IsUnit (n : 𝒪[v.adicCompletion K]) ↔ (n : R) ∉ v.asIdeal := by
  rw [← MulEquiv.isUnit_map
    (f := (v.integerEquivAdicCompletionIntegers (K := K)).toMulEquiv)]
  simpa only [RingEquiv.toMulEquiv_eq_coe, RingEquiv.coe_toMulEquiv, map_natCast] using
    v.isUnit_natCast_adicCompletionIntegers_iff (K := K) n

/-- The residue field of the valuative relation on `K_v` is the residue field `R ⧸ v` of `v`. -/
noncomputable def residueFieldEquivAdicCompletion :
    (R ⧸ v.asIdeal) ≃+* 𝓀[v.adicCompletion K] :=
  (v.residueFieldEquivAdicCompletionIntegers (K := K)).trans
    (IsLocalRing.ResidueField.mapEquiv
      (v.integerEquivAdicCompletionIntegers (K := K)).symm)

/-- **The residue-field equivalence on a quotient representative.** This is the characterization
consumers should use; the construction of the equivalence is an implementation detail and should
not be unfolded. -/
@[simp]
theorem residueFieldEquivAdicCompletion_apply_mk (a : R) :
    v.residueFieldEquivAdicCompletion (K := K) (Ideal.Quotient.mk v.asIdeal a) =
      IsLocalRing.residue _ (⟨algebraMap R (v.adicCompletion K) a,
        v.algebraMap_mem_integer_adicCompletion (K := K) a⟩ : 𝒪[v.adicCompletion K]) := by
  let e : v.adicCompletionIntegers K ≃+* 𝒪[v.adicCompletion K] :=
    (v.integerEquivAdicCompletionIntegers (K := K)).symm
  have hcomp : v.residueFieldEquivAdicCompletion (K := K)
      (Ideal.Quotient.mk v.asIdeal a) =
      IsLocalRing.ResidueField.mapEquiv e
        (v.residueFieldEquivAdicCompletionIntegers (K := K)
          (Ideal.Quotient.mk v.asIdeal a)) :=
    RingEquiv.trans_apply _ _ _
  have hx : v.residueFieldEquivAdicCompletionIntegers (K := K)
      (Ideal.Quotient.mk v.asIdeal a) =
      IsLocalRing.residue _ (algebraMap R (v.adicCompletionIntegers K) a) :=
    v.residueFieldEquivAdicCompletionIntegers_apply_mk (K := K) a
  rw [hcomp, hx, IsLocalRing.ResidueField.mapEquiv_apply,
    IsLocalRing.ResidueField.map_residue]
  apply congrArg (IsLocalRing.residue _)
  apply Subtype.ext
  dsimp only [e]
  calc
    _ = ↑(algebraMap R (v.adicCompletionIntegers K) a) :=
      RingEquiv.coe_subringCongr_apply
        (integer_eq_adicCompletionIntegers v).symm _
    _ = _ := IsScalarTower.algebraMap_apply R (v.adicCompletionIntegers K)
      (v.adicCompletion K) a

/-- **The residue characteristic of `K_v`.** The characteristic of the residue field of `K_v`
divides `n` exactly when `n` lies in `v`. -/
theorem ringChar_residueField_adicCompletion_dvd_iff {n : ℕ} :
    ringChar 𝓀[v.adicCompletion K] ∣ n ↔ (n : R) ∈ v.asIdeal := by
  rw [← ringChar.spec 𝓀[v.adicCompletion K],
    ← map_natCast (v.residueFieldEquivAdicCompletion (K := K)),
    map_eq_zero_iff _ (RingEquiv.injective _), ← map_natCast (Ideal.Quotient.mk v.asIdeal),
    Ideal.Quotient.eq_zero_iff_mem]

/-- A natural number vanishes in the residue field of `K_v` if and only if it lies in `v`. -/
theorem natCast_residueField_adicCompletion_eq_zero_iff {n : ℕ} :
    (n : 𝓀[v.adicCompletion K]) = 0 ↔ (n : R) ∈ v.asIdeal := by
  rw [ringChar.spec, ringChar_residueField_adicCompletion_dvd_iff]

/-- An integer vanishes in the residue field of `K_v` if and only if it lies in `v`. -/
theorem intCast_residueField_adicCompletion_eq_zero_iff {n : ℤ} :
    (n : 𝓀[v.adicCompletion K]) = 0 ↔ (n : R) ∈ v.asIdeal := by
  rw [← map_intCast (v.residueFieldEquivAdicCompletion (K := K)),
    map_eq_zero_iff _ (RingEquiv.injective _), ← map_intCast (Ideal.Quotient.mk v.asIdeal),
    Ideal.Quotient.eq_zero_iff_mem]

/-- The residue field of `K_v` has `Nat.card` the absolute norm of `v`; both sides are `0` when
the residue field is infinite. -/
theorem natCard_residueField_adicCompletion_eq_absNorm :
    Nat.card 𝓀[v.adicCompletion K] = Ideal.absNorm v.asIdeal := by
  rw [Ideal.absNorm_of_ne_bot v.ne_bot, Submodule.cardQuot_apply]
  exact (Nat.card_congr (residueFieldEquivAdicCompletion v).toEquiv).symm

/-- An adic completion with finite residue field is a nonarchimedean local field. -/
instance isNonarchimedeanLocalField_adicCompletion [Finite (R ⧸ v.asIdeal)] :
    IsNonarchimedeanLocalField (v.adicCompletion K) := by
  -- The residue field of `𝒪_v` is `R ⧸ v`, which is finite.
  have : Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) :=
    Finite.of_equiv _ (v.residueFieldEquivAdicCompletionIntegers (K := K)).toEquiv
  -- `Valued.integer (v.adicCompletion K)` unfolds to `v.adicCompletionIntegers K`, so the
  -- finiteness input of the local compactness criterion is supplied by `inferInstanceAs`.
  have : LocallyCompactSpace (v.adicCompletion K) :=
    have : Finite (IsLocalRing.ResidueField (Valued.integer (v.adicCompletion K))) :=
      inferInstanceAs (Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers K)))
    Valued.integer.locallyCompactSpace_of_finite_residueField
  exact ⟨⟩

/-- The zero-preserving normalized valuation of the completion `K_v` is the inverse of its adic
valuation `Valued.v`. -/
@[simp]
theorem normalizedValuationWithZero_adicCompletion [Finite (R ⧸ v.asIdeal)]
    (x : v.adicCompletion K) :
    TauCeti.normalizedValuationWithZero (v.adicCompletion K) x = (Valued.v x)⁻¹ :=
  Valuation.normalizedValuationWithZero_eq_inv_of_surjective _
    (v.valuedAdicCompletion_surjective K) x

/-- A unit of the completion `K_v` is a uniformizer exactly when its adic valuation `Valued.v` is
`exp (-1)`. -/
theorem isUniformizer_iff_valued_eq_exp_neg_one [Finite (R ⧸ v.asIdeal)]
    {π : (v.adicCompletion K)ˣ} :
    TauCeti.IsUniformizer (v.adicCompletion K) π ↔
      Valued.v (π : v.adicCompletion K) = WithZero.exp (-1) := by
  -- The normalized valuation of `π` is the inverse of its adic valuation.
  have hπ : (TauCeti.normalizedValuation (v.adicCompletion K) π : ℤᵐ⁰) =
      (Valued.v (π : v.adicCompletion K))⁻¹ := by
    rw [← TauCeti.normalizedValuationWithZero_coe, normalizedValuationWithZero_adicCompletion]
  -- What remains is a normalization of `ℤᵐ⁰` values.
  rw [TauCeti.isUniformizer_def, ← WithZero.coe_inj, hπ]
  simp [inv_eq_iff_eq_inv, ← WithZero.exp_eq_coe_ofAdd]

/-- An element of `K` with `v`-adic valuation `exp (-1)` is a uniformizer of `K_v`. -/
theorem exists_isUniformizer_coe_eq_algebraMap [Finite (R ⧸ v.asIdeal)] {ϖ : K}
    (hϖ : v.valuation K ϖ = WithZero.exp (-1)) :
    ∃ π : (v.adicCompletion K)ˣ, (π : v.adicCompletion K) = algebraMap K _ ϖ ∧
      TauCeti.IsUniformizer (v.adicCompletion K) π := by
  have hval : Valued.v (algebraMap K (v.adicCompletion K) ϖ) = WithZero.exp (-1) :=
    (v.valuedAdicCompletion_eq_valuation' ϖ).trans hϖ
  have h0 : algebraMap K (v.adicCompletion K) ϖ ≠ 0 := fun h0 ↦
    WithZero.exp_ne_zero (hval.symm.trans (by rw [h0, map_zero]))
  exact ⟨Units.mk0 _ h0, rfl, v.isUniformizer_iff_valued_eq_exp_neg_one.mpr hval⟩

/-- A unit of `K` is a uniformizer of `K_v` exactly when its `v`-adic valuation is `exp (-1)`. -/
theorem isUniformizer_unitsMap_algebraMap_iff [Finite (R ⧸ v.asIdeal)] {π : Kˣ} :
    TauCeti.IsUniformizer (v.adicCompletion K)
        (Units.map (algebraMap K (v.adicCompletion K) : K →* v.adicCompletion K) π) ↔
      v.valuation K π = WithZero.exp (-1) := by
  rw [isUniformizer_iff_valued_eq_exp_neg_one, Units.coe_map, MonoidHom.coe_ofClass,
    valuedAdicCompletion_algebraMap]

/-- `adicCompletionCongr` preserves uniformizers. -/
theorem isUniformizer_unitsMap_adicCompletionCongr_iff
    {R' K' : Type*} [CommRing R'] [IsDedekindDomain R'] [Field K']
    [Algebra R' K'] [IsFractionRing R' K']
    (w : HeightOneSpectrum R') [Finite (R ⧸ v.asIdeal)] [Finite (R' ⧸ w.asIdeal)]
    (σ : K ≃+* K') (hσ : ∀ x, w.valuation K' (σ x) = v.valuation K x)
    {π : (v.adicCompletion K)ˣ} :
    TauCeti.IsUniformizer (w.adicCompletion K')
        (Units.map (adicCompletionCongr v w σ hσ).toMonoidHom π) ↔
      TauCeti.IsUniformizer (v.adicCompletion K) π := by
  rw [isUniformizer_iff_valued_eq_exp_neg_one, isUniformizer_iff_valued_eq_exp_neg_one]
  simp [valued_adicCompletionCongr]

/-- **The fractional ideals of `K_v` in terms of the adic valuation.** In the completion `K_v`
with finite residue field, `x` lies in the fractional ideal `𝓂 ^ m`, the closed ball of radius
`uniformizer ^ m` for the valuative relation, exactly when `Valued.v x ≤ exp (-m)`. -/
theorem valuation_le_uniformizer_zpow_iff_valued_le [Finite (R ⧸ v.asIdeal)]
    (x : v.adicCompletion K) (m : ℤ) :
    ValuativeRel.valuation (v.adicCompletion K) x ≤
        ValuativeRel.uniformizer (v.adicCompletion K) ^ m ↔
      Valued.v x ≤ WithZero.exp (-m) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  lift x to (v.adicCompletion K)ˣ using isUnit_iff_ne_zero.2 hx
  have hv : Valued.v (x : v.adicCompletion K) =
      WithZero.exp (-(TauCeti.normalizedValuation (v.adicCompletion K) x).toAdd) := by
    rw [← inv_inv (Valued.v (x : v.adicCompletion K)), ← normalizedValuationWithZero_adicCompletion,
      TauCeti.normalizedValuationWithZero_coe, WithZero.exp_neg, WithZero.exp_eq_coe_ofAdd,
      ofAdd_toAdd]
  rw [TauCeti.valuation_le_uniformizer_zpow_iff, hv, WithZero.exp_le_exp, neg_le_neg_iff]

/-- The ring of integers in an adic completion that is a nonarchimedean local field is compact. -/
instance compactSpace_adicCompletionIntegers
    [IsNonarchimedeanLocalField (v.adicCompletion K)] :
    CompactSpace (v.adicCompletionIntegers K) := by
  -- `integer_eq_adicCompletionIntegers` is stated at `toSubring`, so restate the goal there
  -- first: the coercions to a type of a valuation subring and of its `toSubring` agree by
  -- unfolding.
  change CompactSpace ↥(v.adicCompletionIntegers K).toSubring
  rw [← v.integer_eq_adicCompletionIntegers]
  infer_instance

/-- `𝒪_v` is compact, stated for the valuation subring `(Valued.v).valuationSubring` of `K_v` in
which the lemmas on `GL_n` over a valued field are phrased. `v.adicCompletionIntegers K` is defined
as that valuation subring, so the instance for `𝒪_v` applies by `inferInstanceAs`. -/
instance compactSpace_valuationSubring_adicCompletion
    [IsNonarchimedeanLocalField (v.adicCompletion K)] :
    CompactSpace (Valued.v (R := v.adicCompletion K)).valuationSubring :=
  inferInstanceAs (CompactSpace (v.adicCompletionIntegers K))

/-- **The unit filtration of `K_v` in terms of the adic valuation.** A unit `u` of `K_v` lies in
the `n`-th step `U(K_v, n)` of the unit filtration exactly when it is a unit of `𝒪_v` and
`u ≡ 1` to level `n`, that is, `Valued.v u = 1` and `Valued.v (u - 1) ≤ exp (-n)`. -/
theorem mem_unitFiltration_adicCompletion_iff [IsNonarchimedeanLocalField (v.adicCompletion K)]
    {n : ℕ} {u : (v.adicCompletion K)ˣ} :
    u ∈ TauCeti.unitFiltration (v.adicCompletion K) n ↔
      Valued.v (u : v.adicCompletion K) = 1 ∧
        Valued.v ((u : v.adicCompletion K) - 1) ≤ WithZero.exp (-(n : ℤ)) := by
  have hequiv := ValuativeRel.isEquiv (ValuativeRel.valuation (v.adicCompletion K))
    (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰)
  rw [TauCeti.mem_unitFiltration_iff_exists]
  constructor
  · rintro ⟨w, hw, hwu⟩
    rw [← hwu]
    refine ⟨hequiv.eq_one_iff_eq_one.mp
      ((Valuation.integer.integers (ValuativeRel.valuation _)).valuation_unit w), ?_⟩
    simpa using (mem_maximalIdeal_integer_pow_iff v).mp hw
  · rintro ⟨h1, h2⟩
    have h1' := hequiv.eq_one_iff_eq_one.mpr h1
    have hu : IsUnit (⟨u, (Valuation.mem_integer_iff _ _).mpr h1'.le⟩ : 𝒪[v.adicCompletion K]) :=
      (Valuation.integer.integers (ValuativeRel.valuation _)).isUnit_of_one' h1'
    refine ⟨hu.unit, (mem_maximalIdeal_integer_pow_iff v).mpr ?_, by rw [hu.unit_spec]⟩
    simpa [hu.unit_spec] using h2

/-- **The units of `𝒪_v` in terms of the adic valuation.** A unit `u` of `K_v` lies in the
depth-zero step `U(K_v, 0)` of the unit filtration exactly when `Valued.v u = 1`. -/
theorem mem_unitFiltration_zero_adicCompletion_iff
    [IsNonarchimedeanLocalField (v.adicCompletion K)] {u : (v.adicCompletion K)ˣ} :
    u ∈ TauCeti.unitFiltration (v.adicCompletion K) 0 ↔ Valued.v (u : v.adicCompletion K) = 1 := by
  rw [mem_unitFiltration_adicCompletion_iff, Nat.cast_zero, neg_zero, WithZero.exp_zero]
  refine ⟨And.left, fun hu ↦ ⟨hu, (Valuation.map_sub _ _ _).trans ?_⟩⟩
  rw [hu, map_one, max_self]

/-- **The units of `𝒪_v` are the depth-zero unit group.** The units of the ring of integers
`𝒪_v`, as a subgroup of `K_vˣ`, are the depth-zero step `U(K_v,0)` of the unit filtration of the
nonarchimedean local field `K_v`. -/
theorem units_adicCompletionIntegers_eq_unitFiltration_zero
    [IsNonarchimedeanLocalField (v.adicCompletion K)] :
    (Submonoid.ofClass (v.adicCompletionIntegers K)).units =
      TauCeti.unitFiltration (v.adicCompletion K) 0 := by
  ext u
  rw [mem_unitFiltration_zero_adicCompletion_iff]
  exact adicCompletionIntegers.mem_units_iff_valued_eq_one

/-- Regard a unit in any step of the local unit filtration as a unit of the completed
valuation subring. -/
def unitGroupOfMemUnitFiltration [IsNonarchimedeanLocalField (v.adicCompletion K)]
    {n : ℕ} {u : (v.adicCompletion K)ˣ} (hu : u ∈ TauCeti.unitFiltration (v.adicCompletion K) n) :
    (v.adicCompletionIntegers K).unitGroup :=
  ⟨u, (Valuation.mem_unitGroup_iff _ Valued.v _).mpr
    (v.mem_unitFiltration_zero_adicCompletion_iff.mp
      (TauCeti.unitFiltration_antitone (Nat.zero_le n) hu))⟩

/-- Passing from the local unit filtration to the completed valuation subring preserves the
underlying unit. -/
@[simp]
theorem coe_unitGroupOfMemUnitFiltration [IsNonarchimedeanLocalField (v.adicCompletion K)]
    {n : ℕ} {u : (v.adicCompletion K)ˣ} (hu : u ∈ TauCeti.unitFiltration (v.adicCompletion K) n) :
    (v.unitGroupOfMemUnitFiltration hu).val = u := by
  rfl

/-- **The units of `𝒪_v` inside `K_vˣ`.** The image of `𝒪_vˣ` in `K_vˣ` is the depth-zero step
`U(K_v,0)` of the unit filtration. -/
theorem range_unitsMap_adicCompletionIntegers_eq_unitFiltration_zero
    [IsNonarchimedeanLocalField (v.adicCompletion K)] :
    (Units.map (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K) :
        v.adicCompletionIntegers K →* v.adicCompletion K)).range =
      TauCeti.unitFiltration (v.adicCompletion K) 0 := by
  rw [← units_adicCompletionIntegers_eq_unitFiltration_zero]
  -- the `algebraMap` of the valuation subring `𝒪_v` is by definition its inclusion into `K_v`
  exact (Submonoid.ofClass (v.adicCompletionIntegers K)).range_units_map_subtype

/-- **Units of `K` of valuation one in the completion.** The image in `K_v` of a unit `a` of `K`
lies in the depth-zero step `U(K_v, 0)` of the unit filtration exactly when `a` has `v`-adic
valuation one. -/
theorem unitsMap_algebraMap_mem_unitFiltration_zero_iff
    [IsNonarchimedeanLocalField (v.adicCompletion K)] (a : Kˣ) :
    Units.map (algebraMap K (v.adicCompletion K) : K →* v.adicCompletion K) a ∈
        TauCeti.unitFiltration (v.adicCompletion K) 0 ↔
      v.valuation K a = 1 := by
  rw [mem_unitFiltration_zero_adicCompletion_iff, Units.coe_map, MonoidHom.coe_ofClass,
    algebraMap_adicCompletion, Function.comp_apply, valuedAdicCompletion_eq_valuation',
    Algebra.algebraMap_self_apply]

/-- **Elements of `R` congruent to `1` in the completion.** Let `a` be the image in `Kˣ` of an
element `r` of `R`. The image of `a` in `K_v` lies in the step `U(K_v, n)` of the unit filtration
exactly when `r ∉ v` and `r ≡ 1` modulo `v ^ n`. -/
theorem unitsMap_algebraMap_mem_unitFiltration_iff
    [IsNonarchimedeanLocalField (v.adicCompletion K)] {a : Kˣ} {r : R}
    (hr : algebraMap R K r = a) {n : ℕ} :
    Units.map (algebraMap K (v.adicCompletion K) : K →* v.adicCompletion K) a ∈
        TauCeti.unitFiltration (v.adicCompletion K) n ↔
      r ∉ v.asIdeal ∧ r - 1 ∈ v.asIdeal ^ n := by
  rw [mem_unitFiltration_adicCompletion_iff, Units.coe_map, MonoidHom.coe_ofClass, ← hr,
    ← IsScalarTower.algebraMap_apply, notMem_asIdeal_iff_valued_algebraMap_eq_one (K := K),
    mem_asIdeal_pow_iff_valued_algebraMap_le (K := K), map_sub (algebraMap R _), map_one]

/-- **The normalized valuation of `K_v` on the units of `K`.** The normalized valuation of the
image in `K_v` of a unit `a` of `K` is the inverse of its `v`-adic valuation. -/
theorem coe_normalizedValuation_unitsMap_algebraMap [Finite (R ⧸ v.asIdeal)] (a : Kˣ) :
    (TauCeti.normalizedValuation (v.adicCompletion K)
        (Units.map (algebraMap K (v.adicCompletion K) : K →* v.adicCompletion K) a) : ℤᵐ⁰) =
      (v.valuation K a)⁻¹ := by
  rw [← TauCeti.normalizedValuationWithZero_coe, normalizedValuationWithZero_adicCompletion,
    Units.coe_map, MonoidHom.coe_ofClass, algebraMap_adicCompletion, Function.comp_apply,
    valuedAdicCompletion_eq_valuation', Algebra.algebraMap_self_apply]

/-- The additive form of `coe_normalizedValuation_unitsMap_algebraMap`: the normalized valuation
of the image in `K_v` of a unit `a` of `K` is the order of `a` at `v`. -/
theorem toAdd_normalizedValuation_unitsMap_algebraMap [Finite (R ⧸ v.asIdeal)] (a : Kˣ) :
    (TauCeti.normalizedValuation (v.adicCompletion K)
        (Units.map (algebraMap K (v.adicCompletion K) : K →* v.adicCompletion K) a)).toAdd =
      (v.valuation K).ord (a : K) := by
  rw [Valuation.ord_def, ← WithZero.log_inv, ← v.coe_normalizedValuation_unitsMap_algebraMap a]
  exact (WithZero.log_exp _).symm

/-- **Congruence of units in terms of principal units of `K_v`.** For a `v`-adic unit `t` of `K`,
the image of `s / t` in `K_v` is a principal unit exactly when `s` and `t` are congruent modulo
`v`. -/
theorem unitsMap_algebraMap_div_mem_unitFiltration_one_iff
    [IsNonarchimedeanLocalField (v.adicCompletion K)] {s t : Kˣ} (ht : v.valuation K (t : K) = 1) :
    Units.map (algebraMap K (v.adicCompletion K) : K →* v.adicCompletion K) (s / t) ∈
        TauCeti.unitFiltration (v.adicCompletion K) 1 ↔ v.valuation K ((s : K) - t) < 1 := by
  have hst : v.valuation K ((s / t : K) - 1) = v.valuation K ((s : K) - t) := by
    rw [div_sub_one t.ne_zero, map_div₀, ht, div_one]
  rw [mem_unitFiltration_adicCompletion_iff, Units.coe_map, MonoidHom.coe_ofClass,
    ← map_one (algebraMap K (v.adicCompletion K)), ← map_sub, v.valuedAdicCompletion_algebraMap,
    v.valuedAdicCompletion_algebraMap, Nat.cast_one, ← TauCeti.lt_one_iff_le_exp_neg_one,
    Units.val_div_eq_div_val, hst, map_div₀, ht, div_one, and_iff_right_iff_imp]
  intro h
  rw [← ht] at h ⊢
  simpa using Valuation.map_add_eq_of_lt_left _ h

/-- **Approximation of `v`-adic units by elements of `R`.** For a `v`-adic unit `a` of `K_v` and
`n ≠ 0`, there is `r ∈ R` outside `v` such that `a / s` lies in the step `U(K_v, n)` of the unit
filtration for every `s ∈ R` congruent to `r` modulo `v ^ n`. -/
theorem exists_forall_div_unitsMap_algebraMap_mem_unitFiltration
    [IsNonarchimedeanLocalField (v.adicCompletion K)] {a : (v.adicCompletion K)ˣ}
    (ha : a ∈ TauCeti.unitFiltration (v.adicCompletion K) 0) {n : ℕ} (hn : n ≠ 0) :
    ∃ r : R, r ∉ v.asIdeal ∧ ∀ (s : R) (b : Kˣ), algebraMap R K s = b → s - r ∈ v.asIdeal ^ n →
      a / Units.map (algebraMap K (v.adicCompletion K) : K →* v.adicCompletion K) b ∈
        TauCeti.unitFiltration (v.adicCompletion K) n := by
  have ha' := v.mem_unitFiltration_zero_adicCompletion_iff.1 ha
  have hexp : WithZero.exp (-(n : ℤ)) < 1 := by
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; lia
  obtain ⟨r, hr⟩ := v.exists_valued_sub_le (K := K) ⟨a, ha'.le⟩ n
  have hval {s : R} (hs : Valued.v ((a : v.adicCompletion K) - algebraMap R _ s) ≤
      WithZero.exp (-(n : ℤ))) : Valued.v (algebraMap R (v.adicCompletion K) s) = 1 := by
    rw [← ha']
    exact Valuation.map_eq_of_sub_lt _ (by
      rw [Valuation.map_sub_swap, ha']; exact hs.trans_lt hexp)
  refine ⟨r, v.notMem_asIdeal_iff_valued_algebraMap_eq_one.2 (hval hr), fun s b hsb hs ↦ ?_⟩
  have hsa : Valued.v ((a : v.adicCompletion K) - algebraMap R _ s) ≤ WithZero.exp (-(n : ℤ)) := by
    rw [← sub_sub_sub_cancel_right _ _ (algebraMap R (v.adicCompletion K) r), ← map_sub]
    exact Valuation.map_sub_le _ hr ((v.mem_asIdeal_pow_iff_valued_algebraMap_le (K := K)).1 hs)
  have hs1 := hval hsa
  have hb : ((Units.map (algebraMap K (v.adicCompletion K) : K →* v.adicCompletion K) b :
      (v.adicCompletion K)ˣ) : v.adicCompletion K) = algebraMap R _ s := by
    simp [← hsb, ← IsScalarTower.algebraMap_apply]
  generalize Units.map (algebraMap K (v.adicCompletion K) : K →* v.adicCompletion K) b = b' at hb ⊢
  rw [← hb] at hsa hs1
  rw [v.mem_unitFiltration_adicCompletion_iff, Units.val_div_eq_div_val, div_sub_one b'.ne_zero]
  simpa [ha', hs1] using hsa

/-- When `R` has finite quotients, the normalized absolute value of `v.adicCompletion K` coincides
with its pinned `nnnorm` `‖·‖₊`. -/
@[simp, grind =]
theorem normalizedAbsoluteValue_adicCompletion_eq_nnnorm [Ring.HasFiniteQuotients R]
    (x : v.adicCompletion K) :
    (TauCeti.normalizedAbsoluteValue (v.adicCompletion K) x : NNReal) = ‖x‖₊ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hv : Valued.v x = WithZero.exp
      (-(TauCeti.normalizedValuation (v.adicCompletion K) (Units.mk0 x hx)).toAdd) := by
    have h := v.normalizedValuationWithZero_adicCompletion (K := K) (Units.mk0 x hx)
    rw [TauCeti.normalizedValuationWithZero_coe, Units.val_mk0] at h
    rw [← inv_inv (Valued.v x), ← h, WithZero.exp_neg, WithZero.exp_eq_coe_ofAdd, ofAdd_toAdd]
  apply NNReal.coe_injective
  rw [coe_nnNorm, TauCeti.normalizedAbsoluteValue_apply_ne_zero x hx,
    NumberField.FinitePlace.norm_def, hv,
    WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero, WithZero.log_exp,
    v.natCard_residueField_adicCompletion_eq_absNorm]
  simp

/-- **An element of odd order of vanishing at `v` is a nonsquare in the completion `K_v`.**

The hypothesis `v.valuation K a = WithZero.exp n` with `¬ Even n` says that the valuation exponent
of `a` at `v` is `n`, that is, that its order of vanishing is the odd integer `-n`.  This is the
nonsquare criterion a finite place of a prescribed set needs: an element that vanishes there to odd
order remains a nonsquare in the completion.

The value group of `HeightOneSpectrum.valuation` is `WithZero (Multiplicative ℤ)`, whose
multiplicative identity `1` is the value zero, that is, order of vanishing zero, so an order of
vanishing `1` is written `WithZero.exp (-1)`, the value of an element of `v`-adic order `1` (a
uniformizer at `v`; `v.asIdeal` need not be principal); the passage
between the two conventions is `neg_log_valuation_eq_one_iff` in
`TauCeti.RingTheory.DedekindDomain.AdicValuation.Basic`. -/
theorem not_isSquare_adicCompletion_of_valuation_eq_exp_of_not_even
    (a : K) (n : ℤ) (hn : ¬ Even n) (ha : v.valuation K a = WithZero.exp n) :
    ¬IsSquare (algebraMap K (v.adicCompletion K) a) := by
  intro hsq
  have hval : Valued.v (algebraMap K (v.adicCompletion K) a) = WithZero.exp n := by
    rw [algebraMap_adicCompletion, Function.comp_apply, valuedAdicCompletion_eq_valuation']
    exact ha
  -- The adic value of a square is a square in `ℤᵐ⁰`, hence has even logarithm.
  have hsq' : IsSquare (WithZero.exp n) := hval ▸ hsq.map Valued.v
  have h2 := TauCeti.two_dvd_log_iff.mpr ((isSquare_iff_exists_sq _).1 hsq')
  rw [WithZero.log_exp] at h2
  exact hn (even_iff_two_dvd.mpr h2)

end IsDedekindDomain.HeightOneSpectrum

namespace TauCeti

/-- An integral lift of an element of `K` to an adic completion is a unit exactly when that
element has valuation one. -/
theorem isUnit_integer_adicCompletion_iff_valuation_eq_one
    (R : Type*) [CommRing R] [IsDedekindDomain R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (v : IsDedekindDomain.HeightOneSpectrum R)
    {x : K} {y : 𝒪[v.adicCompletion K]}
    (hy : algebraMap 𝒪[v.adicCompletion K] (v.adicCompletion K) y =
      algebraMap K (v.adicCompletion K) x) :
    IsUnit y ↔ v.valuation K x = 1 := by
  rw [(Valuation.integer.integers _).isUnit_iff_valuation_eq_one,
    (ValuativeRel.isEquiv (ValuativeRel.valuation (v.adicCompletion K))
      (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰)).eq_one_iff_eq_one, hy]
  simp only [IsDedekindDomain.HeightOneSpectrum.algebraMap_adicCompletion,
    Function.comp_apply, Algebra.algebraMap_self_apply,
    IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation']

end TauCeti

end
