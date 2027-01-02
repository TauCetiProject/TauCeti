/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Mathlib.RingTheory.AdicCompletion.Topology
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion
public import Mathlib.RingTheory.Valuation.Extension
public import TauCeti.RingTheory.Henselian.Basic
import TauCeti.RingTheory.Valuation.ValuationSubring
public import TauCeti.Topology.Algebra.ValuationSubring
import Mathlib.FieldTheory.Finite.Basic
import TauCeti.Algebra.CharP.LocalRing
import TauCeti.Algebra.Order.GroupWithZero.WithZeroInt
import TauCeti.RingTheory.Ideal.Quotient.Coprime
import TauCeti.Topology.Algebra.Valued.Nonarchimedean

/-!
# The ring of integers of a single adic completion

The ring of integers `𝒪_v` of the completion `K_v` of the fraction field of a Dedekind domain `R`
at a height-one prime `v` is a local ring, and this file collects what it is: its maximal ideal
contracts to `v` itself, its ideal filtration is the valuation filtration `K_v` induces on it, and
in the subspace topology it is a complete `𝔪`-adic — hence Henselian — local ring.
The scope `AdicCompletionIntegers` lets an algebra action on `R` act on this valuation ring
through its canonical `R`-algebra action, without changing ambient actions elsewhere.

Everything here concerns one completion. The comparison of two completions along an extension
`w ∣ v` is `TauCeti.RingTheory.DedekindDomain.AdicCompletionExtension`.

## Main results

* `IsDedekindDomain.HeightOneSpectrum.adicCompletion_charZero`: a completion of a field of
  characteristic zero has characteristic zero.
* `algebraMap_adicCompletion_eq_algebraMap_adicCompletionIntegers` (in the same namespace): an
  element of `R` maps to `K_v` through `K` as it does through `𝒪_v`.
* `IsDedekindDomain.HeightOneSpectrum.under_maximalIdeal_adicCompletionIntegers`: `v` is the
  prime lying under the maximal ideal of `𝒪_v`.
* `IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_algebraMap`: the valuation of `K_v`
  restricts to the `v`-adic valuation of `K`;
  `IsDedekindDomain.HeightOneSpectrum.hasExtension_valued_adicCompletion` is the instance.
* `IsDedekindDomain.HeightOneSpectrum.algebraMap_mem_adicCompletionIntegers_iff`: an element of
  `K` maps into `𝒪_v` exactly when it is integral at `v`.
* `IsDedekindDomain.HeightOneSpectrum.algebraMap_dvd_algebraMap_adicCompletionIntegers_iff`:
  divisibility of images of elements of `R` in `𝒪_v` is comparison of their `v`-adic valuations.
* `IsDedekindDomain.HeightOneSpectrum.isUnit_algebraMap_adicCompletionIntegers_iff`: an element
  of `R` maps to a unit of `𝒪_v` exactly when it does not belong to `v`.
* `IsDedekindDomain.HeightOneSpectrum.natCard_quotient_span_algebraMap_adicCompletionIntegers`:
  consequently `𝒪_v` modulo such an element is trivial.
* `isUnit_algebraMap_adicCompletionIntegers_of_isUnit_mk` (in the same namespace): a unit
  modulo an ideal contained in `v` has every representative invertible in `𝒪_v`.
* `IsDedekindDomain.HeightOneSpectrum.isUnit_natCast_adicCompletionIntegers_iff`: a natural
  number is a unit of `𝒪_v` exactly when its image in `R` does not belong to `v`.
* `exists_span_algebraMap_adicCompletionIntegers_eq_maximalIdeal_pow` (in the same namespace): a
  nonzero element of `R` generates a power of the maximal ideal of `𝒪_v`.
* `IsDedekindDomain.HeightOneSpectrum.map_asIdeal_adicCompletionIntegers`: `v` generates the
  maximal ideal of `𝒪_v`.
* `IsDedekindDomain.HeightOneSpectrum.mem_maximalIdeal_pow_iff`: membership in `𝔪 ^ n` is the
  valuation bound `≤ exp (-n)`, identifying the ideal filtration with the valuation filtration.
  `IsDedekindDomain.HeightOneSpectrum.mem_asIdeal_pow_iff_valued_algebraMap_le` is the same
  statement for `v ^ n` and elements of `R`.
* `IsDedekindDomain.HeightOneSpectrum.under_maximalIdeal_pow_adicCompletionIntegers`: so `𝔪 ^ n`
  contracts to `v ^ n`.
* `IsDedekindDomain.HeightOneSpectrum.exists_ne_zero_mem_maximalIdeal_valued_lt`: the maximal
  ideal contains a nonzero element whose valuation is below two prescribed nonzero bounds.
* `IsDedekindDomain.HeightOneSpectrum.isOpen_setOf_valued_le`: a closed valuation ball of `K_v`
  around the origin is open.
* `IsDedekindDomain.HeightOneSpectrum.exists_forall_valuation_sub_lt_algebraMap_mem`: a
  neighbourhood in `K_v` of an element of `K` contains a `v`-adic ball of `K` around it.
* `IsDedekindDomain.HeightOneSpectrum.isAdic_maximalIdeal_adicCompletionIntegers`: the subspace
  topology on `𝒪_v` is the `𝔪`-adic one. The instances
  `isLinearTopology_adicCompletionIntegers` and `fact_isAdic_maximalIdeal_adicCompletionIntegers`
  (in the same namespace) record this for formal-group points with parameters in `𝔪`.
* `IsDedekindDomain.HeightOneSpectrum.exists_valued_sub_le`: every element of `𝒪_v` is
  congruent to an element of `R` modulo any power of the maximal ideal, so `R` is dense in `𝒪_v`;
  `IsDedekindDomain.HeightOneSpectrum.exists_algebraMap_sub_mem_maximalIdeal_pow` states this as
  membership in `𝔪 ^ n`, and
  `IsDedekindDomain.HeightOneSpectrum.exists_algebraMap_sub_mem_span_singleton` states the same
  approximation modulo any nonzero principal ideal of `𝒪_v`.
* `IsDedekindDomain.HeightOneSpectrum.exists_valued_sub_algebraMap_le`: every element of `K_v` is
  approximated by an element of `K` to any integer precision.
* `IsDedekindDomain.HeightOneSpectrum.quotientMap_maximalIdeal_pow_bijective`: consequently the
  maps `R ⧸ v ^ n → 𝒪_v ⧸ 𝔪 ^ n` are bijective.
* `IsDedekindDomain.HeightOneSpectrum.denseRange_algebraMap_adicCompletionIntegers`: the
  corresponding density statement for the canonical map `R → 𝒪_v`.
* `IsDedekindDomain.HeightOneSpectrum.residueFieldEquivAdicCompletionIntegers`: consequently the
  residue field of `v` is the residue field of `𝒪_v`;
  `residueFieldEquivAdicCompletionIntegers_apply_mk` describes that isomorphism on a quotient
  representative, and `residue_algebraMap_adicCompletionIntegers_surjective` (in the same
  namespace) states that `R` maps onto the residue field of `𝒪_v`;
  `residue_algebraMap_adicCompletionIntegers_eq_iff` (in the same namespace) states that two
  elements of `R` have the same reduction exactly when their difference lies in `v`.
* `IsDedekindDomain.HeightOneSpectrum.residue_mul_eq_residue_mul_iff`: for `ϖ` of valuation
  `exp (-1)`, the residues of `ϖ t` and `ϖ t′` agree exactly when `t - t′ ∈ 𝒪_v`.
* `IsDedekindDomain.HeightOneSpectrum.quotientResidue`: for an ideal `𝔪 ⊆ v`, reduction
  `R → 𝒪_v ⧸ 𝔭_v` to the residue field of `𝒪_v` factors through `R ⧸ 𝔪`, giving a map
  `R ⧸ 𝔪 → 𝒪_v ⧸ 𝔭_v`.
* `IsDedekindDomain.HeightOneSpectrum.natCard_residueField_adicCompletionIntegers_eq_absNorm`: the
  residue field of `𝒪_v` has as many elements as the absolute norm of `v`.
* `IsDedekindDomain.HeightOneSpectrum.charP_residueField_adicCompletionIntegers`: when `v`
  contains the prime `p`, the residue field of `𝒪_v` has characteristic `p`.
* `IsDedekindDomain.HeightOneSpectrum.eq_ringChar_residueField_of_absNorm_eq`,
  `prime_of_absNorm_eq_of_valued_eq_exp_neg_one`,
  `charP_residueField_adicCompletionIntegers_of_absNorm_eq` (in the same namespace): when `v` has
  absolute norm `N` and `N` is a uniformiser at `v`, `N` is prime and equals the residue
  characteristic of `𝒪_v`.
* `IsDedekindDomain.HeightOneSpectrum.sub_div_mem_adicCompletionIntegers_iff_residue`: for `ϖ` of
  valuation `exp (-1)` and `u ∈ 𝒪_v`, `x - u / ϖ` is integral in `K_v` iff `ϖ * x` is integral and
  its residue in `𝒪_v / 𝔪_v` equals the residue of `u`.
* `IsDedekindDomain.HeightOneSpectrum.exists_sub_div_natCast_mem_adicCompletionIntegers_iff`: when
  `v` has absolute norm `N` and `N` is a uniformiser at `v`, integrality of `x - y.val / N` in
  `K_v` is equivalent to integrality of `N * x` together with `y` equalling a fixed class in
  `ZMod N`.
* `IsDedekindDomain.HeightOneSpectrum.exists_isUnit_adicCompletionIntegers_of_valuation_eq_one`:
  an element of `K` of valuation one maps to a unit of `𝒪_v`.
* `IsDedekindDomain.HeightOneSpectrum.exists_mem_adicCompletionIntegers_inv_notMem`: `K_v` has a
  unit in `𝒪_v` whose inverse is not in `𝒪_v`.
* `IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegersSubmodule`: `𝒪_v` as an
  `R`-submodule of `K_v`, whose quotient `K_v ⧸ 𝒪_v` is the module of principal parts at `v`.

## Implementation notes

`Mathlib.NumberTheory.NumberField.Completion.FinitePlace` supplies two instances used throughout —
`IsDiscreteValuationRing (v.adicCompletionIntegers K)` and
`(Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰).IsRankOneDiscrete`. Both are stated there for an
arbitrary Dedekind domain and its fraction field, not for number fields, so nothing here depends on
number-field theory; they simply live in that module upstream. This note records the reason so the
placement of a `NumberTheory` import inside `RingTheory` is not mistaken for a layering slip.

## Motivation

These results are consumed by a semilocal comparison in explicit `2`-descent, which matches a
square class of a global étale algebra with its images in the completions, and by the local
valuation conditions that cut out congruence subgroups of the ideles. Nothing here mentions
a curve — each statement is about a Dedekind domain and one of its completions.

## Provenance

Adapted, with the author's proof, from Michael Stoll's `EllipticCurves` project
(`github.com/MichaelStollBayreuth/EllipticCurves`, Apache-2.0, at commit `66889eada51a`),
`EllipticCurves/Mathlib/Basic.lean` line 594, and
`EllipticCurves/Mathlib/AdicCompletionExtension.lean` for the filtration and Henselian results,
and for `residueFieldEquivAdicCompletionIntegers` and the approximation modulo the maximal ideal
behind it, which `exists_valued_sub_le` generalizes to every power of the maximal ideal.
The source states the contraction with `Ideal.comap` of an `algebraMap`; Mathlib spells that
`Ideal.under`, which is used here.

`residue_mul_eq_residue_mul_iff` follows `New.SiegelWeil.polarResidue_eq_iff` in
`src/Lib/SiegelWeil/NeighbourLattices.lean` of `grh-lean` (https://github.com/lsernau/grh-lean,
commit `72fead102f663d5c7a407964a13dc0cf9d977207`; Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open WithZero

namespace TauCeti

variable {R K S : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
  [Algebra R K] [IsFractionRing R K] [CommSemiring S] [Algebra S R]
  {v : IsDedekindDomain.HeightOneSpectrum R}

/-- An algebra action on the affine model acts on the integers of its adic completion.
Available as an instance in the scope `AdicCompletionIntegers`. -/
@[reducible]
noncomputable def adicCompletionIntegersAlgebra :
    Algebra S (v.adicCompletionIntegers K) :=
  Algebra.compHom _ (algebraMap S R)

scoped[AdicCompletionIntegers] attribute [instance 50] TauCeti.adicCompletionIntegersAlgebra

open scoped AdicCompletionIntegers

/-- The inherited algebra action on the adic valuation ring factors through the affine model.
Available as an instance in the scope `AdicCompletionIntegers`. -/
theorem adicCompletionIntegersIsScalarTower :
    IsScalarTower S R (v.adicCompletionIntegers K) :=
  .of_algebraMap_eq fun _ ↦ rfl

scoped[AdicCompletionIntegers] attribute [instance] TauCeti.adicCompletionIntegersIsScalarTower

/-- A uniformizer in an adic completion has normalized valuation `exp (-1)`. -/
theorem isUniformizer_adicCompletion_iff {x : v.adicCompletion K} :
    (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰).IsUniformizer x ↔
      Valued.v x = exp (-1) := by
  rw [Valuation.IsUniformizer.iff,
    Valuation.IsRankOneDiscrete.generator_eq_exp_neg_one_of_surjective
      (v.valuedAdicCompletion_surjective K)]
  rfl

end TauCeti

namespace IsDedekindDomain.HeightOneSpectrum

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- The completion of a field of characteristic zero at a height-one prime has characteristic
zero, since the field embeds into it. -/
instance adicCompletion_charZero [CharZero K] (v : HeightOneSpectrum R) :
    CharZero (v.adicCompletion K) :=
  charZero_of_injective_algebraMap (algebraMap K (v.adicCompletion K)).injective

/-- The prime of `R` lying under the maximal ideal of the ring of integers of the completion of
`K` at `v` is `v` itself. -/
@[simp]
lemma under_maximalIdeal_adicCompletionIntegers (v : HeightOneSpectrum R) :
    (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K)).under R = v.asIdeal := by
  ext x
  rw [Ideal.under_def, Ideal.mem_comap, ← valuation_lt_one_iff_mem (K := K)]
  -- `v.adicCompletionIntegers K` is by definition `Valued.v.valuationSubring`, which is what lets
  -- `Valuation.mem_maximalIdeal_iff` apply here.
  refine (Valuation.mem_maximalIdeal_iff (v := (Valued.v : Valuation (v.adicCompletion K)
    (WithZero (Multiplicative ℤ))))).trans ?_
  rw [algebraMap_adicCompletionIntegers_apply, valuedAdicCompletion_eq_valuation']

/-- An element of `R` maps to a unit in the ring of integers of its completion at `v` exactly
when it does not belong to `v`. -/
theorem isUnit_algebraMap_adicCompletionIntegers_iff (v : HeightOneSpectrum R) (r : R) :
    IsUnit (algebraMap R (v.adicCompletionIntegers K) r) ↔ r ∉ v.asIdeal := by
  rw [← IsLocalRing.notMem_maximalIdeal, ← Ideal.mem_under,
    v.under_maximalIdeal_adicCompletionIntegers]

/-- If `I` is contained in `v`, a representative of a unit modulo `I` is a unit in `𝒪_v`. -/
theorem isUnit_algebraMap_adicCompletionIntegers_of_isUnit_mk
    (v : HeightOneSpectrum R) {I : Ideal R}
    (h : I ≤ v.asIdeal) {a : R} (ha : IsUnit (Ideal.Quotient.mk I a)) :
    IsUnit (algebraMap R (v.adicCompletionIntegers K) a) := by
  rw [v.isUnit_algebraMap_adicCompletionIntegers_iff]
  exact Ideal.Quotient.isUnit_mk_iff_forall_isPrime.mp ha _ v.isPrime h

/-- A natural number is a unit in the ring of integers of the completion at `v` exactly when it
does not belong to `v`. -/
theorem isUnit_natCast_adicCompletionIntegers_iff (v : HeightOneSpectrum R) (n : ℕ) :
    IsUnit (n : v.adicCompletionIntegers K) ↔ (n : R) ∉ v.asIdeal := by
  rw [← v.isUnit_algebraMap_adicCompletionIntegers_iff (K := K), map_natCast]

/-- The quotient of the ring of integers of the completion at `v` by an element of `R` outside `v`
is trivial, since that element maps to a unit. -/
theorem natCard_quotient_span_algebraMap_adicCompletionIntegers (v : HeightOneSpectrum R) {r : R}
    (hr : r ∉ v.asIdeal) :
    Nat.card (v.adicCompletionIntegers K ⧸
      Ideal.span {algebraMap R (v.adicCompletionIntegers K) r}) = 1 := by
  rw [Ideal.span_singleton_eq_top.mpr ((v.isUnit_algebraMap_adicCompletionIntegers_iff r).mpr hr),
    Nat.card_eq_one_iff_unique]
  exact ⟨Ideal.Quotient.subsingleton_iff.mpr rfl, inferInstance⟩

/-- A nonzero element of `R` generates a power of the maximal ideal of the ring of integers of the
completion at `v`, a discrete valuation ring. -/
theorem exists_span_algebraMap_adicCompletionIntegers_eq_maximalIdeal_pow
    (v : HeightOneSpectrum R) {r : R} (hr : r ≠ 0) :
    ∃ e : ℕ, Ideal.span {algebraMap R (v.adicCompletionIntegers K) r} =
      IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) ^ e := by
  refine exists_maximalIdeal_pow_eq_of_principal _ (IsPrincipalIdealRing.principal _) _ ?_
  rw [Ne, Ideal.span_singleton_eq_bot,
    map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective R (v.adicCompletionIntegers K))]
  exact hr

section SingleCompletion

variable (v : HeightOneSpectrum R)

/-- An element of `R`, mapped to `K_v` through `K`, is the image of its image in `𝒪_v`. -/
@[simp]
theorem algebraMap_adicCompletion_eq_algebraMap_adicCompletionIntegers (r : R) :
    algebraMap K (v.adicCompletion K) (algebraMap R K r) =
      algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K)
        (algebraMap R (v.adicCompletionIntegers K) r) := by
  rw [ValuationSubring.algebraMap_apply, algebraMap_adicCompletionIntegers_apply,
    algebraMap_adicCompletion, Function.comp_apply, Algebra.algebraMap_self_apply]
/-- The valuation of the completion `K_v` restricts to the `v`-adic valuation of `K`. -/
@[simp]
theorem valuedAdicCompletion_algebraMap (x : K) :
    Valued.v (algebraMap K (v.adicCompletion K) x) = v.valuation K x := by
  rw [algebraMap_adicCompletion, Function.comp_apply, valuedAdicCompletion_eq_valuation',
    Algebra.algebraMap_self_apply]

/-- The valuation of the completion `K_v` extends the `v`-adic valuation of `K`. -/
instance hasExtension_valued_adicCompletion :
    (v.valuation K).HasExtension (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰) where
  val_isEquiv_comap := .of_eq (Valuation.ext fun x ↦ (v.valuedAdicCompletion_algebraMap x).symm)

/-- An element of `K` lies in the ring of integers `𝒪_v` of its completion at `v` exactly when it
is integral at `v`. -/
@[simp]
theorem algebraMap_mem_adicCompletionIntegers_iff (x : K) :
    algebraMap K (v.adicCompletion K) x ∈ v.adicCompletionIntegers K ↔ v.valuation K x ≤ 1 := by
  rw [mem_adicCompletionIntegers, algebraMap_adicCompletion, Function.comp_apply,
    valuedAdicCompletion_eq_valuation', Algebra.algebraMap_self_apply]

/-- The image of `x : R` divides the image of `y : R` in the ring of integers `𝒪_v` of the
completion at `v` exactly when `v.intValuation y ≤ v.intValuation x`.

Generalizes a local divisibility lemma of @weiwensangsang in TauCeti PR #54325. -/
@[simp]
theorem algebraMap_dvd_algebraMap_adicCompletionIntegers_iff {x y : R} :
    algebraMap R (v.adicCompletionIntegers K) x ∣ algebraMap R (v.adicCompletionIntegers K) y ↔
      v.intValuation y ≤ v.intValuation x := by
  rw [(adicCompletionIntegers.integers K v).dvd_iff_le]
  simp only [ValuationSubring.algebraMap_apply, algebraMap_adicCompletionIntegers_apply,
    valuedAdicCompletion_eq_valuation', valuation_of_algebraMap]

/-- An element of `K` with valuation one is the image of a unit in the ring of integers of its
completion at `v`. -/
theorem exists_isUnit_adicCompletionIntegers_of_valuation_eq_one {c : K}
    (hc : v.valuation K c = 1) :
    ∃ u : v.adicCompletionIntegers K, IsUnit u ∧
      (u : v.adicCompletion K) = algebraMap K (v.adicCompletion K) c := by
  have hv : Valued.v (algebraMap K (v.adicCompletion K) c) = 1 := by
    rw [algebraMap_adicCompletion, Function.comp_apply, valuedAdicCompletion_eq_valuation']
    simpa using hc
  exact ⟨⟨_, (mem_adicCompletionIntegers _ K v).mpr hv.le⟩,
    adicCompletionIntegers.isUnit_iff_valued_eq_one.mpr hv, rfl⟩

variable (K) in
/-- Every integer power `exp n` is attained as the adic valuation of a unit of `K_v`
(in particular `n = -1` supplies a uniformizer). -/
theorem exists_unit_valued_eq_exp (n : ℤ) :
    ∃ u : (v.adicCompletion K)ˣ, Valued.v (u : v.adicCompletion K) = exp n := by
  obtain ⟨x, hx⟩ := v.valuedAdicCompletion_surjective K (exp n)
  exact ⟨Units.mk0 x fun h ↦ exp_ne_zero (hx.symm.trans (by rw [h, map_zero])), hx⟩

variable (K) in
/-- The completion `K_v` has a unit `x ∈ 𝒪_v` whose inverse is not in `𝒪_v`, for instance a unit
of valuation `exp (-1)`. -/
theorem exists_mem_adicCompletionIntegers_inv_notMem :
    ∃ x : (v.adicCompletion K)ˣ, (x : v.adicCompletion K) ∈ v.adicCompletionIntegers K ∧
      ((x⁻¹ : (v.adicCompletion K)ˣ) : v.adicCompletion K) ∉ v.adicCompletionIntegers K := by
  obtain ⟨x, hx⟩ := exists_unit_valued_eq_exp K v (-1)
  refine ⟨x, ?_, ?_⟩
  · rw [mem_adicCompletionIntegers, hx]
    exact exp_le_one_iff.2 (by norm_num)
  · simp [mem_adicCompletionIntegers, hx]

/-- An irreducible element of the ring of integers of a completion has valuation `exp (-1)`. -/
theorem valued_algebraMap_eq_exp_neg_one_of_irreducible {π : v.adicCompletionIntegers K}
    (hπ : Irreducible π) :
    Valued.v (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K) π) = exp (-1) := by
  -- `v.adicCompletionIntegers K` is by definition `Valued.v.valuationSubring`, which is what lets
  -- `π`'s maximal ideal be retyped as an ideal of the valuation subring here.
  have hgen : IsLocalRing.maximalIdeal (Valued.v : Valuation (v.adicCompletion K)
      ℤᵐ⁰).valuationSubring = Ideal.span {π} := hπ.maximalIdeal_eq
  have huni := Valuation.isUniformizer_of_maximalIdeal_eq_span
    (v := (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰)) hgen
  exact TauCeti.isUniformizer_adicCompletion_iff.mp huni

/-- The height-one prime `v` generates the maximal ideal of the ring of integers of the
completion at `v`. -/
@[simp]
theorem map_asIdeal_adicCompletionIntegers :
    Ideal.map (algebraMap R (v.adicCompletionIntegers K)) v.asIdeal =
      IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap,
      ← Ideal.under_def, v.under_maximalIdeal_adicCompletionIntegers]
  · obtain ⟨π, hπ⟩ := v.intValuation_exists_uniformizer
    have hπmem : π ∈ v.asIdeal := by
      rw [← v.intValuation_lt_one_iff_mem, hπ]
      simp
    have hπval : Valued.v
        (algebraMap R (v.adicCompletionIntegers K) π : v.adicCompletion K) = exp (-1) := by
      rw [algebraMap_adicCompletionIntegers_apply, valuedAdicCompletion_eq_valuation',
        valuation_of_algebraMap, hπ]
    have hπuni : (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰).IsUniformizer
        (algebraMap R (v.adicCompletionIntegers K) π : v.adicCompletion K) := by
      exact TauCeti.isUniformizer_adicCompletion_iff.mpr hπval
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible
      (v.adicCompletionIntegers K)
    have hϖuni : (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰).IsUniformizer
        (ϖ : v.adicCompletion K) :=
      Valuation.isUniformizer_of_maximalIdeal_eq_span _ hϖ.maximalIdeal_eq
    rw [hϖ.maximalIdeal_eq]
    have hassoc : Associated ϖ (algebraMap R (v.adicCompletionIntegers K) π) :=
      Valuation.associated_of_isUniformizer hϖuni hπuni
    rw [Ideal.span_singleton_eq_span_singleton.mpr hassoc]
    exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
      (Ideal.mem_map_of_mem _ hπmem))

/-- An element of `𝒪_v` lies in the `n`-th power of the maximal ideal exactly when its valuation
is at most `exp (-n)`.

This identifies the ideal filtration of `𝒪_v` with the valuation filtration it inherits from
`K_v`, which is what makes the subspace topology visibly `𝔪`-adic below. -/
@[simp]
theorem mem_maximalIdeal_pow_iff {x : v.adicCompletionIntegers K} {n : ℕ} :
    x ∈ IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) ^ n ↔
      Valued.v (x : v.adicCompletion K) ≤ exp (-(n : ℤ)) := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (v.adicCompletionIntegers K)
  have hint := Valuation.valuationSubring.integers (v := (Valued.v : Valuation
    (v.adicCompletion K) ℤᵐ⁰))
  have hπn : Valued.v (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K) π) ^ n =
      exp (-(n : ℤ)) := by
    rw [v.valued_algebraMap_eq_exp_neg_one_of_irreducible hπ, ← exp_nsmul]
    simp
  rw [← hπn]
  exact Set.ext_iff.mp (hint.maximalIdeal_pow_eq_setOfPred_le_v_algebraMap_pow hπ n) x

/-- An element of `𝒪_v` generating the `e`-th power of the maximal ideal has valuation
`exp (-e)`. -/
theorem valued_eq_exp_neg_of_span_eq_maximalIdeal_pow {x : v.adicCompletionIntegers K} {e : ℕ}
    (hx : Ideal.span {x} = IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) ^ e) :
    Valued.v (x : v.adicCompletion K) = exp (-(e : ℤ)) := by
  have hle : Valued.v (x : v.adicCompletion K) ≤ exp (-(e : ℤ)) :=
    v.mem_maximalIdeal_pow_iff.mp (hx ▸ Ideal.mem_span_singleton_self x)
  -- `x ∉ 𝔪 ^ (e + 1)`, as `𝔪 ^ (e + 1) < 𝔪 ^ e`
  have hlt : ¬Valued.v (x : v.adicCompletion K) ≤ exp (-((e + 1 : ℕ) : ℤ)) := fun h ↦
    (Ideal.pow_succ_lt_pow (IsDiscreteValuationRing.not_a_field _) e).not_ge <|
      hx ▸ Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (v.mem_maximalIdeal_pow_iff.mpr h))
  have h0 : Valued.v (x : v.adicCompletion K) ≠ 0 := fun h0 ↦ hlt (h0 ▸ zero_le)
  rw [← exp_log h0, exp_le_exp] at hle hlt
  rw [← exp_log h0, exp_inj]
  push_cast at hlt
  omega

/-- An element of `R` lies in `v ^ n` exactly when its image in `K_v` has valuation at most
`exp (-n)`: the ideal filtration of `R` at `v` is the valuation filtration `K_v` induces on it. -/
theorem mem_asIdeal_pow_iff_valued_algebraMap_le {r : R} {n : ℕ} :
    r ∈ v.asIdeal ^ n ↔ Valued.v (algebraMap R (v.adicCompletion K) r) ≤ exp (-(n : ℤ)) := by
  rw [algebraMap_adicCompletion, Function.comp_apply, valuedAdicCompletion_eq_valuation',
    valuation_of_algebraMap, intValuation_le_pow_iff_mem]

/-- An element of `R` lies outside `v` exactly when its image in `K_v` has valuation `1`. -/
theorem notMem_asIdeal_iff_valued_algebraMap_eq_one {r : R} :
    r ∉ v.asIdeal ↔ Valued.v (algebraMap R (v.adicCompletion K) r) = 1 := by
  rw [algebraMap_adicCompletion, Function.comp_apply, valuedAdicCompletion_eq_valuation',
    valuation_of_algebraMap, intValuation_eq_one_iff]

/-- The `n`-th power of the maximal ideal of `𝒪_v` contracts to `v ^ n`: the ideal filtrations of
`R` at `v` and of `𝒪_v` are both the valuation filtration. -/
@[simp]
theorem under_maximalIdeal_pow_adicCompletionIntegers (n : ℕ) :
    (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) ^ n).under R = v.asIdeal ^ n := by
  ext r
  rw [Ideal.under_def, Ideal.mem_comap, mem_maximalIdeal_pow_iff,
    mem_asIdeal_pow_iff_valued_algebraMap_le (K := K),
    IsScalarTower.algebraMap_apply R (v.adicCompletionIntegers K) (v.adicCompletion K),
    ValuationSubring.algebraMap_apply]

/-- The maximal ideal of the ring of integers of an adic completion contains a nonzero element
whose valuation is below the valuations of `a` and `b`, and below `1`. -/
theorem exists_ne_zero_mem_maximalIdeal_valued_lt {a b : v.adicCompletionIntegers K}
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) :
    ∃ s : v.adicCompletionIntegers K,
      s ∈ IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) ∧ s ≠ 0 ∧
        Valued.v (s : v.adicCompletion K) < Valued.v (a : v.adicCompletion K) ∧
        Valued.v (s : v.adicCompletion K) < Valued.v (b : v.adicCompletion K) ∧
        Valued.v (s : v.adicCompletion K) < 1 := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (v.adicCompletionIntegers K)
  have hπv : Valued.v (π : v.adicCompletion K) = exp (-1) := by
    rw [← Algebra.algebraMap_ofSubsemiring_apply
      (Valued.v : Valuation (v.adicCompletion K) (WithZero (Multiplicative ℤ))).valuationSubring π]
    exact v.valued_algebraMap_eq_exp_neg_one_of_irreducible hπ
  have haval0 : Valued.v (a : v.adicCompletion K) ≠ 0 := by
    simp only [ne_eq, _root_.map_eq_zero, ZeroMemClass.coe_eq_zero]
    exact ha0
  have hbval0 : Valued.v (b : v.adicCompletion K) ≠ 0 := by
    simp only [ne_eq, _root_.map_eq_zero, ZeroMemClass.coe_eq_zero]
    exact hb0
  obtain ⟨n, hna, hnb⟩ := exists_exp_neg_natCast_lt_and_lt haval0 hbval0
  let s : v.adicCompletionIntegers K := π ^ (n + 1)
  have hsv : Valued.v (s : v.adicCompletion K) = exp (-((n + 1 : ℕ) : ℤ)) := by
    simp only [s]
    push_cast
    rw [map_pow, hπv, ← exp_nsmul, nsmul_eq_mul]
    congr 1
    omega
  have hsm : s ∈ IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) := by
    have h := v.mem_maximalIdeal_pow_iff (K := K) (x := s) (n := 1)
    rw [pow_one] at h
    apply h.mpr
    rw [hsv]
    exact exp_le_exp.mpr (by omega)
  have hs0 : s ≠ 0 := pow_ne_zero _ hπ.ne_zero
  refine ⟨s, hsm, hs0, ?_, ?_, ?_⟩
  · rw [hsv]
    exact (exp_lt_exp.mpr (by omega)).trans hna
  · rw [hsv]
    exact (exp_lt_exp.mpr (by omega)).trans hnb
  · rw [hsv, ← exp_zero, exp_lt_exp]
    omega

/-! ### `𝒪_v` is a complete adic Henselian local ring

The subspace topology `𝒪_v` inherits from `K_v` is the `𝔪`-adic one, and `𝒪_v` is closed in the
complete field `K_v`, hence complete. Being complete for the `𝔪`-adic topology it is `𝔪`-adically
complete, and a local ring that is complete with respect to its maximal ideal is Henselian.
-/

/-- **A closed valuation ball of `K_v` around the origin is open.**  The valuation of `K_v` is
surjective onto `ℤᵐ⁰`, so every nonzero bound is attained and the ball is the closed ball around a
point, which `Valued.isOpen_closedBall` shows is open. -/
theorem isOpen_setOf_valued_le {γ : ℤᵐ⁰} (hγ : γ ≠ 0) :
    IsOpen {z : v.adicCompletion K | Valued.v z ≤ γ} := by
  obtain ⟨z, hz⟩ := v.valuedAdicCompletion_surjective K γ
  have hr0 : Valued.v.restrict z ≠ 0 := by
    rw [ne_eq, Valuation.restrict_eq_zero_iff, hz]
    exact hγ
  have h : {y : v.adicCompletion K | Valued.v y ≤ γ} =
      {y : v.adicCompletion K | Valued.v.restrict y ≤ Valued.v.restrict z} := by
    ext y
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, Valuation.restrict_le_iff, hz]
  rw [h]
  exact Valued.isOpen_closedBall _ hr0

/-- Every neighbourhood in `K_v` of the image of an element `a` of `K` contains the images of all
`x` in `K` with `v (x - a) < ε`, for some `ε ≠ 0`. -/
theorem exists_forall_valuation_sub_lt_algebraMap_mem {a : K} {V : Set (v.adicCompletion K)}
    (hV : V ∈ nhds (algebraMap K (v.adicCompletion K) a)) :
    ∃ ε : ℤᵐ⁰, ε ≠ 0 ∧
      ∀ x : K, v.valuation K (x - a) < ε → algebraMap K (v.adicCompletion K) x ∈ V := by
  obtain ⟨ε, hε, hV⟩ := Valued.exists_forall_valued_sub_lt_mem hV
  exact ⟨ε, hε, fun x hx ↦ hV _ (by rwa [← map_sub, valuedAdicCompletion_algebraMap])⟩

/-- **Each power of the maximal ideal of `𝒪_v` is open**: `𝔪 ^ n` is the preimage under the
inclusion `𝒪_v → K_v` of a closed valuation ball, and those are open. -/
theorem isOpen_maximalIdeal_pow_adicCompletionIntegers (n : ℕ) :
    IsOpen ((IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) ^ n :
      Ideal (v.adicCompletionIntegers K)) : Set (v.adicCompletionIntegers K)) := by
  have h : ((IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) ^ n :
        Ideal (v.adicCompletionIntegers K)) : Set (v.adicCompletionIntegers K)) =
      (fun x : v.adicCompletionIntegers K ↦ (x : v.adicCompletion K)) ⁻¹'
        {y : v.adicCompletion K | Valued.v y ≤ exp (-(n : ℤ))} :=
    Set.ext fun x ↦ v.mem_maximalIdeal_pow_iff (K := K)
  rw [h]
  exact (v.isOpen_setOf_valued_le (K := K) exp_ne_zero).preimage continuous_subtypeVal

/-- **Every neighbourhood of `0` in `𝒪_v` contains a power of the maximal ideal.** A neighbourhood
is cut out by a valuation bound, and `exp` takes some integer below that bound; the corresponding
`𝔪 ^ n` is then undercut by it. -/
theorem exists_maximalIdeal_pow_subset_of_mem_nhds {s : Set (v.adicCompletionIntegers K)}
    (hs : s ∈ nhds 0) : ∃ n : ℕ, ((IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) ^ n :
      Ideal (v.adicCompletionIntegers K)) : Set (v.adicCompletionIntegers K)) ⊆ s := by
  obtain ⟨t, ht, hts⟩ := mem_nhds_subtype _ _ _ |>.mp hs
  rw [ZeroMemClass.coe_zero] at ht
  obtain ⟨γ, hγ0, hγ⟩ := Valued.exists_forall_valued_sub_lt_mem ht
  obtain ⟨m, hm⟩ : ∃ m : ℤ, exp m < γ := by
    refine ⟨log γ - 1, ?_⟩
    conv_rhs => rw [← exp_log hγ0]
    exact exp_lt_exp.mpr (by lia)
  refine ⟨(-m).toNat, fun x hx ↦ hts ?_⟩
  have h1 := v.mem_maximalIdeal_pow_iff (K := K) |>.mp hx
  refine Set.mem_preimage.mpr (hγ _ ?_)
  rw [sub_zero]
  refine h1.trans_lt ?_
  calc exp (-(((-m).toNat : ℤ))) ≤ exp m := exp_le_exp.mpr (by lia)
    _ < _ := hm

/-- The subspace topology on the ring of integers `𝒪_v` of an adic completion is the `𝔪`-adic
topology of its maximal ideal. -/
theorem isAdic_maximalIdeal_adicCompletionIntegers :
    IsAdic (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K)) :=
  isAdic_iff.mpr ⟨isOpen_maximalIdeal_pow_adicCompletionIntegers (K := K) v,
    fun _ hs ↦ exists_maximalIdeal_pow_subset_of_mem_nhds (K := K) v hs⟩

/-- `𝒪_v` is linearly topologized: its topology is the `𝔪`-adic one. -/
instance isLinearTopology_adicCompletionIntegers :
    IsLinearTopology (v.adicCompletionIntegers K) (v.adicCompletionIntegers K) :=
  v.isAdic_maximalIdeal_adicCompletionIntegers (K := K) ▸ Ideal.isLinearTopology _

/-- `isAdic_maximalIdeal_adicCompletionIntegers` as an instance, for the APIs that take
`IsAdic` as a `Fact`, such as the points of a formal group with parameters in `𝔪`. -/
instance fact_isAdic_maximalIdeal_adicCompletionIntegers :
    Fact (IsAdic (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K))) :=
  ⟨v.isAdic_maximalIdeal_adicCompletionIntegers⟩

/-- `𝒪_v` is complete: it is a closed subset of the complete field `K_v`. -/
instance completeSpace_adicCompletionIntegers : CompleteSpace (v.adicCompletionIntegers K) :=
  (Valued.isClosed_valuationSubring (v.adicCompletion K)).completeSpace_coe

/-- `𝒪_v` is a uniform additive group, as an additive subgroup of `K_v`. -/
instance isUniformAddGroup_adicCompletionIntegers :
    IsUniformAddGroup (v.adicCompletionIntegers K) :=
  ((Valued.v (R := v.adicCompletion K)).valuationSubring.toSubring.toAddSubgroup).isUniformAddGroup

/-- `𝒪_v` is `𝔪`-adically complete: its topology is the `𝔪`-adic one and it is complete. -/
instance isAdicComplete_adicCompletionIntegers :
    IsAdicComplete (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K))
      (v.adicCompletionIntegers K) :=
  -- `IsAdic` unfolds to an equality of topologies, so dot notation on it would resolve against
  -- `Eq`; the lemma is `protected` and must be named in full.
  (IsAdic.isAdicComplete_iff (v.isAdic_maximalIdeal_adicCompletionIntegers (K := K))).mpr
    ⟨inferInstance, inferInstance⟩

/-- **`R` is dense in `𝒪_v`**: every element of the ring of integers of the completion is
congruent to an element of `R` modulo any power `𝔪 ^ n` of the maximal ideal. -/
theorem exists_valued_sub_le (x : v.adicCompletionIntegers K) (n : ℕ) :
    ∃ a : R, Valued.v ((x : v.adicCompletion K) - algebraMap R (v.adicCompletion K) a) ≤
      exp (-(n : ℤ)) := by
  -- the elements of `𝒪_v` congruent to `x` modulo `𝔪 ^ n` form an open subset of `K_v`
  let U : Set (v.adicCompletionIntegers K) := (· - x) ⁻¹'
    ((IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) ^ n :
      Ideal (v.adicCompletionIntegers K)) : Set (v.adicCompletionIntegers K))
  have hU : IsOpen (((↑) : v.adicCompletionIntegers K → v.adicCompletion K) '' U) :=
    (Valued.isOpen_valuationSubring _).isOpenMap_subtypeVal _
      ((v.isOpen_maximalIdeal_pow_adicCompletionIntegers n).preimage (continuous_sub_right x))
  -- so it contains an element `z` of `K`, which is then integral at `v`
  obtain ⟨z, y, hy, hyz⟩ := (denseRange_algebraMap (K := K) v).exists_mem_open hU
    ⟨x, x, by simp [U], rfl⟩
  have hz : v.valuation K z ≤ 1 := by
    have hy1 : Valued.v (algebraMap K (v.adicCompletion K) z) ≤ 1 :=
      hyz ▸ (mem_adicCompletionIntegers R K v).mp y.property
    rwa [algebraMap_adicCompletion, Function.comp_apply, valuedAdicCompletion_eq_valuation'] at hy1
  -- and `z` is approximated by an element of `R`
  obtain ⟨a, ha⟩ := v.exists_valuation_sub_lt_of_integer hz (Units.mk0 (exp (-(n : ℤ))) exp_ne_zero)
  refine ⟨a, ?_⟩
  have hxy : Valued.v ((x : v.adicCompletion K) - y) ≤ exp (-(n : ℤ)) := by
    have hy' := (v.mem_maximalIdeal_pow_iff (K := K)).mp hy
    rwa [AddSubgroupClass.coe_sub, Valuation.map_sub_swap] at hy'
  have hza : Valued.v ((y : v.adicCompletion K) - algebraMap R (v.adicCompletion K) a) ≤
      exp (-(n : ℤ)) := by
    rw [hyz, IsScalarTower.algebraMap_apply R K (v.adicCompletion K), ← map_sub,
      algebraMap_adicCompletion, Function.comp_apply, valuedAdicCompletion_eq_valuation',
      Algebra.algebraMap_self, RingHom.id_apply, Valuation.map_sub_swap]
    exact ha.le
  rw [← sub_add_sub_cancel _ (y : v.adicCompletion K)]
  exact Valuation.map_add_le _ hxy hza

/-- **`K` is dense in `K_v`, with precision**: every element of the completion is approximated by an
element of `K` to any prescribed integer precision `N`, which may be negative. -/
theorem exists_valued_sub_algebraMap_le (x : v.adicCompletion K) (N : ℤ) :
    ∃ c : K, Valued.v (x - algebraMap K (v.adicCompletion K) c) ≤ exp (-N) :=
  -- the elements of `K_v` that approximate `x` to precision `N` form an open set containing `x`
  (denseRange_algebraMap (K := K) v).exists_mem_open
    ((v.isOpen_setOf_valued_le (K := K) (γ := exp (-N)) exp_ne_zero).preimage
      (continuous_sub_left x)) ⟨x, by simp⟩

/-- Every element of `𝒪_v` is congruent to the image of an element of `R` modulo any power
`𝔪 ^ n` of the maximal ideal: `exists_valued_sub_le` stated as ideal membership in `𝒪_v`. -/
theorem exists_algebraMap_sub_mem_maximalIdeal_pow (x : v.adicCompletionIntegers K) (n : ℕ) :
    ∃ a : R, algebraMap R (v.adicCompletionIntegers K) a - x ∈
      IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) ^ n := by
  obtain ⟨a, ha⟩ := v.exists_valued_sub_le (K := K) x n
  refine ⟨a, ?_⟩
  rw [IsScalarTower.algebraMap_apply R (v.adicCompletionIntegers K) (v.adicCompletion K),
    ValuationSubring.algebraMap_apply] at ha
  rw [mem_maximalIdeal_pow_iff, AddSubgroupClass.coe_sub, Valuation.map_sub_swap]
  exact ha

/-- Every element of `𝒪_v` is congruent to the image of an element of `R` modulo any nonzero
element of `𝒪_v`. -/
theorem exists_algebraMap_sub_mem_span_singleton (x : v.adicCompletionIntegers K)
    {y : v.adicCompletionIntegers K} (hy : y ≠ 0) :
    ∃ a : R, algebraMap R (v.adicCompletionIntegers K) a - x ∈ Ideal.span {y} := by
  obtain ⟨n, hn⟩ := exists_maximalIdeal_pow_eq_of_principal _
    (IsPrincipalIdealRing.principal _) _ (Ideal.span_singleton_eq_bot.not.mpr hy)
  exact hn ▸ v.exists_algebraMap_sub_mem_maximalIdeal_pow x n

/-- The map `R ⧸ v ^ n → 𝒪_v ⧸ 𝔪 ^ n` is bijective: injective by
`under_maximalIdeal_pow_adicCompletionIntegers`, and surjective because `R` is dense in `𝒪_v`. -/
theorem quotientMap_maximalIdeal_pow_bijective (n : ℕ) :
    Function.Bijective (Ideal.quotientMap
      (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) ^ n)
      (algebraMap R (v.adicCompletionIntegers K))
      (v.under_maximalIdeal_pow_adicCompletionIntegers (K := K) n).ge) := by
  refine ⟨Ideal.quotientMap_injective'
    (v.under_maximalIdeal_pow_adicCompletionIntegers (K := K) n).le, fun y ↦ ?_⟩
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨a, ha⟩ := v.exists_algebraMap_sub_mem_maximalIdeal_pow (K := K) x n
  exact ⟨Ideal.Quotient.mk _ a, Ideal.Quotient.eq.mpr ha⟩

/-- **`R` is dense in the ring of integers of its completion at `v`.** Equivalently, every
neighbourhood of an element of `𝒪_v` contains the image of an element of `R`. -/
theorem denseRange_algebraMap_adicCompletionIntegers :
    DenseRange (algebraMap R (v.adicCompletionIntegers K)) := by
  rw [denseRange_iff_closure_range]
  apply Set.eq_univ_of_forall
  intro x
  rw [mem_closure_iff_nhds']
  intro U hU
  have hzero : (fun z : v.adicCompletionIntegers K ↦ x - z) ⁻¹' U ∈ nhds 0 := by
    apply (continuous_const.sub continuous_id).continuousAt.preimage_mem_nhds
    simpa using hU
  obtain ⟨n, hn⟩ := v.exists_maximalIdeal_pow_subset_of_mem_nhds (K := K) hzero
  obtain ⟨a, ha⟩ := v.exists_algebraMap_sub_mem_maximalIdeal_pow (K := K) x n
  refine ⟨⟨algebraMap R (v.adicCompletionIntegers K) a, ⟨a, rfl⟩⟩, ?_⟩
  simpa only [Set.mem_preimage, sub_sub_cancel] using hn (sub_mem_comm_iff.mp ha)

/-- The residue field of `v` maps isomorphically onto the residue field of the ring of integers of
the completion at `v`. -/
noncomputable def residueFieldEquivAdicCompletionIntegers :
    (R ⧸ v.asIdeal) ≃+*
      (v.adicCompletionIntegers K ⧸ IsLocalRing.maximalIdeal (v.adicCompletionIntegers K)) := by
  refine RingEquiv.ofBijective (Ideal.quotientMap (IsLocalRing.maximalIdeal _)
    (algebraMap R (v.adicCompletionIntegers K))
    (le_of_eq (v.under_maximalIdeal_adicCompletionIntegers (K := K)).symm)) ⟨?_, ?_⟩
  · exact Ideal.quotientMap_injective'
      (le_of_eq (v.under_maximalIdeal_adicCompletionIntegers (K := K)))
  · intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨a, ha⟩ := v.exists_valued_sub_le (K := K) x 1
    refine ⟨Ideal.Quotient.mk _ a, ?_⟩
    rw [Ideal.quotientMap_mk]
    refine Ideal.Quotient.eq.mpr ?_
    refine (Valuation.mem_maximalIdeal_iff (v := (Valued.v : Valuation (v.adicCompletion K)
      ℤᵐ⁰))).mpr ?_
    push_cast [IsScalarTower.algebraMap_apply R (v.adicCompletionIntegers K)
      (v.adicCompletion K)]
    rw [Valuation.map_sub_swap]
    exact ha.trans_lt (by simp)

/-- The residue field of an adic completion is finite when the residue field at `v` is finite. -/
instance finite_residueField_adicCompletionIntegers [Finite (R ⧸ v.asIdeal)] :
    Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) :=
  Finite.of_equiv _ (v.residueFieldEquivAdicCompletionIntegers (K := K)).toEquiv

/-- The residue field of `𝒪_v` has `Nat.card` the absolute norm of `v`, the order of `R ⧸ v`; both
sides are `0` when the residue field is infinite. -/
theorem natCard_residueField_adicCompletionIntegers_eq_absNorm :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) = Ideal.absNorm v.asIdeal := by
  rw [Ideal.absNorm_of_ne_bot v.ne_bot, Submodule.cardQuot_apply]
  exact Nat.card_congr (v.residueFieldEquivAdicCompletionIntegers (K := K)).symm.toEquiv

/-- **The residue-field equivalence on a quotient representative.** This is the characterization
consumers should use; the equivalence's construction as an `Ideal.quotientMap` is an implementation
detail and should not be unfolded. -/
@[simp]
theorem residueFieldEquivAdicCompletionIntegers_apply_mk (a : R) :
    v.residueFieldEquivAdicCompletionIntegers (K := K) (Ideal.Quotient.mk v.asIdeal a) =
      Ideal.Quotient.mk (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K))
        (algebraMap R (v.adicCompletionIntegers K) a) := (rfl)

/-- Every element of the residue field of the completion at `v` is the reduction of an element
of `R`. -/
theorem residue_algebraMap_adicCompletionIntegers_surjective :
    Function.Surjective fun a : R ↦ IsLocalRing.residue (v.adicCompletionIntegers K)
      (algebraMap R (v.adicCompletionIntegers K) a) := by
  intro y
  obtain ⟨x, hx⟩ := (v.residueFieldEquivAdicCompletionIntegers (K := K)).surjective y
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact ⟨a, by
    rw [← hx, residueFieldEquivAdicCompletionIntegers_apply_mk]
    exact IsLocalRing.residue_def _⟩

/-- The residue field of the completion at a height-one prime `v` containing the prime `p` has
characteristic `p`. -/
theorem charP_residueField_adicCompletionIntegers (p : ℕ) [Fact p.Prime]
    (hp : (p : R) ∈ v.asIdeal) :
    CharP (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) p := by
  rw [CharP.charP_iff_prime_eq_zero Fact.out]
  have : algebraMap R (v.adicCompletionIntegers K) p ∈ IsLocalRing.maximalIdeal _ := by
    rw [← Ideal.mem_comap, ← Ideal.under_def, under_maximalIdeal_adicCompletionIntegers]
    exact hp
  simpa using (IsLocalRing.residue_eq_zero_iff _).2 this

private theorem finite_residueField_of_absNorm_eq_of_valued {N : ℕ}
    (habs : v.asIdeal.absNorm = N)
    (hval : Valued.v (N : v.adicCompletion K) = exp (-1 : ℤ)) :
    Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) := by
  have hNne : N ≠ 0 := by
    rintro rfl
    rw [Nat.cast_zero, map_zero] at hval
    exact WithZero.exp_ne_zero hval.symm
  exact Nat.finite_of_card_ne_zero
    (by rw [v.natCard_residueField_adicCompletionIntegers_eq_absNorm, habs]; exact hNne)

/-- At a height-one prime `v` of absolute norm `N` where `N` is a uniformiser, `N` equals the
characteristic of the residue field of `𝒪_v`. -/
theorem eq_ringChar_residueField_of_absNorm_eq {N : ℕ}
    (habs : v.asIdeal.absNorm = N)
    (hval : Valued.v (N : v.adicCompletion K) = exp (-1 : ℤ)) :
    N = ringChar (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) := by
  have hcard : Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) = N := by
    rw [v.natCard_residueField_adicCompletionIntegers_eq_absNorm, habs]
  have := v.finite_residueField_of_absNorm_eq_of_valued habs hval
  let : Fintype (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) := Fintype.ofFinite _
  set p := ringChar (IsLocalRing.ResidueField (v.adicCompletionIntegers K))
  have hp_prime : p.Prime := CharP.prime_ringChar _
  have : Fact p.Prime := ⟨hp_prime⟩
  obtain ⟨n, hpf⟩ := FiniteField.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) p
  have hp_mem : (p : v.adicCompletionIntegers K) ∈
      IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) :=
    IsLocalRing.natCast_ringChar_mem_maximalIdeal (v.adicCompletionIntegers K)
  have hp_le : Valued.v (p : v.adicCompletion K) ≤ exp (-1 : ℤ) :=
    TauCeti.lt_one_iff_le_exp_neg_one.1 (by
      simpa using (Valuation.mem_maximalIdeal_iff _ _).1 hp_mem)
  have hN_eq : N = p ^ (n : ℕ) := by rw [← hcard, Nat.card_eq_fintype_card, hpf.2]
  have hval_le : exp (-1 : ℤ) ≤ exp (-((n : ℕ) : ℤ)) := by
    rw [← hval, hN_eq, Nat.cast_pow, map_pow]
    calc Valued.v (p : v.adicCompletion K) ^ (n : ℕ)
        ≤ exp (-1 : ℤ) ^ (n : ℕ) := pow_le_pow_left₀ zero_le hp_le _
      _ = exp (-((n : ℕ) : ℤ)) := by rw [← WithZero.exp_nsmul]; simp
  have hn1 : (n : ℕ) = 1 := by
    have h1 : -1 ≤ -((n : ℕ) : ℤ) := WithZero.exp_le_exp.1 hval_le
    have h2 : 0 < (n : ℕ) := n.pos
    omega
  rw [hN_eq, hn1, pow_one]

/-- At a height-one prime `v` of absolute norm `N` where `N` is a uniformiser, `N` is prime. -/
theorem prime_of_absNorm_eq_of_valued_eq_exp_neg_one {N : ℕ}
    (habs : v.asIdeal.absNorm = N)
    (hval : Valued.v (N : v.adicCompletion K) = exp (-1 : ℤ)) :
    N.Prime := by
  have := v.finite_residueField_of_absNorm_eq_of_valued habs hval
  rw [v.eq_ringChar_residueField_of_absNorm_eq habs hval]
  exact CharP.prime_ringChar _

/-- At a height-one prime `v` of absolute norm `N` where `N` is a uniformiser, the residue field
of `𝒪_v` has characteristic `N`. -/
theorem charP_residueField_adicCompletionIntegers_of_absNorm_eq {N : ℕ}
    (habs : v.asIdeal.absNorm = N)
    (hval : Valued.v (N : v.adicCompletion K) = exp (-1 : ℤ)) :
    CharP (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) N := by
  rw [v.eq_ringChar_residueField_of_absNorm_eq habs hval]
  exact ringChar.charP _

/-- A natural number not divisible by the residue characteristic is a unit of the ring of
integers of the completion at `v`: the residue characteristic of `𝒪_v` is `p`, and a natural
number is a unit of a local ring exactly when the residue characteristic does not divide it
(`IsLocalRing.isUnit_natCast_iff_not_dvd`). -/
theorem isUnit_natCast_adicCompletionIntegers (p : ℕ) [Fact p.Prime]
    (hp : (p : R) ∈ v.asIdeal) {n : ℕ} (hn : ¬ p ∣ n) :
    IsUnit ((n : ℕ) : v.adicCompletionIntegers K) := by
  have hchar := v.charP_residueField_adicCompletionIntegers (K := K) p hp
  exact IsLocalRing.isUnit_natCast_iff_not_dvd.2 (by
    rwa [ringChar.eq (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) p])

/-- Two elements of `R` have the same reduction in the residue field of the completion at `v`
exactly when their difference lies in `v`. -/
theorem residue_algebraMap_adicCompletionIntegers_eq_iff {x y : R} :
    IsLocalRing.residue (v.adicCompletionIntegers K) (algebraMap R (v.adicCompletionIntegers K) x) =
        IsLocalRing.residue (v.adicCompletionIntegers K)
          (algebraMap R (v.adicCompletionIntegers K) y) ↔
      x - y ∈ v.asIdeal := by
  rw [← v.under_maximalIdeal_adicCompletionIntegers (K := K), Ideal.under_def, Ideal.mem_comap,
    map_sub, ← IsLocalRing.residue_eq_zero_iff, map_sub, sub_eq_zero]

variable {v} in
/-- For `ϖ ∈ K_v` of valuation `exp (-1)` and `t, t' ∈ K_v` with `ϖ t, ϖ t'` integral, the
residues of `ϖ t` and `ϖ t'` agree exactly when `t - t'` is integral. -/
theorem residue_mul_eq_residue_mul_iff {ϖ t t' : v.adicCompletion K}
    (hϖ : Valued.v ϖ = exp (-1 : ℤ)) (ht : ϖ * t ∈ v.adicCompletionIntegers K)
    (ht' : ϖ * t' ∈ v.adicCompletionIntegers K) :
    IsLocalRing.residue (v.adicCompletionIntegers K) ⟨ϖ * t, ht⟩ =
        IsLocalRing.residue (v.adicCompletionIntegers K) ⟨ϖ * t', ht'⟩ ↔
      t - t' ∈ v.adicCompletionIntegers K := by
  refine (Valuation.residue_eq_residue_iff_sub_lt_one Valued.v).trans ?_
  have h : Valued.v (ϖ * t - ϖ * t') = (exp (1 : ℤ))⁻¹ * Valued.v (t - t') := by
    rw [← mul_sub, Valuation.map_mul, hϖ, inv_exp]
  rw [h, inv_mul_lt_iff₀ exp_pos, mul_one, mem_adicCompletionIntegers]
  simpa using lt_mul_exp_iff_le (x := Valued.v (t - t')) one_ne_zero

variable {v} in
/-- For `ϖ ∈ K_v` of valuation `exp (-1)` and `u ∈ 𝒪_v`, `x - u / ϖ` is integral in `K_v`
exactly when `ϖ * x` is integral and its residue in `𝒪_v / 𝔪_v` equals the residue of `u`. -/
theorem sub_div_mem_adicCompletionIntegers_iff_residue {ϖ : v.adicCompletion K}
    (hϖ : Valued.v ϖ = exp (-1 : ℤ)) (x : v.adicCompletion K)
    (u : v.adicCompletionIntegers K) :
    x - (u : v.adicCompletion K) / ϖ ∈ v.adicCompletionIntegers K ↔
      ∃ hx : ϖ * x ∈ v.adicCompletionIntegers K,
        IsLocalRing.residue (v.adicCompletionIntegers K) ⟨_, hx⟩ =
          IsLocalRing.residue (v.adicCompletionIntegers K) u := by
  have hϖne : ϖ ≠ 0 := fun h0 ↦ by
    rw [h0, map_zero] at hϖ; exact WithZero.exp_ne_zero hϖ.symm
  have hϖu_eq : ϖ * ((u : v.adicCompletion K) / ϖ) = u := mul_div_cancel₀ _ hϖne
  have hϖu : ϖ * ((u : v.adicCompletion K) / ϖ) ∈ v.adicCompletionIntegers K := by
    rw [hϖu_eq]; exact u.property
  have hres_u : IsLocalRing.residue (v.adicCompletionIntegers K) ⟨_, hϖu⟩ =
      IsLocalRing.residue (v.adicCompletionIntegers K) u := by
    rw [show (⟨_, hϖu⟩ : v.adicCompletionIntegers K) = u from Subtype.ext hϖu_eq]
  constructor
  · intro h
    have hϖ_mem : ϖ ∈ v.adicCompletionIntegers K := by
      rw [mem_adicCompletionIntegers, hϖ, ← WithZero.exp_zero]
      exact WithZero.exp_le_exp.2 (by norm_num)
    have hϖx : ϖ * x ∈ v.adicCompletionIntegers K := by
      have h_eq : ϖ * x = ϖ * (x - (u : v.adicCompletion K) / ϖ) +
          ϖ * ((u : v.adicCompletion K) / ϖ) := by
        ring
      rw [h_eq]
      exact add_mem (mul_mem hϖ_mem h) hϖu
    exact ⟨hϖx, hres_u ▸ (residue_mul_eq_residue_mul_iff hϖ hϖx hϖu).2 h⟩
  · rintro ⟨hϖx, hres⟩
    exact (residue_mul_eq_residue_mul_iff hϖ hϖx hϖu).1 (hres.trans hres_u.symm)

/-- At a height-one prime `v` of absolute norm `N` where `N` is a uniformiser, for any
`x : K_v` there is a class `b : ZMod N` such that `x - y.val / N` is integral if and only if
`N * x` is integral and `b = y`. -/
theorem exists_sub_div_natCast_mem_adicCompletionIntegers_iff {N : ℕ}
    (habs : v.asIdeal.absNorm = N)
    (hval : Valued.v (N : v.adicCompletion K) = exp (-1 : ℤ))
    (x : v.adicCompletion K) :
    ∃ b : ZMod N, ∀ y : ZMod N,
      x - (y.val : v.adicCompletion K) / N ∈ v.adicCompletionIntegers K ↔
        (N : v.adicCompletion K) * x ∈ v.adicCompletionIntegers K ∧ b = y := by
  have hNprime : N.Prime := v.prime_of_absNorm_eq_of_valued_eq_exp_neg_one habs hval
  have hchar : CharP (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) N :=
    v.charP_residueField_adicCompletionIntegers_of_absNorm_eq habs hval
  have : Fact N.Prime := ⟨hNprime⟩
  have : NeZero N := ⟨hNprime.ne_zero⟩
  have hcard : Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) = N := by
    rw [v.natCard_residueField_adicCompletionIntegers_eq_absNorm, habs]
  have := v.finite_residueField_of_absNorm_eq_of_valued habs hval
  let : Fintype (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) := Fintype.ofFinite _
  let f : ZMod N →+* IsLocalRing.ResidueField (v.adicCompletionIntegers K) :=
    ZMod.castHom (dvd_refl N) _
  have hbij : Function.Bijective f :=
    ZMod.castHom_bijective _ (by rw [← Nat.card_eq_fintype_card, hcard])
  by_cases hNx : (N : v.adicCompletion K) * x ∈ v.adicCompletionIntegers K
  · obtain ⟨b, hb⟩ := hbij.2 (IsLocalRing.residue (v.adicCompletionIntegers K) ⟨_, hNx⟩)
    refine ⟨b, fun y ↦ (sub_div_mem_adicCompletionIntegers_iff_residue hval x
      (y.val : v.adicCompletionIntegers K)).trans ?_⟩
    have hfy : f y = IsLocalRing.residue (v.adicCompletionIntegers K)
        (y.val : v.adicCompletionIntegers K) := by
      rw [map_natCast]; simp [f]
    simp only [hNx, exists_prop, true_and, ← hb, ← hfy, hbij.1.eq_iff]
  · exact ⟨0, fun y ↦ (sub_div_mem_adicCompletionIntegers_iff_residue hval x
      (y.val : v.adicCompletionIntegers K)).trans (by simp [hNx])⟩

end SingleCompletion

variable (K) in
/-- Reduction `R ⧸ 𝔪 → 𝒪_v ⧸ 𝔭_v` to the residue field of the completion at a place `v` dividing
`𝔪`. -/
noncomputable def quotientResidue (v : HeightOneSpectrum R) {𝔪 : Ideal R} (h : 𝔪 ≤ v.asIdeal) :
    R ⧸ 𝔪 →+* IsLocalRing.ResidueField (v.adicCompletionIntegers K) :=
  Ideal.Quotient.lift 𝔪
    ((IsLocalRing.residue _).comp (algebraMap R (v.adicCompletionIntegers K))) fun r hr ↦ by
      simpa using (v.residue_algebraMap_adicCompletionIntegers_eq_iff (K := K) (y := 0)).2
        (by simpa using h hr)

/-- The residue at `v` of the class of `r ∈ R` is the residue of `r` in `𝒪_v`. -/
@[simp]
theorem quotientResidue_mk (v : HeightOneSpectrum R) {𝔪 : Ideal R} (h : 𝔪 ≤ v.asIdeal) (r : R) :
    v.quotientResidue K h (Ideal.Quotient.mk 𝔪 r) =
      IsLocalRing.residue _ (algebraMap R (v.adicCompletionIntegers K) r) :=
  Ideal.Quotient.lift_mk _ _ _

variable (K) in
/-- The local integers `𝒪_v` as an `R`-submodule of the completion `K_v` at a finite place `v`.
The quotient `K_v ⧸ 𝒪_v` is the module of principal parts at `v`. -/
noncomputable def adicCompletionIntegersSubmodule (v : HeightOneSpectrum R) :
    Submodule R (v.adicCompletion K) where
  carrier := v.adicCompletionIntegers K
  add_mem' := add_mem
  zero_mem' := zero_mem _
  smul_mem' r x hx := by
    rw [Algebra.smul_def]
    exact mul_mem (coe_mem_adicCompletionIntegers v r) hx

variable (K) in
/-- Membership in `adicCompletionIntegersSubmodule` is membership in the local integers. -/
@[simp]
theorem mem_adicCompletionIntegersSubmodule {v : HeightOneSpectrum R} {x : v.adicCompletion K} :
    x ∈ v.adicCompletionIntegersSubmodule K ↔ x ∈ v.adicCompletionIntegers K :=
  Iff.rfl

end IsDedekindDomain.HeightOneSpectrum

namespace TauCeti

open scoped AdicCompletionIntegers

variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
  [Algebra R K] [IsFractionRing R K]

/-- The affine-model residue comparison as an equivalence over any scalars acting on the model.
Use the scope `AdicCompletionIntegers` for the inherited action on completed integers. -/
noncomputable def residueFieldAlgEquivAdicCompletionIntegers
    (S : Type*) [CommRing S] [Algebra S R] {v : IsDedekindDomain.HeightOneSpectrum R} :
    (R ⧸ v.asIdeal) ≃ₐ[S] IsLocalRing.ResidueField (v.adicCompletionIntegers K) :=
  AlgEquiv.ofCommutes (e := v.residueFieldEquivAdicCompletionIntegers (K := K))
    (fun c ↦ v.residueFieldEquivAdicCompletionIntegers_apply_mk (K := K)
      (algebraMap S R c))

/-- The scalar-preserving residue comparison has Mathlib's underlying ring comparison. -/
@[simp]
theorem residueFieldAlgEquivAdicCompletionIntegers_apply
    (S : Type*) [CommRing S] [Algebra S R] {v : IsDedekindDomain.HeightOneSpectrum R}
    (x : R ⧸ v.asIdeal) :
    residueFieldAlgEquivAdicCompletionIntegers (K := K) S x =
      v.residueFieldEquivAdicCompletionIntegers (K := K) x := (rfl)

end TauCeti

end
