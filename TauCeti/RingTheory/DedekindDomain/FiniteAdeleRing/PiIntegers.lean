/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.Topology.LocallyConstant.Basic
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.ClassGroup
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Decomposition
public import TauCeti.RingTheory.Valuation.Pair
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
import TauCeti.Topology.Algebra.Group.LocallyConstant

/-!
# The integers at a set of places and their reduction

Let `R` be a Dedekind domain with fraction field `K` and `S` a set of height one primes of `R`.
The integers `∏_{v ∈ S} 𝒪_v` of `∏_{v ∈ S} K_v`
(`IsDedekindDomain.FiniteAdeleRing.piIntegers K S`) map to each local ring of integers `𝒪_v`
(`IsDedekindDomain.FiniteAdeleRing.piIntegersEval`) and, by reduction at every place, to the
product of the residue fields `∏_{v ∈ S} k_v`
(`IsDedekindDomain.FiniteAdeleRing.piIntegersResidue`).

The subring `∏_{v ∈ S} 𝒪_v` is a valuation pair in `∏_{v ∈ S} K_v`.

The reduction is surjective, and an element of `∏_{v ∈ S} 𝒪_v` is invertible as soon as its
reduction is, since each `𝒪_v` is local. For a finite set `S` the reduction is locally constant,
the maximal ideals of the `𝒪_v` being open, so the units of `∏_{v ∈ S} 𝒪_v` form an open subset;
and a unit of `∏_{v ∈ S} 𝒪_v`, extended by `1` off `S`, is an everywhere-integral finite idele.

## Main definitions

* `IsDedekindDomain.FiniteAdeleRing.piIntegersEval K S v`: the component `∏_{v ∈ S} 𝒪_v → 𝒪_v`.
* `IsDedekindDomain.FiniteAdeleRing.piIntegersResidue K S`: the reduction
  `∏_{v ∈ S} 𝒪_v → ∏_{v ∈ S} k_v`.
* `IsDedekindDomain.FiniteAdeleRing.piIntegersExtendByZero K S`: the extension by zero
  `∏_{v ∈ S} 𝒪_v → Ô`, for any set `S`.

## Main results

* `IsDedekindDomain.FiniteAdeleRing.isValuationPair_piIntegers`: `∏_{v ∈ S} 𝒪_v` is a valuation
  pair in `∏_{v ∈ S} K_v`.
* `IsDedekindDomain.FiniteAdeleRing.isUnit_of_isUnit_piIntegersResidue`: an element whose
  reduction is invertible is invertible.
* `IsDedekindDomain.FiniteAdeleRing.piIntegersResidue_surjective`: the reduction is surjective.
* `IsDedekindDomain.FiniteAdeleRing.isLocallyConstant_piIntegersResidue`: for finite `S` the
  reduction is locally constant.
* `IsDedekindDomain.FiniteAdeleRing.isOpen_setOf_isUnit_piIntegers`: for finite `S`, the units of
  `∏_{v ∈ S} 𝒪_v` form an open subset.
* `IsDedekindDomain.FiniteAdeleRing.extendByOneUnits_map_mem_integralUnits`: a unit of
  `∏_{v ∈ S} 𝒪_v`, extended by `1` off `S`, is an everywhere-integral finite idele.

## References

The reduction plays the role of `New.Exchange.residueAt` and
`New.Exchange.isUnit_iff_residueAt_ne_zero` in
`src/Lib/ClassField/HeckeCharacter/SplitTameCharacters.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean); there it is read one place at a time.
The extension by zero is adapted from the section `sec` in the proof of
`New.Exchange.exists_semilocalModReduction` in
`src/New/Determinant/Exchange/TheoremForPartners.lean` of the same repository and commit, where `S`
is finite. The openness of the units is one of the properties of the integers used with
`New.sameSectionPairs.exists_linear_factor` in `New.Exchange.exists_linear_thetaLarge`
(`src/New/Determinant/Exchange/EquivariantDifference.lean`, same repository and commit).
-/

public section
noncomputable section

open IsDedekindDomain HeightOneSpectrum

namespace IsDedekindDomain.FiniteAdeleRing

variable {R : Type*} [CommRing R] [IsDedekindDomain R] (K : Type*) [Field K] [Algebra R K]
  [IsFractionRing R K] (S : Set (HeightOneSpectrum R))

/-- The integers `∏_{v ∈ S} 𝒪_v` are a valuation pair in `∏_{v ∈ S} K_v`. -/
theorem isValuationPair_piIntegers : (piIntegers K S).IsValuationPair := by
  have h : piIntegers K S = ⨅ v : S, (v.val.adicCompletionIntegers K).toSubring.comap
      (Pi.evalRingHom (fun v : S ↦ v.val.adicCompletion K) v) := by
    ext y
    simp [Subring.mem_iInf]
  rw [h]
  exact .pi fun v ↦ (v.val.adicCompletionIntegers K).isValuationPair_toSubring

/-- The integers `∏_{v ∈ S} 𝒪_v` act on `∏_{v ∈ S} K_v` by inclusion. A shortcut for
`Algebra.ofSubsemiring`, which instance search does not reach in time. -/
instance : Algebra (piIntegers K S) (∀ v : S, v.val.adicCompletion K) :=
  Algebra.ofSubsemiring (piIntegers K S)

/-- The component `∏_{v ∈ S} 𝒪_v → 𝒪_v` at a place `v ∈ S`. -/
def piIntegersEval (v : S) : piIntegers K S →+* v.val.adicCompletionIntegers K :=
  (Pi.evalRingHom (fun v : S ↦ v.val.adicCompletion K) v).restrict (piIntegers K S)
    (v.val.adicCompletionIntegers K) fun _ hx ↦ mem_piIntegers.mp hx v

variable {K S} in
/-- The component at `v` of an element of `∏_{v ∈ S} 𝒪_v` is its value at `v`. -/
@[simp]
theorem coe_piIntegersEval_apply (v : S) (x : piIntegers K S) :
    (piIntegersEval K S v x : v.val.adicCompletion K) = x.val v :=
  (rfl)

/-- The reduction `∏_{v ∈ S} 𝒪_v → ∏_{v ∈ S} k_v` to the residue fields at every place of
`S`. -/
def piIntegersResidue :
    piIntegers K S →+* ∀ v : S, IsLocalRing.ResidueField (v.val.adicCompletionIntegers K) :=
  RingHom.pi fun v ↦ (IsLocalRing.residue _).comp (piIntegersEval K S v)

variable {K S}

/-- The reduction at `v` of an element of `∏_{v ∈ S} 𝒪_v` is the residue of its component. -/
@[simp]
theorem piIntegersResidue_apply (x : piIntegers K S) (v : S) :
    piIntegersResidue K S x v = IsLocalRing.residue _ (piIntegersEval K S v x) :=
  (rfl)

/-- An element of `∏_{v ∈ S} 𝒪_v` whose reduction is invertible is invertible. -/
theorem isUnit_of_isUnit_piIntegersResidue {x : piIntegers K S}
    (hx : IsUnit (piIntegersResidue K S x)) : IsUnit x := by
  -- every component is a unit of the local ring `𝒪_v`
  have hv (v : S) : IsUnit (piIntegersEval K S v x) :=
    isUnit_of_map_unit (IsLocalRing.residue _) _ (Pi.isUnit_iff.mp hx v)
  choose u hu using hv
  refine .of_mul_eq_one ⟨fun v ↦ ((u v)⁻¹ : (v.val.adicCompletionIntegers K)ˣ).val.val,
    mem_piIntegers.mpr fun v ↦ ((u v)⁻¹ : (v.val.adicCompletionIntegers K)ˣ).val.property⟩
    (Subtype.ext ?_)
  funext v
  rw [Subring.coe_mul, Pi.mul_apply, ← coe_piIntegersEval_apply, ← hu v, ← Subring.coe_mul,
    Units.mul_inv]
  simp

instance : IsLocalHom (piIntegersResidue K S) :=
  ⟨fun _ ↦ isUnit_of_isUnit_piIntegersResidue⟩

/-- The reduction `∏_{v ∈ S} 𝒪_v → ∏_{v ∈ S} k_v` is surjective. -/
theorem piIntegersResidue_surjective : Function.Surjective (piIntegersResidue K S) := by
  intro y
  choose x hx using fun v : S ↦ IsLocalRing.residue_surjective (y v)
  refine ⟨⟨fun v ↦ x v, mem_piIntegers.2 fun v ↦ (x v).property⟩, funext fun v ↦ ?_⟩
  rw [piIntegersResidue_apply, ← hx v]
  exact congrArg _ (Subtype.ext (coe_piIntegersEval_apply _ _))

/-- For a finite set `S` of places, the reduction `∏_{v ∈ S} 𝒪_v → ∏_{v ∈ S} k_v` is locally
constant. -/
theorem isLocallyConstant_piIntegersResidue (hS : S.Finite) :
    IsLocallyConstant (piIntegersResidue K S) := by
  have : Finite S := hS
  refine (piIntegersResidue K S).toAddMonoidHom.isLocallyConstant_of_isOpen_ker ?_
  -- the kernel is the set of elements all of whose components lie in the maximal ideals
  have hker : ((piIntegersResidue K S).toAddMonoidHom.ker : Set (piIntegers K S)) =
      ⋂ v : S, piIntegersEval K S v ⁻¹'
        (IsLocalRing.maximalIdeal (v.val.adicCompletionIntegers K) : Set _) := by
    ext x
    simp [funext_iff, IsLocalRing.residue_eq_zero_iff]
  rw [hker]
  refine isOpen_iInter_of_finite fun v ↦ IsOpen.preimage ?_ ?_
  · exact Continuous.subtype_mk ((continuous_apply v).comp continuous_subtypeVal) _
  · simpa using v.val.isOpen_maximalIdeal_pow_adicCompletionIntegers (K := K) 1

/-- For a finite set `S`, the units of `∏_{v ∈ S} 𝒪_v` form an open subset. -/
theorem isOpen_setOf_isUnit_piIntegers (hS : S.Finite) :
    IsOpen {x : piIntegers K S | IsUnit x} := by
  simp_rw [← isUnit_map_iff (piIntegersResidue K S)]
  exact isLocallyConstant_piIntegersResidue hS {y | IsUnit y}

variable (K S) in
open scoped Classical in
/-- Extension by zero `∏_{v ∈ S} 𝒪_v → Ô`, for any set `S` of places, as a non-unital ring
homomorphism. -/
def piIntegersExtendByZero : piIntegers K S →ₙ+* integralAdeles R K :=
  (NonUnitalRingHomClass.toNonUnitalRingHom (integralAdelesEquivPi (R := R) K).symm).comp <|
    NonUnitalRingHom.pi fun v ↦
      if hv : v ∈ S then (piIntegersEval K S ⟨v, hv⟩ : _ →ₙ+* v.adicCompletionIntegers K) else 0

/-- At a place `v ∈ S`, the extension by zero of `y` has the component of `y`. -/
@[simp]
theorem integralProj_piIntegersExtendByZero_of_mem (y : piIntegers K S)
    {v : HeightOneSpectrum R} (hv : v ∈ S) :
    integralProj K v (piIntegersExtendByZero K S y) = piIntegersEval K S ⟨v, hv⟩ y := by
  simp only [piIntegersExtendByZero, NonUnitalRingHom.comp_apply,
    RingEquiv.coe_toNonUnitalRingHom, integralProj_integralAdelesEquivPi_symm,
    NonUnitalRingHom.pi_apply, dite_eq_left hv]
  -- `piIntegersEval` and its coercion to a non-unital homomorphism are the same function.
  rfl

/-- At a place `v ∉ S`, the extension by zero of `y` has component `0`. -/
@[simp]
theorem integralProj_piIntegersExtendByZero_of_notMem (y : piIntegers K S)
    {v : HeightOneSpectrum R} (hv : v ∉ S) :
    integralProj K v (piIntegersExtendByZero K S y) = 0 := by
  simp [piIntegersExtendByZero, hv]

/-- For a finite set `S` of places, the extension by zero of an element of `∏_{v ∈ S} 𝒪_v` is its
extension by zero as an element of `∏_{v ∈ S} K_v`. -/
theorem coe_piIntegersExtendByZero (hS : S.Finite) (y : piIntegers K S) :
    (piIntegersExtendByZero K S y : FiniteAdeleRing R K) = extendByZeroAt hS y := by
  refine FiniteAdeleRing.ext K fun v ↦ ?_
  rw [← coe_integralProj_apply]
  by_cases hv : v ∈ S
  · rw [integralProj_piIntegersExtendByZero_of_mem y hv, extendByZeroAt_apply_of_mem hS _ hv,
      coe_piIntegersEval_apply]
  · rw [integralProj_piIntegersExtendByZero_of_notMem y hv, extendByZeroAt_apply_of_notMem hS _ hv,
      ZeroMemClass.coe_zero]

/-- For a finite set `S` of places, the finite idele with components a unit `t` of
`∏_{v ∈ S} 𝒪_v` at the places of `S` and `1` elsewhere is an everywhere-integral unit. -/
theorem extendByOneUnits_map_mem_integralUnits (hS : S.Finite) (t : (piIntegers K S)ˣ) :
    extendByOneUnits hS (Units.map (piIntegers K S).subtype.toMonoidHom t) ∈
      integralUnits R K := by
  refine mem_integralUnits_iff_forall_mem_adicCompletionIntegers.2 fun v ↦ ?_
  rw [← map_inv, ← map_inv]
  by_cases hv : v ∈ S
  · simp only [extendByOneUnits_apply_of_mem _ _ hv, Units.coe_map, RingHom.toMonoidHom_eq_coe,
      MonoidHom.coe_ofClass, Subring.coe_subtype]
    exact ⟨mem_piIntegers.mp (t : piIntegers K S).property ⟨v, hv⟩,
      mem_piIntegers.mp ((t⁻¹ : (piIntegers K S)ˣ) : piIntegers K S).property ⟨v, hv⟩⟩
  · simp only [extendByOneUnits_apply_of_notMem _ _ hv]
    exact ⟨one_mem _, one_mem _⟩

end IsDedekindDomain.FiniteAdeleRing
