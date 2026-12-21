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
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
import TauCeti.Topology.Algebra.Group.LocallyConstant

/-!
# Reduction of the integers at a set of places

Let `R` be a Dedekind domain with fraction field `K` and `S` a set of height one primes of `R`.
The integers `∏_{v ∈ S} 𝒪_v` of `∏_{v ∈ S} K_v`
(`IsDedekindDomain.FiniteAdeleRing.piIntegers K S`) map to each local ring of integers `𝒪_v`
(`IsDedekindDomain.FiniteAdeleRing.piIntegersEval`) and, by reduction at every place, to the
product of the residue fields `∏_{v ∈ S} k_v`
(`IsDedekindDomain.FiniteAdeleRing.piIntegersResidue`).

An element of `∏_{v ∈ S} 𝒪_v` is invertible as soon as its reduction is, since each `𝒪_v` is
local. For a finite set `S` the reduction is locally constant, the maximal ideals of the `𝒪_v`
being open, and a unit of `∏_{v ∈ S} 𝒪_v`, extended by `1` off `S`, is an everywhere-integral
finite idele.

## Main definitions

* `IsDedekindDomain.FiniteAdeleRing.piIntegersEval K S v`: the component `∏_{v ∈ S} 𝒪_v → 𝒪_v`.
* `IsDedekindDomain.FiniteAdeleRing.piIntegersResidue K S`: the reduction
  `∏_{v ∈ S} 𝒪_v → ∏_{v ∈ S} k_v`.

## Main results

* `IsDedekindDomain.FiniteAdeleRing.isUnit_of_isUnit_piIntegersResidue`: an element whose
  reduction is invertible is invertible.
* `IsDedekindDomain.FiniteAdeleRing.isLocallyConstant_piIntegersResidue`: for finite `S` the
  reduction is locally constant.
* `IsDedekindDomain.FiniteAdeleRing.extendByOneUnits_map_mem_integralUnits`: a unit of
  `∏_{v ∈ S} 𝒪_v`, extended by `1` off `S`, is an everywhere-integral finite idele.

* `IsDedekindDomain.FiniteAdeleRing.extendByZeroAt_mem_integralAdeles_iff`: an element of
  `∏_{v ∈ S} K_v`, extended by `0` off `S`, is an integral finite adele exactly when it lies in
  `∏_{v ∈ S} 𝒪_v`.

## References

The reduction plays the role of `New.Exchange.residueAt` and
`New.Exchange.isUnit_iff_residueAt_ne_zero` in
`src/Lib/ClassField/HeckeCharacter/SplitTameCharacters.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean); there it is read one place at a time.
The criterion for the extension by zero to be integral is adapted from a step of
`New.Exchange.exists_semilocalModReduction` in
`src/New/Determinant/Exchange/TheoremForPartners.lean` of the same repository and commit.
-/

public section
noncomputable section

open IsDedekindDomain HeightOneSpectrum

namespace IsDedekindDomain.FiniteAdeleRing

variable {R : Type*} [CommRing R] [IsDedekindDomain R] (K : Type*) [Field K] [Algebra R K]
  [IsFractionRing R K] (S : Set (HeightOneSpectrum R))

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

/-- The extension by zero of `y ∈ ∏_{v ∈ S} K_v` is an integral finite adele exactly when
`y ∈ ∏_{v ∈ S} 𝒪_v`. -/
theorem extendByZeroAt_mem_integralAdeles_iff (hS : S.Finite)
    {y : ∀ v : S, v.val.adicCompletion K} :
    extendByZeroAt hS y ∈ integralAdeles R K ↔ y ∈ piIntegers K S := by
  rw [mem_integralAdeles, mem_piIntegers]
  refine ⟨fun h v ↦ by simpa only [extendByZeroAt_apply_of_mem hS y v.property] using h v.val,
    fun h v ↦ ?_⟩
  by_cases hv : v ∈ S
  · rw [extendByZeroAt_apply_of_mem hS y hv]
    exact h ⟨v, hv⟩
  · rw [extendByZeroAt_apply_of_notMem hS y hv]
    exact zero_mem _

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
