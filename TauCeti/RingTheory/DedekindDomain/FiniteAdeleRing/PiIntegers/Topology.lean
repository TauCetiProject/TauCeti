/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Spectrum.Maximal.Defs
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.PiIntegers
import Mathlib.RingTheory.Artinian.Module

/-!
# Topology and maximal ideals of the integers at a finite set of places

Let `R` be a Dedekind domain with fraction field `K` and `S` a finite set of height one primes of
`R`. The integers `O = ∏_{v ∈ S} 𝒪_v` (`IsDedekindDomain.FiniteAdeleRing.piIntegers K S`) of
`A = ∏_{v ∈ S} K_v` are open in `A`, their units are open in `O`, and `O` has finitely many
maximal ideals: the reduction `O → ∏_{v ∈ S} k_v`
(`IsDedekindDomain.FiniteAdeleRing.piIntegersResidue`) is surjective and its kernel lies in every
maximal ideal. `O` is compact when every `𝒪_v` is, as for a number field. With the valuation pair
property of `O` in `A`, these are the conditions on the integers of `A` under which a linear
functional of matrix functions over `A`, equivariant for `GL_n(A)`, factors through the
same-section partner (`TauCeti.sameSectionPairs.exists_linear_factor`).

## Main results

* `IsDedekindDomain.FiniteAdeleRing.isOpen_piIntegers`,
  `IsDedekindDomain.FiniteAdeleRing.isCompact_piIntegers`: for finite `S`, `O` is open in `A`, and
  it is compact when every `𝒪_v` is.
* `IsDedekindDomain.FiniteAdeleRing.isOpen_setOf_isUnit_piIntegers`: for finite `S`, the units of
  `O` form an open subset of `O`.
* `IsDedekindDomain.FiniteAdeleRing.finite_maximalSpectrum_piIntegers`: for finite `S`, `O` has
  finitely many maximal ideals (an instance under `Finite S`).

## References

These are the properties of the integers of `∏_{v ∈ S} K_v` used with
`New.sameSectionPairs.exists_linear_factor` in `New.Exchange.exists_linear_thetaLarge` in
`src/New/Determinant/Exchange/EquivariantDifference.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean).
-/

public section
noncomputable section

open IsDedekindDomain HeightOneSpectrum

namespace IsDedekindDomain.FiniteAdeleRing

variable {R : Type*} [CommRing R] [IsDedekindDomain R] (K : Type*) [Field K] [Algebra R K]
  [IsFractionRing R K] (S : Set (HeightOneSpectrum R))

/-- `∏_{v ∈ S} 𝒪_v` is the product of the sets `𝒪_v`. -/
theorem coe_piIntegers_eq_pi : (piIntegers K S : Set (∀ v : S, v.val.adicCompletion K)) =
    Set.univ.pi fun v : S ↦ (v.val.adicCompletionIntegers K : Set (v.val.adicCompletion K)) := by
  ext x
  simp

variable {K S}

/-- For a finite set `S`, `∏_{v ∈ S} 𝒪_v` is open in `∏_{v ∈ S} K_v`. -/
theorem isOpen_piIntegers (hS : S.Finite) :
    IsOpen (piIntegers K S : Set (∀ v : S, v.val.adicCompletion K)) := by
  have : Finite S := hS
  rw [coe_piIntegers_eq_pi]
  exact isOpen_set_pi Set.finite_univ fun _ _ ↦ Valued.isOpen_valuationSubring _

/-- `∏_{v ∈ S} 𝒪_v` is compact when every `𝒪_v` with `v ∈ S` is, as for the ring of integers of
a number field. -/
theorem isCompact_piIntegers
    [∀ v : S, CompactSpace (v.val.adicCompletionIntegers K)] :
    IsCompact (piIntegers K S : Set (∀ v : S, v.val.adicCompletion K)) := by
  rw [coe_piIntegers_eq_pi]
  exact isCompact_univ_pi fun v ↦ isCompact_iff_compactSpace.2 inferInstance

/-- An element of `∏_{v ∈ S} 𝒪_v` is invertible exactly when its reduction is. -/
theorem isUnit_piIntegersResidue_iff {x : piIntegers K S} :
    IsUnit (piIntegersResidue K S x) ↔ IsUnit x :=
  ⟨isUnit_of_isUnit_piIntegersResidue, fun h ↦ h.map _⟩

/-- For a finite set `S`, the units of `∏_{v ∈ S} 𝒪_v` form an open subset. -/
theorem isOpen_setOf_isUnit_piIntegers (hS : S.Finite) :
    IsOpen {x : piIntegers K S | IsUnit x} := by
  simp_rw [← isUnit_piIntegersResidue_iff]
  exact isLocallyConstant_piIntegersResidue hS {y | IsUnit y}

/-- The reduction `∏_{v ∈ S} 𝒪_v → ∏_{v ∈ S} k_v` is surjective. -/
theorem piIntegersResidue_surjective : Function.Surjective (piIntegersResidue K S) := by
  intro y
  choose x hx using fun v : S ↦ IsLocalRing.residue_surjective (y v)
  refine ⟨⟨fun v ↦ x v, mem_piIntegers.2 fun v ↦ (x v).property⟩, funext fun v ↦ ?_⟩
  rw [piIntegersResidue_apply, ← hx v]
  exact congrArg _ (Subtype.ext (coe_piIntegersEval_apply _ _))

/-- The kernel of the reduction lies in every maximal ideal of `∏_{v ∈ S} 𝒪_v`. -/
theorem ker_piIntegersResidue_le {M : Ideal (piIntegers K S)} (hM : M.IsMaximal) :
    RingHom.ker (piIntegersResidue K S) ≤ M := by
  intro x hx
  by_contra hxM
  -- `1 = y x + i` with `i ∈ M`, and `i` reduces to `1`, so it is a unit
  obtain ⟨y, i, hi, hyi⟩ := hM.exists_inv hxM
  have hunit : IsUnit i := isUnit_of_isUnit_piIntegersResidue <| by
    rw [show i = 1 - y * x by rw [← hyi]; ring, map_sub, map_one, map_mul,
      RingHom.mem_ker.1 hx, mul_zero, sub_zero]
    exact isUnit_one
  exact hM.ne_top (Ideal.eq_top_of_isUnit_mem _ hi hunit)

/-- **For a finite set `S`, `∏_{v ∈ S} 𝒪_v` has finitely many maximal ideals**: the reduction
`∏_{v ∈ S} 𝒪_v → ∏_{v ∈ S} k_v` maps them injectively to the maximal ideals of a finite product
of fields. -/
instance finite_maximalSpectrum_piIntegers [Finite S] :
    Finite (MaximalSpectrum (piIntegers K S)) := by
  let f := piIntegersResidue K S
  have hmax (M : MaximalSpectrum (piIntegers K S)) : (M.asIdeal.map f).IsMaximal :=
    (Ideal.map_eq_top_or_isMaximal_of_surjective f piIntegersResidue_surjective
      M.isMaximal).resolve_left fun htop ↦ M.isMaximal.ne_top <| by
        rw [← sup_eq_left.2 (ker_piIntegersResidue_le M.isMaximal),
          ← Ideal.comap_map_of_surjective' f piIntegersResidue_surjective, htop, Ideal.comap_top]
  refine Finite.of_injective (fun M ↦ (⟨M.asIdeal.map f, hmax M⟩ : MaximalSpectrum _))
    fun M N h ↦ ?_
  have h' := congrArg (fun P : MaximalSpectrum _ ↦ P.asIdeal.comap f) h
  simp only [Ideal.comap_map_of_surjective' f piIntegersResidue_surjective] at h'
  rw [sup_eq_left.2 (ker_piIntegersResidue_le M.isMaximal),
    sup_eq_left.2 (ker_piIntegersResidue_le N.isMaximal)] at h'
  exact MaximalSpectrum.ext h'

end IsDedekindDomain.FiniteAdeleRing
