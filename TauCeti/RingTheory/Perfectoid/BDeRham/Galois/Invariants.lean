/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.BDeRham.AlgebraicClosure
public import TauCeti.RingTheory.Perfectoid.BDeRham.Galois.Basic
import TauCeti.FieldTheory.Galois.Restriction
public import TauCeti.RingTheory.Perfectoid.BDeRham.PadicComplex
public import TauCeti.NumberTheory.Padics.UnitsDecomposition.UnitLog
public import TauCeti.RepresentationTheory.PeriodRing.Regular
import TauCeti.NumberTheory.Padics.Complex.DeRhamInvariants
import TauCeti.NumberTheory.Padics.Complex.LogCyclotomic.Basic

/-!
# Galois invariants of `B_dR`

For a finite extension `K` of `ℚ_p`, the invariants of `Gal(PadicAlgCl p / K)` on
`B_dR = BDeRham 𝓞_ℂ_[p] p` are the image of `K` under the embedding
`PadicAlgCl.toBDeRhamPlus : PadicAlgCl p → B_dR⁺`. The proof applies Tate's theorem on the
invariants of the twists of `ℂ_p`, in the form
`TauCeti.PadicComplex.exists_sub_algebraMap_mem_of_smul_sub_mem`, to the discrete valuation ring
`B_dR⁺`, whose uniformizer `t = log [ε]` is multiplied by the cyclotomic character.

## Main results

* `TauCeti.PadicComplexInt.smul_bDeRhamLogarithm`: `σ t = χ(σ) t`.
* `TauCeti.PadicComplexInt.exists_sub_toBDeRhamPlus_mem_of_forall_smul_sub_mem`: an element of
  `B_dR` that is invariant modulo a `B_dR⁺`-submodule `S` is congruent to an element of `K`
  modulo `S`.
* `TauCeti.PadicComplexInt.not_forall_smul_bDeRham_sub_eq_padicUnitLog`: `log χ` is not a
  coboundary in `B_dR`.
* `TauCeti.PadicComplexInt.forall_smul_bDeRham_eq_iff`: `B_dR ^ Gal(PadicAlgCl p / K) = K`.
* `TauCeti.PadicComplexInt.isRegularPeriodRing_bDeRham`: `B_dR` is a regular period ring for
  `Gal(PadicAlgCl p / K)`, with field of invariants `K`.
* `TauCeti.PadicComplexInt.exists_eq_toBDeRhamPlus_mul_of_eventually_mul_smul_eq`: if `a / b` is
  fixed by all `σ` near `1`, then it lies in a finite extension of `ℚ_p`.

## Provenance

Adapted from `New.Period.BdR.exists_eq_of_forall_smul_eq` in `src/Lib/PadicHodge/TateSen.lean`
of https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC), descending from https://github.com/lsernau/grh-lean.

## References

* J.-M. Fontaine, *Le corps des périodes p-adiques*, Astérisque 223 (1994), §1.5.
-/

public section

open Filter
open scoped Topology

namespace TauCeti.PadicComplexInt

variable {p : ℕ} [Fact p.Prime]

local notation "O" => 𝓞_ℂ_[p]

variable {K : Type*} [Field K] [Algebra ℚ_[p] K] [Algebra K (PadicAlgCl p)]
  [IsScalarTower ℚ_[p] K (PadicAlgCl p)]

/-- `σ ∈ Gal(PadicAlgCl p / K)` multiplies the period `t = log [ε]` of `B_dR⁺` by the cyclotomic
character `χ(σ)`. -/
theorem smul_bDeRhamLogarithm {ε : PreTilt O p} (hε : ε.untilt = 1)
    (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) :
    σ • PreTilt.bDeRhamLogarithm ε hε =
      PadicAlgCl.toBDeRhamPlus p (algebraMap ℚ_[p] (PadicAlgCl p)
        ((cyclotomicCharacter (PadicAlgCl p) p σ.toRingEquiv : ℤ_[p]) : ℚ_[p])) *
        PreTilt.bDeRhamLogarithm ε hε := by
  rw [smul_bDeRhamPlus_eq, ← bDeRhamPlusGaloisAction_apply,
    bDeRhamPlusGaloisAction_bDeRhamLogarithm, PadicAlgCl.toBDeRhamPlus_padicInt]

/-- **Galois invariants of `B_dR` modulo a `B_dR⁺`-submodule.** Let `K / ℚ_p` be finite and let `S`
be a `B_dR⁺`-submodule of `B_dR`. If `σ x - x ∈ S` for every `σ ∈ Gal(PadicAlgCl p / K)`, then
`x` is congruent modulo `S` to an element of `K`. -/
theorem exists_sub_toBDeRhamPlus_mem_of_forall_smul_sub_mem [FiniteDimensional ℚ_[p] K]
    (S : Submodule (BDeRhamPlus O p) (BDeRham O p)) {x : BDeRham O p}
    (hx : ∀ σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p, σ • x - x ∈ S) :
    ∃ a : K, x - algebraMap (BDeRhamPlus O p) (BDeRham O p)
      (PadicAlgCl.toBDeRhamPlus p (algebraMap K (PadicAlgCl p) a)) ∈ S := by
  have : IsGalois K (PadicAlgCl p) := .tower_top_of_isGalois ℚ_[p] K (PadicAlgCl p)
  let j : (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) :=
    AlgEquiv.restrictScalarsHom ℚ_[p]
  obtain ⟨ε, hε⟩ := PreTilt.exists_isPrimitiveRootSystem (A := O) (p := p)
  let : Field (BDeRham O p) := (bDeRham_isField p ℂ_[p] O).toField
  have : IsFractionRing (BDeRhamPlus O p) (BDeRham O p) := bDeRham_isFractionRing p ℂ_[p] O
  obtain ⟨a, ha, h⟩ := PadicComplex.exists_sub_algebraMap_mem_of_smul_sub_mem j
    (AlgEquiv.range_restrictScalarsHom_mem_nhds_one ℚ_[p] K (PadicAlgCl p))
    (fun g r ↦ BDeRham.smul_algebraMap_eq_algebraMap_smul p g r)
    (bDeRhamPlusResidue O p ℂ_[p])
    (fun g r ↦ (PadicComplexInt.bDeRhamPlusResidue_smul g r).trans
      (UniformSpace.Completion.algEquiv_restrictScalars_smul g _).symm)
    (PadicAlgCl.toBDeRhamPlus p) (PadicAlgCl.bDeRhamPlusResidue_toBDeRhamPlus p)
    (fun g a ↦ PadicAlgCl.smul_toBDeRhamPlus g a) (irreducible_bDeRhamLogarithm hε)
    (fun g ↦ smul_bDeRhamLogarithm hε.untilt_eq_one g) S hx
  obtain ⟨b, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) a).mpr fun σ ↦
    (IntermediateField.mem_fixedField_iff _ _).mp ha (j σ) ⟨σ, rfl⟩
  exact ⟨b, h⟩

/-- **The Galois invariants of `B_dR`**: for `K / ℚ_p` finite, an element of `B_dR` is fixed by
`Gal(PadicAlgCl p / K)` if and only if it lies in `K`. -/
theorem forall_smul_bDeRham_eq_iff [FiniteDimensional ℚ_[p] K] {x : BDeRham O p} :
    (∀ σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p, σ • x = x) ↔
      ∃ a : K, x = algebraMap (BDeRhamPlus O p) (BDeRham O p)
        (PadicAlgCl.toBDeRhamPlus p (algebraMap K (PadicAlgCl p) a)) := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · obtain ⟨a, ha⟩ := exists_sub_toBDeRhamPlus_mem_of_forall_smul_sub_mem ⊥ fun σ ↦
      (Submodule.mem_bot _).mpr (sub_eq_zero.mpr (hx σ))
    exact ⟨a, sub_eq_zero.mp ((Submodule.mem_bot _).mp ha)⟩
  · rintro ⟨a, rfl⟩ σ
    rw [BDeRham.smul_algebraMap_eq_algebraMap_smul, PadicAlgCl.smul_toBDeRhamPlus,
      AlgEquiv.commutes]

/-- **`B_dR` is a regular period ring** for `Gal(PadicAlgCl p / K)`, with field of invariants `K`,
for `K / ℚ_p` finite. Here `K` acts on `B_dR` through its embedding in `B_dR⁺`. -/
theorem isRegularPeriodRing_bDeRham [FiniteDimensional ℚ_[p] K] [Algebra K (BDeRham O p)]
    (hK : ∀ a : K, algebraMap K (BDeRham O p) a = algebraMap (BDeRhamPlus O p) (BDeRham O p)
      (PadicAlgCl.toBDeRhamPlus p (algebraMap K (PadicAlgCl p) a))) :
    IsRegularPeriodRing ℚ_[p] K (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) (BDeRham O p) := by
  let : Field (BDeRham O p) := (bDeRham_isField p ℂ_[p] O).toField
  exact IsRegularPeriodRing.of_field fun x hx ↦ by
    obtain ⟨a, rfl⟩ := forall_smul_bDeRham_eq_iff.mp hx
    exact ⟨a, hK a⟩

/-- **`log χ` is not a coboundary in `B_dR`**: for `K / ℚ_p` finite, no `x ∈ B_dR` satisfies
`σ(x) - x = log χ(σ)` for every `σ ∈ Gal(PadicAlgCl p / K)`, where `χ` is the cyclotomic
character. -/
theorem not_forall_smul_bDeRham_sub_eq_padicUnitLog [FiniteDimensional ℚ_[p] K] (x : BDeRham O p) :
    ¬∀ σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p, σ • x - x = algebraMap ℚ_[p] (BDeRham O p)
      (padicUnitLog p (cyclotomicCharacter (PadicAlgCl p) p σ.toRingEquiv)) := by
  intro h
  -- As `log χ` takes values in `B_dR⁺`, the element `x` lies in `B_dR⁺ + K = B_dR⁺`.
  obtain ⟨a, y, hy⟩ := exists_sub_toBDeRhamPlus_mem_of_forall_smul_sub_mem
    (LinearMap.range (Algebra.linearMap (BDeRhamPlus O p) (BDeRham O p))) (x := x) fun σ ↦
      ⟨algebraMap ℚ_[p] _ (padicUnitLog p (cyclotomicCharacter (PadicAlgCl p) p σ.toRingEquiv)), by
        rw [h σ, Algebra.linearMap_apply,
          IsScalarTower.algebraMap_apply ℚ_[p] (BDeRhamPlus O p) (BDeRham O p)]⟩
  rw [Algebra.linearMap_apply, eq_sub_iff_add_eq, ← map_add] at hy
  obtain ⟨z, rfl⟩ : ∃ z, algebraMap (BDeRhamPlus O p) (BDeRham O p) z = x := ⟨_, hy⟩
  -- Its image `θ(z)` in `ℂ_p` then exhibits `log χ` as a coboundary near `1`.
  refine PadicComplex.not_eventually_smul_sub_eq_padicUnitLog (bDeRhamPlusResidue O p ℂ_[p] z) <|
    eventually_of_mem (AlgEquiv.range_restrictScalarsHom_mem_nhds_one ℚ_[p] K (PadicAlgCl p)) ?_
  rintro _ ⟨σ, rfl⟩
  have hz : σ • z - z = algebraMap ℚ_[p] (BDeRhamPlus O p)
      (padicUnitLog p (cyclotomicCharacter (PadicAlgCl p) p σ.toRingEquiv)) := by
    have := bDeRham_isFractionRing p ℂ_[p] O
    refine IsFractionRing.injective (BDeRhamPlus O p) (BDeRham O p) ?_
    rw [map_sub, ← BDeRham.smul_algebraMap_eq_algebraMap_smul, h σ,
      IsScalarTower.algebraMap_apply ℚ_[p] (BDeRhamPlus O p) (BDeRham O p)]
  have hθ := congrArg (bDeRhamPlusResidue O p ℂ_[p]) hz
  rw [map_sub, bDeRhamPlusResidue_smul] at hθ
  rw [← PadicAlgCl.toBDeRhamPlus_padic, PadicAlgCl.bDeRhamPlusResidue_toBDeRhamPlus,
    PadicComplex.coe_eq, ← IsScalarTower.algebraMap_apply] at hθ
  rw [AlgEquiv.restrictScalarsHom_apply, AlgEquiv.toRingEquiv_restrictScalars,
    UniformSpace.Completion.algEquiv_restrictScalars_smul]
  exact hθ

/-- If `b ≠ 0` and `b * σ a = σ b * a` in `B_dR` for all `σ` near `1` in `Gal(PadicAlgCl p / ℚ_p)`,
then `a = α b` for some `α` in a finite extension of `ℚ_p`. -/
theorem exists_eq_toBDeRhamPlus_mul_of_eventually_mul_smul_eq {a b : BDeRham O p} (hb : b ≠ 0)
    (h : ∀ᶠ σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p in 𝓝 1, b * σ • a = σ • b * a) :
    ∃ E : IntermediateField ℚ_[p] (PadicAlgCl p), FiniteDimensional ℚ_[p] E ∧
      ∃ α ∈ E, a = algebraMap (BDeRhamPlus O p) (BDeRham O p) (PadicAlgCl.toBDeRhamPlus p α) *
        b := by
  obtain ⟨ε, hε⟩ := PreTilt.exists_isPrimitiveRootSystem (A := O) (p := p)
  let : Field (BDeRham O p) := (bDeRham_isField p ℂ_[p] O).toField
  have : IsFractionRing (BDeRhamPlus O p) (BDeRham O p) := bDeRham_isFractionRing p ℂ_[p] O
  exact PadicComplex.exists_finiteDimensional_eq_algebraMap_mul_of_eventually_mul_smul_eq
    (fun g r ↦ BDeRham.smul_algebraMap_eq_algebraMap_smul p g r) (bDeRhamPlusResidue O p ℂ_[p])
    PadicComplexInt.bDeRhamPlusResidue_smul (PadicAlgCl.toBDeRhamPlus p)
    (PadicAlgCl.bDeRhamPlusResidue_toBDeRhamPlus p) PadicAlgCl.smul_toBDeRhamPlus
    (irreducible_bDeRhamLogarithm hε) (smul_bDeRhamLogarithm hε.untilt_eq_one) hb h

end TauCeti.PadicComplexInt
