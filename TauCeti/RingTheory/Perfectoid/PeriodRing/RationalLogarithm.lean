/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Complex.GaloisAction
public import TauCeti.RingTheory.Perfectoid.Cyclotomic.Period.PadicComplex
public import TauCeti.RingTheory.Perfectoid.PeriodRing.BCrisPlus
public import TauCeti.RingTheory.Perfectoid.PeriodRing.BMaxPlus
public import TauCeti.RingTheory.Perfectoid.PeriodRing.Cyclotomic
import TauCeti.Algebra.Ring.Action.End
import TauCeti.RingTheory.Perfectoid.PeriodRing.MaximalLogarithm
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# The rational Tate logarithm and the cyclotomic period lines

Let `R` be a `p`-adically complete ring in which `p` is not a unit. The logarithm
`ℚ_p(1) → B⁺_cris(R)` is natural in `R`, Frobenius multiplies its values by `p`, and a group acting
on a domain `R` acts on them by the cyclotomic character. The period line, which is the image of the
logarithm, is therefore stable under these maps.

Let `R` be a domain such that the kernel of Fontaine's map `θ : W(R♭) → R` is principal. Then the
logarithm is injective, even after composition with `B⁺_cris → B⁺_max`. If `R` has a primitive
compatible system `ε` of `p`-power roots of unity, the period lines of `B⁺_cris` and `B⁺_max` are
one-dimensional, with basis `t = log [ε]`. Another system `η` changes `t` by a unit of `ℤ_p`, so the
line does not depend on `ε`. The nonzero elements of the line of `B⁺_max` are nonzerodivisors, and
`B_max` is also the localization of `B⁺_max` away from `μ = [ε] - 1`.

## Main results

* `BCrisPlus.map_rationalTateLogarithm`, `BCrisPlus.frobenius_rationalTateLogarithm`,
  `BCrisPlus.smul_rationalTateLogarithm`: naturality, Frobenius, and the action of a monoid.
* `BCrisPlus.smul_eq_of_mem_periodLine`: a group acting on a domain acts on the period line by the
  cyclotomic character.
* `rationalTateLogarithm_injective`, `ACris.tateLogarithm_injective`: injectivity.
* `BCrisPlus.periodLine_eq_span`, `BMaxPlus.periodLine_eq_span`: the period lines are spanned by
  `log [ε]`.
* `BCrisPlus.finrank_periodLine`, `BMaxPlus.finrank_periodLine`: they have dimension one.
* `ACris.exists_units_smul_tateLogarithm_eq`: the change of `ε`.
* `BMaxPlus.nonzeroClosure_periodLine_le_nonZeroDivisors`: nonzero periods are nonzerodivisors of
  `B⁺_max`.
* `BMax.isLocalization_away_mu`: `B_max = B⁺_max[1/μ]`.

## References

* J.-M. Fontaine, *Le corps des périodes p-adiques*, Astérisque **223** (1994), §2.3.
* P. Colmez, *Théorie d'Iwasawa des représentations de de Rham d'un corps local*, Ann. of Math.
  **148** (1998), §III.2.
-/

public section

open _root_.WittVector TauCeti.PreTilt

open scoped TauCeti.Perfectoid.ACris TensorProduct

namespace TauCeti

namespace Perfectoid.Canonical

variable (p : ℕ) [Fact p.Prime] {R S : Type*} [CommRing R] [CommRing S]
  [Fact ¬IsUnit (p : R)] [IsAdicComplete (Ideal.span {(p : R)}) R]
  [Fact ¬IsUnit (p : S)] [IsAdicComplete (Ideal.span {(p : S)}) S]

local notation "T" => TateModule p (Additive Rˣ)

namespace BCrisPlus

/-- The rational Tate logarithm is natural for maps of untilts. -/
@[simp]
theorem map_rationalTateLogarithm (f : R →+* S) (x : ℚ_[p] ⊗[ℤ_[p]] T) :
    map p f (rationalTateLogarithm p R x) =
      rationalTateLogarithm p S
        ((TateModule.mapLinearMap (Units.map f.toMonoidHom).toAdditive).baseChange ℚ_[p] x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a x => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The Frobenius of `B⁺_cris` multiplies the values of the rational Tate logarithm by `p`. -/
@[simp]
theorem frobenius_rationalTateLogarithm (x : ℚ_[p] ⊗[ℤ_[p]] T) :
    frobenius p R (rationalTateLogarithm p R x) = p * rationalTateLogarithm p R x := by
  induction x using TensorProduct.inductionOn with
  | tmul a x => simp
  | add x y hx hy => simp only [map_add, hx, hy, mul_add]

/-- The action on the rational Tate logarithm is induced by the action on Tate systems. -/
theorem smul_rationalTateLogarithm {G : Type*} [Monoid G] [MulSemiringAction G R] (g : G)
    (x : ℚ_[p] ⊗[ℤ_[p]] T) :
    g • rationalTateLogarithm p R x =
      rationalTateLogarithm p R ((TateModule.mapLinearMap
        (Units.map (MulSemiringAction.toRingHom G R g).toMonoidHom).toAdditive).baseChange
          ℚ_[p] x) := by
  rw [smul_def, map_rationalTateLogarithm]

/-- A group acting on a domain acts on the values of the rational Tate logarithm by the cyclotomic
character. -/
theorem smul_rationalTateLogarithm_eq_cyclotomicCharacter_smul [IsDomain R] {G : Type*} [Group G]
    [MulSemiringAction G R] (g : G) (x : ℚ_[p] ⊗[ℤ_[p]] T) :
    g • rationalTateLogarithm p R x =
      (cyclotomicCharacter R p (MulSemiringAction.toRingEquiv G R g)).val •
        rationalTateLogarithm p R x := by
  rw [smul_rationalTateLogarithm, MulSemiringAction.toRingHom_eq_toRingEquiv,
    RingHom.toMonoidHom_eq_coe, RingEquiv.tateModuleMapLinearMap_eq_smul,
    LinearMap.baseChange_smul, LinearMap.baseChange_id, LinearMap.smul_apply, LinearMap.id_apply,
    LinearMap.map_smul_of_tower]

/-- The logarithm of an element of the Tate module belongs to the period line. -/
theorem algebraMap_tateLogarithm_mem_periodLine (x : T) :
    algebraMap (ACris p R) (BCrisPlus p R) (ACris.tateLogarithm p R x) ∈ periodLine p R := by
  rw [periodLine_def]
  exact ⟨1 ⊗ₜ x, by rw [rationalTateLogarithm_tmul, one_smul]⟩

variable {p}

/-- The map induced by a ring homomorphism sends the period line to the period line. -/
theorem map_mem_periodLine (f : R →+* S) {x : BCrisPlus p R} (hx : x ∈ periodLine p R) :
    map p f x ∈ periodLine p S := by
  rw [periodLine_def] at hx ⊢
  obtain ⟨y, rfl⟩ := hx
  exact ⟨_, (map_rationalTateLogarithm p f y).symm⟩

/-- The Frobenius of `B⁺_cris` is multiplication by `p` on the period line. -/
theorem frobenius_eq_of_mem_periodLine {x : BCrisPlus p R} (hx : x ∈ periodLine p R) :
    frobenius p R x = p * x := by
  rw [periodLine_def] at hx
  obtain ⟨y, rfl⟩ := hx
  exact frobenius_rationalTateLogarithm p y

/-- A group acting on a domain acts on the period line by the cyclotomic character. -/
theorem smul_eq_of_mem_periodLine [IsDomain R] {G : Type*} [Group G] [MulSemiringAction G R] (g : G)
    {x : BCrisPlus p R} (hx : x ∈ periodLine p R) :
    g • x = (cyclotomicCharacter R p (MulSemiringAction.toRingEquiv G R g)).val • x := by
  rw [periodLine_def] at hx
  obtain ⟨y, rfl⟩ := hx
  exact smul_rationalTateLogarithm_eq_cyclotomicCharacter_smul p g y

/-- An isomorphism of untilts sends nonzero elements of the period line to nonzero elements of the
period line. -/
theorem mapsTo_map_periodLine (e : R ≃+* S) :
    Set.MapsTo (map p (e : R →+* S)) {x | x ∈ periodLine p R ∧ x ≠ 0}
      {y | y ∈ periodLine p S ∧ y ≠ 0} := by
  refine fun x hx ↦ ⟨map_mem_periodLine _ hx.1, fun h ↦ hx.2 ?_⟩
  have he := congrArg (map p (e.symm : S →+* R)) h
  rwa [← AlgHom.comp_apply, ← map_comp, RingEquiv.symm_comp, map_id, AlgHom.id_apply,
    map_zero] at he

/-- An element of a group acting on `R` sends nonzero elements of the period line to nonzero
elements of the period line. -/
theorem mapsTo_smul_periodLine {G : Type*} [Group G] [MulSemiringAction G R] (g : G) :
    Set.MapsTo (g • ·) {x | x ∈ periodLine p R ∧ x ≠ 0} {x | x ∈ periodLine p R ∧ x ≠ 0} :=
  mapsTo_map_periodLine (MulSemiringAction.toRingEquiv G R g)

/-- The Frobenius of `B⁺_cris` sends nonzero elements of the period line to nonzero elements of the
period line. -/
theorem mapsTo_frobenius_periodLine :
    Set.MapsTo (frobenius p R) {x | x ∈ periodLine p R ∧ x ≠ 0}
      {x | x ∈ periodLine p R ∧ x ≠ 0} := by
  intro x hx
  have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have h : frobenius p R x = (p : ℚ_[p]) • x := by
    rw [frobenius_eq_of_mem_periodLine hx.1, Algebra.smul_def, map_natCast]
  rw [Set.mem_ofPred_eq, h]
  exact ⟨Submodule.smul_mem _ _ hx.1, smul_ne_zero hp hx.2⟩

end BCrisPlus

section PrimitiveRootSystem

variable [IsDomain R] {ε : PreTilt R p} (hε : PreTilt.IsPrimitiveRootSystem ε)

/-- The integral periods `log [ε]` and `log [η]` of two primitive root systems differ by a unit of
`ℤ_p`. -/
theorem ACris.exists_units_smul_tateLogarithm_eq {η : PreTilt R p}
    (hη : PreTilt.IsPrimitiveRootSystem η) :
    ∃ u : ℤ_[p]ˣ, (u : ℤ_[p]) • tateLogarithm p R (tateModuleEquiv R p hε.toTateSubgroup) =
      tateLogarithm p R (tateModuleEquiv R p hη.toTateSubgroup) := by
  obtain ⟨u, hu⟩ := hε.exists_units_smul_eq hη
  exact ⟨u, by rw [← hu, map_smul]⟩

/-- Every element of `ℚ_p(1)` is a multiple of a given primitive root system. -/
private theorem exists_eq_tmul (x : ℚ_[p] ⊗[ℤ_[p]] T) :
    ∃ a : ℚ_[p], x = a ⊗ₜ tateModuleEquiv R p hε.toTateSubgroup := by
  refine ⟨(hε.tateBasis.baseChange ℚ_[p]).repr x (), ?_⟩
  conv_lhs => rw [← (hε.tateBasis.baseChange ℚ_[p]).sum_repr x, Fintype.sum_unique]
  rw [Module.Basis.baseChange_apply, hε.tateBasis_apply, TensorProduct.smul_tmul', smul_eq_mul,
    mul_one]

/-- The period line of `B⁺_cris` is spanned by `t = log [ε]`, for any primitive root system `ε`. -/
theorem BCrisPlus.periodLine_eq_span :
    periodLine p R = Submodule.span ℚ_[p] {(algebraMap (ACris p R) (BCrisPlus p R)
      (ACris.tateLogarithm p R (tateModuleEquiv R p hε.toTateSubgroup)))} := by
  apply le_antisymm
  · rw [periodLine_def]
    rintro _ ⟨x, rfl⟩
    obtain ⟨a, rfl⟩ := exists_eq_tmul p hε x
    rw [rationalTateLogarithm_tmul]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · rw [Submodule.span_singleton_le_iff_mem]
    exact algebraMap_tateLogarithm_mem_periodLine p _

/-- The period line of `B⁺_max` is spanned by `t = log [ε]`, for any primitive root system `ε`. -/
theorem BMaxPlus.periodLine_eq_span :
    periodLine p R = Submodule.span ℚ_[p] {toBMaxPlus p R (algebraMap (ACris p R) (BCrisPlus p R)
      (ACris.tateLogarithm p R (tateModuleEquiv R p hε.toTateSubgroup)))} := by
  rw [periodLine_def, BCrisPlus.periodLine_eq_span p hε, Submodule.map_span, Set.image_singleton,
    AlgHom.toLinearMap_apply]

end PrimitiveRootSystem

section Principal

variable [IsDomain R] (h : (RingHom.ker (fontaineTheta R p)).IsPrincipal)

include h

/-- For a domain `R` such that the kernel of Fontaine's map is principal, the composite
`ℚ_p(1) → B⁺_cris → B⁺_max` is injective. -/
theorem toBMaxPlus_comp_rationalTateLogarithm_injective :
    Function.Injective ((toBMaxPlus p R).toLinearMap ∘ₗ rationalTateLogarithm p R) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_cases he : ∃ ε : PreTilt R p, PreTilt.IsPrimitiveRootSystem ε
  · obtain ⟨ε, hε⟩ := he
    obtain ⟨a, rfl⟩ := exists_eq_tmul p hε x
    rw [LinearMap.comp_apply, rationalTateLogarithm_tmul, map_smul, AlgHom.toLinearMap_apply] at hx
    rw [(smul_eq_zero.mp hx).resolve_right (toBMaxPlus_tateLogarithm_ne_zero p hε h),
      TensorProduct.zero_tmul]
  · have := subsingleton_tateModule_of_not_exists_isPrimitiveRootSystem he
    exact Subsingleton.elim _ _

/-- For a domain `R` such that the kernel of Fontaine's map is principal, the rational Tate
logarithm embeds `ℚ_p(1)` in `B⁺_cris`. -/
theorem rationalTateLogarithm_injective : Function.Injective (rationalTateLogarithm p R) :=
  .of_comp (toBMaxPlus_comp_rationalTateLogarithm_injective p h)

/-- For a domain `R` such that the kernel of Fontaine's map is principal, the integral Tate
logarithm embeds `ℤ_p(1)` in `A_cris`. -/
theorem ACris.tateLogarithm_injective : Function.Injective (tateLogarithm p R) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_cases he : ∃ ε : PreTilt R p, PreTilt.IsPrimitiveRootSystem ε
  · obtain ⟨ε, hε⟩ := he
    obtain ⟨c, rfl⟩ := (padicIntEquivTateModule hε).surjective x
    rw [padicIntEquivTateModule_apply, map_smul] at hx
    have h0 : (c : ℚ_[p]) • toBMaxPlus p R (algebraMap (ACris p R) (BCrisPlus p R)
        (ACris.tateLogarithm p R (tateModuleEquiv R p hε.toTateSubgroup))) = 0 := by
      rw [← map_smul, ← PadicInt.algebraMap_apply, algebraMap_smul, ← algebraMap.coe_smul, hx,
        algebraMap.coe_zero, map_zero]
    have hc := (smul_eq_zero.mp h0).resolve_right (toBMaxPlus_tateLogarithm_ne_zero p hε h)
    rw [PadicInt.coe_eq_zero.mp hc, map_zero]
  · have := subsingleton_tateModule_of_not_exists_isPrimitiveRootSystem he
    exact Subsingleton.elim _ _

/-- The map `B⁺_cris → B⁺_max` sends nonzero elements of the period line to nonzero elements of the
period line. -/
theorem mapsTo_toBMaxPlus_periodLine :
    Set.MapsTo (toBMaxPlus p R) {x | x ∈ BCrisPlus.periodLine p R ∧ x ≠ 0}
      {y | y ∈ BMaxPlus.periodLine p R ∧ y ≠ 0} := by
  rintro x ⟨hx, h0⟩
  refine ⟨BMaxPlus.periodLine_def p R ▸ Submodule.mem_map_of_mem hx, fun hxy ↦ h0 ?_⟩
  rw [BCrisPlus.periodLine_def] at hx
  obtain ⟨y, rfl⟩ := hx
  rw [toBMaxPlus_comp_rationalTateLogarithm_injective p h
    (a₁ := y) (a₂ := 0) (by simpa using hxy), map_zero]

/-- The nonzero elements of the period line of `B⁺_max` are nonzerodivisors, for a domain `R` such
that the kernel of Fontaine's map is principal. -/
theorem BMaxPlus.nonzeroClosure_periodLine_le_nonZeroDivisors :
    (periodLine p R).nonzeroClosure ≤ nonZeroDivisors (BMaxPlus p R) := by
  by_cases he : ∃ ε : PreTilt R p, PreTilt.IsPrimitiveRootSystem ε
  · obtain ⟨ε, hε⟩ := he
    rw [Submodule.nonzeroClosure_le, periodLine_eq_span p hε]
    intro x hx h0
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
    have ha : a ≠ 0 := by
      rintro rfl
      exact h0 (zero_smul _ _)
    rw [Algebra.smul_def]
    exact mul_mem ((IsUnit.mk0 a ha).map (algebraMap ℚ_[p] (BMaxPlus p R))).mem_nonZeroDivisors
      (toBMaxPlus_tateLogarithm_mem_nonZeroDivisors p hε h)
  · have := subsingleton_tateModule_of_not_exists_isPrimitiveRootSystem he
    have hbot : periodLine p R = ⊥ := by
      rw [periodLine_def, BCrisPlus.periodLine_def,
        Subsingleton.elim (rationalTateLogarithm p R) 0, LinearMap.range_zero, Submodule.map_bot]
    rw [hbot, Submodule.nonzeroClosure_bot]
    exact bot_le

variable {ε : PreTilt R p} (hε : PreTilt.IsPrimitiveRootSystem ε)

/-- The period `t = log [ε]` of a primitive root system is not zero in `B⁺_cris`. -/
theorem algebraMap_tateLogarithm_ne_zero :
    algebraMap (ACris p R) (BCrisPlus p R)
      (ACris.tateLogarithm p R (tateModuleEquiv R p hε.toTateSubgroup)) ≠ 0 := fun h0 ↦
  toBMaxPlus_tateLogarithm_ne_zero p hε h (by rw [h0, map_zero])

include hε

/-- The period line of `B⁺_cris` has dimension one if `R` has a primitive root system. -/
theorem BCrisPlus.finrank_periodLine : Module.finrank ℚ_[p] (periodLine p R) = 1 := by
  rw [periodLine_eq_span p hε]
  exact finrank_span_singleton (algebraMap_tateLogarithm_ne_zero p h hε)

/-- The period line of `B⁺_max` has dimension one if `R` has a primitive root system. -/
theorem BMaxPlus.finrank_periodLine : Module.finrank ℚ_[p] (periodLine p R) = 1 := by
  rw [periodLine_eq_span p hε]
  exact finrank_span_singleton (toBMaxPlus_tateLogarithm_ne_zero p hε h)

/-- The ring `B_max` is the localization of `B⁺_max` away from `μ = [ε] - 1`, for any primitive root
system `ε`. -/
theorem BMax.isLocalization_away_mu :
    IsLocalization.Away (algebraMap (WittVector p (PreTilt R p)) (BMaxPlus p R) (mu p ε))
      (BMax p R) := by
  have ht : toBMaxPlus p R (algebraMap (ACris p R) (BCrisPlus p R)
      (ACris.tateLogarithm p R (tateModuleEquiv R p hε.toTateSubgroup))) ∈
        BMaxPlus.periodLine p R := by
    rw [BMaxPlus.periodLine_eq_span p hε]
    exact Submodule.mem_span_singleton_self _
  have := (IsLocalization.nonzeroClosure_iff_away (BMaxPlus.finrank_periodLine p h hε) ht
    (toBMaxPlus_tateLogarithm_ne_zero p hε h) (BMax p R)).mp inferInstance
  exact .of_associated (associated_toBMaxPlus_tateLogarithm_mu p hε)

end Principal

/-- The Frobenius of `B⁺_max` is multiplication by `p` on the period line. -/
theorem BMaxPlus.frobenius_eq_of_mem_periodLine {x : BMaxPlus p R} (hx : x ∈ periodLine p R) :
    BMaxPlus.frobenius p R x = p * x := by
  rw [periodLine_def, BCrisPlus.periodLine_def] at hx
  obtain ⟨_, ⟨y, rfl⟩, rfl⟩ := hx
  rw [AlgHom.toLinearMap_apply]
  induction y using TensorProduct.inductionOn with
  | tmul a y =>
    rw [rationalTateLogarithm_tmul, map_smul, map_smul, toBMaxPlus_algebraMap, frobenius_algebraMap,
      frobenius_toAMax_tateLogarithm, map_mul, map_natCast, mul_smul_comm]
  | add y z hy hz => simp only [map_add, hy, hz, mul_add]

end Perfectoid.Canonical

namespace PadicComplexInt

open Perfectoid.Canonical

variable (p : ℕ) [Fact p.Prime] {K : Type*} [Field K] [Algebra ℚ_[p] K]
  [Algebra K (PadicAlgCl p)] [IsScalarTower ℚ_[p] K (PadicAlgCl p)]

/-- For the integers of `ℂ_p`, the Galois group acts on the values of the integral Tate logarithm by
the cyclotomic character of the algebraic closure of `ℚ_p`. -/
theorem smul_tateLogarithm (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p)
    (x : TateModule p (Additive 𝓞_ℂ_[p]ˣ)) :
    σ • ACris.tateLogarithm p 𝓞_ℂ_[p] x =
      (cyclotomicCharacter (PadicAlgCl p) p σ.toRingEquiv).val •
        ACris.tateLogarithm p 𝓞_ℂ_[p] x := by
  rw [ACris.smul_tateLogarithm_eq_cyclotomicCharacter_smul,
    PadicComplex.cyclotomicCharacter_integer]

/-- For the integers of `ℂ_p`, the Galois group acts on the period line of `B⁺_cris` by the
cyclotomic character of the algebraic closure of `ℚ_p`. -/
theorem smul_eq_of_mem_periodLine (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) {x : BCrisPlus p 𝓞_ℂ_[p]}
    (hx : x ∈ BCrisPlus.periodLine p 𝓞_ℂ_[p]) :
    σ • x = (cyclotomicCharacter (PadicAlgCl p) p σ.toRingEquiv).val • x := by
  rw [BCrisPlus.smul_eq_of_mem_periodLine σ hx, PadicComplex.cyclotomicCharacter_integer]

end PadicComplexInt

end TauCeti
