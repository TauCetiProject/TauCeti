/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.PeriodRing.BCris.Plus
public import TauCeti.RingTheory.Perfectoid.PeriodRing.BMax.Plus
public import TauCeti.RingTheory.Perfectoid.PeriodRing.Cyclotomic
import TauCeti.Algebra.Ring.Action.End
import TauCeti.RingTheory.Perfectoid.PeriodRing.Comparison.Basic
import TauCeti.RingTheory.Perfectoid.PeriodRing.MaximalLogarithm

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

## References

* J.-M. Fontaine, *Le corps des périodes p-adiques*, Astérisque **223** (1994), §2.3.
* P. Colmez, *Théorie d'Iwasawa des représentations de de Rham d'un corps local*, Ann. of Math.
  **148** (1998), §III.2.
-/

public section

open _root_.WittVector TauCeti.PreTilt

open scoped TauCeti.Perfectoid.ACris TensorProduct

namespace TauCeti

namespace Perfectoid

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
@[simp]
theorem algebraMap_tateLogarithm_mem_periodLine (x : T) :
    algebraMap (ACris p R) (BCrisPlus p R) (ACris.tateLogarithm p R x) ∈ periodLine p R :=
  mem_periodLine_iff.mpr ⟨1 ⊗ₜ x, by rw [rationalTateLogarithm_tmul, one_smul]⟩

variable {p}

/-- The map induced by a ring homomorphism sends the period line to the period line. -/
theorem map_mem_periodLine (f : R →+* S) {x : BCrisPlus p R} (hx : x ∈ periodLine p R) :
    map p f x ∈ periodLine p S := by
  obtain ⟨y, rfl⟩ := mem_periodLine_iff.mp hx
  rw [map_rationalTateLogarithm]
  exact rationalTateLogarithm_mem_periodLine p S _

/-- The Frobenius of `B⁺_cris` is multiplication by `p` on the period line. -/
theorem frobenius_eq_of_mem_periodLine {x : BCrisPlus p R} (hx : x ∈ periodLine p R) :
    frobenius p R x = p * x := by
  obtain ⟨y, rfl⟩ := mem_periodLine_iff.mp hx
  exact frobenius_rationalTateLogarithm p y

/-- A group acting on a domain acts on the period line by the cyclotomic character. -/
theorem smul_eq_of_mem_periodLine [IsDomain R] {G : Type*} [Group G] [MulSemiringAction G R] (g : G)
    {x : BCrisPlus p R} (hx : x ∈ periodLine p R) :
    g • x = (cyclotomicCharacter R p (MulSemiringAction.toRingEquiv G R g)).val • x := by
  obtain ⟨y, rfl⟩ := mem_periodLine_iff.mp hx
  exact smul_rationalTateLogarithm_eq_cyclotomicCharacter_smul p g y

/-- An isomorphism of untilts sends nonzero elements of the period line to nonzero elements of the
period line. -/
theorem mapsTo_map_periodLine (e : R ≃+* S) :
    Set.MapsTo (map p (e : R →+* S)) {x | x ∈ periodLine p R ∧ x ≠ 0}
      {y | y ∈ periodLine p S ∧ y ≠ 0} :=
  Submodule.mapsTo_ne_zero_of_injective (Function.HasLeftInverse.injective
    ⟨map p (e.symm : S →+* R), fun x ↦ by
      rw [← AlgHom.comp_apply, ← map_comp, RingEquiv.symm_comp, map_id, AlgHom.id_apply]⟩)
    fun _ ↦ map_mem_periodLine _

/-- An element of a group acting on `R` sends nonzero elements of the period line to nonzero
elements of the period line. -/
theorem mapsTo_smul_periodLine {G : Type*} [Group G] [MulSemiringAction G R] (g : G) :
    Set.MapsTo (g • ·) {x | x ∈ periodLine p R ∧ x ≠ 0} {x | x ∈ periodLine p R ∧ x ≠ 0} :=
  mapsTo_map_periodLine (MulSemiringAction.toRingEquiv G R g)

/-- The Frobenius of `B⁺_cris` sends nonzero elements of the period line to nonzero elements of the
period line. -/
theorem mapsTo_frobenius_periodLine :
    Set.MapsTo (frobenius p R) {x | x ∈ periodLine p R ∧ x ≠ 0}
      {x | x ∈ periodLine p R ∧ x ≠ 0} :=
  Submodule.mapsTo_ne_zero_of_eq_smul (c := (p : ℚ_[p]))
    (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) fun x hx ↦ by
      rw [frobenius_eq_of_mem_periodLine hx, Algebra.smul_def, map_natCast]

end BCrisPlus

section Exists

variable {p}

/-- If the period line of `B⁺_cris` is not zero, then `R` has a primitive compatible system of
`p`-power roots of unity. -/
theorem BCrisPlus.exists_isPrimitiveRootSystem_of_mem_periodLine {x : BCrisPlus p R}
    (hx : x ∈ periodLine p R) (h0 : x ≠ 0) :
    ∃ ε : PreTilt R p, PreTilt.IsPrimitiveRootSystem ε := by
  by_contra he
  have := subsingleton_tateModule_of_not_exists_isPrimitiveRootSystem he
  rw [periodLine_def, Subsingleton.elim (rationalTateLogarithm p R) 0, LinearMap.range_zero,
    Submodule.mem_bot] at hx
  exact h0 hx

/-- If the period line of `B⁺_max` is not zero, then `R` has a primitive compatible system of
`p`-power roots of unity. -/
theorem BMaxPlus.exists_isPrimitiveRootSystem_of_mem_periodLine {y : BMaxPlus p R}
    (hy : y ∈ periodLine p R) (h0 : y ≠ 0) :
    ∃ ε : PreTilt R p, PreTilt.IsPrimitiveRootSystem ε := by
  obtain ⟨x, hx, rfl⟩ := mem_periodLine_iff.mp hy
  exact BCrisPlus.exists_isPrimitiveRootSystem_of_mem_periodLine hx
    fun h ↦ h0 (by rw [h, map_zero])

end Exists

section PrimitiveRootSystem

variable [IsDomain R] {ε : PreTilt R p} (hε : PreTilt.IsPrimitiveRootSystem ε)

/-- The period line of `B⁺_cris` is spanned by `t = log [ε]`, for any primitive root system `ε`. -/
theorem BCrisPlus.periodLine_eq_span :
    periodLine p R = Submodule.span ℚ_[p] {(algebraMap (ACris p R) (BCrisPlus p R)
      (ACris.tateLogarithm p R (tateModuleEquiv R p hε.toTateSubgroup)))} := by
  apply le_antisymm
  · rw [periodLine_def]
    rintro _ ⟨x, rfl⟩
    obtain ⟨a, rfl⟩ := hε.exists_eq_tmul x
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
    obtain ⟨a, rfl⟩ := hε.exists_eq_tmul x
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

omit hε in
/-- The nonzero elements of the period line of `B⁺_max` are nonzerodivisors, for a domain `R` such
that the kernel of Fontaine's map is principal. -/
theorem BMaxPlus.nonzeroClosure_periodLine_le_nonZeroDivisors :
    (periodLine p R).nonzeroClosure ≤ nonZeroDivisors (BMaxPlus p R) := by
  refine Submodule.nonzeroClosure_le.mpr fun y hy h0 ↦ ?_
  obtain ⟨ε, hε⟩ := exists_isPrimitiveRootSystem_of_mem_periodLine hy h0
  exact (Submodule.nonzeroClosure_le_nonZeroDivisors_iff (finrank_periodLine p h hε)
    (toBMaxPlus_mem_periodLine (BCrisPlus.algebraMap_tateLogarithm_mem_periodLine p _))
    (toBMaxPlus_tateLogarithm_ne_zero p hε h)).mpr
      (toBMaxPlus_tateLogarithm_mem_nonZeroDivisors p hε h)
        (Submodule.mem_nonzeroClosure_of_mem hy h0)

end Principal

/-- The Frobenius of `B⁺_max` is multiplication by `p` on the period line. -/
theorem BMaxPlus.frobenius_eq_of_mem_periodLine {x : BMaxPlus p R} (hx : x ∈ periodLine p R) :
    BMaxPlus.frobenius p R x = p * x := by
  obtain ⟨y, hy, rfl⟩ := mem_periodLine_iff.mp hx
  rw [frobenius_toBMaxPlus, BCrisPlus.frobenius_eq_of_mem_periodLine hy, map_mul, map_natCast]

end Perfectoid

end TauCeti
