/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.PeriodRing.Comparison.Basic
public import TauCeti.RingTheory.Perfectoid.PeriodRing.Comparison.Injective
public import TauCeti.RingTheory.Perfectoid.PeriodRing.RationalLogarithm
import Mathlib.RingTheory.Flat.Localization
import TauCeti.Algebra.Module.Submodule.Map
import TauCeti.RingTheory.Perfectoid.Cyclotomic.Regular

/-!
# Maps between the cyclotomic period lines

Let `R` be a `p`-adically complete ring in which `p` is not a unit. The rings `B_cris` and `B_max`
are the localizations of `B⁺_cris` and `B⁺_max` at the nonzero elements of their period lines. A
homomorphism between the rings `B⁺` extends to these localizations if it sends the nonzero elements
of one line to nonzero elements of the other. This file proves this property for the maps induced by
an isomorphism of `R`, for the action of a group, for Frobenius, for the comparison map
`B⁺_cris → B⁺_max` and for the Frobenius factorization `B⁺_max → B⁺_cris`. Frobenius multiplies the
lines by `p`, so nothing is assumed about `R` for the last three. The map induced by an injective
homomorphism `R → S` has the property if `S` is a domain with principal `ker θ`.

If `R` is a domain and the period line is not zero, then the line has dimension one. No system of
roots of unity occurs in this statement. If moreover `ker θ` is principal, the nonzero elements of
the line of `B⁺_cris` are nonzerodivisors.

## Main results

* `BMaxPlus.map_mem_periodLine`, `BMaxPlus.smul_eq_of_mem_periodLine`: functoriality of the period
  line of `B⁺_max`, and the action of a group on it by the cyclotomic character.
* `BMaxPlus.mapsTo_map_periodLine`, `BMaxPlus.mapsTo_smul_periodLine`,
  `BMaxPlus.mapsTo_frobenius_periodLine`, `mapsTo_frobeniusToBCrisPlus_periodLine`,
  `mapsTo_toBMaxPlus_periodLine`: nonzero elements go to nonzero elements.
* `BCrisPlus.mapsTo_map_periodLine_of_injective`, `BMaxPlus.mapsTo_map_periodLine_of_injective`: the
  case of an injective homomorphism `R → S`.
* `BMaxPlus.mapsTo_map_periodLine_of_bCrisPlus`: if nonzero elements of the line of `B⁺_cris(R)` go
  to nonzero elements, then so do those of the line of `B⁺_max(R)`.
* `BCrisPlus.finrank_periodLine_of_mem`, `BMaxPlus.finrank_periodLine_of_mem`: the dimension.
* `BCrisPlus.nonzeroClosure_periodLine_le_nonZeroDivisors`: nonzero periods are nonzerodivisors of
  `B⁺_cris`.

## References

* J.-M. Fontaine, *Le corps des périodes p-adiques*, Astérisque **223** (1994), §2.3.
-/

public section

open _root_.WittVector

open scoped TauCeti.Perfectoid.ACris TensorProduct

namespace TauCeti.Perfectoid

variable {p : ℕ} [Fact p.Prime] {R S : Type*} [CommRing R] [CommRing S]
  [Fact ¬IsUnit (p : R)] [IsAdicComplete (Ideal.span {(p : R)}) R]
  [Fact ¬IsUnit (p : S)] [IsAdicComplete (Ideal.span {(p : S)}) S]

/-- The comparison map `B⁺_cris → B⁺_max` sends nonzero elements of the period line to nonzero
elements of the period line. Nothing is assumed about `R`: the composite with
`frobeniusToBCrisPlus` is multiplication by `p` on the period line of `B⁺_cris`. -/
theorem mapsTo_toBMaxPlus_periodLine :
    Set.MapsTo (toBMaxPlus p R) {x | x ∈ BCrisPlus.periodLine p R ∧ x ≠ 0}
      {y | y ∈ BMaxPlus.periodLine p R ∧ y ≠ 0} := fun x hx ↦
  ⟨toBMaxPlus_mem_periodLine hx.1, fun h ↦ (BCrisPlus.mapsTo_frobenius_periodLine hx).2 <| by
    rw [← frobeniusToBCrisPlus_toBMaxPlus, h, map_zero]⟩

namespace BMaxPlus

/-- The map induced by a ring homomorphism sends the period line to the period line. -/
theorem map_mem_periodLine (f : R →+* S) {y : BMaxPlus p R} (hy : y ∈ periodLine p R) :
    map p f y ∈ periodLine p S := by
  obtain ⟨x, hx, rfl⟩ := mem_periodLine_iff.mp hy
  rw [← toBMaxPlus_map]
  exact toBMaxPlus_mem_periodLine (BCrisPlus.map_mem_periodLine f hx)

/-- An isomorphism of untilts sends nonzero elements of the period line to nonzero elements of the
period line. -/
theorem mapsTo_map_periodLine (e : R ≃+* S) :
    Set.MapsTo (map p (e : R →+* S)) {x | x ∈ periodLine p R ∧ x ≠ 0}
      {y | y ∈ periodLine p S ∧ y ≠ 0} :=
  Submodule.mapsTo_ne_zero_of_injective (Function.HasLeftInverse.injective
    ⟨map p (e.symm : S →+* R), fun x ↦ by
      rw [← AlgHom.comp_apply, ← map_comp, RingEquiv.symm_comp, map_id, AlgHom.id_apply]⟩)
    fun _ ↦ map_mem_periodLine _

/-- A group acting on a domain acts on the period line by the cyclotomic character. -/
theorem smul_eq_of_mem_periodLine [IsDomain R] {G : Type*} [Group G] [MulSemiringAction G R] (g : G)
    {y : BMaxPlus p R} (hy : y ∈ periodLine p R) :
    g • y = (cyclotomicCharacter R p (MulSemiringAction.toRingEquiv G R g)).val • y := by
  obtain ⟨x, hx, rfl⟩ := mem_periodLine_iff.mp hy
  rw [← toBMaxPlus_smul, BCrisPlus.smul_eq_of_mem_periodLine g hx,
    ← AlgHom.coe_restrictScalars' ℤ_[p], map_smul]

/-- An element of a group acting on `R` sends nonzero elements of the period line to nonzero
elements of the period line. -/
theorem mapsTo_smul_periodLine {G : Type*} [Group G] [MulSemiringAction G R] (g : G) :
    Set.MapsTo (g • ·) {x | x ∈ periodLine p R ∧ x ≠ 0} {x | x ∈ periodLine p R ∧ x ≠ 0} :=
  mapsTo_map_periodLine (MulSemiringAction.toRingEquiv G R g)

/-- The Frobenius of `B⁺_max` sends nonzero elements of the period line to nonzero elements of the
period line. -/
theorem mapsTo_frobenius_periodLine :
    Set.MapsTo (frobenius p R) {x | x ∈ periodLine p R ∧ x ≠ 0}
      {x | x ∈ periodLine p R ∧ x ≠ 0} :=
  Submodule.mapsTo_ne_zero_of_eq_smul (c := (p : ℚ_[p]))
    (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) fun x hx ↦ by
      rw [frobenius_eq_of_mem_periodLine p hx, Algebra.smul_def, map_natCast]

end BMaxPlus

/-- The Frobenius factorization `B⁺_max → B⁺_cris` sends nonzero elements of the period line to
nonzero elements of the period line. -/
theorem mapsTo_frobeniusToBCrisPlus_periodLine :
    Set.MapsTo (frobeniusToBCrisPlus p R) {y | y ∈ BMaxPlus.periodLine p R ∧ y ≠ 0}
      {x | x ∈ BCrisPlus.periodLine p R ∧ x ≠ 0} := by
  intro y hy
  refine ⟨?_, fun h ↦ (BMaxPlus.mapsTo_frobenius_periodLine hy).2 ?_⟩
  · obtain ⟨x, hx, rfl⟩ := BMaxPlus.mem_periodLine_iff.mp hy.1
    have h : frobeniusToBCrisPlus p R (toBMaxPlus p R x) = (p : ℚ_[p]) • x := by
      rw [frobeniusToBCrisPlus_toBMaxPlus, BCrisPlus.frobenius_eq_of_mem_periodLine hx,
        Algebra.smul_def, map_natCast]
    rw [h]
    exact Submodule.smul_mem _ _ hx
  · rw [← toBMaxPlus_frobeniusToBCrisPlus, h, map_zero]

/-- If the map induced by `f` sends nonzero elements of the period line of `B⁺_cris(R)` to nonzero
elements of that of `B⁺_cris(S)`, then the same holds for the period lines of `B⁺_max`. -/
theorem BMaxPlus.mapsTo_map_periodLine_of_bCrisPlus {f : R →+* S}
    (hf : Set.MapsTo (BCrisPlus.map p f) {x | x ∈ BCrisPlus.periodLine p R ∧ x ≠ 0}
      {y | y ∈ BCrisPlus.periodLine p S ∧ y ≠ 0}) :
    Set.MapsTo (map p f) {x | x ∈ periodLine p R ∧ x ≠ 0} {y | y ∈ periodLine p S ∧ y ≠ 0} := by
  refine fun y hy ↦ ⟨map_mem_periodLine f hy.1, ?_⟩
  obtain ⟨x, hx, rfl⟩ := mem_periodLine_iff.mp hy.1
  rw [← toBMaxPlus_map]
  exact (mapsTo_toBMaxPlus_periodLine (hf ⟨hx, fun h0 ↦ hy.2 (by rw [h0, map_zero])⟩)).2

section Injective

variable [IsDomain S] (h : (RingHom.ker (fontaineTheta S p)).IsPrincipal) {f : R →+* S}
  (hf : Function.Injective f)

include h hf

/-- Let `S` be a domain such that the kernel of Fontaine's map is principal. The map induced by an
injective homomorphism `R → S` sends nonzero elements of the period line of `B⁺_cris(R)` to nonzero
elements of the period line of `B⁺_cris(S)`. -/
theorem BCrisPlus.mapsTo_map_periodLine_of_injective :
    Set.MapsTo (map p f) {x | x ∈ periodLine p R ∧ x ≠ 0} {y | y ∈ periodLine p S ∧ y ≠ 0} := by
  refine fun x hx ↦ ⟨map_mem_periodLine f hx.1, fun h0 ↦ hx.2 ?_⟩
  obtain ⟨y, rfl⟩ := mem_periodLine_iff.mp hx.1
  -- `ℚ_p` is flat over `ℤ_p`, so `R → S` induces an injective map on `ℚ_p(1)`
  have : Module.Flat ℤ_[p] ℚ_[p] := IsLocalization.flat ℚ_[p] (nonZeroDivisors ℤ_[p])
  have hinj : Function.Injective ((TateModule.mapLinearMap (p := p)
      (Units.map f.toMonoidHom).toAdditive).baseChange ℚ_[p]) :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := ℚ_[p]) _ <|
      TateModule.mapLinearMap_injective fun _ _ hxy ↦ Units.map_injective hf hxy
  rw [map_rationalTateLogarithm, map_eq_zero_iff _ (rationalTateLogarithm_injective p h),
    map_eq_zero_iff _ hinj] at h0
  rw [h0, map_zero]

/-- Let `S` be a domain such that the kernel of Fontaine's map is principal. The map induced by an
injective homomorphism `R → S` sends nonzero elements of the period line of `B⁺_max(R)` to nonzero
elements of the period line of `B⁺_max(S)`. -/
theorem BMaxPlus.mapsTo_map_periodLine_of_injective :
    Set.MapsTo (map p f) {x | x ∈ periodLine p R ∧ x ≠ 0} {y | y ∈ periodLine p S ∧ y ≠ 0} :=
  mapsTo_map_periodLine_of_bCrisPlus (BCrisPlus.mapsTo_map_periodLine_of_injective h hf)

end Injective

section Dimension

variable [IsDomain R]

/-- For a domain `R`, if the period line of `B⁺_cris` contains a nonzero element, its dimension is
one. -/
theorem BCrisPlus.finrank_periodLine_of_mem {x : BCrisPlus p R} (hx : x ∈ periodLine p R)
    (h0 : x ≠ 0) : Module.finrank ℚ_[p] (periodLine p R) = 1 := by
  obtain ⟨ε, hε⟩ := exists_isPrimitiveRootSystem_of_mem_periodLine hx h0
  rw [periodLine_eq_span p hε] at hx ⊢
  refine finrank_span_singleton fun ht ↦ h0 ?_
  rwa [ht, Submodule.span_zero_singleton, Submodule.mem_bot] at hx

/-- For a domain `R`, if the period line of `B⁺_max` contains a nonzero element, its dimension is
one. -/
theorem BMaxPlus.finrank_periodLine_of_mem {y : BMaxPlus p R} (hy : y ∈ periodLine p R)
    (h0 : y ≠ 0) : Module.finrank ℚ_[p] (periodLine p R) = 1 := by
  obtain ⟨ε, hε⟩ := exists_isPrimitiveRootSystem_of_mem_periodLine hy h0
  rw [periodLine_eq_span p hε] at hy ⊢
  refine finrank_span_singleton fun ht ↦ h0 ?_
  rwa [ht, Submodule.span_zero_singleton, Submodule.mem_bot] at hy

variable (p) (h : (RingHom.ker (fontaineTheta R p)).IsPrincipal)

include h

/-- The nonzero elements of the period line of `B⁺_cris` are nonzerodivisors, for a domain `R` such
that the kernel of Fontaine's map is principal, because their images in `B⁺_max` are. -/
theorem BCrisPlus.nonzeroClosure_periodLine_le_nonZeroDivisors :
    (periodLine p R).nonzeroClosure ≤ nonZeroDivisors (BCrisPlus p R) := by
  refine Submodule.nonzeroClosure_le.mpr fun x hx h0 ↦ ?_
  obtain ⟨ε, hε⟩ := exists_isPrimitiveRootSystem_of_mem_periodLine hx h0
  have hy := mapsTo_toBMaxPlus_periodLine ⟨hx, h0⟩
  exact mem_nonZeroDivisors_of_injective
    (toBMaxPlus_injective p (hε.exists_ker_fontaineTheta_eq_span h))
    (BMaxPlus.nonzeroClosure_periodLine_le_nonZeroDivisors p h
      (Submodule.mem_nonzeroClosure_of_mem hy.1 hy.2))

end Dimension

end TauCeti.Perfectoid
