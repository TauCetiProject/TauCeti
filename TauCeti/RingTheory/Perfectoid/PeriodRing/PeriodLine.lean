/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.PeriodRing.Comparison
public import TauCeti.RingTheory.Perfectoid.PeriodRing.ComparisonInjective
public import TauCeti.RingTheory.Perfectoid.PeriodRing.RationalLogarithm
import Mathlib.RingTheory.Flat.Localization

/-!
# Maps between the cyclotomic period lines

Let `R` be a `p`-adically complete ring in which `p` is not a unit. The rings `B_cris` and `B_max`
are the localizations of `B⁺_cris` and `B⁺_max` at the nonzero elements of their period lines. A
homomorphism between the rings `B⁺` extends to these localizations if it sends the nonzero elements
of one line to nonzero elements of the other. This file proves this property for the maps induced by
an isomorphism of `R`, for the action of a group, for Frobenius, for the comparison map
`B⁺_cris → B⁺_max` and for the Frobenius factorization `B⁺_max → B⁺_cris`. Frobenius multiplies the
lines by `p`, so nothing is assumed about `R` for it. The map induced by an injective homomorphism
`R → S` has the property if `S` is a domain with principal `ker θ`.

If `R` is a domain with principal `ker θ` and the period line is not zero, then the line has
dimension one. No system of roots of unity occurs in this statement.

## Main results

* `BMaxPlus.map_mem_periodLine`, `BMaxPlus.smul_eq_of_mem_periodLine`: functoriality of the period
  line of `B⁺_max`, and the action of a group on it by the cyclotomic character.
* `BMaxPlus.mapsTo_map_periodLine`, `BMaxPlus.mapsTo_smul_periodLine`,
  `BMaxPlus.mapsTo_frobenius_periodLine`, `mapsTo_frobeniusToBCrisPlus_periodLine`,
  `mapsTo_toBMaxPlus_periodLine_of_injective`: nonzero elements go to nonzero elements.
* `BCrisPlus.mapsTo_map_periodLine_of_injective`, `BMaxPlus.mapsTo_map_periodLine_of_injective`: the
  case of an injective homomorphism `R → S`.
* `BCrisPlus.finrank_periodLine_of_mem`, `BMaxPlus.finrank_periodLine_of_mem`: the dimension.

## References

* J.-M. Fontaine, *Le corps des périodes p-adiques*, Astérisque **223** (1994), §2.3.
-/

public section

open _root_.WittVector

open scoped TauCeti.Perfectoid.ACris TensorProduct

namespace TauCeti.Perfectoid.Canonical

variable {p : ℕ} [Fact p.Prime] {R S : Type*} [CommRing R] [CommRing S]
  [Fact ¬IsUnit (p : R)] [IsAdicComplete (Ideal.span {(p : R)}) R]
  [Fact ¬IsUnit (p : S)] [IsAdicComplete (Ideal.span {(p : S)}) S]

/-- The comparison map `B⁺_cris → B⁺_max` sends the period line to the period line. -/
theorem toBMaxPlus_mem_periodLine {x : BCrisPlus p R} (hx : x ∈ BCrisPlus.periodLine p R) :
    toBMaxPlus p R x ∈ BMaxPlus.periodLine p R := by
  rw [BMaxPlus.periodLine_def]
  exact Submodule.mem_map_of_mem hx

/-- If the comparison map `B⁺_cris → B⁺_max` is injective, it sends nonzero elements of the period
line to nonzero elements of the period line. -/
theorem mapsTo_toBMaxPlus_periodLine_of_injective (hinj : Function.Injective (toBMaxPlus p R)) :
    Set.MapsTo (toBMaxPlus p R) {x | x ∈ BCrisPlus.periodLine p R ∧ x ≠ 0}
      {y | y ∈ BMaxPlus.periodLine p R ∧ y ≠ 0} :=
  fun _ hx ↦ ⟨toBMaxPlus_mem_periodLine hx.1, (map_ne_zero_iff _ hinj).mpr hx.2⟩

namespace BMaxPlus

/-- An element of the period line of `B⁺_max` is the image of one of the period line of
`B⁺_cris`. -/
theorem exists_toBMaxPlus_eq_of_mem_periodLine {y : BMaxPlus p R} (hy : y ∈ periodLine p R) :
    ∃ x ∈ BCrisPlus.periodLine p R, toBMaxPlus p R x = y := by
  rwa [periodLine_def] at hy

/-- The map induced by a ring homomorphism sends the period line to the period line. -/
theorem map_mem_periodLine (f : R →+* S) {y : BMaxPlus p R} (hy : y ∈ periodLine p R) :
    map p f y ∈ periodLine p S := by
  obtain ⟨x, hx, rfl⟩ := exists_toBMaxPlus_eq_of_mem_periodLine hy
  rw [← toBMaxPlus_map]
  exact toBMaxPlus_mem_periodLine (BCrisPlus.map_mem_periodLine f hx)

/-- An isomorphism of untilts sends nonzero elements of the period line to nonzero elements of the
period line. -/
theorem mapsTo_map_periodLine (e : R ≃+* S) :
    Set.MapsTo (map p (e : R →+* S)) {x | x ∈ periodLine p R ∧ x ≠ 0}
      {y | y ∈ periodLine p S ∧ y ≠ 0} := by
  refine fun x hx ↦ ⟨map_mem_periodLine _ hx.1, fun h ↦ hx.2 ?_⟩
  have he := congrArg (map p (e.symm : S →+* R)) h
  rwa [← AlgHom.comp_apply, ← map_comp, RingEquiv.symm_comp, map_id, AlgHom.id_apply,
    map_zero] at he

/-- A group acting on a domain acts on the period line by the cyclotomic character. -/
theorem smul_eq_of_mem_periodLine [IsDomain R] {G : Type*} [Group G] [MulSemiringAction G R] (g : G)
    {y : BMaxPlus p R} (hy : y ∈ periodLine p R) :
    g • y = (cyclotomicCharacter R p (MulSemiringAction.toRingEquiv G R g)).val • y := by
  obtain ⟨x, hx, rfl⟩ := exists_toBMaxPlus_eq_of_mem_periodLine hy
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
      {x | x ∈ periodLine p R ∧ x ≠ 0} := by
  intro x hx
  have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have h : frobenius p R x = (p : ℚ_[p]) • x := by
    rw [frobenius_eq_of_mem_periodLine p hx.1, Algebra.smul_def, map_natCast]
  rw [Set.mem_ofPred_eq, h]
  exact ⟨Submodule.smul_mem _ _ hx.1, smul_ne_zero hp hx.2⟩

end BMaxPlus

/-- The Frobenius factorization `B⁺_max → B⁺_cris` sends nonzero elements of the period line to
nonzero elements of the period line. -/
theorem mapsTo_frobeniusToBCrisPlus_periodLine :
    Set.MapsTo (frobeniusToBCrisPlus p R) {y | y ∈ BMaxPlus.periodLine p R ∧ y ≠ 0}
      {x | x ∈ BCrisPlus.periodLine p R ∧ x ≠ 0} := by
  intro y hy
  refine ⟨?_, fun h ↦ (BMaxPlus.mapsTo_frobenius_periodLine hy).2 ?_⟩
  · obtain ⟨x, hx, rfl⟩ := BMaxPlus.exists_toBMaxPlus_eq_of_mem_periodLine hy.1
    have h : frobeniusToBCrisPlus p R (toBMaxPlus p R x) = (p : ℚ_[p]) • x := by
      rw [frobeniusToBCrisPlus_toBMaxPlus, BCrisPlus.frobenius_eq_of_mem_periodLine hx,
        Algebra.smul_def, map_natCast]
    rw [h]
    exact Submodule.smul_mem _ _ hx
  · rw [← toBMaxPlus_frobeniusToBCrisPlus, h, map_zero]

/-- An injective homomorphism of rings induces an injective map on `ℚ_p(1)`. -/
private theorem baseChange_mapLinearMap_injective {A B : Type*} [CommRing A] [CommRing B]
    {f : A →+* B} (hf : Function.Injective f) :
    Function.Injective ((TateModule.mapLinearMap (p := p)
      (Units.map f.toMonoidHom).toAdditive).baseChange ℚ_[p]) :=
  have : Module.Flat ℤ_[p] ℚ_[p] := IsLocalization.flat ℚ_[p] (nonZeroDivisors ℤ_[p])
  Module.Flat.lTensor_preserves_injective_linearMap (M := ℚ_[p]) _ <|
    TateModule.mapLinearMap_injective fun _ _ hxy ↦ Units.map_injective hf hxy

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
  obtain ⟨y, rfl⟩ : x ∈ LinearMap.range (rationalTateLogarithm p R) := periodLine_def p R ▸ hx.1
  rw [map_rationalTateLogarithm] at h0
  rw [baseChange_mapLinearMap_injective hf (rationalTateLogarithm_injective p h
    (h0.trans (map_zero _).symm) |>.trans (map_zero _).symm), map_zero]

/-- Let `S` be a domain such that the kernel of Fontaine's map is principal. The map induced by an
injective homomorphism `R → S` sends nonzero elements of the period line of `B⁺_max(R)` to nonzero
elements of the period line of `B⁺_max(S)`. -/
theorem BMaxPlus.mapsTo_map_periodLine_of_injective :
    Set.MapsTo (map p f) {x | x ∈ periodLine p R ∧ x ≠ 0} {y | y ∈ periodLine p S ∧ y ≠ 0} := by
  refine fun y hy ↦ ⟨map_mem_periodLine f hy.1, ?_⟩
  obtain ⟨x, hx, rfl⟩ := exists_toBMaxPlus_eq_of_mem_periodLine hy.1
  rw [← toBMaxPlus_map]
  exact (mapsTo_toBMaxPlus_periodLine p h (BCrisPlus.mapsTo_map_periodLine_of_injective h hf
    ⟨hx, fun h0 ↦ hy.2 (by rw [h0, map_zero])⟩)).2

end Injective

section Dimension

/-- If the period line of `B⁺_cris` is not zero, then `R` has a primitive compatible system of
`p`-power roots of unity. -/
theorem BCrisPlus.exists_isPrimitiveRootSystem_of_mem_periodLine [IsDomain R] {x : BCrisPlus p R}
    (hx : x ∈ periodLine p R) (h0 : x ≠ 0) :
    ∃ ε : PreTilt R p, PreTilt.IsPrimitiveRootSystem ε := by
  by_contra he
  have := PreTilt.subsingleton_tateModule_of_not_exists_isPrimitiveRootSystem he
  rw [periodLine_def, Subsingleton.elim (rationalTateLogarithm p R) 0, LinearMap.range_zero,
    Submodule.mem_bot] at hx
  exact h0 hx

/-- If the period line of `B⁺_max` is not zero, then `R` has a primitive compatible system of
`p`-power roots of unity. -/
theorem BMaxPlus.exists_isPrimitiveRootSystem_of_mem_periodLine [IsDomain R] {y : BMaxPlus p R}
    (hy : y ∈ periodLine p R) (h0 : y ≠ 0) :
    ∃ ε : PreTilt R p, PreTilt.IsPrimitiveRootSystem ε := by
  obtain ⟨x, hx, rfl⟩ := exists_toBMaxPlus_eq_of_mem_periodLine hy
  exact BCrisPlus.exists_isPrimitiveRootSystem_of_mem_periodLine hx
    fun h ↦ h0 (by rw [h, map_zero])

variable (p) [IsDomain R] (h : (RingHom.ker (fontaineTheta R p)).IsPrincipal)

include h

/-- Let `R` be a domain such that the kernel of Fontaine's map is principal. If the period line of
`B⁺_cris` contains a nonzero element, its dimension is one. -/
theorem BCrisPlus.finrank_periodLine_of_mem {x : BCrisPlus p R} (hx : x ∈ periodLine p R)
    (h0 : x ≠ 0) : Module.finrank ℚ_[p] (periodLine p R) = 1 :=
  have ⟨_, hε⟩ := exists_isPrimitiveRootSystem_of_mem_periodLine hx h0
  finrank_periodLine p h hε

/-- Let `R` be a domain such that the kernel of Fontaine's map is principal. If the period line of
`B⁺_max` contains a nonzero element, its dimension is one. -/
theorem BMaxPlus.finrank_periodLine_of_mem {y : BMaxPlus p R} (hy : y ∈ periodLine p R)
    (h0 : y ≠ 0) : Module.finrank ℚ_[p] (periodLine p R) = 1 :=
  have ⟨_, hε⟩ := exists_isPrimitiveRootSystem_of_mem_periodLine hy h0
  finrank_periodLine p h hε

end Dimension

end TauCeti.Perfectoid.Canonical
