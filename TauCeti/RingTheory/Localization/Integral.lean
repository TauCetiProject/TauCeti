/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.RingTheory.MvPolynomial.Basic

import Mathlib.RingTheory.Artinian.Algebra
import Mathlib.RingTheory.Localization.Finiteness
import Mathlib.RingTheory.MvPolynomial.Localization

/-!
# Integral closures of localizations

If `Rₘ` is a localization of `R` at a submonoid `M`, and `S`, `Sₘ` are integral closures of `R`,
`Rₘ` in the same commutative ring `L`, then `Sₘ` is the localization of `S` at the image of `M`.

Mathlib's `IsLocalization.integralClosure` states this for the literal subalgebra
`integralClosure R L`; the version here applies to arbitrary types satisfying
`IsIntegralClosure`.

## Main results

* `TauCeti.isLocalization_algebraMapSubmonoid_of_isIntegralClosure`: an integral closure of a
  localization is the corresponding localization of an integral closure.
* `TauCeti.IsIntegralClosure.isLocalization_of_isIntegral`: an integral algebra `L` over a
  localization `M⁻¹R` is the localization at `M` of the integral closure of `R` in `L`; for a
  domain `R` and its fraction field, `L` is the generic fibre of that integral closure.
* `TauCeti.isFractionRing_integralClosure`: an integral algebra over the total ring of fractions of
  `R`, if artinian, is the total ring of fractions of the integral closure of `R` in it.
* `TauCeti.finite_integralClosure_of_isLocalization`: finiteness of the integral closure passes
  to localizations.
* `TauCeti.finite_integralClosure_of_span_eq_top`: conversely, finiteness of the integral closure
  is local on `Spec R`: it holds as soon as it holds for the localizations `R_{f_i}` at elements
  `f_i` generating the unit ideal.
* `TauCeti.integralClosureMapAlgebra`: the integral closure of `Rf` in `Sf` as an algebra over the
  integral closure of `R` in `S`, with its scalar-tower lemmas
  `isScalarTower_integralClosureMapAlgebra_left` and
  `isScalarTower_integralClosureMapAlgebra_right`; this is the structure Mathlib's
  `IsLocalization.integralClosure` asks its caller to supply.
* `TauCeti.exists_isIntegral_smul_of_isLocalization`: if `M⁻¹R` is integral over `M⁻¹A` for an
  `A`-algebra `R`, every element of `R` becomes integral over `A` after multiplication by an
  element of `M`.
* `TauCeti.IsLocalization.exists_isIntegral_mul_eq_algebraMap`: an element of `M⁻¹S` integral over
  `M⁻¹R` is, up to an element of `M`, the image of an element of `S` integral over `R`. It is
  extracted from the proof of `TauCeti.IsLocalization.isIntegrallyClosedIn` ported from
  pcfawd-formalization (see below).
* `TauCeti.IsLocalization.mem_of_isIntegral`: a subring of `M⁻¹S` containing the images of `M⁻¹R`
  and of the elements of `S` integral over `R` contains every element integral over `M⁻¹R`.
* `TauCeti.IsLocalization.isIntegrallyClosedIn`: if `R` is integrally closed in `S`, then `M⁻¹R` is
  integrally closed in `M⁻¹S`. Ported from T. Dupuy, T. Tucker and Z. Wang,
  [pcfawd-formalization](https://github.com/tdupu/pcfawd-formalization) at commit
  `9a20b3f351446d64e6015d704198bc71c7002008` (Apache-2.0),
  `lean/Pcf/Stacks/Common/EtaleNormal.lean`, where it is
  `Pcf.Stacks.isIntegrallyClosedIn_of_isLocalization`.
* `IsLocalization.finite_localizedModule_integralClosure`: if `B` is the localization of `A` at
  `M`, the integral closure of `A` in `B` becomes finite after localizing at `M`.
* `TauCeti.IsLocalization.exists_mul_eq_mul_of_isIntegral_mk'`: an element of a localization of
  `R` at nonzerodivisors which is integral over `R` lies in `P⁻¹R` for every submonoid `P` with
  `P⁻¹R` integrally closed.
* `IsLocalization.Away.exists_pow_mul_mem_range_of_isIntegral`: if inverting `x` gives an
  integrally closed ring, multiplication by some power of `x` carries a given integral element of
  the total ring of fractions into the image of `R`.
* `RingHom.IsIntegralElem.exists_leadingCoeff_eq_C_eval₂_eq_zero`: for `K` the fraction ring of
  `R`, integral dependence over `K[y₁, …, y_e]` gives an equation over `R[y₁, …, y_e]` whose
  leading coefficient is a nonzerodivisor of `R`.
* `IsLocalization.isAlgebraic_iff`, `IsFractionRing.isAlgebraic_iff_of_commRing`: an element of a
  ring is algebraic over a commutative ring `R` iff it is algebraic over a localization of `R` at
  nonzerodivisors (in particular, over the total ring of fractions of `R`).
-/

public section

namespace TauCeti

universe uR uRm uS uSm uL

section IsIntegralClosure

variable {R : Type uR} {Rₘ : Type uRm} {S : Type uS} {Sₘ : Type uSm} {L : Type uL}
variable [CommRing R] [CommRing Rₘ] [CommSemiring S] [CommSemiring Sₘ] [CommRing L]
variable {M : Submonoid R}
variable [Algebra R Rₘ] [Algebra R S] [Algebra R L]
variable [Algebra Rₘ L] [Algebra S Sₘ] [Algebra S L] [Algebra Sₘ L]
variable [IsScalarTower R Rₘ L] [IsScalarTower R S L] [IsScalarTower S Sₘ L]
variable [IsIntegralClosure S R L] [IsIntegralClosure Sₘ Rₘ L]
variable [IsLocalization M Rₘ]

include Rₘ L M in
/-- If `Rₘ` is a localization of `R`, then an integral closure of `Rₘ` in a commutative ring `L`
is the corresponding localization of an integral closure of `R` in `L`.
The maps `R → Rₘ → L`, `R → S → L`, and `S → Sₘ → L` must agree with the direct maps
to `L`.

Unlike `IsLocalization.integralClosure`, this applies when the original integral closure is an
arbitrary type satisfying `IsIntegralClosure`, rather than the literal `integralClosure R L`. -/
theorem isLocalization_algebraMapSubmonoid_of_isIntegralClosure :
    IsLocalization (Algebra.algebraMapSubmonoid S M) Sₘ := by
  refine ⟨⟨?_, ?_, ?_⟩⟩
  · rintro ⟨_, m, hm, rfl⟩
    -- The inverse in `Rₘ` maps to an integral element of `L`, hence lifts to `Sₘ`.
    obtain ⟨z, hz⟩ := isUnit_iff_exists_inv.mp (IsLocalization.map_units Rₘ ⟨m, hm⟩)
    obtain ⟨s, hs⟩ := (IsIntegralClosure.isIntegral_iff (A := Sₘ) (R := Rₘ)).mp
      (isIntegral_algebraMap (A := L) (x := z))
    apply isUnit_iff_exists_inv.mpr
    refine ⟨s, IsIntegralClosure.algebraMap_injective Sₘ Rₘ L ?_⟩
    simpa only [map_mul, map_one, ← IsScalarTower.algebraMap_apply S Sₘ L,
      ← IsScalarTower.algebraMap_apply R S L, ← IsScalarTower.algebraMap_apply R Rₘ L, hs]
      using congrArg (algebraMap Rₘ L) hz
  · intro y
    obtain ⟨m, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization
      (R := R) (Rₘ := Rₘ) M (algebraMap Sₘ L y)
        ((IsIntegralClosure.isIntegral_iff (A := Sₘ) (R := Rₘ)).mpr ⟨y, rfl⟩)
    obtain ⟨s, hs⟩ := (IsIntegralClosure.isIntegral_iff (A := S) (R := R)).mp hm
    refine ⟨⟨s, algebraMap R S m, m, m.property, rfl⟩, ?_⟩
    apply IsIntegralClosure.algebraMap_injective Sₘ Rₘ L
    rw [map_mul, ← IsScalarTower.algebraMap_apply S Sₘ L,
      ← IsScalarTower.algebraMap_apply S Sₘ L,
      ← IsScalarTower.algebraMap_apply R S L, hs,
      Submonoid.smul_def, Algebra.smul_def, mul_comm]
  · intro x y hxy
    refine ⟨1, ?_⟩
    simp only [Submonoid.coe_one, one_mul]
    apply IsIntegralClosure.algebraMap_injective S R L
    have h := congrArg (algebraMap Sₘ L) hxy
    simpa only [IsScalarTower.algebraMap_apply S Sₘ L] using h

variable (Rₘ) in
/-- **The generic fibre of an integral closure.** If `Rₘ` is a localization of `R` at `M` and `L`
is an integral `Rₘ`-algebra, not necessarily a domain, then `L` is the localization at `M` of an
integral closure of `R` in `L`. This is the case `Sₘ = L` of
`isLocalization_algebraMapSubmonoid_of_isIntegralClosure`; Mathlib's
`IsIntegralClosure.isLocalization` is the case of a domain `R` with fraction field `Rₘ` and a
field `L`. -/
theorem IsIntegralClosure.isLocalization_of_isIntegral [Algebra.IsIntegral Rₘ L] :
    IsLocalization (Algebra.algebraMapSubmonoid S M) L :=
  have : IsIntegralClosure L Rₘ L :=
    ⟨Function.injective_id, fun {x} ↦ ⟨fun _ ↦ ⟨x, rfl⟩, fun _ ↦ Algebra.IsIntegral.isIntegral x⟩⟩
  isLocalization_algebraMapSubmonoid_of_isIntegralClosure (Rₘ := Rₘ) (Sₘ := L) (L := L)

end IsIntegralClosure

/-- **An integral algebra over a total ring of fractions is the total ring of fractions of the
integral closure.** Let `R` be a ring whose total ring of fractions `K` is artinian, for instance a
domain with fraction field `K`, and `E` an integral `K`-algebra, for instance a finite one, not
necessarily reduced. Then `E` is the total ring of fractions of the integral closure of `R` in `E`.
For a domain `R` and a field `E` this is Mathlib's
`integralClosure.isFractionRing_of_algebraic`. -/
theorem isFractionRing_integralClosure (R K E : Type*) [CommRing R] [CommRing K]
    [IsArtinianRing K] [Algebra R K]
    [IsFractionRing R K] [CommRing E] [Algebra R E] [Algebra K E] [IsScalarTower R K E]
    [Algebra.IsIntegral K E] : IsFractionRing (integralClosure R E) E := by
  have := IsIntegralClosure.isLocalization_of_isIntegral K (M := nonZeroDivisors R)
    (S := integralClosure R E) (L := E)
  let N := Algebra.algebraMapSubmonoid (integralClosure R E) (nonZeroDivisors R)
  refine IsLocalization.of_le N _ ?_ fun r hr ↦ ?_
  · rintro _ ⟨r, hr, rfl⟩
    refine mem_nonZeroDivisors_of_injective (f := algebraMap (integralClosure R E) E)
      Subtype.val_injective ?_
    exact (IsLocalization.map_units E (⟨_, r, hr, rfl⟩ : N)).mem_nonZeroDivisors
  · exact IsArtinianRing.isUnit_of_nonZeroDivisor_of_isIntegral' (R := K)
      (IsLocalization.map_nonZeroDivisors_le N E ⟨r, hr, rfl⟩)

section IntegralClosureLocalization

variable {R : Type*} [CommRing R] (S L : Type*) [CommRing S] [Algebra R S] [CommRing L]
  [Algebra R L] [Algebra S L] [IsScalarTower R S L]

/-- The integral closure of `Rf` in `Sf` as an algebra over the integral closure of `R` in `S`,
where `Rf` and `Sf` are `R`- and `S`-algebras with `Rf → Sf` compatible: an element of `S` integral
over `R` maps to an element of `Sf` integral over `Rf`. -/
abbrev integralClosureMapAlgebra (R S Rf Sf : Type*) [CommRing R] [CommRing S]
    [CommRing Rf] [CommRing Sf] [Algebra R S] [Algebra R Rf] [Algebra S Sf] [Algebra Rf Sf]
    [Algebra R Sf] [IsScalarTower R S Sf] [IsScalarTower R Rf Sf] :
    Algebra (integralClosure R S) (integralClosure Rf Sf) :=
  RingHom.toAlgebra
    { toFun y := ⟨algebraMap S Sf y, (y.property.map (IsScalarTower.toAlgHom R S Sf)).tower_top⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' _ _ := Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' _ _ := Subtype.ext (map_add _ _ _) }

/-- The map `integralClosure R S → integralClosure Rf Sf` of `integralClosureMapAlgebra` is
compatible with the inclusion into `Sf`. -/
theorem isScalarTower_integralClosureMapAlgebra_right (R S Rf Sf : Type*) [CommRing R]
    [CommRing S] [CommRing Rf] [CommRing Sf] [Algebra R S] [Algebra R Rf] [Algebra S Sf]
    [Algebra Rf Sf] [Algebra R Sf] [IsScalarTower R S Sf] [IsScalarTower R Rf Sf] :
    letI := integralClosureMapAlgebra R S Rf Sf
    IsScalarTower (integralClosure R S) (integralClosure Rf Sf) Sf :=
  letI := integralClosureMapAlgebra R S Rf Sf
  .of_algebraMap_eq fun _ ↦ rfl

/-- The map `integralClosure R S → integralClosure Rf Sf` of `integralClosureMapAlgebra` is
compatible with the structure maps from `R`. -/
theorem isScalarTower_integralClosureMapAlgebra_left (R S Rf Sf : Type*) [CommRing R]
    [CommRing S] [CommRing Rf] [CommRing Sf] [Algebra R S] [Algebra R Rf] [Algebra S Sf]
    [Algebra Rf Sf] [Algebra R Sf] [IsScalarTower R S Sf] [IsScalarTower R Rf Sf] :
    letI := integralClosureMapAlgebra R S Rf Sf
    IsScalarTower R (integralClosure R S) (integralClosure Rf Sf) :=
  letI := integralClosureMapAlgebra R S Rf Sf
  .of_algebraMap_eq fun _ ↦ Subtype.ext <| by
    simp [RingHom.algebraMap_toAlgebra, ← IsScalarTower.algebraMap_apply]

/-- The structure map of `integralClosureMapAlgebra` is `algebraMap S Sf` on underlying
elements. -/
@[simp]
theorem coe_algebraMap_integralClosureMapAlgebra (R S Rf Sf : Type*) [CommRing R] [CommRing S]
    [CommRing Rf] [CommRing Sf] [Algebra R S] [Algebra R Rf] [Algebra S Sf] [Algebra Rf Sf]
    [Algebra R Sf] [IsScalarTower R S Sf] [IsScalarTower R Rf Sf] (y : integralClosure R S) :
    letI := integralClosureMapAlgebra R S Rf Sf
    ((algebraMap (integralClosure R S) (integralClosure Rf Sf) y : integralClosure Rf Sf) : Sf) =
      algebraMap S Sf y := rfl

/-- If `S` is a localization of `R` at `M`, then the integral closure of `S` in `L` is the
localization at `M` of the integral closure of `R` in `L`, as an algebra over it through the
inclusion. -/
private theorem isLocalization_integralClosure (M : Submonoid R) [IsLocalization M S] :
    letI := integralClosureMapAlgebra R L S L
    IsScalarTower R (integralClosure R L) (integralClosure S L) ∧
      IsLocalization (Algebra.algebraMapSubmonoid (integralClosure R L) M)
        (integralClosure S L) := by
  let := integralClosureMapAlgebra R L S L
  have := isScalarTower_integralClosureMapAlgebra_right R L S L
  exact ⟨isScalarTower_integralClosureMapAlgebra_left R L S L,
    isLocalization_algebraMapSubmonoid_of_isIntegralClosure (M := M) (Rₘ := S) (L := L)
      (S := integralClosure R L) (Sₘ := integralClosure S L)⟩

end IntegralClosureLocalization

/-- If `S` is a localization of `R` at a submonoid `M` and the integral closure of `R` in an
`S`-algebra `L` is a finite `R`-module, then the integral closure of `S` in `L` is a finite
`S`-module: it is the localization at `M` of the integral closure of `R`. -/
theorem finite_integralClosure_of_isLocalization {R : Type*} [CommRing R] (M : Submonoid R)
    (S L : Type*) [CommRing S] [Algebra R S] [IsLocalization M S] [CommRing L] [Algebra R L]
    [Algebra S L] [IsScalarTower R S L] [Module.Finite R (integralClosure R L)] :
    Module.Finite S (integralClosure S L) := by
  let := integralClosureMapAlgebra R L S L
  obtain ⟨_, _⟩ := isLocalization_integralClosure S L M
  exact .of_isLocalization R (integralClosure R L) M

/-- **Finiteness of the integral closure is local on `Spec R`.** Let `t` be a set of elements
generating the unit ideal of `R`, and for each `f ∈ t` let `R_f` be a localization of `R` away
from `f` with an `R`-compatible algebra structure on `L`. If the integral closure of each `R_f`
in `L` is a finite `R_f`-module, then the integral closure of `R` in `L` is a finite `R`-module.
This is the converse of `finite_integralClosure_of_isLocalization`. -/
theorem finite_integralClosure_of_span_eq_top {R : Type*} [CommRing R] (L : Type*) [CommRing L]
    [Algebra R L] {t : Set R} (ht : Ideal.span t = ⊤) {Rₚ : t → Type*}
    [∀ f, CommRing (Rₚ f)] [∀ f, Algebra R (Rₚ f)] [∀ f, IsLocalization.Away f.val (Rₚ f)]
    [∀ f, Algebra (Rₚ f) L] [∀ f, IsScalarTower R (Rₚ f) L]
    (H : ∀ f, Module.Finite (Rₚ f) (integralClosure (Rₚ f) L)) :
    Module.Finite R (integralClosure R L) := by
  -- The integral closure of `R_f` in `L` is the localization of that of `R` away from `f`.
  let (f : t) := integralClosureMapAlgebra R L (Rₚ f) L
  have (f : t) := (isLocalization_integralClosure (Rₚ f) L (.powers f.val)).1
  have (f : t) := (isLocalization_integralClosure (Rₚ f) L (.powers f.val)).2
  exact Module.Finite.of_localizationSpan' t ht
    (fun f ↦ (IsScalarTower.toAlgHom R _ (integralClosure (Rₚ f) L)).toLinearMap) H

section IsIntegrallyClosedIn

variable {R S Rf Sf : Type*} [CommRing R] [CommRing S] [CommRing Rf] [CommRing Sf]
  [Algebra R S] [Algebra R Rf] [Algebra S Sf] [Algebra Rf Sf] [Algebra R Sf]
  [IsScalarTower R S Sf] [IsScalarTower R Rf Sf]

/-- Let `Rf` and `Sf` be the localizations of `R` and of an `R`-algebra `S` at a submonoid `M` of
`R`. An element `x` of `Sf` integral over `Rf` becomes, after multiplication by an element `m` of
`M`, the image of an element of `S` integral over `R`.

Extracted from the proof of `TauCeti.IsLocalization.isIntegrallyClosedIn`, which is ported from
T. Dupuy, T. Tucker and Z. Wang, pcfawd-formalization at commit
`9a20b3f351446d64e6015d704198bc71c7002008` (Apache-2.0), where it is
`Pcf.Stacks.isIntegrallyClosedIn_of_isLocalization`. -/
theorem IsLocalization.exists_isIntegral_mul_eq_algebraMap (M : Submonoid R) [IsLocalization M Rf]
    [IsLocalization (Algebra.algebraMapSubmonoid S M) Sf] {x : Sf} (hx : IsIntegral Rf x) :
    ∃ y : S, IsIntegral R y ∧ ∃ m ∈ M, x * algebraMap R Sf m = algebraMap S Sf y := by
  -- Use that `integralClosure Rf Sf` is the localization of `integralClosure R S` at `M`.
  let := integralClosureMapAlgebra R S Rf Sf
  have := isScalarTower_integralClosureMapAlgebra_right R S Rf Sf
  have := isScalarTower_integralClosureMapAlgebra_left R S Rf Sf
  have hloc := IsLocalization.integralClosure (R := R) (S := S) (Rf := Rf) (Sf := Sf) M
  obtain ⟨⟨⟨y, hy⟩, _, m, hm, rfl⟩, e⟩ := IsLocalization.surj
    (Algebra.algebraMapSubmonoid (integralClosure R S) M) (⟨x, hx⟩ : integralClosure Rf Sf)
  refine ⟨y, hy, m, hm, ?_⟩
  have e' := congrArg Subtype.val e
  simp only [coe_algebraMap_integralClosureMapAlgebra, MulMemClass.coe_mul,
    ← IsScalarTower.algebraMap_apply] at e'
  rw [← e', IsScalarTower.algebraMap_apply R (integralClosure Rf Sf) Sf,
    Subalgebra.algebraMap_apply]

/-- Let `Rf` and `Sf` be the localizations of `R` and of an `R`-algebra `S` at a submonoid `M` of
`R`. A subring `T` of `Sf` containing the image of `Rf` and the images of the elements of `S`
integral over `R` contains every element of `Sf` integral over `Rf`. -/
theorem IsLocalization.mem_of_isIntegral (M : Submonoid R) [IsLocalization M Rf]
    [IsLocalization (Algebra.algebraMapSubmonoid S M) Sf] {T : Subring Sf}
    (hR : ∀ b, algebraMap Rf Sf b ∈ T) (hS : ∀ y : S, IsIntegral R y → algebraMap S Sf y ∈ T)
    {x : Sf} (hx : IsIntegral Rf x) : x ∈ T := by
  obtain ⟨y, hy, m, hm, e⟩ := exists_isIntegral_mul_eq_algebraMap (S := S) M hx
  obtain ⟨u, hu⟩ := IsLocalization.map_units Rf ⟨m, hm⟩
  have hx' : x = algebraMap S Sf y * algebraMap Rf Sf ↑u⁻¹ := by
    rw [← e, IsScalarTower.algebraMap_apply R Rf Sf, ← hu, mul_assoc, ← map_mul, Units.mul_inv,
      map_one, mul_one]
  rw [hx']
  exact T.mul_mem (hS y hy) (hR _)

/-- Being integrally closed in an algebra is preserved by localizing both rings at the same
submonoid of the base: if `R` is integrally closed in `S`, then `M⁻¹R` is integrally closed in
`M⁻¹S`. It is not an instance: the submonoid `M` does not appear in the conclusion, so it
cannot be found by typeclass search. -/
theorem IsLocalization.isIntegrallyClosedIn (M : Submonoid R) [IsLocalization M Rf]
    [IsLocalization (Algebra.algebraMapSubmonoid S M) Sf] [IsIntegrallyClosedIn R S] :
    IsIntegrallyClosedIn Rf Sf := by
  rw [isIntegrallyClosedIn_iff]
  refine ⟨?_, fun {x} hx ↦ ?_⟩
  · -- `Algebra.algebraMapSubmonoid S M` is defined as `M.map (algebraMap R S)`, the form that
    -- `IsLocalization.algebraMap_eq_map_map_submonoid` expects.
    have : IsLocalization (M.map (algebraMap R S)) Sf :=
      ‹IsLocalization (Algebra.algebraMapSubmonoid S M) Sf›
    rw [IsLocalization.algebraMap_eq_map_map_submonoid M S Rf Sf]
    exact IsLocalization.map_injective_of_injective (M := M) (g := algebraMap R S) Rf Sf
      (isIntegrallyClosedIn_iff.mp ‹IsIntegrallyClosedIn R S›).1
  · obtain ⟨y, hy, m, hm, e⟩ := exists_isIntegral_mul_eq_algebraMap (S := S) M hx
    obtain ⟨r, rfl⟩ := IsIntegrallyClosedIn.isIntegral_iff.mp hy
    refine ⟨IsLocalization.mk' Rf r ⟨m, hm⟩, ?_⟩
    have hu : IsUnit (algebraMap R Sf m) := by
      rw [IsScalarTower.algebraMap_apply R S Sf]
      exact IsLocalization.map_units Sf
        (⟨algebraMap R S m, Algebra.mem_algebraMapSubmonoid_of_mem (⟨m, hm⟩ : M)⟩ :
          Algebra.algebraMapSubmonoid S M)
    refine (hu.mul_left_inj).mp ?_
    have h1 := congrArg (algebraMap Rf Sf) (IsLocalization.mk'_spec Rf r (⟨m, hm⟩ : M))
    -- `e`: `x * algebraMap R Sf m = algebraMap R Sf r`
    simp only [map_mul, ← IsScalarTower.algebraMap_apply] at h1 e
    rw [h1]
    exact e.symm

end IsIntegrallyClosedIn

section SMul

variable {A R : Type*} [CommRing A] [CommRing R] [Algebra A R] (M : Submonoid A)
  (Ax Rx : Type*) [CommRing Ax] [CommRing Rx] [Algebra A Ax] [Algebra Ax Rx]
  [Algebra A Rx] [Algebra R Rx] [IsScalarTower A Ax Rx] [IsScalarTower A R Rx]
  [IsLocalization M Ax] [IsLocalization (Algebra.algebraMapSubmonoid R M) Rx]

/-- If the localization `M⁻¹R` is integral over `M⁻¹A`, every element of `R` becomes integral over
`A` after multiplication by an element of `M`. -/
theorem exists_isIntegral_smul_of_isLocalization [Algebra.IsIntegral Ax Rx] (r : R) :
    ∃ m ∈ M, IsIntegral A (m • r) := by
  obtain ⟨⟨m, hm⟩, hn⟩ := IsIntegral.exists_multiple_integral_of_isLocalization
    M (Rₘ := Ax) (algebraMap R Rx r) (Algebra.IsIntegral.isIntegral _)
  -- Descend integrality from `M⁻¹R` to `R` at the cost of another element of `M`.
  obtain ⟨m', hm', h⟩ := IsLocalization.exists_isIntegral_smul_of_isIntegral_map (Sₘ := Rx)
    M (x := m • r) <| by
      simpa [Submonoid.smul_def, Algebra.smul_def, IsScalarTower.algebraMap_apply A R Rx] using hn
  exact ⟨m' * m, mul_mem hm' hm, by rwa [mul_smul]⟩

end SMul

section IsIntegral

open scoped nonZeroDivisors

variable {B : Type*} [CommRing B] {T : Submonoid B} {E : Type*} [CommRing E] [Algebra B E]
  [IsLocalization T E]

/-- Let `P` be a submonoid of `B` with `P⁻¹B` integrally closed, and `x / t` an element of a
localization of `B` at nonzerodivisors which is integral over `B`. Then `x / t` lies in `P⁻¹B`:
there are `b ∈ B` and `u, w ∈ P` with `w b t = w u x`. For `P` the complement of a prime `q`, this
says that `x / t` lies in `B_q` when `B_q` is integrally closed. -/
theorem IsLocalization.exists_mul_eq_mul_of_isIntegral_mk' (hT : T ≤ B⁰) (x : B) (t : T)
    (hx : IsIntegral B (IsLocalization.mk' E x t)) (P : Submonoid B)
    [IsIntegrallyClosed (Localization P)] :
    ∃ b u w : B, u ∈ P ∧ w ∈ P ∧ w * (b * t) = w * (u * x) := by
  let BP := Localization P
  let K := FractionRing BP
  -- Elements of `T` stay nonzerodivisors in `P⁻¹B`, so they become units in its total ring of
  -- fractions.
  have hunit (s : T) : IsUnit (algebraMap B K s) := by
    rw [IsScalarTower.algebraMap_apply B BP K]
    exact IsLocalization.map_units K
      (⟨_, IsLocalization.nonZeroDivisors_le_comap P BP (hT s.property)⟩ : BP⁰)
  let φ : E →ₐ[B] K := IsLocalization.liftAlgHom (M := T) (f := Algebra.ofId B K) hunit
  -- The image of `x / t` in the total ring of fractions of `P⁻¹B` is integral, hence lies in
  -- `P⁻¹B`.
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := BP) (K := K)).mp
    ((hx.map φ).tower_top (A := BP))
  obtain ⟨⟨b, u⟩, rfl⟩ := IsLocalization.mk'_surjective P y
  have hxt : φ (IsLocalization.mk' E x t) * algebraMap B K t = algebraMap B K x := by
    rw [← φ.commutes, ← map_mul, IsLocalization.mk'_spec, φ.commutes]
  rw [← hy, IsScalarTower.algebraMap_apply B BP K, IsScalarTower.algebraMap_apply B BP K,
    ← map_mul, (IsFractionRing.injective BP K).eq_iff] at hxt
  have hbt : algebraMap B BP (b * t) = algebraMap B BP (u * x) := by
    rw [map_mul, map_mul, ← hxt, ← mul_assoc, mul_comm (algebraMap B BP u),
      IsLocalization.mk'_spec_mk]
  obtain ⟨w, hw⟩ := (IsLocalization.eq_iff_exists P BP).mp hbt
  exact ⟨b, u, w, u.property, w.property, hw⟩

end IsIntegral

end TauCeti

/-- **Powers of `x` carry integral fractions into `R`.** If inverting `x` in a commutative ring `R`
gives an integrally closed ring, then for every element of the total ring of fractions integral over
`R`, multiplication by some power of `x` carries it into the image of `R`. The element `x` may be a
zero divisor, so this need not exhibit a power of `x` as a denominator. -/
theorem IsLocalization.Away.exists_pow_mul_mem_range_of_isIntegral {R K : Type*} (S : Type*)
    [CommRing R] [CommRing S] [Algebra R S] [IsIntegrallyClosed S] [CommRing K] [Algebra R K]
    [IsFractionRing R K] {x : R} [IsLocalization.Away x S] {f : K} (hf : IsIntegral R f) :
    ∃ n : ℕ, algebraMap R K (x ^ n) * f ∈ (algebraMap R K).range := by
  have : IsIntegrallyClosed (Localization (.powers x)) :=
    .of_equiv (IsLocalization.algEquiv (.powers x) S (Localization (.powers x))).toRingEquiv
  obtain ⟨r, t, rfl⟩ := IsLocalization.exists_mk'_eq (nonZeroDivisors R) f
  obtain ⟨b, _, _, ⟨n, rfl⟩, ⟨m, rfl⟩, h⟩ :=
    TauCeti.IsLocalization.exists_mul_eq_mul_of_isIntegral_mk' le_rfl r t hf (.powers x)
  refine ⟨m + n, x ^ m * b, ?_⟩
  rw [IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.eq_mk'_iff_mul_eq, ← map_mul, pow_add,
    mul_assoc, mul_assoc]
  exact congrArg _ h

/-- **The integral closure in a localization is finite after localizing.** If `B` is the
localization of `A` at `M`, then the integral closure of `A` in `B`, localized at `M`, is a finite
module over `M⁻¹A`: it is generated by `1`. -/
theorem IsLocalization.finite_localizedModule_integralClosure {A B : Type*} [CommRing A]
    [CommRing B] [Algebra A B] (M : Submonoid A) [IsLocalization M B] :
    Module.Finite (Localization M) (LocalizedModule M (integralClosure A B)) := by
  let N : Submodule A (integralClosure A B) := Submodule.span A {1}
  have hloc : Submodule.localized M N = ⊤ := by
    refine Submodule.eq_top_iff'.mpr fun c ↦ ?_
    induction c using LocalizedModule.induction_on with | h c t =>
    -- Write `c = b / m` in `B`, so that `m • c = b • 1` in the integral closure.
    obtain ⟨⟨b, m⟩, hb⟩ := IsLocalization.surj M c.val
    have hbm : b • (1 : integralClosure A B) = m • c := Subtype.ext <| by
      simp only [Submonoid.smul_def, Algebra.smul_def, mul_one, Subalgebra.coe_mul,
        Subalgebra.coe_algebraMap]
      rw [← hb, mul_comm c.val]
    refine ⟨_, Submodule.mem_span_singleton.mpr ⟨b, rfl⟩, m * t, ?_⟩
    rw [← IsLocalizedModule.mk_eq_mk', hbm]
    exact LocalizedModule.mk_cancel_common_left m t c
  exact ⟨hloc ▸ Submodule.localized'_fg _ _ _ (Submodule.fg_span_singleton 1)⟩


/-- **Clearing denominators in integral dependence.** Let `K` be the fraction ring of `R`. If `z`
is integral over `K[σ]` along `f`, it is a root, along `R[σ] → K[σ] → A`, of a polynomial over
`R[σ]` whose leading coefficient is a nonzerodivisor of `R`. -/
theorem RingHom.IsIntegralElem.exists_leadingCoeff_eq_C_eval₂_eq_zero {σ R K A : Type*}
    [CommRing R] [CommRing K] [Algebra R K] [IsFractionRing R K] [CommRing A]
    {f : MvPolynomial σ K →+* A} {z : A} (hz : f.IsIntegralElem z) :
    ∃ (Q : Polynomial (MvPolynomial σ R)) (c : R), c ∈ nonZeroDivisors R ∧
      Q.leadingCoeff = MvPolynomial.C c ∧
      Q.eval₂ (f.comp (MvPolynomial.map (algebraMap R K))) z = 0 := by
  let := MvPolynomial.algebraMvPolynomial (σ := σ) (R := R) (S := K)
  obtain ⟨P, hP, hPz⟩ := hz
  let N := (nonZeroDivisors R).map (MvPolynomial.C : R →+* MvPolynomial σ R)
  have hinj : Function.Injective (algebraMap (MvPolynomial σ R) (MvPolynomial σ K)) := by
    rw [MvPolynomial.algebraMap_def]
    exact MvPolynomial.map_injective _ (IsFractionRing.injective R K)
  obtain ⟨b, hb, hQ⟩ := IsLocalization.integerNormalization_spec N P
  obtain ⟨c, hc, rfl⟩ := Submonoid.mem_map.mp hb
  refine ⟨IsLocalization.integerNormalization N P, c, hc, hinj ?_, ?_⟩
  · rw [← Polynomial.leadingCoeff_map_of_injective hinj, hQ, ← algebraMap_smul (MvPolynomial σ K),
      Polynomial.smul_eq_C_mul, Polynomial.leadingCoeff_mul_monic hP, Polynomial.leadingCoeff_C]
  · rw [← MvPolynomial.algebraMap_def]
    exact IsLocalization.integerNormalization_eval₂_eq_zero N f P hPz

/-- An element of a ring `S` is algebraic over a commutative ring `R` iff it is algebraic over a
localization `K` of `R` at a submonoid `M` of nonzerodivisors.

The proof adapts Mathlib's `IsFractionRing.isAlgebraic_iff`
(`Mathlib/RingTheory/Localization/Integral.lean`) from fraction fields of domains to localizations
at nonzerodivisors of arbitrary commutative rings. -/
theorem IsLocalization.isAlgebraic_iff {R : Type*} [CommRing R] (M : Submonoid R) (K : Type*)
    {S : Type*} [CommRing K] [Algebra R K] [IsLocalization M K] (hM : M ≤ nonZeroDivisors R)
    [Ring S] [Algebra R S] [Algebra K S] [IsScalarTower R K S] {x : S} :
    IsAlgebraic R x ↔ IsAlgebraic K x := by
  refine ⟨fun h ↦ h.extendScalars (IsLocalization.injective K hM), ?_⟩
  rintro ⟨p, hp, px⟩
  obtain ⟨b, hb, hbp⟩ := IsLocalization.integerNormalization_spec M p
  refine ⟨IsLocalization.integerNormalization M p, fun h ↦ hp ?_, ?_⟩
  · rw [h, Polynomial.map_zero, ← IsScalarTower.algebraMap_smul K] at hbp
    have hu : IsUnit (algebraMap R K b) := IsLocalization.map_units K ⟨b, hb⟩
    exact hu.smul_left_cancel.mp (by simpa using hbp.symm)
  · rw [← Polynomial.aeval_map_algebraMap K, hbp, ← IsScalarTower.algebraMap_smul K,
      map_smul, px, smul_zero]

/-- An element of a ring `S` is algebraic over a commutative ring `R` iff it is algebraic over its
total ring of fractions `K`. This generalizes Mathlib's `IsFractionRing.isAlgebraic_iff`
(`Mathlib/RingTheory/Localization/Integral.lean`) from fraction fields of domains to total rings of
fractions of arbitrary commutative rings. -/
theorem IsFractionRing.isAlgebraic_iff_of_commRing (R K : Type*) {S : Type*}
    [CommRing R] [CommRing K] [Algebra R K] [IsFractionRing R K]
    [Ring S] [Algebra R S] [Algebra K S] [IsScalarTower R K S] {x : S} :
    IsAlgebraic R x ↔ IsAlgebraic K x :=
  IsLocalization.isAlgebraic_iff (nonZeroDivisors R) K le_rfl

end
