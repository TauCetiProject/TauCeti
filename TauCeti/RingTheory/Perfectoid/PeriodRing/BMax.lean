/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.PeriodRing.PeriodLine
import TauCeti.Algebra.Group.Action.MulDistribMulAction

/-!
# The maximal period ring `B_max`

Let `R` be a `p`-adically complete ring in which `p` is not a unit. The ring `B_max` is the
localization of `B⁺_max` at the nonzero elements of the cyclotomic period line. This file extends to
`B_max` the structure of `B⁺_max`: functoriality in `R`, Frobenius, and the action of a group acting
on `R`.

Frobenius multiplies the period line by `p`, and a group acting on `R` permutes the nonzero elements
of the line. So Frobenius and the action are defined for every `R`. The map induced by a ring
homomorphism `R → S` needs the hypothesis that nonzero periods go to nonzero periods.

If `R` is a domain with principal `ker θ`, then `B⁺_max` embeds in `B_max`, and `B_max` is
`B⁺_max[1/t]` for every nonzero element `t` of the period line, for instance for `t = log [ε]` with
`ε` a primitive compatible system of `p`-power roots of unity.

## Main definitions

* `BMax.map p f hf`: the map induced by `f : R →+* S`.
* `BMax.frobenius p R`: the Frobenius endomorphism.
* `BMax.instMulSemiringAction`: the action of a group acting on `R`.
* `BMax.mulSemiringActionComp`: the action of a monoid through a homomorphism to such a group.
* `BMax.equivAway`: the presentation `B_max ≃ B⁺_max[1/t]`.
* `BMax.frobeniusPowMapMonoidHom`: the action of `ℕ × G` by the operators `φ ^ n ∘ g`.
* `BMax.periodUnit`: a nonzero element of the period line, as a unit of `B_max`.

## Main results

* `BMax.isLocalization_away`, `BMax.algebraMap_injective`: `B_max = B⁺_max[1/t]`, and `B⁺_max`
  embeds in it.
* `BMax.isUnit_algebraMap_frobenius`, `BMax.isUnit_algebraMap_smul`: the images of a nonzero period
  under Frobenius and under the action are units of `B_max`.
* `BMax.eq_map`, `BMax.eq_frobenius`, `BMax.toRingHom_eq_of_algebraMap`: uniqueness.
* `BMax.frobenius_smul`: Frobenius commutes with the action.
* `BMax.smul_periodUnit_zpow`, `BMax.zpow_smul_smul_periodUnit_zpow_neg`: the action on powers of a
  period.

## Provenance

The action corresponds to `New.Period.actBmax` in
`src/Lib/PadicHodge/PeriodRings/CrystallineRings.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC), descending from `grh-lean`, https://github.com/lsernau/grh-lean. The
composition formula `BMax.frobenius_pow_comp_smul_comp` adapts the scalar part of
`New.Period.linearFrob_mul` in `src/Lib/PadicHodge/Crystalline/Regularity.lean` of the same
repository.

## References

* J.-M. Fontaine, *Le corps des périodes p-adiques*, Astérisque **223** (1994), §2.3.
* P. Colmez, *Théorie d'Iwasawa des représentations de de Rham d'un corps local*, Ann. of Math.
  **148** (1998), §III.2.
-/

public noncomputable section

open _root_.WittVector

open scoped TauCeti.Perfectoid.ACris

namespace TauCeti.Perfectoid.Canonical.BMax

variable (p : ℕ) [Fact p.Prime] {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
  [Fact ¬IsUnit (p : R)] [IsAdicComplete (Ideal.span {(p : R)}) R]
  [Fact ¬IsUnit (p : S)] [IsAdicComplete (Ideal.span {(p : S)}) S]
  [Fact ¬IsUnit (p : T)] [IsAdicComplete (Ideal.span {(p : T)}) T]

variable {p} in
/-- The nonzero elements of the period line of `B⁺_max` are units of `B_max`. -/
theorem isUnit_algebraMap {x : BMaxPlus p R} (hx : x ∈ BMaxPlus.periodLine p R) (h0 : x ≠ 0) :
    IsUnit (algebraMap (BMaxPlus p R) (BMax p R) x) :=
  IsLocalization.isUnit_algebraMap_of_mem_of_ne_zero (BMax p R) hx h0

section Domain

variable [IsDomain R] (h : (RingHom.ker (fontaineTheta R p)).IsPrincipal)

include h

/-- Let `R` be a domain such that the kernel of Fontaine's map is principal, and let `t` be any
nonzero element of the period line of `B⁺_max`. Then `B_max` is the localization of `B⁺_max` away
from `t`. -/
theorem isLocalization_away {t : BMaxPlus p R} (ht : t ∈ BMaxPlus.periodLine p R) (h0 : t ≠ 0) :
    IsLocalization.Away t (BMax p R) :=
  (IsLocalization.nonzeroClosure_iff_away (BMaxPlus.finrank_periodLine_of_mem p h ht h0) ht h0
    (BMax p R)).mp inferInstance

/-- The presentation `B_max ≃ B⁺_max[1/t]` attached to a nonzero element `t` of the period line of
`B⁺_max`, for a domain `R` such that the kernel of Fontaine's map is principal.

This serves TauCetiRoadmap, `PadicPeriodRings/README.md`, §5.2 at `ece7efb69`: "supply
`BMax≃BMaxPlus[1/t]` for every chosen Tate basis as a presentation." -/
def equivAway {t : BMaxPlus p R} (ht : t ∈ BMaxPlus.periodLine p R) (h0 : t ≠ 0) :
    BMax p R ≃ₐ[BMaxPlus p R] Localization.Away t :=
  IsLocalization.nonzeroClosureEquivAway (BMaxPlus.finrank_periodLine_of_mem p h ht h0) ht h0
    (BMax p R) (Localization.Away t)

/-- If `R` is a domain such that the kernel of Fontaine's map is principal, `B⁺_max` embeds in
`B_max`. -/
theorem algebraMap_injective : Function.Injective (algebraMap (BMaxPlus p R) (BMax p R)) :=
  IsLocalization.injective _ (BMaxPlus.nonzeroClosure_periodLine_le_nonZeroDivisors p h)

/-- If `R` is a domain such that the kernel of Fontaine's map is principal, `B_max` is not the zero
ring. -/
theorem nontrivial : Nontrivial (BMax p R) :=
  -- `B⁺_max` maps to `B⁺_cris`, which is never zero
  have : Nontrivial (BMaxPlus p R) := (frobeniusToBCrisPlus p R).toRingHom.domain_nontrivial
  (algebraMap_injective p h).nontrivial

end Domain

section Map

/-- The map `B_max(R) → B_max(S)` induced by a ring homomorphism `f : R →+* S`, if the map
`B⁺_max(R) → B⁺_max(S)` sends nonzero elements of the period line to nonzero elements. This holds
for an isomorphism `f` (`BMaxPlus.mapsTo_map_periodLine`), and for an injective `f` if `S` is a
domain with principal `ker θ` (`BMaxPlus.mapsTo_map_periodLine_of_injective`).

This serves TauCetiRoadmap, `PadicPeriodRings/README.md`, §5.2 at `ece7efb69`: "Require
compatibility of these localizations with `BCris→BMax`, Frobenius, Galois, topology and
filtration". -/
def map (f : R →+* S) (hf : Set.MapsTo (BMaxPlus.map p f)
    {x | x ∈ BMaxPlus.periodLine p R ∧ x ≠ 0} {y | y ∈ BMaxPlus.periodLine p S ∧ y ≠ 0}) :
    BMax p R →ₐ[ℚ_[p]] BMax p S :=
  Localization.nonzeroClosureMap (BMaxPlus.map p f) hf

variable (f : R →+* S) (hf : Set.MapsTo (BMaxPlus.map p f)
  {x | x ∈ BMaxPlus.periodLine p R ∧ x ≠ 0} {y | y ∈ BMaxPlus.periodLine p S ∧ y ≠ 0})

/-- The map induced by `f` on `B_max` is the localization of the map induced on `B⁺_max`. -/
theorem map_def : map p f hf = Localization.nonzeroClosureMap (BMaxPlus.map p f) hf := (rfl)

/-- The induced map extends the map of the plus rings. This is not a simp lemma, because `simp`
times out on its left-hand side while searching for unrelated instances. -/
theorem map_algebraMap (x : BMaxPlus p R) :
    map p f hf (algebraMap (BMaxPlus p R) (BMax p R) x) =
      algebraMap (BMaxPlus p S) (BMax p S) (BMaxPlus.map p f x) :=
  Localization.nonzeroClosureMap_algebraMap ..

@[simp]
theorem map_algebraMap_wittVector (w : WittVector p (PreTilt R p)) :
    map p f hf (algebraMap (WittVector p (PreTilt R p)) (BMax p R) w) =
      algebraMap (WittVector p (PreTilt S p)) (BMax p S) (WittVector.map (PreTilt.map p f) w) := by
  rw [IsScalarTower.algebraMap_apply _ (BMaxPlus p R), map_algebraMap,
    BMaxPlus.map_algebraMap_wittVector, ← IsScalarTower.algebraMap_apply]

/-- `map p f hf` is the only ring homomorphism which extends the map induced by `f` on
`B⁺_max`. -/
theorem eq_map {g : BMax p R →+* BMax p S}
    (hg : ∀ x, g (algebraMap (BMaxPlus p R) (BMax p R) x) =
      algebraMap (BMaxPlus p S) (BMax p S) (BMaxPlus.map p f x)) : g = map p f hf :=
  Localization.eq_nonzeroClosureMap _ hf hg

@[simp]
theorem map_id (h : Set.MapsTo (BMaxPlus.map p (RingHom.id R))
    {x | x ∈ BMaxPlus.periodLine p R ∧ x ≠ 0} {y | y ∈ BMaxPlus.periodLine p R ∧ y ≠ 0}) :
    map p (RingHom.id R) h = AlgHom.id ℚ_[p] (BMax p R) :=
  AlgHom.toRingHom_injective (eq_map p (RingHom.id R) h (g := RingHom.id _) fun _ ↦ by simp).symm

theorem map_comp (g : S →+* T) (hg : Set.MapsTo (BMaxPlus.map p g)
    {x | x ∈ BMaxPlus.periodLine p S ∧ x ≠ 0} {y | y ∈ BMaxPlus.periodLine p T ∧ y ≠ 0})
    (hgf : Set.MapsTo (BMaxPlus.map p (g.comp f))
      {x | x ∈ BMaxPlus.periodLine p R ∧ x ≠ 0} {y | y ∈ BMaxPlus.periodLine p T ∧ y ≠ 0}) :
    map p (g.comp f) hgf = (map p g hg).comp (map p f hf) :=
  AlgHom.ext fun x ↦ (Localization.nonzeroClosureMap_apply_eq hf hg hgf
    (fun a ↦ by rw [BMaxPlus.map_comp, AlgHom.comp_apply]) x).symm

/-- If `S` is a domain with principal `ker θ`, the map `B_max(R) → B_max(S)` is injective as soon
as `B⁺_max(R) → B⁺_max(S)` is. -/
theorem map_injective [IsDomain S] (h : (RingHom.ker (fontaineTheta S p)).IsPrincipal)
    (hinj : Function.Injective (BMaxPlus.map p f)) : Function.Injective (map p f hf) :=
  Localization.nonzeroClosureMap_injective hf hinj
    (BMaxPlus.nonzeroClosure_periodLine_le_nonZeroDivisors p h)

end Map

section Frobenius

variable (R) in
/-- The Frobenius endomorphism of `B_max`. It extends the Frobenius of `B⁺_max`, which multiplies
the period line by `p`. No hypothesis on `R` is needed.

This serves TauCetiRoadmap, `PadicPeriodRings/README.md`, §5.2 at `ece7efb69`: "Require
compatibility of these localizations with `BCris→BMax`, Frobenius, Galois, topology and
filtration". -/
def frobenius : BMax p R →ₐ[ℚ_[p]] BMax p R :=
  Localization.nonzeroClosureMap (BMaxPlus.frobenius p R) BMaxPlus.mapsTo_frobenius_periodLine

variable (R) in
/-- The Frobenius of `B_max` is the localization of the Frobenius of `B⁺_max`. -/
theorem frobenius_def : frobenius p R = Localization.nonzeroClosureMap (BMaxPlus.frobenius p R)
    BMaxPlus.mapsTo_frobenius_periodLine := (rfl)

@[simp]
theorem frobenius_algebraMap (x : BMaxPlus p R) :
    frobenius p R (algebraMap (BMaxPlus p R) (BMax p R) x) =
      algebraMap (BMaxPlus p R) (BMax p R) (BMaxPlus.frobenius p R x) :=
  Localization.nonzeroClosureMap_algebraMap ..

/-- The Frobenius of `B_max` extends the Witt vector Frobenius. -/
@[simp]
theorem frobenius_algebraMap_wittVector (w : WittVector p (PreTilt R p)) :
    frobenius p R (algebraMap (WittVector p (PreTilt R p)) (BMax p R) w) =
      algebraMap (WittVector p (PreTilt R p)) (BMax p R) (WittVector.frobenius w) := by
  rw [IsScalarTower.algebraMap_apply _ (BMaxPlus p R), frobenius_algebraMap,
    BMaxPlus.frobenius_algebraMap_wittVector, ← IsScalarTower.algebraMap_apply]

/-- The iterates of the Frobenius of `B_max` extend those of the Witt vector Frobenius. -/
@[simp]
theorem iterate_frobenius_algebraMap_wittVector (k : ℕ) (w : WittVector p (PreTilt R p)) :
    (frobenius p R)^[k] (algebraMap (WittVector p (PreTilt R p)) (BMax p R) w) =
      algebraMap (WittVector p (PreTilt R p)) (BMax p R) (WittVector.frobenius^[k] w) :=
  (Function.Semiconj.iterate_right (fun x ↦ (frobenius_algebraMap_wittVector p x).symm) k w).symm

/-- The Frobenius of `B_max` is the only ring endomorphism which extends the Frobenius of
`B⁺_max`. -/
theorem eq_frobenius {g : BMax p R →+* BMax p R}
    (hg : ∀ x, g (algebraMap (BMaxPlus p R) (BMax p R) x) =
      algebraMap (BMaxPlus p R) (BMax p R) (BMaxPlus.frobenius p R x)) : g = frobenius p R :=
  Localization.eq_nonzeroClosureMap _ BMaxPlus.mapsTo_frobenius_periodLine hg

/-- The Frobenius of `B_max` multiplies the periods by `p`. -/
theorem frobenius_eq_of_mem_periodLine {x : BMaxPlus p R} (hx : x ∈ BMaxPlus.periodLine p R) :
    frobenius p R (algebraMap (BMaxPlus p R) (BMax p R) x) =
      p * algebraMap (BMaxPlus p R) (BMax p R) x := by
  rw [frobenius_algebraMap, BMaxPlus.frobenius_eq_of_mem_periodLine p hx, map_mul, map_natCast]

variable {p} in
/-- The Frobenius of `B⁺_max` sends the nonzero elements of the period line to units of
`B_max`. -/
theorem isUnit_algebraMap_frobenius {x : BMaxPlus p R} (hx : x ∈ BMaxPlus.periodLine p R)
    (h0 : x ≠ 0) : IsUnit (algebraMap (BMaxPlus p R) (BMax p R) (BMaxPlus.frobenius p R x)) :=
  have h := BMaxPlus.mapsTo_frobenius_periodLine ⟨hx, h0⟩
  isUnit_algebraMap h.1 h.2

/-- The Frobenius of `B_max` is natural in the ring. -/
theorem frobenius_map (f : R →+* S) (hf : Set.MapsTo (BMaxPlus.map p f)
    {x | x ∈ BMaxPlus.periodLine p R ∧ x ≠ 0} {y | y ∈ BMaxPlus.periodLine p S ∧ y ≠ 0})
    (x : BMax p R) : frobenius p S (map p f hf x) = map p f hf (frobenius p R x) :=
  Localization.nonzeroClosureMap_comm hf BMaxPlus.mapsTo_frobenius_periodLine
    BMaxPlus.mapsTo_frobenius_periodLine hf (BMaxPlus.frobenius_map p f) x

end Frobenius

section Action

variable {G H : Type*} [Group G] [MulSemiringAction G R] [Group H] [MulSemiringAction H S]

/-- An element `g` of a group acting on `R` acts on `B_max(R)` by the map induced by `r ↦ g • r`.
It permutes the nonzero elements of the period line, so nothing is assumed about `R`. For a monoid
the map induced by `r ↦ g • r` need not extend to `B_max`.

This is a separate instance because otherwise the search for `SMul G (BMax p R)` first tries the
algebra structures of the localization and of the completion.

This serves TauCetiRoadmap, `PadicPeriodRings/README.md`, §5.2 at `ece7efb69`: "Require
compatibility of these localizations with `BCris→BMax`, Frobenius, Galois, topology and
filtration". -/
instance instSMul : SMul G (BMax p R) where
  smul g := map p (MulSemiringAction.toRingHom G R g) (BMaxPlus.mapsTo_smul_periodLine g)

variable {p}

theorem smul_def (g : G) (x : BMax p R) :
    g • x = map p (MulSemiringAction.toRingHom G R g) (BMaxPlus.mapsTo_smul_periodLine g) x :=
  (rfl)

theorem smul_algebraMap (g : G) (x : BMaxPlus p R) :
    g • algebraMap (BMaxPlus p R) (BMax p R) x = algebraMap (BMaxPlus p R) (BMax p R) (g • x) :=
  map_algebraMap ..

/-- A group acting on `R` by ring automorphisms acts on `B_max(R)` by functoriality. -/
instance instMulSemiringAction : MulSemiringAction G (BMax p R) where
  one_smul x := by
    refine RingHom.congr_fun (eq_map p (MulSemiringAction.toRingHom G R 1)
      (BMaxPlus.mapsTo_smul_periodLine 1) (g := RingHom.id _) fun x ↦ ?_).symm x
    rw [RingHom.id_apply, ← BMaxPlus.smul_def, one_smul]
  mul_smul g h x := by
    rw [smul_def, smul_def, smul_def, map_def, map_def, map_def]
    exact (Localization.nonzeroClosureMap_apply_eq (BMaxPlus.mapsTo_smul_periodLine h)
      (BMaxPlus.mapsTo_smul_periodLine g) (BMaxPlus.mapsTo_smul_periodLine (g * h))
      (fun a ↦ (mul_smul g h a).symm) x).symm
  smul_zero _ := map_zero _
  smul_add _ := map_add _
  smul_one _ := map_one _
  smul_mul _ := map_mul _

/-- On the Witt vectors, the action on `B_max` is the map induced by the action on `R`. -/
theorem smul_algebraMap_wittVector (g : G) (w : WittVector p (PreTilt R p)) :
    g • algebraMap (WittVector p (PreTilt R p)) (BMax p R) w =
      algebraMap (WittVector p (PreTilt R p)) (BMax p R)
        (WittVector.map (PreTilt.map p (MulSemiringAction.toRingHom G R g)) w) :=
  map_algebraMap_wittVector ..

instance : SMulDistribClass G (BMaxPlus p R) (BMax p R) :=
  ⟨fun g a x ↦ by simp only [Algebra.smul_def, smul_mul', smul_algebraMap]⟩

instance : SMulCommClass G ℚ_[p] (BMax p R) :=
  ⟨fun g c x ↦ by simp only [smul_def, map_smul]⟩

instance : SMulCommClass G ℤ_[p] (BMax p R) :=
  ⟨fun g c x ↦ by simp only [← algebraMap_smul ℚ_[p] c, smul_comm g]⟩

variable (p) in
/-- An action of `G` on `B_max(R)` by ring endomorphisms which extends the action on `B⁺_max(R)`
is the given one. -/
theorem toRingHom_eq_of_algebraMap (ρ : G →* (BMax p R →+* BMax p R))
    (hρ : ∀ (g : G) (x : BMaxPlus p R), ρ g (algebraMap (BMaxPlus p R) (BMax p R) x) =
      algebraMap (BMaxPlus p R) (BMax p R) (g • x)) (g : G) (x : BMax p R) : ρ g x = g • x :=
  RingHom.congr_fun (eq_map p _ (BMaxPlus.mapsTo_smul_periodLine g) (hρ g)) x

/-- The action of `g` on a fraction `x / s` of `B_max` is the element `v` with `g x = (g s) v`. -/
theorem smul_mk'_eq_iff (g : G) (x : BMaxPlus p R) (s : (BMaxPlus.periodLine p R).nonzeroClosure)
    (v : BMax p R) :
    g • IsLocalization.mk' (BMax p R) x s = v ↔ algebraMap (BMaxPlus p R) (BMax p R) (g • x) =
      algebraMap (BMaxPlus p R) (BMax p R) (g • (s : BMaxPlus p R)) * v := by
  have hs := (IsLocalization.map_units (BMax p R) s).map (MulSemiringAction.toRingHom G _ g)
  rw [MulSemiringAction.toRingHom_apply, smul_algebraMap] at hs
  rw [← hs.mul_right_inj, ← smul_algebraMap g (s : BMaxPlus p R), ← smul_mul',
    IsLocalization.mul_mk'_eq_mk'_of_mul, mul_comm, IsLocalization.mk'_mul_cancel_right,
    smul_algebraMap]

/-- An element of a group acting on `R` sends the nonzero elements of the period line of `B⁺_max`
to units of `B_max`. -/
theorem isUnit_algebraMap_smul (g : G) {x : BMaxPlus p R} (hx : x ∈ BMaxPlus.periodLine p R)
    (h0 : x ≠ 0) : IsUnit (algebraMap (BMaxPlus p R) (BMax p R) (g • x)) :=
  have h := BMaxPlus.mapsTo_smul_periodLine g ⟨hx, h0⟩
  isUnit_algebraMap h.1 h.2

/-- A ring homomorphism which intertwines actions on `R` and `S` induces a map which intertwines the
actions on `B_max(R)` and `B_max(S)`. -/
theorem map_smul_of_map_smul {f : R →+* S} (hf : Set.MapsTo (BMaxPlus.map p f)
    {x | x ∈ BMaxPlus.periodLine p R ∧ x ≠ 0} {y | y ∈ BMaxPlus.periodLine p S ∧ y ≠ 0})
    {g : G} {h : H} (hgh : ∀ r, f (g • r) = h • f r) (x : BMax p R) :
    map p f hf (g • x) = h • map p f hf x :=
  Localization.nonzeroClosureMap_comm (BMaxPlus.mapsTo_smul_periodLine g) hf hf
    (BMaxPlus.mapsTo_smul_periodLine h) (BMaxPlus.map_smul_of_map_smul hgh) x

/-- The Frobenius of `B_max` commutes with the action. -/
@[simp]
theorem frobenius_smul (g : G) (x : BMax p R) : frobenius p R (g • x) = g • frobenius p R x :=
  frobenius_map p _ _ x

end Action

section ActionComp

variable (R) {G Γ : Type*} [Group G] [MulSemiringAction G R] [Monoid Γ] (j : Γ →* G)

/-- The action on `B_max(R)` of a monoid `Γ` through a homomorphism `j` to a group acting on `R`: an
element `γ` acts as `j γ`.

This is `MulSemiringAction.compHom`, named so that two copies of it over a concrete ring are
compared through their arguments, without unfolding the semiring structure of `B_max`. -/
@[expose, instance_reducible]
def mulSemiringActionComp : MulSemiringAction Γ (BMax p R) :=
  MulSemiringAction.compHom (BMax p R) j

/-- In the action through `j`, an element `γ` acts as `j γ`. -/
theorem mulSemiringActionComp_smul_def (γ : Γ) (x : BMax p R) :
    letI := mulSemiringActionComp p R j
    γ • x = j γ • x :=
  rfl

/-- The action through `j` is `ℤ_p`-linear. -/
theorem smulCommClass_mulSemiringActionComp :
    letI := mulSemiringActionComp p R j
    SMulCommClass Γ ℤ_[p] (BMax p R) :=
  SMul.comp.smulCommClass j

end ActionComp

section FrobeniusPow

variable {G : Type*} [Group G] [MulSemiringAction G R]

/-- The action of `ℕ × G` attached to an endomorphism of a ring which commutes with an action
of `G`. -/
private def powMonoidHom {B : Type*} [Semiring B] [MulSemiringAction G B] (f : B →+* B)
    (hf : ∀ (g : G) (x : B), f (g • x) = g • f x) : Multiplicative ℕ × G →* (B →+* B) :=
  MonoidHom.noncommCoprod (powersHom _ f)
    { toFun := MulSemiringAction.toRingHom G B
      map_one' := RingHom.ext (one_smul G)
      map_mul' := fun g h ↦ RingHom.ext (mul_smul g h) } fun n g ↦ by
    rw [powersHom_apply]
    exact Commute.pow_left (RingHom.ext (hf g)) n.toAdd

private theorem powMonoidHom_apply {B : Type*} [Semiring B] [MulSemiringAction G B] (f : B →+* B)
    (hf : ∀ (g : G) (x : B), f (g • x) = g • f x) (x : Multiplicative ℕ × G) (y : B) :
    powMonoidHom f hf x y = f^[x.1.toAdd] (x.2 • y) := by
  rw [powMonoidHom, MonoidHom.noncommCoprod_apply, RingHom.coe_mul, Function.comp_apply,
    powersHom_apply, RingHom.coe_pow]
  rfl

variable (R G) in
/-- **The action of `ℕ × G` on `B_max`**: the monoid `ℕ × G`, with `ℕ` written multiplicatively,
acts on `B_max` by ring endomorphisms, `(n, g)` acting by `φ ^ n ∘ g` with `φ` the Frobenius. This
is an action because `φ` commutes with the action of `G`. -/
def frobeniusPowMapMonoidHom : Multiplicative ℕ × G →* (BMax p R →+* BMax p R) :=
  powMonoidHom (frobenius p R : BMax p R →+* BMax p R) frobenius_smul

/-- `(n, g) ∈ ℕ × G` acts on `B_max` by `φ ^ n ∘ g`. -/
@[simp]
theorem frobeniusPowMapMonoidHom_apply (x : Multiplicative ℕ × G) (y : BMax p R) :
    frobeniusPowMapMonoidHom p R G x y = (frobenius p R)^[x.1.toAdd] (x.2 • y) :=
  powMonoidHom_apply ..

/-- The operators given by a group element followed by a Frobenius power compose by multiplying the
group elements and adding the Frobenius exponents. -/
theorem frobenius_pow_comp_smul_comp (s t : G) (m n : ℕ) (y : BMax p R) :
    (frobenius p R)^[m] (s • (frobenius p R)^[n] (t • y)) =
      (frobenius p R)^[m + n] ((s * t) • y) := by
  simpa using RingHom.congr_fun
    (map_mul (frobeniusPowMapMonoidHom p R G) (.ofAdd m, s) (.ofAdd n, t)).symm y

end FrobeniusPow

section PeriodUnit

variable {p} {t : BMaxPlus p R} (ht : t ∈ BMaxPlus.periodLine p R) (h0 : t ≠ 0)

/-- A nonzero element of the period line of `B⁺_max`, as a unit of `B_max`. -/
def periodUnit : (BMax p R)ˣ := (isUnit_algebraMap ht h0).unit

@[simp]
theorem coe_periodUnit :
    (periodUnit ht h0 : BMax p R) = algebraMap (BMaxPlus p R) (BMax p R) t := (rfl)

variable {G : Type*} [Group G] [MulSemiringAction G R] {g : G} {a : ℤ_[p]ˣ}
  (ha : g • t = (a : ℤ_[p]) • t)

include ha

/-- If `g` multiplies the period `t` by `a ∈ ℤ_pˣ`, then it multiplies `t ^ c` by `a ^ c` for
`c : ℤ`. -/
theorem smul_periodUnit_zpow (c : ℤ) :
    g • ((periodUnit ht h0 ^ c : (BMax p R)ˣ) : BMax p R) =
      ((a ^ c : ℤ_[p]ˣ) : ℤ_[p]) • ((periodUnit ht h0 ^ c : (BMax p R)ˣ) : BMax p R) := by
  have h : g • (periodUnit ht h0 : BMax p R) =
      (algebraMap ℤ_[p] (BMax p R)).toMonoidHom a * periodUnit ht h0 := by
    rw [coe_periodUnit, smul_algebraMap, ha, ← algebraMap_smul (BMaxPlus p R) (a : ℤ_[p]) t,
      smul_eq_mul, map_mul, ← IsScalarTower.algebraMap_apply]
    rfl
  rw [Algebra.smul_def]
  exact TauCeti.smul_val_zpow_eq_map_zpow_mul (G := G) (u := a) (t := periodUnit ht h0)
    (algebraMap ℤ_[p] (BMax p R)).toMonoidHom h c

/-- If `g` multiplies the period `t` by `a ∈ ℤ_pˣ`, then `a ^ c • g (t ^ (-c)) = t ^ (-c)`. -/
theorem zpow_smul_smul_periodUnit_zpow_neg (c : ℤ) :
    ((a ^ c : ℤ_[p]ˣ) : ℤ_[p]) • g • ((periodUnit ht h0 ^ (-c) : (BMax p R)ˣ) : BMax p R) =
      ((periodUnit ht h0 ^ (-c) : (BMax p R)ˣ) : BMax p R) := by
  rw [smul_periodUnit_zpow ht h0 ha, smul_smul, ← Units.val_mul, ← zpow_add, add_neg_cancel,
    zpow_zero, Units.val_one, one_smul]

end PeriodUnit

end TauCeti.Perfectoid.Canonical.BMax
