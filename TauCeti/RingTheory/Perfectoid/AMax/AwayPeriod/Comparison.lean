/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.PeriodRing.ChangeOfRing
public import TauCeti.RingTheory.Perfectoid.ACris.AwayPeriod
public import TauCeti.RingTheory.Perfectoid.AMax.AwayPeriod.Action
public import TauCeti.RingTheory.Perfectoid.AMax.Galois

/-!
# Comparing `B⁺_cris[1/t]` with `B_max`

Let `t = log[ε]` be the cyclotomic period of `B⁺_cris` (`TauCeti.Perfectoid.bCrisPlusPeriod`). This
file compares the localization `B⁺_cris[1/t]` (`TauCeti.Perfectoid.BCrisAwayPeriod`), the
presentation of `B_cris` attached to `t`, with `B_max = B⁺_max[1/t]`
(`TauCeti.Perfectoid.BMaxAwayPeriod`).

The comparison map `ι : B⁺_cris[1/t] → B_max` and the Frobenius factorization
`ψ : B_max → B⁺_cris[1/t]` (`TauCeti.Perfectoid.frobeniusToBCrisAway`) are maps of `ℚ_p`-algebras.
Since `ι ∘ ψ` and `ψ ∘ ι` are the Frobenius endomorphisms, `φ(B_max) ⊆ ι(B⁺_cris[1/t])`; the
injectivity of `ι` is neither proved nor used here.

Let a monoid `G` act on a `p`-adically complete untilt `O` such that the element `ξ` attached to
`ε` generates the kernel of Fontaine's map, and such that every `g` carries `t` to a unit of
`B⁺_cris[1/t]`. Then `G` acts on `B⁺_cris[1/t]` and on `B_max`, the action commutes with
Frobenius, and `ι` and `ψ` are equivariant. Consequently, for a `ℚ_p`-linear action of a monoid
`Γ` on `V` and the actions on the period rings through a homomorphism `j : Γ →* G`, the comparison
map `B ⊗ (B ⊗ V)^Γ → B ⊗ V` is surjective for `B = B⁺_cris[1/t]` if and only if it is for
`B = B_max`. This is the surjectivity half of the maximal-period criterion for crystalline
representations; the injectivity of the crystalline comparison map is a separate statement. No
finiteness or continuity is assumed of `V`. The hypotheses hold for the Galois group of a field
`K` between `ℚ_p` and `PadicAlgCl p` acting on `O = 𝓞_ℂ_[p]`, when `ε` is a compatible system of
primitive `p`-power roots of unity.

## Main definitions

* `TauCeti.Perfectoid.toBMaxAwayPeriod`, `TauCeti.Perfectoid.frobeniusToBCrisAwayPeriod`: the maps
  `ι` and `ψ` as maps of `ℚ_p`-algebras.

## Main results

* `TauCeti.Perfectoid.toBMaxPlus_algebraMap_padic`,
  `TauCeti.Perfectoid.frobeniusToBCrisPlus_algebraMap_padic`: the maps `B⁺_cris → B⁺_max` and
  `B⁺_max → B⁺_cris` fix `ℚ_p`.
* `TauCeti.Perfectoid.BCrisAwayPeriod.bCrisAwayFrobenius_mapMonoidHom`: the action on
  `B⁺_cris[1/t]` commutes with Frobenius.
* `TauCeti.Perfectoid.awayMap_toBMaxPlus_mapMonoidHom`,
  `TauCeti.Perfectoid.frobeniusToBCrisAway_mapMonoidHom`: `ι` and `ψ` are equivariant.
* `TauCeti.Perfectoid.periodComparison_bCrisAwayPeriod_surjective_iff`: the comparison map of
  `B⁺_cris[1/t]` is surjective if and only if the comparison map of `B_max` is, and
  `TauCeti.PadicComplexInt.periodComparison_bCrisAwayPeriod_surjective_iff` is the case of the
  Galois group.

## References

* P. Colmez, *Théorie d'Iwasawa des représentations de de Rham d'un corps local*, Ann. of Math.
  **148** (1998), §III.2; author-posted copy, p. 24: `B_cris = B⁺_cris[1/t]`,
  `B_max = B⁺_max[1/t]` and `φ(B_max) ⊂ B_cris ⊂ B_max`.

## Provenance

Original formalization built on `TauCeti.RingTheory.Perfectoid.AMax.Invariants`,
`TauCeti.RingTheory.Perfectoid.AMax.Galois` and
`TauCeti.RepresentationTheory.PeriodRing.ChangeOfRing`.
-/

public section

open _root_.WittVector

open scoped TauCeti.Perfectoid.ACris

namespace TauCeti.Perfectoid

section AlgebraMaps

variable {p : ℕ} [Fact p.Prime] {O : Type*} [CommRing O] [Fact ¬IsUnit (p : O)]
  {ε : PreTilt O p}

/-- The comparison map `B⁺_cris → B⁺_max` fixes the image of `ℚ_p`. -/
@[simp]
theorem toBMaxPlus_algebraMap_padic (c : ℚ_[p]) :
    toBMaxPlus p ε (algebraMap ℚ_[p] (BCrisPlus p (xi p ε)) c) =
      algebraMap ℚ_[p] (BMaxPlus p ε) c :=
  -- A ring map fixing `ℤ_p` fixes its localization `ℚ_p`.
  (({ toRingHom := toBMaxPlus p ε, commutes' := toBMaxPlus_algebraMap_padicInt p ε } :
      BCrisPlus p (xi p ε) →ₐ[ℤ_[p]] BMaxPlus p ε).extendScalarsOfIsLocalization ℚ_[p]
    (Submonoid.powers (p : ℤ_[p]))).commutes c

/-- The Frobenius factorization `B⁺_max → B⁺_cris` fixes the image of `ℚ_p`. -/
@[simp]
theorem frobeniusToBCrisPlus_algebraMap_padic (c : ℚ_[p]) :
    frobeniusToBCrisPlus p ε (algebraMap ℚ_[p] (BMaxPlus p ε) c) =
      algebraMap ℚ_[p] (BCrisPlus p (xi p ε)) c :=
  -- A ring map fixing `ℤ_p` fixes its localization `ℚ_p`.
  (({ toRingHom := frobeniusToBCrisPlus p ε,
      commutes' := frobeniusToBCrisPlus_algebraMap_padicInt p ε } :
      BMaxPlus p ε →ₐ[ℤ_[p]] BCrisPlus p (xi p ε)).extendScalarsOfIsLocalization ℚ_[p]
    (Submonoid.powers (p : ℤ_[p]))).commutes c

variable (p ε) in
/-- The comparison map `B⁺_cris[1/t] → B_max`, as a map of `ℚ_p`-algebras. -/
noncomputable def toBMaxAwayPeriod : BCrisAwayPeriod p ε →ₐ[ℚ_[p]] BMaxAwayPeriod p ε :=
  AlgHom.extendScalarsOfIsLocalization ℚ_[p] (Submonoid.powers (p : ℤ_[p]))
    { toRingHom := Localization.awayMap (toBMaxPlus p ε) (bCrisPlusPeriod p ε),
      commutes' := fun a ↦ by
        rw [IsScalarTower.algebraMap_apply ℤ_[p] (BCrisPlus p (xi p ε)) (BCrisAwayPeriod p ε),
          IsScalarTower.algebraMap_apply ℤ_[p] (BMaxPlus p ε) (BMaxAwayPeriod p ε),
          ← toBMaxPlus_algebraMap_padicInt]
        exact IsLocalization.map_eq _ _ }

/-- `toBMaxAwayPeriod` is `Localization.awayMap (toBMaxPlus p ε) t`. -/
@[simp]
theorem toBMaxAwayPeriod_apply (x : BCrisAwayPeriod p ε) :
    toBMaxAwayPeriod p ε x = Localization.awayMap (toBMaxPlus p ε) (bCrisPlusPeriod p ε) x :=
  (rfl)

variable (p ε) in
/-- The Frobenius factorization `B_max → B⁺_cris[1/t]`, as a map of `ℚ_p`-algebras. -/
noncomputable def frobeniusToBCrisAwayPeriod : BMaxAwayPeriod p ε →ₐ[ℚ_[p]] BCrisAwayPeriod p ε :=
  AlgHom.extendScalarsOfIsLocalization ℚ_[p] (Submonoid.powers (p : ℤ_[p]))
    { toRingHom := frobeniusToBCrisAway p ε (bCrisPlusPeriod p ε)
        (isUnit_algebraMap_frobenius_bCrisPlusPeriod p ε),
      commutes' := fun a ↦ by
        rw [IsScalarTower.algebraMap_apply ℤ_[p] (BMaxPlus p ε) (BMaxAwayPeriod p ε),
          IsScalarTower.algebraMap_apply ℤ_[p] (BCrisPlus p (xi p ε)) (BCrisAwayPeriod p ε),
          ← frobeniusToBCrisPlus_algebraMap_padicInt]
        exact frobeniusToBCrisAway_algebraMap _ _ _ _ _ }

/-- `frobeniusToBCrisAwayPeriod` is `frobeniusToBCrisAway p ε t`. -/
@[simp]
theorem frobeniusToBCrisAwayPeriod_apply (y : BMaxAwayPeriod p ε) :
    frobeniusToBCrisAwayPeriod p ε y = frobeniusToBCrisAway p ε (bCrisPlusPeriod p ε)
      (isUnit_algebraMap_frobenius_bCrisPlusPeriod p ε) y :=
  (rfl)

end AlgebraMaps

section Equivariance

variable {p : ℕ} [Fact p.Prime] {O : Type*} [CommRing O] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (Ideal.span {(p : O)}) O] {ε : PreTilt O p}
  (hker : RingHom.ker (fontaineTheta O p) = Ideal.span {xi p ε})
  {G : Type*} [Monoid G] [MulSemiringAction G O]
  (ht : ∀ g : G, IsUnit (algebraMap (BCrisPlus p (xi p ε)) (BCrisAwayPeriod p ε)
    (BCrisPlus.galoisAction hker g (bCrisPlusPeriod p ε))))

include ht in
/-- If every `g` carries `t` to a unit of `B⁺_cris[1/t]`, then every `g` carries `t` to a unit of
`B_max`, so `G` also acts on `B_max` through `BMaxAwayPeriod.mapMonoidHom`. -/
theorem isUnit_algebraMap_mapMonoidHom_toBMaxPlus (g : G) :
    IsUnit (algebraMap (BMaxPlus p ε) (BMaxAwayPeriod p ε)
      (BMaxPlus.mapMonoidHom (smul_xi_mem_span_pair hker) g
        (toBMaxPlus p ε (bCrisPlusPeriod p ε)))) := by
  have h := (ht g).map (Localization.awayMap (toBMaxPlus p ε) (bCrisPlusPeriod p ε))
  rwa [Localization.awayMap, IsLocalization.Away.map, IsLocalization.map_eq,
    toBMaxPlus_galoisAction] at h

/-- The action on `B⁺_cris[1/t]` commutes with the Frobenius endomorphism of `B⁺_cris[1/t]`. -/
@[simp]
theorem BCrisAwayPeriod.bCrisAwayFrobenius_mapMonoidHom (g : G) (x : BCrisAwayPeriod p ε) :
    bCrisAwayFrobenius p ε (bCrisPlusPeriod p ε) (isUnit_algebraMap_frobenius_bCrisPlusPeriod p ε)
        (BCrisAwayPeriod.mapMonoidHom hker ht g x) =
      BCrisAwayPeriod.mapMonoidHom hker ht g (bCrisAwayFrobenius p ε (bCrisPlusPeriod p ε)
        (isUnit_algebraMap_frobenius_bCrisPlusPeriod p ε) x) := by
  refine RingHom.congr_fun
    (f := (bCrisAwayFrobenius p ε _ (isUnit_algebraMap_frobenius_bCrisPlusPeriod p ε)).comp
      (BCrisAwayPeriod.mapMonoidHom hker ht g))
    (g := (BCrisAwayPeriod.mapMonoidHom hker ht g).comp
      (bCrisAwayFrobenius p ε _ (isUnit_algebraMap_frobenius_bCrisPlusPeriod p ε))) ?_ x
  exact IsLocalization.ringHom_ext (Submonoid.powers (bCrisPlusPeriod p ε))
    (RingHom.ext fun y ↦ by simp [BCrisPlus.galoisAction_wittFrobenius])

/-- The comparison map `B⁺_cris[1/t] → B_max` is equivariant. -/
@[simp]
theorem awayMap_toBMaxPlus_mapMonoidHom (g : G) (x : BCrisAwayPeriod p ε) :
    Localization.awayMap (toBMaxPlus p ε) (bCrisPlusPeriod p ε)
        (BCrisAwayPeriod.mapMonoidHom hker ht g x) =
      BMaxAwayPeriod.mapMonoidHom (smul_xi_mem_span_pair hker)
        (isUnit_algebraMap_mapMonoidHom_toBMaxPlus hker ht) g
        (Localization.awayMap (toBMaxPlus p ε) (bCrisPlusPeriod p ε) x) := by
  refine RingHom.congr_fun
    (f := (Localization.awayMap (toBMaxPlus p ε) (bCrisPlusPeriod p ε)).comp
      (BCrisAwayPeriod.mapMonoidHom hker ht g))
    (g := (BMaxAwayPeriod.mapMonoidHom (smul_xi_mem_span_pair hker)
        (isUnit_algebraMap_mapMonoidHom_toBMaxPlus hker ht) g).comp
      (Localization.awayMap (toBMaxPlus p ε) (bCrisPlusPeriod p ε))) ?_ x
  exact IsLocalization.ringHom_ext (Submonoid.powers (bCrisPlusPeriod p ε))
    (RingHom.ext fun y ↦ by simp [Localization.awayMap, toBMaxPlus_galoisAction])

/-- The Frobenius factorization `B_max → B⁺_cris[1/t]` is equivariant. -/
@[simp]
theorem frobeniusToBCrisAway_mapMonoidHom (g : G) (y : BMaxAwayPeriod p ε) :
    frobeniusToBCrisAway p ε (bCrisPlusPeriod p ε) (isUnit_algebraMap_frobenius_bCrisPlusPeriod p ε)
        (BMaxAwayPeriod.mapMonoidHom (smul_xi_mem_span_pair hker)
          (isUnit_algebraMap_mapMonoidHom_toBMaxPlus hker ht) g y) =
      BCrisAwayPeriod.mapMonoidHom hker ht g
        (frobeniusToBCrisAway p ε (bCrisPlusPeriod p ε)
          (isUnit_algebraMap_frobenius_bCrisPlusPeriod p ε) y) := by
  refine RingHom.congr_fun
    (f := (frobeniusToBCrisAway p ε (bCrisPlusPeriod p ε)
        (isUnit_algebraMap_frobenius_bCrisPlusPeriod p ε)).comp
      (BMaxAwayPeriod.mapMonoidHom (smul_xi_mem_span_pair hker)
        (isUnit_algebraMap_mapMonoidHom_toBMaxPlus hker ht) g))
    (g := (BCrisAwayPeriod.mapMonoidHom hker ht g).comp
      (frobeniusToBCrisAway p ε (bCrisPlusPeriod p ε)
        (isUnit_algebraMap_frobenius_bCrisPlusPeriod p ε))) ?_ y
  exact IsLocalization.ringHom_ext (Submonoid.powers (toBMaxPlus p ε (bCrisPlusPeriod p ε)))
    (RingHom.ext fun z ↦ by simp [frobeniusToBCrisPlus_mapMonoidHom hker])

variable {Γ : Type*} [Monoid Γ] (j : Γ →* G) {V : Type*} [AddCommGroup V] [Module ℚ_[p] V]

/-- Surjectivity half of the maximal-period criterion: if `ξ` generates the kernel of Fontaine's
map and every `g` carries `t` to a unit of `B⁺_cris[1/t]`, then for a `ℚ_p`-linear action of `Γ`
on `V` and the actions on the period rings through `j`, the comparison map of `B⁺_cris[1/t]` is
surjective if and only if the comparison map of `B_max` is. -/
theorem periodComparison_bCrisAwayPeriod_surjective_iff (ρ : Representation ℚ_[p] Γ V) :
    letI := BCrisAwayPeriod.mulSemiringActionComp hker ht j
    haveI := BCrisAwayPeriod.smulCommClass_mulSemiringActionComp_padic hker ht j
    letI := BMaxAwayPeriod.mulSemiringActionComp (smul_xi_mem_span_pair hker)
      (isUnit_algebraMap_mapMonoidHom_toBMaxPlus hker ht) j
    haveI := BMaxAwayPeriod.smulCommClass_mulSemiringActionComp_padic (smul_xi_mem_span_pair hker)
      (isUnit_algebraMap_mapMonoidHom_toBMaxPlus hker ht) j
    Function.Surjective (ρ.periodComparison (BCrisAwayPeriod p ε) ℚ_[p]) ↔
      Function.Surjective (ρ.periodComparison (BMaxAwayPeriod p ε) ℚ_[p]) := by
  let := BCrisAwayPeriod.mulSemiringActionComp hker ht j
  have := BCrisAwayPeriod.smulCommClass_mulSemiringActionComp_padic hker ht j
  let := BMaxAwayPeriod.mulSemiringActionComp (smul_xi_mem_span_pair hker)
    (isUnit_algebraMap_mapMonoidHom_toBMaxPlus hker ht) j
  have := BMaxAwayPeriod.smulCommClass_mulSemiringActionComp_padic (smul_xi_mem_span_pair hker)
    (isUnit_algebraMap_mapMonoidHom_toBMaxPlus hker ht) j
  refine Representation.periodComparison_surjective_iff_of_algHom ρ (toBMaxAwayPeriod p ε)
    (fun γ b ↦ ?_) ℚ_[p] ℚ_[p] (frobeniusToBCrisAwayPeriod p ε) (fun γ y ↦ ?_)
  · rw [BMaxAwayPeriod.mulSemiringActionComp_smul_def,
      BCrisAwayPeriod.mulSemiringActionComp_smul_def, toBMaxAwayPeriod_apply,
      toBMaxAwayPeriod_apply, awayMap_toBMaxPlus_mapMonoidHom hker ht]
  · rw [BMaxAwayPeriod.mulSemiringActionComp_smul_def,
      BCrisAwayPeriod.mulSemiringActionComp_smul_def, frobeniusToBCrisAwayPeriod_apply,
      frobeniusToBCrisAwayPeriod_apply, frobeniusToBCrisAway_mapMonoidHom hker ht]

end Equivariance

end TauCeti.Perfectoid

namespace TauCeti.PadicComplexInt

open Perfectoid

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra ℚ_[p] K]
  [Algebra K (PadicAlgCl p)] [IsScalarTower ℚ_[p] K (PadicAlgCl p)] {ε : PreTilt 𝓞_ℂ_[p] p}
  (hε : ε.IsPrimitiveRootSystem) {Γ : Type*} [Monoid Γ]
  (j : Γ →* (PadicAlgCl p ≃ₐ[K] PadicAlgCl p)) {V : Type*} [AddCommGroup V] [Module ℚ_[p] V]

/-- Surjectivity half of the maximal-period criterion for the Galois group: for `ε` a compatible
system of primitive `p`-power roots of unity, a `ℚ_p`-linear action of `Γ` on `V` and the actions
on the period rings through `j`, the comparison map of `B⁺_cris[1/t]` is surjective if and only if
the comparison map of `B_max` is. -/
theorem periodComparison_bCrisAwayPeriod_surjective_iff (ρ : Representation ℚ_[p] Γ V) :
    letI := BCrisAwayPeriod.mulSemiringActionComp (ker_fontaineTheta_eq_span_xi hε)
      (isUnit_algebraMap_galoisAction_bCrisPlusPeriod hε) j
    haveI := BCrisAwayPeriod.smulCommClass_mulSemiringActionComp_padic
      (ker_fontaineTheta_eq_span_xi hε) (isUnit_algebraMap_galoisAction_bCrisPlusPeriod hε) j
    letI := BMaxAwayPeriod.mulSemiringActionComp
      (smul_xi_mem_span_pair (ker_fontaineTheta_eq_span_xi hε))
      (isUnit_algebraMap_mapMonoidHom_period hε) j
    haveI := BMaxAwayPeriod.smulCommClass_mulSemiringActionComp_padic
      (smul_xi_mem_span_pair (ker_fontaineTheta_eq_span_xi hε))
      (isUnit_algebraMap_mapMonoidHom_period hε) j
    Function.Surjective (ρ.periodComparison (BCrisAwayPeriod p ε) ℚ_[p]) ↔
      Function.Surjective (ρ.periodComparison (BMaxAwayPeriod p ε) ℚ_[p]) :=
  Perfectoid.periodComparison_bCrisAwayPeriod_surjective_iff (ker_fontaineTheta_eq_span_xi hε)
    (isUnit_algebraMap_galoisAction_bCrisPlusPeriod hε) j ρ

end TauCeti.PadicComplexInt
