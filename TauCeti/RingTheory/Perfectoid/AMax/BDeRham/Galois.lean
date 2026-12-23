/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.BDeRham.GaloisInvariants
public import TauCeti.RingTheory.Perfectoid.AMax.AwayPeriod.Action
public import TauCeti.RingTheory.Perfectoid.AMax.BDeRham.Basic
public import TauCeti.RingTheory.Perfectoid.AMax.Galois

/-!
# Equivariance of `B_max → B_dR` and Galois invariants of `B_max`

Let a group `G` act on `A` and hence on `B⁺_max`, `B_max`, `B_dR⁺` and `B_dR`. The maps
`B⁺_max → B_dR⁺` and `B_max → B_dR` are unique among the ring homomorphisms extending the map on
`W(A♭)`, so they commute with `G`. For `A = 𝓞_ℂ_[p]` and the Galois group of a finite extension
`K` of `ℚ_p`, the invariants of `B_max` therefore embed into `K`, the invariants of `B_dR`.

## Main results

* `TauCeti.Perfectoid.BMaxPlus.toBDeRhamPlus_mapMonoidHom`,
  `TauCeti.Perfectoid.BMaxAwayPeriod.toBDeRham_mapMonoidHom`: the two maps are equivariant.
* `TauCeti.PadicComplexInt.exists_toBDeRham_eq_of_forall_mapMonoidHom_eq`: an element of `B_max`
  fixed by `Gal(PadicAlgCl p / K)` lies in `K`, viewed in `B_dR`.
* `TauCeti.PadicComplexInt.exists_toBDeRham_eq_mul_of_eventually_mul_mapMonoidHom_eq`: a ratio of
  elements of `B_max` that is fixed by all `σ` near `1` lies in a finite extension of `ℚ_p`.

## Provenance

The last result corresponds to the first step of `New.Period.Bmax.exists_witt_ratio` in
`src/Lib/PadicHodge/Crystalline/FixedRatios.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC), descending from https://github.com/lsernau/grh-lean.

## References

* J.-M. Fontaine, *Le corps des périodes p-adiques*, Astérisque 223 (1994), §1.5.
* P. Colmez, *Théorie d'Iwasawa des représentations de de Rham d'un corps local*, Ann. of Math.
  148 (1998), §III.
-/

public section

open _root_.WittVector Ideal Filter
open scoped Topology

namespace TauCeti

namespace Perfectoid

section Equivariance

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [Fact ¬IsUnit (p : A)]
  [IsAdicComplete (span {(p : A)}) A] {G : Type*} [Group G] [MulSemiringAction G A]
  {ε : PreTilt A p}

/-- The map `B⁺_max → B_dR⁺` is equivariant for a group acting on `A`. -/
theorem BMaxPlus.toBDeRhamPlus_mapMonoidHom
    (hξ : IsSMulRegular (WittVector p (PreTilt A p) ⧸ span {(p : WittVector p (PreTilt A p))})
      (xi p ε)) (hker : RingHom.ker (fontaineTheta A p) = span {xi p ε}) (g : G)
    (y : BMaxPlus p ε) :
    toBDeRhamPlus p hξ hker (mapMonoidHom (smul_xi_mem_span_pair hker) g y) =
      g • toBDeRhamPlus p hξ hker y := by
  have h : ((MulSemiringAction.toRingHom G (BDeRhamPlus A p) g⁻¹).comp
      (toBDeRhamPlus p hξ hker)).comp (mapMonoidHom (smul_xi_mem_span_pair hker) g) =
        toBDeRhamPlus p hξ hker := eq_toBDeRhamPlus p hξ hker fun a ↦ by
    rw [RingHom.comp_apply, RingHom.comp_apply,
      IsScalarTower.algebraMap_apply _ (AMax p ε) (BMaxPlus p ε), mapMonoidHom_algebraMap,
      AMax.mapMonoidHom_algebraMap, ← IsScalarTower.algebraMap_apply, toBDeRhamPlus_algebraMap,
      MulSemiringAction.toRingHom_apply, BDeRhamPlus.smul_toBDeRhamPlus, inv_smul_smul]
  exact inv_smul_eq_iff.mp (RingHom.congr_fun h y)

variable [IsDomain A] (hp : (p : A) ≠ 0) (hker : RingHom.ker (fontaineTheta A p) = span {xi p ε})
  [Algebra ℤ_[p] (WittVector p (PreTilt A p))] [IsLocalRing (BDeRhamPlus A p)]
  (hmax : IsLocalRing.maximalIdeal (BDeRhamPlus A p) = RingHom.ker (fontaineThetaBDeRhamPlus A p))

/-- The map `B_max → B_dR` is equivariant for a group acting on `A` that carries the period `t`
to units of `B_max`. -/
theorem BMaxAwayPeriod.toBDeRham_mapMonoidHom
    (ht : ∀ g : G, IsUnit (algebraMap (BMaxPlus p ε) (BMaxAwayPeriod p ε)
      (BMaxPlus.mapMonoidHom (smul_xi_mem_span_pair hker) g
        (toBMaxPlus p ε (bCrisPlusPeriod p ε))))) (g : G) (y : BMaxAwayPeriod p ε) :
    toBDeRham hp hker hmax (mapMonoidHom (smul_xi_mem_span_pair hker) ht g y) =
      g • toBDeRham hp hker hmax y := by
  have h : ((MulSemiringAction.toRingHom G (BDeRham A p) g⁻¹).comp
      (toBDeRham hp hker hmax)).comp (mapMonoidHom (smul_xi_mem_span_pair hker) ht g) =
        toBDeRham hp hker hmax := eq_toBDeRham hp hker hmax fun y ↦ by
    simp [BMaxPlus.toBDeRhamPlus_mapMonoidHom]
  exact inv_smul_eq_iff.mp (RingHom.congr_fun h y)

end Equivariance

end Perfectoid

namespace PadicComplexInt

open Perfectoid

variable {p : ℕ} [Fact p.Prime] {ε : PreTilt 𝓞_ℂ_[p] p} (hε : ε.IsPrimitiveRootSystem)
  [Algebra ℤ_[p] (WittVector p (PreTilt 𝓞_ℂ_[p] p))]

/-- The map `B_max → B_dR` for `ℂ_p`. -/
local notation "δ" => BMaxAwayPeriod.toBDeRham (NeZero.ne (p : 𝓞_ℂ_[p]))
  (ker_fontaineTheta_eq_span_xi hε) (maximalIdeal_bDeRhamPlus_of_isAlgClosed p ℂ_[p] 𝓞_ℂ_[p])

/-- The action of `Gal(PadicAlgCl p / K)` on `B_max`. -/
local notation "act" => BMaxAwayPeriod.mapMonoidHom
  (smul_xi_mem_span_pair (ker_fontaineTheta_eq_span_xi hε))
  (isUnit_algebraMap_mapMonoidHom_period hε)

/-- For `K / ℚ_p` finite, an element of `B_max` fixed by `Gal(PadicAlgCl p / K)` lies in `K`,
viewed in `B_dR`. -/
theorem exists_toBDeRham_eq_of_forall_mapMonoidHom_eq {K : Type*} [Field K] [Algebra ℚ_[p] K]
    [Algebra K (PadicAlgCl p)] [IsScalarTower ℚ_[p] K (PadicAlgCl p)] [FiniteDimensional ℚ_[p] K]
    {y : BMaxAwayPeriod p ε} (hy : ∀ σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p, act σ y = y) :
    ∃ a : K, δ y = algebraMap (BDeRhamPlus 𝓞_ℂ_[p] p) (BDeRham 𝓞_ℂ_[p] p)
      (PadicAlgCl.toBDeRhamPlus p (algebraMap K (PadicAlgCl p) a)) :=
  forall_smul_bDeRham_eq_iff.mp fun σ ↦
    (BMaxAwayPeriod.toBDeRham_mapMonoidHom _ _ _ (isUnit_algebraMap_mapMonoidHom_period hε) σ
      y).symm.trans (congrArg δ (hy σ))

/-- If `b ≠ 0` and `b * σ a = σ b * a` in `B_max` for all `σ` near `1` in
`Gal(PadicAlgCl p / ℚ_p)`, then `a = α b` in `B_dR` for some `α` in a finite extension of
`ℚ_p`. -/
theorem exists_toBDeRham_eq_mul_of_eventually_mul_mapMonoidHom_eq {a b : BMaxAwayPeriod p ε}
    (hb : b ≠ 0)
    (h : ∀ᶠ σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p in 𝓝 1, b * act σ a = act σ b * a) :
    ∃ E : IntermediateField ℚ_[p] (PadicAlgCl p), FiniteDimensional ℚ_[p] E ∧
      ∃ α ∈ E, δ a = algebraMap (BDeRhamPlus 𝓞_ℂ_[p] p) (BDeRham 𝓞_ℂ_[p] p)
        (PadicAlgCl.toBDeRhamPlus p α) * δ b := by
  have hinj : Function.Injective δ := BMaxAwayPeriod.toBDeRham_injective _ _ _
  refine exists_eq_toBDeRhamPlus_mul_of_eventually_mul_smul_eq
    (fun h0 ↦ hb (hinj (h0.trans (map_zero δ).symm))) ?_
  filter_upwards [h] with σ hσ
  simpa only [map_mul, BMaxAwayPeriod.toBDeRham_mapMonoidHom] using congrArg δ hσ

end PadicComplexInt

end TauCeti
