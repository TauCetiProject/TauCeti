/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.BDeRham.Galois.Invariants
public import TauCeti.RingTheory.Perfectoid.AMax.BDeRham.Action
public import TauCeti.RingTheory.Perfectoid.AMax.Galois

/-!
# Galois invariants of `B_max`

For `A = 𝓞_ℂ_[p]` and the Galois group of a finite extension `K` of `ℚ_p`, the invariants of
`B_max` embed into `K` under the map to `B_dR`.

## Main results

* `TauCeti.PadicComplexInt.exists_toBDeRham_eq_of_forall_mapMonoidHom_eq`: an element of `B_max`
  fixed by `Gal(PadicAlgCl p / K)` lies in `K`, viewed in `B_dR`.
* `TauCeti.PadicComplexInt.exists_toBDeRham_eq_mul_of_eventually_mul_mapMonoidHom_eq`: a ratio of
  elements of `B_max` that is fixed by all `σ` near `1` lies in a finite extension of `ℚ_p`.
* `TauCeti.PadicComplexInt.toBDeRham_algebraMap_padicInt`: on `ℤ_p`, the comparison map
  `B_max → B_dR` agrees with `ℤ_p → PadicAlgCl p → B_dR⁺ → B_dR`.

## Provenance

`TauCeti.PadicComplexInt.exists_toBDeRham_eq_mul_of_eventually_mul_mapMonoidHom_eq` corresponds to
the first step of `New.Period.Bmax.exists_witt_ratio` in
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

namespace PadicComplexInt

open Perfectoid

variable {p : ℕ} [Fact p.Prime] {ε : PreTilt 𝓞_ℂ_[p] p} (hε : ε.IsPrimitiveRootSystem)

section

variable [Algebra ℤ_[p] (WittVector p (PreTilt 𝓞_ℂ_[p] p))]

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

end

section

open scoped TauCeti.Perfectoid.ACris

/-- On `ℤ_p`, the comparison map `B_max → B_dR` agrees with `ℤ_p → PadicAlgCl p → B_dR⁺ → B_dR`. -/
@[simp]
theorem toBDeRham_algebraMap_padicInt (hp : (p : 𝓞_ℂ_[p]) ≠ 0)
    (hker : RingHom.ker (WittVector.fontaineTheta 𝓞_ℂ_[p] p) = Ideal.span {xi p ε})
    (hmax : IsLocalRing.maximalIdeal (BDeRhamPlus 𝓞_ℂ_[p] p) =
      RingHom.ker (fontaineThetaBDeRhamPlus 𝓞_ℂ_[p] p)) (c : ℤ_[p]) :
    BMaxAwayPeriod.toBDeRham hp hker hmax (algebraMap ℤ_[p] (BMaxAwayPeriod p ε) c) =
      algebraMap (BDeRhamPlus 𝓞_ℂ_[p] p) (BDeRham 𝓞_ℂ_[p] p)
        (PadicAlgCl.toBDeRhamPlus p (algebraMap ℤ_[p] (PadicAlgCl p) c)) := by
  have hBMax : algebraMap ℤ_[p] (BMaxAwayPeriod p ε) c =
      algebraMap (BMaxPlus p ε) (BMaxAwayPeriod p ε)
        (algebraMap (_root_.WittVector p (PreTilt 𝓞_ℂ_[p] p)) _
          (TauCeti.WittVector.padicIntHom p (PreTilt 𝓞_ℂ_[p] p) c)) := by
    rw [IsScalarTower.algebraMap_apply ℤ_[p] (BMaxPlus p ε) (BMaxAwayPeriod p ε),
      IsScalarTower.algebraMap_apply ℤ_[p] (_root_.WittVector p (PreTilt 𝓞_ℂ_[p] p)) _,
      RingHom.algebraMap_toAlgebra]
  rw [hBMax, BMaxAwayPeriod.toBDeRham_algebraMap, BMaxPlus.toBDeRhamPlus_algebraMap,
    IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (PadicAlgCl p), PadicInt.algebraMap_apply,
    PadicAlgCl.toBDeRhamPlus_padicInt]

end

end PadicComplexInt

end TauCeti
