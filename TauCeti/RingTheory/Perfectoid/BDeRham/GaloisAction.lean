/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.BDeRham.Action
public import TauCeti.NumberTheory.Padics.Complex.GaloisAction
public import TauCeti.NumberTheory.Padics.Complex.MaximalIdeal
public import TauCeti.RingTheory.Perfectoid.Padic
public import TauCeti.RingTheory.Perfectoid.BDeRham.Valuation

/-!
# The Galois action on `B_dR⁺` and `B_dR` for `ℂ_p`

Let `K` be a field between `ℚ_p` and `PadicAlgCl p`. The group `Gal(PadicAlgCl p / K)` acts on
`𝓞_ℂ_[p]`, `σ` acting by `PadicComplexInt.galoisEquiv σ`, so it acts on
`B_dR⁺ = BDeRhamPlus 𝓞_ℂ_[p] p` and on `B_dR = BDeRham 𝓞_ℂ_[p] p`
(`TauCeti.BDeRhamPlus.instMulSemiringAction`, `TauCeti.BDeRham.instMulSemiringAction`). Since
`B_dR⁺` is a discrete valuation ring, this action preserves the filtration `Fil^n = t^n B_dR⁺`.

## Main results

* `TauCeti.PadicComplexInt.smul_bDeRhamPlus_eq`, `TauCeti.PadicComplexInt.smul_bDeRham_eq`: `σ`
  acts by the maps induced by `galoisEquiv σ`.
* `TauCeti.PadicComplexInt.smul_mem_bDeRhamFil`: `Gal(PadicAlgCl p / K)` preserves the
  filtration of `B_dR`.

## References

* J.-M. Fontaine, *Le corps des périodes p-adiques*, Astérisque **223** (1994), 59–111.
-/

public section

open Ideal

namespace TauCeti.PadicComplexInt

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra ℚ_[p] K]
  [Algebra K (PadicAlgCl p)] [IsScalarTower ℚ_[p] K (PadicAlgCl p)]

/-- `σ ∈ Gal(PadicAlgCl p / K)` acts on `𝓞_ℂ_[p]` by the ring isomorphism `galoisEquiv σ`. -/
theorem toRingHom_eq_galoisEquiv (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) :
    MulSemiringAction.toRingHom (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) 𝓞_ℂ_[p] σ =
      (galoisEquiv σ).toRingHom :=
  RingHom.ext (smul_eq_galoisEquiv σ)

/-- `σ ∈ Gal(PadicAlgCl p / K)` acts on `B_dR⁺` by the map induced by `galoisEquiv σ`. -/
theorem smul_bDeRhamPlus_eq (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p)
    (x : BDeRhamPlus 𝓞_ℂ_[p] p) :
    σ • x = bDeRhamPlusMap p (galoisEquiv σ).toRingHom x := by
  rw [BDeRhamPlus.smul_def, toRingHom_eq_galoisEquiv]

/-- `σ ∈ Gal(PadicAlgCl p / K)` acts on `B_dR` by the map induced by `galoisEquiv σ`. -/
theorem smul_bDeRham_eq (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) (x : BDeRham 𝓞_ℂ_[p] p) :
    σ • x = bDeRhamMap p (galoisEquiv σ).toRingHom
      (map_ker_fontaineThetaInvertP_ringEquiv p (galoisEquiv σ)) x := by
  refine RingHom.congr_fun (IsLocalization.ringHom_ext (bDeRhamSubmonoid 𝓞_ℂ_[p] p)
    (j := MulSemiringAction.toRingHom (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) (BDeRham 𝓞_ℂ_[p] p) σ)
    (RingHom.ext fun y ↦ ?_)) x
  rw [RingHom.comp_apply, RingHom.comp_apply, MulSemiringAction.toRingHom_apply,
    BDeRham.smul_algebraMap, bDeRhamMap_algebraMap, smul_bDeRhamPlus_eq]

/-- `Gal(PadicAlgCl p / K)` preserves the filtration of `B_dR` defined by a generator `t` of the
kernel of `θ` on `B_dR⁺`. -/
theorem smul_mem_bDeRhamFil (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) {t : BDeRhamPlus 𝓞_ℂ_[p] p}
    (ht : IsUnit (algebraMap (BDeRhamPlus 𝓞_ℂ_[p] p) (BDeRham 𝓞_ℂ_[p] p) t))
    (hker : RingHom.ker (fontaineThetaBDeRhamPlus 𝓞_ℂ_[p] p) = span {t}) {n : ℤ}
    {x : BDeRham 𝓞_ℂ_[p] p} (hx : x ∈ bDeRhamFil ht n) : σ • x ∈ bDeRhamFil ht n :=
  have : IsDomain (BDeRhamPlus 𝓞_ℂ_[p] p) :=
    (bDeRhamPlus_isDiscreteValuationRing p ℂ_[p] 𝓞_ℂ_[p]).choose
  TauCeti.smul_mem_bDeRhamFil p ht hker σ hx

end TauCeti.PadicComplexInt
