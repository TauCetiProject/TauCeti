/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Complex.HodgeTate.HodgeFrame
public import TauCeti.RingTheory.Perfectoid.BDeRham.AlgebraicClosure
public import TauCeti.RingTheory.Perfectoid.BDeRham.Galois.Basic
public import TauCeti.RingTheory.Perfectoid.BDeRham.PadicComplex

/-!
# Hodge frames over `B_dR⁺`

Instantiating `PadicComplex.exists_hodge_frame` on the discrete valuation ring
`B_dR⁺ = BDeRhamPlus 𝓞_ℂ_[p] p` with fraction field `B_dR = BDeRham 𝓞_ℂ_[p] p`, uniformizer
`t = log [ε]` for a primitive compatible system `ε` of `p`-power roots of unity, residue map
`θ = bDeRhamPlusResidue 𝓞_ℂ_[p] p ℂ_[p]`, and algebraic section `PadicAlgCl.toBDeRhamPlus p`.

## Main results

* `TauCeti.PadicComplexInt.exists_hodge_frame`: an invertible `ι × ι` matrix `U` over `B_dR`
  satisfying `N g * (j g • U) = U` along a filter `F` with `𝓝 1 ≤ map j F` admits a
  factorization `U * s(Y) = W * diag (t ^ k i)` with `Y ∈ SL_ι(ℚ_p^alg)` integral and fixed by
  `map j F`-almost all Galois elements, and `W` invertible over `B_dR⁺` whose reduction `θ(W)` has
  Hodge–Tate columns of weights `k`.

## Provenance

Adapted from `New.Period.exists_isHodgeFrame` in
`src/Lib/PadicHodge/Crystalline/HodgeTateJumps.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC), descending from https://github.com/lsernau/grh-lean.

## References

* J.-M. Fontaine, *Représentations p-adiques semi-stables*, Astérisque **223** (1994).
* O. Brinon and B. Conrad, *CMI summer school notes on `p`-adic Hodge theory* (2009), §6.
-/

public section

open Filter Matrix Topology

namespace TauCeti.PadicComplexInt

variable {p : ℕ} [Fact p.Prime]

/-- **Hodge frames over `B_dR⁺`.** For a primitive compatible system `ε` of `p`-power roots of
unity with period `t = log [ε]`, a map `j : Γ → Gal(PadicAlgCl p / ℚ_p)`, a filter `F` on `Γ`
with `𝓝 1 ≤ map j F`, and a family `N : Γ → M_ι(B_dR⁺)`, every invertible `U ∈ M_ι(B_dR)`
satisfying `N g * (j g • U) = U` for `F`-almost all `g` admits a factorization
`U * s(Y) = W * diag (t ^ k i)` with `Y ∈ SL_ι(ℚ_p^alg)` integral and eventually fixed, `W`
invertible over `B_dR⁺`, `W * diag (t ^ k i)` invariant for `F`-almost all `g`, and the columns of
`θ(W)` Hodge–Tate vectors of weights `k`. -/
theorem exists_hodge_frame {ε : PreTilt 𝓞_ℂ_[p] p} (hε : ε.IsPrimitiveRootSystem)
    {ι Γ : Type*} [Fintype ι] [DecidableEq ι]
    {j : Γ → (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)} {F : Filter Γ}
    (hF : 𝓝 1 ≤ Filter.map j F)
    {N : Γ → Matrix ι ι (BDeRhamPlus 𝓞_ℂ_[p] p)}
    {U : Matrix ι ι (BDeRham 𝓞_ℂ_[p] p)} (hU : IsUnit U)
    (hinv : ∀ᶠ g in F,
      (N g).map (algebraMap (BDeRhamPlus 𝓞_ℂ_[p] p) (BDeRham 𝓞_ℂ_[p] p)) *
        U.map (j g • ·) = U) :
    ∃ Y ∈ PadicComplex.integralFixedSL (ι := ι) (Filter.map j F),
      ∃ (W : Matrix ι ι (BDeRhamPlus 𝓞_ℂ_[p] p)) (k : ι → ℤ), IsUnit W ∧
        U * (Y : Matrix ι ι (PadicAlgCl p)).map
            (algebraMap (BDeRhamPlus 𝓞_ℂ_[p] p) (BDeRham 𝓞_ℂ_[p] p) ∘
              PadicAlgCl.toBDeRhamPlus p) =
          W.map (algebraMap (BDeRhamPlus 𝓞_ℂ_[p] p) (BDeRham 𝓞_ℂ_[p] p)) *
            Matrix.diagonal (fun i ↦
              (((isUnit_algebraMap_bDeRhamLogarithm hε).unit ^ k i :
                (BDeRham 𝓞_ℂ_[p] p)ˣ) : BDeRham 𝓞_ℂ_[p] p)) ∧
        (∀ᶠ g in F,
          (N g).map (algebraMap (BDeRhamPlus 𝓞_ℂ_[p] p) (BDeRham 𝓞_ℂ_[p] p)) *
            (W.map (algebraMap (BDeRhamPlus 𝓞_ℂ_[p] p) (BDeRham 𝓞_ℂ_[p] p)) *
              Matrix.diagonal (fun i ↦
                (((isUnit_algebraMap_bDeRhamLogarithm hε).unit ^ k i :
                  (BDeRham 𝓞_ℂ_[p] p)ˣ) : BDeRham 𝓞_ℂ_[p] p))).map (j g • ·) =
            W.map (algebraMap (BDeRhamPlus 𝓞_ℂ_[p] p) (BDeRham 𝓞_ℂ_[p] p)) *
              Matrix.diagonal (fun i ↦
                (((isUnit_algebraMap_bDeRhamLogarithm hε).unit ^ k i :
                  (BDeRham 𝓞_ℂ_[p] p)ˣ) : BDeRham 𝓞_ℂ_[p] p))) ∧
        ∀ᶠ g in F, ∀ l,
          (N g).map (bDeRhamPlusResidue 𝓞_ℂ_[p] p ℂ_[p]) *ᵥ
              (j g • (W.map (bDeRhamPlusResidue 𝓞_ℂ_[p] p ℂ_[p])).col l) =
            PadicComplex.twist (-k l) (j g).toRingEquiv •
              (W.map (bDeRhamPlusResidue 𝓞_ℂ_[p] p ℂ_[p])).col l := by
  let : Field (BDeRham 𝓞_ℂ_[p] p) := (bDeRham_isField p ℂ_[p] 𝓞_ℂ_[p]).toField
  have : IsFractionRing (BDeRhamPlus 𝓞_ℂ_[p] p) (BDeRham 𝓞_ℂ_[p] p) :=
    bDeRham_isFractionRing p ℂ_[p] 𝓞_ℂ_[p]
  let c : (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) → (BDeRhamPlus 𝓞_ℂ_[p] p)ˣ := fun g ↦
    Units.map ((toBDeRhamPlus 𝓞_ℂ_[p] p).comp
      (TauCeti.WittVector.padicIntHom p (PreTilt 𝓞_ℂ_[p] p))).toMonoidHom
      (cyclotomicCharacter (PadicAlgCl p) p g.toRingEquiv)
  have hθ : ∀ x : BDeRhamPlus 𝓞_ℂ_[p] p,
      bDeRhamPlusResidue 𝓞_ℂ_[p] p ℂ_[p] x = 0 ↔ x ∈ IsLocalRing.maximalIdeal _ := by
    intro x
    rw [maximalIdeal_bDeRhamPlus_of_isAlgClosed p ℂ_[p] 𝓞_ℂ_[p],
      ← ker_bDeRhamPlusResidue 𝓞_ℂ_[p] p ℂ_[p], RingHom.mem_ker]
  have hπφ : ∀ g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p,
      MulSemiringAction.toRingHom _ (BDeRhamPlus 𝓞_ℂ_[p] p) g
          (PreTilt.bDeRhamLogarithm ε hε.untilt_eq_one) =
        c g * PreTilt.bDeRhamLogarithm ε hε.untilt_eq_one := fun g ↦ by
    rw [MulSemiringAction.toRingHom_apply, smul_bDeRhamPlus_eq, ← bDeRhamPlusGaloisAction_apply,
      bDeRhamPlusGaloisAction_bDeRhamLogarithm]
    simp only [c, Units.coe_map, MonoidHom.coe_ofClass, RingHom.toMonoidHom_eq_coe,
      RingHom.comp_apply]
  have hc : ∀ g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p,
      bDeRhamPlusResidue 𝓞_ℂ_[p] p ℂ_[p] (c g) = PadicComplex.twist 1 g.toRingEquiv := fun g ↦ by
    rw [PadicComplex.twist_def, zpow_one]
    simp only [c, Units.coe_map, MonoidHom.coe_ofClass, RingHom.toMonoidHom_eq_coe,
      RingHom.comp_apply]
    rw [bDeRhamPlusResidue_toBDeRhamPlus,
      _root_.PadicComplexInt.fontaineTheta_padicIntHom_eq_integralCoefficientMap,
      ValuationSubring.algebraMap_apply, PadicComplex.integralCoefficientMap_coe]
  have hpow (m : ℤ) :
      algebraMap (BDeRhamPlus 𝓞_ℂ_[p] p) (BDeRham 𝓞_ℂ_[p] p)
          (PreTilt.bDeRhamLogarithm ε hε.untilt_eq_one) ^ m =
        (((isUnit_algebraMap_bDeRhamLogarithm hε).unit ^ m :
          (BDeRham 𝓞_ℂ_[p] p)ˣ) : BDeRham 𝓞_ℂ_[p] p) := by
    rw [Units.val_zpow_eq_zpow_val, IsUnit.unit_spec]
  have hfun (g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) :
      (MulSemiringAction.toRingHom _ (BDeRham 𝓞_ℂ_[p] p) g :
        BDeRham 𝓞_ℂ_[p] p → BDeRham 𝓞_ℂ_[p] p) = (g • ·) :=
    funext fun _ ↦ MulSemiringAction.toRingHom_apply _ _ _ _
  simpa only [hpow, hfun] using
    PadicComplex.exists_hodge_frame (R := BDeRhamPlus 𝓞_ℂ_[p] p) (K := BDeRham 𝓞_ℂ_[p] p)
      (θ := bDeRhamPlusResidue 𝓞_ℂ_[p] p ℂ_[p]) (s := PadicAlgCl.toBDeRhamPlus p)
      (φR := MulSemiringAction.toRingHom _ (BDeRhamPlus 𝓞_ℂ_[p] p))
      (φK := MulSemiringAction.toRingHom _ (BDeRham 𝓞_ℂ_[p] p))
      (π := PreTilt.bDeRhamLogarithm ε hε.untilt_eq_one) (c := c)
      hθ (PadicAlgCl.bDeRhamPlusResidue_toBDeRhamPlus p)
      (fun g x ↦ BDeRham.smul_algebraMap_eq_algebraMap_smul p g x)
      bDeRhamPlusResidue_smul PadicAlgCl.smul_toBDeRhamPlus
      (irreducible_bDeRhamLogarithm hε) hπφ hc hF hU hinv

end TauCeti.PadicComplexInt
