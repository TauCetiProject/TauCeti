/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Complex.TateTwist
public import TauCeti.RingTheory.Perfectoid.BDeRham.Galois.Action
public import TauCeti.RingTheory.Perfectoid.BDeRham.Galois.Basic
public import TauCeti.RingTheory.Perfectoid.BDeRham.Graded
public import TauCeti.RingTheory.Perfectoid.BDeRham.PadicComplex

/-!
# The graded pieces of `B_dR` of `ℂ_p` are Tate twists

Let `t = log [ε]` be the uniformizer of `B_dR⁺ = BDeRhamPlus 𝓞_ℂ_[p] p` attached to a primitive
compatible system `ε` of `p`-power roots of unity. Then `σ ∈ Gal(PadicAlgCl p / K)` satisfies
`σ t = χ(σ) t` for the cyclotomic character `χ`. Hence the identification
`TauCeti.bDeRhamGrEquiv` of the graded piece `grⁱ = Filⁱ ⧸ Filⁱ⁺¹` with `ℂ_p`, `tⁱ b ↦ θ(b)`,
intertwines the Galois action with the twisted action `x ↦ χ(σ)ⁱ σ(x)`: the `i`-th graded piece
of `B_dR` is the Tate twist `ℂ_p(i)`. For instance the kernel `t B_dR⁺ ⧸ t² B_dR⁺` of
`B_dR⁺ ⧸ t² → B_dR⁺ ⧸ t` is `ℂ_p(1)`, with a positive twist.

## Main results

* `TauCeti.PadicComplexInt.smul_bDeRhamLogarithm_zpow`: `σ tⁱ = χ(σ)ⁱ tⁱ` in `B_dR` for `i ∈ ℤ`.
* `TauCeti.PadicComplexInt.bDeRhamGrEquiv_bDeRhamGrSMul`: **`grⁱ B_dR ≃ ℂ_p(i)`**, the
  identification of the graded pieces turns the Galois action into the action twisted by `χⁱ`;
  `TauCeti.PadicComplexInt.bDeRhamGrEquiv_bDeRhamGrSMul_eq_padicComplexTateTwistContinuousRep`
  states it with the Tate twist `TauCeti.padicComplexTateTwistContinuousRep`.

## References

* J.-M. Fontaine, *Le corps des périodes p-adiques*, Astérisque 223 (1994), §§1.5.3–1.5.5.
* O. Brinon and B. Conrad, *CMI Summer School notes on p-adic Hodge theory* (2009),
  Proposition 4.4.6 and Lemma 4.4.10.
-/

public section

open Ideal

namespace TauCeti

namespace PadicComplexInt

open TauCeti.Perfectoid

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra ℚ_[p] K]
  [Algebra K (PadicAlgCl p)] [IsScalarTower ℚ_[p] K (PadicAlgCl p)]

local notation "O" => 𝓞_ℂ_[p]
local notation "B" => BDeRhamPlus 𝓞_ℂ_[p] p

variable {ε : PreTilt 𝓞_ℂ_[p] p} (hε : ε.IsPrimitiveRootSystem)

/-- The Galois action on the powers `tⁱ ∈ B_dR`, `i ∈ ℤ`, of `t = log [ε]`:
`σ tⁱ = χ(σ)ⁱ tⁱ`. -/
theorem smul_bDeRhamLogarithm_zpow (h1 : ε.untilt = 1)
    (ht : IsUnit (algebraMap B (BDeRham O p) (PreTilt.bDeRhamLogarithm ε h1)))
    (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) (i : ℤ) :
    σ • ((ht.unit ^ i : (BDeRham O p)ˣ) : BDeRham O p) =
      algebraMap B (BDeRham O p) (toBDeRhamPlus O p (TauCeti.WittVector.padicIntHom p (PreTilt O p)
          ((cyclotomicCharacter (PadicAlgCl p) p σ.toRingEquiv ^ i : ℤ_[p]ˣ) : ℤ_[p]))) *
        ((ht.unit ^ i : (BDeRham O p)ˣ) : BDeRham O p) := by
  let f := MulSemiringAction.toRingHom (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) (BDeRham O p) σ
  let g := (algebraMap B (BDeRham O p)).comp
    ((toBDeRhamPlus O p).comp (TauCeti.WittVector.padicIntHom p (PreTilt O p)))
  have hunit : Units.map f.toMonoidHom ht.unit =
      Units.map g.toMonoidHom (cyclotomicCharacter (PadicAlgCl p) p σ.toRingEquiv) * ht.unit := by
    ext
    simp only [Units.coe_map, MonoidHom.coe_ofClass, Units.val_mul, ht.unit_spec, f,
      MulSemiringAction.toRingHom_apply, BDeRham.smul_algebraMap_eq_algebraMap_smul,
      smul_bDeRhamPlus_eq, ← bDeRhamPlusGaloisAction_apply,
      bDeRhamPlusGaloisAction_bDeRhamLogarithm, map_mul, RingHom.toMonoidHom_eq_coe,
      g, RingHom.comp_apply]
  have := congrArg (fun u ↦ ((u ^ i : (BDeRham O p)ˣ) : BDeRham O p)) hunit
  simp only [mul_zpow, Units.val_mul, ← map_zpow (Units.map f.toMonoidHom),
    ← map_zpow (Units.map g.toMonoidHom), Units.coe_map] at this
  exact this

include hε in
/-- **The graded pieces of `B_dR` are Tate twists.** With `t = log [ε]` for a primitive
compatible system `ε` of `p`-power roots of unity, the identification
`TauCeti.bDeRhamGrEquiv` of `grⁱ = Filⁱ ⧸ Filⁱ⁺¹` with `ℂ_p` turns the action
`TauCeti.bDeRhamGrSMul` of `σ ∈ Gal(PadicAlgCl p / K)` into `x ↦ χ(σ)ⁱ σ(x)`, the action on the
Tate twist `ℂ_p(i)`. -/
theorem bDeRhamGrEquiv_bDeRhamGrSMul (ht : IsUnit (algebraMap B (BDeRham O p)
      (PreTilt.bDeRhamLogarithm ε hε.untilt_eq_one)))
    (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) (i : ℤ) (z : bDeRhamGr ht i) :
    bDeRhamGrEquiv ht (ker_fontaineThetaBDeRhamPlus_eq_span_bDeRhamLogarithm hε) i
        (bDeRhamGrSMul ht (ker_fontaineThetaBDeRhamPlus_eq_span_bDeRhamLogarithm hε) σ i z) =
      (((cyclotomicCharacter (PadicAlgCl p) p σ.toRingEquiv ^ i : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) •
        (σ • bDeRhamGrEquiv ht (ker_fontaineThetaBDeRhamPlus_eq_span_bDeRhamLogarithm hε) i z) := by
  set htker := ker_fontaineThetaBDeRhamPlus_eq_span_bDeRhamLogarithm hε
  induction z using Submodule.Quotient.induction_on with | _ x
  obtain ⟨b, rfl⟩ := (bDeRhamFilEquiv ht i).surjective x
  -- `σ (b tⁱ) = (χ(σ)ⁱ σ b) tⁱ`.
  have hx : bDeRhamFilSMul p ht htker σ i (bDeRhamFilEquiv ht i b) =
      bDeRhamFilEquiv ht i (toBDeRhamPlus O p (TauCeti.WittVector.padicIntHom p (PreTilt O p)
        ((cyclotomicCharacter (PadicAlgCl p) p σ.toRingEquiv ^ i : ℤ_[p]ˣ) : ℤ_[p])) * σ • b) := by
    refine Subtype.ext ?_
    rw [coe_bDeRhamFilSMul_apply, coe_bDeRhamFilEquiv_apply, coe_bDeRhamFilEquiv_apply,
      smul_mul', BDeRham.smul_algebraMap_eq_algebraMap_smul,
      smul_bDeRhamLogarithm_zpow hε.untilt_eq_one ht, map_mul]
    ring
  rw [bDeRhamGrSMul_mk, hx, bDeRhamGrEquiv_mk_bDeRhamFilEquiv, bDeRhamGrEquiv_mk_bDeRhamFilEquiv,
    map_mul, bDeRhamPlusResidue_smul, Algebra.smul_def, bDeRhamPlusResidue_toBDeRhamPlus,
    _root_.PadicComplexInt.fontaineTheta_padicIntHom_eq_integralCoefficientMap,
    ValuationSubring.algebraMap_apply, PadicComplex.integralCoefficientMap_coe]

include hε in
/-- **`grⁱ B_dR ≃ ℂ_p(i)` as representations.** For a field `L` between `ℚ_p` and
`PadicAlgCl p`, the identification `TauCeti.bDeRhamGrEquiv` of `grⁱ` with `ℂ_p` intertwines the
action `TauCeti.bDeRhamGrSMul` of `Gal(PadicAlgCl p / L)` with the Tate twist
`TauCeti.padicComplexTateTwistContinuousRep p L i`. -/
theorem bDeRhamGrEquiv_bDeRhamGrSMul_eq_padicComplexTateTwistContinuousRep
    {L : IntermediateField ℚ_[p] (PadicAlgCl p)} (ht : IsUnit (algebraMap B (BDeRham O p)
      (PreTilt.bDeRhamLogarithm ε hε.untilt_eq_one)))
    (σ : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) (i : ℤ) (z : bDeRhamGr ht i) :
    bDeRhamGrEquiv ht (ker_fontaineThetaBDeRhamPlus_eq_span_bDeRhamLogarithm hε) i
        (bDeRhamGrSMul ht (ker_fontaineThetaBDeRhamPlus_eq_span_bDeRhamLogarithm hε) σ i z) =
      padicComplexTateTwistContinuousRep p L i σ
        (bDeRhamGrEquiv ht (ker_fontaineThetaBDeRhamPlus_eq_span_bDeRhamLogarithm hε) i z) := by
  rw [padicComplexTateTwistContinuousRep_apply, bDeRhamGrEquiv_bDeRhamGrSMul hε]

end PadicComplexInt

end TauCeti
