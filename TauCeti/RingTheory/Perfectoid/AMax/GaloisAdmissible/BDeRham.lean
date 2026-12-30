/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.AMax.GaloisAdmissible.Basic
public import TauCeti.RingTheory.Perfectoid.BDeRham.AlgebraicClosure
import TauCeti.RepresentationTheory.PeriodRing.Filter.InvariantColumns
import TauCeti.RingTheory.Perfectoid.PeriodRing.LocalizedGalois

/-!
# de Rham period matrices of potentially `B_max`-admissible representations

A potentially `B_max`-admissible representation `ρ` of a monoid `Γ` (mapped to
`Gal(PadicAlgCl ℓ / ℚ_ℓ)`) on a finite free module `T` over a `ℤ_ℓ`-algebra `R` admits, for every
`δ : R →ₐ[ℤ_ℓ] PadicAlgCl ℓ` and every finite `R`-basis `e` of `T`, an invertible period matrix
`U ∈ GL_ι(B_dR)` satisfying `M_e(ρ g) * (j g • U) = U` for all `g` with `j g` near `1`
(`TauCeti.GaloisRep.IsPotentiallyMaxAdmissible.exists_gl_eventually_toMatrix_mul_map_smul_eq`).

## Main results

* `TauCeti.GaloisRep.IsPotentiallyMaxAdmissible.exists_gl_eventually_toMatrix_mul_map_smul_eq`:
  potential `B_max`-admissibility supplies an invertible `B_dR`-period matrix fixed near `1`.

## Provenance

Adapted from the de Rham period-matrix step of
`New.Period.IsPotentiallyCrystalline.exists_isHodgeTateFrame` in
`src/Lib/PadicHodge/Crystalline/HodgeTateJumps.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC), descending from https://github.com/lsernau/grh-lean.

## References

* J.-M. Fontaine, *Représentations p-adiques semi-stables*, Astérisque **223** (1994).
* O. Brinon and B. Conrad, *CMI summer school notes on `p`-adic Hodge theory* (2009), §6.
-/

public section

noncomputable section

open Filter Matrix Module Topology
open scoped TauCeti.Perfectoid.ACris

namespace TauCeti.GaloisRep

open Perfectoid

/-- The statement of `exists_equivariant_toBDeRham` for a ring `B` equal to `B_max` over `𝓞_ℂ_[ℓ]`,
with equal ring structure, `ℤ_ℓ`-algebra structure and action. It is applied to `B_max` over
`PeriodBase ℓ`: the kernel then compares the structures once. A direct proof takes about a minute
to check. -/
private theorem exists_toBDeRham_of_heq {ℓ : ℕ} [Fact ℓ.Prime] {B : Type} [i : CommRing B]
    [a : Algebra ℤ_[ℓ] B] [s : SMul (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ) B]
    (hB : B = Perfectoid.BMax ℓ 𝓞_ℂ_[ℓ])
    (hi : HEq i (inferInstance : CommRing (Perfectoid.BMax ℓ 𝓞_ℂ_[ℓ])))
    (ha : HEq a (inferInstance : Algebra ℤ_[ℓ] (Perfectoid.BMax ℓ 𝓞_ℂ_[ℓ])))
    (hs : HEq s (inferInstance :
      SMul (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ) (Perfectoid.BMax ℓ 𝓞_ℂ_[ℓ]))) :
    ∃ f : B →+* BDeRham 𝓞_ℂ_[ℓ] ℓ,
      (∀ c, f (algebraMap ℤ_[ℓ] B c) = algebraMap (BDeRhamPlus 𝓞_ℂ_[ℓ] ℓ) (BDeRham 𝓞_ℂ_[ℓ] ℓ)
        (PadicAlgCl.toBDeRhamPlus ℓ (algebraMap ℤ_[ℓ] (PadicAlgCl ℓ) c))) ∧
      ∀ (σ : PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ) (b : B), f (σ • b) = σ • f b := by
  subst hB
  cases hi
  cases ha
  cases hs
  let h := PadicComplexInt.exists_ker_fontaineTheta_eq_span ℓ
  exact ⟨(Perfectoid.BMax.toBDeRham ℓ h).toRingHom,
    PadicComplexInt.bMax_toBDeRham_algebraMap_padicInt h, Perfectoid.BMax.toBDeRham_smul ℓ h⟩

/-- There is an equivariant ring homomorphism `B_max → B_dR` which on `ℤ_ℓ` agrees with
`ℤ_ℓ → PadicAlgCl ℓ → B_dR⁺ → B_dR`. -/
private theorem exists_equivariant_toBDeRham (ℓ : ℕ) [Fact ℓ.Prime] :
    ∃ f : BMax ℓ →+* BDeRham 𝓞_ℂ_[ℓ] ℓ,
      (∀ c, f (algebraMap ℤ_[ℓ] (BMax ℓ) c) =
        algebraMap (BDeRhamPlus 𝓞_ℂ_[ℓ] ℓ) (BDeRham 𝓞_ℂ_[ℓ] ℓ)
          (PadicAlgCl.toBDeRhamPlus ℓ (algebraMap ℤ_[ℓ] (PadicAlgCl ℓ) c))) ∧
      ∀ (σ : PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ) (b : BMax ℓ), f (σ • b) = σ • f b :=
  exists_toBDeRham_of_heq (ℓ := ℓ) (B := BMax ℓ) rfl HEq.rfl HEq.rfl HEq.rfl

variable {ℓ : ℕ} [Fact ℓ.Prime] {Γ R T : Type*} [Monoid Γ] [CommSemiring R] [Algebra ℤ_[ℓ] R]
  [AddCommGroup T] [Module ℤ_[ℓ] T] [Module R T] [IsScalarTower ℤ_[ℓ] R T]

/-- Potential `B_max`-admissibility supplies an invertible matrix `U` over `B_dR` invariant under
the twisted action of `Γ` near `1` along `δ : R →ₐ[ℤ_ℓ] PadicAlgCl ℓ`. -/
theorem IsPotentiallyMaxAdmissible.exists_gl_eventually_toMatrix_mul_map_smul_eq
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {j : Γ →* (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ)}
    {ρ : Representation R Γ T} (h : IsPotentiallyMaxAdmissible j (ρ.restrictScalars ℤ_[ℓ]))
    (e : Basis ι R T) (δ : R →ₐ[ℤ_[ℓ]] PadicAlgCl ℓ) :
    ∃ U : GL ι (BDeRham 𝓞_ℂ_[ℓ] ℓ), ∀ᶠ g in Filter.comap j (𝓝 1),
      (((ρ g).toMatrix e e).map ((PadicAlgCl.toBDeRhamPlus ℓ).comp δ.toRingHom)).map
          (algebraMap (BDeRhamPlus 𝓞_ℂ_[ℓ] ℓ) (BDeRham 𝓞_ℂ_[ℓ] ℓ)) *
        (U : Matrix ι ι (BDeRham 𝓞_ℂ_[ℓ] ℓ)).map (j g • ·) = U := by
  obtain ⟨toBdR, hZ, hsmul⟩ := exists_equivariant_toBDeRham ℓ
  let sR : R →+* BDeRhamPlus 𝓞_ℂ_[ℓ] ℓ := (PadicAlgCl.toBDeRhamPlus ℓ).comp δ.toRingHom
  let : Field (BDeRham 𝓞_ℂ_[ℓ] ℓ) := (bDeRham_isField ℓ ℂ_[ℓ] 𝓞_ℂ_[ℓ]).toField
  let : Algebra (BMax ℓ) (BDeRham 𝓞_ℂ_[ℓ] ℓ) := toBdR.toAlgebra
  let : Algebra ℤ_[ℓ] (BDeRham 𝓞_ℂ_[ℓ] ℓ) := (toBdR.comp (algebraMap ℤ_[ℓ] (BMax ℓ))).toAlgebra
  let : Algebra R (BDeRham 𝓞_ℂ_[ℓ] ℓ) :=
    ((algebraMap (BDeRhamPlus 𝓞_ℂ_[ℓ] ℓ) (BDeRham 𝓞_ℂ_[ℓ] ℓ)).comp sR).toAlgebra
  have : IsScalarTower ℤ_[ℓ] (BMax ℓ) (BDeRham 𝓞_ℂ_[ℓ] ℓ) :=
    IsScalarTower.of_algebraMap_eq' (R := ℤ_[ℓ]) (S := BMax ℓ) (A := BDeRham 𝓞_ℂ_[ℓ] ℓ) rfl
  have : IsScalarTower ℤ_[ℓ] R (BDeRham 𝓞_ℂ_[ℓ] ℓ) := .of_algebraMap_eq fun c ↦ by
    simp only [RingHom.algebraMap_toAlgebra, RingHom.comp_apply, sR, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, δ.commutes]
    exact hZ c
  let := bMaxAction j
  have := smulCommClass_bMaxAction j
  let : MulSemiringAction Γ (BDeRham 𝓞_ℂ_[ℓ] ℓ) :=
    MulSemiringAction.compHom (BDeRham 𝓞_ℂ_[ℓ] ℓ) j
  have hB (b : BMax ℓ) : ∀ᶠ g in (𝓝 1).comap j,
      algebraMap (BMax ℓ) (BDeRham 𝓞_ℂ_[ℓ] ℓ) (g • b) =
        g • algebraMap (BMax ℓ) (BDeRham 𝓞_ℂ_[ℓ] ℓ) b := .of_forall fun g ↦ by
    simp only [RingHom.algebraMap_toAlgebra]
    rw [bMaxAction_smul_def, MulAction.compHom_smul_def]
    exact hsmul (j g) b
  have hR (r : R) : ∀ᶠ g in (𝓝 1).comap j,
      g • algebraMap R (BDeRham 𝓞_ℂ_[ℓ] ℓ) r = algebraMap R (BDeRham 𝓞_ℂ_[ℓ] ℓ) r := by
    filter_upwards [Filter.preimage_mem_comap
        ((stabilizer_isOpen_of_isIntegral (K := ℚ_[ℓ]) (δ r)).mem_nhds (one_mem _))] with g hg
    have hfix : j g (δ r) = δ r := by
      rw [← AlgEquiv.smul_def]
      exact MulAction.mem_stabilizer_iff.mp hg
    simp only [RingHom.algebraMap_toAlgebra, RingHom.comp_apply, sR, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe]
    rw [MulAction.compHom_smul_def, BDeRham.smul_algebraMap_eq_algebraMap_smul,
      PadicAlgCl.smul_toBDeRhamPlus, hfix]
  obtain ⟨U, hU⟩ :=
    ρ.exists_gl_eventually_toMatrix_mul_map_smul_eq_of_periodComparisonFilter_surjective
      (F := ℤ_[ℓ]) (B := BMax ℓ) (L := BDeRham 𝓞_ℂ_[ℓ] ℓ) (E := ℤ_[ℓ]) e ((𝓝 1).comap j)
      hB hR ((isPotentiallyMaxAdmissible_iff_periodComparisonFilter_surjective j
        (ρ.restrictScalars ℤ_[ℓ])).mp h)
  refine ⟨U, hU.mono fun g hg ↦ ?_⟩
  have hact : (fun x : BDeRham 𝓞_ℂ_[ℓ] ℓ ↦ g • x) = (j g • ·) :=
    funext (MulAction.compHom_smul_def j g)
  simpa only [Matrix.map_map, RingHom.algebraMap_toAlgebra, RingHom.coe_comp, sR, hact] using hg

end TauCeti.GaloisRep
