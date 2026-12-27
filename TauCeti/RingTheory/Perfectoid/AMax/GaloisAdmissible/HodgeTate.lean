/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Complex.HodgeTate.Frame
public import TauCeti.RingTheory.Perfectoid.AMax.GaloisAdmissible.Basic
import TauCeti.FieldTheory.IsAlgClosed.Factor
import TauCeti.NumberTheory.Padics.Complex.FixedPoints
import TauCeti.RepresentationTheory.PeriodRing.Filter.InvariantColumns
import TauCeti.RingTheory.Perfectoid.AMax.BDeRham.Action
import TauCeti.RingTheory.Perfectoid.BDeRham.Galois.HodgeFrame

/-!
# Hodge–Tate frames and jump multisets of potentially `B_max`-admissible representations

A potentially `B_max`-admissible representation `ρ` of a monoid `Γ` (mapped to
`Gal(PadicAlgCl ℓ / ℚ_ℓ)` with image a neighbourhood of `1`) on a finite free module `T` over an
algebraic `ℤ_ℓ`-algebra `R` admits, for every ring homomorphism `γ : R →+* ℂ_ℓ` extending the
canonical inclusion `ℤ_ℓ → ℂ_ℓ`, a column Hodge–Tate frame `P` in any finite `R`-basis `e` of `T`
(`TauCeti.GaloisRep.IsPotentiallyMaxAdmissible.exists_isHodgeTateFrame`). Combined with
`PadicComplex.hasHodgeTateJumps_of_cols` and `PadicComplex.exists_basis_hodgeTateMaps_of_cols`,
this yields a multiset of Hodge–Tate jumps of cardinality `Module.finrank R T`
(`TauCeti.GaloisRep.IsPotentiallyMaxAdmissible.exists_hasHodgeTateJumps`).

## Main results

* `TauCeti.GaloisRep.IsPotentiallyMaxAdmissible.exists_isHodgeTateFrame`: every potentially
  `B_max`-admissible representation on a finite free `R`-module admits a column Hodge–Tate frame
  in any finite `R`-basis `e`.
* `TauCeti.GaloisRep.IsPotentiallyMaxAdmissible.exists_hasHodgeTateJumps`: the Hodge–Tate jumps of
  a potentially `B_max`-admissible representation on a finite free `R`-module form a multiset of
  cardinality `Module.finrank R T`.

## Provenance

Adapted from `New.Period.IsPotentiallyCrystalline.exists_isHodgeTateFrame` and
`New.Period.IsPotentiallyCrystalline.exists_hasJumps` in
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

variable {ℓ : ℕ} [Fact ℓ.Prime] {Γ R T : Type*} [Monoid Γ] [CommRing R] [Algebra ℤ_[ℓ] R]
  [Algebra.IsAlgebraic ℤ_[ℓ] R] [AddCommGroup T] [Module ℤ_[ℓ] T] [Module R T]
  [IsScalarTower ℤ_[ℓ] R T]

/-- Lift a ring map `γ : R →+* ℂ_ℓ` extending `ℤ_ℓ → ℂ_ℓ` from an algebraic `ℤ_ℓ`-algebra `R` to
`PadicAlgCl ℓ`. -/
private theorem exists_padicAlgCl_algHom (γ : R →+* ℂ_[ℓ])
    (hγ : ∀ c : ℤ_[ℓ],
      γ (algebraMap ℤ_[ℓ] R c) = algebraMap ℚ_[ℓ] ℂ_[ℓ] (algebraMap ℤ_[ℓ] ℚ_[ℓ] c)) :
    ∃ δ : R →ₐ[ℤ_[ℓ]] PadicAlgCl ℓ, ∀ r : R, ((δ r : PadicAlgCl ℓ) : ℂ_[ℓ]) = γ r := by
  have hmem (r : R) : γ r ∈ (algebraMap (PadicAlgCl ℓ) ℂ_[ℓ]).range := by
    obtain ⟨p, hp0, hp⟩ := Algebra.IsAlgebraic.isAlgebraic (R := ℤ_[ℓ]) r
    have hinjZ : Function.Injective (algebraMap ℤ_[ℓ] (PadicAlgCl ℓ)) := by
      rw [IsScalarTower.algebraMap_eq ℤ_[ℓ] ℚ_[ℓ] (PadicAlgCl ℓ)]
      exact (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)).injective.comp
        (FaithfulSMul.algebraMap_injective ℤ_[ℓ] ℚ_[ℓ])
    have hq : Polynomial.aeval (γ r) (p.map (algebraMap ℤ_[ℓ] (PadicAlgCl ℓ))) = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      have hcomp : (algebraMap (PadicAlgCl ℓ) ℂ_[ℓ]).comp (algebraMap ℤ_[ℓ] (PadicAlgCl ℓ)) =
          γ.comp (algebraMap ℤ_[ℓ] R) := RingHom.ext fun c ↦ by
        simp only [RingHom.comp_apply, hγ,
          IsScalarTower.algebraMap_apply ℤ_[ℓ] ℚ_[ℓ] (PadicAlgCl ℓ),
          ← IsScalarTower.algebraMap_apply ℚ_[ℓ] (PadicAlgCl ℓ) ℂ_[ℓ]]
      rw [hcomp, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def, hp, map_zero]
    exact IsAlgClosed.isIntegral_iff_mem_range.mp
      (IsAlgebraic.isIntegral
        ⟨_, ((Polynomial.map_injective _ hinjZ).ne_iff' (by simp)).mpr hp0, hq⟩)
  choose f hf using hmem
  have hinj := (algebraMap (PadicAlgCl ℓ) ℂ_[ℓ]).injective
  refine ⟨{ toFun := f
            map_one' := hinj (by simp [hf])
            map_mul' := fun x y ↦ hinj (by simp [hf])
            map_zero' := hinj (by simp [hf])
            map_add' := fun x y ↦ hinj (by simp [hf])
            commutes' := fun c ↦ hinj (by
              rw [hf, hγ, IsScalarTower.algebraMap_apply ℤ_[ℓ] ℚ_[ℓ] (PadicAlgCl ℓ),
                ← IsScalarTower.algebraMap_apply ℚ_[ℓ] (PadicAlgCl ℓ) ℂ_[ℓ]]) }, hf⟩

omit [Algebra.IsAlgebraic ℤ_[ℓ] R] in
/-- Potential `B_max`-admissibility supplies an invertible matrix `U` over `B_dR` invariant under
the twisted action of `Γ` near `1` along `δ : R →ₐ[ℤ_ℓ] PadicAlgCl ℓ`. -/
private theorem exists_bDeRham_gl_invariant {ι : Type*} [Fintype ι] [DecidableEq ι]
    {j : Γ →* (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ)}
    {ρ : Representation R Γ T} (h : IsPotentiallyMaxAdmissible j (ρ.restrictScalars ℤ_[ℓ]))
    (e : Basis ι R T) (δ : R →ₐ[ℤ_[ℓ]] PadicAlgCl ℓ) :
    ∃ U : GL ι (BDeRham 𝓞_ℂ_[ℓ] ℓ), ∀ᶠ g in Filter.comap j (𝓝 1),
      (((ρ g).toMatrix e e).map ((PadicAlgCl.toBDeRhamPlus ℓ).comp δ.toRingHom)).map
          (algebraMap (BDeRhamPlus 𝓞_ℂ_[ℓ] ℓ) (BDeRham 𝓞_ℂ_[ℓ] ℓ)) *
        (U : Matrix ι ι (BDeRham 𝓞_ℂ_[ℓ] ℓ)).map (j g • ·) = U := by
  have hε := isPrimitiveRootSystem_periodRootSystem ℓ
  let toBdR : BMax ℓ →+* BDeRham 𝓞_ℂ_[ℓ] ℓ :=
    BMaxAwayPeriod.toBDeRham (NeZero.ne (ℓ : 𝓞_ℂ_[ℓ]))
      (PadicComplexInt.ker_fontaineTheta_eq_span_xi hε)
      (maximalIdeal_bDeRhamPlus_of_isAlgClosed ℓ ℂ_[ℓ] 𝓞_ℂ_[ℓ])
  let sR : R →+* BDeRhamPlus 𝓞_ℂ_[ℓ] ℓ := (PadicAlgCl.toBDeRhamPlus ℓ).comp δ.toRingHom
  let : Field (BDeRham 𝓞_ℂ_[ℓ] ℓ) := (bDeRham_isField ℓ ℂ_[ℓ] 𝓞_ℂ_[ℓ]).toField
  let : Algebra (BMax ℓ) (BDeRham 𝓞_ℂ_[ℓ] ℓ) := toBdR.toAlgebra
  let : Algebra ℤ_[ℓ] (BDeRham 𝓞_ℂ_[ℓ] ℓ) := (toBdR.comp (algebraMap ℤ_[ℓ] (BMax ℓ))).toAlgebra
  let : Algebra R (BDeRham 𝓞_ℂ_[ℓ] ℓ) :=
    ((algebraMap (BDeRhamPlus 𝓞_ℂ_[ℓ] ℓ) (BDeRham 𝓞_ℂ_[ℓ] ℓ)).comp sR).toAlgebra
  have : IsScalarTower ℤ_[ℓ] (BMax ℓ) (BDeRham 𝓞_ℂ_[ℓ] ℓ) := ⟨fun c b x ↦ by
    simp only [Algebra.smul_def, RingHom.algebraMap_toAlgebra, RingHom.comp_apply]
    rw [Algebra.smul_def c b, map_mul, mul_assoc]⟩
  have : IsScalarTower ℤ_[ℓ] R (BDeRham 𝓞_ℂ_[ℓ] ℓ) := .of_algebraMap_eq fun c ↦ by
    simp only [RingHom.algebraMap_toAlgebra, RingHom.comp_apply, sR, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, δ.commutes]
    rw [IsScalarTower.algebraMap_apply ℤ_[ℓ] ℚ_[ℓ] (PadicAlgCl ℓ), PadicInt.algebraMap_apply,
      PadicAlgCl.toBDeRhamPlus_padicInt,
      IsScalarTower.algebraMap_apply ℤ_[ℓ] (BMaxPlus ℓ (periodRootSystem ℓ)) (BMax ℓ),
      IsScalarTower.algebraMap_apply ℤ_[ℓ] (WittVector ℓ (PreTilt 𝓞_ℂ_[ℓ] ℓ)) _,
      BMaxAwayPeriod.toBDeRham_algebraMap, BMaxPlus.toBDeRhamPlus_algebraMap]
    rfl
  let := bMaxAction j
  have := smulCommClass_bMaxAction j
  let : MulSemiringAction Γ (BDeRham 𝓞_ℂ_[ℓ] ℓ) :=
    MulSemiringAction.compHom (BDeRham 𝓞_ℂ_[ℓ] ℓ) j
  have hB (b : BMax ℓ) : ∀ᶠ g in (𝓝 1).comap j,
      algebraMap (BMax ℓ) (BDeRham 𝓞_ℂ_[ℓ] ℓ) (g • b) =
        g • algebraMap (BMax ℓ) (BDeRham 𝓞_ℂ_[ℓ] ℓ) b := .of_forall fun g ↦ by
    simp only [RingHom.algebraMap_toAlgebra]
    rw [bMaxAction_smul_def, bMaxGaloisAction_apply]
    exact BMaxAwayPeriod.toBDeRham_mapMonoidHom _ _ _
      (PadicComplexInt.isUnit_algebraMap_mapMonoidHom_period hε) (j g) b
  have hR (r : R) : ∀ᶠ g in (𝓝 1).comap j,
      g • algebraMap R (BDeRham 𝓞_ℂ_[ℓ] ℓ) r = algebraMap R (BDeRham 𝓞_ℂ_[ℓ] ℓ) r := by
    filter_upwards [(PadicComplex.mem_range_coe_iff_eventually_smul_eq.mp ⟨δ r, rfl⟩).comap j]
      with g hg
    have hfix : j g (δ r) = δ r := UniformSpace.Completion.coe_injective (X := PadicAlgCl ℓ) <|
      (UniformSpace.Completion.algEquiv_smul_coe (j g) (δ r)).symm.trans hg
    simp only [RingHom.algebraMap_toAlgebra, RingHom.comp_apply, sR, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe]
    exact (BDeRham.smul_algebraMap_eq_algebraMap_smul ℓ (j g) _).trans <| by
      rw [PadicAlgCl.smul_toBDeRhamPlus, hfix]
  obtain ⟨U, hU⟩ :=
    ρ.exists_gl_eventually_toMatrix_mul_map_smul_eq_of_periodComparisonFilter_surjective
      (F := ℤ_[ℓ]) (B := BMax ℓ) (L := BDeRham 𝓞_ℂ_[ℓ] ℓ) (E := ℤ_[ℓ]) e ((𝓝 1).comap j)
      hB hR ((isPotentiallyMaxAdmissible_iff_periodComparisonFilter_surjective j
        (ρ.restrictScalars ℤ_[ℓ])).mp h)
  refine ⟨U, hU.mono fun g hg ↦ ?_⟩
  have hact : (fun x : BDeRham 𝓞_ℂ_[ℓ] ℓ ↦ g • x) = (j g • ·) := rfl
  simpa only [Matrix.map_map, RingHom.algebraMap_toAlgebra, RingHom.coe_comp, sR, hact] using hg

/-- Every potentially `B_max`-admissible representation on a finite free module over an algebraic
`ℤ_ℓ`-algebra `R` admits, for every `γ : R →+* ℂ_ℓ` extending `ℤ_ℓ → ℂ_ℓ`, a column Hodge–Tate
frame in any finite `R`-basis `e`. -/
theorem IsPotentiallyMaxAdmissible.exists_isHodgeTateFrame {ι : Type*} [Fintype ι] [DecidableEq ι]
    {j : Γ →* (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ)} (hj : Set.range j ∈ 𝓝 1)
    {ρ : Representation R Γ T} (h : IsPotentiallyMaxAdmissible j (ρ.restrictScalars ℤ_[ℓ]))
    (e : Basis ι R T) (γ : R →+* ℂ_[ℓ])
    (hγ : ∀ c : ℤ_[ℓ],
      γ (algebraMap ℤ_[ℓ] R c) = algebraMap ℚ_[ℓ] ℂ_[ℓ] (algebraMap ℤ_[ℓ] ℚ_[ℓ] c)) :
    ∃ (P : Matrix ι ι ℂ_[ℓ]) (k : ι → ℤ),
      PadicComplex.IsHodgeTateFrame j ρ γ e P k := by
  obtain ⟨δ, hδ⟩ := exists_padicAlgCl_algHom γ hγ
  obtain ⟨U, hinv⟩ := exists_bDeRham_gl_invariant h e δ
  have hF : 𝓝 1 ≤ Filter.map j (Filter.comap j (𝓝 1)) := by
    rw [Filter.map_comap]
    exact le_inf le_rfl (Filter.le_principal_iff.mpr hj)
  obtain ⟨-, -, W, k, hW, -, -, hcols⟩ :=
    PadicComplexInt.exists_hodge_frame (isPrimitiveRootSystem_periodRootSystem ℓ) hF U.isUnit hinv
  have hθsR : (bDeRhamPlusResidue 𝓞_ℂ_[ℓ] ℓ ℂ_[ℓ] ∘
      (PadicAlgCl.toBDeRhamPlus ℓ).comp δ.toRingHom) = γ :=
    funext fun r ↦ by
      simp only [Function.comp_apply, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        PadicAlgCl.bDeRhamPlusResidue_toBDeRhamPlus, hδ]
  refine ⟨W.map (bDeRhamPlusResidue 𝓞_ℂ_[ℓ] ℓ ℂ_[ℓ]), k,
    (PadicComplex.isHodgeTateFrame_iff e _ k).mpr
      ⟨hW.map (bDeRhamPlusResidue 𝓞_ℂ_[ℓ] ℓ ℂ_[ℓ]).mapMatrix, ?_⟩⟩
  filter_upwards [hcols] with g hg l
  simpa only [Matrix.map_map, hθsR] using hg l

/-- For a potentially `B_max`-admissible representation on a finite free module `T` over an
algebraic `ℤ_ℓ`-algebra `R` and any `γ : R →+* ℂ_ℓ` extending `ℤ_ℓ → ℂ_ℓ`, the Hodge–Tate jumps
at `γ` form a multiset of cardinality `Module.finrank R T`. -/
theorem IsPotentiallyMaxAdmissible.exists_hasHodgeTateJumps [Module.Free R T] [Module.Finite R T]
    {j : Γ →* (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ)} (hj : Set.range j ∈ 𝓝 1)
    {ρ : Representation R Γ T} (h : IsPotentiallyMaxAdmissible j (ρ.restrictScalars ℤ_[ℓ]))
    (γ : R →+* ℂ_[ℓ])
    (hγ : ∀ c : ℤ_[ℓ],
      γ (algebraMap ℤ_[ℓ] R c) = algebraMap ℚ_[ℓ] ℂ_[ℓ] (algebraMap ℤ_[ℓ] ℚ_[ℓ] c)) :
    ∃ J : Multiset ℤ, J.card = Module.finrank R T ∧
      PadicComplex.HasHodgeTateJumps j ρ γ J := by
  have : Nontrivial R := RingHom.domain_nontrivial γ
  let e := Module.Free.chooseBasis R T
  obtain ⟨δ, hδ⟩ := exists_padicAlgCl_algHom γ hγ
  obtain ⟨P, k, hP⟩ := h.exists_isHodgeTateFrame hj e γ hγ
  have hγ_fix (r : R) : ∀ᶠ g in Filter.comap j (𝓝 1), j g • γ r = γ r :=
    (PadicComplex.mem_range_coe_iff_eventually_smul_eq.mp ⟨δ r, hδ r⟩).comap j
  refine ⟨Finset.univ.val.map k, ?_, PadicComplex.hasHodgeTateJumps_of_cols hj hγ_fix hP⟩
  rw [Multiset.card_map, Finset.card_val, Finset.card_univ, Module.finrank_eq_card_basis e]

end TauCeti.GaloisRep
