/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Complex.HodgeTate.Frame
public import TauCeti.RingTheory.Perfectoid.AMax.GaloisAdmissible.Basic
import TauCeti.NumberTheory.Padics.Complex.FixedPoints
import TauCeti.RepresentationTheory.PeriodRing.Filter.InvariantColumns
import TauCeti.RingTheory.Perfectoid.AMax.BDeRham.Action
import TauCeti.RingTheory.Perfectoid.BDeRham.Galois.HodgeFrame

/-!
# Hodge–Tate frames and jump multisets of potentially `B_max`-admissible representations

Let `ρ` be a potentially `B_max`-admissible representation of a monoid `Γ`, mapped to
`Gal(PadicAlgCl ℓ / ℚ_ℓ)` with image a neighbourhood of `1`, on a finite free module `T` over a
`ℤ_ℓ`-algebra `R`. For every `δ : R →ₐ[ℤ_ℓ] PadicAlgCl ℓ`, with composite `γ : R →+* ℂ_ℓ`, it
admits a column Hodge–Tate frame at `γ` in any finite `R`-basis of `T`, and hence a multiset of
Hodge–Tate jumps of cardinality `Module.finrank R T`. When `R` is algebraic over `ℤ_ℓ`, every
`γ : R →+* ℂ_ℓ` extending the canonical map `ℤ_ℓ → ℂ_ℓ` is such a composite.

## Main results

* `TauCeti.GaloisRep.IsPotentiallyMaxAdmissible.exists_isHodgeTateFrame_of_algHom`: `ρ` admits a
  column Hodge–Tate frame at the composite of `δ : R →ₐ[ℤ_ℓ] PadicAlgCl ℓ` with
  `PadicAlgCl ℓ → ℂ_ℓ`, in any finite `R`-basis.
* `TauCeti.GaloisRep.IsPotentiallyMaxAdmissible.exists_isHodgeTateFrame`: for `R` algebraic over
  `ℤ_ℓ`, the same at every `γ : R →+* ℂ_ℓ` extending `ℤ_ℓ → ℂ_ℓ`.
* `TauCeti.GaloisRep.IsPotentiallyMaxAdmissible.exists_hasHodgeTateJumps_of_algHom` and
  `TauCeti.GaloisRep.IsPotentiallyMaxAdmissible.exists_hasHodgeTateJumps`: in the same two
  settings, the Hodge–Tate jumps of `ρ` form a multiset of cardinality `Module.finrank R T`.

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
  [AddCommGroup T] [Module ℤ_[ℓ] T] [Module R T] [IsScalarTower ℤ_[ℓ] R T]

/-- On `ℤ_ℓ`, the map `B_max → B_dR` agrees with `ℤ_ℓ → PadicAlgCl ℓ → B_dR⁺ → B_dR`. -/
private theorem toBDeRham_algebraMap_padicInt (c : ℤ_[ℓ]) :
    BMaxAwayPeriod.toBDeRham (NeZero.ne (ℓ : 𝓞_ℂ_[ℓ]))
        (PadicComplexInt.ker_fontaineTheta_eq_span_xi (isPrimitiveRootSystem_periodRootSystem ℓ))
        (maximalIdeal_bDeRhamPlus_of_isAlgClosed ℓ ℂ_[ℓ] 𝓞_ℂ_[ℓ]) (algebraMap ℤ_[ℓ] (BMax ℓ) c) =
      algebraMap (BDeRhamPlus 𝓞_ℂ_[ℓ] ℓ) (BDeRham 𝓞_ℂ_[ℓ] ℓ)
        (PadicAlgCl.toBDeRhamPlus ℓ (algebraMap ℤ_[ℓ] (PadicAlgCl ℓ) c)) := by
  have hBMax : algebraMap ℤ_[ℓ] (BMax ℓ) c = algebraMap (BMaxPlus ℓ (periodRootSystem ℓ)) (BMax ℓ)
      (algebraMap (_root_.WittVector ℓ (PreTilt 𝓞_ℂ_[ℓ] ℓ)) _
        (WittVector.padicIntHom ℓ (PreTilt 𝓞_ℂ_[ℓ] ℓ) c)) := by
    rw [IsScalarTower.algebraMap_apply ℤ_[ℓ] (BMaxPlus ℓ (periodRootSystem ℓ)) (BMax ℓ),
      IsScalarTower.algebraMap_apply ℤ_[ℓ] (_root_.WittVector ℓ (PreTilt 𝓞_ℂ_[ℓ] ℓ)) _,
      RingHom.algebraMap_toAlgebra]
  rw [hBMax, BMaxAwayPeriod.toBDeRham_algebraMap, BMaxPlus.toBDeRhamPlus_algebraMap,
    IsScalarTower.algebraMap_apply ℤ_[ℓ] ℚ_[ℓ] (PadicAlgCl ℓ), PadicInt.algebraMap_apply,
    PadicAlgCl.toBDeRhamPlus_padicInt]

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
  have : IsScalarTower ℤ_[ℓ] (BMax ℓ) (BDeRham 𝓞_ℂ_[ℓ] ℓ) :=
    IsScalarTower.of_algebraMap_eq' (R := ℤ_[ℓ]) (S := BMax ℓ) (A := BDeRham 𝓞_ℂ_[ℓ] ℓ) rfl
  have : IsScalarTower ℤ_[ℓ] R (BDeRham 𝓞_ℂ_[ℓ] ℓ) := .of_algebraMap_eq fun c ↦ by
    simp only [RingHom.algebraMap_toAlgebra, RingHom.comp_apply, sR, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, δ.commutes]
    exact toBDeRham_algebraMap_padicInt c
  let := bMaxAction j
  have := smulCommClass_bMaxAction j
  let : MulSemiringAction Γ (BDeRham 𝓞_ℂ_[ℓ] ℓ) :=
    MulSemiringAction.compHom (BDeRham 𝓞_ℂ_[ℓ] ℓ) j
  have hB (b : BMax ℓ) : ∀ᶠ g in (𝓝 1).comap j,
      algebraMap (BMax ℓ) (BDeRham 𝓞_ℂ_[ℓ] ℓ) (g • b) =
        g • algebraMap (BMax ℓ) (BDeRham 𝓞_ℂ_[ℓ] ℓ) b := .of_forall fun g ↦ by
    simp only [RingHom.algebraMap_toAlgebra]
    rw [bMaxAction_smul_def, bMaxGaloisAction_apply, MulAction.compHom_smul_def]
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

/-- Let `j` map `Γ` to `Gal(PadicAlgCl ℓ / ℚ_ℓ)` with image containing a neighbourhood of `1`. A
potentially `B_max`-admissible representation along `j` on a finite free module over a
`ℤ_ℓ`-algebra `R` admits, for every `δ : R →ₐ[ℤ_ℓ] PadicAlgCl ℓ`, a column Hodge–Tate frame at
the composite `R → PadicAlgCl ℓ → ℂ_ℓ` in any finite `R`-basis `e`. -/
theorem IsPotentiallyMaxAdmissible.exists_isHodgeTateFrame_of_algHom {ι : Type*} [Fintype ι]
    [DecidableEq ι] {j : Γ →* (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ)} (hj : Set.range j ∈ 𝓝 1)
    {ρ : Representation R Γ T} (h : IsPotentiallyMaxAdmissible j (ρ.restrictScalars ℤ_[ℓ]))
    (e : Basis ι R T) (δ : R →ₐ[ℤ_[ℓ]] PadicAlgCl ℓ) :
    ∃ (P : Matrix ι ι ℂ_[ℓ]) (k : ι → ℤ), PadicComplex.IsHodgeTateFrame j ρ
      ((algebraMap (PadicAlgCl ℓ) ℂ_[ℓ]).comp (δ : R →+* PadicAlgCl ℓ)) e P k := by
  obtain ⟨U, hinv⟩ := exists_bDeRham_gl_invariant h e δ
  obtain ⟨-, -, W, k, hW, -, -, hcols⟩ :=
    PadicComplexInt.exists_hodge_frame (isPrimitiveRootSystem_periodRootSystem ℓ)
      (Filter.map_comap_of_mem hj).ge U.isUnit hinv
  have hθsR : (bDeRhamPlusResidue 𝓞_ℂ_[ℓ] ℓ ℂ_[ℓ] ∘
      (PadicAlgCl.toBDeRhamPlus ℓ).comp δ.toRingHom) =
        (algebraMap (PadicAlgCl ℓ) ℂ_[ℓ]).comp (δ : R →+* PadicAlgCl ℓ) :=
    funext fun r ↦ by
      simp only [Function.comp_apply, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        PadicAlgCl.bDeRhamPlusResidue_toBDeRhamPlus, PadicComplex.coe_eq]
  refine ⟨W.map (bDeRhamPlusResidue 𝓞_ℂ_[ℓ] ℓ ℂ_[ℓ]), k,
    (PadicComplex.isHodgeTateFrame_iff e _ k).mpr
      ⟨hW.map (bDeRhamPlusResidue 𝓞_ℂ_[ℓ] ℓ ℂ_[ℓ]).mapMatrix, ?_⟩⟩
  filter_upwards [hcols] with g hg l
  simpa only [Matrix.map_map, hθsR] using hg l

/-- Let `j` map `Γ` to `Gal(PadicAlgCl ℓ / ℚ_ℓ)` with image containing a neighbourhood of `1`. A
potentially `B_max`-admissible representation along `j` on a finite free module over an algebraic
`ℤ_ℓ`-algebra `R` admits, for every `γ : R →+* ℂ_ℓ` extending `ℤ_ℓ → ℂ_ℓ`, a column Hodge–Tate
frame in any finite `R`-basis `e`. -/
theorem IsPotentiallyMaxAdmissible.exists_isHodgeTateFrame [Algebra.IsAlgebraic ℤ_[ℓ] R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {j : Γ →* (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ)} (hj : Set.range j ∈ 𝓝 1)
    {ρ : Representation R Γ T} (h : IsPotentiallyMaxAdmissible j (ρ.restrictScalars ℤ_[ℓ]))
    (e : Basis ι R T) (γ : R →+* ℂ_[ℓ])
    (hγ : ∀ c : ℤ_[ℓ],
      γ (algebraMap ℤ_[ℓ] R c) = algebraMap ℚ_[ℓ] ℂ_[ℓ] (algebraMap ℤ_[ℓ] ℚ_[ℓ] c)) :
    ∃ (P : Matrix ι ι ℂ_[ℓ]) (k : ι → ℤ),
      PadicComplex.IsHodgeTateFrame j ρ γ e P k := by
  obtain ⟨δ, rfl, -⟩ := PadicComplex.existsUnique_algHom_algebraMap_comp_eq γ hγ
  exact h.exists_isHodgeTateFrame_of_algHom hj e δ

/-- Let `j` map `Γ` to `Gal(PadicAlgCl ℓ / ℚ_ℓ)` with image containing a neighbourhood of `1`. For
a potentially `B_max`-admissible representation along `j` on a finite free module `T` over a
`ℤ_ℓ`-algebra `R` and any `δ : R →ₐ[ℤ_ℓ] PadicAlgCl ℓ`, the Hodge–Tate jumps at the composite
`R → PadicAlgCl ℓ → ℂ_ℓ` form a multiset of cardinality `Module.finrank R T`. -/
theorem IsPotentiallyMaxAdmissible.exists_hasHodgeTateJumps_of_algHom [Module.Free R T]
    [Module.Finite R T] {j : Γ →* (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ)} (hj : Set.range j ∈ 𝓝 1)
    {ρ : Representation R Γ T} (h : IsPotentiallyMaxAdmissible j (ρ.restrictScalars ℤ_[ℓ]))
    (δ : R →ₐ[ℤ_[ℓ]] PadicAlgCl ℓ) :
    ∃ J : Multiset ℤ, J.card = Module.finrank R T ∧ PadicComplex.HasHodgeTateJumps j ρ
      ((algebraMap (PadicAlgCl ℓ) ℂ_[ℓ]).comp (δ : R →+* PadicAlgCl ℓ)) J := by
  have : Nontrivial R := RingHom.domain_nontrivial (δ : R →+* PadicAlgCl ℓ)
  let e := Module.Free.chooseBasis R T
  obtain ⟨P, k, hP⟩ := h.exists_isHodgeTateFrame_of_algHom hj e δ
  refine ⟨Finset.univ.val.map k, ?_, PadicComplex.hasHodgeTateJumps_of_cols hj (fun r ↦
    (PadicComplex.mem_range_coe_iff_eventually_smul_eq.mp
      ⟨δ r, PadicComplex.coe_eq ℓ (δ r)⟩).comap j) hP⟩
  rw [Multiset.card_map, Finset.card_val, Finset.card_univ, Module.finrank_eq_card_basis e]

/-- Let `j` map `Γ` to `Gal(PadicAlgCl ℓ / ℚ_ℓ)` with image containing a neighbourhood of `1`. For
a potentially `B_max`-admissible representation along `j` on a finite free module `T` over an
algebraic `ℤ_ℓ`-algebra `R` and any `γ : R →+* ℂ_ℓ` extending `ℤ_ℓ → ℂ_ℓ`, the Hodge–Tate jumps
at `γ` form a multiset of cardinality `Module.finrank R T`. -/
theorem IsPotentiallyMaxAdmissible.exists_hasHodgeTateJumps [Algebra.IsAlgebraic ℤ_[ℓ] R]
    [Module.Free R T] [Module.Finite R T]
    {j : Γ →* (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ)} (hj : Set.range j ∈ 𝓝 1)
    {ρ : Representation R Γ T} (h : IsPotentiallyMaxAdmissible j (ρ.restrictScalars ℤ_[ℓ]))
    (γ : R →+* ℂ_[ℓ])
    (hγ : ∀ c : ℤ_[ℓ],
      γ (algebraMap ℤ_[ℓ] R c) = algebraMap ℚ_[ℓ] ℂ_[ℓ] (algebraMap ℤ_[ℓ] ℚ_[ℓ] c)) :
    ∃ J : Multiset ℤ, J.card = Module.finrank R T ∧
      PadicComplex.HasHodgeTateJumps j ρ γ J := by
  obtain ⟨δ, rfl, -⟩ := PadicComplex.existsUnique_algHom_algebraMap_comp_eq γ hγ
  exact h.exists_hasHodgeTateJumps_of_algHom hj δ

end TauCeti.GaloisRep
