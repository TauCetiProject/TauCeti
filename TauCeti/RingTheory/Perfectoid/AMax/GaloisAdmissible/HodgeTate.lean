/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Complex.HodgeTate.Frame
public import TauCeti.RingTheory.Perfectoid.AMax.GaloisAdmissible.Basic
import TauCeti.NumberTheory.Padics.Complex.FixedPoints
import TauCeti.RingTheory.Perfectoid.AMax.GaloisAdmissible.BDeRham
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

variable {ℓ : ℕ} [Fact ℓ.Prime] {Γ R T : Type*} [Monoid Γ] [AddCommGroup T] [Module ℤ_[ℓ] T]

section CommSemiring

variable [CommSemiring R] [Algebra ℤ_[ℓ] R] [Module R T] [IsScalarTower ℤ_[ℓ] R T]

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
  obtain ⟨ε, hε⟩ := PreTilt.exists_isPrimitiveRootSystem (A := 𝓞_ℂ_[ℓ]) (p := ℓ)
  obtain ⟨U, hinv⟩ := h.exists_gl_eventually_toMatrix_mul_map_smul_eq e δ
  obtain ⟨-, -, W, k, hW, -, -, hcols⟩ :=
    PadicComplexInt.exists_hodge_frame hε (Filter.map_comap_of_mem hj).ge U.isUnit hinv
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

end CommSemiring

section CommRing

variable [CommRing R] [Algebra ℤ_[ℓ] R] [Module R T] [IsScalarTower ℤ_[ℓ] R T]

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

end CommRing

end TauCeti.GaloisRep
