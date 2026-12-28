/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.BDeRham.AlgebraicClosure
public import TauCeti.RingTheory.Perfectoid.BDeRham.Galois.Basic
import TauCeti.Algebra.Algebra.Tower
import TauCeti.FieldTheory.Galois.IsProfiniteGaloisGroup
public import TauCeti.RingTheory.Perfectoid.BDeRham.PadicComplex
import TauCeti.NumberTheory.Padics.Complex.DeRhamInvariants

/-!
# Galois invariants of `B_dR`

For a finite extension `K` of `ℚ_p`, the invariants of `Gal(PadicAlgCl p / K)` on
`B_dR = BDeRham 𝓞_ℂ_[p] p` are the image of `K` under the embedding
`PadicAlgCl.toBDeRhamPlus : PadicAlgCl p → B_dR⁺`. The proof applies Tate's theorem on the
invariants of the twists of `ℂ_p`, in the form
`TauCeti.PadicComplex.forall_smul_eq_iff_exists_eq_algebraMap`, to the discrete valuation ring
`B_dR⁺`, whose uniformizer `t = log [ε]` is multiplied by the cyclotomic character.

## Main results

* `TauCeti.PadicComplexInt.smul_bDeRhamLogarithm`: `σ t = χ(σ) t`.
* `TauCeti.PadicComplexInt.forall_smul_bDeRham_eq_iff`: `B_dR ^ Gal(PadicAlgCl p / K) = K`.
* `TauCeti.PadicComplexInt.exists_sub_bDeRham_mem_of_smul_sub_mem`: if `σ x - x` lies in a
  `B_dR⁺`-submodule `S` for every `σ ∈ Gal(PadicAlgCl p / K)`, then `x - a ∈ S` for some `a ∈ K`;
  the `S = ⊥` case is `forall_smul_bDeRham_eq_iff`.
* `TauCeti.PadicComplexInt.exists_eq_toBDeRhamPlus_mul_of_eventually_mul_smul_eq`: if `a / b` is
  fixed by all `σ` near `1`, then it lies in a finite extension of `ℚ_p`.

## Provenance

Adapted from `New.Period.BdR.exists_eq_of_forall_smul_eq` in `src/Lib/PadicHodge/TateSen.lean`
of https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC), descending from https://github.com/lsernau/grh-lean.

## References

* J.-M. Fontaine, *Le corps des périodes p-adiques*, Astérisque 223 (1994), §1.5.
-/

public section

open Filter
open scoped Topology

namespace TauCeti.PadicComplexInt

variable {p : ℕ} [Fact p.Prime]

local notation "O" => 𝓞_ℂ_[p]

variable {K : Type*} [Field K] [Algebra ℚ_[p] K] [Algebra K (PadicAlgCl p)]
  [IsScalarTower ℚ_[p] K (PadicAlgCl p)]

/-- `σ ∈ Gal(PadicAlgCl p / K)` multiplies the period `t = log [ε]` of `B_dR⁺` by the cyclotomic
character `χ(σ)`. -/
theorem smul_bDeRhamLogarithm {ε : PreTilt O p} (hε : ε.untilt = 1)
    (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) :
    σ • PreTilt.bDeRhamLogarithm ε hε =
      PadicAlgCl.toBDeRhamPlus p (algebraMap ℚ_[p] (PadicAlgCl p)
        ((cyclotomicCharacter (PadicAlgCl p) p σ.toRingEquiv : ℤ_[p]) : ℚ_[p])) *
        PreTilt.bDeRhamLogarithm ε hε := by
  rw [smul_bDeRhamPlus_eq, ← bDeRhamPlusGaloisAction_apply,
    bDeRhamPlusGaloisAction_bDeRhamLogarithm, PadicAlgCl.toBDeRhamPlus_padicInt]

/-- **The Galois invariants of `B_dR`**: for `K / ℚ_p` finite, an element of `B_dR` is fixed by
`Gal(PadicAlgCl p / K)` if and only if it lies in `K`. -/
theorem forall_smul_bDeRham_eq_iff [FiniteDimensional ℚ_[p] K] {x : BDeRham O p} :
    (∀ σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p, σ • x = x) ↔
      ∃ a : K, x = algebraMap (BDeRhamPlus O p) (BDeRham O p)
        (PadicAlgCl.toBDeRhamPlus p (algebraMap K (PadicAlgCl p) a)) := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · have : IsGalois K (PadicAlgCl p) := .tower_top_of_isGalois ℚ_[p] K (PadicAlgCl p)
    let j : (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) :=
      AlgEquiv.restrictScalarsHom ℚ_[p]
    have hj : Set.range j ∈ 𝓝 1 :=
      (IsProfiniteGaloisGroup.isOpenEmbedding_of_smul_eq_smul (Ω := PadicAlgCl p) ℚ_[p] K j
        (AlgEquiv.restrictScalarsHom_smul (R := ℚ_[p]))).isOpen_range.mem_nhds ⟨1, map_one _⟩
    obtain ⟨ε, hε⟩ := PreTilt.exists_isPrimitiveRootSystem (A := O) (p := p)
    let : Field (BDeRham O p) := (bDeRham_isField p ℂ_[p] O).toField
    have : IsFractionRing (BDeRhamPlus O p) (BDeRham O p) := bDeRham_isFractionRing p ℂ_[p] O
    obtain ⟨a, ha, h⟩ := (PadicComplex.forall_smul_eq_iff_exists_eq_algebraMap j hj
      (fun g r ↦ BDeRham.smul_algebraMap_eq_algebraMap_smul p g r)
      (bDeRhamPlusResidue O p ℂ_[p])
      (fun g r ↦ (PadicComplexInt.bDeRhamPlusResidue_smul g r).trans
        (UniformSpace.Completion.algEquiv_restrictScalars_smul g _).symm)
      (PadicAlgCl.toBDeRhamPlus p) (PadicAlgCl.bDeRhamPlusResidue_toBDeRhamPlus p)
      (fun g a ↦ PadicAlgCl.smul_toBDeRhamPlus g a) (irreducible_bDeRhamLogarithm hε)
      (fun g ↦ smul_bDeRhamLogarithm hε.untilt_eq_one g)).mp hx
    obtain ⟨b, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) a).mpr fun σ ↦
      (IntermediateField.mem_fixedField_iff _ _).mp ha (j σ) ⟨σ, rfl⟩
    exact ⟨b, h⟩
  · rintro ⟨a, rfl⟩ σ
    rw [BDeRham.smul_algebraMap_eq_algebraMap_smul, PadicAlgCl.smul_toBDeRhamPlus,
      AlgEquiv.commutes]

/-- **The Galois invariants of `B_dR` modulo a submodule.** For `K / ℚ_p` finite, if `σ x - x`
lies in the `B_dR⁺`-submodule `S` of `B_dR` for every `σ ∈ Gal(PadicAlgCl p / K)`, then `x - a ∈ S`
for some `a ∈ K` (embedded in `B_dR⁺` by `PadicAlgCl.toBDeRhamPlus`). This is a `B_dR` form of the
Ax–Sen–Tate theorem; the case `S = ⊥` recovers `forall_smul_bDeRham_eq_iff`. -/
theorem exists_sub_bDeRham_mem_of_smul_sub_mem [FiniteDimensional ℚ_[p] K]
    (S : Submodule (BDeRhamPlus O p) (BDeRham O p)) {x : BDeRham O p}
    (hx : ∀ σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p, σ • x - x ∈ S) :
    ∃ a : K, x - algebraMap (BDeRhamPlus O p) (BDeRham O p)
      (PadicAlgCl.toBDeRhamPlus p (algebraMap K (PadicAlgCl p) a)) ∈ S := by
  have : IsGalois K (PadicAlgCl p) := .tower_top_of_isGalois ℚ_[p] K (PadicAlgCl p)
  let j : (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) :=
    AlgEquiv.restrictScalarsHom ℚ_[p]
  have hj : Set.range j ∈ 𝓝 1 :=
    (IsProfiniteGaloisGroup.isOpenEmbedding_of_smul_eq_smul (Ω := PadicAlgCl p) ℚ_[p] K j
      (AlgEquiv.restrictScalarsHom_smul (R := ℚ_[p]))).isOpen_range.mem_nhds ⟨1, map_one _⟩
  obtain ⟨ε, hε⟩ := PreTilt.exists_isPrimitiveRootSystem (A := O) (p := p)
  let : Field (BDeRham O p) := (bDeRham_isField p ℂ_[p] O).toField
  have : IsFractionRing (BDeRhamPlus O p) (BDeRham O p) := bDeRham_isFractionRing p ℂ_[p] O
  obtain ⟨a, ha, h⟩ := PadicComplex.exists_sub_algebraMap_mem_of_smul_sub_mem j hj
    (fun g r ↦ BDeRham.smul_algebraMap_eq_algebraMap_smul p g r)
    (bDeRhamPlusResidue O p ℂ_[p])
    (fun g r ↦ (PadicComplexInt.bDeRhamPlusResidue_smul g r).trans
      (UniformSpace.Completion.algEquiv_restrictScalars_smul g _).symm)
    (PadicAlgCl.toBDeRhamPlus p) (PadicAlgCl.bDeRhamPlusResidue_toBDeRhamPlus p)
    (fun g a ↦ PadicAlgCl.smul_toBDeRhamPlus g a) (irreducible_bDeRhamLogarithm hε)
    (fun g ↦ smul_bDeRhamLogarithm hε.untilt_eq_one g) S hx
  obtain ⟨b, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) a).mpr fun σ ↦
    (IntermediateField.mem_fixedField_iff _ _).mp ha (j σ) ⟨σ, rfl⟩
  exact ⟨b, h⟩

/-- If `b ≠ 0` and `b * σ a = σ b * a` in `B_dR` for all `σ` near `1` in `Gal(PadicAlgCl p / ℚ_p)`,
then `a = α b` for some `α` in a finite extension of `ℚ_p`. -/
theorem exists_eq_toBDeRhamPlus_mul_of_eventually_mul_smul_eq {a b : BDeRham O p} (hb : b ≠ 0)
    (h : ∀ᶠ σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p in 𝓝 1, b * σ • a = σ • b * a) :
    ∃ E : IntermediateField ℚ_[p] (PadicAlgCl p), FiniteDimensional ℚ_[p] E ∧
      ∃ α ∈ E, a = algebraMap (BDeRhamPlus O p) (BDeRham O p) (PadicAlgCl.toBDeRhamPlus p α) *
        b := by
  obtain ⟨ε, hε⟩ := PreTilt.exists_isPrimitiveRootSystem (A := O) (p := p)
  let : Field (BDeRham O p) := (bDeRham_isField p ℂ_[p] O).toField
  have : IsFractionRing (BDeRhamPlus O p) (BDeRham O p) := bDeRham_isFractionRing p ℂ_[p] O
  exact PadicComplex.exists_finiteDimensional_eq_algebraMap_mul_of_eventually_mul_smul_eq
    (fun g r ↦ BDeRham.smul_algebraMap_eq_algebraMap_smul p g r) (bDeRhamPlusResidue O p ℂ_[p])
    PadicComplexInt.bDeRhamPlusResidue_smul (PadicAlgCl.toBDeRhamPlus p)
    (PadicAlgCl.bDeRhamPlusResidue_toBDeRhamPlus p) PadicAlgCl.smul_toBDeRhamPlus
    (irreducible_bDeRhamLogarithm hε) (smul_bDeRhamLogarithm hε.untilt_eq_one) hb h

end TauCeti.PadicComplexInt
