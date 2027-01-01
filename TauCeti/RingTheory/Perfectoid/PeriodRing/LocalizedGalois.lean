/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.BDeRham.Galois.Invariants
public import TauCeti.RingTheory.Perfectoid.Cyclotomic.Period.PadicComplex
public import TauCeti.RingTheory.Perfectoid.PeriodRing.BDeRham.Basic

/-!
# Galois invariants of `B_max` and `B_cris`

Let `𝓞_ℂ_[p]` be the ring of integers of `ℂ_p` and `K` a finite extension of `ℚ_p` in the algebraic
closure of `ℚ_p`. The absolute Galois group of `K` acts on the period rings of `𝓞_ℂ_[p]`, and the
injective maps `B_cris → B_max → B_dR` are equivariant. Therefore the invariants of `B_max` and of
`B_cris` lie in `K`, the field of invariants of `B_dR`.

## Main results

* `PadicComplexInt.exists_bMax_toBDeRham_eq_of_forall_smul_eq`,
  `PadicComplexInt.exists_bCris_toBDeRham_eq_of_forall_smul_eq`: an element of `B_max` or `B_cris`
  fixed by `Gal(PadicAlgCl p / K)` lies in `K`, viewed in `B_dR`.
* `PadicComplexInt.exists_bMax_toBDeRham_eq_mul_of_eventually_mul_smul_eq`: a ratio of elements of
  `B_max` that is fixed by all `σ` near `1` lies in a finite extension of `ℚ_p`.
* `PadicComplexInt.bMax_toBDeRham_algebraMap_padicInt`: on `ℤ_p`, the comparison map
  `B_max → B_dR` agrees with `ℤ_p → PadicAlgCl p → B_dR⁺ → B_dR`.

## Provenance

`PadicComplexInt.exists_bMax_toBDeRham_eq_mul_of_eventually_mul_smul_eq` corresponds to the first
step of `New.Period.Bmax.exists_witt_ratio` in
`src/Lib/PadicHodge/Crystalline/FixedRatios.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC), descending from https://github.com/lsernau/grh-lean.

## References

* J.-M. Fontaine, *Le corps des périodes p-adiques*, Astérisque **223** (1994), §1.5.
* P. Colmez, *Théorie d'Iwasawa des représentations de de Rham d'un corps local*, Ann. of Math.
  **148** (1998), §III.
-/

public section

open _root_.WittVector Filter RingTheory.Sequence TauCeti.Perfectoid

open scoped Topology

namespace TauCeti.PadicComplexInt

variable {p : ℕ} [Fact p.Prime]

section Invariants

variable {K : Type*} [Field K] [Algebra ℚ_[p] K] [Algebra K (PadicAlgCl p)]
  [IsScalarTower ℚ_[p] K (PadicAlgCl p)] [FiniteDimensional ℚ_[p] K]

/-- For `K / ℚ_p` finite, an element of `B_max` fixed by `Gal(PadicAlgCl p / K)` lies in `K`,
viewed in `B_dR`. -/
theorem exists_bMax_toBDeRham_eq_of_forall_smul_eq {y : BMax p 𝓞_ℂ_[p]}
    (hy : ∀ σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p, σ • y = y) :
    ∃ a : K, BMax.toBDeRham p (exists_ker_fontaineTheta_eq_span p) y =
      algebraMap (BDeRhamPlus 𝓞_ℂ_[p] p) (BDeRham 𝓞_ℂ_[p] p)
        (PadicAlgCl.toBDeRhamPlus p (algebraMap K (PadicAlgCl p) a)) :=
  forall_smul_bDeRham_eq_iff.mp fun σ ↦ by rw [← BMax.toBDeRham_smul, hy]

/-- For `K / ℚ_p` finite, an element of `B_cris` fixed by `Gal(PadicAlgCl p / K)` lies in `K`,
viewed in `B_dR`. -/
theorem exists_bCris_toBDeRham_eq_of_forall_smul_eq {x : BCris p 𝓞_ℂ_[p]}
    (hx : ∀ σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p, σ • x = x) :
    ∃ a : K, BCris.toBDeRham p (exists_ker_fontaineTheta_eq_span p) x =
      algebraMap (BDeRhamPlus 𝓞_ℂ_[p] p) (BDeRham 𝓞_ℂ_[p] p)
        (PadicAlgCl.toBDeRhamPlus p (algebraMap K (PadicAlgCl p) a)) :=
  forall_smul_bDeRham_eq_iff.mp fun σ ↦ by rw [← BCris.toBDeRham_smul, hx]

end Invariants

/-- If `b ≠ 0` and `b * σ a = σ b * a` in `B_max` for all `σ` near `1` in
`Gal(PadicAlgCl p / ℚ_p)`, then `a = α b` in `B_dR` for some `α` in a finite extension of
`ℚ_p`. -/
theorem exists_bMax_toBDeRham_eq_mul_of_eventually_mul_smul_eq {a b : BMax p 𝓞_ℂ_[p]} (hb : b ≠ 0)
    (h : ∀ᶠ σ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p in 𝓝 1, b * σ • a = σ • b * a) :
    ∃ E : IntermediateField ℚ_[p] (PadicAlgCl p), FiniteDimensional ℚ_[p] E ∧
      ∃ α ∈ E, BMax.toBDeRham p (exists_ker_fontaineTheta_eq_span p) a =
        algebraMap (BDeRhamPlus 𝓞_ℂ_[p] p) (BDeRham 𝓞_ℂ_[p] p) (PadicAlgCl.toBDeRhamPlus p α) *
          BMax.toBDeRham p (exists_ker_fontaineTheta_eq_span p) b := by
  refine exists_eq_toBDeRhamPlus_mul_of_eventually_mul_smul_eq
    (fun h0 ↦ hb (BMax.toBDeRham_injective p _ (h0.trans (map_zero _).symm))) ?_
  filter_upwards [h] with σ hσ
  rw [← BMax.toBDeRham_smul, ← BMax.toBDeRham_smul, ← map_mul, hσ, map_mul]

open scoped TauCeti.Perfectoid.ACris in
/-- On `ℤ_p`, the comparison map `B_max → B_dR` agrees with `ℤ_p → PadicAlgCl p → B_dR⁺ → B_dR`. -/
@[simp]
theorem bMax_toBDeRham_algebraMap_padicInt (c : ℤ_[p]) :
    BMax.toBDeRham p (exists_ker_fontaineTheta_eq_span p)
        (algebraMap ℤ_[p] (BMax p 𝓞_ℂ_[p]) c) =
      algebraMap (BDeRhamPlus 𝓞_ℂ_[p] p) (BDeRham 𝓞_ℂ_[p] p)
        (PadicAlgCl.toBDeRhamPlus p (algebraMap ℤ_[p] (PadicAlgCl p) c)) := by
  rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (BMax p 𝓞_ℂ_[p]), AlgHom.commutes,
    IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (PadicAlgCl p), PadicAlgCl.toBDeRhamPlus_padic,
    ← IsScalarTower.algebraMap_apply ℚ_[p] (BDeRhamPlus 𝓞_ℂ_[p] p)]

end TauCeti.PadicComplexInt
