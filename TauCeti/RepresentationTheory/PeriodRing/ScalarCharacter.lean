/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.PeriodRing.Filter
public import TauCeti.RepresentationTheory.PeriodRing.LinearExtension.Basic

import Mathlib.Algebra.Polynomial.Eval.Coeff

/-!
# Admissibility and linear Frobenius action for scalar characters with a unit period

Let `B` be a commutative `F`-algebra (such as `B_max`), `T` a commutative `R`-algebra over `F`,
and `ρ : Representation F G T` a representation acting on `T` by scalars `a : G → R` along a
filter `l : Filter G`. If `B ⊗[F] T` admits a unit period `z` on which `G` acts via an inverse
scalar `b : G → R` along `l`, then `(1 ⊗ x) * z` spans `B ⊗[F] T`
(`span_range_one_tmul_mul_eq_top`), lies in `ρ.periodInvariantsFilter B E l`
(`one_tmul_mul_mem_periodInvariantsFilter`), and makes `ρ` admissible along `l`
(`periodComparisonFilter_surjective_of_unit_period`,
`periodComparison_surjective_of_unit_period`). If `φ : B →ₐ[F] B` fixes `z` and `f` acts by `c : R`,
then any `B`-linear extension of `φ ⊗ f` equals `(Algebra.lsmul F F T c).baseChange B` and is
annihilated by `X - C c` (`eq_lsmul_baseChange_of_unit_period`,
`eval₂_X_sub_C_eq_zero_of_unit_period`, `periodLinearExt_eq_lsmul_baseChange_of_unit_period`,
`eval₂_X_sub_C_periodLinearExt_eq_zero_of_unit_period`).

## References

* B. Conrad, *Lifting global representations with local properties* (preprint, 2011), Appendix B.
* J.-P. Serre, *Abelian `ℓ`-adic representations and elliptic curves* (1968), III, Appendix.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
`src/Lib/PadicHodge/Characters.lean` (`New.Period.span_range_one_tmul_mul_eq_top`,
`New.Period.one_tmul_mul_toBmaxTensor_mem_dpcris`, `New.Period.isPotentiallyCrystalline_of_period`,
`New.Period.isKilledBy_X_sub_C_of_unramified_char`).
-/

public section

open Filter Module Polynomial TensorProduct
open scoped Polynomial TensorProduct

namespace Representation

section Semiring

variable {F B R T : Type*} [CommSemiring F] [CommSemiring B] [Algebra F B]
  [CommSemiring T] [Algebra F T]

/-- For a unit `z` of `B ⊗[F] T`, the elements `(1 ⊗ x) * z` (`x : T`) span `B ⊗[F] T` over `B`. -/
theorem span_range_one_tmul_mul_eq_top {z : B ⊗[F] T} (hz : IsUnit z) :
    Submodule.span B (Set.range fun x : T ↦ (1 : B) ⊗ₜ[F] x * z) = ⊤ := by
  refine Submodule.eq_top_iff'.mpr fun w ↦ ?_
  obtain ⟨v, rfl⟩ : ∃ v : B ⊗[F] T, v * z = w := hz.unit.mulRight_bijective.surjective w
  induction v using TensorProduct.inductionOn with
  | tmul b x =>
    have hsmul : b ⊗ₜ[F] x * z = b • ((1 : B) ⊗ₜ[F] x * z) := by
      rw [← smul_mul_assoc, smul_tmul', smul_eq_mul, mul_one]
    rw [hsmul]
    exact Submodule.smul_mem _ b (Submodule.subset_span ⟨x, rfl⟩)
  | add v₁ v₂ h₁ h₂ => simpa only [add_mul] using add_mem h₁ h₂

/-- If `f : Module.End F T` acts as scalar multiplication by `a : R`, then `(φ ⊗ f) ((1 ⊗ x) * z)`
equals `(1 ⊗ (a • x)) * ((φ ⊗ id) z)`. -/
theorem tensorMap_one_tmul_mul_of_smul [CommSemiring R] [Algebra R T] {φ : B →ₐ[F] B}
    {f : Module.End F T} {a : R} (hf : ∀ x : T, f x = a • x) (x : T) (z : B ⊗[F] T) :
    TensorProduct.map φ.toLinearMap f ((1 : B) ⊗ₜ[F] x * z) =
      (1 : B) ⊗ₜ[F] (a • x) * (φ.toLinearMap.rTensor T z) := by
  induction z using TensorProduct.inductionOn with
  | tmul b t => simp [Algebra.TensorProduct.tmul_mul_tmul, hf]
  | add z₁ z₂ h₁ h₂ => simp [mul_add, h₁, h₂]

/-- If `φ : B →ₐ[F] B` fixes a unit `z ∈ B ⊗[F] T` and `f` acts as scalar multiplication by `c`,
then any `B`-linear `β` agreeing with `φ ⊗ f` on every `(1 ⊗ x) * z` equals
`(Algebra.lsmul F F T c).baseChange B`. -/
theorem eq_lsmul_baseChange_of_unit_period [CommSemiring R] [Algebra F R] [Algebra R T]
    [IsScalarTower F R T] {φ : B →ₐ[F] B} {f : Module.End F T} {c : R} (hf : ∀ x : T, f x = c • x)
    {z : B ⊗[F] T} (hz : IsUnit z) (hφz : φ.toLinearMap.rTensor T z = z)
    {β : Module.End B (B ⊗[F] T)}
    (hβ : ∀ x : T, β ((1 : B) ⊗ₜ[F] x * z) =
      TensorProduct.map φ.toLinearMap f ((1 : B) ⊗ₜ[F] x * z)) :
    β = (Algebra.lsmul F F T c).baseChange B := by
  refine LinearMap.ext_on (span_range_one_tmul_mul_eq_top hz) ?_
  rintro _ ⟨x, rfl⟩
  rw [hβ x, tensorMap_one_tmul_mul_of_smul hf, hφz]
  have hbase : ((Algebra.lsmul F F T c).baseChange B) ((1 : B) ⊗ₜ[F] x * z) =
      TensorProduct.map (AlgHom.id F B).toLinearMap (Algebra.lsmul F F T c)
        ((1 : B) ⊗ₜ[F] x * z) := rfl
  rw [hbase, tensorMap_one_tmul_mul_of_smul (fun _ ↦ rfl), AlgHom.toLinearMap_id,
    LinearMap.rTensor_id_apply]

/-- Under the hypotheses of `eq_lsmul_baseChange_of_unit_period` over rings, `X - C c` annihilates
`β`. -/
theorem eval₂_X_sub_C_eq_zero_of_unit_period {F B R T : Type*} [CommSemiring F] [CommRing B]
    [Algebra F B] [CommRing R] [Algebra F R] [CommRing T] [Algebra F T] [Algebra R T]
    [IsScalarTower F R T] {φ : B →ₐ[F] B} {f : Module.End F T} {c : R} (hf : ∀ x : T, f x = c • x)
    {z : B ⊗[F] T} (hz : IsUnit z) (hφz : φ.toLinearMap.rTensor T z = z)
    {β : Module.End B (B ⊗[F] T)}
    (hβ : ∀ x : T, β ((1 : B) ⊗ₜ[F] x * z) =
      TensorProduct.map φ.toLinearMap f ((1 : B) ⊗ₜ[F] x * z)) :
    (X - C c).eval₂
      ((Module.End.baseChangeHom F B T).comp (Algebra.lsmul F F T)).toRingHom β = 0 := by
  rw [eq_lsmul_baseChange_of_unit_period hf hz hφz hβ, eval₂_sub, eval₂_X, eval₂_C]
  exact sub_self _

end Semiring

section Admissible

variable {F G : Type*} (B E : Type*) {R T : Type*} [Field F] [Monoid G]
  [CommRing B] [Algebra F B] [MulSemiringAction G B] [SMulCommClass G F B]
  [CommSemiring E] [Algebra E B] [SMulCommClass F E B] [SMulCommClass G E B]
  [CommSemiring R] [CommRing T] [Algebra F T] [Algebra R T] {ρ : Representation F G T}

/-- If `ρ` acts by `a : G → R` along `l`, `a g * b g = 1` along `l`, and `g` multiplies `z` by
`1 ⊗ b g • 1` along `l`, then every `(1 ⊗ x) * z` lies in `ρ.periodInvariantsFilter B E l`. -/
theorem one_tmul_mul_mem_periodInvariantsFilter {l : Filter G} {a b : G → R} {z : B ⊗[F] T}
    (hρ : ∀ᶠ g in l, ∀ x : T, ρ g x = a g • x) (hab : ∀ᶠ g in l, a g * b g = 1)
    (hz : ∀ᶠ g in l, (MulSemiringAction.toAlgHom F B g).toLinearMap.rTensor T z =
      (1 : B) ⊗ₜ[F] (b g • (1 : T)) * z) (x : T) :
    (1 : B) ⊗ₜ[F] x * z ∈ ρ.periodInvariantsFilter B E l := by
  rw [mem_periodInvariantsFilter_iff]
  filter_upwards [hρ, hab, hz] with g hρg habg hzg
  rw [periodAction_apply, tensorMap_one_tmul_mul_of_smul hρg, hzg, ← mul_assoc,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, smul_mul_assoc, mul_smul_comm, mul_one,
    smul_smul, habg, one_smul]

/-- A scalar representation `ρ` along `l` admitting a unit period `z ∈ B ⊗[F] T` with inverse
scalar action along `l` is admissible along `l`. -/
theorem periodComparisonFilter_surjective_of_unit_period {l : Filter G} {a b : G → R}
    {z : B ⊗[F] T} (hz_unit : IsUnit z) (hρ : ∀ᶠ g in l, ∀ x : T, ρ g x = a g • x)
    (hab : ∀ᶠ g in l, a g * b g = 1)
    (hz : ∀ᶠ g in l, (MulSemiringAction.toAlgHom F B g).toLinearMap.rTensor T z =
      (1 : B) ⊗ₜ[F] (b g • (1 : T)) * z) :
    Function.Surjective (ρ.periodComparisonFilter B E l) := by
  rw [periodComparisonFilter_surjective_iff_span_eq_top]
  refine top_unique ((span_range_one_tmul_mul_eq_top hz_unit).ge.trans (Submodule.span_mono ?_))
  rintro _ ⟨x, rfl⟩
  exact (mem_periodInvariantsFilter_iff ρ l).mp
    (one_tmul_mul_mem_periodInvariantsFilter B E hρ hab hz x)

/-- Global admissibility of a scalar representation admitting a unit period. -/
theorem periodComparison_surjective_of_unit_period {a b : G → R} {z : B ⊗[F] T}
    (hz_unit : IsUnit z) (hρ : ∀ g x, ρ g x = a g • x) (hab : ∀ g, a g * b g = 1)
    (hz : ∀ g, (MulSemiringAction.toAlgHom F B g).toLinearMap.rTensor T z =
      (1 : B) ⊗ₜ[F] (b g • (1 : T)) * z) :
    Function.Surjective (ρ.periodComparison B E) :=
  (ρ.periodComparisonFilter_surjective_top_iff).mp <|
    periodComparisonFilter_surjective_of_unit_period B E hz_unit
      (Eventually.of_forall hρ) (Eventually.of_forall hab) (Eventually.of_forall hz)

/-- If a unit `z ∈ B ⊗[F] T` has `(1 ⊗ x) * z ∈ D_B(T)` for all `x` and is fixed by `φ`, and `f`
acts as scalar multiplication by `c`, then `ρ.periodLinearExt` of `φ ⊗ f` equals
`(Algebra.lsmul F F T c).baseChange B`. -/
theorem periodLinearExt_eq_lsmul_baseChange_of_unit_period [Algebra F R] [IsScalarTower F R T]
    {z : B ⊗[F] T} (hz_unit : IsUnit z)
    (hz_mem : ∀ x : T, (1 : B) ⊗ₜ[F] x * z ∈ ρ.periodInvariants B E)
    (hbij : Function.Bijective (ρ.periodComparison B E)) {φ : B →ₐ[F] B} {f : Module.End F T}
    {c : R} (hf : ∀ x, f x = c • x) (hφE : ∀ e : E, φ (algebraMap E B e) = algebraMap E B e)
    (hmem : ∀ x ∈ ρ.periodInvariants B E, TensorProduct.map φ.toLinearMap f x ∈
      ρ.periodInvariants B E) (hφz : φ.toLinearMap.rTensor T z = z) :
    ρ.periodLinearExt B E hbij (ρ.periodInvariantsEnd B E φ f hφE hmem) =
      (Algebra.lsmul F F T c).baseChange B :=
  eq_lsmul_baseChange_of_unit_period hf hz_unit hφz fun x ↦ by
    rw [ρ.periodLinearExt_apply_coe hbij (ρ.periodInvariantsEnd B E φ f hφE hmem) ⟨_, hz_mem x⟩,
      periodInvariantsEnd_apply_coe]

/-- Under the hypotheses of `periodLinearExt_eq_lsmul_baseChange_of_unit_period` over rings,
`X - C c` annihilates `ρ.periodLinearExt` of `φ ⊗ f`. -/
theorem eval₂_X_sub_C_periodLinearExt_eq_zero_of_unit_period {R : Type*} [CommRing R] [Algebra F R]
    [Algebra R T] [IsScalarTower F R T] {z : B ⊗[F] T} (hz_unit : IsUnit z)
    (hz_mem : ∀ x : T, (1 : B) ⊗ₜ[F] x * z ∈ ρ.periodInvariants B E)
    (hbij : Function.Bijective (ρ.periodComparison B E)) {φ : B →ₐ[F] B} {f : Module.End F T}
    {c : R} (hf : ∀ x, f x = c • x) (hφE : ∀ e : E, φ (algebraMap E B e) = algebraMap E B e)
    (hmem : ∀ x ∈ ρ.periodInvariants B E, TensorProduct.map φ.toLinearMap f x ∈
      ρ.periodInvariants B E) (hφz : φ.toLinearMap.rTensor T z = z) :
    (X - C c).eval₂ ((Module.End.baseChangeHom F B T).comp (Algebra.lsmul F F T)).toRingHom
      (ρ.periodLinearExt B E hbij (ρ.periodInvariantsEnd B E φ f hφE hmem)) = 0 := by
  rw [periodLinearExt_eq_lsmul_baseChange_of_unit_period B E hz_unit hz_mem hbij hf hφE hmem hφz,
    eval₂_sub, eval₂_X, eval₂_C]
  exact sub_self _

end Admissible

end Representation
