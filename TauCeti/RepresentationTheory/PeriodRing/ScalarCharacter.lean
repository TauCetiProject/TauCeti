/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.PeriodRing.Filter.Basic
public import TauCeti.RepresentationTheory.PeriodRing.LinearExtension.Basic
public import TauCeti.RepresentationTheory.PeriodRing.Regular
import TauCeti.LinearAlgebra.TensorProduct.Submodule.Basic
import TauCeti.RingTheory.TensorProduct.MulRight

/-!
# Admissibility and linear Frobenius action for scalar characters with a unit period

Let `B` be a commutative `F`-algebra (such as `B_max`), `T` a commutative `R`-algebra over `F`,
and `ρ : Representation F G T` a representation acting on `T` by scalars `a : G → R` along a
filter `l : Filter G`. If `B ⊗[F] T` admits a unit period `z` on which `G` acts via an inverse
scalar `b : G → R` along `l`, then `(1 ⊗ x) * z` lies in `ρ.periodInvariantsFilter B E l`
(`one_tmul_mul_mem_periodInvariantsFilter`), making `ρ.periodComparisonFilter B E l` and
`ρ.periodComparison B E` surjective (`periodComparisonFilter_surjective_of_unit_period`,
`periodComparison_surjective_of_unit_period`). When `B` is a regular period ring
(`TauCeti.IsRegularPeriodRing`), injectivity of `ρ.periodComparison B E` combines with surjectivity
to give full bijectivity (`periodComparison_bijective_of_unit_period`). When `ρ` acts on a module
`V` by scalars `a : G → F` along `l` and `B` itself has a unit `z` with `a g • g • z = z` along `l`,
the `z ⊗ x` with `x ∈ V` are periods that span `B ⊗[F] V`, and no algebra structure on `V` is needed
(`tmul_mem_periodInvariantsFilter`, `periodComparisonFilter_surjective_of_smul_smul_eq`,
`periodComparison_surjective_of_smul_smul_eq`). If
`φ : B →ₐ[F] B` fixes `z` and `f` acts by `c : R`, then `ρ.periodLinearExt` of `φ ⊗ f` equals
`(Algebra.lsmul F F T c).baseChange B` and is annihilated by `X - C c`
(`periodLinearExt_eq_lsmul_baseChange_of_unit_period`,
`eval₂_X_sub_C_periodLinearExt_eq_zero_of_unit_period`).

## References

* B. Conrad, *Lifting global representations with local properties* (preprint, 2011), Appendix B.
* J.-P. Serre, *Abelian `ℓ`-adic representations and elliptic curves* (1968), III, Appendix.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
`src/Lib/PadicHodge/Characters.lean` (`New.Period.one_tmul_mul_toBmaxTensor_mem_dpcris`,
`New.Period.isPotentiallyCrystalline_of_period`,
`New.Period.isKilledBy_X_sub_C_of_unramified_char`).

`Representation.periodComparisonFilter_surjective_of_smul_smul_eq` generalizes
`New.Period.isAdmissible_of_cyclotomicGp_zpow` in `src/Lib/PadicHodge/Crystalline/Basic.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC), descending from the same `grh-lean`, to an arbitrary period ring.
-/

public section

open Filter Module Polynomial TensorProduct
open scoped Polynomial TensorProduct

namespace Representation

/-- If `g` multiplies `x` by `a g` and `z ∈ B` by the inverse of `a g`, for `l`-almost all `g`, then
`z ⊗ x` is a period of `ρ` along `l`. -/
theorem tmul_mem_periodInvariantsFilter {F G B E V : Type*} [CommSemiring F] [Monoid G]
    [CommSemiring B] [Algebra F B] [MulSemiringAction G B] [SMulCommClass G F B] [CommSemiring E]
    [Algebra E B] [SMulCommClass F E B] [SMulCommClass G E B] [AddCommMonoid V] [Module F V]
    {ρ : Representation F G V} {l : Filter G} {a : G → F} {z : B} {x : V}
    (hρ : ∀ᶠ g in l, ρ g x = a g • x) (hz : ∀ᶠ g in l, a g • g • z = z) :
    z ⊗ₜ[F] x ∈ ρ.periodInvariantsFilter B E l := by
  rw [mem_periodInvariantsFilter_iff]
  filter_upwards [hρ, hz] with g hρg hzg
  rw [periodAction_tmul, hρg, ← smul_tmul, hzg]

/-- Let `ρ` act on a module `V` by the scalars `a g`, for `l`-almost all `g`. If `B` contains a unit
that `g` multiplies by the inverse of `a g`, for `l`-almost all `g`, then the comparison map of `ρ`
along `l` is surjective. -/
theorem periodComparisonFilter_surjective_of_smul_smul_eq {F G : Type*} (B E : Type*) {V : Type*}
    [CommSemiring F] [Monoid G] [CommSemiring B] [Algebra F B] [MulSemiringAction G B]
    [SMulCommClass G F B] [CommSemiring E] [Algebra E B] [SMulCommClass F E B]
    [SMulCommClass G E B] [AddCommMonoid V] [Module F V] {ρ : Representation F G V} {l : Filter G}
    {a : G → F} {z : B} (hz_unit : IsUnit z) (hρ : ∀ᶠ g in l, ∀ x, ρ g x = a g • x)
    (hz : ∀ᶠ g in l, a g • g • z = z) :
    Function.Surjective (ρ.periodComparisonFilter B E l) := by
  obtain ⟨u, rfl⟩ := hz_unit
  refine LinearMap.surjective_of_one_tmul_mem_range _ fun x ↦ ?_
  have hx : (u : B) ⊗ₜ[F] x ∈ ρ.periodInvariantsFilter B E l :=
    tmul_mem_periodInvariantsFilter (hρ.mono fun g hg ↦ hg x) hz
  exact ⟨(↑u⁻¹ : B) ⊗ₜ ⟨_, hx⟩, by simp [smul_tmul']⟩

/-- Let `ρ` act on a module `V` by the scalars `a g`. If `B` contains a unit that every `g`
multiplies by the inverse of `a g`, then the comparison map of `ρ` is surjective. -/
theorem periodComparison_surjective_of_smul_smul_eq {F G : Type*} (B E : Type*) {V : Type*}
    [CommSemiring F] [Monoid G] [CommSemiring B] [Algebra F B] [MulSemiringAction G B]
    [SMulCommClass G F B] [CommSemiring E] [Algebra E B] [SMulCommClass F E B]
    [SMulCommClass G E B] [AddCommMonoid V] [Module F V] {ρ : Representation F G V}
    {a : G → F} {z : B} (hz_unit : IsUnit z) (hρ : ∀ g x, ρ g x = a g • x)
    (hz : ∀ g, a g • g • z = z) :
    Function.Surjective (ρ.periodComparison B E) :=
  (ρ.periodComparisonFilter_surjective_top_iff).mp <|
    periodComparisonFilter_surjective_of_smul_smul_eq B E hz_unit
      (Eventually.of_forall hρ) (Eventually.of_forall hz)

section Surjective

variable {F G : Type*} (B E : Type*) {R T : Type*} [CommSemiring F] [Monoid G]
  [CommSemiring B] [Algebra F B] [MulSemiringAction G B] [SMulCommClass G F B]
  [CommSemiring E] [Algebra E B] [SMulCommClass F E B] [SMulCommClass G E B]
  [CommSemiring R] [CommSemiring T] [Algebra F T] [Algebra R T] {ρ : Representation F G T}

/-- If `ρ` acts by `a : G → R` along `l`, `a g * b g = 1` along `l`, and `g` multiplies `z` by
`1 ⊗ b g • 1` along `l`, then every `(1 ⊗ x) * z` lies in `ρ.periodInvariantsFilter B E l`. -/
theorem one_tmul_mul_mem_periodInvariantsFilter {l : Filter G} {a b : G → R} {z : B ⊗[F] T}
    (hρ : ∀ᶠ g in l, ∀ x : T, ρ g x = a g • x) (hab : ∀ᶠ g in l, a g * b g = 1)
    (hz : ∀ᶠ g in l, (MulSemiringAction.toAlgHom F B g).toLinearMap.rTensor T z =
      (1 : B) ⊗ₜ[F] (b g • (1 : T)) * z) (x : T) :
    (1 : B) ⊗ₜ[F] x * z ∈ ρ.periodInvariantsFilter B E l := by
  rw [mem_periodInvariantsFilter_iff]
  filter_upwards [hρ, hab, hz] with g hρg habg hzg
  rw [periodAction_apply, Algebra.TensorProduct.tensorMap_one_tmul_mul_of_smul hρg, hzg]
  have hba : b g * a g = 1 := (mul_comm _ _).trans habg
  simp [← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, smul_smul, hba]

/-- Comparison-map surjectivity along `l` for a scalar representation `ρ` admitting a unit period
`z ∈ B ⊗[F] T` with inverse scalar action along `l`. -/
theorem periodComparisonFilter_surjective_of_unit_period {l : Filter G} {a b : G → R}
    {z : B ⊗[F] T} (hz_unit : IsUnit z) (hρ : ∀ᶠ g in l, ∀ x : T, ρ g x = a g • x)
    (hab : ∀ᶠ g in l, a g * b g = 1)
    (hz : ∀ᶠ g in l, (MulSemiringAction.toAlgHom F B g).toLinearMap.rTensor T z =
      (1 : B) ⊗ₜ[F] (b g • (1 : T)) * z) :
    Function.Surjective (ρ.periodComparisonFilter B E l) := by
  rw [periodComparisonFilter_surjective_iff_span_eq_top]
  refine top_unique
    ((Algebra.TensorProduct.span_range_one_tmul_mul_eq_top hz_unit).ge.trans
      (Submodule.span_mono ?_))
  rintro _ ⟨x, rfl⟩
  exact one_tmul_mul_mem_periodInvariantsFilter B E hρ hab hz x

/-- Global comparison-map surjectivity for a scalar representation admitting a unit period. -/
theorem periodComparison_surjective_of_unit_period {a b : G → R} {z : B ⊗[F] T}
    (hz_unit : IsUnit z) (hρ : ∀ g x, ρ g x = a g • x) (hab : ∀ g, a g * b g = 1)
    (hz : ∀ g, (MulSemiringAction.toAlgHom F B g).toLinearMap.rTensor T z =
      (1 : B) ⊗ₜ[F] (b g • (1 : T)) * z) :
    Function.Surjective (ρ.periodComparison B E) :=
  (ρ.periodComparisonFilter_surjective_top_iff).mp <|
    periodComparisonFilter_surjective_of_unit_period B E hz_unit
      (Eventually.of_forall hρ) (Eventually.of_forall hab) (Eventually.of_forall hz)

end Surjective

section Admissible

variable {F G : Type*} (B E : Type*) {R T : Type*} [Field F] [Monoid G]
  [CommRing B] [Algebra F B] [MulSemiringAction G B] [SMulCommClass G F B]
  [CommSemiring E] [Algebra E B] [SMulCommClass F E B] [SMulCommClass G E B]
  [CommSemiring R] [CommRing T] [Algebra F T] [Algebra R T] {ρ : Representation F G T}

/-- Over a regular period ring `B`, a scalar representation admitting a unit period is
`B`-admissible (the comparison map `ρ.periodComparison B E` is bijective). -/
theorem periodComparison_bijective_of_unit_period {E : Type*} [Field E] [Algebra E B]
    [SMulCommClass F E B] [SMulCommClass G E B] (h : TauCeti.IsRegularPeriodRing F E G B)
    {a b : G → R} {z : B ⊗[F] T} (hz_unit : IsUnit z) (hρ : ∀ g x, ρ g x = a g • x)
    (hab : ∀ g, a g * b g = 1)
    (hz : ∀ g, (MulSemiringAction.toAlgHom F B g).toLinearMap.rTensor T z =
      (1 : B) ⊗ₜ[F] (b g • (1 : T)) * z) :
    Function.Bijective (ρ.periodComparison B E) :=
  ⟨ρ.periodComparison_injective h,
    periodComparison_surjective_of_unit_period B E hz_unit hρ hab hz⟩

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
  Algebra.TensorProduct.eq_lsmul_baseChange_of_unit_period hf hz_unit hφz fun x ↦ by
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
      (ρ.periodLinearExt B E hbij (ρ.periodInvariantsEnd B E φ f hφE hmem)) = 0 :=
  Algebra.TensorProduct.eval₂_X_sub_C_eq_zero_of_unit_period hf hz_unit hφz fun x ↦ by
    rw [ρ.periodLinearExt_apply_coe hbij (ρ.periodInvariantsEnd B E φ f hφE hmem) ⟨_, hz_mem x⟩,
      periodInvariantsEnd_apply_coe]

end Admissible

end Representation
