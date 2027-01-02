/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Derivation.Quotient.NormalSequence
public import TauCeti.RingTheory.Kaehler.Basic
import TauCeti.RingTheory.Derivation.Basic

/-!
# The conormal sequence of an ideal of a topological algebra

Let `A` be a topological algebra over a commutative ring `k`, and `I` an ideal of `A`. Let
`d : A → Ω` be a continuous derivation into a topological `A`-module, for instance the module of
continuous differentials of `A`. On `I` it induces a continuous linear map from the Hausdorff
conormal module to the Hausdorff reduction of `Ω` modulo `I`,

`I ⧸ closure (I ^ 2) → Ω ⧸ closure (I Ω)`, `[x] ↦ [dx]`

(`Ideal.conormalToDifferential`). It is the first map of the conormal sequence

`0 → I ⧸ closure (I ^ 2) → Ω ⧸ closure (I Ω) → Ω[(A ⧸ I)⁄k] → 0`.

The second map `r` sends `[da]` to the differential of the class of `a`. It exists when the
derivation `A → Ω[(A ⧸ I)⁄k]` factors through `d` and a linear map on `Ω` which vanishes on the
closure of `I Ω`; this file takes `r` as given.

Suppose that the projection `A → A ⧸ I` has a section `σ` which is a homomorphism of algebras. The
section defines a map `Ω[(A ⧸ I)⁄k] → Ω ⧸ closure (I Ω)`, `dx ↦ [d (σ x)]`
(`Derivation.kaehlerSection`), which is a section of `r`. It also defines the
derivation `a ↦ [a - σ (a mod I)]` with values in the conormal module
(`AlgHom.sectionDerivation`). If this derivation factors through a continuous
linear map `ρ` on the reduction of `Ω`, then `ρ` is a retraction of the first map. If moreover the
classes `[da]` generate the reduction of `Ω` topologically and the composition of `r` with its
section is continuous, the sequence is split exact.

This is the topological form of the split conormal sequence of a quotient with a section (Mathlib's
`KaehlerDifferential.exact_kerCotangentToTensor_mapBaseChange` and
`retractionKerCotangentToTensorEquivSection`).

## Main definitions

* `Ideal.conormalToDifferential`: the map `[x] ↦ [dx]`.
* `Derivation.kaehlerSection`: the map `dx ↦ [d (σ x)]`.
* `Derivation.liftOfConormalSplitting`: the factorization of a continuous derivation through
  the reduction of `Ω` defined by a splitting.

## Main results

* `Ideal.conormalToDifferential_add_kaehlerSection`: the splitting of the reduction of
  `Ω` into the conormal module and the differentials of `A ⧸ I`.
* `Ideal.exact_conormalToDifferential`: the conormal sequence is exact in the middle.
-/

public section

noncomputable section

open Topology
open scoped KaehlerDifferential

variable {k A Ω : Type*} [CommRing A] {I : Ideal A} [AddCommGroup Ω] [Module A Ω]
  [TopologicalSpace Ω] [IsTopologicalAddGroup Ω] [ContinuousConstSMul A Ω]

namespace Ideal

section CommSemiring

variable [TopologicalSpace A] [IsSemitopologicalRing A] [CommSemiring k] [Algebra k A]
  [Module k Ω] [IsScalarTower k A Ω] (d : Derivation k A Ω) (hd : Continuous d)

variable (I) in
/-- **The first map of the conormal sequence**: the map `[x] ↦ [dx]` from the Hausdorff conormal
module of `I` to the Hausdorff reduction of `Ω` modulo `I`, for a continuous derivation
`d : A → Ω`. -/
def conormalToDifferential : I.HausdorffConormal →L[A ⧸ I] I.HausdorffReduction Ω :=
  have h : Continuous fun a ↦ I.toHausdorffReduction (d a) :=
    I.toHausdorffReduction.continuous.comp hd
  (I.toHausdorffReduction.toLinearMap.compDer d).liftHausdorffConormal <| h.congr fun a ↦ by
    rw [LinearMap.compDer_apply, ContinuousLinearMap.coe_coe]

/-- The first map of the conormal sequence sends the class of `x` to the class of `dx`. -/
@[simp]
theorem conormalToDifferential_toHausdorffReduction (x : I) :
    I.conormalToDifferential d hd (I.toHausdorffReduction x) = I.toHausdorffReduction (d x) := by
  rw [conormalToDifferential, Derivation.liftHausdorffConormal_toHausdorffReduction,
    LinearMap.compDer_apply, ContinuousLinearMap.coe_coe]

/-- A map `ρ` through which the derivation `a ↦ [a - σ (a mod I)]` factors is a retraction of the
first map of the conormal sequence. In particular the first map is then injective. -/
theorem leftInverse_conormalToDifferential {d : Derivation k A Ω} (hd : Continuous d)
    {σ : A ⧸ I →ₐ[k] A} (hσ : ∀ x, Ideal.Quotient.mk I (σ x) = x)
    {ρ : I.HausdorffReduction Ω → I.HausdorffConormal}
    (hρ : ∀ a, ρ (I.toHausdorffReduction (d a)) = σ.sectionDerivation hσ a) :
    Function.LeftInverse ρ (I.conormalToDifferential d hd) := by
  refine I.toHausdorffReduction_surjective.forall.2 fun x ↦ ?_
  rw [conormalToDifferential_toHausdorffReduction, hρ, AlgHom.sectionDerivation_coe]

end CommSemiring

variable [TopologicalSpace A] [IsSemitopologicalRing A] [CommRing k] [Algebra k A] [Module k Ω]
  [IsScalarTower k A Ω]

/-- The composition of the two maps of the conormal sequence is zero. -/
theorem apply_conormalToDifferential_eq_zero (d : Derivation k A Ω) (hd : Continuous d)
    {r : I.HausdorffReduction Ω → Ω[(A ⧸ I)⁄k]}
    (hr : ∀ a, r (I.toHausdorffReduction (d a)) =
      KaehlerDifferential.D k (A ⧸ I) (Ideal.Quotient.mk I a))
    (c : I.HausdorffConormal) : r (I.conormalToDifferential d hd c) = 0 := by
  obtain ⟨x, rfl⟩ := I.toHausdorffReduction_surjective c
  rw [conormalToDifferential_toHausdorffReduction, hr,
    Ideal.Quotient.eq_zero_iff_mem.2 x.property, map_zero]

end Ideal

namespace Derivation

variable [CommRing k] [Algebra k A]

section KaehlerSection

variable [Module k Ω] [IsScalarTower k A Ω] (d : Derivation k A Ω) (σ : A ⧸ I →ₐ[k] A)
  (hσ : ∀ x, Ideal.Quotient.mk I (σ x) = x)

/-- The map `dx ↦ [d (σ x)]` from the differentials of `A ⧸ I` to the Hausdorff reduction of `Ω`
modulo `I` defined by a section `σ` of the projection `A → A ⧸ I`. -/
def kaehlerSection : Ω[(A ⧸ I)⁄k] →ₗ[A ⧸ I] I.HausdorffReduction Ω :=
  -- by definition, the algebra map of `A ⧸ I` is the projection, so `hσ` is the condition on `σ`
  (I.toHausdorffReduction.toLinearMap.compDer d).liftKaehlerDifferentialOfSection σ hσ

/-- The map defined by a section `σ` sends `dx` to the class of `d (σ x)`. -/
@[simp]
theorem kaehlerSection_D (x : A ⧸ I) :
    d.kaehlerSection σ hσ (KaehlerDifferential.D k (A ⧸ I) x) =
      I.toHausdorffReduction (d (σ x)) := by
  rw [kaehlerSection, liftKaehlerDifferentialOfSection_D, LinearMap.compDer_apply,
    ContinuousLinearMap.coe_coe]

variable {d σ}

/-- The map defined by a section `σ` is a section of the second map `r` of the conormal sequence. -/
theorem leftInverse_kaehlerSection {r : I.HausdorffReduction Ω →ₗ[A ⧸ I] Ω[(A ⧸ I)⁄k]}
    (hr : ∀ a, r (I.toHausdorffReduction (d a)) =
      KaehlerDifferential.D k (A ⧸ I) (Ideal.Quotient.mk I a)) :
    Function.LeftInverse r (d.kaehlerSection σ hσ) := by
  suffices r ∘ₗ d.kaehlerSection σ hσ = .id from fun η ↦ congr($this η)
  refine liftKaehlerDifferential_unique _ _ <| ext fun x ↦ ?_
  simp [hr, hσ]

end KaehlerSection

section Lift

variable [TopologicalSpace A] [IsSemitopologicalRing A] {N : Type*} [AddCommGroup N] [Module k N]
  [Module A N] [Module (A ⧸ I) N] [IsScalarTower k (A ⧸ I) N] [IsScalarTower A (A ⧸ I) N]
  [TopologicalSpace N] [ContinuousAdd N] [T1Space N] (D : Derivation k A N) (hD : Continuous D)
  -- `hσ` is the condition of `liftKaehlerDifferentialOfSection` on `σ`, since the algebra map of
  -- `A ⧸ I` is the projection by definition
  {σ : A ⧸ I →ₐ[k] A} (hσ : ∀ x, Ideal.Quotient.mk I (σ x) = x)

/-- **The factorization of a continuous derivation through the reduction of `Ω`** defined by a
splitting of the conormal sequence: the sum of `ρ`, followed by the functional on the conormal
module defined by `D`, and of `r`, followed by the map `dx ↦ D (σ x)`. If `ρ` sends `[da]` to
`[a - σ (a mod I)]` and `r` sends `[da]` to the differential of the class of `a`, it sends `[da]` to
`D a` (`Derivation.liftOfConormalSplitting_toHausdorffReduction`). -/
def liftOfConormalSplitting (ρ : I.HausdorffReduction Ω →L[A ⧸ I] I.HausdorffConormal)
    (r : I.HausdorffReduction Ω →ₗ[A ⧸ I] Ω[(A ⧸ I)⁄k])
    (hrc : Continuous fun ω ↦ D.liftKaehlerDifferentialOfSection σ hσ (r ω)) :
    I.HausdorffReduction Ω →L[A ⧸ I] N :=
  (D.liftHausdorffConormal hD).comp ρ +
    { toLinearMap := D.liftKaehlerDifferentialOfSection σ hσ ∘ₗ r
      cont := hrc.congr fun ω ↦ by simp }

/-- The value of the factorization of `D` at an arbitrary element of the reduction of `Ω`. -/
theorem liftOfConormalSplitting_apply (ρ : I.HausdorffReduction Ω →L[A ⧸ I] I.HausdorffConormal)
    (r : I.HausdorffReduction Ω →ₗ[A ⧸ I] Ω[(A ⧸ I)⁄k])
    (hrc : Continuous fun ω ↦ D.liftKaehlerDifferentialOfSection σ hσ (r ω))
    (ω : I.HausdorffReduction Ω) :
    D.liftOfConormalSplitting hD hσ ρ r hrc ω =
      D.liftHausdorffConormal hD (ρ ω) + D.liftKaehlerDifferentialOfSection σ hσ (r ω) := by
  simp [liftOfConormalSplitting]

/-- The factorization of `D` sends the class of `da` to `D a`. -/
theorem liftOfConormalSplitting_toHausdorffReduction [Module k Ω] {d : Derivation k A Ω}
    {ρ : I.HausdorffReduction Ω →L[A ⧸ I] I.HausdorffConormal}
    {r : I.HausdorffReduction Ω →ₗ[A ⧸ I] Ω[(A ⧸ I)⁄k]}
    (hr : ∀ a, r (I.toHausdorffReduction (d a)) =
      KaehlerDifferential.D k (A ⧸ I) (Ideal.Quotient.mk I a))
    (hrc : Continuous fun ω ↦ D.liftKaehlerDifferentialOfSection σ hσ (r ω))
    (hρ : ∀ a, ρ (I.toHausdorffReduction (d a)) = σ.sectionDerivation hσ a) (a : A) :
    D.liftOfConormalSplitting hD hσ ρ r hrc (I.toHausdorffReduction (d a)) = D a := by
  simp [liftOfConormalSplitting_apply, hρ, hr, AlgHom.sectionDerivation_apply]

end Lift

end Derivation

namespace Ideal

variable [TopologicalSpace A] [IsSemitopologicalRing A] [CommRing k] [Algebra k A] [Module k Ω]
  [IsScalarTower k A Ω] {d : Derivation k A Ω} (hd : Continuous d) {σ : A ⧸ I →ₐ[k] A}
  (hσ : ∀ x, Ideal.Quotient.mk I (σ x) = x)
  {ρ : I.HausdorffReduction Ω →L[A ⧸ I] I.HausdorffConormal}
  {r : I.HausdorffReduction Ω →ₗ[A ⧸ I] Ω[(A ⧸ I)⁄k]}

/-- **The splitting of the conormal sequence.** Suppose that the classes `[da]` generate the
reduction of `Ω` topologically, that `r` sends `[da]` to the differential of the class of `a`, that
`ρ` sends `[da]` to `[a - σ (a mod I)]`, and that the composition of `r` with the section
`Derivation.kaehlerSection` is continuous. Then every element `ω` of the reduction of `Ω` is the sum
of the images of `ρ ω` in the conormal module and of `r ω` in the differentials of `A ⧸ I`. -/
theorem conormalToDifferential_add_kaehlerSection
    (hdense : Dense (Submodule.span (A ⧸ I) (Set.range fun a ↦ I.toHausdorffReduction (d a)) :
      Set (I.HausdorffReduction Ω)))
    (hr : ∀ a, r (I.toHausdorffReduction (d a)) =
      KaehlerDifferential.D k (A ⧸ I) (Ideal.Quotient.mk I a))
    (hrc : Continuous fun ω ↦ d.kaehlerSection σ hσ (r ω))
    (hρ : ∀ a, ρ (I.toHausdorffReduction (d a)) = σ.sectionDerivation hσ a)
    (ω : I.HausdorffReduction Ω) :
    I.conormalToDifferential d hd (ρ ω) + d.kaehlerSection σ hσ (r ω) = ω := by
  have hD : Continuous (I.toHausdorffReduction.toLinearMap.compDer d) :=
    (I.toHausdorffReduction.continuous.comp hd).congr fun a ↦ by simp
  rw [Derivation.kaehlerSection] at hrc
  have h : Derivation.liftOfConormalSplitting _ hD hσ ρ r hrc = .id (A ⧸ I) _ := by
    refine ContinuousLinearMap.ext_on hdense ?_
    rintro _ ⟨a, rfl⟩
    simp [Derivation.liftOfConormalSplitting_toHausdorffReduction _ hD hσ hr hrc hρ]
  have hω := Derivation.liftOfConormalSplitting_apply _ hD hσ ρ r hrc ω
  rw [h, ContinuousLinearMap.id_apply] at hω
  rw [conormalToDifferential, Derivation.kaehlerSection, ← hω]

/-- **Exactness of the conormal sequence in the middle**, under the hypotheses of the splitting
`Ideal.conormalToDifferential_add_kaehlerSection`. -/
theorem exact_conormalToDifferential
    (hdense : Dense (Submodule.span (A ⧸ I) (Set.range fun a ↦ I.toHausdorffReduction (d a)) :
      Set (I.HausdorffReduction Ω)))
    (hr : ∀ a, r (I.toHausdorffReduction (d a)) =
      KaehlerDifferential.D k (A ⧸ I) (Ideal.Quotient.mk I a))
    (hrc : Continuous fun ω ↦ d.kaehlerSection σ hσ (r ω))
    (hρ : ∀ a, ρ (I.toHausdorffReduction (d a)) = σ.sectionDerivation hσ a) :
    Function.Exact (I.conormalToDifferential d hd) r := fun ω ↦
  ⟨fun h ↦ ⟨ρ ω, by
    simpa [h] using conormalToDifferential_add_kaehlerSection hd hσ hdense hr hrc hρ ω⟩,
    fun ⟨c, hc⟩ ↦ hc ▸ apply_conormalToDifferential_eq_zero d hd hr c⟩

end Ideal
