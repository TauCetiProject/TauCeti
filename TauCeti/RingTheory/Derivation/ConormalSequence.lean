/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Kaehler.Basic
public import TauCeti.RingTheory.Derivation.NormalSequence
import TauCeti.RingTheory.Derivation.Basic
import TauCeti.RingTheory.Derivation.Comp

/-!
# The conormal sequence of an ideal of a topological algebra

Let `A` be a topological algebra over a commutative ring `k`, and `I` an ideal of `A`. Let
`d : A → Ω` be a continuous derivation into a topological `A`-module, for instance the module of
continuous differentials of `A`. On `I` it induces a continuous linear map from the Hausdorff
conormal module to the Hausdorff reduction of `Ω` modulo `I`,

`I ⧸ closure (I ^ 2) → Ω ⧸ closure (I Ω)`, `[x] ↦ [dx]`

(`TauCeti.HausdorffConormal.toDifferential`). It is the first map of the conormal sequence

`0 → I ⧸ closure (I ^ 2) → Ω ⧸ closure (I Ω) → Ω[(A ⧸ I)⁄k] → 0`.

The second map `r` sends `[da]` to the differential of the class of `a`. It exists when the
derivation `A → Ω[(A ⧸ I)⁄k]` factors through `d` and a linear map on `Ω` which vanishes on the
closure of `I Ω`; this file takes `r` as given.

Suppose that the projection `A → A ⧸ I` has a section `σ` which is a homomorphism of algebras. The
section defines a map `Ω[(A ⧸ I)⁄k] → Ω ⧸ closure (I Ω)`, `dx ↦ [d (σ x)]`
(`TauCeti.HausdorffConormal.kaehlerSection`), which is a section of `r`. It also defines the
derivation `a ↦ [a - σ (a mod I)]` with values in the conormal module
(`TauCeti.HausdorffConormal.sectionDerivation`). If this derivation factors through a continuous
linear map `ρ` on the reduction of `Ω`, then `ρ` is a retraction of the first map. If moreover the
exact differentials generate `Ω` topologically and the composition of `r` with its section is
continuous, the sequence is split exact.

This is the topological form of the split conormal sequence of a quotient with a section (Mathlib's
`KaehlerDifferential.exact_kerCotangentToTensor_mapBaseChange` and
`retractionKerCotangentToTensorEquivSection`).

## Main definitions

* `TauCeti.HausdorffConormal.toDifferential`: the map `[x] ↦ [dx]`.
* `TauCeti.HausdorffConormal.kaehlerSection`: the map `dx ↦ [d (σ x)]`.
* `TauCeti.HausdorffConormal.liftDifferential`: the factorization of a continuous derivation through
  the reduction of `Ω` defined by a splitting.

## Main results

* `TauCeti.HausdorffConormal.toDifferential_add_kaehlerSection`: the splitting of the reduction of
  `Ω` into the conormal module and the differentials of `A ⧸ I`.
* `TauCeti.HausdorffConormal.exact_toDifferential`: the conormal sequence is exact in the middle.
-/

public section

noncomputable section

open Topology
open scoped KaehlerDifferential

namespace TauCeti.HausdorffConormal

open HausdorffReduction

section ToDifferential

variable {k A Ω : Type*} [CommSemiring k] [CommRing A] [Algebra k A] [TopologicalSpace A]
  [IsTopologicalRing A] {I : Ideal A} [AddCommGroup Ω] [Module k Ω] [Module A Ω]
  [IsScalarTower k A Ω] [TopologicalSpace Ω] [IsTopologicalAddGroup Ω] [ContinuousConstSMul A Ω]
  (d : Derivation k A Ω) (hd : Continuous d)

variable (I) in
/-- **The first map of the conormal sequence**: the map `[x] ↦ [dx]` from the Hausdorff conormal
module of `I` to the Hausdorff reduction of `Ω` modulo `I`, for a continuous derivation
`d : A → Ω`. -/
def toDifferential : HausdorffConormal I →L[A ⧸ I] HausdorffReduction I Ω :=
  have h : Continuous fun a ↦ mk I (d a) := (mk I).continuous.comp hd
  ofDerivation ((mk I : Ω →L[A] _).toLinearMap.compDer d) <| h.congr fun a ↦ by
    rw [LinearMap.compDer_apply, ContinuousLinearMap.coe_coe]

/-- The first map of the conormal sequence sends the class of `x` to the class of `dx`. -/
@[simp]
theorem toDifferential_mk (x : I) : toDifferential I d hd (mk I x) = mk I (d x) := by
  rw [toDifferential, ofDerivation_mk, LinearMap.compDer_apply, ContinuousLinearMap.coe_coe]

/-- A map `ρ` through which the derivation `a ↦ [a - σ (a mod I)]` factors is a retraction of the
first map of the conormal sequence. In particular the first map is then injective. -/
theorem leftInverse_toDifferential {d : Derivation k A Ω} (hd : Continuous d) {σ : A ⧸ I →ₐ[k] A}
    (hσ : ∀ x, Ideal.Quotient.mk I (σ x) = x)
    {ρ : HausdorffReduction I Ω →L[A ⧸ I] HausdorffConormal I}
    (hρ : ∀ a, ρ (mk I (d a)) = sectionDerivation σ hσ a) :
    Function.LeftInverse ρ (toDifferential I d hd) := by
  refine (mk_surjective I).forall.2 fun x ↦ ?_
  rw [toDifferential_mk, hρ, sectionDerivation_coe]

end ToDifferential

variable {k A Ω : Type*} [CommRing k] [CommRing A] [Algebra k A] [TopologicalSpace A]
  [IsTopologicalRing A] {I : Ideal A} [AddCommGroup Ω] [Module k Ω] [Module A Ω]
  [IsScalarTower k A Ω] [TopologicalSpace Ω] [IsTopologicalAddGroup Ω] [ContinuousConstSMul A Ω]
  (d : Derivation k A Ω) (hd : Continuous d)

/-- The composition of the two maps of the conormal sequence is zero. -/
theorem apply_toDifferential_eq_zero {r : HausdorffReduction I Ω →ₗ[A ⧸ I] Ω[(A ⧸ I)⁄k]}
    (hr : ∀ a, r (mk I (d a)) = KaehlerDifferential.D k (A ⧸ I) (Ideal.Quotient.mk I a))
    (c : HausdorffConormal I) : r (toDifferential I d hd c) = 0 := by
  obtain ⟨x, rfl⟩ := mk_surjective I c
  rw [toDifferential_mk, hr, Ideal.Quotient.eq_zero_iff_mem.2 x.property, map_zero]

section Section

variable (σ : A ⧸ I →ₐ[k] A) (hσ : ∀ x, Ideal.Quotient.mk I (σ x) = x)

/-- The map `dx ↦ D (σ x)` from the differentials of `A ⧸ I` defined by a derivation `D` of `A` and
a section `σ` of the projection `A → A ⧸ I`. -/
private def kaehlerLift {N : Type*} [AddCommGroup N] [Module k N] [Module A N] [Module (A ⧸ I) N]
    [IsScalarTower k (A ⧸ I) N] [IsScalarTower A (A ⧸ I) N] (D : Derivation k A N) :
    Ω[(A ⧸ I)⁄k] →ₗ[A ⧸ I] N :=
  have : IsScalarTower k A N := .to₁₂₄ k A (A ⧸ I) N
  have : SMulCommClass k A N := IsScalarTower.to_smulCommClass
  (σ.derivationComp (LinearMap.id (M := N)) (fun x n ↦ by
    rw [LinearMap.id_apply, LinearMap.id_apply, ← quotient_mk_smul_of_isScalarTower (I := I), hσ])
      D).liftKaehlerDifferential

omit [TopologicalSpace A] [IsTopologicalRing A] in
private theorem kaehlerLift_D {N : Type*} [AddCommGroup N] [Module k N] [Module A N]
    [Module (A ⧸ I) N] [IsScalarTower k (A ⧸ I) N] [IsScalarTower A (A ⧸ I) N]
    (D : Derivation k A N) (x : A ⧸ I) :
    kaehlerLift σ hσ D (KaehlerDifferential.D k (A ⧸ I) x) = D (σ x) := by
  simp [kaehlerLift]

/-- The map `dx ↦ [d (σ x)]` from the differentials of `A ⧸ I` to the Hausdorff reduction of `Ω`
modulo `I` defined by a section `σ` of the projection `A → A ⧸ I`. -/
def kaehlerSection : Ω[(A ⧸ I)⁄k] →ₗ[A ⧸ I] HausdorffReduction I Ω :=
  kaehlerLift σ hσ ((mk I : Ω →L[A] _).toLinearMap.compDer d)

omit [TopologicalSpace A] [IsTopologicalRing A] in
/-- The map defined by a section `σ` sends `dx` to the class of `d (σ x)`. -/
@[simp]
theorem kaehlerSection_D (x : A ⧸ I) :
    kaehlerSection d σ hσ (KaehlerDifferential.D k (A ⧸ I) x) = mk I (d (σ x)) := by
  rw [kaehlerSection, kaehlerLift_D, LinearMap.compDer_apply, ContinuousLinearMap.coe_coe]

variable {d σ}

omit [TopologicalSpace A] [IsTopologicalRing A] in
/-- The map defined by a section `σ` is a section of the second map `r` of the conormal sequence. -/
theorem leftInverse_kaehlerSection {r : HausdorffReduction I Ω →ₗ[A ⧸ I] Ω[(A ⧸ I)⁄k]}
    (hr : ∀ a, r (mk I (d a)) = KaehlerDifferential.D k (A ⧸ I) (Ideal.Quotient.mk I a)) :
    Function.LeftInverse r (kaehlerSection d σ hσ) := by
  suffices r ∘ₗ kaehlerSection d σ hσ = .id from fun η ↦ congr($this η)
  refine Derivation.liftKaehlerDifferential_unique _ _ <| Derivation.ext fun x ↦ ?_
  simp [hr, hσ]

variable {ρ : HausdorffReduction I Ω →L[A ⧸ I] HausdorffConormal I}

/-- **The splitting of the conormal sequence.** Suppose that the exact differentials generate `Ω`
topologically, that `r` sends `[da]` to the differential of the class of `a`, that `ρ` sends `[da]`
to `[a - σ (a mod I)]`, and that the composition of `r` with the section
`TauCeti.HausdorffConormal.kaehlerSection` is continuous. Then every element `ω` of the reduction of
`Ω` is the sum of the images of `ρ ω` in the conormal module and of `r ω` in the differentials of
`A ⧸ I`. -/
theorem toDifferential_add_kaehlerSection
    (hdense : Dense (Submodule.span A (Set.range d) : Set Ω))
    {r : HausdorffReduction I Ω →ₗ[A ⧸ I] Ω[(A ⧸ I)⁄k]}
    (hr : ∀ a, r (mk I (d a)) = KaehlerDifferential.D k (A ⧸ I) (Ideal.Quotient.mk I a))
    (hrc : Continuous fun ω ↦ kaehlerSection d σ hσ (r ω))
    (hρ : ∀ a, ρ (mk I (d a)) = sectionDerivation σ hσ a)
    (ω : HausdorffReduction I Ω) :
    toDifferential I d hd (ρ ω) + kaehlerSection d σ hσ (r ω) = ω := by
  obtain ⟨ξ, rfl⟩ := mk_surjective I ω
  let F : Ω →ₗ[A] HausdorffReduction I Ω :=
    (((toDifferential I d hd).toLinearMap ∘ₗ ρ.toLinearMap +
      kaehlerSection d σ hσ ∘ₗ r).restrictScalars A) ∘ₗ (mk I : Ω →L[A] _).toLinearMap
  have hF : Continuous F :=
    ((((toDifferential I d hd).continuous.comp ρ.continuous).add hrc).comp
      (mk I).continuous).congr fun ξ ↦ by simp [F]
  have h : Set.EqOn F (mk I : Ω →L[A] _).toLinearMap (Submodule.span A (Set.range d)) := by
    refine LinearMap.eqOn_span ?_
    rintro _ ⟨a, rfl⟩
    simp [F, hr, hρ, sectionDerivation_apply]
  exact congr_fun (hF.ext_on hdense (mk I).continuous h) ξ

/-- **Exactness of the conormal sequence in the middle**, under the hypotheses of the splitting
`TauCeti.HausdorffConormal.toDifferential_add_kaehlerSection`. -/
theorem exact_toDifferential (hdense : Dense (Submodule.span A (Set.range d) : Set Ω))
    {r : HausdorffReduction I Ω →ₗ[A ⧸ I] Ω[(A ⧸ I)⁄k]}
    (hr : ∀ a, r (mk I (d a)) = KaehlerDifferential.D k (A ⧸ I) (Ideal.Quotient.mk I a))
    (hrc : Continuous fun ω ↦ kaehlerSection d σ hσ (r ω))
    (hρ : ∀ a, ρ (mk I (d a)) = sectionDerivation σ hσ a) :
    Function.Exact (toDifferential I d hd) r := fun ω ↦
  ⟨fun h ↦ ⟨ρ ω, by simpa [h] using toDifferential_add_kaehlerSection hd hσ hdense hr hrc hρ ω⟩,
    fun ⟨c, hc⟩ ↦ hc ▸ apply_toDifferential_eq_zero d hd hr c⟩

section Lift

variable {N : Type*} [AddCommGroup N] [Module k N] [Module A N] [Module (A ⧸ I) N]
  [IsScalarTower k (A ⧸ I) N] [IsScalarTower A (A ⧸ I) N] [TopologicalSpace N] [ContinuousAdd N]
  [T1Space N]

/-- **The factorization of a continuous derivation through the reduction of `Ω`** defined by a
splitting of the conormal sequence: the sum of `ρ`, followed by the functional on the conormal
module defined by `D`, and of `r`, followed by the map `dx ↦ D (σ x)`. If `ρ` sends `[da]` to
`[a - σ (a mod I)]` and `r` sends `[da]` to the differential of the class of `a`, it sends `[da]` to
`D a` (`TauCeti.HausdorffConormal.liftDifferential_mk`). The hypothesis on `r` is the continuity for
the discrete topology on `Ω[(A ⧸ I)⁄k]`, tested on the linear maps to `N`. -/
def liftDifferential (D : Derivation k A N) (hD : Continuous D)
    (ρ : HausdorffReduction I Ω →L[A ⧸ I] HausdorffConormal I)
    (r : HausdorffReduction I Ω →ₗ[A ⧸ I] Ω[(A ⧸ I)⁄k])
    (hrc : ∀ g : Ω[(A ⧸ I)⁄k] →ₗ[A ⧸ I] N, Continuous fun ω ↦ g (r ω)) :
    HausdorffReduction I Ω →L[A ⧸ I] N :=
  (ofDerivation D hD).comp ρ +
    { toLinearMap := kaehlerLift σ hσ D ∘ₗ r
      cont := (hrc (kaehlerLift σ hσ D)).congr fun ω ↦ by simp }

omit [IsScalarTower k A Ω] in
/-- The factorization of `D` sends the class of `da` to `D a`. -/
theorem liftDifferential_mk (D : Derivation k A N) (hD : Continuous D)
    {r : HausdorffReduction I Ω →ₗ[A ⧸ I] Ω[(A ⧸ I)⁄k]}
    (hr : ∀ a, r (mk I (d a)) = KaehlerDifferential.D k (A ⧸ I) (Ideal.Quotient.mk I a))
    (hrc : ∀ g : Ω[(A ⧸ I)⁄k] →ₗ[A ⧸ I] N, Continuous fun ω ↦ g (r ω))
    (hρ : ∀ a, ρ (mk I (d a)) = sectionDerivation σ hσ a) (a : A) :
    liftDifferential hσ D hD ρ r hrc (mk I (d a)) = D a := by
  simp [liftDifferential, hρ, hr, sectionDerivation_apply, kaehlerLift_D]

end Lift

end Section

end TauCeti.HausdorffConormal
