/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Derivation.ConormalSequence
public import TauCeti.RingTheory.LaurentSeries.CoordinateAlgebra.Differential.Basic
public import TauCeti.RingTheory.LaurentSeries.CoordinateAlgebra.Regular
import TauCeti.RingTheory.Derivation.Comp
import TauCeti.Topology.Algebra.Group.FirstCountable

/-!
# The conormal and normal sequences of the regular tuples of Laurent series

Let `A` be the coordinate algebra of the `ι`-tuples of Laurent series
(`TauCeti.LaurentCoordinateAlgebra`) and `I` the ideal of the regular tuples, that is, of the tuples
of power series (`TauCeti.LaurentCoordinateAlgebra.regularIdeal`). In Drinfeld–Sokolov coordinates
`A` is the algebra of functions on the space `Op(D×)` of opers on the punctured disc, and `A ⧸ I` is
the algebra of functions on the subspace `Op(D)` of the opers on the disc.

The algebra `A ⧸ I` is discrete, and polynomial in the coordinates `q_(i,j)` with `j ≥ 0`. It embeds
in `A` as the algebra of these polynomials (`TauCeti.LaurentCoordinateAlgebra.regularSection`). This
section splits the conormal sequence

`0 → I ⧸ closure (I ^ 2) → Ω_cont ⧸ closure (I Ω_cont) → Ω[(A ⧸ I)⁄k] → 0`

of the module `Ω_cont` of continuous differentials of `A`
(`TauCeti.LaurentCoordinateAlgebra.CompletedDifferential`). The middle term is the restriction of
the cotangent bundle to the regular tuples, and the first term is the conormal module. The closure
of `I ^ 2` is necessary, since `I ^ 2` is in general not closed
(see `TauCeti.Topology.Algebra.Module.HausdorffReduction`) and the map `[f] ↦ [df]` vanishes on the
classes of all elements of its closure. Dually, the normal sequence of
`TauCeti.RingTheory.Derivation.NormalSequence`, with values in a topological `A ⧸ I`-module with
closed points, is exact.

The module `Ω_cont ⧸ closure (I Ω_cont)` has a universal property
(`TauCeti.LaurentCoordinateAlgebra.regularLift`): it is the target of the universal continuous
derivation of `A` with values in Hausdorff topological modules over `A ⧸ I`.

## Main definitions

* `TauCeti.LaurentCoordinateAlgebra.regularLift`: the universal property of the restricted
  differentials.
* `TauCeti.LaurentCoordinateAlgebra.regularRestriction`: the restriction of continuous differentials
  to differentials of `A ⧸ I`.
* `TauCeti.LaurentCoordinateAlgebra.regularRetraction`: the retraction to the conormal module.

## Main results

* `TauCeti.LaurentCoordinateAlgebra.toDifferential_regularIdeal_injective`,
  `TauCeti.LaurentCoordinateAlgebra.exact_toDifferential_regularRestriction`,
  `TauCeti.LaurentCoordinateAlgebra.regularRestriction_surjective`: the conormal sequence is exact.
* `TauCeti.LaurentCoordinateAlgebra.toNormal_regularIdeal_surjective`: the normal sequence is exact
  on the right.

## References

* E. Frenkel, D. Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, §4.4, diagram (4.9), for the conormal sequence of `Op(D)` in `Op(D×)`.
-/

public section

noncomputable section

open Filter (atBot comap Tendsto)
open Topology
open scoped KaehlerDifferential

namespace TauCeti.LaurentCoordinateAlgebra

open CompletedDifferential
open HausdorffReduction (mk mk_surjective)

variable {ι k : Type*} [CommRing k]

local notation "𝒜" => LaurentCoordinateAlgebra ι k
local notation "𝒜₀" => LaurentCoordinateAlgebra ι k ⧸ regularIdeal ι k
local notation "Ω" => CompletedDifferential ι k

/-! ### The conormal sequence -/

section CompleteLift

variable {M : Type*} [AddCommGroup M] [Module (LaurentCoordinateAlgebra ι k) M]
  [Module (LaurentCoordinateAlgebra ι k ⧸ regularIdeal ι k) M]
  [IsScalarTower (LaurentCoordinateAlgebra ι k) (LaurentCoordinateAlgebra ι k ⧸ regularIdeal ι k) M]

private theorem exists_nat_forall_smul_mem [TopologicalSpace M] {U : Set M} (hU : U ∈ 𝓝 0) :
    ∃ N : ℕ, ∀ f : 𝒜, proj N f = 0 → ∀ x : M, f • x ∈ U :=
  ⟨0, fun f hf x ↦ by
    have h : f • x = 0 := (regularIdeal ι k).isTorsionBySet_of_isScalarTower M
      (a := ⟨f, mem_regularIdeal_iff.2 hf⟩)
    exact h ▸ mem_of_mem_nhds hU⟩

variable [Module k M] [UniformSpace M] [IsUniformAddGroup M]
  [IsLinearTopology (LaurentCoordinateAlgebra ι k) M] [CompleteSpace M] [T2Space M]

/-- A continuous derivation with values in a complete module factors through the restricted
differentials. The general case `TauCeti.LaurentCoordinateAlgebra.regularLift` follows from this one
by the splitting of the conormal sequence. -/
private theorem exists_forall_apply_mk_d_eq (D : Derivation k 𝒜 M) (hD : Continuous D) :
    ∃ φ : HausdorffReduction (regularIdeal ι k) Ω →L[𝒜₀] M, ∀ f, φ (mk _ (d ι k f)) = D f :=
  have hσ (U) (hU : U ∈ 𝓝 (0 : M)) : ∃ N : ℕ, ∀ f : 𝒜, proj N f = 0 →
      ∀ x : M, RingHom.id 𝒜 f • x ∈ U := exists_nat_forall_smul_mem hU
  have hm := (hD.tendsto' 0 0 (map_zero D)).comp (tendsto_coord (ι := ι) (k := k))
  ⟨HausdorffReduction.lift
    ⟨CompletedDifferential.lift (RingHom.id 𝒜) hσ _ hm,
      CompletedDifferential.continuous_lift hσ hm⟩, fun f ↦
    (HausdorffReduction.lift_mk _ _).trans <|
      lift_d (fun _ hU ↦ exists_nat_forall_smul_mem hU) hD f⟩

end CompleteLift

private theorem completeSpace_regularConormal :
    @CompleteSpace (HausdorffConormal (regularIdeal ι k))
      (IsTopologicalAddGroup.rightUniformSpace _) := by
  have : IsUniformAddGroup (regularIdeal ι k) :=
    inferInstanceAs (IsUniformAddGroup (regularIdeal ι k).toAddSubgroup)
  have : CompleteSpace (regularIdeal ι k) := (isClosed_regularIdeal ι k).completeSpace_coe
  have : (𝓝 (0 : 𝒜)).IsCountablyGenerated := hasBasis_nhds_zero.isCountablyGenerated
  have : FirstCountableTopology 𝒜 := inferInstance
  have : FirstCountableTopology (regularIdeal ι k) :=
    IsInducing.subtypeVal.firstCountableTopology
  exact HausdorffReduction.completeSpace (I := regularIdeal ι k) (M := regularIdeal ι k)

variable (ι k) in
private theorem exists_regularRetraction :
    ∃ ρ : HausdorffReduction (regularIdeal ι k) Ω →L[𝒜₀] HausdorffConormal (regularIdeal ι k),
      ∀ f, ρ (mk _ (d ι k f)) =
        HausdorffConormal.sectionDerivation (regularSection ι k) mk_regularSection f :=
  letI : UniformSpace (HausdorffConormal (regularIdeal ι k)) :=
    IsTopologicalAddGroup.rightUniformSpace _
  haveI : IsUniformAddGroup (HausdorffConormal (regularIdeal ι k)) :=
    isUniformAddGroup_of_addCommGroup
  haveI : CompleteSpace (HausdorffConormal (regularIdeal ι k)) := completeSpace_regularConormal
  exists_forall_apply_mk_d_eq _ <|
    HausdorffConormal.continuous_sectionDerivation _ _ continuous_of_discreteTopology

variable (ι k) in
/-- The retraction of the conormal sequence of the regular tuples defined by the section
`TauCeti.LaurentCoordinateAlgebra.regularSection`. It sends the class of `dq_(i,j)` to the class of
`q_(i,j)` when `j < 0` and to zero when `j ≥ 0`. -/
def regularRetraction :
    HausdorffReduction (regularIdeal ι k) Ω →L[𝒜₀] HausdorffConormal (regularIdeal ι k) :=
  (exists_regularRetraction ι k).choose

/-- The retraction sends the class of `df` to the class of the difference of `f` and the polynomial
in the `q_(i,j)`, `j ≥ 0`, with the same restriction to the regular tuples. -/
@[simp]
theorem regularRetraction_mk_d (f : 𝒜) :
    regularRetraction ι k (mk _ (d ι k f)) =
      HausdorffConormal.sectionDerivation (regularSection ι k) mk_regularSection f :=
  (exists_regularRetraction ι k).choose_spec f

/-- The retraction sends the class of `dq_(i,j)` with `j < 0` to the class of `q_(i,j)`. -/
theorem regularRetraction_mk_d_coord_of_neg (i : ι) {j : ℤ} (hj : j < 0) :
    regularRetraction ι k (mk _ (d ι k (coord i j))) =
      mk _ ⟨coord i j, coord_mem_regularIdeal i hj⟩ := by
  rw [regularRetraction_mk_d]
  exact HausdorffConormal.sectionDerivation_coe (regularSection ι k) mk_regularSection
    ⟨coord i j, coord_mem_regularIdeal i hj⟩

/-- The retraction sends the class of `dq_(i,j)` with `j ≥ 0` to zero. -/
theorem regularRetraction_mk_d_coord_of_nonneg (i : ι) {j : ℤ} (hj : 0 ≤ j) :
    regularRetraction ι k (mk _ (d ι k (coord i j))) = 0 := by
  rw [regularRetraction_mk_d, ← regularSection_mk_coord i hj,
    HausdorffConormal.sectionDerivation_section]

variable (ι k) in
private theorem exists_regularRestriction :
    ∃ r : HausdorffReduction (regularIdeal ι k) Ω →ₗ[𝒜₀] Ω[𝒜₀⁄k], @Continuous _ _ _ ⊥ r ∧
      ∀ f, r (mk _ (d ι k f)) = KaehlerDifferential.D k 𝒜₀ (Ideal.Quotient.mk _ f) := by
  let : UniformSpace Ω[𝒜₀⁄k] := ⊥
  have : DiscreteUniformity Ω[𝒜₀⁄k] := ⟨rfl⟩
  have h : Continuous fun f : 𝒜 ↦ KaehlerDifferential.D k 𝒜₀ (Ideal.Quotient.mk _ f) :=
    (continuous_of_discreteTopology (f := KaehlerDifferential.D k 𝒜₀)).comp continuous_quot_mk
  have hD : Continuous ((KaehlerDifferential.D k 𝒜₀).compAlgebraMap 𝒜) := h.congr fun f ↦ by
    rw [Derivation.compAlgebraMap_apply, Ideal.Quotient.algebraMap_eq]
  obtain ⟨r, hr⟩ :=
    exists_forall_apply_mk_d_eq ((KaehlerDifferential.D k 𝒜₀).compAlgebraMap 𝒜) hD
  -- the topology of the uniform structure `⊥` is `⊥` by definition
  exact ⟨r.toLinearMap, r.continuous, hr⟩

variable (ι k) in
/-- **The restriction of continuous differentials to the regular tuples**, the second map of the
conormal sequence. It sends the class of `df` to the differential of the restriction of `f`. It is
continuous for every topology on the Kähler differentials of `A ⧸ I`
(`TauCeti.LaurentCoordinateAlgebra.continuous_regularRestriction`). -/
def regularRestriction : HausdorffReduction (regularIdeal ι k) Ω →ₗ[𝒜₀] Ω[𝒜₀⁄k] :=
  (exists_regularRestriction ι k).choose

/-- The restriction sends the class of `df` to the differential of the restriction of `f`. -/
@[simp]
theorem regularRestriction_mk_d (f : 𝒜) :
    regularRestriction ι k (mk _ (d ι k f)) =
      KaehlerDifferential.D k 𝒜₀ (Ideal.Quotient.mk _ f) :=
  (exists_regularRestriction ι k).choose_spec.2 f

/-- Every map on the Kähler differentials of `A ⧸ I` becomes continuous after composition with the
restriction of differentials to the regular tuples, since the restriction is continuous for the
discrete topology. -/
private theorem continuous_comp_regularRestriction {X : Type*} [TopologicalSpace X]
    (g : Ω[𝒜₀⁄k] → X) : Continuous fun ω ↦ g (regularRestriction ι k ω) := by
  let : TopologicalSpace Ω[𝒜₀⁄k] := ⊥
  have : DiscreteTopology Ω[𝒜₀⁄k] := ⟨rfl⟩
  have h : Continuous (regularRestriction ι k) := (exists_regularRestriction ι k).choose_spec.1
  exact (continuous_of_discreteTopology (f := g)).comp h

/-- The restriction of differentials to the regular tuples is continuous for every topology on the
Kähler differentials, in particular for the discrete one. -/
theorem continuous_regularRestriction [TopologicalSpace Ω[𝒜₀⁄k]] :
    Continuous (regularRestriction ι k) :=
  continuous_comp_regularRestriction id

/-- **Exactness of the conormal sequence of the regular tuples on the left.** -/
theorem toDifferential_regularIdeal_injective :
    Function.Injective (HausdorffConormal.toDifferential (regularIdeal ι k) (d ι k) continuous_d) :=
  (HausdorffConormal.leftInverse_toDifferential (ρ := regularRetraction ι k)
    (continuous_d (ι := ι) (k := k)) mk_regularSection regularRetraction_mk_d).injective

/-- **Exactness of the conormal sequence of the regular tuples on the right.** -/
theorem regularRestriction_surjective : Function.Surjective (regularRestriction ι k) :=
  (HausdorffConormal.leftInverse_kaehlerSection (d := d ι k) (σ := regularSection ι k)
    (r := regularRestriction ι k) mk_regularSection regularRestriction_mk_d).surjective

/-- **Exactness of the conormal sequence of the regular tuples in the middle**: a continuous
differential restricts to zero on the regular tuples exactly when its class modulo `I` is the class
of `df` for some `f` in the ideal `I` of the regular tuples. -/
theorem exact_toDifferential_regularRestriction :
    Function.Exact (HausdorffConormal.toDifferential (regularIdeal ι k) (d ι k) continuous_d)
      (regularRestriction ι k) :=
  HausdorffConormal.exact_toDifferential (d := d ι k) (σ := regularSection ι k)
    (ρ := regularRetraction ι k) (r := regularRestriction ι k) continuous_d mk_regularSection
    (dense_span_range_d ι k) regularRestriction_mk_d
    (continuous_comp_regularRestriction _) regularRetraction_mk_d

/-! ### The universal property of the restricted differentials -/

section Lift

variable {M : Type*} [AddCommGroup M] [Module k M] [Module (LaurentCoordinateAlgebra ι k) M]
  [Module (LaurentCoordinateAlgebra ι k ⧸ regularIdeal ι k) M]
  [IsScalarTower k (LaurentCoordinateAlgebra ι k ⧸ regularIdeal ι k) M]
  [IsScalarTower (LaurentCoordinateAlgebra ι k) (LaurentCoordinateAlgebra ι k ⧸ regularIdeal ι k) M]
  [TopologicalSpace M]

omit [Module k M] [IsScalarTower k (LaurentCoordinateAlgebra ι k ⧸ regularIdeal ι k) M] in
/-- A continuous linear map from the restricted differentials to a Hausdorff module is determined by
its values on the classes of the `dq_(i,j)`. -/
theorem hausdorffReduction_regularIdeal_hom_ext [T2Space M]
    {φ ψ : HausdorffReduction (regularIdeal ι k) Ω →L[𝒜₀] M}
    (h : ∀ i j, φ (mk _ (d ι k (coord i j))) = ψ (mk _ (d ι k (coord i j)))) : φ = ψ := by
  refine HausdorffReduction.hom_ext fun ξ ↦ ?_
  let π : Ω →L[𝒜] HausdorffReduction (regularIdeal ι k) Ω := mk (regularIdeal ι k)
  have hπ := CompletedDifferential.linearMap_ext_of_continuous
    (φ := φ.toLinearMap.restrictScalars 𝒜 ∘ₗ π.toLinearMap)
    (ψ := ψ.toLinearMap.restrictScalars 𝒜 ∘ₗ π.toLinearMap)
    (φ.continuous.comp π.continuous) (ψ.continuous.comp π.continuous) (by simpa [π] using h)
  simpa [π] using congr($hπ ξ)

omit [TopologicalSpace M] in
private theorem smulCommClass_of_isScalarTower : SMulCommClass k 𝒜 M :=
  have : IsScalarTower k 𝒜 M := .to₁₂₄ k 𝒜 𝒜₀ M
  IsScalarTower.to_smulCommClass

omit [TopologicalSpace M] in
/-- The restriction of a derivation `D` of `A` along the section `A ⧸ I → A`. -/
private def restrictSection (D : Derivation k 𝒜 M) : Derivation k 𝒜₀ M :=
  have := smulCommClass_of_isScalarTower (ι := ι) (k := k) (M := M)
  (regularSection ι k).derivationComp (LinearMap.id (M := M)) (fun f m ↦ by
    rw [LinearMap.id_apply, LinearMap.id_apply, ← quotient_mk_smul_of_isScalarTower
      (I := regularIdeal ι k), mk_regularSection]) D

omit [TopologicalSpace M] in
private theorem restrictSection_apply (D : Derivation k 𝒜 M) (f : 𝒜₀) :
    restrictSection D f = D (regularSection ι k f) :=
  have := smulCommClass_of_isScalarTower (ι := ι) (k := k) (M := M)
  AlgHom.derivationComp_apply ..

variable [ContinuousAdd M] [T1Space M]

/-- **The universal property of the restricted differentials.** A continuous derivation `D` of `A`
with values in a topological `A ⧸ I`-module with closed points factors through the class of `df` in
the Hausdorff reduction of `Ω_cont` modulo `I`. No completeness is necessary: by the splitting of
the conormal sequence, the factorization is the sum of the functional on the conormal module defined
by `D` and of a map on the Kähler differentials of `A ⧸ I`. For Hausdorff modules it is unique by
`TauCeti.LaurentCoordinateAlgebra.hausdorffReduction_regularIdeal_hom_ext`. -/
def regularLift (D : Derivation k 𝒜 M) (hD : Continuous D) :
    HausdorffReduction (regularIdeal ι k) Ω →L[𝒜₀] M :=
  (HausdorffConormal.ofDerivation D hD).comp (regularRetraction ι k) +
    { toLinearMap := (restrictSection D).liftKaehlerDifferential ∘ₗ regularRestriction ι k
      cont := continuous_comp_regularRestriction (restrictSection D).liftKaehlerDifferential }

/-- The factorization of `D` sends the class of `df` to `D f`. -/
@[simp]
theorem regularLift_mk_d (D : Derivation k 𝒜 M) (hD : Continuous D) (f : 𝒜) :
    regularLift D hD (mk _ (d ι k f)) = D f := by
  simp [regularLift, HausdorffConormal.sectionDerivation_apply, restrictSection_apply]

end Lift

/-! ### The normal sequence -/

variable (ι k) in
/-- **Exactness of the normal sequence of the regular tuples on the right**: every continuous
functional on the conormal module with values in a topological `A ⧸ I`-module `N` with closed points
is the normal component of a continuous derivation `A → N`. Exactness on the left and in the middle
holds for every ideal (`TauCeti.continuousDerivationSubmodule.inflation_injective`,
`TauCeti.continuousDerivationSubmodule.exact_inflation_toNormal`). -/
theorem toNormal_regularIdeal_surjective (N : Type*) [AddCommGroup N] [Module k N]
    [Module (LaurentCoordinateAlgebra ι k) N]
    [Module (LaurentCoordinateAlgebra ι k ⧸ regularIdeal ι k) N]
    [IsScalarTower k (LaurentCoordinateAlgebra ι k) N]
    [IsScalarTower (LaurentCoordinateAlgebra ι k)
      (LaurentCoordinateAlgebra ι k ⧸ regularIdeal ι k) N]
    [TopologicalSpace N] [ContinuousAdd N] [ContinuousConstSMul (LaurentCoordinateAlgebra ι k) N]
    [T1Space N] :
    Function.Surjective
      (continuousDerivationSubmodule.toNormal k (regularIdeal ι k) N) :=
  continuousDerivationSubmodule.toNormal_surjective k (regularIdeal ι k) N mk_regularSection
    continuous_of_discreteTopology

end TauCeti.LaurentCoordinateAlgebra
