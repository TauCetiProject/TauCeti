/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Derivation.ConormalSequence
public import TauCeti.RingTheory.LaurentSeries.CoordinateAlgebra.Differential.Basic
public import TauCeti.RingTheory.LaurentSeries.CoordinateAlgebra.Regular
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

* `TauCeti.LaurentCoordinateAlgebra.regularSection`: the section `A ⧸ I → A`.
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
local notation "ℐ" => regularIdeal ι k
local notation "𝒜₀" => LaurentCoordinateAlgebra ι k ⧸ regularIdeal ι k
local notation "Ω" => CompletedDifferential ι k

/-! ### The section -/

/-- A shortcut for the action of the coordinate algebra on its restriction to regular tuples. The
search for it through the subalgebra structure of the coordinate algebra is slow. -/
instance : SMul 𝒜 𝒜₀ :=
  Algebra.toSMul

/-- The algebra of functions on regular tuples is discrete, since the ideal of regular tuples is
open. In particular all its derivations are continuous. -/
instance : DiscreteTopology 𝒜₀ :=
  QuotientAddGroup.discreteTopology (isOpen_regularIdeal ι k)

variable (ι k) in
/-- The section of the restriction of functions to regular tuples: it sends a polynomial in the
coordinates `q_(i,j)` with `j ≥ 0` on the regular tuples to the same polynomial on all tuples. -/
def regularSection : 𝒜₀ →ₐ[k] 𝒜 :=
  Ideal.Quotient.liftₐ _ ((stageLift 0).comp (proj 0)) fun f hf ↦ by
    rw [AlgHom.comp_apply, mem_regularIdeal_iff.1 hf, map_zero]

/-- The section sends the restriction of `f` to the polynomial in the coordinates `q_(i,j)`,
`j ≥ 0`, with the same restriction. -/
@[simp]
theorem regularSection_mk (f : 𝒜) :
    regularSection ι k (Ideal.Quotient.mk _ f) = stageLift 0 (proj 0 f) :=
  (rfl)

/-- The restriction of the extension of a function on regular tuples is the function. -/
@[simp]
theorem mk_regularSection (x : 𝒜₀) : Ideal.Quotient.mk _ (regularSection ι k x) = x := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [regularSection_mk, eq_comm, Ideal.Quotient.eq]
  exact sub_stageLift_proj_mem_regularIdeal f

/-- The section sends the restriction of the coordinate `q_(i,j)` with `j ≥ 0` to `q_(i,j)`. -/
theorem regularSection_mk_coord (i : ι) {j : ℤ} (hj : 0 ≤ j) :
    regularSection ι k (Ideal.Quotient.mk _ (coord i j)) = coord i j := by
  rw [regularSection_mk, proj_coord_of_le i (by simpa using hj), stageLift_X]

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

/-- The factorization of a continuous derivation through the restricted differentials, for values in
a complete module. The general case `TauCeti.LaurentCoordinateAlgebra.regularLift` follows from this
one by the splitting of the conormal sequence. -/
private def completeLift (D : Derivation k 𝒜 M) (hD : Continuous D) :
    HausdorffReduction (regularIdeal ι k) Ω →L[𝒜₀] M :=
  have hσ (U) (hU : U ∈ 𝓝 (0 : M)) : ∃ N : ℕ, ∀ f : 𝒜, proj N f = 0 →
      ∀ x : M, RingHom.id 𝒜 f • x ∈ U := exists_nat_forall_smul_mem hU
  have hm := (hD.tendsto' 0 0 (map_zero D)).comp (tendsto_coord (ι := ι) (k := k))
  HausdorffReduction.lift
    ⟨CompletedDifferential.lift (RingHom.id 𝒜) hσ _ hm,
      CompletedDifferential.continuous_lift hσ hm⟩

private theorem completeLift_mk_d (D : Derivation k 𝒜 M) (hD : Continuous D) (f : 𝒜) :
    completeLift D hD (mk _ (d ι k f)) = D f :=
  (HausdorffReduction.lift_mk _ _).trans <| lift_d (fun _ hU ↦ exists_nat_forall_smul_mem hU) hD f

end CompleteLift

/-! ### The conormal sequence -/

variable (ι k) in
/-- The continuous differentials are topologically generated by the exact ones. -/
theorem dense_span_range_d : Dense (Submodule.span 𝒜 (Set.range (d ι k)) : Set Ω) := by
  have h := denseRange_ofKaehler (ι := ι) (k := k)
  rwa [DenseRange, ← LinearMap.coe_range, LinearMap.range_eq_map,
    ← KaehlerDifferential.span_range_derivation, Submodule.map_span, ← Set.range_comp,
    show ofKaehler ι k ∘ KaehlerDifferential.D k 𝒜 = d ι k from funext ofKaehler_D] at h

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
  exact HausdorffReduction.completeSpace

private theorem continuous_sectionDerivation_regularSection :
    Continuous (HausdorffConormal.sectionDerivation (regularSection ι k) mk_regularSection) :=
  HausdorffConormal.continuous_sectionDerivation _ _ continuous_of_discreteTopology

variable (ι k) in
/-- The retraction of the conormal sequence of the regular tuples defined by the section
`TauCeti.LaurentCoordinateAlgebra.regularSection`. It sends the class of `dq_(i,j)` to the class of
`q_(i,j)` when `j < 0` and to zero when `j ≥ 0`. -/
def regularRetraction :
    HausdorffReduction (regularIdeal ι k) Ω →L[𝒜₀] HausdorffConormal (regularIdeal ι k) :=
  letI : UniformSpace (HausdorffConormal (regularIdeal ι k)) :=
    IsTopologicalAddGroup.rightUniformSpace _
  haveI : IsUniformAddGroup (HausdorffConormal (regularIdeal ι k)) :=
    isUniformAddGroup_of_addCommGroup
  haveI : CompleteSpace (HausdorffConormal (regularIdeal ι k)) := completeSpace_regularConormal
  completeLift _ continuous_sectionDerivation_regularSection

/-- The retraction sends the class of `df` to the class of the difference of `f` and the polynomial
in the `q_(i,j)`, `j ≥ 0`, with the same restriction to the regular tuples. -/
theorem regularRetraction_mk_d (f : 𝒜) :
    regularRetraction ι k (mk _ (d ι k f)) =
      HausdorffConormal.sectionDerivation (regularSection ι k) mk_regularSection f :=
  letI : UniformSpace (HausdorffConormal (regularIdeal ι k)) :=
    IsTopologicalAddGroup.rightUniformSpace _
  haveI : IsUniformAddGroup (HausdorffConormal (regularIdeal ι k)) :=
    isUniformAddGroup_of_addCommGroup
  haveI : CompleteSpace (HausdorffConormal (regularIdeal ι k)) := completeSpace_regularConormal
  completeLift_mk_d _ continuous_sectionDerivation_regularSection f

private theorem continuous_D_compAlgebraMap [TopologicalSpace Ω[𝒜₀⁄k]] :
    Continuous ((KaehlerDifferential.D k 𝒜₀).compAlgebraMap 𝒜) :=
  (continuous_of_discreteTopology (f := KaehlerDifferential.D k 𝒜₀)).comp
    (continuous_quot_mk : Continuous (Ideal.Quotient.mk (regularIdeal ι k)))

variable (ι k) in
/-- **The restriction of continuous differentials to the regular tuples**, the second map of the
conormal sequence. It sends the class of `df` to the differential of the restriction of `f`. The
Kähler differentials of `A ⧸ I` are discrete for this construction, so the map is continuous for
every topology on them (`TauCeti.LaurentCoordinateAlgebra.continuous_regularRestriction`). -/
def regularRestriction : HausdorffReduction (regularIdeal ι k) Ω →ₗ[𝒜₀] Ω[𝒜₀⁄k] :=
  letI : UniformSpace Ω[𝒜₀⁄k] := ⊥
  haveI : DiscreteUniformity Ω[𝒜₀⁄k] := ⟨rfl⟩
  (completeLift ((KaehlerDifferential.D k 𝒜₀).compAlgebraMap 𝒜)
    continuous_D_compAlgebraMap).toLinearMap

/-- The restriction sends the class of `df` to the differential of the restriction of `f`. -/
@[simp]
theorem regularRestriction_mk_d (f : 𝒜) :
    regularRestriction ι k (mk _ (d ι k f)) =
      KaehlerDifferential.D k 𝒜₀ (Ideal.Quotient.mk _ f) :=
  letI : UniformSpace Ω[𝒜₀⁄k] := ⊥
  haveI : DiscreteUniformity Ω[𝒜₀⁄k] := ⟨rfl⟩
  completeLift_mk_d ((KaehlerDifferential.D k 𝒜₀).compAlgebraMap 𝒜)
    continuous_D_compAlgebraMap f

private theorem continuous_bot_regularRestriction :
    @Continuous _ _ _ ⊥ (regularRestriction ι k) :=
  letI : UniformSpace Ω[𝒜₀⁄k] := ⊥
  haveI : DiscreteUniformity Ω[𝒜₀⁄k] := ⟨rfl⟩
  (completeLift ((KaehlerDifferential.D k 𝒜₀).compAlgebraMap 𝒜)
    continuous_D_compAlgebraMap).continuous

/-- The restriction of differentials to the regular tuples is continuous for every topology on the
Kähler differentials, in particular for the discrete one. -/
theorem continuous_regularRestriction [t : TopologicalSpace Ω[𝒜₀⁄k]] :
    Continuous (regularRestriction ι k) :=
  continuous_le_rng (bot_le : ⊥ ≤ t) continuous_bot_regularRestriction

/-- **Exactness of the conormal sequence of the regular tuples on the left.** -/
theorem toDifferential_regularIdeal_injective :
    Function.Injective (HausdorffConormal.toDifferential (regularIdeal ι k) (d ι k) continuous_d) :=
  Function.LeftInverse.injective <|
    HausdorffConormal.retraction_toDifferential _ _ regularRetraction_mk_d

/-- **Exactness of the conormal sequence of the regular tuples on the right.** -/
theorem regularRestriction_surjective : Function.Surjective (regularRestriction ι k) :=
  Function.RightInverse.surjective <|
    HausdorffConormal.apply_kaehlerSection mk_regularSection regularRestriction_mk_d

/-- **Exactness of the conormal sequence of the regular tuples in the middle**: a continuous
differential restricts to zero on the regular tuples exactly when its class modulo `I` is the class
of `df` for some `f` in the ideal `I` of the regular tuples. -/
theorem exact_toDifferential_regularRestriction :
    Function.Exact (HausdorffConormal.toDifferential (regularIdeal ι k) (d ι k) continuous_d)
      (regularRestriction ι k) := by
  let : TopologicalSpace Ω[𝒜₀⁄k] := ⊥
  have : DiscreteTopology Ω[𝒜₀⁄k] := ⟨rfl⟩
  refine HausdorffConormal.exact_toDifferential _ mk_regularSection ?_ regularRestriction_mk_d
    ((continuous_of_discreteTopology
      (f := HausdorffConormal.kaehlerSection (d ι k) (regularSection ι k) mk_regularSection)).comp
        continuous_regularRestriction) regularRetraction_mk_d
  exact dense_span_range_d ι k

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
theorem regularLift_hom_ext [T2Space M]
    {φ ψ : HausdorffReduction (regularIdeal ι k) Ω →L[𝒜₀] M}
    (h : ∀ i j, φ (mk _ (d ι k (coord i j))) = ψ (mk _ (d ι k (coord i j)))) : φ = ψ := by
  refine HausdorffReduction.hom_ext fun ξ ↦ ?_
  let π : Ω →L[𝒜] HausdorffReduction (regularIdeal ι k) Ω := mk (regularIdeal ι k)
  exact congr($(CompletedDifferential.linearMap_ext_of_continuous
    (φ := φ.toLinearMap.restrictScalars 𝒜 ∘ₗ π.toLinearMap)
    (ψ := ψ.toLinearMap.restrictScalars 𝒜 ∘ₗ π.toLinearMap)
    (φ.continuous.comp π.continuous) (ψ.continuous.comp π.continuous) h) ξ)

variable [ContinuousAdd M] [T1Space M]

/-- **The universal property of the restricted differentials.** A continuous derivation `D` of `A`
with values in a topological `A ⧸ I`-module with closed points factors through the class of `df` in
the Hausdorff reduction of `Ω_cont` modulo `I`. No completeness is necessary: by the splitting of
the conormal sequence, the factorization is the sum of the functional on the conormal module defined
by `D` and of a map on the Kähler differentials of `A ⧸ I`. For Hausdorff modules it is unique by
`TauCeti.LaurentCoordinateAlgebra.regularLift_hom_ext`. -/
def regularLift (D : Derivation k 𝒜 M) (hD : Continuous D) :
    HausdorffReduction (regularIdeal ι k) Ω →L[𝒜₀] M :=
  (HausdorffConormal.ofDerivation D hD).comp (regularRetraction ι k) +
    ⟨(D.compSection (regularSection ι k) mk_regularSection).liftKaehlerDifferential ∘ₗ
      regularRestriction ι k, by
      let : TopologicalSpace Ω[𝒜₀⁄k] := ⊥
      have : DiscreteTopology Ω[𝒜₀⁄k] := ⟨rfl⟩
      exact (continuous_of_discreteTopology (f := (D.compSection (regularSection ι k)
        mk_regularSection).liftKaehlerDifferential)).comp continuous_regularRestriction⟩

/-- The factorization of `D` sends the class of `df` to `D f`. -/
@[simp]
theorem regularLift_mk_d (D : Derivation k 𝒜 M) (hD : Continuous D) (f : 𝒜) :
    regularLift D hD (mk _ (d ι k f)) = D f := by
  have h₁ : HausdorffConormal.ofDerivation D hD (regularRetraction ι k (mk _ (d ι k f))) =
      D (f - regularSection ι k (Ideal.Quotient.mk _ f)) := by
    rw [regularRetraction_mk_d, HausdorffConormal.sectionDerivation_apply,
      HausdorffConormal.ofDerivation_mk]
  have h₂ : (D.compSection (regularSection ι k) mk_regularSection).liftKaehlerDifferential
      (regularRestriction ι k (mk _ (d ι k f))) =
        D (regularSection ι k (Ideal.Quotient.mk _ f)) := by
    rw [regularRestriction_mk_d, Derivation.liftKaehlerDifferential_comp_D,
      Derivation.compSection_apply]
  exact (congrArg₂ (· + ·) h₁ h₂).trans (by rw [map_sub, sub_add_cancel])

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
