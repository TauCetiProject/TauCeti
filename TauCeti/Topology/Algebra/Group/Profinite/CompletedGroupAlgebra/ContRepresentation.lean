/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Continuous.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.Module

/-!
# Continuous representations on compact modules over the completed group algebra

Let `R` be a compact commutative ring, `Γ` a compact group, and `π` a continuous representation
of `Γ` on a compact `R`-module `M` (`TauCeti.IsCompactModule R M`) whose action map
`Γ × M → M` is jointly continuous. Then `M` is a topological module over the completed group
algebra `R[[Γ]]`, in which `of R Γ γ` acts as `π γ`
(`ContRepresentation.completedGroupAlgebraModule`). This is the construction
`TauCeti.IsCompactModule.completedGroupAlgebraModule`, applied to the action of `Γ` through `π`
rather than to an action given by a typeclass; it is the form in which Galois groups act on
inverse limits of arithmetic modules, such as the norm-compatible families of principal units
along a tower of local fields.

The action of `R[[Γ]]` is determined by continuity from that of the group elements, since these
span a dense submodule (`TauCeti.completedGroupAlgebra.dense_span_range_of`). This gives three
consequences, each proved by comparing two continuous `R`-linear functions of `x : R[[Γ]]`:

* if a continuous linear map `f : M → N` to a Hausdorff module intertwines `π` with a
  representation `τ` of `Γ` that is trivial on an open normal subgroup `U`, then `f (x • m)` is
  the action of the image of `x` in the group algebra `R[Γ ⧸ U]` on `f m`
  (`ContRepresentation.map_smul_eq_lift_proj`): the finite-level projections of the completed
  action are the finite group-ring actions;
* a continuous intertwining map between two such compact modules is `R[[Γ]]`-linear
  (`ContRepresentation.map_smul_completedGroupAlgebraModule`);
* a closed `Γ`-stable submodule is stable under `R[[Γ]]`
  (`ContRepresentation.smul_mem_completedGroupAlgebraModule`).

## Main definitions

* `ContRepresentation.completedGroupAlgebraModule`: the `R[[Γ]]`-module structure on a compact
  module with a jointly continuous representation of `Γ`.

## Main results

* `ContRepresentation.completedGroupAlgebraModule_of_smul`,
  `ContRepresentation.isScalarTower_completedGroupAlgebraModule`,
  `ContRepresentation.continuousSMul_completedGroupAlgebraModule`: group elements act through `π`,
  the structure extends the `R`-module structure, and it is topological.
* `ContRepresentation.map_smul_eq_lift_proj`: the action read through an intertwining map to a
  representation trivial on an open normal subgroup, and
  `ContRepresentation.map_smul_eq_sum_proj`: the same as a finite sum over the quotient.
* `ContRepresentation.map_smul_completedGroupAlgebraModule`: intertwining maps are
  `R[[Γ]]`-linear.
* `ContRepresentation.smul_mem_completedGroupAlgebraModule`: closed `Γ`-stable submodules are
  `R[[Γ]]`-submodules.

## References

* L. Ribes and P. Zalesskii, *Profinite Groups*, Section 5.3.
-/

public section

open TauCeti TauCeti.completedGroupAlgebra

namespace ContRepresentation

variable {R : Type*} [CommRing R] {Γ : Type*} [Group Γ]
  {M : Type*} [AddCommGroup M] [Module R M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  (π : ContRepresentation R Γ M)

/-- The action of `Γ` on `M` through `π`: `γ • m = π γ m`. -/
private abbrev distribMulAction : DistribMulAction Γ M :=
  DistribMulAction.compHom M π.toRepresentation

/-- Under `distribMulAction π`, the group element `γ` acts as `π γ`. -/
private theorem distribMulAction_smul (γ : Γ) (m : M) :
    letI := π.distribMulAction
    γ • m = π γ m :=
  (rfl)

/-- The action through `π` commutes with the scalars of `R`, because each `π γ` is linear. -/
private theorem smulCommClass_distribMulAction :
    letI := π.distribMulAction
    SMulCommClass Γ R M :=
  letI := π.distribMulAction
  ⟨fun γ r m ↦ by simp only [distribMulAction_smul, map_smul]⟩

variable [TopologicalSpace Γ]

/-- The action through `π` is continuous when the action map of `π` is. -/
private theorem continuousSMul_distribMulAction (hπ : Continuous fun x : Γ × M ↦ π x.1 x.2) :
    letI := π.distribMulAction
    ContinuousSMul Γ M :=
  letI := π.distribMulAction
  ⟨hπ⟩

variable [TopologicalSpace R] [CompactSpace R] [CompactSpace Γ] [SeparatelyContinuousMul Γ]
  (hπ : Continuous fun x : Γ × M ↦ π x.1 x.2) (hM : IsCompactModule R M)

/-- **A compact module with a jointly continuous representation of `Γ` is a module over the
completed group algebra `R[[Γ]]`**, in which a group element acts through `π`
(`ContRepresentation.completedGroupAlgebraModule_of_smul`). This is
`TauCeti.IsCompactModule.completedGroupAlgebraModule` for the action of `Γ` through `π`. The
compact-module hypothesis and the continuity of the action are arguments, so this is a definition
rather than an instance; consumers introduce it with
`letI := π.completedGroupAlgebraModule hπ hM`. -/
@[instance_reducible]
noncomputable def completedGroupAlgebraModule : Module (completedGroupAlgebra R Γ) M :=
  letI := π.distribMulAction
  haveI := π.smulCommClass_distribMulAction
  haveI := π.continuousSMul_distribMulAction hπ
  hM.completedGroupAlgebraModule Γ

/-- **A group element acts through the representation**: `of R Γ γ • m = π γ m`. Not a simp
lemma: `simp` rewrites the left side through
`TauCeti.IsCompactModule.completedGroupAlgebraModule_smul` first, since the module structure is
instance-reducible. -/
theorem completedGroupAlgebraModule_of_smul (γ : Γ) (m : M) :
    letI := π.completedGroupAlgebraModule hπ hM
    of R Γ γ • m = π γ m :=
  letI := π.distribMulAction
  haveI := π.smulCommClass_distribMulAction
  haveI := π.continuousSMul_distribMulAction hπ
  (hM.completedGroupAlgebraModule_smul _ _).trans (hM.completedSMul_of γ m)

/-- The `R[[Γ]]`-module structure extends the `R`-module structure of `M`. -/
theorem isScalarTower_completedGroupAlgebraModule :
    letI := π.completedGroupAlgebraModule hπ hM
    IsScalarTower R (completedGroupAlgebra R Γ) M :=
  letI := π.distribMulAction
  haveI := π.smulCommClass_distribMulAction
  haveI := π.continuousSMul_distribMulAction hπ
  hM.isScalarTower_completedGroupAlgebraModule

/-- The `R[[Γ]]`-module structure is topological: the action `R[[Γ]] × M → M` is continuous. -/
theorem continuousSMul_completedGroupAlgebraModule :
    letI := π.completedGroupAlgebraModule hπ hM
    ContinuousSMul (completedGroupAlgebra R Γ) M :=
  letI := π.distribMulAction
  haveI := π.smulCommClass_distribMulAction
  haveI := π.continuousSMul_distribMulAction hπ
  hM.continuousSMul_completedGroupAlgebraModule

section Level

variable {N : Type*} [AddCommGroup N] [Module R N] [TopologicalSpace N] [T2Space N]
  [ContinuousAdd N] [ContinuousSMul R N]

/-- **The completed action at a finite level.** Let `f : M → N` be a continuous linear map to a
Hausdorff module that intertwines `π` with a representation `τ` of `Γ` trivial on an open normal
subgroup `U`. Then `f (x • m)` is the action on `f m` of the image of `x` in the group algebra
`R[Γ ⧸ U]`, through the representation of `Γ ⧸ U` induced by `τ`. -/
theorem map_smul_eq_lift_proj (f : M →L[R] N) (τ : Representation R Γ N)
    (hf : ∀ γ m, f (π γ m) = τ γ (f m)) (U : OpenNormalSubgroup Γ)
    (hU : U.toSubgroup ≤ τ.ker) (x : completedGroupAlgebra R Γ) (m : M) :
    letI := π.completedGroupAlgebraModule hπ hM
    f (x • m) = MonoidAlgebra.lift R (Module.End R N) (Γ ⧸ U.toSubgroup)
      (QuotientGroup.lift U.toSubgroup τ hU) (proj R Γ U x) (f m) := by
  let _ := π.completedGroupAlgebraModule hπ hM
  have := π.isScalarTower_completedGroupAlgebraModule hπ hM
  have := π.continuousSMul_completedGroupAlgebraModule hπ hM
  let _ := Fintype.ofFinite (Γ ⧸ U.toSubgroup)
  -- Both sides are continuous `R`-linear in `x` and agree on the group elements.
  let a := (ContinuousLinearMap.id R (completedGroupAlgebra R Γ)).smulRight m
  let ℓ : completedGroupAlgebra R Γ →ₗ[R] N :=
    (LinearMap.applyₗ (f m)).comp ((MonoidAlgebra.lift R (Module.End R N) (Γ ⧸ U.toSubgroup)
      (QuotientGroup.lift U.toSubgroup τ hU)).toLinearMap.comp (proj R Γ U).toLinearMap)
  -- In the finite quotient, `ℓ x` is a finite sum with coefficients continuous in `x`.
  have hℓ : Continuous ℓ := by
    have h : ⇑ℓ = fun x ↦ ∑ g : Γ ⧸ U.toSubgroup,
        (proj R Γ U x).coeff g • QuotientGroup.lift U.toSubgroup τ hU g (f m) := by
      ext x
      simp only [ℓ, LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
        LinearMap.applyₗ_apply_apply]
      rw [MonoidAlgebra.lift_apply_eq_sum, LinearMap.sum_apply]
      simp only [LinearMap.smul_apply]
    rw [h]
    exact continuous_finsetSum _ fun g _ ↦ (continuous_coeff_proj R Γ U g).smul continuous_const
  have := linearMap_ext_of_continuous (f := (f.comp a).toLinearMap) (g := ℓ)
    (f.comp a).continuous hℓ fun γ ↦ by
      simp only [a, ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_comp, Function.comp_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
        completedGroupAlgebraModule_of_smul, hf]
      simp [ℓ, proj_of]
  exact LinearMap.congr_fun this x

/-- **The completed action at a finite level, as a finite sum.** Let `f : M → N` be a continuous
linear map to a Hausdorff module that intertwines `π` with a representation `σ` of a finite
quotient `Γ ⧸ U` by an open normal subgroup. Then `f (x • m)` is the sum over `Γ ⧸ U` of the
coefficients of the image of `x` in `R[Γ ⧸ U]` times the conjugates `σ g (f m)`. -/
theorem map_smul_eq_sum_proj (f : M →L[R] N) (U : OpenNormalSubgroup Γ)
    [Fintype (Γ ⧸ U.toSubgroup)] (σ : Representation R (Γ ⧸ U.toSubgroup) N)
    (hf : ∀ γ m, f (π γ m) = σ γ (f m)) (x : completedGroupAlgebra R Γ) (m : M) :
    letI := π.completedGroupAlgebraModule hπ hM
    f (x • m) = ∑ g : Γ ⧸ U.toSubgroup, (proj R Γ U x).coeff g • σ g (f m) := by
  -- `σ` is induced by its pullback to `Γ`, which is trivial on `U`.
  have hU : U.toSubgroup ≤ (σ.comp (QuotientGroup.mk' U.toSubgroup)).ker := fun γ hγ ↦ by
    simp [(QuotientGroup.eq_one_iff γ).2 hγ]
  rw [π.map_smul_eq_lift_proj hπ hM f _ hf U hU, MonoidAlgebra.lift_apply_eq_sum,
    LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g
  rw [QuotientGroup.lift_mk, MonoidHom.comp_apply, QuotientGroup.mk'_apply, LinearMap.smul_apply]

end Level

/-- **Intertwining maps are `R[[Γ]]`-linear.** A continuous linear map between compact modules
with jointly continuous representations of `Γ` that intertwines the representations commutes with
the actions of the completed group algebra. -/
theorem map_smul_completedGroupAlgebraModule {N : Type*} [AddCommGroup N] [Module R N]
    [TopologicalSpace N] [IsTopologicalAddGroup N] (σ : ContRepresentation R Γ N)
    (hσ : Continuous fun x : Γ × N ↦ σ x.1 x.2) (hN : IsCompactModule R N) (f : π →ⁱL σ)
    (x : completedGroupAlgebra R Γ) (m : M) :
    f (letI := π.completedGroupAlgebraModule hπ hM; x • m) =
      letI := σ.completedGroupAlgebraModule hσ hN; x • f m := by
  let _ := π.completedGroupAlgebraModule hπ hM
  have := π.isScalarTower_completedGroupAlgebraModule hπ hM
  have := π.continuousSMul_completedGroupAlgebraModule hπ hM
  let _ := σ.completedGroupAlgebraModule hσ hN
  have := σ.isScalarTower_completedGroupAlgebraModule hσ hN
  have := σ.continuousSMul_completedGroupAlgebraModule hσ hN
  have := hN.t2Space
  -- Both sides are continuous `R`-linear in `x` and agree on the group elements.
  let a := (ContinuousLinearMap.id R (completedGroupAlgebra R Γ)).smulRight m
  let b := (ContinuousLinearMap.id R (completedGroupAlgebra R Γ)).smulRight (f m)
  have := linearMap_ext_of_continuous (f := (f.toContinuousLinearMap.comp a).toLinearMap)
    (g := b.toLinearMap) (f.toContinuousLinearMap.comp a).continuous b.continuous fun γ ↦ by
      simp only [a, b, ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_coe,
        Function.comp_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
        completedGroupAlgebraModule_of_smul]
      exact congr($(f.isIntertwining' γ) m)
  exact LinearMap.congr_fun this x

/-- **Closed `Γ`-stable submodules are `R[[Γ]]`-submodules.** If a closed `R`-submodule `S` of
`M` is stable under every `π γ`, then it is stable under the action of every element of the
completed group algebra. -/
theorem smul_mem_completedGroupAlgebraModule {S : Submodule R M} (hS : IsClosed (S : Set M))
    (hSπ : ∀ γ, ∀ m ∈ S, π γ m ∈ S) (x : completedGroupAlgebra R Γ) {m : M} (hm : m ∈ S) :
    letI := π.completedGroupAlgebraModule hπ hM
    x • m ∈ S := by
  -- The elements of `R[[Γ]]` sending `m` into `S` form a closed submodule containing the group
  -- elements, hence containing their dense span.
  let _ := π.completedGroupAlgebraModule hπ hM
  have := π.isScalarTower_completedGroupAlgebraModule hπ hM
  have := π.continuousSMul_completedGroupAlgebraModule hπ hM
  let a := (ContinuousLinearMap.id R (completedGroupAlgebra R Γ)).smulRight m
  let T := S.comap a.toLinearMap
  have hT : IsClosed (T : Set (completedGroupAlgebra R Γ)) := hS.preimage a.continuous
  have hspan : Submodule.span R (Set.range (of R Γ)) ≤ T :=
    Submodule.span_le.2 <| Set.range_subset_iff.2 fun γ ↦ by
      rw [SetLike.mem_coe, Submodule.mem_comap, ContinuousLinearMap.coe_coe,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
        completedGroupAlgebraModule_of_smul]
      exact hSπ γ m hm
  have hx : x ∈ closure (Submodule.span R (Set.range (of R Γ)) : Set _) :=
    (dense_span_range_of R Γ).closure_eq ▸ Set.mem_univ x
  simpa [T, a] using closure_minimal hspan hT hx

end ContRepresentation
