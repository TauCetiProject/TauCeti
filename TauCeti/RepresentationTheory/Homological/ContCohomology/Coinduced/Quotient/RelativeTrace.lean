/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Coinduced.Quotient.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Coinduced.RelativeTrace

/-!
# The relative trace between cokernels of units of coinduction

Let `V ≤ U` be open subgroups of a topological group `G`, with `V` of finite index in `U`, and
`φ : M → N` an equivariant homomorphism of discrete `G`-modules. The relative trace
`Coind_V^G M → Coind_U^G M` multiplies the image of `M` by the index `[U : V]`, so together with `φ`
it induces an equivariant homomorphism

```text
Coind_V^G M ⧸ M → Coind_U^G N ⧸ N.
```

It sends the class of the coinduced function supported on `V * g` with value `m` at `g` to the
class of the one supported on `U * g` with value `φ m` at `g`. The construction is
functorial in `φ` and in the pair `V ≤ U`. When `U` has finite index in `G` these classes generate,
and the map is surjective when `φ` is.

For the Galois group of a field, `U` and `V` the subgroups fixing `E` and `E'` for `E ⊆ E'`, and
`φ : μ_m → μ_n` a power map, this is the norm `Res_{E'/F} μ_m / μ_m → Res_{E/F} μ_n / μ_n` followed
by the power map.

## Main definitions

* `TauCeti.ContCohomology.CoindQuotient.relativeTrace`: the induced homomorphism
  `Coind_V^G M ⧸ M →+[G] Coind_U^G N ⧸ N`.

## Main results

* `TauCeti.ContCohomology.CoindQuotient.relativeTrace_mk_single`: its value on the class of a
  single.
* `TauCeti.ContCohomology.CoindQuotient.relativeTrace_id` and
  `TauCeti.ContCohomology.CoindQuotient.relativeTrace_relativeTrace`: functoriality.
* `TauCeti.ContCohomology.CoindQuotient.relativeTrace_surjective`: surjectivity.
-/

public section

namespace TauCeti.ContCohomology.CoindQuotient

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type*} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M] [DistribMulAction G M]
  [ContinuousSMul G M]
  {N : Type*} [AddCommGroup N] [TopologicalSpace N] [DiscreteTopology N] [DistribMulAction G N]
  [ContinuousSMul G N]
  {P : Type*} [AddCommGroup P] [TopologicalSpace P] [DiscreteTopology P] [DistribMulAction G P]
  [ContinuousSMul G P]
  {U V W : Subgroup G}

/-- **The relative trace between cokernels of units**: for `V ≤ U` of finite index, or more
generally for any `U` and `V` with `U ∩ V` of finite index in `U`, and an equivariant homomorphism
`φ : M → N` of discrete `G`-modules, the homomorphism `Coind_V^G M ⧸ M → Coind_U^G N ⧸ N` induced
by the relative trace and `φ`. -/
noncomputable def relativeTrace [(V.subgroupOf U).FiniteIndex] (φ : M →+[G] N) :
    CoindQuotient G V M →+[G] CoindQuotient G U N :=
  liftHom (((coindShortExact G U N).projDistribMulActionHom.comp
      (DiscreteCoind.relativeTrace U V N (Subgroup.subgroupOf_smul_eq U V N))).comp
      (DiscreteCoind.mapHom (φ : M →+ N) fun u => map_smul φ (u : G))) fun m => by
    rw [DistribMulActionHom.comp_apply, DistribMulActionHom.comp_apply,
      DiscreteCoind.mapHom_unit, DiscreteCoind.relativeTrace_unit,
      DiscreteShortExact.projDistribMulActionHom_apply, coindShortExact_proj, map_nsmul, mk_unit,
      smul_zero]

/-- The relative trace on the class of a coinduced function: apply `φ` to the values, then the
relative trace. -/
theorem relativeTrace_mk [(V.subgroupOf U).FiniteIndex] (φ : M →+[G] N)
    (f : DiscreteCoind G V M) :
    relativeTrace φ (mk G V M f) = mk G U N
      (DiscreteCoind.relativeTrace U V N (Subgroup.subgroupOf_smul_eq U V N)
        (DiscreteCoind.mapHom (φ : M →+ N) (fun u => map_smul φ (u : G)) f)) := by
  rw [relativeTrace, liftHom_mk, DistribMulActionHom.comp_apply, DistribMulActionHom.comp_apply,
    DiscreteShortExact.projDistribMulActionHom_apply, coindShortExact_proj]

/-- The relative trace sends the class of the coinduced function supported on `V * g` with value `m`
at `g` to the class of the one supported on `U * g` with value `φ m` at `g`. -/
@[simp]
theorem relativeTrace_mk_single (hVU : V ≤ U) [(V.subgroupOf U).FiniteIndex] (φ : M →+[G] N)
    (hV : IsOpen (V : Set G)) (g : G) (m : M) :
    relativeTrace φ (mk G V M (DiscreteCoind.single G V M hV g m)) =
      mk G U N (DiscreteCoind.single G U N (Subgroup.isOpen_mono hVU hV) g (φ m)) := by
  rw [relativeTrace_mk, DiscreteCoind.mapHom_single,
    DiscreteCoind.relativeTrace_single _ _ _ _ hVU hV, DistribMulActionHom.coe_fn_coe]

/-- The relative trace for `U ≤ U` and the identity of `M` is the identity. -/
@[simp]
theorem relativeTrace_id [(U.subgroupOf U).FiniteIndex] (q : CoindQuotient G U M) :
    relativeTrace (DistribMulActionHom.id G) q = q := by
  obtain ⟨f, rfl⟩ := mk_surjective q
  rw [relativeTrace_mk, DiscreteCoind.relativeTrace_self]
  exact congrArg (mk G U M) (DiscreteCoind.ext fun g => DiscreteCoind.mapHom_apply _ _ f g)

/-- **Transitivity of the relative trace** along `W ≤ V ≤ U` and `M → N → P`. -/
@[simp]
theorem relativeTrace_relativeTrace (hWV : W ≤ V) (hVU : V ≤ U)
    [(W.subgroupOf V).FiniteIndex] [(V.subgroupOf U).FiniteIndex] [(W.subgroupOf U).FiniteIndex]
    (φ : M →+[G] N) (ψ : N →+[G] P) (q : CoindQuotient G W M) :
    relativeTrace (U := U) ψ (relativeTrace (U := V) φ q) = relativeTrace (ψ.comp φ) q := by
  obtain ⟨f, rfl⟩ := mk_surjective q
  rw [relativeTrace_mk, relativeTrace_mk, relativeTrace_mk,
    ← DiscreteCoind.relativeTrace_mapHom V W N (Subgroup.subgroupOf_smul_eq V W N)
      (Subgroup.subgroupOf_smul_eq V W P) (ψ : N →+ P) (fun v => map_smul ψ (v : G))
      (fun w => map_smul ψ (w : G)),
    DiscreteCoind.relativeTrace_relativeTrace U V P _ hWV hVU _
      (Subgroup.subgroupOf_smul_eq U W P)]
  congr 2
  ext g
  simp only [DiscreteCoind.mapHom_apply, DistribMulActionHom.coe_fn_coe,
    DistribMulActionHom.comp_apply]

/-- The relative trace is surjective when `V` is open, `U` has finite index and `φ` is
surjective. -/
theorem relativeTrace_surjective (hV : IsOpen (V : Set G)) (hVU : V ≤ U) [U.FiniteIndex]
    [(V.subgroupOf U).FiniteIndex] {φ : M →+[G] N} (hφ : Function.Surjective φ) :
    Function.Surjective (relativeTrace (U := U) (V := V) φ) := fun q => by
  have hU := Subgroup.isOpen_mono hVU hV
  obtain ⟨f, rfl⟩ := mk_surjective q
  choose s hs using hφ
  refine ⟨∑ x : G ⧸ U, mk G V M (DiscreteCoind.single G V M hV x.out⁻¹ (s (f x.out⁻¹))), ?_⟩
  simp only [map_sum, relativeTrace_mk_single hVU φ hV, hs]
  rw [← map_sum, DiscreteCoind.sum_single hU]

end TauCeti.ContCohomology.CoindQuotient
