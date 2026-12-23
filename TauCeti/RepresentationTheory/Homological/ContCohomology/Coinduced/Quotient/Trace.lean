/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Coinduced.Quotient.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Coinduced.RelativeTrace
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex

/-!
# The trace between cokernels of units of coinduction

Let `V ≤ U` be open subgroups of a compact group `G` and `φ : M → N` an equivariant homomorphism of
discrete `G`-modules. The relative trace `Coind_V^G M → Coind_U^G M` multiplies the image of `M` by
the index `[U : V]`, so together with `φ` it induces an equivariant homomorphism

```text
Coind_V^G M ⧸ M → Coind_U^G N ⧸ N.
```

It sends the class of the coinduced function supported on `V * g` with value `m` at `g` to the
class of the one supported on `U * g` with value `φ m` at `g`. These classes generate, so the
construction is functorial in `φ` and in the pair `V ≤ U`, and it is surjective when `φ` is.

For the Galois group of a field, `U` and `V` the subgroups fixing `E` and `E'` for `E ⊆ E'`, and
`φ : μ_m → μ_n` a power map, this is the norm `Res_{E'/F} μ_m / μ_m → Res_{E/F} μ_n / μ_n` followed
by the power map.

## Main definitions

* `TauCeti.ContCohomology.CoindQuotient.trace`: the induced homomorphism
  `Coind_V^G M ⧸ M →+[G] Coind_U^G N ⧸ N`.

## Main results

* `TauCeti.ContCohomology.CoindQuotient.trace_mk_single`: its value on the class of a single.
* `TauCeti.ContCohomology.CoindQuotient.trace_id` and
  `TauCeti.ContCohomology.CoindQuotient.trace_trace`: functoriality.
* `TauCeti.ContCohomology.CoindQuotient.trace_surjective`: surjectivity.
-/

public section

namespace TauCeti.ContCohomology.CoindQuotient

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {M : Type*} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M] [DistribMulAction G M]
  [ContinuousSMul G M]
  {N : Type*} [AddCommGroup N] [TopologicalSpace N] [DiscreteTopology N] [DistribMulAction G N]
  [ContinuousSMul G N]
  {P : Type*} [AddCommGroup P] [TopologicalSpace P] [DiscreteTopology P] [DistribMulAction G P]
  [ContinuousSMul G P]
  {U V W : Subgroup G}

/-- **The trace between cokernels of units**: for `V ≤ U` and an equivariant homomorphism
`φ : M → N` of discrete `G`-modules, the homomorphism `Coind_V^G M ⧸ M → Coind_U^G N ⧸ N` induced
by the relative trace and `φ`. -/
noncomputable def trace (hVU : V ≤ U) [(V.subgroupOf U).FiniteIndex] (φ : M →+[G] N) :
    CoindQuotient G V M →+[G] CoindQuotient G U N :=
  liftHom ((mkHom.comp
      (DiscreteCoind.relativeTrace U V hVU N DiscreteCoind.smul_eq_subgroupOf_smul
        isClosed_closure.isCompact)).comp
      (DiscreteCoind.mapHom (φ : M →+ N) fun u => map_smul φ (u : G))) fun m => by
    have h : DiscreteCoind.mapHom (φ : M →+ N) (fun u => map_smul φ (u : G))
        (DiscreteCoind.unit G V M m) = DiscreteCoind.unit G V N (φ m) := by
      ext g
      rw [DiscreteCoind.mapHom_apply, DiscreteCoind.unit_apply, DiscreteCoind.unit_apply,
        DistribMulActionHom.coe_fn_coe, map_smul]
    rw [DistribMulActionHom.comp_apply, DistribMulActionHom.comp_apply, h,
      DiscreteCoind.relativeTrace_unit, mkHom_apply, map_nsmul, mk_unit, smul_zero]

/-- The trace on the class of a coinduced function: apply `φ` to the values, then the relative
trace. -/
theorem trace_mk (hVU : V ≤ U) [(V.subgroupOf U).FiniteIndex] (φ : M →+[G] N)
    (f : DiscreteCoind G V M) :
    trace hVU φ (mk G V M f) = mk G U N
      (DiscreteCoind.relativeTrace U V hVU N DiscreteCoind.smul_eq_subgroupOf_smul
        isClosed_closure.isCompact
        (DiscreteCoind.mapHom (φ : M →+ N) (fun u => map_smul φ (u : G)) f)) := by
  rw [trace, liftHom_mk, DistribMulActionHom.comp_apply, DistribMulActionHom.comp_apply,
    mkHom_apply]

/-- The trace sends the class of the coinduced function supported on `V * g` with value `m` at `g`
to the class of the one supported on `U * g` with value `φ m` at `g`. -/
@[simp]
theorem trace_mk_single (hVU : V ≤ U) [(V.subgroupOf U).FiniteIndex] (φ : M →+[G] N)
    (hV : IsOpen (V : Set G)) (g : G) (m : M) :
    trace hVU φ (mk G V M (DiscreteCoind.single G V M hV g m)) =
      mk G U N (DiscreteCoind.single G U N (Subgroup.isOpen_mono hVU hV) g (φ m)) := by
  rw [trace_mk, DiscreteCoind.mapHom_single, DiscreteCoind.relativeTrace_single _ _ _ _ _ _ hV,
    DistribMulActionHom.coe_fn_coe]

/-- The trace for `U ≤ U` and the identity of `M` is the identity. -/
theorem trace_id [(U.subgroupOf U).FiniteIndex] (hU : IsOpen (U : Set G))
    (q : CoindQuotient G U M) : trace le_rfl (DistribMulActionHom.id G) q = q := by
  have : U.FiniteIndex := OpenSubgroup.finiteIndex_toSubgroup ⟨U, hU⟩
  have h : (trace (le_refl U) (DistribMulActionHom.id G : M →+[G] M) :
      CoindQuotient G U M →+ CoindQuotient G U M) = AddMonoidHom.id _ :=
    addMonoidHom_ext_single hU fun g m => by simp
  exact DFunLike.congr_fun h q

/-- **Transitivity of the trace** along `W ≤ V ≤ U` and `M → N → P`. -/
theorem trace_trace (hW : IsOpen (W : Set G)) (hWV : W ≤ V) (hVU : V ≤ U)
    [(W.subgroupOf V).FiniteIndex] [(V.subgroupOf U).FiniteIndex] [(W.subgroupOf U).FiniteIndex]
    (φ : M →+[G] N) (ψ : N →+[G] P) (q : CoindQuotient G W M) :
    trace hVU ψ (trace hWV φ q) = trace (hWV.trans hVU) (ψ.comp φ) q := by
  have : W.FiniteIndex := OpenSubgroup.finiteIndex_toSubgroup ⟨W, hW⟩
  have h : (trace hVU ψ : CoindQuotient G V N →+ CoindQuotient G U P).comp
      (trace hWV φ : CoindQuotient G W M →+ CoindQuotient G V N) =
      (trace (hWV.trans hVU) (ψ.comp φ) : CoindQuotient G W M →+ CoindQuotient G U P) :=
    addMonoidHom_ext_single hW fun g m => by simp
  exact DFunLike.congr_fun h q

/-- The trace is surjective when `V` is open and `φ` is surjective. -/
theorem trace_surjective (hV : IsOpen (V : Set G)) (hVU : V ≤ U)
    [(V.subgroupOf U).FiniteIndex] {φ : M →+[G] N} (hφ : Function.Surjective φ) :
    Function.Surjective (trace hVU φ) := fun q => by
  have hU := Subgroup.isOpen_mono hVU hV
  have : U.FiniteIndex := OpenSubgroup.finiteIndex_toSubgroup ⟨U, hU⟩
  obtain ⟨f, rfl⟩ := mk_surjective q
  choose s hs using hφ
  refine ⟨∑ x : G ⧸ U, mk G V M (DiscreteCoind.single G V M hV x.out⁻¹ (s (f x.out⁻¹))), ?_⟩
  simp only [map_sum, trace_mk_single, hs]
  rw [← map_sum, DiscreteCoind.sum_single hU]

end TauCeti.ContCohomology.CoindQuotient
