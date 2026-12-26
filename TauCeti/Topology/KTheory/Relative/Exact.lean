/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.KTheory.Reduced
public import TauCeti.Topology.KTheory.Relative.Basic
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Complement

import TauCeti.CategoryTheory.GrothendieckGroup.Relative.Boundary
import TauCeti.CategoryTheory.GrothendieckGroup.Relative.Exact

/-!
# The exact sequence `K(X, Y) → K⁰(X) → K⁰(Y)` of a pair

For a subset `Y` of a topological space `X`, the difference map `K(X, Y) → K⁰(X)`,
`[E, F, σ] ↦ [E] - [F]`, is followed by restriction `K⁰(X) → K⁰(Y)`. This file proves that the
sequence

```text
K(X, Y) ──▶ K⁰(X) ──▶ K⁰(Y)
```

is exact at `K⁰(X)` when `Y` is compact and normal, in particular for a closed subspace of a compact
Hausdorff space, with real or complex scalars
(`TauCeti.RelativeTopologicalKZero.exact_toTopologicalKZero_topologicalKZeroPullback`). If
`[E] - [F]` restricts to zero, then `E` and `F` become isomorphic over `Y` after adding a bundle
over `Y`. Over a compact normal base that bundle is a summand of a trivial bundle, which extends to
`X`.

The first map need not be injective: for the disc and its boundary circle, with complex scalars, the
relative group is infinite cyclic and the map is zero. An element of its kernel is the class of an
automorphism over `Y` of a bundle `E` over `X`, and for `Y` compact and normal of a trivial bundle,
so it is given by a clutching map from `Y` to a general linear group. When `Y` is a retract of `X`,
every such automorphism is conjugate to the restriction of an automorphism over `X` of the pullback
of `E|_Y` along the retraction, so its class is zero. Hence, over any space and any nontrivially
normed field, the difference map identifies `K(X, Y)` with the kernel of restriction. For a
basepoint this is the comparison `K(X, {x₀}) ≃+ Kred(X)` with reduced `K⁰`.

## Main definitions

* `TauCeti.RelativeTopologicalKZero.addEquivKerTopologicalKZeroPullbackOfRetraction`: for a
  retract `Y`, the relative group is the kernel of `K⁰(X) → K⁰(Y)`.
* `TauCeti.RelativeTopologicalKZero.addEquivReduced`: `K(X, {x₀})` is reduced `K⁰`.

## Main results

* `TauCeti.RelativeTopologicalKZero.exact_toTopologicalKZero_topologicalKZeroPullback`:
  exactness at `K⁰(X)`.
* `TauCeti.RelativeTopologicalKZero.toTopologicalKZero_injective_of_retraction`: the difference map
  is injective for a retract.
* `TauCeti.RelativeTopologicalKZero.exists_trivial_eq_of`: over a compact normal `X`, every
  relative class is represented by a triple whose second bundle is trivial.
* `TauCeti.RelativeTopologicalKZero.toTopologicalKZero_eq_zero_iff_exists_trivial`: for `Y` compact
  and normal, the kernel of the difference map consists of the classes of automorphisms over `Y` of
  trivial bundles.

## References

* A. Hatcher, *Vector Bundles and K-Theory*, version 2.2 (2017), Proposition 2.9, for exactness at
  `K⁰(X)` for a compact pair, stated for the reduced group of the quotient `X/Y`.
* M. Karoubi, *K-Theory: An Introduction*, Grundlehren **226**, Springer (1978), §II.2 and §II.3,
  for the relative group through triples and its exact sequence.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti.RelativeTopologicalKZero

open FiniteRankAtlas

universe u v

section Field

variable {𝕜 : Type v} [NontriviallyNormedField 𝕜] {X : Type u} [TopologicalSpace X] {Y : Set X}

/-- The composite `K(X, Y) → K⁰(X) → K⁰(Y)` vanishes. -/
@[simp]
theorem topologicalKZeroPullback_subtypeVal_toTopologicalKZero_eq_zero
    (z : RelativeTopologicalKZero 𝕜 X Y) :
    TopologicalKZero.pullback 𝕜 (.subtypeVal Y) (toTopologicalKZero 𝕜 X Y z) = 0 := by
  obtain ⟨z, rfl⟩ := mk_surjective z
  rw [toTopologicalKZero_mk, TopologicalKZero.pullback_def]
  exact RelativeK0.splitK0Map_toSplitK0_eq_zero z

/-- **Exactness of `K(X, Y) → K⁰(X) → K⁰(Y)` at `K⁰(X)`.** The hypothesis says that every bundle
over `Y` is a direct summand of the restriction of a bundle over `X`. It holds by an instance for
real or complex scalars when `Y` is compact and normal
(`TauCeti.FiniteRankAtlas.isSummandDense_pullbackFunctor`), in particular for a closed subspace of
a compact Hausdorff space; no hypothesis on `X` is then needed. -/
theorem exact_toTopologicalKZero_topologicalKZeroPullback [(restrictFunctor 𝕜 X Y).IsSummandDense] :
    Function.Exact (toTopologicalKZero 𝕜 X Y) (TopologicalKZero.pullback 𝕜 (.subtypeVal Y)) := by
  refine fun a ↦ ⟨fun ha ↦ ?_,
    fun ⟨z, hz⟩ ↦ hz ▸ topologicalKZeroPullback_subtypeVal_toTopologicalKZero_eq_zero z⟩
  rw [TopologicalKZero.pullback_def] at ha
  obtain ⟨z, rfl⟩ :=
    (RelativeK0.exact_toSplitK0_splitK0Map.{max u v} (restrictFunctor 𝕜 X Y) a).1 ha
  exact ⟨mk z, toTopologicalKZero_mk z⟩

/-- The kernel of the difference map consists of the classes of automorphisms over `Y` of bundles
over `X`. -/
theorem toTopologicalKZero_eq_zero_iff {z : RelativeTopologicalKZero 𝕜 X Y} :
    toTopologicalKZero 𝕜 X Y z = 0 ↔ ∃ (A : FiniteRankAtlas 𝕜 X)
      (β : (restrictFunctor 𝕜 X Y).obj A ≅ (restrictFunctor 𝕜 X Y).obj A), z = of ⟨A, A, β⟩ := by
  refine ⟨fun hz ↦ ?_, fun ⟨A, β, hz⟩ ↦ by rw [hz, toTopologicalKZero_of, sub_self]⟩
  obtain ⟨z, rfl⟩ := mk_surjective z
  obtain ⟨A, β, rfl⟩ := RelativeK0.exists_eq_of_of_toSplitK0_eq_zero
    ((toTopologicalKZero_mk z).symm.trans hz)
  exact ⟨A, β, mk_of _⟩

/-! ### Retracts and the basepoint -/

/-- If `Y` is a retract of `X`, the difference map `K(X, Y) → K⁰(X)` is injective. -/
theorem toTopologicalKZero_injective_of_retraction (r : C(X, Y))
    (hr : r.comp (.subtypeVal Y) = .id Y) : Function.Injective (toTopologicalKZero 𝕜 X Y) := by
  refine (injective_iff_map_eq_zero _).2 fun z hz ↦ ?_
  obtain ⟨z, rfl⟩ := mk_surjective z
  rw [toTopologicalKZero_mk] at hz
  rw [(injective_iff_map_eq_zero _).1 (RelativeK0.toSplitK0_injective_of_section
    (pullbackFunctor 𝕜 r) (pullbackFunctorCompIsoOfLeftInverse 𝕜 hr)) z hz, map_zero]

variable (𝕜) in
/-- If `Y` is a retract of `X`, the difference map identifies `K(X, Y)` with the kernel of
restriction `K⁰(X) → K⁰(Y)`. No compactness is needed. -/
noncomputable def addEquivKerTopologicalKZeroPullbackOfRetraction (r : C(X, Y))
    (hr : r.comp (.subtypeVal Y) = .id Y) :
    RelativeTopologicalKZero 𝕜 X Y ≃+ (TopologicalKZero.pullback 𝕜 (.subtypeVal Y)).ker :=
  haveI := essSurj_pullbackFunctor_of_leftInverse (𝕜 := 𝕜) hr
  (AddMonoidHom.ofInjective (toTopologicalKZero_injective_of_retraction r hr)).trans
    (AddEquiv.addSubgroupCongr
      exact_toTopologicalKZero_topologicalKZeroPullback.addMonoidHom_ker_eq.symm)

@[simp]
theorem coe_addEquivKerTopologicalKZeroPullbackOfRetraction (r : C(X, Y))
    (hr : r.comp (.subtypeVal Y) = .id Y) (z : RelativeTopologicalKZero 𝕜 X Y) :
    (addEquivKerTopologicalKZeroPullbackOfRetraction 𝕜 r hr z : TopologicalKZero 𝕜 X) =
      toTopologicalKZero 𝕜 X Y z := (rfl)

@[simp]
theorem toTopologicalKZero_addEquivKerTopologicalKZeroPullbackOfRetraction_symm (r : C(X, Y))
    (hr : r.comp (.subtypeVal Y) = .id Y)
    (a : (TopologicalKZero.pullback 𝕜 (.subtypeVal Y) : TopologicalKZero 𝕜 X →+ _).ker) :
    toTopologicalKZero 𝕜 X Y
      ((addEquivKerTopologicalKZeroPullbackOfRetraction 𝕜 r hr).symm a) = a := by
  rw [← coe_addEquivKerTopologicalKZeroPullbackOfRetraction r hr, AddEquiv.apply_symm_apply]

variable (𝕜) in
/-- **The relative group of a based space is reduced `K⁰`**: the difference map identifies
`K(X, {x₀})` with the kernel of the augmentation at `x₀`, for every space `X`. -/
noncomputable def addEquivReduced (x₀ : X) :
    RelativeTopologicalKZero 𝕜 X {x₀} ≃+ TopologicalKZero.reduced 𝕜 x₀ :=
  (addEquivKerTopologicalKZeroPullbackOfRetraction 𝕜 (.const X ⟨x₀, rfl⟩)
    (ContinuousMap.ext fun _ ↦ Subsingleton.elim _ _)).trans
      (AddEquiv.addSubgroupCongr (TopologicalKZero.ker_pullback_subtypeVal_singleton x₀))

@[simp]
theorem coe_addEquivReduced (x₀ : X) (z : RelativeTopologicalKZero 𝕜 X {x₀}) :
    (addEquivReduced 𝕜 x₀ z : TopologicalKZero 𝕜 X) = toTopologicalKZero 𝕜 X {x₀} z := (rfl)

@[simp]
theorem toTopologicalKZero_addEquivReduced_symm (x₀ : X) (a : TopologicalKZero.reduced 𝕜 x₀) :
    toTopologicalKZero 𝕜 X {x₀} ((addEquivReduced 𝕜 x₀).symm a) = a := by
  rw [← coe_addEquivReduced, AddEquiv.apply_symm_apply]

end Field

/-! ### Representatives by trivial bundles -/

section Compact

variable {𝕜 : Type v} [RCLike 𝕜] {X : Type u} [TopologicalSpace X] {Y : Set X}

/-- Over a compact normal base, in particular a compact Hausdorff base, every class in `K(X, Y)` is
the class of a triple `(E, F, σ)` with `F` trivial of constant rank. -/
theorem exists_trivial_eq_of [CompactSpace X] [NormalSpace X]
    (z : RelativeTopologicalKZero 𝕜 X Y) :
    ∃ (A : FiniteRankAtlas 𝕜 X) (n : ℕ) (σ : (restrictFunctor 𝕜 X Y).obj A ≅
      (restrictFunctor 𝕜 X Y).obj (trivial 𝕜 X (.const X n))), z = of ⟨A, _, σ⟩ := by
  obtain ⟨z, rfl⟩ := mk_surjective z
  obtain ⟨⟨A, D, σ⟩, rfl⟩ := RelativeK0.exists_eq_of z
  obtain ⟨n, S, ⟨f⟩⟩ := D.exists_biprod_iso_trivial
  -- Add the identity triple `(S, id, S)`, then replace `D ⊞ S` by the trivial atlas.
  exact ⟨A ⊞ S, n, _,
    (congrArg mk (RelativeK0.of_biprod_refl_trans_mapIso σ S f).symm).trans (mk_of _)⟩

/-- For `Y` compact and normal, the kernel of the difference map `K(X, Y) → K⁰(X)` consists of the
classes of automorphisms over `Y` of trivial bundles of constant rank. No hypothesis on `X` is
needed. -/
theorem toTopologicalKZero_eq_zero_iff_exists_trivial [CompactSpace Y] [NormalSpace Y]
    {z : RelativeTopologicalKZero 𝕜 X Y} :
    toTopologicalKZero 𝕜 X Y z = 0 ↔ ∃ (n : ℕ)
      (β : (restrictFunctor 𝕜 X Y).obj (trivial 𝕜 X (.const X n)) ≅
        (restrictFunctor 𝕜 X Y).obj (trivial 𝕜 X (.const X n))), z = of ⟨_, _, β⟩ := by
  refine ⟨fun hz ↦ ?_, fun ⟨_, β, hz⟩ ↦ toTopologicalKZero_eq_zero_iff.2 ⟨_, β, hz⟩⟩
  obtain ⟨A, β, rfl⟩ := toTopologicalKZero_eq_zero_iff.1 hz
  -- The class of `β` is the boundary of its class in `K₁`, which any complement over `Y` computes.
  -- The trivial atlas over `Y` is literally the restriction of the trivial atlas over `X`
  -- (`FiniteRankAtlas.pullback_trivial`), so `e` is used as an isomorphism to that restriction.
  obtain ⟨n, S, ⟨e⟩⟩ := ((restrictFunctor 𝕜 X Y).obj A).exists_biprod_iso_trivial
  refine ⟨n, e.symm ≪≫ biprod.mapIso β (Iso.refl S) ≪≫ e, ?_⟩
  rw [← mk_of, ← RelativeK0.boundary_of_obj]
  exact (congrArg mk (RelativeK0.boundary_of (P := trivial 𝕜 X (.const X n)) e β)).trans (mk_of _)

end Compact

end TauCeti.RelativeTopologicalKZero
