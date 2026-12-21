/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.Maps.Proper.Basic

/-!
# Precomposition with compact lifting

Precomposition with `q : A → B` is an embedding whenever every compact subset of `B` is exactly
the image of a compact subset of `A`. This includes proper continuous surjections.

If `q : A → B` is a proper continuous surjection, then precomposition with `q` embeds the space
`C(B, X)` of continuous maps, with the compact-open topology, in `C(A, X)`. The reason is that the
preimage of a compact subset of `B` under `q` is compact, so every subbasic compact-open condition
on `B` is the pullback of a subbasic compact-open condition on `A`.

The main example is a continuous surjection from a compact space to a Hausdorff space, which is
proper by `Continuous.isProperMap`. Combined with the fact that a proper surjection is a quotient
map, this identifies mapping spaces out of a quotient such as `I^n / ∂I^n ≅ S^n` (for `n ≥ 1`)
with subspaces of mapping spaces out of the cube.

## Main declarations

* `ContinuousMap.isInducing_precomp_of_compact_lifting`: exact compact images suffice for
  precomposition to be inducing, with an arbitrary target space.
* `ContinuousMap.isEmbedding_precomp_of_compact_lifting`: the same, as an embedding.
* `ContinuousMap.isInducing_precomp_of_surjective`: precomposition with a proper continuous
  surjection `q : A → B` is inducing, on the compact-open topologies.
* `ContinuousMap.isEmbedding_precomp_of_surjective`: the same, as an embedding.
* `ContinuousMap.homeomorphFactorsThrough`, with `homeomorphFactorsThrough_apply` and
  `homeomorphFactorsThrough_symm_apply_comp`: for such a `q`, `C(B, X)` is homeomorphic to the
  subspace of maps `A → X` that are constant on the fibres of `q`.
-/

public section

open Set Topology

namespace ContinuousMap

variable {A B X : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace X]

/-- Precomposition is inducing if every compact set is the image of a compact set. -/
theorem isInducing_precomp_of_compact_lifting (q : C(A, B))
    (hq : ∀ K : Set B, IsCompact K → ∃ L : Set A, IsCompact L ∧ q '' L = K) :
    IsInducing (fun f : C(B, X) => f.comp q) := by
  refine ⟨le_antisymm (continuous_iff_le_induced.mp (continuous_precomp q)) ?_⟩
  refine le_generateFrom ?_
  rintro _ ⟨K, hK, U, hU, rfl⟩
  obtain ⟨L, hL, hLK⟩ := hq K hK
  refine ⟨_, isOpen_setOfPred_mapsTo hL hU, ?_⟩
  ext f
  simp only [mem_preimage, mem_ofPred_eq, coe_comp]
  rw [← mapsTo_image_iff, hLK]

/-- Precomposition is an embedding if every compact set is the image of a compact set. The
lifting hypothesis for singletons makes `q` surjective, so precomposition is injective. -/
theorem isEmbedding_precomp_of_compact_lifting (q : C(A, B))
    (hq : ∀ K : Set B, IsCompact K → ∃ L : Set A, IsCompact L ∧ q '' L = K) :
    IsEmbedding (fun f : C(B, X) => f.comp q) := by
  have hsurj : Function.Surjective q := fun b ↦ by
    obtain ⟨L, -, hL⟩ := hq {b} isCompact_singleton
    have hb : b ∈ q '' L := by
      rw [hL]
      exact mem_singleton b
    obtain ⟨a, -, ha⟩ := hb
    exact ⟨a, ha⟩
  exact ⟨isInducing_precomp_of_compact_lifting q hq, fun _ _ h ↦ (cancel_right hsurj).1 h⟩

/-- Precomposition with a proper continuous surjection `q` is an embedding for the compact-open
topologies: the preimage of a compact set is a compact lift of it. -/
theorem isEmbedding_precomp_of_surjective (q : C(A, B)) (hq : IsProperMap q)
    (hsurj : Function.Surjective q) :
    IsEmbedding (fun f : C(B, X) => f.comp q) :=
  isEmbedding_precomp_of_compact_lifting q fun K hK ↦
    ⟨q ⁻¹' K, hq.isCompact_preimage hK, image_preimage_eq K hsurj⟩

/-- Precomposition with a proper continuous surjection `q` is inducing for the compact-open
topologies. -/
theorem isInducing_precomp_of_surjective (q : C(A, B)) (hq : IsProperMap q)
    (hsurj : Function.Surjective q) :
    IsInducing (fun f : C(B, X) => f.comp q) :=
  (isEmbedding_precomp_of_surjective q hq hsurj).isInducing

/-- Maps out of the quotient `B` of `A` by a proper continuous surjection `q` are the maps out of
`A` that are constant on the fibres of `q`: precomposition with `q` is a homeomorphism from
`C(B, X)` onto the subspace of such maps. -/
noncomputable def homeomorphFactorsThrough (q : C(A, B)) (hq : IsProperMap q)
    (hsurj : Function.Surjective q) :
    C(B, X) ≃ₜ {g : C(A, X) // Function.FactorsThrough g q} :=
  have hqm : IsQuotientMap q := hq.isClosedMap.isQuotientMap q.continuous hsurj
  have hcont : Continuous (hqm.liftEquiv (Z := X)).symm :=
    continuous_induced_rng.2 (continuous_precomp q)
  (hqm.liftEquiv (Z := X)).symm.toHomeomorphOfIsInducing
    (IsInducing.of_comp hcont continuous_subtypeVal (isInducing_precomp_of_surjective q hq hsurj))

/-- The map out of `A` attached to `f : C(B, X)` by `homeomorphFactorsThrough` is `f ∘ q`. -/
@[simp]
theorem homeomorphFactorsThrough_apply (q : C(A, B)) (hq : IsProperMap q)
    (hsurj : Function.Surjective q) (f : C(B, X)) :
    (homeomorphFactorsThrough q hq hsurj f : C(A, X)) = f.comp q := by
  rw [homeomorphFactorsThrough]
  -- the underlying function of the equivalence is `lift`'s inverse, i.e. precomposition with `q`
  rfl

/-- The inverse of `homeomorphFactorsThrough` evaluates, at the image under `q` of a point, to the
value at that point of the map out of the source. -/
@[simp]
theorem homeomorphFactorsThrough_symm_apply_comp (q : C(A, B)) (hq : IsProperMap q)
    (hsurj : Function.Surjective q) (g : {g : C(A, X) // Function.FactorsThrough g q}) (a : A) :
    (homeomorphFactorsThrough q hq hsurj).symm g (q a) = g.val a := by
  have h := congrArg (fun f : {g : C(A, X) // Function.FactorsThrough g q} => f.val a)
    ((homeomorphFactorsThrough q hq hsurj).apply_symm_apply g)
  rwa [homeomorphFactorsThrough_apply] at h

end ContinuousMap
