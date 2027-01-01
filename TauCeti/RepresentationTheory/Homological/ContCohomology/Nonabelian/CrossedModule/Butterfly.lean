/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.CrossedModule.Butterfly
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.CrossedModule.Braided
import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.CrossedModule.QuasiIso
import TauCeti.Topology.Algebra.Module.OpenQuotient
import TauCeti.Topology.Algebra.MulAction.Discrete

/-!
# Cohomology of the two crossed modules of a flippable butterfly

Let `G` be a topological group acting continuously on the discrete groups of a flippable butterfly

```
T       T'
 κ ↘ ↙ ι
    E
 π ↙ ↘ ρ
H       H'
```

compatibly with its homomorphisms. The crossed modules `T → H` and `T' → H'` are both
quasi-isomorphic to `T × T' → E`, so they have the same cohomology in degrees `0` and `1`. This
file records the resulting bijections and their values on classes that come from `E`: the classes of
`π x` and `ρ x` in `H⁰` correspond for a fixed point `x` of `E`, and the images in `H¹` of `π_* c`
and `ρ_* c` correspond for a class `c` in `H¹(G, E)`.

If `T'` is central in `E` and `H'` is commutative, then `T' → H'` is a complex of abelian groups,
with its usual group structure on `H¹`, and `H¹(G, T → H)` is a commutative group by the commutator
braiding of the butterfly. The bijection is then an isomorphism of groups.

For a central extension `1 → Z → Gt → G → 1` of a reductive group by a torus with simply
connected derived group `Gt_der`, this computes the abelianized Galois cohomology of `G`, which is
the cohomology of `Gt_der → G`, as that of the complex `Z → Gt / Gt_der`. This case is in
`TauCeti/Algebra/AlgebraicGroup/Reductive/AbelianizedCohomology.lean`.

## Main definitions

* `TauCeti.CrossedModule.IsFlippableButterfly.h0Equiv`: the isomorphism
  `H⁰(G, T → H) ≃* H⁰(G, T' → H')`.
* `TauCeti.CrossedModule.IsFlippableButterfly.h1Equiv`: the bijection
  `H¹(G, T → H) ≃ H¹(G, T' → H')`.
* `TauCeti.CrossedModule.IsFlippableButterfly.h1MulEquiv`: the same bijection as an isomorphism of
  groups, if `T'` is central in `E` and `H'` is commutative.

## Main results

* `TauCeti.CrossedModule.IsFlippableButterfly.h0Equiv_ofFixedPoints`,
  `TauCeti.CrossedModule.IsFlippableButterfly.h1Equiv_ofH1`: the values on classes from `E`.
* `TauCeti.CrossedModule.IsFlippableButterfly.h1Equiv_mul`: if `T'` is central in `E` and `H'` is
  commutative, then the bijection in degree `1` is multiplicative.

## References

* B. Noohi, *Group cohomology with coefficients in a crossed module*, J. Inst. Math. Jussieu 10
  (2011), 359–404.
* J.-P. Labesse, *Cohomologie, stabilisation et changement de base*, Astérisque 257 (1999),
  §1.2 and §1.6.
-/

public section

namespace TauCeti

namespace CrossedModule

namespace IsFlippableButterfly

section Continuity

variable {G T T' E H H' : Type*} [Monoid G] [TopologicalSpace G]
  [Group T] [MulDistribMulAction G T] [Group T'] [MulDistribMulAction G T']
  [Group E] [TopologicalSpace E] [DiscreteTopology E] [MulDistribMulAction G E]
  [ContinuousSMul G E] [Group H] [MulDistribMulAction G H] [Group H'] [MulDistribMulAction G H']
  {κ : T →* E} {ι : T' →* E} {π : E →* H} {ρ : E →* H'}
  (h : IsFlippableButterfly κ ι π ρ) [h.IsEquivariant G]

include h in
/-- The action of `G` on `T` is continuous, because `T` is a subgroup of `E`. -/
theorem continuousSMul_source [TopologicalSpace T] [DiscreteTopology T] : ContinuousSMul G T :=
  h.injective_left.continuousSMul_of_discreteTopology (IsEquivariant.map_smul_left h)

include h in
/-- The action of `G` on `H` is continuous, because `H` is a quotient of `E`. -/
theorem continuousSMul_target [TopologicalSpace H] [DiscreteTopology H] : ContinuousSMul G H :=
  let f : E →[G] H := ⟨π, IsEquivariant.proj_smul_left h⟩
  have hf : IsOpenQuotientMap f :=
    ⟨h.surjective_left, continuous_of_discreteTopology, fun _ _ ↦ isOpen_discrete _⟩
  hf.continuousSMul

end Continuity

variable {G T T' E H H' : Type*} [Group G] [TopologicalSpace G]
  [Group T] [TopologicalSpace T] [DiscreteTopology T] [MulDistribMulAction G T]
  [Group T'] [TopologicalSpace T'] [DiscreteTopology T'] [MulDistribMulAction G T']
  [Group E] [TopologicalSpace E] [DiscreteTopology E] [MulDistribMulAction G E]
  [ContinuousSMul G E] [Group H] [MulDistribMulAction G H] [Group H'] [MulDistribMulAction G H']
  {κ : T →* E} {ι : T' →* E} {π : E →* H} {ρ : E →* H'}
  (h : IsFlippableButterfly κ ι π ρ) [h.IsEquivariant G]

section Degree0

variable [ContinuousSMul G T] [ContinuousSMul G T']

/-- The homomorphism `H⁰(G, T × T' → E) → H⁰(G, T → H)` induced by the first projection and
`π`. -/
noncomputable abbrev h0Fst : H0 G h.prodCrossedModule →* H0 G h.crossedModule :=
  H0.map (ContinuousMonoidHom.id G) h.fst (fun g t ↦ by simp)
    (fun g x ↦ by simpa using IsEquivariant.proj_smul_left h g x)

/-- The homomorphism `H⁰(G, T × T' → E) → H⁰(G, T' → H')` induced by the second projection and
`ρ`. -/
noncomputable abbrev h0Snd : H0 G h.prodCrossedModule →* H0 G h.symm.crossedModule :=
  H0.map (ContinuousMonoidHom.id G) h.snd (fun g t ↦ by simp)
    (fun g x ↦ by simpa using IsEquivariant.proj_smul_right h g x)

/-- The map `h0Fst` is bijective. -/
theorem h0Fst_bijective : Function.Bijective (h.h0Fst (G := G)) :=
  H0.map_bijective _ _ _ h.fst_kerMap_bijective h.fst_cokerMap_bijective

/-- The map `h0Snd` is bijective. -/
theorem h0Snd_bijective : Function.Bijective (h.h0Snd (G := G)) :=
  H0.map_bijective _ _ _ h.snd_kerMap_bijective h.snd_cokerMap_bijective

/-- **The two crossed modules of a flippable butterfly have the same `H⁰`.** The isomorphism
`H⁰(G, T → H) ≃* H⁰(G, T' → H')` is characterised by `h0Equiv_h0Fst`: it sends the image of a
class of `H⁰(G, T × T' → E)` under `h0Fst` to its image under `h0Snd`. -/
noncomputable def h0Equiv : H0 G h.crossedModule ≃* H0 G h.symm.crossedModule :=
  (MulEquiv.ofBijective _ h.h0Fst_bijective).symm.trans (MulEquiv.ofBijective _ h.h0Snd_bijective)

/-- The defining property of `h0Equiv`. -/
@[simp]
theorem h0Equiv_h0Fst (x : H0 G h.prodCrossedModule) : h.h0Equiv (h.h0Fst x) = h.h0Snd x :=
  congrArg h.h0Snd ((MulEquiv.ofBijective _ h.h0Fst_bijective).symm_apply_apply x)

/-- The isomorphism in degree `0` of the flipped butterfly is the inverse isomorphism. -/
theorem symm_h0Equiv : h.symm.h0Equiv (G := G) = h.h0Equiv.symm := by
  have hid : (ContinuousMonoidHom.id G).comp (.id G) = .id G := by ext; simp
  refine MulEquiv.ext <| h.h0Snd_bijective.surjective.forall.2 fun x ↦ ?_
  rw [MulEquiv.eq_symm_apply, ← h.h0Equiv_h0Fst]
  -- Exchanging the factors of `T × T'` turns `h0Snd` into `h0Fst` of the flipped butterfly.
  simpa [H0.map_map, hid] using congrArg h.h0Equiv <|
    h.symm.h0Equiv_h0Fst (H0.map (ContinuousMonoidHom.id G) h.swap
      (fun g t ↦ by simp) (fun g x ↦ by simp) x)

/-- For a fixed point `x` of `E`, the isomorphism sends the class of `π x` to the class of
`ρ x`. -/
theorem h0Equiv_ofFixedPoints (x : FixedPoints.subgroup G E)
    {y : FixedPoints.subgroup G H} (hy : (y : H) = π x)
    {y' : FixedPoints.subgroup G H'} (hy' : (y' : H') = ρ x) :
    h.h0Equiv (H0.ofFixedPoints G h.crossedModule y) =
      H0.ofFixedPoints G h.symm.crossedModule y' := by
  have hx : h.h0Fst (H0.ofFixedPoints G h.prodCrossedModule x) =
      H0.ofFixedPoints G h.crossedModule y :=
    H0.map_ofFixedPoints _ _ _ _ _ _ (by simpa using hy)
  rw [← hx, h0Equiv_h0Fst]
  exact H0.map_ofFixedPoints _ _ _ _ _ _ (by simpa using hy')

end Degree0

section Degree1

variable [TopologicalSpace H] [DiscreteTopology H] [TopologicalSpace H'] [DiscreteTopology H']

variable [ContinuousMul G]

/-- The map `H¹(G, T × T' → E) → H¹(G, T → H)` induced by the first projection and `π`. -/
noncomputable abbrev h1Fst : H1 G h.prodCrossedModule → H1 G h.crossedModule :=
  H1.map (ContinuousMonoidHom.id G) h.fst (fun g t ↦ by simp)
    (fun g x ↦ by simpa using IsEquivariant.proj_smul_left h g x) continuous_of_discreteTopology

/-- The map `H¹(G, T × T' → E) → H¹(G, T' → H')` induced by the second projection and `ρ`. -/
noncomputable abbrev h1Snd : H1 G h.prodCrossedModule → H1 G h.symm.crossedModule :=
  H1.map (ContinuousMonoidHom.id G) h.snd (fun g t ↦ by simp)
    (fun g x ↦ by simpa using IsEquivariant.proj_smul_right h g x) continuous_of_discreteTopology

omit [TopologicalSpace H'] [DiscreteTopology H'] in
/-- The map `h1Fst` is bijective. -/
theorem h1Fst_bijective : Function.Bijective (h.h1Fst (G := G)) :=
  have := h.continuousSMul_source (G := G)
  have := h.symm.continuousSMul_source (G := G)
  have := h.continuousSMul_target (G := G)
  H1.map_bijective _ _ _ h.fst_kerMap_bijective h.fst_cokerMap_bijective

omit [TopologicalSpace H] [DiscreteTopology H] in
/-- The map `h1Snd` is bijective. -/
theorem h1Snd_bijective : Function.Bijective (h.h1Snd (G := G)) :=
  have := h.continuousSMul_source (G := G)
  have := h.symm.continuousSMul_source (G := G)
  have := h.symm.continuousSMul_target (G := G)
  H1.map_bijective _ _ _ h.snd_kerMap_bijective h.snd_cokerMap_bijective

/-- **The two crossed modules of a flippable butterfly have the same `H¹`.** The bijection
`H¹(G, T → H) ≃ H¹(G, T' → H')` is characterised by `h1Equiv_h1Fst`: it sends the image of a
class of `H¹(G, T × T' → E)` under `h1Fst` to its image under `h1Snd`. -/
noncomputable def h1Equiv : H1 G h.crossedModule ≃ H1 G h.symm.crossedModule :=
  (Equiv.ofBijective _ h.h1Fst_bijective).symm.trans (Equiv.ofBijective _ h.h1Snd_bijective)

/-- The defining property of `h1Equiv`. -/
@[simp]
theorem h1Equiv_h1Fst (x : H1 G h.prodCrossedModule) : h.h1Equiv (h.h1Fst x) = h.h1Snd x :=
  congrArg h.h1Snd ((Equiv.ofBijective _ h.h1Fst_bijective).symm_apply_apply x)

/-- The bijection in degree `1` of the flipped butterfly is the inverse bijection. -/
theorem symm_h1Equiv : h.symm.h1Equiv (G := G) = h.h1Equiv.symm := by
  have hid : (ContinuousMonoidHom.id G).comp (.id G) = .id G := by ext; simp
  refine Equiv.ext <| h.h1Snd_bijective.surjective.forall.2 fun x ↦ ?_
  rw [Equiv.eq_symm_apply, ← h.h1Equiv_h1Fst]
  -- Exchanging the factors of `T × T'` turns `h1Snd` into `h1Fst` of the flipped butterfly.
  simpa [H1.map_map, hid] using congrArg h.h1Equiv <|
    h.symm.h1Equiv_h1Fst (H1.map (ContinuousMonoidHom.id G) h.swap
      (fun g t ↦ by simp) (fun g x ↦ by simp) continuous_of_discreteTopology x)

/-- The bijection in degree `1` preserves the base point. -/
@[simp]
theorem h1Equiv_one : h.h1Equiv (1 : H1 G h.crossedModule) = 1 := by
  simpa only [H1.map_one] using h.h1Equiv_h1Fst (G := G) 1

/-- For a class `c` of `H¹(G, E)`, the bijection sends the image of `π_* c` in `H¹(G, T → H)` to
the image of `ρ_* c` in `H¹(G, T' → H')`. -/
@[simp]
theorem h1Equiv_ofH1 (c : NonabelianH1 G E) :
    h.h1Equiv (H1.ofH1 (NonabelianH1.map (ContinuousMonoidHom.id G)
        ⟨π, continuous_of_discreteTopology⟩
        (fun g x ↦ by simpa using IsEquivariant.proj_smul_left h g x) c)) =
      H1.ofH1 (NonabelianH1.map (ContinuousMonoidHom.id G)
        ⟨ρ, continuous_of_discreteTopology⟩
        (fun g x ↦ by simpa using IsEquivariant.proj_smul_right h g x) c) := by
  simpa only [H1.map_ofH1, fst_right, snd_right] using h.h1Equiv_h1Fst (H1.ofH1 c)

/-- **If `T'` is central in `E` and `H'` is commutative, then the bijection
`H¹(G, T → H) ≃ H¹(G, T' → H')` is multiplicative**, for the group structures defined by the
commutator braiding of `T → H` and by the trivial braiding of the complex `T' → H'`. -/
theorem h1Equiv_mul [ContinuousSMul G H] [ContinuousSMul G H'] [IsMulCommutative H']
    (hι : ι.range ≤ Subgroup.center E) (x y : H1 G h.crossedModule) :
    letI := H1.commGroupOfBraiding (G := G) (h.braiding hι)
    letI := H1.commGroupOfBraiding (G := G)
      (Braiding.trivial (h.symm_crossedModule_act_eq_one_of_range_le_center hι))
    h.h1Equiv (x * y) = h.h1Equiv x * h.h1Equiv y := by
  obtain ⟨x, rfl⟩ := h.h1Fst_bijective.surjective x
  obtain ⟨y, rfl⟩ := h.h1Fst_bijective.surjective y
  rw [← H1.map_mul (h.prodBraiding hι) (h.braiding hι) _ _ _ _ _ (by simp), h1Equiv_h1Fst,
    h1Equiv_h1Fst, h1Equiv_h1Fst]
  exact H1.map_mul (h.prodBraiding hι)
    (Braiding.trivial (h.symm_crossedModule_act_eq_one_of_range_le_center hι))
    _ _ _ _ _ (by simp) x y

/-- **If `T'` is central in `E` and `H'` is commutative, then the two crossed modules of a flippable
butterfly have isomorphic groups `H¹`**, for the group structures of `h1Equiv_mul`. -/
noncomputable def h1MulEquiv [ContinuousSMul G H] [ContinuousSMul G H'] [IsMulCommutative H']
    (hι : ι.range ≤ Subgroup.center E) :
    letI := H1.commGroupOfBraiding (G := G) (h.braiding hι)
    letI := H1.commGroupOfBraiding (G := G)
      (Braiding.trivial (h.symm_crossedModule_act_eq_one_of_range_le_center hι))
    H1 G h.crossedModule ≃* H1 G h.symm.crossedModule :=
  letI := H1.commGroupOfBraiding (G := G) (h.braiding hι)
  letI := H1.commGroupOfBraiding (G := G)
    (Braiding.trivial (h.symm_crossedModule_act_eq_one_of_range_le_center hι))
  { h.h1Equiv with map_mul' := h.h1Equiv_mul hι }

/-- The isomorphism `h1MulEquiv` is the bijection `h1Equiv`. -/
@[simp]
theorem h1MulEquiv_apply [ContinuousSMul G H] [ContinuousSMul G H'] [IsMulCommutative H']
    (hι : ι.range ≤ Subgroup.center E) (x : H1 G h.crossedModule) :
    letI := H1.commGroupOfBraiding (G := G) (h.braiding hι)
    letI := H1.commGroupOfBraiding (G := G)
      (Braiding.trivial (h.symm_crossedModule_act_eq_one_of_range_le_center hι))
    h.h1MulEquiv hι x = h.h1Equiv x :=
  (rfl)

end Degree1

end IsFlippableButterfly

end CrossedModule

end TauCeti
