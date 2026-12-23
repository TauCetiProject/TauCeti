/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.ExplicitFunctoriality

/-!
# Selmer structures and their Selmer groups

Let `M` be a `G`-module. A **Selmer structure** on `M`, relative to a family `(H i, N i)` of
"local" groups and modules, consists of a localisation map `H¹(G, M) → H¹(H i, N i)` for each
index `i`, given as the pullback along a compatible pair `(H i → G, M → N i)`, together with a
**local condition**: a subgroup of each `H¹(H i, N i)`. Its **Selmer group** is the subgroup of
`H¹(G, M)` of classes whose every localisation satisfies the local condition,

```text
Sel_𝓕(M) = {c ∈ H¹(G, M) | ∀ i, loc_i c ∈ 𝓕_i}.
```

In the arithmetic application `G` is the absolute Galois group of a global field `K`, `M` is a
discrete `G_K`-module, the index runs over the places `v` of `K`, `H v = G_{K_v}` maps to `G_K`
through a choice of embedding of separable closures, and `N v` is the corresponding module over
`K_v`. The `m`-Selmer group and the Shafarevich–Tate group of an elliptic curve
(`TauCeti/AlgebraicGeometry/EllipticCurve/GaloisCohomology/Selmer/Basic.lean`) are the Selmer
groups of two Selmer structures of this kind. Allowing a coefficient map `M → N i`, rather than
restricting the action on `M` itself, is what lets the local module be formed over a separable
closure of the local field. Rubin also requires the local conditions at almost all places to be
the unramified classes; that is a property of a Selmer structure over a global field, not part of
the data here, and none of the statements below use it.

## Main definitions

* `TauCeti.ContCohomology.SelmerStructure`: localisation data and local conditions.
* `TauCeti.ContCohomology.SelmerStructure.localization`: the localisation map
  `H¹(G, M) → H¹(H i, N i)`.
* `TauCeti.ContCohomology.SelmerStructure.selmerGroup`: the Selmer group.
* `TauCeti.ContCohomology.SelmerStructure.compGroupHom`: the same local data on `M` as a module
  over a group `G'` through which `G` acts by a continuous homomorphism `r : G →ₜ* G'`, such as
  `G_{K,S}`.

## Main results

* `TauCeti.ContCohomology.SelmerStructure.mem_selmerGroup_iff`: a class is Selmer exactly when
  every localisation satisfies the local condition.
* `TauCeti.ContCohomology.SelmerStructure.selmerGroup_compGroupHom`: the Selmer group over `G'` is
  the preimage of the Selmer group over `G` under pullback `H¹(G', M) → H¹(G, M)`.
* `TauCeti.ContCohomology.SelmerStructure.selmerGroup_eq_comap`: local conditions on `M` pulled
  back along local maps `N i → N' i` cut out the preimage in `H¹(G, M)` of the Selmer group of
  `M'`.

## References

* K. Rubin, *Euler Systems*, Annals of Mathematics Studies 147, Princeton University Press,
  2000, I.5.
-/

public section

noncomputable section

namespace TauCeti.ContCohomology

variable (G : Type*) [Monoid G] [TopologicalSpace G]
  (M : Type*) [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [ContinuousSMul G M]
  {ι : Type*} (H : ι → Type*) [∀ i, Monoid (H i)] [∀ i, TopologicalSpace (H i)]
  (N : ι → Type*) [∀ i, AddCommGroup (N i)] [∀ i, TopologicalSpace (N i)]
  [∀ i, IsTopologicalAddGroup (N i)] [∀ i, DistribMulAction (H i) (N i)]
  [∀ i, ContinuousSMul (H i) (N i)]

/-- **A Selmer structure** on the `G`-module `M`, relative to the local groups `H i` and local
modules `N i`: for each index `i`, a compatible pair `(groupHom i, coeffHom i)` along which
`H¹(G, M)` is localised to `H¹(H i, N i)`, and a local condition subgroup of `H¹(H i, N i)`. -/
structure SelmerStructure where
  /-- The map from the `i`th local group to `G`, such as the inclusion of a decomposition
  group. -/
  groupHom : ∀ i, H i →ₜ* G
  /-- The map from `M` to the `i`th local module. -/
  coeffHom : ∀ i, M →+ N i
  continuous_coeffHom : ∀ i, Continuous (coeffHom i)
  coeffHom_smul : ∀ i (h : H i) (x : M), coeffHom i (groupHom i h • x) = h • coeffHom i x
  /-- The local condition at `i`, a subgroup of `H¹(H i, N i)`. -/
  localCondition : ∀ i, AddSubgroup (H1 (H i) (N i))

namespace SelmerStructure

variable {G M H N}

omit [IsTopologicalAddGroup M] [ContinuousSMul G M] in
/-- Selmer structures with the same local groups, coefficient maps and local conditions are
equal. -/
@[ext]
theorem ext {𝓕 𝓖 : SelmerStructure G M H N} (h₁ : 𝓕.groupHom = 𝓖.groupHom)
    (h₂ : 𝓕.coeffHom = 𝓖.coeffHom) (h₃ : 𝓕.localCondition = 𝓖.localCondition) : 𝓕 = 𝓖 := by
  cases 𝓕; cases 𝓖; cases h₁; cases h₂; cases h₃; rfl

variable (𝓕 : SelmerStructure G M H N)

/-- **The localisation map** `H¹(G, M) → H¹(H i, N i)` of a Selmer structure: pullback along the
compatible pair `(groupHom i, coeffHom i)`. -/
def localization (i : ι) : H1 G M →+ H1 (H i) (N i) :=
  explicitMap1 _ _ _ _ (𝓕.groupHom i) (𝓕.coeffHom i) (𝓕.continuous_coeffHom i) (𝓕.coeffHom_smul i)

/-- `𝓕.localization i` is the pullback along `(𝓕.groupHom i, 𝓕.coeffHom i)`. -/
theorem localization_eq_explicitMap1 (i : ι) :
    𝓕.localization i = explicitMap1 _ _ _ _ (𝓕.groupHom i) (𝓕.coeffHom i)
      (𝓕.continuous_coeffHom i) (𝓕.coeffHom_smul i) :=
  (rfl)

/-- **The Selmer group** of a Selmer structure: the classes in `H¹(G, M)` whose localisation at
every index lies in the local condition. -/
def selmerGroup : AddSubgroup (H1 G M) :=
  ⨅ i, (𝓕.localCondition i).comap (𝓕.localization i)

/-- A class is Selmer exactly when its localisation at every index satisfies the local
condition. -/
@[simp]
theorem mem_selmerGroup_iff {c : H1 G M} :
    c ∈ 𝓕.selmerGroup ↔ ∀ i, 𝓕.localization i c ∈ 𝓕.localCondition i := by
  simp only [selmerGroup, AddSubgroup.mem_iInf, AddSubgroup.mem_comap]

/-- Every localisation of a Selmer class satisfies the corresponding local condition. -/
theorem localization_mem (c : 𝓕.selmerGroup) (i : ι) :
    𝓕.localization i c ∈ 𝓕.localCondition i :=
  (mem_selmerGroup_iff 𝓕).mp c.property i

/-! ### Passing to a group through which the global group acts -/

section CompGroupHom

variable {G' : Type*} [Monoid G'] [TopologicalSpace G'] [DistribMulAction G' M]
  [ContinuousSMul G' M] (r : G →ₜ* G') (hsmul : ∀ (g : G) (m : M), r g • m = g • m)

/-- **A Selmer structure through a homomorphism of the global group.** If `G` acts on `M` through
an arbitrary continuous homomorphism `r : G →ₜ* G'` (not necessarily surjective), composing the
local group homomorphisms of `𝓕` with `r` gives a Selmer structure on `M` as a `G'`-module, with
the same local modules, coefficient maps and local conditions. For example, for the restriction
`G_K → G_{K,S}` from the absolute Galois group of a number field to the Galois group of its
maximal extension unramified outside `S`, this is the Selmer structure on `H¹(G_{K,S}, M)` with
the local conditions of `𝓕`. -/
def compGroupHom : SelmerStructure G' M H N where
  groupHom i := r.comp (𝓕.groupHom i)
  coeffHom := 𝓕.coeffHom
  continuous_coeffHom := 𝓕.continuous_coeffHom
  coeffHom_smul i h x := by
    rw [ContinuousMonoidHom.comp_toFun, hsmul, 𝓕.coeffHom_smul]
  localCondition := 𝓕.localCondition

omit [IsTopologicalAddGroup M] [ContinuousSMul G M] [ContinuousSMul G' M] in
/-- The local group homomorphisms of `𝓕.compGroupHom r hsmul` are those of `𝓕` followed by `r`. -/
@[simp]
theorem compGroupHom_groupHom (i : ι) :
    (𝓕.compGroupHom r hsmul).groupHom i = r.comp (𝓕.groupHom i) :=
  (rfl)

omit [IsTopologicalAddGroup M] [ContinuousSMul G M] [ContinuousSMul G' M] in
/-- `𝓕.compGroupHom r hsmul` has the coefficient maps of `𝓕`. -/
@[simp]
theorem compGroupHom_coeffHom : (𝓕.compGroupHom r hsmul).coeffHom = 𝓕.coeffHom :=
  (rfl)

omit [IsTopologicalAddGroup M] [ContinuousSMul G M] [ContinuousSMul G' M] in
/-- `𝓕.compGroupHom r hsmul` has the local conditions of `𝓕`. -/
@[simp]
theorem compGroupHom_localCondition :
    (𝓕.compGroupHom r hsmul).localCondition = 𝓕.localCondition :=
  (rfl)

/-- The localisation maps of `𝓕.compGroupHom r hsmul` are those of `𝓕` after pulling back along
`r` from `H¹(G', M)` to `H¹(G, M)`. -/
theorem localization_compGroupHom (i : ι) :
    (𝓕.compGroupHom r hsmul).localization i =
      (𝓕.localization i).comp
        (explicitMap1 G' M G M r (AddMonoidHom.id M) continuous_id hsmul) := by
  rw [localization_eq_explicitMap1, localization_eq_explicitMap1,
    ← explicitMap1_comp G' M G M r (AddMonoidHom.id M) continuous_id hsmul (H i) (N i)
      (𝓕.groupHom i) (𝓕.coeffHom i) (𝓕.continuous_coeffHom i) (𝓕.coeffHom_smul i)]
  exact explicitMap1_congr_of_eq _ _ _ _ _ _ _ _ rfl (AddMonoidHom.comp_id _).symm

/-- **The Selmer group through `r`** is the preimage of the Selmer group of `𝓕` under the
pullback `H¹(G', M) → H¹(G, M)` along `r`. -/
theorem selmerGroup_compGroupHom :
    (𝓕.compGroupHom r hsmul).selmerGroup =
      𝓕.selmerGroup.comap (explicitMap1 G' M G M r (AddMonoidHom.id M) continuous_id hsmul) := by
  ext c
  simp [localization_compGroupHom]

end CompGroupHom

/-! ### Changing the coefficients -/

section Comap

variable {M' : Type*} [AddCommGroup M'] [TopologicalSpace M'] [IsTopologicalAddGroup M']
  [DistribMulAction G M'] [ContinuousSMul G M']
  {N' : ι → Type*} [∀ i, AddCommGroup (N' i)] [∀ i, TopologicalSpace (N' i)]
  [∀ i, IsTopologicalAddGroup (N' i)] [∀ i, DistribMulAction (H i) (N' i)]
  [∀ i, ContinuousSMul (H i) (N' i)]
  {𝓕 : SelmerStructure G M H N} {𝓖 : SelmerStructure G M' H N'}
  {f : M →+[G] M'} {f' : ∀ i, N i →+[H i] N' i}

/-- **Localisation commutes with a change of coefficients** that is compatible with the
coefficient maps of the two Selmer structures. -/
theorem localization_explicitCoeff1 (hf : Continuous f) (hf' : ∀ i, Continuous (f' i))
    (hgroup : 𝓕.groupHom = 𝓖.groupHom)
    (hcoeff : ∀ i m, 𝓖.coeffHom i (f m) = f' i (𝓕.coeffHom i m)) (i : ι) (c : H1 G M) :
    𝓖.localization i (explicitCoeff1 G M f hf c) =
      explicitCoeff1 (H i) (N i) (f' i) (hf' i) (𝓕.localization i c) := by
  rw [explicitCoeff1_eq_explicitMap1, explicitCoeff1_eq_explicitMap1, localization_eq_explicitMap1,
    localization_eq_explicitMap1]
  exact explicitMap1_explicitMap1_of_comp_eq (hφ := by ext; simp [hgroup])
    (hqf := by ext; simp [hcoeff]) ..

/-- **Pulled-back local conditions cut out the preimage of the Selmer group.** If each local
condition of `𝓕` is the preimage of that of `𝓖` under the local change of coefficients, then a
class of `H¹(G, M)` is Selmer for `𝓕` exactly when its image in `H¹(G, M')` is Selmer for `𝓖`. -/
theorem selmerGroup_eq_comap (hf : Continuous f) (hf' : ∀ i, Continuous (f' i))
    (hgroup : 𝓕.groupHom = 𝓖.groupHom)
    (hcoeff : ∀ i m, 𝓖.coeffHom i (f m) = f' i (𝓕.coeffHom i m))
    (hcond : ∀ i, 𝓕.localCondition i =
      (𝓖.localCondition i).comap (explicitCoeff1 (H i) (N i) (f' i) (hf' i))) :
    𝓕.selmerGroup = 𝓖.selmerGroup.comap (explicitCoeff1 G M f hf) := by
  ext c
  simp only [mem_selmerGroup_iff, AddSubgroup.mem_comap, hcond,
    localization_explicitCoeff1 hf hf' hgroup hcoeff]

end Comap

end SelmerStructure

end TauCeti.ContCohomology
