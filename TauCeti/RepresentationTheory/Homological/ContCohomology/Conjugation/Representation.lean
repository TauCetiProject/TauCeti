/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Coinvariants
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Conjugation.AllDegrees
public import TauCeti.RepresentationTheory.Invariants

/-!
# The conjugation representation on the cohomology of a normal subgroup

Let `V` be a normal subgroup of a topological group `G` and `M` a discrete `G`-module. The
conjugations `(g)_* : Hⁿ(V, M) → Hⁿ(V, M)`
(`TauCeti.ContinuousCohomology.conjNormalMap`) make `Hⁿ(V, M)` a representation of `G` over `ℤ`, in
every degree. If `V` is locally compact, then `V` acts trivially, and the representation factors
through `G ⧸ V`. Both representations have the same invariants and the same coinvariants. This is
the action of `G ⧸ V` in the Hochschild–Serre spectral sequence, and the one for which corestriction
factors through the coinvariants.

The names follow those of `TauCeti.groupCohomology.conjNormalRepresentation` and
`TauCeti.groupHomology.conjNormalRepresentation`, the same representations for abstract groups.

## Main definitions

* `TauCeti.ContinuousCohomology.conjNormalRepresentation`: the representation of `G` on `Hⁿ(V, M)`.
* `TauCeti.ContinuousCohomology.quotientConjNormalRepresentation`: the representation of `G ⧸ V`.
* `TauCeti.ContinuousCohomology.conjNormalIntertwiningMap`: the coefficient map of an equivariant
  map `M → N`, as a map of representations.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Chapter I, §5.
-/

public section

open CategoryTheory

namespace TauCeti.ContinuousCohomology

open TauCeti.ContCohomology _root_.Representation

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (V : Subgroup G) [V.Normal]
  (M : Type u) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M] [DistribMulAction G M]

/-- **The conjugation representation** of `G` on `Hⁿ(V, M)`, for a normal subgroup `V`: the element
`g` acts by `(g)_*`. -/
noncomputable def conjNormalRepresentation (n : ℕ) :
    Representation ℤ G (continuousCohomology n (ofDiscreteModule ℤ V M)) where
  toFun g := (conjNormalMap V M g n).hom.toLinearMap
  map_one' := by
    rw [conjNormalMap_one]
    -- the identity morphism of `TopModuleCat` is the identity map, by definition
    rfl
  map_mul' g h := by
    rw [← conjNormalMap_comp]
    -- a composite in `TopModuleCat` is the composite of the maps, by definition
    rfl

/-- The element `g` acts on `Hⁿ(V, M)` by the conjugation `(g)_*`. -/
@[simp]
theorem conjNormalRepresentation_apply (n : ℕ) (g : G)
    (x : continuousCohomology n (ofDiscreteModule ℤ V M)) :
    conjNormalRepresentation V M n g x = conjNormalMap V M g n x :=
  (rfl)

/-- The differences `(g)_* x - x`, which generate the kernel of `Hⁿ(V, M) → Hⁿ(V, M)_G`. -/
theorem conjNormalMap_sub_mem_coinvariantsKer (n : ℕ) (g : G)
    (x : continuousCohomology n (ofDiscreteModule ℤ V M)) :
    conjNormalMap V M g n x - x ∈ Coinvariants.ker (conjNormalRepresentation V M n) := by
  rw [← conjNormalRepresentation_apply]
  exact Coinvariants.sub_mem_ker g x

/-- The conjugation `(g)_*` is trivial on the coinvariants. -/
@[simp]
theorem coinvariantsMk_conjNormalMap (n : ℕ) (g : G)
    (x : continuousCohomology n (ofDiscreteModule ℤ V M)) :
    Coinvariants.mk (conjNormalRepresentation V M n) (conjNormalMap V M g n x) =
      Coinvariants.mk _ x := by
  rw [← conjNormalRepresentation_apply, Coinvariants.mk_self_apply]

section Quotient

variable [LocallyCompactSpace V]

/-- The conjugation representation is trivial on `V`. -/
instance isTrivial_conjNormalRepresentation_comp_subtype (n : ℕ) :
    IsTrivial ((conjNormalRepresentation V M n).comp V.subtype) where
  out v := LinearMap.ext fun x ↦ by
    rw [MonoidHom.comp_apply, conjNormalRepresentation_apply, Subgroup.coe_subtype,
      conjNormalMap_eq_id_of_mem V M v.property]
    -- the identity morphism of `TopModuleCat` is the identity map, by definition
    rfl

/-- **The representation of `G ⧸ V` on `Hⁿ(V, M)`** by conjugation, for a locally compact normal
subgroup `V`. -/
noncomputable def quotientConjNormalRepresentation (n : ℕ) :
    Representation ℤ (G ⧸ V) (continuousCohomology n (ofDiscreteModule ℤ V M)) :=
  (conjNormalRepresentation V M n).ofQuotient V

/-- The coset of `g` acts on `Hⁿ(V, M)` as `g`. -/
@[simp]
theorem quotientConjNormalRepresentation_mk (n : ℕ) (g : G) :
    quotientConjNormalRepresentation V M n (g : G ⧸ V) = conjNormalRepresentation V M n g :=
  (rfl)

/-- The conjugation `(g)_*` is trivial on the coinvariants of `G ⧸ V`. -/
@[simp]
theorem coinvariantsMk_quotient_conjNormalMap (n : ℕ) (g : G)
    (x : continuousCohomology n (ofDiscreteModule ℤ V M)) :
    Coinvariants.mk (quotientConjNormalRepresentation V M n) (conjNormalMap V M g n x) =
      Coinvariants.mk _ x := by
  rw [← conjNormalRepresentation_apply, ← quotientConjNormalRepresentation_mk,
    Coinvariants.mk_self_apply]

/-- The representation of `G` is that of `G ⧸ V`, read through the quotient map. -/
theorem quotientConjNormalRepresentation_comp_mk' (n : ℕ) :
    (quotientConjNormalRepresentation V M n).comp (QuotientGroup.mk' V) =
      conjNormalRepresentation V M n :=
  MonoidHom.ext fun g ↦ quotientConjNormalRepresentation_mk V M n g

/-- The `G ⧸ V`-invariants of `Hⁿ(V, M)` are its `G`-invariants. -/
@[simp]
theorem invariants_quotientConjNormalRepresentation (n : ℕ) :
    (quotientConjNormalRepresentation V M n).invariants =
      (conjNormalRepresentation V M n).invariants :=
  invariants_ofQuotient _ V

/-- The differences `(g)_* x - x` generate the same subgroup of `Hⁿ(V, M)` for `G ⧸ V` as for `G`,
so the two representations have the same coinvariants. -/
@[simp]
theorem coinvariantsKer_quotientConjNormalRepresentation (n : ℕ) :
    Coinvariants.ker (quotientConjNormalRepresentation V M n) =
      Coinvariants.ker (conjNormalRepresentation V M n) := by
  rw [← quotientConjNormalRepresentation_comp_mk',
    coinvariantsKer_comp_of_surjective _ _ (QuotientGroup.mk'_surjective V)]

end Quotient

variable {M} {N : Type u} [AddCommGroup N] [TopologicalSpace N] [DiscreteTopology N]
  [DistribMulAction G N]

/-- **Coefficient maps are equivariant for conjugation**: the map `Hⁿ(V, M) → Hⁿ(V, N)` of a
`G`-equivariant map `f : M → N`, as a map of representations of `G`. -/
noncomputable def conjNormalIntertwiningMap (f : M →+[G] N) (n : ℕ) :
    (conjNormalRepresentation V M n).IntertwiningMap (conjNormalRepresentation V N n) where
  toLinearMap := ((continuousCohomologyFunctor _ _ n).map
    (ofDiscreteModuleMap (G := V) f.toAddMonoidHom.toIntLinearMap
      fun v m ↦ _root_.map_smul f (v : G) m)).hom.toLinearMap
  isIntertwining' g := LinearMap.ext fun x ↦
    ConcreteCategory.congr_hom (conjNormalMap_naturality V M N f g n) x

/-- `conjNormalIntertwiningMap` is the coefficient map of `f`. -/
@[simp]
theorem conjNormalIntertwiningMap_apply (f : M →+[G] N) (n : ℕ)
    (x : continuousCohomology n (ofDiscreteModule ℤ V M)) :
    conjNormalIntertwiningMap V f n x =
      (continuousCohomologyFunctor _ _ n).map
        (ofDiscreteModuleMap (G := V) f.toAddMonoidHom.toIntLinearMap
          fun v m ↦ _root_.map_smul f (v : G) m) x :=
  (rfl)

end TauCeti.ContinuousCohomology
