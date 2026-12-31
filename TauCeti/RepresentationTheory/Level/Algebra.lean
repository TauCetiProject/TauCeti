/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import TauCeti.Algebra.MonoidAlgebra.LeftCoset
public import TauCeti.RepresentationTheory.WeightSpace
import Mathlib.Algebra.Module.Shrink
import TauCeti.LinearAlgebra.End.Restrict
import TauCeti.RepresentationTheory.AsAlgebraHom
import TauCeti.RepresentationTheory.OfMulAction.Coset.Lift
import TauCeti.RepresentationTheory.Subrepresentation

/-!
# The level algebra of a representation

For a representation `ρ` of a monoid `G` on a module `V` over a commutative semiring `k` and a
submonoid `K` of `G`, the elements of the monoid algebra `k[G]` whose action `ρ.asAlgebraHom a`
preserves the `K`-fixed vectors `Representation.weightSpace (ρ.comp K.subtype) 1` form a
`k`-subalgebra `ρ.levelAlgebra K` of `k[G]`. Restricting the monoid-algebra action gives an
algebra homomorphism `ρ.levelAlgebraAction K` from `ρ.levelAlgebra K` to the endomorphism algebra
of the `K`-fixed vectors. When `G` is a group, `K` is a subgroup, `k` is a commutative ring, and
`V` is an additive commutative group, the `K`-fixed vectors agree with
`Representation.invariants (ρ.comp K.subtype)` (`Representation.weightSpace_one`).

The **universal level algebra** `K.universalLevelAlgebra k` is the intersection of
`ρ.levelAlgebra K` over all representations `ρ` of `G` over `k` on modules in `Type (max u v)`,
where `k : Type u` and `G : Type v`. Because any `K`-fixed vector generates a cyclic
`k[G]`-subrepresentation that is a quotient of `k[G]` and hence `Small.{max u v}`, every element
of `K.universalLevelAlgebra k` preserves the `K`-fixed vectors in every representation of `G` over
`k` in any universe (`Submonoid.universalLevelAlgebra_le`).

For a subgroup `K` of a group `G`, the universal property of the permutation representation on
left cosets `Representation.ofMulAction k G (G ⧸ K)` (`Representation.cosetLift`) shows that
`K.toSubmonoid.universalLevelAlgebra k` equals the level algebra of that single representation,
and an element `a ∈ k[G]` lies in it if and only if `a` maps the basis vector
`MonoidAlgebra.single ((1 : G) : G ⧸ K) 1` into the `K`-fixed vectors of `k[G ⧸ K]`.

## Main definitions

* `Representation.levelAlgebra ρ K`: the subalgebra of `MonoidAlgebra k G` preserving the
  `K`-fixed vectors of `ρ`.
* `Representation.levelAlgebraAction ρ K`: the restricted algebra homomorphism from
  `ρ.levelAlgebra K` to `Module.End k (Representation.weightSpace (ρ.comp K.subtype) 1)`.
* `Submonoid.universalLevelAlgebra K k`: the intersection of `ρ.levelAlgebra K` over all
  representations of `G` over `k`.

## Main results

* `Representation.mem_levelAlgebra`: membership characterization of `ρ.levelAlgebra K`.
* `Representation.mem_levelAlgebra_toSubmonoid_iff`: membership characterization of
  `ρ.levelAlgebra K.toSubmonoid` in terms of `K.subtype`.
* `Representation.coe_levelAlgebraAction_apply`: `ρ.levelAlgebraAction K` agrees with
  `ρ.asAlgebraHom` on `K`-fixed vectors.
* `Representation.Equiv.levelAlgebra_eq`: equivalent representations have the same level algebra.
* `Representation.comap_mapDomainAlgHom_levelAlgebra`: pullback of a level algebra along
  `MonoidAlgebra.mapDomainAlgHom`.
* `Submonoid.mem_universalLevelAlgebra`, `Submonoid.universalLevelAlgebra_le`: membership
  characterization and universe-polymorphic inclusion of `K.universalLevelAlgebra k`.
* `Submonoid.map_mapDomainAlgHom_universalLevelAlgebra_le`,
  `Submonoid.mapDomain_mem_universalLevelAlgebra`: pushforward of universal level algebras along
  a monoid homomorphism.
* `Subgroup.mem_universalLevelAlgebra_toSubmonoid_iff`,
  `Subgroup.universalLevelAlgebra_toSubmonoid_eq_levelAlgebra_ofMulAction`: characterization of
  the universal level algebra of a subgroup via `Representation.ofMulAction k G (G ⧸ K)`.
* `Subgroup.mem_universalLevelAlgebra_toSubmonoid_iff_mapDomain`: `a` lies in the universal level
  algebra of a subgroup `K` if and only if its coset function on `G ⧸ K` is left `K`-invariant.
* `Subgroup.mapDomain_mem_universalLevelAlgebra_of_forall_conj_mem`: an element supported on
  elements `g` with `g⁻¹ K g ⊆ K` (for instance on the normalizer of `K`) lies in the universal
  level algebra of a subgroup `K`.
* `MonoidAlgebra.mapDomain_coeff_mul_apply_of_mem_universalLevelAlgebra`: for `b` in the universal
  level algebra of `K`, the coset function of `a * b` is the convolution `m ∗ (b ⋆ 1_K)` of the
  coset function `m` of `a` with that of `b`, so it depends on `a` only through `m`.
* `Subgroup.mem_universalLevelAlgebra_toSubmonoid_iff_mul_mem_cosetFunctionKer`: over a ring, the
  universal level algebra of `K` is the idealiser `{a | 𝔍_K a ⊆ 𝔍_K}` of the left ideal `𝔍_K` of
  elements with vanishing coset function (`Subgroup.mul_mem_cosetFunctionKer` gives `⊆` over a
  semiring).

## References

* Adapted from `grh/src/Lib/Adelic/TraceFormula/LevelAlgebra.lean` in
  `lsernau/grh-lean` (https://github.com/lsernau/grh-lean, commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic PBC):
  `New.levelAlgebra`, `New.mem_levelAlgebra`, `New.levelAction` (here
  `Representation.levelAlgebraAction`), `New.universalLevelAlgebra`,
  `New.mem_universalLevelAlgebra`, and `New.universalLevelAlgebra_le`, generalized to monoids over
  commutative semirings and arbitrary representation universes (`New.asAlgebraHom_mapDomain` from
  the same file is placed in `TauCeti/RepresentationTheory/AsAlgebraHom.lean` as
  `Representation.asAlgebraHom_mapDomain`).
-/

public section

universe u v w

namespace Representation

section LevelAlgebra

variable {k G V : Type*} [CommSemiring k] [Monoid G] [AddCommMonoid V] [Module k V]

/-- The **level algebra** of a representation `ρ` at a submonoid `K`: the subalgebra of
`MonoidAlgebra k G` consisting of the elements whose action preserves the `K`-fixed vectors of
`ρ`. -/
noncomputable def levelAlgebra (ρ : Representation k G V) (K : Submonoid G) :
    Subalgebra k (MonoidAlgebra k G) where
  carrier := {a | ∀ v ∈ weightSpace (ρ.comp K.subtype) 1,
    ρ.asAlgebraHom a v ∈ weightSpace (ρ.comp K.subtype) 1}
  mul_mem' {a b} ha hb v hv := by
    rw [map_mul, mul_apply_eq_comp]
    exact ha _ (hb v hv)
  add_mem' {a b} ha hb v hv := by
    rw [map_add, LinearMap.add_apply]
    exact Submodule.add_mem _ (ha v hv) (hb v hv)
  algebraMap_mem' c v hv := by
    rw [AlgHom.commutes, Module.algebraMap_end_apply]
    exact Submodule.smul_mem _ c hv

/-- An element of `MonoidAlgebra k G` lies in `ρ.levelAlgebra K` if and only if its action
preserves the `K`-fixed vectors of `ρ`. -/
@[simp]
theorem mem_levelAlgebra {ρ : Representation k G V} {K : Submonoid G} {a : MonoidAlgebra k G} :
    a ∈ ρ.levelAlgebra K ↔
      ∀ v ∈ weightSpace (ρ.comp K.subtype) 1,
        ρ.asAlgebraHom a v ∈ weightSpace (ρ.comp K.subtype) 1 :=
  Iff.rfl

/-- At the trivial submonoid `⊥`, every vector is fixed, so the level algebra is the whole monoid
algebra. -/
@[simp]
theorem levelAlgebra_bot (ρ : Representation k G V) : ρ.levelAlgebra ⊥ = ⊤ := by
  ext a
  simp only [mem_levelAlgebra, Algebra.mem_top, iff_true]
  intro v _
  refine mem_weightSpace.2 fun g ↦ ?_
  have hg : (g : G) = 1 := Submonoid.mem_bot.1 g.property
  simp [hg]

/-- Every monomial supported on `K` lies in `ρ.levelAlgebra K`. -/
theorem single_mem_levelAlgebra_of_mem (ρ : Representation k G V) {K : Submonoid G} {g : G}
    (hg : g ∈ K) (c : k) : MonoidAlgebra.single g c ∈ ρ.levelAlgebra K := by
  refine mem_levelAlgebra.2 fun v hv ↦ ?_
  rw [asAlgebraHom_single, LinearMap.smul_apply, mem_weightSpace_comp_subtype_one_iff.1 hv g hg]
  exact Submodule.smul_mem _ c hv

/-- An element of `MonoidAlgebra k G` whose action commutes with every element of `K` preserves
the `K`-fixed vectors of `ρ`. -/
theorem mem_levelAlgebra_of_forall_commute {ρ : Representation k G V} {K : Submonoid G}
    {a : MonoidAlgebra k G} (h : ∀ g ∈ K, Commute (ρ g) (ρ.asAlgebraHom a)) :
    a ∈ ρ.levelAlgebra K :=
  mem_levelAlgebra.2 fun _ hv ↦ map_mem_weightSpace_of_commute hv fun g ↦ h g g.property

private theorem Equiv.levelAlgebra_le {W : Type*} [AddCommMonoid W] [Module k W]
    {ρ : Representation k G V} {σ : Representation k G W} (e : ρ.Equiv σ) (K : Submonoid G) :
    ρ.levelAlgebra K ≤ σ.levelAlgebra K := by
  intro a ha w hw
  obtain ⟨v, rfl⟩ := EquivLike.surjective e w
  rw [← Equiv.res_apply e K.subtype, (e.res K.subtype).apply_mem_weightSpace_iff] at hw
  rw [← e.apply_asAlgebraHom, ← Equiv.res_apply e K.subtype,
    (e.res K.subtype).apply_mem_weightSpace_iff]
  exact ha v hw

/-- Equivalent representations have the same level algebra at every submonoid. -/
theorem Equiv.levelAlgebra_eq {W : Type*} [AddCommMonoid W] [Module k W]
    {ρ : Representation k G V} {σ : Representation k G W} (e : ρ.Equiv σ) (K : Submonoid G) :
    ρ.levelAlgebra K = σ.levelAlgebra K :=
  le_antisymm (e.levelAlgebra_le K) (e.symm.levelAlgebra_le K)

/-- Pulling back the level algebra of `ρ` at `K.map f` along `MonoidAlgebra.mapDomainAlgHom` gives
the level algebra of the restricted representation `ρ.comp f` at `K`. -/
theorem comap_mapDomainAlgHom_levelAlgebra {H : Type*} [Monoid H] (ρ : Representation k G V)
    (f : H →* G) (K : Submonoid H) :
    (ρ.levelAlgebra (K.map f)).comap (MonoidAlgebra.mapDomainAlgHom k k f) =
      levelAlgebra (ρ.comp f) K := by
  ext a
  simp only [Subalgebra.mem_comap, MonoidAlgebra.mapDomainAlgHom_apply, mem_levelAlgebra,
    asAlgebraHom_mapDomain, weightSpace_comp_map_subtype_one]

/-- The action of `ρ.levelAlgebra K` on the `K`-fixed vectors of `ρ`. -/
noncomputable def levelAlgebraAction (ρ : Representation k G V) (K : Submonoid G) :
    ρ.levelAlgebra K →ₐ[k] Module.End k (weightSpace (ρ.comp K.subtype) 1) :=
  (ρ.asAlgebraHom.comp (ρ.levelAlgebra K).val).restrictEnd _ fun a _ hv ↦
    mem_levelAlgebra.1 a.property _ hv

/-- Evaluating `ρ.levelAlgebraAction K` at an element of the level algebra and a `K`-fixed vector
recovers the ambient monoid-algebra action. -/
@[simp]
theorem coe_levelAlgebraAction_apply (ρ : Representation k G V) (K : Submonoid G)
    (a : ρ.levelAlgebra K) (v : weightSpace (ρ.comp K.subtype) 1) :
    (ρ.levelAlgebraAction K a v : V) = ρ.asAlgebraHom a v :=
  AlgHom.coe_restrictEnd_apply _ _ _ a v

end LevelAlgebra

section Subgroup

variable {k G V : Type*} [CommSemiring k] [Group G] [AddCommMonoid V] [Module k V]

/-- An element of `MonoidAlgebra k G` lies in `ρ.levelAlgebra K.toSubmonoid` for a subgroup `K`
if and only if its action preserves the `K`-fixed vectors of `ρ`. -/
theorem mem_levelAlgebra_toSubmonoid_iff {ρ : Representation k G V} {K : Subgroup G}
    {a : MonoidAlgebra k G} :
    a ∈ ρ.levelAlgebra K.toSubmonoid ↔
      ∀ v ∈ weightSpace (ρ.comp K.subtype) 1,
        ρ.asAlgebraHom a v ∈ weightSpace (ρ.comp K.subtype) 1 := by
  simp only [mem_levelAlgebra, weightSpace_comp_toSubmonoid_subtype_one]

end Subgroup

end Representation

namespace Submonoid

section UniversalLevelAlgebra

/-- The **universal level algebra** of a submonoid `K` over a commutative semiring `k`: the
subalgebra of `MonoidAlgebra k G` consisting of the elements that preserve the `K`-fixed vectors
in every representation of `G` over `k` in `Type (max u v)`. By `universalLevelAlgebra_le`,
these elements preserve the `K`-fixed vectors in every representation of `G` over `k` in any
universe. -/
noncomputable def universalLevelAlgebra {G : Type v} [Monoid G] (K : Submonoid G)
    (k : Type u) [CommSemiring k] : Subalgebra k (MonoidAlgebra k G) :=
  ⨅ (V : Type (max u v)) (_ : AddCommMonoid V) (_ : Module k V) (ρ : Representation k G V),
    ρ.levelAlgebra K

/-- An element of `MonoidAlgebra k G` lies in `K.universalLevelAlgebra k` if and only if it lies
in `ρ.levelAlgebra K` for every representation `ρ` of `G` over `k` in `Type (max u v)`. -/
@[simp]
theorem mem_universalLevelAlgebra {k : Type u} {G : Type v} [CommSemiring k] [Monoid G]
    {K : Submonoid G} {a : MonoidAlgebra k G} :
    a ∈ K.universalLevelAlgebra k ↔
      ∀ (V : Type (max u v)) [AddCommMonoid V] [Module k V] (ρ : Representation k G V),
        a ∈ ρ.levelAlgebra K := by
  simp only [universalLevelAlgebra, Algebra.mem_iInf]

/-- For every representation `ρ` of `G` over `k` in any universe, the universal level algebra
`K.universalLevelAlgebra k` is contained in `ρ.levelAlgebra K`. -/
theorem universalLevelAlgebra_le {k : Type u} {G : Type v} {V : Type w}
    [CommSemiring k] [Monoid G] [AddCommMonoid V] [Module k V]
    (K : Submonoid G) (ρ : Representation k G V) :
    K.universalLevelAlgebra k ≤ ρ.levelAlgebra K := by
  intro a ha
  refine Representation.mem_levelAlgebra.2 fun v hv ↦ ?_
  -- Pass to the cyclic `k[G]`-subrepresentation generated by `v`, which is `Small.{max u v}`.
  let S := Representation.cyclicSubrepresentation ρ v
  have hvS : v ∈ S.toSubmodule :=
    Subrepresentation.mem_toSubmodule.2 (Representation.mem_cyclicSubrepresentation_self v)
  have : Small.{max u v} S.toSubmodule := by
    rw [Representation.toSubmodule_cyclicSubrepresentation, ← Finsupp.range_linearCombination]
    exact small_range _
  let e : Shrink.{max u v} S.toSubmodule ≃ₗ[k] S.toSubmodule := Shrink.linearEquiv k S.toSubmodule
  let ρ' : Representation k G (Shrink.{max u v} S.toSubmodule) :=
    (e.symm.conjAlgEquiv k).toMonoidHom.comp S.toRepresentation
  have heq : ρ'.Equiv S.toRepresentation :=
    Representation.Equiv.mk e fun g ↦ by ext x; simp [ρ']
  have haS : a ∈ S.toRepresentation.levelAlgebra K := by
    rw [← heq.levelAlgebra_eq K]
    exact mem_universalLevelAlgebra.1 ha _ ρ'
  have hv' : (⟨v, hvS⟩ : S.toSubmodule) ∈ Representation.weightSpace
      (S.toRepresentation.comp K.subtype) 1 :=
    Subrepresentation.mem_weightSpace_toRepresentation_iff.2 hv
  have hact := Subrepresentation.mem_weightSpace_toRepresentation_iff.1
    (Representation.mem_levelAlgebra.1 haS _ hv')
  simpa only [Subrepresentation.coe_toRepresentation_asAlgebraHom_apply] using hact

/-- At the trivial submonoid `⊥`, the universal level algebra is the whole monoid algebra. -/
@[simp]
theorem universalLevelAlgebra_bot (k : Type u) [CommSemiring k] {G : Type v} [Monoid G] :
    (⊥ : Submonoid G).universalLevelAlgebra k = ⊤ := by
  ext a
  simp

/-- Every monomial supported on `K` lies in `K.universalLevelAlgebra k`. -/
theorem single_mem_universalLevelAlgebra_of_mem {k : Type u} {G : Type v} [CommSemiring k]
    [Monoid G] {K : Submonoid G} {g : G} (hg : g ∈ K) (c : k) :
    MonoidAlgebra.single g c ∈ K.universalLevelAlgebra k :=
  mem_universalLevelAlgebra.2 fun _ _ _ ρ ↦ ρ.single_mem_levelAlgebra_of_mem hg c

/-- An element of `MonoidAlgebra k G` that commutes with `MonoidAlgebra.single g 1` for every
`g ∈ K` lies in `K.universalLevelAlgebra k`. -/
theorem mem_universalLevelAlgebra_of_forall_commute {k : Type u} {G : Type v} [CommSemiring k]
    [Monoid G] {K : Submonoid G} {a : MonoidAlgebra k G}
    (h : ∀ g ∈ K, Commute (MonoidAlgebra.single g (1 : k)) a) :
    a ∈ K.universalLevelAlgebra k :=
  mem_universalLevelAlgebra.2 fun _ _ _ ρ ↦
    Representation.mem_levelAlgebra_of_forall_commute fun g hg ↦ by
      simpa only [Representation.asAlgebraHom_single_one] using (h g hg).map ρ.asAlgebraHom

/-- Pushing `K.universalLevelAlgebra k` forward along `f : H →* G` lands in
`(K.map f).universalLevelAlgebra k`. -/
theorem map_mapDomainAlgHom_universalLevelAlgebra_le {k : Type u} {H : Type v} {G : Type w}
    [CommSemiring k] [Monoid H] [Monoid G] (K : Submonoid H) (f : H →* G) :
    (K.universalLevelAlgebra k).map (MonoidAlgebra.mapDomainAlgHom k k f) ≤
      (K.map f).universalLevelAlgebra k := by
  rw [Subalgebra.map_le]
  intro a ha
  refine (Subalgebra.mem_comap ..).2 (mem_universalLevelAlgebra.2 fun V _ _ ρ ↦ ?_)
  have hmem : a ∈ Representation.levelAlgebra (ρ.comp f) K :=
    K.universalLevelAlgebra_le (ρ.comp f) ha
  rw [← ρ.comap_mapDomainAlgHom_levelAlgebra f K] at hmem
  exact hmem

/-- Pushing an element of `K.universalLevelAlgebra k` forward along `f : H →* G` yields an
element of `(K.map f).universalLevelAlgebra k`. -/
theorem mapDomain_mem_universalLevelAlgebra {k : Type u} {H : Type v} {G : Type w}
    [CommSemiring k] [Monoid H] [Monoid G] {K : Submonoid H} {a : MonoidAlgebra k H}
    (ha : a ∈ K.universalLevelAlgebra k) (f : H →* G) :
    MonoidAlgebra.mapDomain f a ∈ (K.map f).universalLevelAlgebra k :=
  K.map_mapDomainAlgHom_universalLevelAlgebra_le f ⟨a, ha, rfl⟩

end UniversalLevelAlgebra

end Submonoid

namespace Subgroup

section UniversalLevelAlgebra

/-- An element `a ∈ MonoidAlgebra k G` lies in the universal level algebra of a subgroup `K` of a
group `G` if and only if its action on `Representation.ofMulAction k G (G ⧸ K)` sends the coset
basis vector `MonoidAlgebra.single ((1 : G) : G ⧸ K) 1` into the `K`-fixed vectors. -/
theorem mem_universalLevelAlgebra_toSubmonoid_iff {k : Type u} {G : Type v} [CommSemiring k]
    [Group G] {K : Subgroup G} {a : MonoidAlgebra k G} :
    a ∈ K.toSubmonoid.universalLevelAlgebra k ↔
      (Representation.ofMulAction k G (G ⧸ K)).asAlgebraHom a
        (MonoidAlgebra.single ((1 : G) : G ⧸ K) 1) ∈
          Representation.weightSpace
            ((Representation.ofMulAction k G (G ⧸ K)).comp K.subtype) 1 := by
  let ρ₀ := Representation.ofMulAction k G (G ⧸ K)
  let e₁ : MonoidAlgebra k (G ⧸ K) := MonoidAlgebra.single ((1 : G) : G ⧸ K) 1
  refine ⟨fun ha ↦ ?_, fun ha ↦ Submonoid.mem_universalLevelAlgebra.2 fun V _ _ ρ ↦ ?_⟩
  · exact (Representation.mem_levelAlgebra_toSubmonoid_iff.1
      (K.toSubmonoid.universalLevelAlgebra_le ρ₀ ha)) e₁
      (Representation.single_one_mem_weightSpace_ofMulAction k K)
  · refine Representation.mem_levelAlgebra_toSubmonoid_iff.2 fun v hv ↦ ?_
    have hK : K ≤ ρ.stabilizer v := fun u hu ↦
      Representation.mem_stabilizer.2
        (Representation.mem_weightSpace_comp_subgroup_subtype_one_iff.1 hv u hu)
    let φ := ρ.cosetLift K v hK
    have hφ : φ (ρ₀.asAlgebraHom a e₁) = ρ.asAlgebraHom a v := by
      rw [φ.apply_asAlgebraHom]
      simp only [φ, e₁, Representation.cosetLift_single, map_one, one_apply_eq_self, one_smul]
    refine Representation.mem_weightSpace_comp_subgroup_subtype_one_iff.2 fun u hu ↦ ?_
    rw [← hφ, ← φ.isIntertwining]
    exact congrArg φ
      (Representation.mem_weightSpace_comp_subgroup_subtype_one_iff.1 ha u hu)

/-- **Pushforward into the universal level algebra.** If `s : α → G` takes every point `x` of the
support of `a` to an element with `(s x)⁻¹ K (s x) ⊆ K`, for instance to an element of the
normalizer of `K`, then the pushforward of `a` along `s` preserves the `K`-fixed vectors of every
representation of `G`. The map `s` need not be multiplicative. -/
theorem mapDomain_mem_universalLevelAlgebra_of_forall_conj_mem {k : Type u} {G : Type v}
    {α : Type*} [CommSemiring k] [Group G] {K : Subgroup G} {s : α → G} {a : MonoidAlgebra k α}
    (hs : ∀ x ∈ a.coeff.support, ∀ g ∈ K, (s x)⁻¹ * g * s x ∈ K) :
    MonoidAlgebra.mapDomain s a ∈ K.toSubmonoid.universalLevelAlgebra k := by
  refine Submonoid.mem_universalLevelAlgebra.2 fun V _ _ ρ ↦
    Representation.mem_levelAlgebra_toSubmonoid_iff.2 fun v hv ↦ ?_
  rw [Representation.asAlgebraHom_apply, MonoidAlgebra.coeff_mapDomain,
    Finsupp.sum_mapDomain_index (by simp) (by simp [add_smul])]
  refine Submodule.sum_mem _ fun x hx ↦ Submodule.smul_mem _ _ ?_
  refine Representation.mem_weightSpace_comp_subgroup_subtype_one_iff.2 fun g hg ↦ ?_
  have hfix := Representation.mem_weightSpace_comp_subgroup_subtype_one_iff.1 hv _ (hs x hx g hg)
  rw [← mul_apply_eq_comp, ← map_mul, show g * s x = s x * ((s x)⁻¹ * g * s x) by group, map_mul,
    mul_apply_eq_comp, hfix]

/-- **Preserving fixed vectors, through the coset function.** An element `a ∈ MonoidAlgebra k G`
maps the `K`-fixed vectors to `K`-fixed vectors in every representation of `G` over `k` if and only
if its coset function `∑_g a(g) 1_{gK}` on `G ⧸ K` is left `K`-invariant. -/
theorem mem_universalLevelAlgebra_toSubmonoid_iff_mapDomain {k : Type u} {G : Type v}
    [CommSemiring k] [Group G] {K : Subgroup G} {a : MonoidAlgebra k G} :
    a ∈ K.toSubmonoid.universalLevelAlgebra k ↔ ∀ x ∈ K, ∀ g : G,
      Finsupp.mapDomain (QuotientGroup.mk : G → G ⧸ K) a.coeff ((x * g : G) : G ⧸ K) =
        Finsupp.mapDomain (QuotientGroup.mk : G → G ⧸ K) a.coeff (g : G ⧸ K) := by
  rw [mem_universalLevelAlgebra_toSubmonoid_iff,
    Representation.mem_weightSpace_comp_subgroup_subtype_one_iff]
  simp only [MonoidAlgebra.ext_iff, Finsupp.ext_iff, Representation.coeff_ofMulAction,
    MonoidAlgebra.coeff_asAlgebraHom_ofMulAction_single_one]
  refine ⟨fun h x hx g ↦ ?_, fun h x hx q ↦ ?_⟩
  · simpa [MulAction.Quotient.smul_mk] using h x⁻¹ (K.inv_mem hx) g
  · induction q using QuotientGroup.induction_on with
    | H g => simpa [MulAction.Quotient.smul_mk] using h x⁻¹ (K.inv_mem hx) g

/-- **The product formula for coset functions.** If `b` lies in the universal level algebra of a
subgroup `K`, the coset function of `a * b` depends only on the coset function `m` of `a`: its
value at `x K` is `∑_{z K} m(z K) (b ⋆ 1_K)(z⁻¹ x K)`, a sum over the cosets in the support of `m`
with any representatives `z`. This is the right action `m ↦ m ∗ (b ⋆ 1_K)` of the left
`K`-invariant function `b ⋆ 1_K` on coset functions. -/
theorem _root_.MonoidAlgebra.mapDomain_coeff_mul_apply_of_mem_universalLevelAlgebra
    {k : Type u} {G : Type v} [CommSemiring k] [Group G] {K : Subgroup G}
    (a : MonoidAlgebra k G) {b : MonoidAlgebra k G}
    (hb : b ∈ K.toSubmonoid.universalLevelAlgebra k) (x : G) :
    Finsupp.mapDomain (QuotientGroup.mk : G → G ⧸ K) (a * b).coeff (x : G ⧸ K) =
      (Finsupp.mapDomain (QuotientGroup.mk : G → G ⧸ K) a.coeff).sum fun q c ↦
        c * Finsupp.mapDomain QuotientGroup.mk b.coeff (((q.out : G)⁻¹ * x : G) : G ⧸ K) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a₁ a₂ h₁ h₂ =>
    rw [add_mul, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_add, Finsupp.mapDomain_add,
      Finsupp.mapDomain_add, _root_.add_apply, h₁, h₂,
      Finsupp.sum_add_index' (fun _ ↦ zero_mul _) fun _ _ _ ↦ add_mul _ _ _]
  | single g c =>
    -- the representative of `g K` is `g u` with `u ∈ K`, and `b ⋆ 1_K` is left `K`-invariant
    obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul K g
    rw [MonoidAlgebra.mapDomain_coeff_single_mul_apply, MonoidAlgebra.coeff_single,
      Finsupp.mapDomain_single, Finsupp.sum_single_index (zero_mul _), hu, mul_inv_rev,
      mul_assoc, mem_universalLevelAlgebra_toSubmonoid_iff_mapDomain.mp hb _ (K.inv_mem u.property)]

/-- **`𝔍_K · a ⊆ 𝔍_K` on the universal level algebra.** If `j` has vanishing coset function on
`G ⧸ K` and `a` maps `K`-fixed vectors to `K`-fixed vectors in every representation, then `j * a`
has vanishing coset function. -/
theorem mul_mem_cosetFunctionKer {k : Type u} {G : Type v} [CommSemiring k] [Group G]
    {K : Subgroup G} {j a : MonoidAlgebra k G} (hj : j ∈ K.cosetFunctionKer k)
    (ha : a ∈ K.toSubmonoid.universalLevelAlgebra k) : j * a ∈ K.cosetFunctionKer k := by
  refine mem_cosetFunctionKer.mpr (Finsupp.ext fun q ↦ QuotientGroup.induction_on q fun x ↦ ?_)
  rw [MonoidAlgebra.mapDomain_coeff_mul_apply_of_mem_universalLevelAlgebra j ha,
    mem_cosetFunctionKer.mp hj, Finsupp.sum_zero_index, _root_.zero_apply]

/-- **The universal level algebra is the idealiser of `𝔍_K`.** Over a commutative ring, `a` maps
`K`-fixed vectors to `K`-fixed vectors in every representation of `G` if and only if
`𝔍_K · a ⊆ 𝔍_K`, where `𝔍_K` is the left ideal of the elements with vanishing coset function on
`G ⧸ K`, generated by the `single u 1 - 1`, `u ∈ K` (`Subgroup.cosetFunctionKer_eq_span`). -/
theorem mem_universalLevelAlgebra_toSubmonoid_iff_mul_mem_cosetFunctionKer {k : Type u}
    {G : Type v} [CommRing k] [Group G] {K : Subgroup G} {a : MonoidAlgebra k G} :
    a ∈ K.toSubmonoid.universalLevelAlgebra k ↔
      ∀ j ∈ K.cosetFunctionKer k, j * a ∈ K.cosetFunctionKer k := by
  refine ⟨fun ha _ hj ↦ mul_mem_cosetFunctionKer hj ha, fun h ↦ ?_⟩
  refine mem_universalLevelAlgebra_toSubmonoid_iff_mapDomain.mpr fun u hu g ↦ ?_
  -- `(single u 1 - 1) a ∈ 𝔍_K` says that translating the coset function of `a` by `u` fixes it
  have hua := mem_cosetFunctionKer.mp (h _ (single_sub_one_mem_cosetFunctionKer hu))
  rw [sub_mul, one_mul, MonoidAlgebra.coeff_sub, Finsupp.mapDomain_sub, sub_eq_zero] at hua
  rw [← DFunLike.congr_fun hua _, MonoidAlgebra.mapDomain_coeff_single_mul_apply,
    inv_mul_cancel_left, one_mul]

/-- For a subgroup `K` of a group `G`, the universal level algebra of `K` equals the level algebra
of the single permutation representation `Representation.ofMulAction k G (G ⧸ K)`. -/
theorem universalLevelAlgebra_toSubmonoid_eq_levelAlgebra_ofMulAction {G : Type v} [Group G]
    (K : Subgroup G) (k : Type u) [CommSemiring k] :
    K.toSubmonoid.universalLevelAlgebra k =
      (Representation.ofMulAction k G (G ⧸ K)).levelAlgebra K.toSubmonoid :=
  le_antisymm (K.toSubmonoid.universalLevelAlgebra_le _) fun _ ha ↦
    mem_universalLevelAlgebra_toSubmonoid_iff.2
      (Representation.mem_levelAlgebra_toSubmonoid_iff.1 ha _
        (Representation.single_one_mem_weightSpace_ofMulAction k K))

end UniversalLevelAlgebra

end Subgroup
