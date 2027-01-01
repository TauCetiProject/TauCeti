/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.Map
import TauCeti.RepresentationTheory.AsAlgebraHom
import TauCeti.RepresentationTheory.Intertwining
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex

/-!
# Smooth representations as modules over the completed group algebra

Let `Γ` be a topological group and `ρ` a representation of `Γ` on a module `V` over a commutative
ring `R`, with no topology on `V`, such that every vector is fixed by an open normal subgroup
(`Representation.HasOpenNormalInvariants`). Smooth representations of compact groups and of
commutative groups have this property. This file extends the action of `Γ` to an action of the
completed group algebra `R[[Γ]] = lim R[Γ ⧸ N]`, making `V` an `R[[Γ]]`-module in which the group
elements act as they do through `ρ`. For `R = 𝒪` the ring of integers of a finite
extension of `ℚ_p` this is the action of the Iwasawa algebra `𝒪[[U]]` of a compact open subgroup
`U` on a smooth representation of `U`. It is the input from which a smooth torsion representation
of a `p`-adic Lie group `H ⊇ U` acquires a module structure over the augmented Iwasawa algebra
`𝒪[H] ⊗_{𝒪[U]} 𝒪[[U]]`, the algebra over which Shotton and Colmez–Dospinescu–Nizioł characterise
finite presentation in the smooth category.

The module `V` need not be compact or finitely generated, so the inverse-limit construction of
`TauCeti.IsCompactModule.completedGroupAlgebraModule` does not apply. Instead the action is
assembled from the levels `R[Γ ⧸ N]`.

**The level actions.** For an open normal subgroup `N` of `Γ`, the invariants `V^N` carry a
representation of the group `Γ ⧸ N` (`Representation.quotientToInvariants`), hence an action of
the group algebra `R[Γ ⧸ N]`, and `R[[Γ]]` acts on `V^N` through its projection onto `R[Γ ⧸ N]`.
This is `Representation.completedAsAlgebraHom ρ N`. For `N ≤ N'` the actions on `V^{N'} ⊆ V^N`
agree, because the projections of `R[[Γ]]` are compatible.

**The assembled action.** Suppose that every vector `v` lies in some `V^N`. When `ρ` is smooth and
`Γ` compact, this holds because the stabilizer of `v` is open, hence of finite index, and its normal
core is open (`Representation.exists_openNormalSubgroup_mem_invariants`). When `ρ` is smooth and `Γ`
commutative, the stabilizer of `v` is itself an open normal subgroup. Then `x • v` is
the level action of `x` on `v` in `V^N`, independent of `N`. Each element of `R[[Γ]]` acts on each
vector through a single level `R[Γ ⧸ N]`, and this property together with the action of the group
elements characterises the module structure (`Representation.completedSMul_unique`).

The module structure is a definition depending on `ρ` rather than an instance, as for
`TauCeti.IsCompactModule.completedGroupAlgebraModule`; consumers introduce it with
`letI := ρ.completedGroupAlgebraModule`.

## Main definitions

* `Representation.completedAsAlgebraHom ρ N`: the action of `R[[Γ]]` on the invariants `V^N` of
  an open normal subgroup `N`, through `R[Γ ⧸ N]`.
* `Representation.HasOpenNormalInvariants ρ`: every vector is fixed by an open normal subgroup.
* `Representation.completedSMul ρ`: the scalar action of `R[[Γ]]` on such a representation.
* `Representation.completedGroupAlgebraModule ρ`: the resulting `R[[Γ]]`-module structure.

## Main results

* `Representation.coe_completedAsAlgebraHom_of_le`: the level actions are compatible.
* `Representation.completedSMul_eq_completedAsAlgebraHom`: on `V^N` the scalar action is the
  level action at `N`, for every open normal subgroup `N` fixing the vector.
* `Representation.completedSMul_of`, `Representation.completedSMul_algebraMap`: group elements
  act through `ρ`, and scalars of `R` act as scalars.
* `Representation.completedSMul_eq_zero_of_proj_eq_zero`: an element acts on `V^N` through its
  projection onto `R[Γ ⧸ N]`, so two elements with the same projection act in the same way
  (`Representation.completedSMul_eq_of_proj_eq`).
* `Representation.completedSMul_unique`: uniqueness, any action of `R[[Γ]]` that is
  `R`-linear in the algebra variable, extends `ρ`, and acts on each vector through a single level
  is `completedSMul`.
* `Representation.IntertwiningMap.map_completedSMul`: intertwining maps are
  `R[[Γ]]`-linear, and `Subrepresentation.completedSMul_mem` shows that
  subrepresentations are `R[[Γ]]`-submodules.
* `Representation.HasOpenNormalInvariants.comp`,
  `Representation.IsSmooth.hasOpenNormalInvariants_comp`: restriction along a continuous
  homomorphism, and along one from a compact group for a smooth representation.
* `Representation.completedSMul_map`: along a continuous homomorphism `ψ : Δ → Γ`, `R[[Δ]]` acts on
  the restriction of `ρ` through `R[[Γ]]`.
* `Representation.completedSMul_of_isTrivial`: on a trivial representation, `R[[Γ]]` acts
  through the augmentation.

## References

* J. Shotton, *The category of finitely presented smooth mod p representations of GL₂(F)*,
  Doc. Math. 25 (2020), 143–157, §3, Lemma 3.5.
* P. Colmez, G. Dospinescu, W. Nizioł, *Factorisation de la cohomologie étale p-adique de la tour
  de Drinfeld*, Forum Math. Pi 11 (2023), e16, §1.1.1, p. 10.
-/

public section

open TauCeti

namespace Representation

variable {R Γ V W : Type*} [CommRing R] [Group Γ] [TopologicalSpace Γ]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  (ρ : Representation R Γ V) (σ : Representation R Γ W)

/-! ### The level actions -/

section Level

/-- **The level action.** For an open normal subgroup `N` of `Γ`, the completed group algebra
`R[[Γ]]` acts on the invariants `V^N` through its projection onto `R[Γ ⧸ N]` and the action of
`R[Γ ⧸ N]` induced by the representation `Representation.quotientToInvariants` of `Γ ⧸ N` on
`V^N`. -/
noncomputable def completedAsAlgebraHom (N : OpenNormalSubgroup Γ) :
    completedGroupAlgebra R Γ →ₐ[R] Module.End R (invariants (ρ.comp N.toSubgroup.subtype)) :=
  (asAlgebraHom (quotientToInvariants ρ N.toSubgroup)).comp (completedGroupAlgebra.proj R Γ N)

/-- The level action, unfolded: the projection to `R[Γ ⧸ N]` followed by the action of the
group algebra on `V^N`. -/
theorem completedAsAlgebraHom_apply (N : OpenNormalSubgroup Γ) (x : completedGroupAlgebra R Γ) :
    ρ.completedAsAlgebraHom N x =
      asAlgebraHom (quotientToInvariants ρ N.toSubgroup) (completedGroupAlgebra.proj R Γ N x) :=
  (rfl)

/-- A group element of `R[[Γ]]` acts on `V^N` as it does through `ρ`. -/
@[simp]
theorem coe_completedAsAlgebraHom_of (N : OpenNormalSubgroup Γ) (γ : Γ)
    (v : invariants (ρ.comp N.toSubgroup.subtype)) :
    (ρ.completedAsAlgebraHom N (completedGroupAlgebra.of R Γ γ) v : V) = ρ γ v := by
  simp [completedAsAlgebraHom_apply, completedGroupAlgebra.proj_of]

/-- **Compatibility of the level actions.** For open normal subgroups `N ≤ N'`, the level actions
at `N` and at `N'` agree on `V^{N'} ⊆ V^N`. -/
theorem coe_completedAsAlgebraHom_of_le {N N' : OpenNormalSubgroup Γ} (h : N ≤ N')
    (x : completedGroupAlgebra R Γ) (v : invariants (ρ.comp N'.toSubgroup.subtype)) :
    (ρ.completedAsAlgebraHom N x ⟨v, invariants_comp_subtype_antitone (ρ := ρ) h v.property⟩ : V) =
      ρ.completedAsAlgebraHom N' x v := by
  -- The inclusion `V^{N'} ⊆ V^N` intertwines the actions of `Γ ⧸ N`, where `Γ ⧸ N` acts on
  -- `V^{N'}` through `Γ ⧸ N → Γ ⧸ N'`.
  let i : IntertwiningMap ((quotientToInvariants ρ N'.toSubgroup).comp (QuotientGroup.mapOfLE h))
      (quotientToInvariants ρ N.toSubgroup) :=
    LinearMap.intertwiningMap_of_isIntertwiningMap _ _
      (Submodule.inclusion (invariants_comp_subtype_antitone (ρ := ρ) h)) fun q w ↦ by
        obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective q
        exact Subtype.ext (by simp)
  rw [completedAsAlgebraHom_apply, completedAsAlgebraHom_apply,
    ← completedGroupAlgebra.mapDomain_mapOfLE_proj h x, asAlgebraHom_mapDomain]
  exact congrArg Subtype.val (i.apply_asAlgebraHom (completedGroupAlgebra.proj R Γ N x) v).symm

/-- **Independence of the level.** Two open normal subgroups fixing a vector give the same level
action on it. -/
theorem coe_completedAsAlgebraHom_eq {N N' : OpenNormalSubgroup Γ} (x : completedGroupAlgebra R Γ)
    {v : V} (hv : v ∈ invariants (ρ.comp N.toSubgroup.subtype))
    (hv' : v ∈ invariants (ρ.comp N'.toSubgroup.subtype)) :
    (ρ.completedAsAlgebraHom N x ⟨v, hv⟩ : V) = ρ.completedAsAlgebraHom N' x ⟨v, hv'⟩ :=
  (ρ.coe_completedAsAlgebraHom_of_le (inf_le_left : N ⊓ N' ≤ N) x ⟨v, hv⟩).symm.trans
    (ρ.coe_completedAsAlgebraHom_of_le (inf_le_right : N ⊓ N' ≤ N') x ⟨v, hv'⟩)

/-- Intertwining maps commute with the level actions. -/
theorem IntertwiningMap.map_coe_completedAsAlgebraHom (f : ρ.IntertwiningMap σ)
    (N : OpenNormalSubgroup Γ) (x : completedGroupAlgebra R Γ)
    (v : invariants (ρ.comp N.toSubgroup.subtype)) :
    f (ρ.completedAsAlgebraHom N x v : V) =
      σ.completedAsAlgebraHom N x ⟨f v, mem_invariants_comp_subtype_iff.2
        ((mem_invariants_comp_subtype_iff.1 v.property).trans (f.stabilizer_le v))⟩ := by
  -- `f` restricts to an intertwining map between the representations of `Γ ⧸ N` on `V^N` and
  -- on `W^N`.
  let g : (quotientToInvariants ρ N.toSubgroup).IntertwiningMap
      (quotientToInvariants σ N.toSubgroup) :=
    LinearMap.intertwiningMap_of_isIntertwiningMap _ _
      (f.toLinearMap.restrict fun w hw ↦ mem_invariants_comp_subtype_iff.2
        ((mem_invariants_comp_subtype_iff.1 hw).trans (f.stabilizer_le w))) fun q w ↦ by
        obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective q
        exact Subtype.ext (by simp [f.isIntertwining])
  rw [completedAsAlgebraHom_apply, completedAsAlgebraHom_apply]
  exact congrArg Subtype.val (g.apply_asAlgebraHom (completedGroupAlgebra.proj R Γ N x) v)

end Level

/-! ### Representations whose vectors are fixed by open normal subgroups -/

section HasOpenNormalInvariants

/-- Every vector of the representation `ρ` is fixed by an open normal subgroup of `Γ`: `V` is the
union of the invariants `V^N`. -/
@[mk_iff]
class HasOpenNormalInvariants : Prop where
  exists_mem_invariants (v : V) :
    ∃ N : OpenNormalSubgroup Γ, v ∈ invariants (ρ.comp N.toSubgroup.subtype)

/-- Every vector of a smooth representation of a compact group is fixed by an open normal
subgroup. -/
instance [CompactSpace Γ] [SeparatelyContinuousMul Γ] [IsSmooth ρ] : HasOpenNormalInvariants ρ :=
  ⟨ρ.exists_openNormalSubgroup_mem_invariants⟩

variable {ρ} in
/-- **Restriction preserves the property**: if every vector of `ρ` is fixed by an open normal
subgroup, then the same holds for the restriction of `ρ` along a continuous homomorphism. -/
theorem HasOpenNormalInvariants.comp [HasOpenNormalInvariants ρ] {Δ : Type*} [Group Δ]
    [TopologicalSpace Δ] {ψ : Δ →* Γ} (hψ : Continuous ψ) : HasOpenNormalInvariants (ρ.comp ψ) :=
  ⟨fun v ↦ by
    obtain ⟨N, hN⟩ := HasOpenNormalInvariants.exists_mem_invariants (ρ := ρ) v
    exact ⟨N.comap ψ hψ, fun δ ↦ hN ⟨ψ δ, δ.property⟩⟩⟩

variable {ρ} in
/-- Every vector of a smooth representation is fixed by an open normal subgroup of `Δ` after
restriction along a continuous homomorphism from a compact group `Δ`. The group `Γ` need not be
compact, and only its multiplication is assumed to be separately continuous. -/
theorem IsSmooth.hasOpenNormalInvariants_comp [SeparatelyContinuousMul Γ] [IsSmooth ρ] {Δ : Type*}
    [Group Δ] [TopologicalSpace Δ] [CompactSpace Δ] {ψ : Δ →* Γ} (hψ : Continuous ψ) :
    HasOpenNormalInvariants (ρ.comp ψ) :=
  ⟨fun v ↦ by
    obtain ⟨N, hN⟩ := OpenSubgroup.exists_openNormalSubgroup_le_comap hψ
      ⟨ρ.stabilizer v, IsSmooth.isOpen_stabilizer v⟩
    exact ⟨N, mem_invariants_comp_subtype_iff.2 hN⟩⟩

/-- Every vector of a smooth representation of a commutative group is fixed by an open normal
subgroup, its stabilizer. -/
instance {Γ : Type*} [CommGroup Γ] [TopologicalSpace Γ] (ρ : Representation R Γ V) [IsSmooth ρ] :
    HasOpenNormalInvariants ρ :=
  ⟨fun v ↦ ⟨⟨⟨ρ.stabilizer v, IsSmooth.isOpen_stabilizer v⟩, inferInstance⟩,
    mem_invariants_comp_subtype_iff.2 le_rfl⟩⟩

/-- Every vector of a trivial representation is fixed by the whole group. -/
instance [ρ.IsTrivial] : HasOpenNormalInvariants ρ :=
  ⟨fun v ↦ ⟨⊤, fun γ ↦ ρ.isTrivial_apply γ v⟩⟩

/-- If every vector of `ρ` is fixed by an open normal subgroup, then the same holds for every
subrepresentation. -/
instance [HasOpenNormalInvariants ρ] (S : Subrepresentation ρ) :
    HasOpenNormalInvariants S.toRepresentation :=
  ⟨fun v ↦ by
    obtain ⟨N, hv⟩ := HasOpenNormalInvariants.exists_mem_invariants (ρ := ρ) (v : V)
    refine ⟨N, mem_invariants_comp_subtype_iff.2 ?_⟩
    rw [S.stabilizer_toRepresentation]
    exact mem_invariants_comp_subtype_iff.1 hv⟩

/-- If every vector of `ρ` is fixed by an open normal subgroup, then the same holds for the
restriction of `ρ` to a subgroup. -/
instance [HasOpenNormalInvariants ρ] (H : Subgroup Γ) :
    HasOpenNormalInvariants (ρ.comp H.subtype) :=
  HasOpenNormalInvariants.comp (ρ := ρ) H.continuous_subtype

end HasOpenNormalInvariants

/-! ### The assembled action -/

section Assembled

variable [HasOpenNormalInvariants ρ]

/-- **The scalar action of the completed group algebra** on a representation in which every vector
is fixed by an open normal subgroup: `ρ.completedSMul x v` is the level action of `x` on
`v`, computed in `V^N` for any open normal subgroup `N` fixing `v`
(`Representation.completedSMul_eq_completedAsAlgebraHom`). -/
noncomputable def completedSMul (x : completedGroupAlgebra R Γ) (v : V) : V :=
  ρ.completedAsAlgebraHom (HasOpenNormalInvariants.exists_mem_invariants (ρ := ρ) v).choose x
    ⟨v, (HasOpenNormalInvariants.exists_mem_invariants (ρ := ρ) v).choose_spec⟩

/-- **The defining property of the scalar action**: on a vector fixed by an open normal subgroup
`N`, the scalar action is the level action at `N`. -/
theorem completedSMul_eq_completedAsAlgebraHom {N : OpenNormalSubgroup Γ}
    (x : completedGroupAlgebra R Γ) {v : V} (hv : v ∈ invariants (ρ.comp N.toSubgroup.subtype)) :
    ρ.completedSMul x v = ρ.completedAsAlgebraHom N x ⟨v, hv⟩ :=
  ρ.coe_completedAsAlgebraHom_eq x _ hv

/-- The scalar action preserves the invariants of every open normal subgroup. -/
theorem completedSMul_mem_invariants {N : OpenNormalSubgroup Γ} (x : completedGroupAlgebra R Γ)
    {v : V} (hv : v ∈ invariants (ρ.comp N.toSubgroup.subtype)) :
    ρ.completedSMul x v ∈ invariants (ρ.comp N.toSubgroup.subtype) := by
  rw [ρ.completedSMul_eq_completedAsAlgebraHom x hv]
  exact Submodule.coe_mem _

/-- **An element acts through its levels**: if `x` projects to zero in `R[Γ ⧸ N]`, it
kills every vector fixed by `N`. -/
theorem completedSMul_eq_zero_of_proj_eq_zero {N : OpenNormalSubgroup Γ}
    {x : completedGroupAlgebra R Γ} (hx : completedGroupAlgebra.proj R Γ N x = 0) {v : V}
    (hv : v ∈ invariants (ρ.comp N.toSubgroup.subtype)) : ρ.completedSMul x v = 0 := by
  rw [ρ.completedSMul_eq_completedAsAlgebraHom x hv, completedAsAlgebraHom_apply, hx, map_zero,
    LinearMap.zero_apply, Submodule.coe_zero]

/-- **A group element acts through `ρ`**: `of R Γ γ • v = ρ γ v`. -/
@[simp]
theorem completedSMul_of (γ : Γ) (v : V) :
    ρ.completedSMul (completedGroupAlgebra.of R Γ γ) v = ρ γ v :=
  ρ.coe_completedAsAlgebraHom_of _ γ _

/-- **A scalar of `R` acts as a scalar**: `algebraMap R R[[Γ]] r • v = r • v`. -/
@[simp]
theorem completedSMul_algebraMap (r : R) (v : V) :
    ρ.completedSMul (algebraMap R (completedGroupAlgebra R Γ) r) v = r • v := by
  simp [completedSMul, AlgHom.commutes, Module.algebraMap_end_apply]

/-- The unit of `R[[Γ]]` acts as the identity. -/
@[simp]
theorem one_completedSMul (v : V) : ρ.completedSMul (1 : completedGroupAlgebra R Γ) v = v := by
  simp [completedSMul]

/-- The zero element of `R[[Γ]]` acts as zero. -/
@[simp]
theorem zero_completedSMul (v : V) : ρ.completedSMul (0 : completedGroupAlgebra R Γ) v = 0 := by
  simp [completedSMul]

/-- Multiplication in `R[[Γ]]` acts by successive scalar actions. -/
theorem mul_completedSMul (x y : completedGroupAlgebra R Γ) (v : V) :
    ρ.completedSMul (x * y) v = ρ.completedSMul x (ρ.completedSMul y v) := by
  obtain ⟨N, hv⟩ := HasOpenNormalInvariants.exists_mem_invariants (ρ := ρ) v
  have hy : (⟨ρ.completedSMul y v, ρ.completedSMul_mem_invariants y hv⟩ :
      invariants (ρ.comp N.toSubgroup.subtype)) = ρ.completedAsAlgebraHom N y ⟨v, hv⟩ :=
    Subtype.ext (ρ.completedSMul_eq_completedAsAlgebraHom y hv)
  rw [ρ.completedSMul_eq_completedAsAlgebraHom _ hv,
    ρ.completedSMul_eq_completedAsAlgebraHom _ (ρ.completedSMul_mem_invariants y hv), hy, map_mul,
    mul_apply_eq_comp]

/-- The sum of two elements of `R[[Γ]]` acts as the sum of their actions. -/
theorem add_completedSMul (x y : completedGroupAlgebra R Γ) (v : V) :
    ρ.completedSMul (x + y) v = ρ.completedSMul x v + ρ.completedSMul y v := by
  simp [completedSMul]

/-- Two elements of `R[[Γ]]` with the same projection to `R[Γ ⧸ N]` act in the same way on every
vector fixed by `N`. -/
theorem completedSMul_eq_of_proj_eq {N : OpenNormalSubgroup Γ} {x y : completedGroupAlgebra R Γ}
    (hxy : completedGroupAlgebra.proj R Γ N x = completedGroupAlgebra.proj R Γ N y) {v : V}
    (hv : v ∈ invariants (ρ.comp N.toSubgroup.subtype)) :
    ρ.completedSMul x v = ρ.completedSMul y v := by
  rw [ρ.completedSMul_eq_completedAsAlgebraHom x hv, ρ.completedSMul_eq_completedAsAlgebraHom y hv,
    completedAsAlgebraHom_apply, completedAsAlgebraHom_apply, hxy]

/-- Scaling an element of `R[[Γ]]` by `r : R` scales its action by `r`. -/
theorem smul_completedSMul (r : R) (x : completedGroupAlgebra R Γ) (v : V) :
    ρ.completedSMul (r • x) v = r • ρ.completedSMul x v := by
  simp [completedSMul]

/-- Every element of `R[[Γ]]` sends zero to zero. -/
@[simp]
theorem completedSMul_zero (x : completedGroupAlgebra R Γ) : ρ.completedSMul x 0 = 0 := by
  obtain ⟨N, -⟩ := HasOpenNormalInvariants.exists_mem_invariants (ρ := ρ) 0
  rw [ρ.completedSMul_eq_completedAsAlgebraHom (N := N) x (zero_mem _)]
  exact congrArg Subtype.val (map_zero (ρ.completedAsAlgebraHom N x))

/-- The action of `R[[Γ]]` distributes over addition. -/
theorem completedSMul_add (x : completedGroupAlgebra R Γ) (v w : V) :
    ρ.completedSMul x (v + w) = ρ.completedSMul x v + ρ.completedSMul x w := by
  obtain ⟨N, hv⟩ := HasOpenNormalInvariants.exists_mem_invariants (ρ := ρ) v
  obtain ⟨N', hw⟩ := HasOpenNormalInvariants.exists_mem_invariants (ρ := ρ) w
  have hv' : v ∈ invariants (ρ.comp (N ⊓ N').toSubgroup.subtype) :=
    invariants_comp_subtype_antitone (ρ := ρ) (inf_le_left : N ⊓ N' ≤ N) hv
  have hw' : w ∈ invariants (ρ.comp (N ⊓ N').toSubgroup.subtype) :=
    invariants_comp_subtype_antitone (ρ := ρ) (inf_le_right : N ⊓ N' ≤ N') hw
  rw [ρ.completedSMul_eq_completedAsAlgebraHom x (add_mem hv' hw'),
    ρ.completedSMul_eq_completedAsAlgebraHom x hv', ρ.completedSMul_eq_completedAsAlgebraHom x hw',
    ← Submodule.coe_add, ← map_add, AddMemClass.mk_add_mk]

/-- Every element of `R[[Γ]]` acts by an `R`-linear map. -/
theorem completedSMul_smul (x : completedGroupAlgebra R Γ) (r : R) (v : V) :
    ρ.completedSMul x (r • v) = r • ρ.completedSMul x v := by
  rw [← ρ.completedSMul_algebraMap, ← mul_completedSMul, ← Algebra.commutes, mul_completedSMul,
    completedSMul_algebraMap]

/-- **A representation in which every vector is fixed by an open normal subgroup is a module over
the completed group algebra**, in particular a smooth representation of a compact or commutative
group. The scalar action is `Representation.completedSMul`, so the group elements act through `ρ`.
The structure depends on `ρ` and is not an instance; consumers introduce it with
`letI := ρ.completedGroupAlgebraModule`. -/
@[instance_reducible]
noncomputable def completedGroupAlgebraModule : Module (completedGroupAlgebra R Γ) V where
  smul := ρ.completedSMul
  one_smul := ρ.one_completedSMul
  mul_smul := ρ.mul_completedSMul
  smul_zero := ρ.completedSMul_zero
  smul_add := ρ.completedSMul_add
  add_smul := ρ.add_completedSMul
  zero_smul := ρ.zero_completedSMul

/-- The scalar action of `Representation.completedGroupAlgebraModule` is
`Representation.completedSMul`. -/
@[simp]
theorem completedGroupAlgebraModule_smul (x : completedGroupAlgebra R Γ) (v : V) :
    letI := ρ.completedGroupAlgebraModule
    x • v = ρ.completedSMul x v :=
  (rfl)

/-- The `R[[Γ]]`-module structure is compatible with the `R`-module structure. -/
theorem isScalarTower_completedGroupAlgebraModule :
    letI := ρ.completedGroupAlgebraModule
    IsScalarTower R (completedGroupAlgebra R Γ) V :=
  letI := ρ.completedGroupAlgebraModule
  ⟨ρ.smul_completedSMul⟩

/-- **Uniqueness of the action.** Let `s` be an action of `R[[Γ]]` on `V` that is additive and
`R`-linear in the algebra variable, in which every group element acts through `ρ`, and in which
every element acts on each vector through a single level: for each `v` there is an open normal
subgroup `N` such that elements with zero projection to `R[Γ ⧸ N]` kill `v`. Then `s` is
`Representation.completedSMul`. -/
theorem completedSMul_unique (s : completedGroupAlgebra R Γ → V → V)
    (hadd : ∀ x y v, s (x + y) v = s x v + s y v) (hsmul : ∀ (r : R) x v, s (r • x) v = r • s x v)
    (hof : ∀ γ v, s (completedGroupAlgebra.of R Γ γ) v = ρ γ v)
    (hlevel : ∀ v, ∃ N : OpenNormalSubgroup Γ,
      ∀ x, completedGroupAlgebra.proj R Γ N x = 0 → s x v = 0)
    (x : completedGroupAlgebra R Γ) (v : V) : s x v = ρ.completedSMul x v := by
  obtain ⟨N, hN⟩ := hlevel v
  obtain ⟨N', hv⟩ := HasOpenNormalInvariants.exists_mem_invariants (ρ := ρ) v
  obtain ⟨y, hy, hyx⟩ := completedGroupAlgebra.exists_mem_span_range_of_proj_eq _ _ x (N ⊓ N')
  -- `x` and `y` have the same projections to `R[Γ ⧸ N]` and to `R[Γ ⧸ N']`.
  have hproj {M : OpenNormalSubgroup Γ} (hM : N ⊓ N' ≤ M) :
      completedGroupAlgebra.proj R Γ M (x - y) = 0 := by
    rw [map_sub, ← completedGroupAlgebra.mapDomain_mapOfLE_proj hM x,
      ← completedGroupAlgebra.mapDomain_mapOfLE_proj hM y, hyx, sub_self]
  have hs : s x v = s y v := by
    have := hadd (x - y) y v
    rwa [sub_add_cancel, hN _ (hproj inf_le_left), zero_add] at this
  have hc : ρ.completedSMul x v = ρ.completedSMul y v := by
    rw [← sub_add_cancel x y, add_completedSMul,
      ρ.completedSMul_eq_zero_of_proj_eq_zero (hproj inf_le_right) hv, zero_add]
  rw [hs, hc]
  clear hs hc hproj hyx
  induction hy using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨γ, rfl⟩ := hz
    rw [hof, completedSMul_of]
  | zero =>
    have := hsmul 0 0 v
    rw [zero_smul, zero_smul] at this
    rw [this, zero_completedSMul]
  | add a b _ _ ha hb => rw [hadd, add_completedSMul, ha, hb]
  | smul r a _ ha => rw [hsmul, smul_completedSMul, ha]

end Assembled

/-- On a trivial representation, `R[[Γ]]` acts through the augmentation `R[[Γ]] → R`. -/
theorem completedSMul_of_isTrivial [ρ.IsTrivial] (x : completedGroupAlgebra R Γ) (v : V) :
    ρ.completedSMul x v = completedGroupAlgebra.augmentation R Γ x • v :=
  (ρ.completedSMul_unique (fun x v ↦ completedGroupAlgebra.augmentation R Γ x • v)
    (fun _ _ _ ↦ by rw [map_add, add_smul])
    (fun _ _ _ ↦ by rw [Algebra.smul_def, map_mul, completedGroupAlgebra.augmentation_algebraMap,
      mul_smul])
    (fun _ _ ↦ by rw [completedGroupAlgebra.augmentation_of, one_smul, isTrivial_apply])
    (fun _ ↦ ⟨⊤, fun _ hx ↦ by
      rw [← completedGroupAlgebra.augmentation_proj ⊤, hx, map_zero, zero_smul]⟩) x v).symm

/-! ### Functoriality -/

section Functoriality

variable {ρ σ} [HasOpenNormalInvariants ρ]

/-- **Intertwining maps are `R[[Γ]]`-linear.** An intertwining map between representations
in which every vector is fixed by an open normal subgroup commutes with the actions of the completed
group algebra. -/
theorem IntertwiningMap.map_completedSMul [HasOpenNormalInvariants σ] (f : ρ.IntertwiningMap σ)
    (x : completedGroupAlgebra R Γ) (v : V) :
    f (ρ.completedSMul x v) = σ.completedSMul x (f v) := by
  obtain ⟨N, hv⟩ := HasOpenNormalInvariants.exists_mem_invariants (ρ := ρ) v
  rw [ρ.completedSMul_eq_completedAsAlgebraHom x hv, f.map_coe_completedAsAlgebraHom,
    σ.completedSMul_eq_completedAsAlgebraHom]

/-- **Subrepresentations are `R[[Γ]]`-submodules.** If every vector is fixed by an
open normal subgroup, then a subrepresentation is stable under the action of the completed group
algebra. -/
theorem _root_.Subrepresentation.completedSMul_mem (S : Subrepresentation ρ)
    (x : completedGroupAlgebra R Γ) {v : V} (hv : v ∈ S) : ρ.completedSMul x v ∈ S := by
  have h := S.subtype.map_completedSMul x ⟨v, hv⟩
  simp only [Subrepresentation.coe_subtype] at h
  exact h ▸ Submodule.coe_mem _

end Functoriality

/-- **Restriction along a homomorphism**: for a continuous homomorphism `ψ : Δ → Γ`, the action of
`R[[Δ]]` on the restriction of `ρ` along `ψ` is the action through `R[[Δ]] → R[[Γ]]`. -/
@[simp]
theorem completedSMul_map {Δ : Type*} [Group Δ] [TopologicalSpace Δ] (ψ : Δ →* Γ)
    (hψ : Continuous ψ) [HasOpenNormalInvariants ρ] (x : completedGroupAlgebra R Δ) (v : V) :
    haveI := HasOpenNormalInvariants.comp (ρ := ρ) hψ
    ρ.completedSMul (completedGroupAlgebra.map R ψ hψ x) v = completedSMul (ρ.comp ψ) x v :=
  haveI := HasOpenNormalInvariants.comp (ρ := ρ) hψ
  completedSMul_unique (ρ.comp ψ)
    (fun x v ↦ ρ.completedSMul (completedGroupAlgebra.map R ψ hψ x) v)
    (fun _ _ _ ↦ by rw [map_add, add_completedSMul])
    (fun _ _ _ ↦ by rw [map_smul, smul_completedSMul])
    (fun _ _ ↦ by rw [completedGroupAlgebra.map_of, completedSMul_of, MonoidHom.comp_apply])
    (fun v ↦ by
      obtain ⟨N, hN⟩ := HasOpenNormalInvariants.exists_mem_invariants (ρ := ρ) v
      exact ⟨N.comap ψ hψ, fun x hx ↦ ρ.completedSMul_eq_zero_of_proj_eq_zero (by
        rw [completedGroupAlgebra.proj_map, hx, MonoidAlgebra.mapDomain_zero]) hN⟩) x v

end Representation
