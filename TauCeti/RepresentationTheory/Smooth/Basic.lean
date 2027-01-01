/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.LocallyConstant.Basic
public import TauCeti.RepresentationTheory.Invariants
public import TauCeti.RepresentationTheory.Stabilizer
public import TauCeti.RepresentationTheory.Subrepresentation
public import TauCeti.RepresentationTheory.TorsionBy
public import TauCeti.Topology.Algebra.Group.Basic
public import TauCeti.Topology.Algebra.Group.OpenSubgroup.Compact
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RepresentationTheory.Rep.Basic
import TauCeti.RepresentationTheory.Intertwining
import TauCeti.RepresentationTheory.Quotient
import TauCeti.Topology.Algebra.Group.LocallyConstant
import TauCeti.Topology.Algebra.Group.OpenQuotient
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex
import TauCeti.Topology.Algebra.Group.Subgroup

/-!
# Smooth representations and smooth vectors

Let `G` be a topological group and `ρ` a representation of `G` on a module `V` over a semiring `A`,
with no topology on `V`. The representation is *smooth* when every vector has an open stabilizer.
For a locally profinite group, such as the rational points of a reductive group over a
nonarchimedean local field, this says that every vector is fixed by a compact open subgroup, and
these are the representations studied in the representation theory of `p`-adic groups.

Over any semiring `A`, every representation has a largest smooth subrepresentation, its
subrepresentation of *smooth vectors* `V^∞`, made of the vectors with open stabilizer; when `G` is
weakly locally compact and nonarchimedean (in particular, for locally profinite groups), a vector
lies in `V^∞` exactly when its stabilizer contains a compact open subgroup `U` of `G`. When `A` is
a commutative ring and `V` is an additive commutative group (matching `Representation.invariants`),
`V^∞` is correspondingly the union and supremum of the invariants `V^U` over the open subgroups
`U` of `G`, and over the compact open subgroups `U` in the weakly locally compact nonarchimedean
case.

## Main definitions

* `Representation.IsSmooth ρ`: every vector of `V` has an open stabilizer.
* `Representation.smoothVectors ρ`: the subrepresentation of vectors with open stabilizer.
* `Representation.orbitLocallyConstant ρ v`: the orbit map `g ↦ ρ g v` of a vector of a smooth
  representation, as a locally constant function (`Representation.isLocallyConstant_orbit`); the map
  `g ↦ ρ g⁻¹ v` is locally constant too (`Representation.isLocallyConstant_orbit_inv`).
* `Representation.IntertwiningMap.liftSmoothVectors`: unique lift of an intertwining map from a
  smooth representation into `smoothVectors`.
* `Representation.IntertwiningMap.liftSmoothVectorsEquiv`: this lift as a linear equivalence
  `Hom_G(V, W) ≃ Hom_G(V, W^∞)` for smooth `V`.
* `Representation.IntertwiningMap.restrictSmoothVectors`: restriction of an intertwining map to
  `smoothVectors`.
* `Representation.Equiv.restrictSmoothVectors`: restriction of an equivalence of representations to
  `smoothVectors`.
* `Representation.invariantsSmoothVectorsEquiv ρ hU`: for an open subgroup `U`, the
  `U`-invariants of `V^∞` are the `U`-invariants of `V`.

## Main results

* `Representation.isSmooth_iff_exists_isCompact_openSubgroup`: for a locally profinite group, a
  representation is smooth when every vector is fixed by a compact open subgroup.
* `Representation.coe_smoothVectors_eq_biUnion_invariants_isCompact`,
  `Representation.toSubmodule_smoothVectors_eq_biSup_invariants_isCompact`: over a commutative ring
  `A` and an additive commutative group `V`, for a locally profinite group, `V^∞` is the union and
  supremum of the invariants of the compact open subgroups.
* `Representation.toSubmodule_smoothVectors_eq_biSup_invariants`,
  `Representation.biSup_invariants_eq_top_iff_isSmooth`: for any basis of neighbourhoods of `1`
  made of subgroups, `V^∞` is the supremum of their invariants.
* `Representation.IntertwiningMap.injective_of_forall_invariantsMap`,
  `Representation.IntertwiningMap.surjective_of_forall_invariantsMap`: an intertwining map out of
  (into) a smooth representation is injective (surjective) if it is so on the invariants of every
  member of such a basis.
* `Representation.eventually_forall_apply_apply_eq`: if the conjugates `(t i)⁻¹ L (t i)` shrink to
  the identity, then eventually `L` fixes the translate `ρ (t i) v` of a given vector `v` with open
  stabilizer.
* `Representation.le_smoothVectors_iff`: `V^∞` is the largest smooth subrepresentation.
* `Representation.mem_smoothVectors_comp_iff`: for a continuous open homomorphism `φ : H →* G`, a
  vector is smooth for `G` exactly when it is smooth for `H`.
* `Representation.mem_smoothVectors_comp_subtype_iff`: for an open subgroup `K`, a vector is smooth
  for `G` exactly when it is smooth for `K`.
* `Representation.mem_smoothVectors_comp_iff_of_isQuotientMap`: the same for a homomorphism that is
  a quotient map.
* `Representation.smoothVectors_eq_top_iff`: `V^∞ = V` exactly when the representation is smooth.
* `Representation.IsIrreducible.isSmooth_of_isOpen_stabilizer`,
  `Representation.IsIrreducible.isSmooth_of_invariants_ne_bot`: an irreducible representation is
  smooth if one nonzero vector has an open stabilizer, or is fixed by an open subgroup.
* `Representation.isSmooth_of_iSup_range_eq_top`: a representation spanned by the images of
  intertwining maps out of smooth representations is smooth.
* `Representation.isSmooth_cyclicSubrepresentation_comp`: if `Γ` is generated by the image of `G`
  and its centralizer, a vector that is smooth for `G` generates a representation of `Γ` that is
  smooth for `G`.
* `Representation.isSmooth_of_mem_smoothVectors_of_commute`: a representation irreducible together
  with a family of operators commuting with the group is smooth if it has a nonzero smooth vector.
* `Representation.IsSmooth.of_injective`, `Representation.IsSmooth.of_surjective`: smoothness
  passes to subrepresentations and quotients, and equivalent representations are smooth together
  (`Representation.Equiv.isSmooth_iff`).
* `Representation.IsSmooth.finiteIndex_stabilizer`: for a smooth representation of a compact group,
  every stabilizer has finite index, and over a commutative ring every vector is fixed by an open
  normal subgroup (`Representation.exists_openNormalSubgroup_mem_invariants`).
* `Representation.IsSmooth.mem_periodicPts`: an element of a compact group acts on a smooth
  representation with finite orbits.
* `Representation.IsSmooth.isOpen_ker`,
  `Representation.IsSmooth.exists_isOpen_forall_le_stabilizer`: a smooth representation on a
  finitely generated module has open kernel, so it has an open subgroup fixing every vector.
* `Representation.isLocallyConstant_of_isSmooth`: such a representation is a locally constant
  function on the group.
* `Representation.IsSmooth.comp`, `Representation.isSmooth_ofQuotient_iff`: smoothness passes
  to the restriction along a continuous homomorphism (in particular to subgroups), and descends
  iff it holds on `G ⧸ S` for a trivially acting normal subgroup `S`.
* `Representation.instIsSmoothCompEquivMapOfInjectiveSymm`: a smooth representation of a subgroup of
  `H` is smooth as a representation of the corresponding subgroup of `G`.
* `Representation.instIsSmoothProd`, `Representation.instIsSmoothPi`,
  `Representation.instIsSmoothDirectSum`: binary products, finite products and direct sums of
  smooth representations are smooth.
* `Representation.instIsSmoothTprod`: the diagonal tensor product of two smooth representations
  over a commutative semiring is smooth when multiplication on `G` is separately continuous.
* `Representation.instIsSmoothLinHom`: the representation on the linear maps between smooth
  representations is smooth when the source is finitely generated.
* `Representation.isSmooth_ofMulAction_iff`: over a nontrivial semiring, the permutation
  representation on `A[X]` is smooth exactly when every point of `X` has an open stabilizer, as
  for `X = G ⧸ U` with `U` open (`Representation.isSmooth_ofMulAction_quotient`).
* `Representation.smoothVectors_leftRegular_eq_bot`: for a Hausdorff (indeed `T₁`) group that is
  not discrete, the left regular representation on `A[G]` has no nonzero smooth vector.
* `Representation.not_isSmooth_pi_ofMulAction_quotient`: over a nontrivial semiring, an infinite
  product of coset permutation modules `∏ i, A[G ⧸ H i]` fails to be smooth when `⨅ i, H i` is
  not open.
* `Representation.continuous_iff_isSmooth`: when right translations on `G` are continuous and `V`
  carries the discrete topology, joint continuity on `G × V` is equivalent to smoothness.

## References

* J. Bernstein, *Representations of p-adic groups*, Harvard lectures 1992, written by
  K. Rumelhart, Chapter I, §1.1, Definition 2 and Proposition 1, p. 7.
* JX-Mo, [mathlib4#41525](https://github.com/leanprover-community/mathlib4/pull/41525) (file
  `Mathlib/RepresentationTheory/Smooth/Basic.lean`), and the Lean Zulip discussion
  “class and def (p-adic reps)”, whose design this file follows: `IsSmooth` as a `Prop`-valued
  class asserting open stabilizers, and `smoothVectors` as a `Subrepresentation`.
-/

public section

open Set Topology
open scoped MonoidAlgebra

namespace Representation

variable {A G V W : Type*} [Semiring A] [Group G]
  [AddCommMonoid V] [Module A V] [AddCommMonoid W] [Module A W]
  {ρ : Representation A G V} {σ : Representation A G W}

variable [TopologicalSpace G]

/-! ### Smooth representations -/

section IsSmooth

variable (ρ) in
/-- A representation of a topological group `G` is *smooth* when the stabilizer of every vector
is open in `G`. -/
@[mk_iff]
class IsSmooth : Prop where
  isOpen_stabilizer (v : V) : IsOpen (ρ.stabilizer v : Set G)

/-- A representation with an injective intertwining map to a smooth representation is smooth;
in particular smoothness passes to subrepresentations. -/
theorem IsSmooth.of_injective [IsSmooth σ] (f : ρ.IntertwiningMap σ)
    (hf : Function.Injective f) : IsSmooth ρ :=
  ⟨fun v ↦ f.stabilizer_apply_of_injective hf v ▸ IsSmooth.isOpen_stabilizer (f v)⟩

/-- A representation receiving a surjective intertwining map from a smooth representation is
smooth; in particular smoothness passes to quotients. -/
theorem IsSmooth.of_surjective [SeparatelyContinuousMul G] [IsSmooth ρ]
    (f : ρ.IntertwiningMap σ) (hf : Function.Surjective f) : IsSmooth σ := by
  refine ⟨fun w ↦ ?_⟩
  obtain ⟨v, rfl⟩ := hf w
  exact Subgroup.isOpen_mono (f.stabilizer_le v) (IsSmooth.isOpen_stabilizer v)

/-- Equivalent representations are smooth together, since an equivalence preserves stabilizers. -/
theorem Equiv.isSmooth_iff (e : Equiv ρ σ) : IsSmooth ρ ↔ IsSmooth σ := by
  refine ⟨fun _ ↦ ⟨fun w ↦ ?_⟩, fun _ ↦ ⟨fun v ↦ ?_⟩⟩
  · rw [← e.apply_symm_apply w, e.stabilizer_apply]
    exact IsSmooth.isOpen_stabilizer _
  · rw [← e.stabilizer_apply]
    exact IsSmooth.isOpen_stabilizer _

/-- A subrepresentation of a smooth representation is smooth. -/
instance [IsSmooth ρ] (ρ' : Subrepresentation ρ) : IsSmooth ρ'.toRepresentation :=
  ⟨fun v ↦ ρ'.stabilizer_toRepresentation v ▸ IsSmooth.isOpen_stabilizer (v : V)⟩

/-- The restriction of a smooth representation to an invariant submodule is smooth. -/
instance [IsSmooth ρ] (W : Submodule A V) (le_comap : ∀ g, W ≤ W.comap (ρ g)) :
    IsSmooth (ρ.subrepresentation W le_comap) :=
  IsSmooth.of_injective (σ := ρ) ⟨W.subtype, fun _ ↦ rfl⟩ W.injective_subtype

section IdealTorsion

variable {A V : Type*} [CommRing A] [AddCommGroup V] [Module A V]
  (ρ : Representation A G V) (I : Ideal A)

omit [TopologicalSpace G] in
/-- Passing to ideal torsion preserves each vector's stabilizer. -/
@[simp]
theorem stabilizer_torsionByIdeal (v : Submodule.torsionBySet A V I) :
    (ρ.torsionByIdeal I).stabilizer v = ρ.stabilizer (v : V) := by
  ext
  simp [Subtype.ext_iff]

/-- Ideal torsion of a smooth representation is smooth over the quotient ring. -/
instance [IsSmooth ρ] : IsSmooth (ρ.torsionByIdeal I) :=
  ⟨fun v ↦ ρ.stabilizer_torsionByIdeal I v ▸ IsSmooth.isOpen_stabilizer (v : V)⟩

/-- When `I` annihilates `V`, so that every vector is `I`-torsion, the representation on the
`I`-torsion is smooth exactly when `ρ` is. -/
theorem isSmooth_torsionByIdeal_iff (hI : I ≤ Module.annihilator A V) :
    IsSmooth (ρ.torsionByIdeal I) ↔ IsSmooth ρ := by
  refine ⟨fun _ ↦ ⟨fun v ↦ ?_⟩, fun _ ↦ inferInstance⟩
  rw [← ρ.stabilizer_torsionByIdeal I
    ⟨v, Submodule.torsionBySet_eq_top_of_subset_annihilator hI ▸ Submodule.mem_top⟩]
  exact IsSmooth.isOpen_stabilizer _

end IdealTorsion

/-- The restriction of a smooth representation along a continuous homomorphism is smooth. -/
theorem IsSmooth.comp [IsSmooth ρ] {H : Type*} [Group H] [TopologicalSpace H] {φ : H →* G}
    (hφ : Continuous φ) : IsSmooth (ρ.comp φ) :=
  ⟨fun v ↦ (IsSmooth.isOpen_stabilizer (ρ := ρ) v).preimage hφ⟩

/-- Smoothness descends through a homomorphism giving the target its coinduced topology.
This applies in particular to quotient maps. -/
theorem IsSmooth.of_comp_isCoinducing {H : Type*} [Group H] [TopologicalSpace H]
    {φ : H →* G} (hφ : IsCoinducing φ) [IsSmooth (ρ.comp φ)] : IsSmooth ρ := by
  refine ⟨fun v ↦ hφ.isOpen_preimage.mp ?_⟩
  rw [← Subgroup.coe_comap, ← stabilizer_comp]
  exact IsSmooth.isOpen_stabilizer _

/-- A change of acting group by a topological isomorphism preserves and reflects smoothness. -/
@[simp]
theorem isSmooth_comp_continuousMulEquiv_iff {H : Type*} [Group H] [TopologicalSpace H]
    (e : H ≃ₜ* G) : IsSmooth (ρ.comp ((e : H ≃* G) : H →* G)) ↔ IsSmooth ρ :=
  ⟨fun _ ↦ IsSmooth.of_comp_isCoinducing (φ := ((e : H ≃* G) : H →* G))
    e.toHomeomorph.isQuotientMap.isCoinducing, fun _ ↦ IsSmooth.comp e.continuous⟩

/-- The restriction of a smooth representation to a subgroup is smooth. -/
instance [IsSmooth ρ] (H : Subgroup G) : IsSmooth (ρ.comp H.subtype) :=
  IsSmooth.comp continuous_subtypeVal

/-- A smooth representation of a subgroup `K` of `H` is smooth as a representation of the image of
`K` in `G`. -/
instance instIsSmoothCompEquivMapOfInjectiveSymm {H : Subgroup G} {K : Subgroup H}
    (τ : Representation A K V) [IsSmooth τ] :
    IsSmooth (τ.comp (K.equivMapOfInjective H.subtype H.subtype_injective).symm.toMonoidHom) := by
  refine IsSmooth.comp (Topology.IsInducing.subtypeVal.continuous_iff.2
    (Topology.IsInducing.subtypeVal.continuous_iff.2 (continuous_subtypeVal.congr fun k ↦ ?_)))
  -- The element of `K` corresponding to `k` has image `k` in `G`.
  exact ((K.coe_equivMapOfInjective_apply H.subtype H.subtype_injective _).symm.trans
    (congrArg Subtype.val (MulEquiv.apply_symm_apply _ k))).symm

/-- A smooth representation stays smooth after transport along an isomorphism of topological
groups. -/
instance [IsSmooth ρ] {H : Type*} [Group H] [TopologicalSpace H] (e : H ≃ₜ* G) :
    IsSmooth (ρ.comp ((e : H ≃* G) : H →* G)) :=
  (isSmooth_comp_continuousMulEquiv_iff e).2 ‹_›

/-- For a smooth representation of a compact group, the stabilizer of every vector has finite
index, since it is open. -/
instance IsSmooth.finiteIndex_stabilizer [SeparatelyContinuousMul G] [CompactSpace G] [IsSmooth ρ]
    (v : V) : (ρ.stabilizer v).FiniteIndex :=
  have := (ρ.stabilizer v).quotient_finite_of_isOpen (IsSmooth.isOpen_stabilizer v)
  Subgroup.finiteIndex_of_finite_quotient

/-- Every element of a compact group acts on a smooth representation with finite orbits: some
positive power of it lies in the stabilizer of a given vector. -/
theorem IsSmooth.mem_periodicPts [SeparatelyContinuousMul G] [CompactSpace G] [IsSmooth ρ] (g : G)
    (v : V) : v ∈ Function.periodicPts (ρ g) := by
  obtain ⟨n, hn, -, h⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
    (Subgroup.FiniteIndex.index_ne_zero (H := ρ.stabilizer v)) g
  refine Function.mk_mem_periodicPts hn ?_
  rw [Function.IsPeriodicPt, Function.IsFixedPt, ← pow_apply_eq_iterate, ← map_pow]
  exact mem_stabilizer.mp h

/-- A smooth representation on a finitely generated module has open kernel. -/
theorem IsSmooth.isOpen_ker [IsSmooth ρ] [Module.Finite A V] : IsOpen (ρ.ker : Set G) := by
  -- The kernel is the intersection of the stabilizers of finitely many generators.
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := A) (M := V)
  have h : ρ.ker = ⨅ v ∈ (s : Set V), ρ.stabilizer v := by
    rw [← biInf_stabilizer_span (R := A), hs]
    ext g
    simp [MonoidHom.mem_ker, LinearMap.ext_iff]
  simp only [h, Subgroup.coe_iInf]
  exact s.finite_toSet.isOpen_biInter fun v _ ↦ IsSmooth.isOpen_stabilizer v

/-- A smooth representation on a finitely generated module has an open subgroup fixing every
vector, namely its kernel. -/
theorem IsSmooth.exists_isOpen_forall_le_stabilizer [IsSmooth ρ] [Module.Finite A V] :
    ∃ U : Subgroup G, IsOpen (U : Set G) ∧ ∀ v, U ≤ ρ.stabilizer v :=
  ⟨ρ.ker, IsSmooth.isOpen_ker, fun v g hg ↦ by simp [MonoidHom.mem_ker.1 hg]⟩

variable (ρ) in
/-- A smooth representation on a finitely generated module is a locally constant function on the
group. -/
theorem isLocallyConstant_of_isSmooth [SeparatelyContinuousMul G] [IsSmooth ρ]
    [Module.Finite A V] : IsLocallyConstant ρ :=
  ρ.isLocallyConstant_of_isOpen_ker IsSmooth.isOpen_ker

/-- A representation trivial on a normal subgroup `S` is smooth on `G ⧸ S` (in the quotient
topology) if and only if it is smooth on `G`. -/
theorem isSmooth_ofQuotient_iff (S : Subgroup G) [S.Normal] [IsTrivial (ρ.comp S.subtype)] :
    IsSmooth (ρ.ofQuotient S) ↔ IsSmooth ρ := by
  refine ⟨fun _ ↦ ?_, fun h ↦ ?_⟩
  · rw [← ρ.ofQuotient_comp_mk' S]
    exact IsSmooth.comp QuotientGroup.continuous_mk
  · have : IsSmooth ((ρ.ofQuotient S).comp (QuotientGroup.mk' S)) := by
      rwa [ρ.ofQuotient_comp_mk' S]
    exact IsSmooth.of_comp_isCoinducing (φ := QuotientGroup.mk' S)
      (QuotientGroup.isQuotientMap_mk S).isCoinducing

/-- Descending a smooth representation to `G ⧸ S` along a normal subgroup `S` acting trivially
yields a smooth representation of `G ⧸ S` in the quotient topology. -/
instance instIsSmoothOfQuotient [IsSmooth ρ] (S : Subgroup G) [S.Normal]
    [IsTrivial (ρ.comp S.subtype)] : IsSmooth (ρ.ofQuotient S) :=
  (isSmooth_ofQuotient_iff S).2 ‹_›

/-- The binary product of two smooth representations is smooth. -/
instance instIsSmoothProd [IsSmooth ρ] [IsSmooth σ] : IsSmooth (ρ.prod σ) where
  isOpen_stabilizer x := by
    rw [stabilizer_prod]
    exact (IsSmooth.isOpen_stabilizer x.fst).inter (IsSmooth.isOpen_stabilizer x.snd)

/-- A finite product `Representation.pi ρ` of smooth representations is smooth. -/
instance instIsSmoothPi {ι : Type*} [Finite ι] {M : ι → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module A (M i)] (ρ : ∀ i, Representation A G (M i))
    [∀ i, IsSmooth (ρ i)] : IsSmooth (Representation.pi ρ) where
  isOpen_stabilizer x := by
    rw [stabilizer_pi, Subgroup.coe_iInf]
    exact isOpen_iInter_of_finite fun i ↦ IsSmooth.isOpen_stabilizer (x i)

/-- The direct sum of a family of smooth representations is smooth: the stabilizer of a vector is
the intersection of the stabilizers of its finitely many nonzero components. -/
instance instIsSmoothDirectSum {ι : Type*} {V : ι → Type*} [∀ i, AddCommMonoid (V i)]
    [∀ i, Module A (V i)] (ρ : ∀ i, Representation A G (V i)) [∀ i, IsSmooth (ρ i)] :
    IsSmooth (directSum ρ) where
  isOpen_stabilizer x := by
    classical
    rw [stabilizer_directSum_eq_iInf_support]
    simp only [Subgroup.coe_iInf]
    exact x.support.finite_toSet.isOpen_biInter fun i _ ↦ IsSmooth.isOpen_stabilizer _

/-- Tensoring a smooth representation on the left with a trivial representation on a
free module preserves smoothness, even without separate continuity of multiplication.
In a basis of the first factor the action is a direct sum of copies of the second. -/
theorem IsSmooth.trivial_tprod {k M N : Type*} [CommSemiring k]
    [AddCommMonoid M] [Module k M] [Module.Free k M] [AddCommMonoid N] [Module k N]
    (σ : Representation k G N) [σ.IsSmooth] : ((trivial k G M).tprod σ).IsSmooth := by
  classical
  let b := Module.Free.chooseBasis k M
  let ι := Module.Free.ChooseBasisIndex k M
  let e := TensorProduct.equivFinsuppOfBasisLeft b (N := N) ≪≫ₗ finsuppLEquivDirectSum k N ι
  let q : ((trivial k G M).tprod σ).IntertwiningMap (directSum fun _ : ι ↦ σ) :=
    { toLinearMap := e.toLinearMap
      isIntertwining' g := by
        refine TensorProduct.ext' fun v u ↦ ?_
        rw [LinearMap.comp_apply, LinearMap.comp_apply, tprod_apply, TensorProduct.map_tmul,
          trivial_apply]
        ext i
        simp [e, directSum_apply, DirectSum.lmap_apply] }
  exact IsSmooth.of_injective q e.injective

/-- Every representation of a discrete group is smooth. -/
instance [DiscreteTopology G] : IsSmooth ρ :=
  ⟨fun _ ↦ isOpen_discrete _⟩

/-- A trivial representation is smooth: every stabilizer is the whole group. -/
instance [ρ.IsTrivial] : IsSmooth ρ :=
  ⟨fun v ↦ by rw [stabilizer_eq_top ρ v]; exact isOpen_univ⟩

/-- A representation on a space with at most one vector is smooth. -/
instance [Subsingleton V] : IsSmooth ρ :=
  ⟨fun v ↦ by rw [stabilizer_eq_top_of_subsingleton ρ v]; exact isOpen_univ⟩

/-- The representation on the linear maps between two smooth representations is smooth if the
source is finitely generated. -/
instance instIsSmoothLinHom {k M N : Type*} [CommSemiring k] [ContinuousConstSMul G G]
    [AddCommMonoid M] [Module k M] [AddCommMonoid N] [Module k N]
    {ρ : Representation k G M} {σ : Representation k G N} [Module.Finite k M]
    [IsSmooth ρ] [IsSmooth σ] : IsSmooth (ρ.linHom σ) := by
  refine ⟨fun f ↦ ?_⟩
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := k) (M := M)
  let H : Subgroup G := ⨅ x ∈ s, ρ.stabilizer x ⊓ σ.stabilizer (f x)
  have hH : IsOpen (H : Set G) := by
    simp only [H, Subgroup.coe_iInf, Subgroup.coe_inf]
    exact s.finite_toSet.isOpen_biInter fun x _ ↦
      (IsSmooth.isOpen_stabilizer x).inter (IsSmooth.isOpen_stabilizer (f x))
  have hle : H ≤ (ρ.linHom σ).stabilizer f := fun g hg ↦ by
    refine mem_stabilizer.mpr (LinearMap.ext_on hs fun x hx ↦ ?_)
    have h (y : M) (hy : y ∈ s) : ρ g y = y ∧ σ g (f y) = f y := by
      have := Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp hg y) hy
      simpa only [Subgroup.mem_inf, mem_stabilizer] using this
    have hx' : ρ g⁻¹ x = x := (ρ.inv_apply_eq_iff).mpr (h x hx).1.symm
    rw [linHom_apply, LinearMap.comp_apply, LinearMap.comp_apply, hx', (h x hx).2]
  -- The stabilizer is a union of left translates of the open subgroup `H`.
  refine isOpen_iff_mem_nhds.mpr fun g hg ↦ Filter.mem_of_superset
    ((hH.smul g).mem_nhds ⟨1, H.one_mem, mul_one g⟩) ?_
  rintro _ ⟨h, hh, rfl⟩
  exact mul_mem hg (hle hh)

/-- When `V` carries the discrete topology and right translations on `G` are continuous, a
representation `ρ` is jointly continuous on `G × V` if and only if it is smooth.

Adapted from `continuousSMul_iff_stabilizer_isOpen` in `Mathlib.Topology.Algebra.MulAction`. -/
theorem continuous_iff_isSmooth [ContinuousConstSMul Gᵐᵒᵖ G]
    [TopologicalSpace V] [DiscreteTopology V] (ρ : Representation A G V) :
    Continuous (fun p : G × V => ρ p.1 p.2) ↔ ρ.IsSmooth := by
  rw [isSmooth_iff]
  refine ⟨fun h v =>
      (isOpen_discrete {v}).preimage (h.comp (continuous_id.prodMk continuous_const)),
    fun h => continuous_prod_of_discrete_right.mpr fun v => continuous_discrete_rng.mpr fun w => ?_⟩
  obtain hU | ⟨m, hm : ρ m v = w⟩ := {g : G | ρ g v = w}.eq_empty_or_nonempty
  · simp [Set.preimage, hU]
  · have hset : (fun g : G => ρ g v) ⁻¹' {w} =
        (fun g : G => MulOpposite.op m⁻¹ • g) ⁻¹' (ρ.stabilizer w : Set G) := by
      ext g
      simp [Representation.mem_stabilizer, ← hm, ← mul_apply_eq_comp, ← map_mul]
    rw [hset]
    exact (h w).preimage (continuous_const_smul (MulOpposite.op m⁻¹))

section Orbit

variable [ContinuousConstSMul G G] (ρ) [IsSmooth ρ]

/-- The orbit map `g ↦ ρ g v` of a vector of a smooth representation is locally constant: on the
open coset `x · Stab(v)` it is constant, equal to `ρ x v`. -/
theorem isLocallyConstant_orbit (v : V) : IsLocallyConstant fun g : G => ρ g v := by
  rw [IsLocallyConstant.iff_exists_open]
  intro x
  refine ⟨(x⁻¹ • ·) ⁻¹' (ρ.stabilizer v : Set G),
    (IsSmooth.isOpen_stabilizer v).preimage (continuous_const_smul x⁻¹), by simp,
    fun y hy => ?_⟩
  rw [Set.mem_preimage, SetLike.mem_coe, smul_eq_mul, mem_stabilizer] at hy
  rw [← mul_inv_cancel_left x y, map_mul, mul_apply_eq_comp, hy]

/-- The inverted orbit map `g ↦ ρ g⁻¹ v` of a vector of a smooth representation is locally constant.
Inversion on `G` is not assumed to be continuous. -/
theorem isLocallyConstant_orbit_inv (v : V) : IsLocallyConstant fun g : G => ρ g⁻¹ v := by
  -- The fibre at `w` is the fibre at `v` of the orbit map of `w`.
  refine IsLocallyConstant.iff_isOpen_fiber.2 fun w ↦ ?_
  have hw : (fun g : G => ρ g⁻¹ v) ⁻¹' {w} = {g | ρ g w = v} := by
    ext g
    rw [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred]
    exact ⟨fun h ↦ by simp [← h], fun h ↦ by simp [← h]⟩
  rw [hw]
  exact (ρ.isLocallyConstant_orbit w).isOpen_fiber v

/-- The orbit map `g ↦ ρ g v` of a vector of a smooth representation, as a locally constant
function. -/
def orbitLocallyConstant (v : V) : LocallyConstant G V :=
  ⟨fun g => ρ g v, ρ.isLocallyConstant_orbit v⟩

@[simp]
theorem orbitLocallyConstant_apply (v : V) (g : G) : ρ.orbitLocallyConstant v g = ρ g v :=
  (rfl)

end Orbit

/-- Let `v` be a vector with open stabilizer in a representation of a subgroup `H` of `G`. For
`c ∈ G`, there is an identity neighbourhood `W` of `G` such that every `h ∈ H` with `c⁻¹ h c ∈ W`
fixes `v`. -/
theorem exists_mem_nhds_one_forall_apply_eq [SeparatelyContinuousMul G] {H : Subgroup G}
    {σ : Representation A H V} {v : V} (hv : IsOpen (σ.stabilizer v : Set H)) (c : G) :
    ∃ W ∈ 𝓝 (1 : G), ∀ h : H, c⁻¹ * h * c ∈ W → σ h v = v := by
  obtain ⟨U, hU, hUv⟩ := isOpen_induced_iff.1 hv
  have hU1 : (1 : H) ∈ (Subtype.val ⁻¹' U : Set H) := by
    rw [hUv]
    exact (σ.stabilizer v).one_mem
  refine ⟨(fun y ↦ c * y * c⁻¹) ⁻¹' U, (hU.preimage ((continuous_mul_const _).comp
    (continuous_const_mul _))).mem_nhds (by simpa using hU1), fun h hh ↦ ?_⟩
  have : h ∈ (Subtype.val ⁻¹' U : Set H) := by
    simpa [mul_assoc] using hh
  rw [hUv, SetLike.mem_coe] at this
  exact mem_stabilizer.1 this

open Filter in
/-- Let `v` be a vector with open stabilizer, and let the conjugates `(t i)⁻¹ L (t i)` of a set `L`
shrink to the identity. Then eventually `L` fixes `ρ (t i) v`. -/
theorem eventually_forall_apply_apply_eq {v : V} (hv : IsOpen (ρ.stabilizer v : Set G))
    {ι : Type*} {l : Filter ι} {t : ι → G} {L : Set G}
    (h : ∀ U ∈ 𝓝 (1 : G), ∀ᶠ i in l, ∀ x ∈ L, (t i)⁻¹ * x * t i ∈ U) :
    ∀ᶠ i in l, ∀ x ∈ L, ρ x (ρ (t i) v) = ρ (t i) v := by
  filter_upwards [h _ (hv.mem_nhds (one_mem _))] with i hi x hx
  calc ρ x (ρ (t i) v) = ρ (t i) (ρ ((t i)⁻¹ * x * t i) v) := by
        simp only [map_mul, mul_apply_eq_comp, self_inv_apply]
    _ = ρ (t i) v := congrArg _ (mem_stabilizer.1 (hi x hx))

end IsSmooth

/-! ### The subrepresentation of smooth vectors -/

section SmoothVectors

variable [SeparatelyContinuousMul G]

/-- A vector has open stabilizer exactly when each of its translates does: the stabilizer of
`ρ g v` is the conjugate `g (ρ.stabilizer v) g⁻¹`. -/
@[simp]
theorem isOpen_stabilizer_apply_iff (g : G) {v : V} :
    IsOpen (ρ.stabilizer (ρ g v) : Set G) ↔ IsOpen (ρ.stabilizer v : Set G) := by
  rw [stabilizer_conj, Subgroup.isOpen_map_conj_iff]

variable (ρ) in
/-- The *smooth vectors* `V^∞` of a representation of a topological group: the vectors whose
stabilizer is open. It is the largest smooth subrepresentation (`le_smoothVectors_iff`). -/
def smoothVectors : Subrepresentation ρ where
  toSubmodule :=
    { carrier := {v | IsOpen (ρ.stabilizer v : Set G)}
      add_mem' := fun {v w} hv hw ↦
        Subgroup.isOpen_mono (ρ.le_stabilizer_add v w) (hv.inter hw)
      zero_mem' := by simp [stabilizer_zero]
      smul_mem' := fun c v hv ↦ Subgroup.isOpen_mono (ρ.le_stabilizer_smul c v) hv }
  apply_mem_toSubmodule g _ hv := (isOpen_stabilizer_apply_iff g).2 hv

@[simp]
theorem mem_smoothVectors_iff {v : V} :
    v ∈ ρ.smoothVectors ↔ IsOpen (ρ.stabilizer v : Set G) :=
  Iff.rfl

/-- The carrier set of `ρ.smoothVectors` consists of the vectors with open stabilizer in `G`. -/
theorem coe_smoothVectors (ρ : Representation A G V) :
    (ρ.smoothVectors : Set V) = {v : V | IsOpen (ρ.stabilizer v : Set G)} :=
  Set.ext fun _ ↦ mem_smoothVectors_iff

/-- A vector lies in `V^∞` exactly when it is fixed by an open subgroup. -/
theorem mem_smoothVectors_iff_exists_openSubgroup {v : V} :
    v ∈ ρ.smoothVectors ↔ ∃ U : OpenSubgroup G, (U : Subgroup G) ≤ ρ.stabilizer v :=
  ⟨fun hv ↦ ⟨⟨ρ.stabilizer v, hv⟩, le_rfl⟩, fun ⟨_, hU⟩ ↦ Subgroup.isOpen_of_openSubgroup _ hU⟩

/-- **Smooth vectors under restriction along an open homomorphism.** For a continuous open
homomorphism `φ : H →* G`, a vector is smooth for the restriction of `ρ` along `φ` exactly when it
is smooth for `ρ`. -/
theorem mem_smoothVectors_comp_iff {H : Type*} [Group H] [TopologicalSpace H]
    [SeparatelyContinuousMul H] {φ : H →* G} (hφ : Continuous φ) (ho : IsOpenMap φ) {v : V} :
    v ∈ smoothVectors (ρ.comp φ) ↔ v ∈ ρ.smoothVectors := by
  rw [mem_smoothVectors_iff, mem_smoothVectors_iff, stabilizer_comp]
  refine ⟨fun h ↦ ?_, fun h ↦ h.preimage hφ⟩
  -- The stabilizer in `G` contains the image of the stabilizer in `H`, which is open.
  refine Subgroup.isOpen_mono (Subgroup.map_comap_le φ (ρ.stabilizer v)) ?_
  rw [Subgroup.coe_map]
  exact ho _ h

variable (ρ) in
/-- **Smooth vectors under restriction to an open subgroup.** For an open subgroup `K` of `G`, a
vector is smooth for the restriction of `ρ` to `K` exactly when it is smooth for `ρ`: its
stabilizer in `K` is open in `K` exactly when its stabilizer in `G` is open in `G`. -/
theorem mem_smoothVectors_comp_subtype_iff {K : Subgroup G} (hK : IsOpen (K : Set G)) {v : V} :
    v ∈ smoothVectors (ρ.comp K.subtype) ↔ v ∈ ρ.smoothVectors :=
  mem_smoothVectors_comp_iff continuous_subtypeVal hK.isOpenMap_subtypeVal

/-- For a homomorphism `φ : H →* G` that is a topological quotient map, a vector is smooth for `G`
exactly when it is smooth for the restriction of the representation along `φ`. -/
theorem mem_smoothVectors_comp_iff_of_isQuotientMap {H : Type*} [Group H] [TopologicalSpace H]
    [SeparatelyContinuousMul H] {φ : H →* G} (hφ : Topology.IsQuotientMap φ) {v : V} :
    v ∈ smoothVectors (ρ.comp φ) ↔ v ∈ ρ.smoothVectors :=
  mem_smoothVectors_comp_iff hφ.continuous (MonoidHom.isOpenMap_of_isQuotientMap hφ)

/-- Translates of smooth vectors are smooth. -/
theorem apply_mem_smoothVectors {v : V} (hv : v ∈ ρ.smoothVectors) (g : G) :
    ρ g v ∈ ρ.smoothVectors :=
  ρ.smoothVectors.apply_mem_toSubmodule g hv

/-- Intertwining maps send smooth vectors to smooth vectors. -/
theorem IntertwiningMap.apply_mem_smoothVectors (f : ρ.IntertwiningMap σ) {v : V}
    (hv : v ∈ ρ.smoothVectors) : f v ∈ σ.smoothVectors :=
  Subgroup.isOpen_mono (f.stabilizer_le v) hv

/-- An injective intertwining map reflects smoothness of each vector. -/
theorem IntertwiningMap.mem_smoothVectors_apply_iff (f : ρ.IntertwiningMap σ)
    (hf : Function.Injective f) {v : V} : f v ∈ σ.smoothVectors ↔ v ∈ ρ.smoothVectors := by
  rw [mem_smoothVectors_iff, mem_smoothVectors_iff, f.stabilizer_apply_of_injective hf]

/-- A representation is smooth exactly when every vector is smooth. -/
theorem isSmooth_iff_forall_mem_smoothVectors : IsSmooth ρ ↔ ∀ v, v ∈ ρ.smoothVectors :=
  isSmooth_iff ρ

/-- The diagonal tensor product of two smooth representations is smooth. -/
instance instIsSmoothTprod {k M N : Type*} [CommSemiring k]
    [AddCommMonoid M] [Module k M] [AddCommMonoid N] [Module k N]
    {ρ : Representation k G M} {σ : Representation k G N}
    [IsSmooth ρ] [IsSmooth σ] : IsSmooth (ρ.tprod σ) := by
  refine isSmooth_iff_forall_mem_smoothVectors.2 fun z ↦ ?_
  refine _root_.TensorProduct.inductionOn
    (motive := fun x ↦ x ∈ (ρ.tprod σ).smoothVectors) z ?_ ?_
  · intro v w
    have hv := IsSmooth.isOpen_stabilizer (ρ := ρ) v
    have hw := IsSmooth.isOpen_stabilizer (ρ := σ) w
    have hle : ρ.stabilizer v ⊓ σ.stabilizer w ≤
        (ρ.tprod σ).stabilizer (_root_.TensorProduct.tmul k v w) := by
      intro g hg
      obtain ⟨hgv, hgw⟩ := Subgroup.mem_inf.mp hg
      apply mem_stabilizer.mpr
      rw [tprod_apply, _root_.TensorProduct.map_tmul, mem_stabilizer.mp hgv, mem_stabilizer.mp hgw]
    exact mem_smoothVectors_iff.mpr
      (Subgroup.isOpen_mono hle (by simpa only [Subgroup.coe_inf] using hv.inter hw))
  · intro x y hx hy
    exact (ρ.tprod σ).smoothVectors.toSubmodule.add_mem hx hy

/-- Every vector of a smooth representation is smooth. -/
theorem IsSmooth.mem_smoothVectors [IsSmooth ρ] (v : V) : v ∈ ρ.smoothVectors :=
  IsSmooth.isOpen_stabilizer v

/-- **A representation spanned by smooth images is smooth.** If the ranges of a family of
intertwining maps out of smooth representations span `W`, then `W` is smooth. -/
theorem isSmooth_of_iSup_range_eq_top {κ : Type*} {V : κ → Type*} [∀ k, AddCommMonoid (V k)]
    [∀ k, Module A (V k)] {ρ : ∀ k, Representation A G (V k)} [∀ k, IsSmooth (ρ k)]
    (f : ∀ k, (ρ k).IntertwiningMap σ)
    (hf : ⨆ k, LinearMap.range (f k).toLinearMap = ⊤) : IsSmooth σ := by
  refine isSmooth_iff_forall_mem_smoothVectors.2 fun w ↦ ?_
  have hle : ⨆ k, LinearMap.range (f k).toLinearMap ≤ σ.smoothVectors.toSubmodule :=
    iSup_le fun k ↦ by
      rintro _ ⟨v, rfl⟩
      exact (f k).apply_mem_smoothVectors (IsSmooth.mem_smoothVectors v)
  exact hle (hf ▸ Submodule.mem_top)

/-- **The representation generated by a vector that is smooth for a factor.** Let `ι : G → Γ` be a
homomorphism such that every element of `Γ` is a product `z ι(g)` in which `z` commutes with `ι(G)`.
If a vector `v` of a representation of `Γ` is smooth for `G`, then the representation of `Γ`
generated by `v` is smooth for `G`. The example is `GL_n(F_v)` in `GL_n(𝔸ᶠ)`. -/
theorem isSmooth_cyclicSubrepresentation_comp {A V Γ : Type*} [CommSemiring A]
    [AddCommMonoid V] [Module A V] [Group Γ] (ρ : Representation A Γ V) (ι : G →* Γ)
    (hι : ∀ γ : Γ, ∃ (z : Γ) (g : G), γ = z * ι g ∧ ∀ g', Commute z (ι g'))
    {v : V} (hv : v ∈ smoothVectors (ρ.comp ι)) :
    IsSmooth ((ρ.cyclicSubrepresentation v).toRepresentation.comp ι) := by
  refine ⟨fun x ↦ ?_⟩
  have hx : (x : V) ∈ (smoothVectors (ρ.comp ι)).toSubmodule := by
    refine mem_of_mem_cyclicSubrepresentation (fun γ ↦ ?_) x.property
    obtain ⟨z, g, rfl, hz⟩ := hι γ
    rw [map_mul, mul_apply_eq_comp]
    exact IntertwiningMap.apply_mem_smoothVectors (ρ := ρ.comp ι) (σ := ρ.comp ι)
      ⟨ρ z, fun k ↦ ((hz k).map ρ).eq⟩
      (apply_mem_smoothVectors hv g)
  rw [stabilizer_comp, Subrepresentation.stabilizer_toRepresentation, ← stabilizer_comp]
  exact mem_smoothVectors_iff.1 (Subrepresentation.mem_toSubmodule.1 hx)

/-- `V^∞` is smooth. -/
instance : IsSmooth ρ.smoothVectors.toRepresentation :=
  ⟨fun v ↦ ρ.smoothVectors.stabilizer_toRepresentation v ▸ v.property⟩

/-- An intertwining map from a smooth representation `ρ` into `σ` factors through
`σ.smoothVectors`. -/
def IntertwiningMap.liftSmoothVectors [IsSmooth ρ] (f : ρ.IntertwiningMap σ) :
    ρ.IntertwiningMap σ.smoothVectors.toRepresentation :=
  f.codRestrict σ.smoothVectors fun v ↦
    Subrepresentation.mem_toSubmodule.mpr
      (f.apply_mem_smoothVectors (IsSmooth.mem_smoothVectors v))

/-- Coercing `f.liftSmoothVectors v` to the ambient module evaluates `f` on `v`. -/
@[simp]
theorem IntertwiningMap.coe_liftSmoothVectors_apply [IsSmooth ρ] (f : ρ.IntertwiningMap σ)
    (v : V) :
    ((f.liftSmoothVectors v : σ.smoothVectors.toSubmodule) : W) = f v := by
  simp [liftSmoothVectors]

/-- Composing `f.liftSmoothVectors` with the inclusion of `σ.smoothVectors` recovers `f`. -/
@[simp]
theorem IntertwiningMap.subtype_comp_liftSmoothVectors [IsSmooth ρ] (f : ρ.IntertwiningMap σ) :
    σ.smoothVectors.subtype.comp f.liftSmoothVectors = f :=
  IntertwiningMap.ext <| LinearMap.ext fun _ ↦ by simp

/-- `f.liftSmoothVectors` is the unique intertwining map into `σ.smoothVectors` whose composition
with `σ.smoothVectors.subtype` is `f`. -/
theorem IntertwiningMap.liftSmoothVectors_unique [IsSmooth ρ] (f : ρ.IntertwiningMap σ)
    (g : ρ.IntertwiningMap σ.smoothVectors.toRepresentation)
    (hg : σ.smoothVectors.subtype.comp g = f) :
    g = f.liftSmoothVectors :=
  IntertwiningMap.ext <| LinearMap.ext fun v ↦ Subtype.ext <| by
    simpa using congrArg (fun h ↦ h v) hg

section LiftSmoothVectorsEquiv

variable {A V W : Type*} [CommSemiring A] [AddCommMonoid V] [Module A V] [AddCommMonoid W]
  [Module A W] (ρ : Representation A G V) (σ : Representation A G W) [IsSmooth ρ]

/-- **The universal property of the smooth vectors**: for smooth `V`, the intertwining maps `V → W`
are the intertwining maps `V → W^∞`. -/
def IntertwiningMap.liftSmoothVectorsEquiv :
    ρ.IntertwiningMap σ ≃ₗ[A] ρ.IntertwiningMap σ.smoothVectors.toRepresentation where
  toFun f := f.liftSmoothVectors
  invFun f := σ.smoothVectors.subtype.comp f
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp
  left_inv f := f.subtype_comp_liftSmoothVectors
  right_inv f := (liftSmoothVectors_unique _ f rfl).symm

variable {ρ σ}

@[simp]
theorem IntertwiningMap.liftSmoothVectorsEquiv_apply (f : ρ.IntertwiningMap σ) :
    liftSmoothVectorsEquiv ρ σ f = f.liftSmoothVectors :=
  (rfl)

@[simp]
theorem IntertwiningMap.liftSmoothVectorsEquiv_symm_apply
    (f : ρ.IntertwiningMap σ.smoothVectors.toRepresentation) :
    (liftSmoothVectorsEquiv ρ σ).symm f = σ.smoothVectors.subtype.comp f :=
  (rfl)

end LiftSmoothVectorsEquiv

/-- **Functoriality of smooth vectors:** an intertwining map `f : ρ → σ` restricts to an
intertwining map `ρ.smoothVectors → σ.smoothVectors`. -/
def IntertwiningMap.restrictSmoothVectors (f : ρ.IntertwiningMap σ) :
    ρ.smoothVectors.toRepresentation.IntertwiningMap σ.smoothVectors.toRepresentation :=
  (f.comp ρ.smoothVectors.subtype).liftSmoothVectors

/-- Coercing `f.restrictSmoothVectors v` to the ambient module evaluates `f` on `v`. -/
@[simp]
theorem IntertwiningMap.coe_restrictSmoothVectors_apply (f : ρ.IntertwiningMap σ)
    (v : ρ.smoothVectors.toSubmodule) :
    ((f.restrictSmoothVectors v : σ.smoothVectors.toSubmodule) : W) = f v := by
  simp [restrictSmoothVectors]

/-- Composing `f.restrictSmoothVectors` with the inclusion of `σ.smoothVectors` equals the
restriction of `f` to `ρ.smoothVectors`. -/
@[simp]
theorem IntertwiningMap.subtype_comp_restrictSmoothVectors (f : ρ.IntertwiningMap σ) :
    σ.smoothVectors.subtype.comp f.restrictSmoothVectors = f.comp ρ.smoothVectors.subtype :=
  (f.comp ρ.smoothVectors.subtype).subtype_comp_liftSmoothVectors

/-- Restricting the identity intertwining map to `smoothVectors` yields the identity. -/
@[simp]
theorem IntertwiningMap.restrictSmoothVectors_id (ρ : Representation A G V) :
    (IntertwiningMap.id ρ).restrictSmoothVectors = IntertwiningMap.id _ :=
  IntertwiningMap.ext <| LinearMap.ext fun _ ↦ Subtype.ext <| by simp

/-- Restriction to `smoothVectors` commutes with composition of intertwining maps. -/
@[simp]
theorem IntertwiningMap.restrictSmoothVectors_comp {U : Type*} [AddCommMonoid U] [Module A U]
    {τ : Representation A G U} (g : σ.IntertwiningMap τ) (f : ρ.IntertwiningMap σ) :
    (g.comp f).restrictSmoothVectors = g.restrictSmoothVectors.comp f.restrictSmoothVectors :=
  IntertwiningMap.ext <| LinearMap.ext fun _ ↦ Subtype.ext <| by simp

/-- **An equivalence of representations restricts to the smooth vectors.** -/
def Equiv.restrictSmoothVectors (e : ρ.Equiv σ) :
    ρ.smoothVectors.toRepresentation.Equiv σ.smoothVectors.toRepresentation :=
  e.ofSubrepresentations ρ.smoothVectors σ.smoothVectors <| le_antisymm
    (Submodule.map_le_iff_le_comap.2 fun _ ↦ e.toIntertwiningMap.apply_mem_smoothVectors)
    fun w hw ↦ ⟨e.symm w, e.symm.toIntertwiningMap.apply_mem_smoothVectors hw,
      e.apply_symm_apply w⟩

/-- Coercing `e.restrictSmoothVectors v` to the ambient module evaluates `e` on `v`. -/
@[simp]
theorem Equiv.coe_restrictSmoothVectors_apply (e : ρ.Equiv σ) (v : ρ.smoothVectors.toSubmodule) :
    ((e.restrictSmoothVectors v : σ.smoothVectors.toSubmodule) : W) = e v :=
  e.coe_ofSubrepresentations_apply _ v

/-- The intertwining map underlying the restriction of an equivalence to the smooth vectors is the
restriction of the underlying intertwining map. -/
@[simp]
theorem Equiv.toIntertwiningMap_restrictSmoothVectors (e : ρ.Equiv σ) :
    e.restrictSmoothVectors.toIntertwiningMap = e.toIntertwiningMap.restrictSmoothVectors :=
  IntertwiningMap.ext <| LinearMap.ext fun _ ↦ Subtype.ext <| by simp

/-- Restricting to the smooth vectors commutes with inverting an equivalence. -/
@[simp]
theorem Equiv.restrictSmoothVectors_symm (e : ρ.Equiv σ) :
    e.restrictSmoothVectors.symm = e.symm.restrictSmoothVectors :=
  Equiv.ext <| funext fun w ↦ Subtype.ext <|
    (e.coe_ofSubrepresentations_symm_apply _ w).trans <| by simp

/-- Restricting the identity equivalence to the smooth vectors yields the identity. -/
@[simp]
theorem Equiv.restrictSmoothVectors_refl (ρ : Representation A G V) :
    (Equiv.refl ρ).restrictSmoothVectors = Equiv.refl _ :=
  Equiv.ext <| funext fun _ ↦ Subtype.ext <| by simp

/-- Restricting to the smooth vectors commutes with composing equivalences. -/
@[simp]
theorem Equiv.restrictSmoothVectors_trans {U : Type*} [AddCommMonoid U] [Module A U]
    {τ : Representation A G U} (e : ρ.Equiv σ) (e' : σ.Equiv τ) :
    (e.trans e').restrictSmoothVectors =
      e.restrictSmoothVectors.trans e'.restrictSmoothVectors :=
  Equiv.ext <| funext fun _ ↦ Subtype.ext <| by simp

/-- A representation is smooth exactly when every vector is fixed by an open subgroup. -/
theorem isSmooth_iff_exists_openSubgroup :
    IsSmooth ρ ↔ ∀ v, ∃ U : OpenSubgroup G, (U : Subgroup G) ≤ ρ.stabilizer v := by
  simp only [isSmooth_iff_forall_mem_smoothVectors, mem_smoothVectors_iff_exists_openSubgroup]

/-- A representation on which an open subgroup acts trivially is smooth. -/
theorem isSmooth_of_isOpen_of_forall_apply_eq {N : Subgroup G} (hN : IsOpen (N : Set G))
    (hc : ∀ m ∈ N, ∀ v, ρ m v = v) : IsSmooth ρ :=
  ⟨fun v ↦ Subgroup.isOpen_mono (fun m hm ↦ mem_stabilizer.2 (hc m hm v)) hN⟩

/-- `V^∞` is the largest smooth subrepresentation: a subrepresentation lies in it exactly when it
is smooth. -/
theorem le_smoothVectors_iff {ρ' : Subrepresentation ρ} :
    ρ' ≤ ρ.smoothVectors ↔ IsSmooth ρ'.toRepresentation := by
  rw [isSmooth_iff]
  refine ⟨fun h v ↦ ?_, fun h v hv ↦ ?_⟩
  · rw [Subrepresentation.stabilizer_toRepresentation]
    exact h v.property
  · simpa using h ⟨v, hv⟩

/-- `V^∞ = V` exactly when the representation is smooth. -/
theorem smoothVectors_eq_top_iff : ρ.smoothVectors = ⊤ ↔ IsSmooth ρ := by
  rw [eq_top_iff, isSmooth_iff_forall_mem_smoothVectors]
  exact ⟨fun h v ↦ h Subrepresentation.mem_top, fun h v _ ↦ h v⟩

/-- A smooth representation is its own subrepresentation of smooth vectors. -/
@[simp]
theorem smoothVectors_eq_top [IsSmooth ρ] : ρ.smoothVectors = ⊤ :=
  smoothVectors_eq_top_iff.2 inferInstance

/-- **One nonzero smooth vector can suffice for smoothness.** If `V` has no proper nonzero
submodule stable under `G` and under operators `f i` commuting with `G`, and `V` has a nonzero
smooth vector, then `V` is smooth, since the smooth vectors form such a submodule. -/
theorem isSmooth_of_mem_smoothVectors_of_commute {ι : Type*} {f : ι → Module.End A V}
    (hf : ∀ i g, Commute (f i) (ρ g))
    (hV : ∀ W : Submodule A V, (∀ g, ∀ v ∈ W, ρ g v ∈ W) → (∀ i, ∀ v ∈ W, f i v ∈ W) →
      W ≠ ⊥ → W = ⊤)
    {v : V} (hv : v ∈ ρ.smoothVectors) (hv0 : v ≠ 0) : IsSmooth ρ := by
  have htop := hV ρ.smoothVectors.toSubmodule (fun g _ hw ↦ apply_mem_smoothVectors hw g)
    (fun i _ hw ↦ IntertwiningMap.apply_mem_smoothVectors
      (⟨f i, fun g ↦ (hf i g).eq⟩ : IntertwiningMap ρ ρ) hw)
    ((Submodule.ne_bot_iff _).2 ⟨v, hv, hv0⟩)
  exact smoothVectors_eq_top_iff.1 (Subrepresentation.toSubmodule_injective htop)

end SmoothVectors

section SmoothVectorsLocallyProfinite

/-- For a locally profinite group, a vector lies in `V^∞` exactly when it is fixed by a compact
open subgroup. -/
theorem mem_smoothVectors_iff_exists_isCompact_openSubgroup [NonarchimedeanGroup G]
    [WeaklyLocallyCompactSpace G] {v : V} :
    v ∈ ρ.smoothVectors ↔ ∃ U : OpenSubgroup G, IsCompact (U : Set G) ∧
        (U : Subgroup G) ≤ ρ.stabilizer v :=
  (ρ.stabilizer v).isOpen_iff_exists_isCompact_openSubgroup_le

/-- For a locally profinite group, a representation is smooth exactly when every vector is fixed
by a compact open subgroup. -/
theorem isSmooth_iff_exists_isCompact_openSubgroup [NonarchimedeanGroup G]
    [WeaklyLocallyCompactSpace G] :
    IsSmooth ρ ↔
      ∀ v, ∃ U : OpenSubgroup G, IsCompact (U : Set G) ∧ (U : Subgroup G) ≤ ρ.stabilizer v := by
  simp only [isSmooth_iff_forall_mem_smoothVectors,
    mem_smoothVectors_iff_exists_isCompact_openSubgroup]

end SmoothVectorsLocallyProfinite

/-! ### Invariants of a basis of open subgroups -/

section Basis

variable {A G V : Type*} [CommRing A] [Group G] [AddCommGroup V] [Module A V]
  {ρ : Representation A G V} [TopologicalSpace G] [SeparatelyContinuousMul G]

/-- For any family of subgroups forming a basis of neighbourhoods of `1`, the smooth vectors are
the supremum of the invariants of the members of the family. -/
theorem toSubmodule_smoothVectors_eq_biSup_invariants {ι : Type*} {p : ι → Prop}
    {U : ι → Subgroup G} (hU : (𝓝 (1 : G)).HasBasis p fun i ↦ (U i : Set G)) :
    ρ.smoothVectors.toSubmodule = ⨆ (i) (_ : p i), invariants (ρ.comp (U i).subtype) := by
  refine le_antisymm (fun v hv ↦ ?_) (iSup₂_le fun i hi v hv ↦ ?_)
  · obtain ⟨i, hi, hsub⟩ := hU.mem_iff.1
      ((mem_smoothVectors_iff (ρ := ρ)).1 hv |>.mem_nhds (ρ.stabilizer v).one_mem)
    exact Submodule.mem_iSup_of_mem i <| Submodule.mem_iSup_of_mem hi <|
      mem_invariants_comp_subtype_iff.2 hsub
  · have hUi : IsOpen (U i : Set G) := (U i).isOpen_of_mem_nhds (hU.mem_of_mem hi)
    exact (mem_smoothVectors_iff_exists_openSubgroup (ρ := ρ)).2
      ⟨⟨U i, hUi⟩, mem_invariants_comp_subtype_iff.1 hv⟩

/-- For any family of subgroups forming a basis of neighbourhoods of `1`, a representation is
smooth exactly when the invariants of the members of the family span `V`. -/
theorem biSup_invariants_eq_top_iff_isSmooth {ι : Type*} {p : ι → Prop} {U : ι → Subgroup G}
    (hU : (𝓝 (1 : G)).HasBasis p fun i ↦ (U i : Set G)) :
    ⨆ (i) (_ : p i), invariants (ρ.comp (U i).subtype) = ⊤ ↔ IsSmooth ρ := by
  rw [← toSubmodule_smoothVectors_eq_biSup_invariants hU, ← smoothVectors_eq_top_iff,
    ← Subrepresentation.toSubmodule_injective.eq_iff, Subrepresentation.toSubmodule_top]

omit [SeparatelyContinuousMul G] in
/-- An intertwining map out of a smooth representation is injective if it is injective on the
invariants of every member of a family of subgroups forming a basis of neighbourhoods of `1`. -/
theorem IntertwiningMap.injective_of_forall_invariantsMap {W : Type*} [AddCommGroup W] [Module A W]
    {σ : Representation A G W} [IsSmooth ρ] {ι : Type*} {p : ι → Prop} {U : ι → Subgroup G}
    (hU : (𝓝 (1 : G)).HasBasis p fun i ↦ (U i : Set G)) (f : IntertwiningMap ρ σ)
    (h : ∀ i, p i → Function.Injective (f.res (U i).subtype).invariantsMap) :
    Function.Injective f := by
  refine (injective_iff_map_eq_zero f.toLinearMap).2 fun v hv ↦ ?_
  obtain ⟨i, hi, hsub⟩ := hU.mem_iff.1
    ((IsSmooth.isOpen_stabilizer (ρ := ρ) v).mem_nhds (ρ.stabilizer v).one_mem)
  let w : invariants (ρ.comp (U i).subtype) := ⟨v, mem_invariants_comp_subtype_iff.2 hsub⟩
  have hw : (f.res (U i).subtype).invariantsMap w = 0 := Subtype.ext (by simpa [w] using hv)
  exact congrArg Subtype.val (h i hi (hw.trans (map_zero _).symm))

omit [SeparatelyContinuousMul G] in
/-- An intertwining map into a smooth representation is surjective if it is surjective on the
invariants of every member of a family of subgroups forming a basis of neighbourhoods of `1`. -/
theorem IntertwiningMap.surjective_of_forall_invariantsMap {W : Type*} [AddCommGroup W]
    [Module A W] {σ : Representation A G W} [IsSmooth σ] {ι : Type*} {p : ι → Prop}
    {U : ι → Subgroup G} (hU : (𝓝 (1 : G)).HasBasis p fun i ↦ (U i : Set G))
    (f : IntertwiningMap ρ σ)
    (h : ∀ i, p i → Function.Surjective (f.res (U i).subtype).invariantsMap) :
    Function.Surjective f := by
  intro w
  obtain ⟨i, hi, hsub⟩ := hU.mem_iff.1
    ((IsSmooth.isOpen_stabilizer (ρ := σ) w).mem_nhds (σ.stabilizer w).one_mem)
  obtain ⟨v, hv⟩ := h i hi ⟨w, mem_invariants_comp_subtype_iff.2 hsub⟩
  exact ⟨v.val, by simpa using congrArg Subtype.val hv⟩

end Basis

/-! ### Invariants of open and compact open subgroups

Because `Representation.invariants` requires a commutative ring acting on an additive commutative
group, the invariant characterizations in this section assume `[CommRing A]` and
`[AddCommGroup V]`. -/

section Invariants

variable {A G V : Type*} [CommRing A] [Group G] [AddCommGroup V] [Module A V]
  {ρ : Representation A G V}

section TopologicalGroup

variable [TopologicalSpace G] [SeparatelyContinuousMul G]

/-- Over a commutative ring, `v ∈ ρ.smoothVectors` if and only if `v ∈ V^U` for some open subgroup
`U` of `G`. -/
theorem mem_smoothVectors_iff_exists_openSubgroup_mem_invariants {v : V} :
    v ∈ ρ.smoothVectors ↔ ∃ U : OpenSubgroup G, v ∈ invariants (ρ.comp U.toSubgroup.subtype) := by
  simp_rw [mem_smoothVectors_iff_exists_openSubgroup, mem_invariants_comp_subtype_iff]

variable (ρ) in
/-- Passing to smooth vectors does not change the fixed vectors of an open subgroup.
No smoothness of the original representation or compactness of the subgroup is required. -/
def smoothVectorsInvariantsEquiv (U : OpenSubgroup G) :
    invariants (V := ρ.smoothVectors.toSubmodule)
      (ρ.smoothVectors.toRepresentation.comp U.toSubgroup.subtype) ≃ₗ[A]
      invariants (ρ.comp U.toSubgroup.subtype) where
  toFun f := ⟨f.val.val, fun u ↦ by
    simpa only [MonoidHom.comp_apply, Subrepresentation.coe_toRepresentation_apply] using
      congrArg Subtype.val (f.property u)⟩
  invFun f :=
    ⟨⟨f.val, mem_smoothVectors_iff_exists_openSubgroup_mem_invariants.mpr ⟨U, f.property⟩⟩,
      fun u ↦ Subtype.ext (by
        simpa only [MonoidHom.comp_apply, Subrepresentation.coe_toRepresentation_apply] using
          f.property u)⟩
  -- The smooth fixed vectors have an extra subtype layer recording smoothness.
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem smoothVectorsInvariantsEquiv_apply (U : OpenSubgroup G)
    (f : invariants (V := ρ.smoothVectors.toSubmodule)
      (ρ.smoothVectors.toRepresentation.comp U.toSubgroup.subtype)) :
    (ρ.smoothVectorsInvariantsEquiv U f).val = f.val.val := by
  simp [smoothVectorsInvariantsEquiv]

@[simp]
theorem smoothVectorsInvariantsEquiv_symm_apply (U : OpenSubgroup G)
    (f : invariants (ρ.comp U.toSubgroup.subtype)) :
    ((ρ.smoothVectorsInvariantsEquiv U).symm f).val.val = f.val := by
  simp [smoothVectorsInvariantsEquiv]

/-- As a set, `ρ.smoothVectors` is the union of the `U`-invariants `V^U` over all open subgroups
`U` of `G`. -/
theorem coe_smoothVectors_eq_iUnion_invariants (ρ : Representation A G V) :
    (ρ.smoothVectors : Set V) =
      ⋃ U : OpenSubgroup G, (invariants (ρ.comp U.toSubgroup.subtype) : Set V) := by
  ext v
  simp only [SetLike.mem_coe, mem_smoothVectors_iff_exists_openSubgroup_mem_invariants,
    Set.mem_iUnion]

/-- The underlying `A`-submodule of `ρ.smoothVectors` is the supremum of the invariants of all
open subgroups of `G`. -/
theorem toSubmodule_smoothVectors_eq_iSup_invariants (ρ : Representation A G V) :
    ρ.smoothVectors.toSubmodule =
      ⨆ U : OpenSubgroup G, invariants (ρ.comp U.toSubgroup.subtype) := by
  refine le_antisymm (fun v hv ↦ ?_) (iSup_le fun U v hv ↦ ?_)
  · obtain ⟨U, hU⟩ := mem_smoothVectors_iff_exists_openSubgroup_mem_invariants.mp hv
    exact Submodule.mem_iSup_of_mem U hU
  · exact mem_smoothVectors_iff_exists_openSubgroup_mem_invariants.mpr ⟨U, hv⟩

/-- For an open subgroup `U`, every vector of `V^U` is smooth. -/
theorem invariants_le_toSubmodule_smoothVectors {U : Subgroup G} (hU : IsOpen (U : Set G)) :
    invariants (ρ.comp U.subtype) ≤ ρ.smoothVectors.toSubmodule := fun _ hv ↦
  mem_smoothVectors_iff_exists_openSubgroup_mem_invariants.mpr ⟨⟨U, hU⟩, hv⟩

variable (ρ) in
/-- For an open subgroup `U`, the `U`-invariants of the smooth part of `ρ` are the `U`-invariants of
`ρ`, since every `U`-invariant vector is smooth. -/
noncomputable def invariantsSmoothVectorsEquiv {U : Subgroup G} (hU : IsOpen (U : Set G)) :
    invariants (ρ.smoothVectors.toRepresentation.comp U.subtype) ≃ₗ[A]
      invariants (ρ.comp U.subtype) where
  __ := ρ.smoothVectors.invariantsToRepresentationCompToInvariants U.subtype
  invFun v := ⟨⟨v.val, invariants_le_toSubmodule_smoothVectors hU v.property⟩,
    Subrepresentation.mem_invariants_toRepresentation_comp_iff.2 v.property⟩
  left_inv v := Subtype.ext <| Subtype.ext <|
    Subrepresentation.coe_invariantsToRepresentationCompToInvariants_apply _ _ v
  right_inv _ := Subtype.ext <|
    Subrepresentation.coe_invariantsToRepresentationCompToInvariants_apply _ _ _

/-- The isomorphism `invariantsSmoothVectorsEquiv` does not change the underlying vector. -/
@[simp]
theorem coe_invariantsSmoothVectorsEquiv_apply {U : Subgroup G} (hU : IsOpen (U : Set G))
    (v : invariants (ρ.smoothVectors.toRepresentation.comp U.subtype)) :
    (ρ.invariantsSmoothVectorsEquiv hU v : V) = v.val.val :=
  Subrepresentation.coe_invariantsToRepresentationCompToInvariants_apply _ _ _

/-- The inverse of `invariantsSmoothVectorsEquiv` does not change the underlying vector. -/
@[simp]
theorem coe_coe_invariantsSmoothVectorsEquiv_symm_apply {U : Subgroup G}
    (hU : IsOpen (U : Set G)) (v : invariants (ρ.comp U.subtype)) :
    ((ρ.invariantsSmoothVectorsEquiv hU).symm v : V) = v.val :=
  (rfl)

/-- If `ρ` is isomorphic to the smooth part of `τ`, then for an open subgroup `U` the map `ρ → τ`
restricts to a bijection between the `U`-invariants. -/
theorem Equiv.bijOn_invariants_of_isOpen {W : Type*} [AddCommGroup W] [Module A W]
    {τ : Representation A G W} (e : ρ.Equiv τ.smoothVectors.toRepresentation) {U : Subgroup G}
    (hU : IsOpen (U : Set G)) :
    Set.BijOn (τ.smoothVectors.subtype.comp e.toIntertwiningMap) (invariants (ρ.comp U.subtype))
      (invariants (τ.comp U.subtype)) :=
  IntertwiningMap.bijOn_invariants (Φ := τ.smoothVectors.subtype.comp e.toIntertwiningMap)
    (τ.smoothVectors.subtype_injective.comp (EquivLike.injective e)) fun w hw ↦
      ⟨e.symm ⟨w, invariants_le_toSubmodule_smoothVectors hU hw⟩, by simp⟩

variable (ρ) in
/-- Every vector of a smooth representation of a compact group is fixed by an open normal
subgroup, the normal core of its stabilizer. -/
theorem exists_openNormalSubgroup_mem_invariants [CompactSpace G] [IsSmooth ρ] (v : V) :
    ∃ N : OpenNormalSubgroup G, v ∈ invariants (ρ.comp N.toSubgroup.subtype) := by
  let U : OpenSubgroup G := ⟨ρ.stabilizer v, IsSmooth.isOpen_stabilizer v⟩
  have : U.toSubgroup.FiniteIndex := IsSmooth.finiteIndex_stabilizer v
  obtain ⟨N, hN, -⟩ := U.exists_openNormalSubgroup_le
  exact ⟨N, fun g ↦ mem_stabilizer.1 (hN g.property)⟩

section Irreducible

variable {k : Type*} [Field k] [Module k V] {ρ : Representation k G V}

/-- An irreducible representation is smooth as soon as one nonzero vector has an open stabilizer,
because the smooth vectors form a subrepresentation. -/
theorem IsIrreducible.isSmooth_of_isOpen_stabilizer (hρ : ρ.IsIrreducible) {v : V} (hv : v ≠ 0)
    (h : IsOpen (ρ.stabilizer v : Set G)) : ρ.IsSmooth := by
  refine smoothVectors_eq_top_iff.1 <| (hρ.eq_bot_or_eq_top _).resolve_left fun hbot ↦ hv ?_
  rw [← Subrepresentation.mem_bot (ρ := ρ), ← hbot]
  exact mem_smoothVectors_iff.2 h

/-- An irreducible representation with a nonzero vector fixed by an open subgroup is smooth. -/
theorem IsIrreducible.isSmooth_of_invariants_ne_bot (hρ : ρ.IsIrreducible) {U : Subgroup G}
    (hU : IsOpen (U : Set G)) (h : invariants (ρ.comp U.subtype) ≠ ⊥) : ρ.IsSmooth := by
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  exact hρ.isSmooth_of_isOpen_stabilizer hv0
    (Subgroup.isOpen_mono (mem_invariants_comp_subtype_iff.1 hv) hU)

end Irreducible

end TopologicalGroup

section LocallyProfinite

variable [TopologicalSpace G] [NonarchimedeanGroup G] [WeaklyLocallyCompactSpace G]

/-- In a weakly locally compact nonarchimedean group, `v ∈ V^∞` exactly when `v ∈ V^U` for some
compact open subgroup `U`. -/
theorem mem_smoothVectors_iff_exists_isCompact_openSubgroup_mem_invariants {v : V} :
    v ∈ ρ.smoothVectors ↔ ∃ U : OpenSubgroup G, IsCompact (U : Set G) ∧
        v ∈ invariants (ρ.comp U.toSubgroup.subtype) := by
  simp_rw [mem_smoothVectors_iff_exists_isCompact_openSubgroup,
    mem_invariants_comp_subtype_iff]

/-- For a locally profinite group, `V^∞ = ⋃ V^U`, the union of the invariants of the compact open
subgroups `U`. -/
theorem coe_smoothVectors_eq_biUnion_invariants_isCompact (ρ : Representation A G V) :
    (ρ.smoothVectors : Set V) =
      ⋃ (U : OpenSubgroup G) (_ : IsCompact (U : Set G)),
        (invariants (ρ.comp U.toSubgroup.subtype) : Set V) := by
  ext v
  simp only [SetLike.mem_coe, mem_smoothVectors_iff_exists_isCompact_openSubgroup_mem_invariants,
    Set.mem_iUnion, exists_prop]

/-- For a locally profinite group, the underlying `A`-submodule of `V^∞` is the supremum of the
invariants of the compact open subgroups `U`. -/
theorem toSubmodule_smoothVectors_eq_biSup_invariants_isCompact (ρ : Representation A G V) :
    ρ.smoothVectors.toSubmodule =
      ⨆ (U : OpenSubgroup G) (_ : IsCompact (U : Set G)),
        invariants (ρ.comp U.toSubgroup.subtype) :=
  toSubmodule_smoothVectors_eq_biSup_invariants (U := fun H : OpenSubgroup G ↦ H.toSubgroup)
    NonarchimedeanGroup.nhds_one_hasBasis_isCompact_openSubgroup

/-- For a locally profinite group, a representation is smooth exactly when `V = ⋃ V^U`, the
union of the invariants of the compact open subgroups `U`. -/
theorem isSmooth_iff_biUnion_invariants_isCompact_eq_univ :
    IsSmooth ρ ↔
      ⋃ (U : OpenSubgroup G) (_ : IsCompact (U : Set G)),
        (invariants (ρ.comp U.toSubgroup.subtype) : Set V) = univ := by
  simp only [← coe_smoothVectors_eq_biUnion_invariants_isCompact,
    isSmooth_iff_forall_mem_smoothVectors, eq_univ_iff_forall, SetLike.mem_coe]

/-- For a locally profinite group, `⨆ U, V^U = ⊤` over compact open subgroups `U` if and only if
`ρ` is smooth. -/
theorem biSup_invariants_isCompact_eq_top_iff_isSmooth (ρ : Representation A G V) :
    ⨆ (U : OpenSubgroup G) (_ : IsCompact (U : Set G)),
      invariants (ρ.comp U.toSubgroup.subtype) = ⊤ ↔ IsSmooth ρ :=
  biSup_invariants_eq_top_iff_isSmooth (U := fun H : OpenSubgroup G ↦ H.toSubgroup)
    NonarchimedeanGroup.nhds_one_hasBasis_isCompact_openSubgroup

end LocallyProfinite

end Invariants

/-! ### Quotients -/

section Quotient

variable {A G V : Type*} [Ring A] [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
  [AddCommGroup V] [Module A V] {ρ : Representation A G V}

/-- A quotient of a smooth representation by an invariant submodule is smooth. -/
instance [IsSmooth ρ] (W : Submodule A V) (le_comap : ∀ g, W ≤ W.comap (ρ g)) :
    IsSmooth (ρ.quotient W le_comap) :=
  IsSmooth.of_surjective (Rep.mkQ (Rep.of ρ) W le_comap).hom W.mkQ_surjective

/-- The quotient of a smooth representation by a subrepresentation is smooth. -/
instance [IsSmooth ρ] (ρ' : Subrepresentation ρ) : IsSmooth ρ'.quotient :=
  inferInstanceAs (IsSmooth (ρ.quotient _ _))

/-- The reduction modulo an ideal of a smooth representation is smooth. -/
instance {A V : Type*} [CommRing A] [AddCommGroup V] [Module A V] (ρ : Representation A G V)
    (I : Ideal A) [IsSmooth ρ] : IsSmooth (ρ.quotientSMulTop I) := by
  rw [quotientSMulTop_def]
  infer_instance

end Quotient

/-! ### Permutation, regular, and infinite-product representations -/

section OfMulAction

variable {X : Type*} [MulAction G X]

/-- The permutation representation on `A[X]` is smooth when every point of `X` has an open
stabilizer. -/
theorem isSmooth_ofMulAction [SeparatelyContinuousMul G]
    (h : ∀ x : X, IsOpen (MulAction.stabilizer G x : Set G)) : IsSmooth (ofMulAction A G X) := by
  rw [isSmooth_iff_forall_mem_smoothVectors]
  intro f
  induction f using MonoidAlgebra.induction_linear with
  | zero => exact (ofMulAction A G X).smoothVectors.toSubmodule.zero_mem
  | add u w hu hw => exact (ofMulAction A G X).smoothVectors.toSubmodule.add_mem hu hw
  | single x r => exact Subgroup.isOpen_mono (le_stabilizer_ofMulAction_single x r) (h x)

/-- Over a nontrivial semiring, the permutation representation on `A[X]` is smooth exactly when
every point of `X` has an open stabilizer. -/
theorem isSmooth_ofMulAction_iff [SeparatelyContinuousMul G] [Nontrivial A] :
    IsSmooth (ofMulAction A G X) ↔ ∀ x : X, IsOpen (MulAction.stabilizer G x : Set G) :=
  ⟨fun _ x ↦ stabilizer_ofMulAction_single (A := A) (G := G) x one_ne_zero ▸
    IsSmooth.isOpen_stabilizer _, isSmooth_ofMulAction⟩

/-- The permutation representation on a discrete set with a continuous action is smooth; for
instance `A[G ⧸ U]` for an open subgroup `U`. -/
instance [SeparatelyContinuousMul G] [TopologicalSpace X] [DiscreteTopology X]
    [ContinuousSMul G X] : IsSmooth (ofMulAction A G X) :=
  isSmooth_ofMulAction (stabilizer_isOpen G)

/-- The permutation representation `A[G ⧸ U]` on the cosets of an open subgroup is smooth: the
stabilizer of the coset `g U` is the open subgroup `g U g⁻¹`. Unlike the instance for discrete
`G`-sets with a continuous action, this needs only separately continuous multiplication. -/
instance isSmooth_ofMulAction_quotient [SeparatelyContinuousMul G] (U : OpenSubgroup G) :
    IsSmooth (ofMulAction A G (G ⧸ (U : Subgroup G))) :=
  isSmooth_ofMulAction U.isOpen_stabilizer_quotient

/-- Over a nontrivial semiring, the left regular representation on `A[G]` is smooth exactly when
`G` is discrete. -/
theorem isSmooth_leftRegular_iff [SeparatelyContinuousMul G] [Nontrivial A] :
    IsSmooth (leftRegular A G) ↔ DiscreteTopology G := by
  simp [isSmooth_ofMulAction_iff, discreteTopology_iff_isOpen_singleton_one]

/-- For a `T₁` group that is not discrete, the left regular representation on `A[G]` has no
nonzero smooth vector. -/
theorem smoothVectors_leftRegular_eq_bot [SeparatelyContinuousMul G] [T1Space G]
    (hG : ¬ DiscreteTopology G) : (leftRegular A G).smoothVectors = ⊥ := by
  -- A nonzero `f` with open stabilizer `H` would make `H` finite, and a finite open subgroup of a
  -- `T₁` group makes `{1}` open.
  refine eq_bot_iff.2 fun f hf ↦ ?_
  rw [Subrepresentation.mem_bot]
  by_contra hf0
  set H := (leftRegular A G).stabilizer f
  have hfin : (H : Set G).Finite := finite_stabilizer_leftRegular hf0
  exact hG (discreteTopology_of_isOpen_singleton_one
    (isOpen_singleton_of_finite_mem_nhds 1 ((mem_smoothVectors_iff.1 hf).mem_nhds H.one_mem) hfin))

/-- In a product `∏ i, A[G ⧸ H i]` of coset permutation representations over a nontrivial semiring
`A`, if `⨅ i, H i` is not open in `G`, then the family of basepoints
`fun i ↦ single ↑1 1` is not a smooth vector. -/
theorem notMem_smoothVectors_pi_ofMulAction_quotient [Nontrivial A] [SeparatelyContinuousMul G]
    {ι : Type*} {H : ι → Subgroup G}
    (hH : ¬ IsOpen (((⨅ i, H i : Subgroup G) : Set G))) :
    (fun i ↦ MonoidAlgebra.single ((1 : G) : G ⧸ H i) 1) ∉
      (Representation.pi fun i ↦ ofMulAction A G (G ⧸ H i)).smoothVectors := by
  simpa [mem_smoothVectors_iff, stabilizer_pi_ofMulAction_quotient_basepoint] using hH

/-- In a product `∏ i, A[G ⧸ H i]` of coset permutation representations over a nontrivial semiring
`A`, if `⨅ i, H i` is not open in `G`, then the product representation is not smooth. -/
theorem not_isSmooth_pi_ofMulAction_quotient [Nontrivial A] {ι : Type*} {H : ι → Subgroup G}
    (hH : ¬ IsOpen (((⨅ i, H i : Subgroup G) : Set G))) :
    ¬ IsSmooth (Representation.pi fun i ↦ ofMulAction A G (G ⧸ H i)) := fun h ↦
  hH (stabilizer_pi_ofMulAction_quotient_basepoint (A := A) H ▸ h.isOpen_stabilizer _)

end OfMulAction

end Representation
