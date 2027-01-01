/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.UniversalEnveloping.InfinitesimalCharacter.Basic
public import TauCeti.RepresentationTheory.GKModule.CommutingAction.CenterFinite
public import TauCeti.RepresentationTheory.GKModule.CommutingAction.Constituent
public import TauCeti.RepresentationTheory.GKModule.CommutingAction.Multiplicity
public import TauCeti.Topology.Algebra.Group.Profinite.UnitProOrder
public import Mathlib.Topology.Algebra.Nonarchimedean.Basic
import TauCeti.RepresentationTheory.Admissible.Quotient
import TauCeti.RepresentationTheory.GKModule.Subquotient
import TauCeti.RepresentationTheory.Smooth.Averaging

/-!
# Finite multiplicities from fixed-type finiteness

Let `M` be a `(𝔤, K)`-module with a commuting action `A` of a topological group `G`, and let `Z` be
the centre of `U(𝔤)`. The space of automorphic forms on a reductive group is not admissible in
general: at a fixed level a single `K`-type can occur in it with infinite multiplicity. What is
finite-dimensional is the part of a fixed `K`-type, a fixed level and a fixed ideal of finite
codimension in `Z`. This file takes that property as a predicate on `A` and deduces that an
irreducible module `B` occurs in `A` with finite multiplicity if it has a nonzero vector of compact
open level whose `K`-orbit is killed by an ideal of finite codimension in `Z`.

Indeed, a joint intertwiner from an irreducible `B` to `A` is determined by its value at one nonzero
vector `w`. If `w` is fixed by a compact open subgroup and its `K`-orbit is killed by an ideal of
finite codimension in `Z`, then so is its image, and the finiteness of the fixed types bounds the
dimension of the space of such maps. This step holds for every topological group `G`.

Such a vector exists in two cases, for `G` nonarchimedean and locally compact, as the finite adelic
group is. The first is that `B` is admissible and `K` commutes with `Z`, since `Z` then acts on `B`
through a finite-dimensional quotient. The second is that `B` embeds in `A`, where `A` is smooth and
all its vectors are finite under `Z`, since `B` then has the same properties; if `B` does not embed
in `A`, its multiplicity is zero. The condition on `G` is used because a vector with an open
stabilizer is then fixed by a compact open subgroup, so a nonzero smooth action has nonzero vectors
at some compact open level. Without such subgroups the conditions at compact open levels are empty.
If `A` itself is admissible, no ideal of `Z` is needed, for the same `G`: each `K`-type has finite
multiplicity at each compact open level. No assumption that the field is algebraically closed is
used.

## Main definitions

* `TauCeti.GKModule.CommutingAction.fixedTypeHom A σ J I`: the `K`-maps from `σ` to the vectors of
  `A` fixed by `J` and killed by the ideal `I` of `Z`.
* `TauCeti.GKModule.CommutingAction.HasFiniteFixedTypes A`: these spaces are finite-dimensional for
  every irreducible `σ`, compact open `J` and ideal `I` of finite codimension.

## Main statements

* `TauCeti.GKModule.CommutingAction.IsAdmissible.hasFiniteFixedTypes`: an admissible action has
  finite fixed types.
* `TauCeti.GKModule.CommutingAction.HasFiniteFixedTypes.finiteDimensional_of_finiteDimensional`: the
  definition asks for finiteness at the irreducible `σ`, and it follows for all finite-dimensional
  ones.
* `TauCeti.GKModule.CommutingAction.IsIrreducible.finiteDimensional_quotient_ker_centralAction`: the
  annihilator in `Z` of an irreducible admissible action has finite codimension, when `K` commutes
  with `Z` and `G` is nonarchimedean and locally compact.
* `TauCeti.GKModule.CommutingAction.HasFiniteFixedTypes.multiplicity_lt_top_of_mem_killedInvariants`:
  an irreducible action has finite multiplicity in an action with finite fixed types, if it has a
  nonzero vector of compact open level whose `K`-orbit is killed by an ideal of finite codimension.
* `TauCeti.GKModule.CommutingAction.HasFiniteFixedTypes.multiplicity_lt_top`: an irreducible
  admissible action has finite multiplicity in an action with finite fixed types, when `K` commutes
  with `Z` on it and `G` is nonarchimedean and locally compact.
* `TauCeti.GKModule.CommutingAction.HasFiniteFixedTypes.multiplicity_lt_top_of_forall_isCenterFinite`:
  the same for a smooth ambient action all of whose vectors are finite under `Z`, with `G` as before
  but without admissibility of the irreducible action or commutation of `K` with `Z`.
* `TauCeti.GKModule.CommutingAction.IsAdmissible.multiplicity_lt_top`: an irreducible action has
  finite multiplicity in an admissible one, when `G` is nonarchimedean and locally compact.
* `TauCeti.GKModule.CommutingAction.invariantsMap_surjective`: taking the vectors fixed by a compact
  subgroup of invertible pro-order preserves surjections out of smooth actions.
* `TauCeti.GKModule.CommutingAction.exists_mem_fixedTypeHom_comp_eq_of_surjective`: maps of a fixed
  type and such a level lift through these surjections, when `K` acts semisimply.
* `TauCeti.GKModule.CommutingAction.IsAdmissible.exists_minimal_isSubquotientOf`: an irreducible
  subquotient of an admissible action occurs in a minimal stable submodule, when `K` acts
  semisimply and `G` has arbitrarily small compact open subgroups of invertible pro-order.

## References

* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations* (1979),
  §4.3 (i), p. 195, for the finiteness at a fixed type, and §4.6, p. 196.
-/

public section

namespace TauCeti.GKModule.CommutingAction

open Representation _root_.TauCeti.UniversalEnvelopingAlgebra

variable {k 𝔤 K : Type*} [Field k] [LieRing 𝔤] [LieAlgebra k 𝔤] [Monoid K]
  {Ad : Representation k K 𝔤} [IsLieAction Ad]
  {V : Type*} [AddCommGroup V] [Module k V] [LieRingModule 𝔤 V] [LieModule k 𝔤 V]
  {W : Type*} [AddCommGroup W] [Module k W] [LieRingModule 𝔤 W] [LieModule k 𝔤 W]
  {S : Type*} [AddCommGroup S] [Module k S] {T : Type*} [AddCommGroup T] [Module k T]
  {M : GKModule Ad V} {N : GKModule Ad W} {G : Type*}

local notation "Z" => Subalgebra.center k (UniversalEnvelopingAlgebra k 𝔤)

/-! ### The centre of the enveloping algebra -/

section Center

variable [Monoid G] {B : CommutingAction N G}

/-- A central element commuting with `K` that kills a nonzero vector of an irreducible action acts
by zero. -/
theorem IsIrreducible.centralAction_eq_zero (hB : B.IsIrreducible) {z : Z}
    (hz : ∀ (a : K) (w : W), N.ρ a (centralAction k 𝔤 W z w) = centralAction k 𝔤 W z (N.ρ a w))
    {w : W} (hw : w ≠ 0) (h : centralAction k 𝔤 W z w = 0) : centralAction k 𝔤 W z = 0 := by
  let f : B.jointHom B :=
    ⟨{ centralAction k 𝔤 W z with map_lie' := centralAction_lie z _ _ },
      mem_jointHom.2 ⟨fun a v ↦ (hz a v).symm, fun g v ↦ (B.map_centralAction g z v).symm⟩⟩
  have hf : f = 0 := hB.jointHom_eq_zero f hw h
  exact LinearMap.ext fun v ↦ by simpa [f] using congr(($hf : W →ₗ⁅k,𝔤⁆ W) v)

end Center

section Group

variable [Group G]

/-! ### The maps of a fixed type, level and central ideal -/

/-- The `K`-maps from `σ` to `A` whose image is fixed by the subgroup `J` of `G` and killed by the
ideal `I` of the centre of the enveloping algebra. -/
def fixedTypeHom (A : CommutingAction M G) (σ : Representation k K S) (J : Subgroup G)
    (I : Ideal Z) : Submodule k (IntertwiningMap σ M.ρ) where
  carrier := {f | ∀ s, f s ∈ A.invariants J ∧ ∀ z ∈ I, centralAction k 𝔤 V z (f s) = 0}
  add_mem' {f f'} hf hf' s := by
    rw [IntertwiningMap.coe_add, Pi.add_apply]
    exact ⟨(A.invariants J).toLieSubmodule.add_mem (hf s).1 (hf' s).1, fun z hz ↦ by
      rw [map_add, (hf s).2 z hz, (hf' s).2 z hz, add_zero]⟩
  zero_mem' s := by
    rw [IntertwiningMap.coe_zero, Pi.zero_apply]
    exact ⟨(A.invariants J).toLieSubmodule.zero_mem, fun z _ ↦ map_zero _⟩
  smul_mem' c f hf s := by
    rw [IntertwiningMap.smul_apply]
    exact ⟨(A.invariants J).toLieSubmodule.smul_mem c (hf s).1, fun z hz ↦ by
      rw [map_smul, (hf s).2 z hz, smul_zero]⟩

variable {A : CommutingAction M G} {B : CommutingAction N G}

@[simp]
theorem mem_fixedTypeHom {σ : Representation k K S} {J : Subgroup G} {I : Ideal Z}
    {f : IntertwiningMap σ M.ρ} :
    f ∈ A.fixedTypeHom σ J I ↔
      ∀ s, f s ∈ A.invariants J ∧ ∀ z ∈ I, centralAction k 𝔤 V z (f s) = 0 :=
  Iff.rfl

/-- A `K`-map has level `J` and is killed by `I` exactly when its values lie in the largest
`K`-stable space of vectors with these two properties. -/
theorem mem_fixedTypeHom_iff_forall_mem_killedInvariants {σ : Representation k K S}
    {J : Subgroup G} {I : Ideal Z} {f : IntertwiningMap σ M.ρ} :
    f ∈ A.fixedTypeHom σ J I ↔ ∀ s, f s ∈ A.killedInvariants J I := by
  refine mem_fixedTypeHom.trans ⟨fun h s ↦ mem_killedInvariants.2 ⟨(h s).1, fun z hz a ↦ ?_⟩,
    fun h s ↦ ⟨(mem_killedInvariants.1 (h s)).1,
      fun _ ↦ centralAction_eq_zero_of_mem_killedInvariants (h s)⟩⟩
  rw [← IntertwiningMap.isIntertwining]
  exact (h _).2 z hz

/-- If `v` is fixed by `J` and its `K`-orbit is killed by `I`, the inclusion of the span of the
orbit is a map of level `J` killed by `I`. -/
theorem subtype_cyclicSubrepresentation_mem_fixedTypeHom {J : Subgroup G} {I : Ideal Z} {v : V}
    (hv : v ∈ A.killedInvariants J I) :
    (cyclicSubrepresentation M.ρ v).subtype ∈ A.fixedTypeHom _ J I :=
  mem_fixedTypeHom_iff_forall_mem_killedInvariants.2 fun s ↦ by
    rw [Subrepresentation.coe_subtype]
    exact cyclicSubrepresentation_le_iff.2 hv s.property

/-- Shrinking the level and the central ideal enlarges the space of maps. -/
theorem fixedTypeHom_anti {σ : Representation k K S} {J J' : Subgroup G} {I I' : Ideal Z}
    (hJ : J' ≤ J) (hI : I' ≤ I) : A.fixedTypeHom σ J I ≤ A.fixedTypeHom σ J' I' := fun _ hf s ↦
  ⟨A.mem_invariants.2 fun g ↦ A.mem_invariants.1 (hf s).1 ⟨g, hJ g.property⟩,
    fun z hz ↦ (hf s).2 z (hI hz)⟩

/-- Composition with a `K`-map `e : N → M` that commutes with `J` and with `I` keeps the level and
the central ideal. The map need not commute with `𝔤` or with all of `G`. -/
theorem comp_mem_fixedTypeHom_of_commute {σ : Representation k K S} {J : Subgroup G} {I : Ideal Z}
    {e : IntertwiningMap N.ρ M.ρ} (hJ : ∀ g ∈ J, ∀ w, e (B.ρ g w) = A.ρ g (e w))
    (hZ : ∀ z ∈ I, ∀ w, e (centralAction k 𝔤 W z w) = centralAction k 𝔤 V z (e w))
    {f : IntertwiningMap σ N.ρ} (hf : f ∈ B.fixedTypeHom σ J I) :
    e.comp f ∈ A.fixedTypeHom σ J I := by
  refine mem_fixedTypeHom.2 fun s ↦ ?_
  obtain ⟨hs, hs'⟩ := mem_fixedTypeHom.1 hf s
  rw [IntertwiningMap.comp_apply]
  exact ⟨A.mem_invariants.2 fun g ↦ by rw [← hJ g g.property, B.mem_invariants.1 hs g],
    fun z hz ↦ by rw [← hZ z hz, hs' z hz, map_zero]⟩

/-- Composition with a joint intertwiner `q : B → A` keeps the level and the central ideal. -/
theorem comp_mem_fixedTypeHom {σ : Representation k K S} {J : Subgroup G} {I : Ideal Z}
    {q : N.Hom M} (hq : B.ρ.IsIntertwiningMap A.ρ q.toLieModuleHom.toLinearMap)
    {f : IntertwiningMap σ N.ρ} (hf : f ∈ B.fixedTypeHom σ J I) :
    q.toIntertwiningMap.comp f ∈ A.fixedTypeHom σ J I :=
  comp_mem_fixedTypeHom_of_commute
    (fun g _ w ↦ by simpa using hq.isIntertwining_gkModuleHom g w)
    (fun z _ w ↦ by simpa only [Hom.coe_toIntertwiningMap, Hom.coe_toLieModuleHom] using
      UniversalEnvelopingAlgebra.map_centralAction q.toLieModuleHom z w)
    hf

/-- Finiteness for a type passes to the types that receive a surjection from it. -/
theorem finiteDimensional_fixedTypeHom_of_surjective {σ : Representation k K S}
    {τ : Representation k K T} {J : Subgroup G} {I : Ideal Z} (e : IntertwiningMap σ τ)
    (he : Function.Surjective e) [FiniteDimensional k (A.fixedTypeHom σ J I)] :
    FiniteDimensional k (A.fixedTypeHom τ J I) := by
  let r : A.fixedTypeHom τ J I →ₗ[k] A.fixedTypeHom σ J I :=
    ((IntertwiningMap.llcomp σ τ M.ρ).flip e).restrict fun f hf ↦ mem_fixedTypeHom.2 fun s ↦ by
      rw [LinearMap.flip_apply, ← IntertwiningMap.comp_def, IntertwiningMap.comp_apply]
      exact mem_fixedTypeHom.1 hf (e s)
  have hr (f : A.fixedTypeHom τ J I) (s : S) :
      (r f : IntertwiningMap σ M.ρ) s = (f : IntertwiningMap τ M.ρ) (e s) := by
    simp [r, ← IntertwiningMap.comp_def]
  refine Module.Finite.of_injective r fun f f' h ↦ Subtype.ext <| DFunLike.ext _ _ <|
    he.forall.2 fun s ↦ ?_
  rw [← hr, ← hr, h]

/-- A joint embedding into the ambient action reflects finiteness at a fixed type. -/
theorem finiteDimensional_fixedTypeHom_of_injective {σ : Representation k K S} {J : Subgroup G}
    {I : Ideal Z} (q : N.Hom M) (hq : B.ρ.IsIntertwiningMap A.ρ q.toLieModuleHom.toLinearMap)
    (hi : Function.Injective q) [FiniteDimensional k (A.fixedTypeHom σ J I)] :
    FiniteDimensional k (B.fixedTypeHom σ J I) := by
  let r : B.fixedTypeHom σ J I →ₗ[k] A.fixedTypeHom σ J I :=
    (IntertwiningMap.llcomp σ N.ρ M.ρ q.toIntertwiningMap).restrict fun f hf ↦ by
      rw [← IntertwiningMap.comp_def]
      exact comp_mem_fixedTypeHom hq hf
  have hr (f : B.fixedTypeHom σ J I) (s : S) :
      (r f : IntertwiningMap σ M.ρ) s = q ((f : IntertwiningMap σ N.ρ) s) := by
    simp [r, ← IntertwiningMap.comp_def]
  refine Module.Finite.of_injective r fun f f' h ↦ Subtype.ext <| DFunLike.ext _ _ fun s ↦ hi ?_
  rw [← hr, ← hr, h]

/-- The space of maps from `σ` of a given level and central ideal is finite-dimensional if their
values lie in a subrepresentation `P` of the action of `K` such that the `K`-maps from `σ` to `P`
form a finite-dimensional space. -/
theorem finiteDimensional_fixedTypeHom_of_forall_mem {σ : Representation k K S} {J : Subgroup G}
    {I : Ideal Z} (P : Subrepresentation M.ρ) (hP : ∀ f ∈ A.fixedTypeHom σ J I, ∀ s, f s ∈ P)
    [FiniteDimensional k (IntertwiningMap σ P.toRepresentation)] :
    FiniteDimensional k (A.fixedTypeHom σ J I) := by
  let r : A.fixedTypeHom σ J I →ₗ[k] IntertwiningMap σ P.toRepresentation :=
    { toFun f := f.val.codRestrict P (hP f f.property)
      map_add' f f' := by ext s; simp
      map_smul' c f := by ext s; simp }
  have hr (f : A.fixedTypeHom σ J I) (s : S) : (r f s : V) = (f : IntertwiningMap σ M.ρ) s :=
    IntertwiningMap.codRestrict_apply_coe _ _ _ s
  refine Module.Finite.of_injective r fun f f' h ↦ Subtype.ext <| DFunLike.ext _ _ fun s ↦ ?_
  rw [← hr, ← hr, h]

/-- **Restriction to a fixed type.** A joint intertwiner out of an irreducible `B` is determined by
its composite with a nonzero `K`-map `j` from `σ` to the vectors of `B` fixed by `J` and killed by
`I`. So the joint intertwiners from `B` to `A` form a finite-dimensional space as soon as the
`K`-maps from `σ` to the vectors of `A` fixed by `J` and killed by `I` do. -/
theorem IsIrreducible.finiteDimensional_jointHom (hB : B.IsIrreducible)
    {σ : Representation k K S} {J : Subgroup G} {I : Ideal Z} {j : IntertwiningMap σ N.ρ}
    (hj : j ∈ B.fixedTypeHom σ J I) (hj0 : j ≠ 0) [FiniteDimensional k (A.fixedTypeHom σ J I)] :
    FiniteDimensional k (B.jointHom A) := by
  obtain ⟨s, hs⟩ : ∃ s, j s ≠ 0 := by
    by_contra! h
    exact hj0 (DFunLike.ext _ _ h)
  let r : B.jointHom A →ₗ[k] A.fixedTypeHom σ J I :=
    { toFun f := ⟨(jointHom.toHom f).toIntertwiningMap.comp j,
        comp_mem_fixedTypeHom (jointHom.isIntertwiningMap_toHom f) hj⟩
      map_add' f f' := by ext s; simp
      map_smul' c f := by ext s; simp }
  refine Module.Finite.of_injective r ((injective_iff_map_eq_zero r).2 fun f hf ↦ ?_)
  exact hB.jointHom_eq_zero f hs (by simpa [r] using congr(($hf : IntertwiningMap σ M.ρ) s))

variable [TopologicalSpace G]

/-! ### Finiteness at every fixed type -/

/-- `A` **has finite fixed types** when, for every irreducible representation `σ` of `K`, every
compact open subgroup `J` of `G` and every ideal `I` of finite codimension in the centre of the
enveloping algebra, the `K`-maps from `σ` to the vectors fixed by `J` and killed by `I` form a
finite-dimensional space. As for `Representation.HasFiniteMultiplicities`, it is enough to ask this
of the irreducible subrepresentations `σ` of `M`;
`TauCeti.GKModule.CommutingAction.HasFiniteFixedTypes.finiteDimensional` gives it for all `σ`. -/
def HasFiniteFixedTypes (A : CommutingAction M G) : Prop :=
  ∀ U : Subrepresentation M.ρ, U.toRepresentation.IsIrreducible →
    ∀ J : OpenSubgroup G, IsCompact (J : Set G) → ∀ I : Ideal Z, FiniteDimensional k (Z ⧸ I) →
      FiniteDimensional k (A.fixedTypeHom U.toRepresentation J.toSubgroup I)

theorem hasFiniteFixedTypes_iff :
    A.HasFiniteFixedTypes ↔ ∀ U : Subrepresentation M.ρ, U.toRepresentation.IsIrreducible →
      ∀ J : OpenSubgroup G, IsCompact (J : Set G) → ∀ I : Ideal Z, FiniteDimensional k (Z ⧸ I) →
        FiniteDimensional k (A.fixedTypeHom U.toRepresentation J.toSubgroup I) :=
  Iff.rfl

/-- In an action with finite fixed types, the maps of a fixed level and central ideal from any
irreducible representation of `K`, in any universe, form a finite-dimensional space. -/
theorem HasFiniteFixedTypes.finiteDimensional (hA : A.HasFiniteFixedTypes)
    (σ : Representation k K S) [hσ : σ.IsIrreducible] (J : OpenSubgroup G)
    (hJ : IsCompact (J : Set G)) (I : Ideal Z) [hI : FiniteDimensional k (Z ⧸ I)] :
    FiniteDimensional k (A.fixedTypeHom σ J.toSubgroup I) := by
  obtain h | h := subsingleton_or_nontrivial (IntertwiningMap σ M.ρ)
  · infer_instance
  obtain ⟨f, hf⟩ := exists_ne (0 : IntertwiningMap σ M.ρ)
  have hinj : Function.Injective f := (IsIrreducible.injective_or_eq_zero f).resolve_right hf
  let e := f.equivOfRange hinj f.range_toSubmodule.symm
  have := hA f.range (e.isIrreducible hσ) J hJ I hI
  exact finiteDimensional_fixedTypeHom_of_surjective e.symm.toIntertwiningMap e.symm.surjective

/-- In an action with finite fixed types, the vectors of a compact open level that are killed by an
ideal of finite codimension in the centre have finite multiplicities for `K`. -/
theorem HasFiniteFixedTypes.hasFiniteMultiplicities_killedInvariants (hA : A.HasFiniteFixedTypes)
    (J : OpenSubgroup G) (hJ : IsCompact (J : Set G)) (I : Ideal Z)
    [FiniteDimensional k (Z ⧸ I)] :
    (A.killedInvariants J.toSubgroup I).toRepresentation.HasFiniteMultiplicities := by
  refine (hasFiniteMultiplicities_iff _).2 fun U hU ↦ ?_
  let P := A.killedInvariants J.toSubgroup I
  have := hA.finiteDimensional U.toRepresentation J hJ I
  let r : IntertwiningMap U.toRepresentation P.toRepresentation →ₗ[k]
      A.fixedTypeHom U.toRepresentation J.toSubgroup I :=
    (IntertwiningMap.llcomp U.toRepresentation P.toRepresentation M.ρ P.subtype).codRestrict _
      fun f ↦ mem_fixedTypeHom_iff_forall_mem_killedInvariants.2 fun s ↦ by
        rw [← IntertwiningMap.comp_def, IntertwiningMap.comp_apply, Subrepresentation.coe_subtype]
        exact (f s).property
  have hr (f : IntertwiningMap U.toRepresentation P.toRepresentation) (s : U.toSubmodule) :
      (r f : IntertwiningMap U.toRepresentation M.ρ) s = (f s : V) := by
    simp [r, ← IntertwiningMap.comp_def]
  refine Module.Finite.of_injective r fun f f' h ↦ DFunLike.ext _ _ fun s ↦ Subtype.ext ?_
  rw [← hr, ← hr, h]

/-- In an action with finite fixed types, the maps of a fixed level and central ideal from any
finite-dimensional representation of `K` form a finite-dimensional space. -/
theorem HasFiniteFixedTypes.finiteDimensional_of_finiteDimensional (hA : A.HasFiniteFixedTypes)
    [FiniteDimensional k S] (σ : Representation k K S) (J : OpenSubgroup G)
    (hJ : IsCompact (J : Set G)) (I : Ideal Z) [FiniteDimensional k (Z ⧸ I)] :
    FiniteDimensional k (A.fixedTypeHom σ J.toSubgroup I) := by
  have h := hA.hasFiniteMultiplicities_killedInvariants J hJ I
  have := h.finiteDimensional_of_finiteDimensional σ
  exact finiteDimensional_fixedTypeHom_of_forall_mem (A.killedInvariants J.toSubgroup I)
    fun f ↦ mem_fixedTypeHom_iff_forall_mem_killedInvariants.1

/-- A joint embedding into an action with finite fixed types gives finite fixed types. -/
theorem HasFiniteFixedTypes.of_injective (hA : A.HasFiniteFixedTypes) (q : N.Hom M)
    (hq : B.ρ.IsIntertwiningMap A.ρ q.toLieModuleHom.toLinearMap) (hi : Function.Injective q) :
    B.HasFiniteFixedTypes := fun U _ J hJ I _ ↦
  have := hA.finiteDimensional U.toRepresentation J hJ I
  finiteDimensional_fixedTypeHom_of_injective q hq hi

/-- A stable submodule of an action with finite fixed types has finite fixed types. -/
theorem HasFiniteFixedTypes.submodule (hA : A.HasFiniteFixedTypes) (U : GKSubmodule M)
    (hU : A.IsStable U) : (A.submodule U hU).HasFiniteFixedTypes :=
  hA.of_injective U.incl (A.isIntertwiningMap_incl U hU) U.incl_injective

/-- In an admissible action the maps from an irreducible representation of `K` to the vectors of a
compact open level form a finite-dimensional space, without any condition on the centre. -/
theorem IsAdmissible.finiteDimensional_fixedTypeHom (hA : A.IsAdmissible)
    (σ : Representation k K S) [σ.IsIrreducible] (J : OpenSubgroup G)
    (hJ : IsCompact (J : Set G)) (I : Ideal Z) :
    FiniteDimensional k (A.fixedTypeHom σ J.toSubgroup I) := by
  have := ((M.hasFiniteMultiplicities_submodule_iff (A.invariants J.toSubgroup)).1
    (hA.hasFiniteMultiplicities_invariants J hJ)).finiteDimensional σ
  exact finiteDimensional_fixedTypeHom_of_forall_mem (A.invariants J.toSubgroup).toSubrepresentation
    fun f hf s ↦ GKSubmodule.mem_toSubrepresentation.2 (mem_fixedTypeHom.1 hf s).1

/-- An admissible action has finite fixed types. -/
theorem IsAdmissible.hasFiniteFixedTypes (hA : A.IsAdmissible) : A.HasFiniteFixedTypes :=
  fun U _ J hJ I _ ↦ hA.finiteDimensional_fixedTypeHom U.toRepresentation J hJ I

/-! ### Finite multiplicities -/

/-- When `G` is nonarchimedean and locally compact, a nonzero smooth action has a nonzero vector
fixed by a compact open subgroup `J`, so some irreducible subrepresentation `U` of the action of `K`
consists of `J`-fixed vectors. -/
theorem exists_isIrreducible_subtype_mem_fixedTypeHom [NonarchimedeanGroup G]
    [WeaklyLocallyCompactSpace G] [Nontrivial W] (B : CommutingAction N G) [B.ρ.IsSmooth] :
    ∃ J : OpenSubgroup G, IsCompact (J : Set G) ∧ ∃ U : Subrepresentation N.ρ,
      U.toRepresentation.IsIrreducible ∧ U.subtype ≠ 0 ∧
        U.subtype ∈ B.fixedTypeHom U.toRepresentation J.toSubgroup ⊥ := by
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  obtain ⟨J, hJ, hJw⟩ := isSmooth_iff_exists_isCompact_openSubgroup.1 ‹B.ρ.IsSmooth› w
  obtain ⟨F, hF, hwF⟩ := (N.ρ.isGFinite_iff_exists_subrepresentation w).1 (N.isGFinite w)
  let P := (B.invariants J.toSubgroup).toSubrepresentation
  have hwP : w ∈ P :=
    GKSubmodule.mem_toSubrepresentation.2 (B.mem_invariants.2 fun g ↦ hJw g.property)
  have : FiniteDimensional k (P ⊓ F).toSubmodule := by
    rw [Subrepresentation.toSubmodule_inf]
    infer_instance
  have hwPF : w ∈ P ⊓ F := by
    rw [← SetLike.mem_coe, Subrepresentation.coe_inf]
    exact ⟨hwP, hwF⟩
  obtain ⟨U, hUP, hU⟩ := exists_isAtom_le fun h : P ⊓ F = ⊥ ↦
    hw (Subrepresentation.mem_bot.1 (h ▸ hwPF))
  refine ⟨J, hJ, U, isIrreducible_toRepresentation_of_isAtom hU,
    (Subrepresentation.subtype_eq_zero_iff U).not.2 hU.1, mem_fixedTypeHom.2 fun u ↦ ⟨?_, ?_⟩⟩
  · rw [Subrepresentation.coe_subtype]
    exact GKSubmodule.mem_toSubrepresentation.1 (hUP.trans inf_le_left u.property)
  · intro z hz
    rw [Ideal.mem_bot.1 hz, map_zero, LinearMap.zero_apply]

/-- **The centre acts on an irreducible admissible module through a finite-dimensional quotient.**
If the actions of `K` and of the centre of the enveloping algebra commute, and `G` is nonarchimedean
and locally compact, the annihilator of an irreducible admissible action in the centre has finite
codimension. In characteristic zero, the hypothesis `hZ` holds when every element of `K` acts on `𝔤`
by an inner automorphism (`TauCeti.GKModule.map_centralAction_of_mem_intLieAlgebra`). -/
theorem IsIrreducible.finiteDimensional_quotient_ker_centralAction [NonarchimedeanGroup G]
    [WeaklyLocallyCompactSpace G] (hB : B.IsIrreducible) (hadm : B.IsAdmissible)
    (hZ : ∀ (a : K) (z : Z) (w : W),
      N.ρ a (centralAction k 𝔤 W z w) = centralAction k 𝔤 W z (N.ρ a w)) :
    FiniteDimensional k (Z ⧸ RingHom.ker (centralAction k 𝔤 W : Z →+* Module.End k W)) := by
  have := hB.nontrivial
  have := hadm.isSmooth
  obtain ⟨J, hJ, U, hU, -, hj⟩ := B.exists_isIrreducible_subtype_mem_fixedTypeHom
  have := hU.nontrivial
  obtain ⟨u, hu⟩ := exists_ne (0 : U.toSubmodule)
  have := hadm.finiteDimensional_fixedTypeHom U.toRepresentation J hJ ⊥
  -- Composing the inclusion of the type `U` with a central element keeps the level `J`.
  have hle : (centralActionComp hZ U.subtype).range ≤
      B.fixedTypeHom U.toRepresentation J.toSubgroup ⊥ := by
    rintro _ ⟨z, rfl⟩
    refine mem_fixedTypeHom.2 fun v ↦ ?_
    rw [centralActionComp_apply]
    refine ⟨B.mem_invariants.2 fun g ↦ ?_, fun y hy ↦ ?_⟩
    · rw [B.map_centralAction, B.mem_invariants.1 (mem_fixedTypeHom.1 hj v).1 g]
    · rw [Ideal.mem_bot.1 hy, map_zero, LinearMap.zero_apply]
  have := Submodule.finiteDimensional_of_le hle
  exact finiteDimensional_quotient_ker_centralAction_of_finiteDimensional_range hZ U.subtype
    fun z hz ↦ hB.centralAction_eq_zero (hZ · z) (Subtype.coe_ne_coe.2 hu) (by simpa using hz u)

/-- **Finite multiplicity from one vector.** Let `A` have finite fixed types. An irreducible action
`B` has finite multiplicity in `A` as soon as it has a nonzero vector that is fixed by a compact
open subgroup and whose `K`-orbit is killed by an ideal of finite codimension in the centre of the
enveloping algebra. -/
theorem HasFiniteFixedTypes.multiplicity_lt_top_of_mem_killedInvariants
    (hA : A.HasFiniteFixedTypes) (hB : B.IsIrreducible) (J : OpenSubgroup G)
    (hJ : IsCompact (J : Set G)) (I : Ideal Z) [FiniteDimensional k (Z ⧸ I)] {w : W} (hw : w ≠ 0)
    (hwI : w ∈ B.killedInvariants J.toSubgroup I) : A.multiplicity B < ⊤ := by
  let C := cyclicSubrepresentation N.ρ w
  have : FiniteDimensional k C.toSubmodule :=
    (N.isGFinite w).finiteDimensional_cyclicSubrepresentation
  have := hA.finiteDimensional_of_finiteDimensional C.toRepresentation J hJ I
  refine multiplicity_lt_top_iff.2 <| hB.finiteDimensional_jointHom
    (subtype_cyclicSubrepresentation_mem_fixedTypeHom hwI)
    ((Subrepresentation.subtype_eq_zero_iff C).not.2 fun h ↦ hw ?_)
  have hwC : w ∈ C := mem_cyclicSubrepresentation_self w
  exact Subrepresentation.mem_bot.1 (h ▸ hwC)

/-- **Finite multiplicity from fixed-type finiteness.** Let `G` be nonarchimedean and locally
compact, and let `A` have finite fixed types. An irreducible smooth action on which the centre of
the enveloping algebra acts through a finite-dimensional quotient has finite multiplicity in `A`. -/
theorem HasFiniteFixedTypes.multiplicity_lt_top_of_finiteDimensional_quotient_ker
    [NonarchimedeanGroup G] [WeaklyLocallyCompactSpace G] (hA : A.HasFiniteFixedTypes)
    (hB : B.IsIrreducible) [B.ρ.IsSmooth]
    [FiniteDimensional k (Z ⧸ RingHom.ker (centralAction k 𝔤 W : Z →+* Module.End k W))] :
    A.multiplicity B < ⊤ := by
  have := hB.nontrivial
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  obtain ⟨J, hJ, hJw⟩ := isSmooth_iff_exists_isCompact_openSubgroup.1 ‹B.ρ.IsSmooth› w
  refine hA.multiplicity_lt_top_of_mem_killedInvariants hB J hJ
    (RingHom.ker (centralAction k 𝔤 W : Z →+* Module.End k W)) hw
    (mem_killedInvariants.2 ⟨B.mem_invariants.2 fun g ↦ hJw g.property, fun z hz a ↦ ?_⟩)
  have hz0 : centralAction k 𝔤 W z = 0 := by
    simpa only [RingHom.mem_ker, AlgHom.coe_toRingHom] using hz
  rw [hz0, LinearMap.zero_apply]

/-- **An irreducible admissible action has finite multiplicity** in an action with finite fixed
types, when the actions of `K` and of the centre of the enveloping algebra on it commute and `G` is
nonarchimedean and locally compact. -/
theorem HasFiniteFixedTypes.multiplicity_lt_top [NonarchimedeanGroup G]
    [WeaklyLocallyCompactSpace G] (hA : A.HasFiniteFixedTypes) (hB : B.IsIrreducible)
    (hadm : B.IsAdmissible)
    (hZ : ∀ (a : K) (z : Z) (w : W),
      N.ρ a (centralAction k 𝔤 W z w) = centralAction k 𝔤 W z (N.ρ a w)) :
    A.multiplicity B < ⊤ :=
  have := hadm.isSmooth
  have := hB.finiteDimensional_quotient_ker_centralAction hadm hZ
  hA.multiplicity_lt_top_of_finiteDimensional_quotient_ker hB

/-- **An irreducible action has finite multiplicity in an admissible one**, when `G` is
nonarchimedean and locally compact. Nothing is asked of the centre of the enveloping algebra. -/
theorem IsAdmissible.multiplicity_lt_top [NonarchimedeanGroup G] [WeaklyLocallyCompactSpace G]
    (hA : A.IsAdmissible) (hB : B.IsIrreducible) : A.multiplicity B < ⊤ := by
  by_cases h0 : A.multiplicity B = 0
  · simp [h0]
  obtain ⟨q, hq, hi⟩ := hB.multiplicity_ne_zero_iff.1 h0
  have := (hA.of_injective q hq hi).isSmooth
  have := hB.nontrivial
  obtain ⟨J, hJ, U, hU, hU0, hj⟩ := B.exists_isIrreducible_subtype_mem_fixedTypeHom
  have := hA.finiteDimensional_fixedTypeHom U.toRepresentation J hJ ⊥
  exact multiplicity_lt_top_iff.2 <|
    hB.finiteDimensional_jointHom hj hU0

/-- **An irreducible action has finite multiplicity in an action with finite fixed types all of
whose vectors are finite under the centre** of the enveloping algebra, when that action is smooth
and `G` is nonarchimedean and locally compact. Neither admissibility of the irreducible action nor
commutation of `K` with the centre is needed. -/
theorem HasFiniteFixedTypes.multiplicity_lt_top_of_forall_isCenterFinite [NonarchimedeanGroup G]
    [WeaklyLocallyCompactSpace G] [A.ρ.IsSmooth] (hA : A.HasFiniteFixedTypes)
    (hZ : ∀ v : V, IsCenterFinite k 𝔤 v) (hB : B.IsIrreducible) : A.multiplicity B < ⊤ := by
  by_cases h0 : A.multiplicity B = 0
  · simp [h0]
  obtain ⟨q, hq, hi⟩ := hB.multiplicity_ne_zero_iff.1 h0
  have : B.ρ.IsSmooth := (isSubquotientOf_of_injective q hq hi).isSmooth
  have := hB.nontrivial
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  have hwZ (a : K) : IsCenterFinite k 𝔤 (N.ρ a w) :=
    .of_injective (f := q.toLieModuleHom) (hZ _) (by rwa [Hom.coe_toLieModuleHom])
  obtain ⟨J, hJ, I, hI, hwI⟩ := B.exists_isCompact_mem_killedInvariants hwZ
  exact hA.multiplicity_lt_top_of_mem_killedInvariants hB J hJ I hw hwI

/-! ### Lifting fixed types, and minimal stable submodules -/

/-- **Taking the vectors fixed by `J` is exact on the right** if `J` is a compact subgroup whose
pro-order is invertible in `k`, for instance any compact subgroup in characteristic zero: a
surjective joint intertwiner out of a smooth action is surjective on these vectors. -/
theorem invariantsMap_surjective [SeparatelyContinuousMul G] [A.ρ.IsSmooth] {p : M.Hom N}
    (hp : A.ρ.IsIntertwiningMap B.ρ p.toLieModuleHom.toLinearMap) (hs : Function.Surjective p)
    {J : Subgroup G} (hJ : IsCompact (J : Set G)) (hJk : HasUnitProOrder k J) :
    Function.Surjective (invariantsMap p hp J) := by
  have : CompactSpace J := isCompact_iff_compactSpace.1 hJ
  have : Representation.IsSmooth (A.ρ.comp J.subtype) := .comp continuous_subtypeVal
  -- The restriction of `p` to an intertwining map for the actions of `J`.
  let pJ : IntertwiningMap (A.ρ.comp J.subtype) (B.ρ.comp J.subtype) :=
    ⟨p.toLieModuleHom.toLinearMap, fun g ↦ LinearMap.ext (hp.isIntertwining g.val)⟩
  have hpJ (v : V) : pJ v = p v := rfl
  rintro ⟨w, hw⟩
  obtain ⟨⟨v, hv⟩, h⟩ := pJ.invariantsMap_surjective hJk hs
    ⟨w, (Representation.mem_invariants _ _).2 (B.mem_invariants.1 hw)⟩
  refine ⟨⟨v, A.mem_invariants.2 ((Representation.mem_invariants _ _).1 hv)⟩, Subtype.ext ?_⟩
  rw [invariantsMap_apply_coe, ← hpJ, ← IntertwiningMap.coe_invariantsMap_apply pJ ⟨v, hv⟩, h]

/-- **Lifting maps of a fixed type.** Let `p : A → B` be a surjective joint intertwiner out of a
smooth action, let `K` act semisimply on `A`, and let `J` be a compact subgroup of `G` whose
pro-order is invertible in `k`. Then every `K`-map from `σ` to the vectors of `B` fixed by `J` lifts
to a `K`-map from `σ` to the vectors of `A` fixed by `J`. -/
theorem exists_mem_fixedTypeHom_comp_eq_of_surjective [SeparatelyContinuousMul G]
    [M.ρ.IsSemisimpleRepresentation] [A.ρ.IsSmooth] {p : M.Hom N}
    (hp : A.ρ.IsIntertwiningMap B.ρ p.toLieModuleHom.toLinearMap) (hs : Function.Surjective p)
    {σ : Representation k K S} {J : Subgroup G} (hJ : IsCompact (J : Set G))
    (hJk : HasUnitProOrder k J) {j : IntertwiningMap σ N.ρ} (hj : j ∈ B.fixedTypeHom σ J ⊥) :
    ∃ f ∈ A.fixedTypeHom σ J ⊥, p.toIntertwiningMap.comp f = j := by
  -- Compose `j` with a `K`-equivariant section on the fixed vectors.
  obtain ⟨s, hs⟩ := (invariantsMap p hp J).toIntertwiningMap.exists_comp_eq_id_of_surjective
    (by simpa only [Hom.coe_toIntertwiningMap] using invariantsMap_surjective hp hs hJ hJk)
  let j' : IntertwiningMap σ (N.submodule (B.invariants J)).ρ :=
    ⟨j.toLinearMap.codRestrict (B.invariants J).toLieSubmodule.toSubmodule fun x ↦ (hj x).1,
      fun a ↦ LinearMap.ext fun x ↦ Subtype.ext <|
        (IntertwiningMap.isIntertwining _ _ j a x).trans
          (N.submodule_ρ_apply_coe (B.invariants J) a ⟨j x, (hj x).1⟩).symm⟩
  refine ⟨(A.invariants J).incl.toIntertwiningMap.comp (s.comp j'), mem_fixedTypeHom.2 fun x ↦ ?_,
    DFunLike.ext _ _ fun x ↦ ?_⟩
  · simp only [IntertwiningMap.comp_apply, Hom.coe_toIntertwiningMap, GKSubmodule.coe_incl]
    exact ⟨(s (j' x)).property, fun z hz ↦ by
      rw [Ideal.mem_bot.1 hz, map_zero, LinearMap.zero_apply]⟩
  · have h := congrArg Subtype.val (DFunLike.congr_fun hs (j' x))
    simp only [IntertwiningMap.comp_apply, Hom.coe_toIntertwiningMap, invariantsMap_apply_coe,
      IntertwiningMap.id_apply] at h
    simp only [IntertwiningMap.comp_apply, Hom.coe_toIntertwiningMap, GKSubmodule.coe_incl, h]
    rfl

/-- **In an admissible action every irreducible subquotient occurs in a minimal stable submodule.**
Let `K` act semisimply on the admissible `A`, and let `G` have arbitrarily small compact open
subgroups whose pro-order is invertible in `k`. In characteristic zero this holds for every
nonarchimedean locally compact `G`. An irreducible subquotient `B` of `A` is a subquotient of a
stable submodule `X` of `A`, but of no stable submodule properly contained in `X`. No finite length
is assumed. -/
theorem IsAdmissible.exists_minimal_isSubquotientOf [SeparatelyContinuousMul G]
    [M.ρ.IsSemisimpleRepresentation] (hA : A.IsAdmissible)
    (hG : HasCofinalUnitProOrder k G) (hB : B.IsIrreducible) (h : B.IsSubquotientOf A) :
    ∃ X : GKSubmodule M,
      Minimal (fun X ↦ ∃ hX : A.IsStable X, B.IsSubquotientOf (A.submodule X hX)) X := by
  have := hA.isSmooth
  have := h.isSmooth
  have := hB.nontrivial
  have := hG.isTopologicalGroup
  have := hG.nonarchimedeanGroup
  have := hG.locallyCompactSpace
  obtain ⟨J', -, U, hUirr, hU0, hj'⟩ := B.exists_isIrreducible_subtype_mem_fixedTypeHom
  obtain ⟨J, hJ, hJk, hJJ'⟩ := hG.exists_le J'
  have hj := fixedTypeHom_anti hJJ' le_rfl hj'
  obtain ⟨u, hu⟩ : ∃ u, U.subtype u ≠ 0 := by
    by_contra! h0
    exact hU0 (DFunLike.ext _ _ h0)
  let σ := U.toRepresentation
  have := hA.finiteDimensional_fixedTypeHom σ J hJ ⊥
  -- `F X` consists of the maps of type `σ` and level `J` with values in `X`.
  let F (X : GKSubmodule M) : Submodule k (A.fixedTypeHom σ J.toSubgroup ⊥) :=
    { carrier := {f | ∀ s, f.val s ∈ X}
      add_mem' {f f'} hf hf' s := X.toLieSubmodule.add_mem (hf s) (hf' s)
      zero_mem' _ := X.toLieSubmodule.zero_mem
      smul_mem' c f hf s := X.toLieSubmodule.smul_mem c (hf s) }
  let Q (X : GKSubmodule M) : Prop := ∃ hX : A.IsStable X, B.IsSubquotientOf (A.submodule X hX)
  -- If `B` occurs in `X`, it occurs in every stable submodule containing the values of `F X`.
  have hF {X Y : GKSubmodule M} (hX : Q X) (hY : A.IsStable Y) (hXY : ∀ f ∈ F X, ∀ s, f.val s ∈ Y) :
      Q Y := by
    obtain ⟨hXs, hBX⟩ := hX
    obtain ⟨T, hT, p, hTX, hp, hs⟩ := (isSubquotientOf_submodule_iff hXs).1 hBX
    have := (isSubquotientOf_submodule A T hT).isSmooth
    obtain ⟨f, hf, hpf⟩ := exists_mem_fixedTypeHom_comp_eq_of_surjective hp hs hJ hJk hj
    have hf' := comp_mem_fixedTypeHom (A.isIntertwiningMap_incl T hT) hf
    refine ⟨hY, hB.isSubquotientOf_submodule_of_apply_ne_zero hT hp (v := f u)
      (by rwa [← hpf, IntertwiningMap.comp_apply, Hom.coe_toIntertwiningMap] at hu) hY ?_⟩
    have := hXY ⟨_, hf'⟩ (fun s ↦ ?_) u
    · simpa using this
    · simpa using hTX (f s).property
  -- Choose `X` with `F X` of least dimension. The stable submodule generated by `F X` is minimal.
  obtain ⟨X, hX, hmin⟩ := exists_minimalFor_of_wellFoundedLT Q (fun X ↦ Module.finrank k (F X))
    ⟨⊤, A.isStable_top, h.submodule_top⟩
  let X' : GKSubmodule M := sInf {Y | A.IsStable Y ∧ ∀ f ∈ F X, ∀ s, f.val s ∈ Y}
  have hX' : A.IsStable X' := isStable_sInf fun Y hY ↦ hY.1
  refine ⟨X', hF hX hX' fun f hf s ↦ GKSubmodule.mem_sInf.2 fun _ hY ↦ hY.2 f hf s,
    fun Y hY hYX' ↦ sInf_le ⟨hY.1, ?_⟩⟩
  have hle : F Y ≤ F X := fun _ hf s ↦ (sInf_le ⟨hX.1, fun _ hf ↦ hf⟩ : X' ≤ X) (hYX' (hf s))
  rw [← Submodule.eq_of_le_of_finrank_le hle (hmin hY (Submodule.finrank_mono hle))]
  exact fun f hf ↦ hf

end Group

end TauCeti.GKModule.CommutingAction
