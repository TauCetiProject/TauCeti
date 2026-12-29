/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.UniversalEnveloping.InfinitesimalCharacter.Basic
public import TauCeti.RepresentationTheory.GKModule.CommutingAction.Multiplicity
public import Mathlib.Topology.Algebra.Nonarchimedean.Basic
import TauCeti.RepresentationTheory.GKModule.InfinitesimalCharacter
import TauCeti.RingTheory.Finiteness.Cofinite

/-!
# Finite multiplicities from fixed-type finiteness

Let `M` be a `(𝔤, K)`-module with a commuting action `A` of a topological group `G`, and let `Z` be
the centre of `U(𝔤)`. The space of automorphic forms on a reductive group is not admissible in
general: at a fixed level a single `K`-type can occur in it with infinite multiplicity. What is
finite-dimensional is the part of a fixed `K`-type, a fixed level and a fixed ideal of finite
codimension in `Z`. This file takes that property as a predicate on `A` and deduces that
irreducible admissible modules occur in `A` with finite multiplicity.

The finiteness of multiplicities and the finite codimension of annihilators below assume that `G` is
nonarchimedean and locally compact, as the finite adelic group is. Then a vector with an open
stabilizer is fixed by a compact open subgroup, so a nonzero smooth action has nonzero vectors at
some compact open level. Without such subgroups the conditions at compact open levels are empty.

The link is that `Z` acts on an irreducible admissible `B` through a finite-dimensional quotient,
when `K` commutes with `Z`. So one ideal of finite codimension kills the image of every joint
intertwiner from `B` to `A`, and such a map is determined by its restriction to one `K`-type at one
level. No assumption that the field is algebraically closed is used.

## Main definitions

* `TauCeti.GKModule.CommutingAction.fixedTypeHom A σ J I`: the `K`-maps from `σ` to the vectors of
  `A` fixed by `J` and killed by the ideal `I` of `Z`.
* `TauCeti.GKModule.CommutingAction.HasFiniteFixedTypes A`: these spaces are finite-dimensional for
  every irreducible `σ`, compact open `J` and ideal `I` of finite codimension.

## Main statements

* `TauCeti.GKModule.CommutingAction.IsAdmissible.hasFiniteFixedTypes`: an admissible action has
  finite fixed types.
* `TauCeti.GKModule.CommutingAction.IsIrreducible.finiteDimensional_quotient_ker_centralAction`: the
  annihilator in `Z` of an irreducible admissible action has finite codimension, when `K` commutes
  with `Z` and `G` is nonarchimedean and locally compact.
* `TauCeti.GKModule.CommutingAction.HasFiniteFixedTypes.multiplicity_lt_top`: an irreducible
  admissible action has finite multiplicity in an action with finite fixed types, under the same
  assumptions on `K` and `G`.
* `TauCeti.GKModule.CommutingAction.IsAdmissible.multiplicity_lt_top`: an irreducible action has
  finite multiplicity in an admissible one, when `G` is nonarchimedean and locally compact.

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

/-- The additional action commutes with the centre of the enveloping algebra. -/
theorem map_centralAction (B : CommutingAction N G) (g : G) (z : Z) (w : W) :
    B.ρ g (centralAction k 𝔤 W z w) = centralAction k 𝔤 W z (B.ρ g w) :=
  UniversalEnvelopingAlgebra.map_centralAction
    ({ B.ρ g with map_lie' := B.map_lie g _ _ } : W →ₗ⁅k,𝔤⁆ W) z w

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

/-- Shrinking the level and the central ideal enlarges the space of maps. -/
theorem fixedTypeHom_anti {σ : Representation k K S} {J J' : Subgroup G} {I I' : Ideal Z}
    (hJ : J' ≤ J) (hI : I' ≤ I) : A.fixedTypeHom σ J I ≤ A.fixedTypeHom σ J' I' := fun _ hf s ↦
  ⟨A.mem_invariants.2 fun g ↦ A.mem_invariants.1 (hf s).1 ⟨g, hJ g.property⟩,
    fun z hz ↦ (hf s).2 z (hI hz)⟩

/-- Composition with a joint intertwiner `q : B → A` keeps the level and the central ideal. -/
theorem comp_mem_fixedTypeHom {σ : Representation k K S} {J : Subgroup G} {I : Ideal Z}
    {q : N.Hom M} (hq : B.ρ.IsIntertwiningMap A.ρ q.toLieModuleHom.toLinearMap)
    {f : IntertwiningMap σ N.ρ} (hf : f ∈ B.fixedTypeHom σ J I) :
    q.toIntertwiningMap.comp f ∈ A.fixedTypeHom σ J I := by
  refine mem_fixedTypeHom.2 fun s ↦ ?_
  obtain ⟨hJ, hI⟩ := mem_fixedTypeHom.1 hf s
  rw [IntertwiningMap.comp_apply, Hom.coe_toIntertwiningMap]
  refine ⟨A.mem_invariants.2 fun g ↦ ?_, fun z hz ↦ ?_⟩
  · have h := hq.isIntertwining g.val (f s)
    rw [LieModuleHom.coe_toLinearMap, Hom.coe_toLieModuleHom, B.mem_invariants.1 hJ g] at h
    exact h.symm
  · have h := UniversalEnvelopingAlgebra.map_centralAction q.toLieModuleHom z (f s)
    rw [hI z hz, map_zero, Hom.coe_toLieModuleHom] at h
    exact h.symm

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
  have := (hA.hasFiniteMultiplicities_invariants J hJ).finiteDimensional σ
  let r : A.fixedTypeHom σ J.toSubgroup I →ₗ[k]
      IntertwiningMap σ (M.submodule (A.invariants J.toSubgroup)).ρ :=
    { toFun f := (f.val.toLinearMap.codRestrict
        (A.invariants J.toSubgroup).toLieSubmodule.toSubmodule
          fun s ↦ (mem_fixedTypeHom.1 f.property s).1).intertwiningMap_of_isIntertwiningMap _ _
            fun a s ↦ Subtype.ext <| by
              rw [GKModule.submodule_ρ_apply_coe, LinearMap.codRestrict_apply,
                LinearMap.codRestrict_apply, IntertwiningMap.toLinearMap_apply,
                IntertwiningMap.toLinearMap_apply, IntertwiningMap.isIntertwining]
      map_add' f f' := by ext s; simp
      map_smul' c f := by ext s; simp }
  have hr (f : A.fixedTypeHom σ J.toSubgroup I) (s : S) :
      (r f s : V) = (f : IntertwiningMap σ M.ρ) s := by
    simp [r]
  refine Module.Finite.of_injective r fun f f' h ↦ Subtype.ext <| DFunLike.ext _ _ fun s ↦ ?_
  rw [← hr, ← hr, h]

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
  let P := B.invariants J.toSubgroup
  let v : P.toLieSubmodule := ⟨w, B.mem_invariants.2 fun g ↦ hJw g.property⟩
  obtain ⟨σ, -, hσ⟩ := exists_isIrreducible_subrepresentation_of_isGFinite
    ((N.submodule P).isGFinite v) (Subtype.coe_ne_coe.1 hw)
  -- Transport `σ` from the `J`-fixed vectors to a subrepresentation of `W`.
  let f := P.incl.toIntertwiningMap.comp σ.subtype
  have hf (s : σ.toSubmodule) : f s = (σ.subtype s : W) := by
    rw [IntertwiningMap.comp_apply, Hom.coe_toIntertwiningMap, GKSubmodule.coe_incl]
  have hinj : Function.Injective f := fun s s' h ↦
    σ.subtype_injective (Subtype.ext ((hf s).symm.trans (h.trans (hf s'))))
  have hf0 : f ≠ 0 := by
    have := hσ.nontrivial
    obtain ⟨s, hs⟩ := exists_ne (0 : σ.toSubmodule)
    exact fun h ↦ hs (hinj (by rw [h, IntertwiningMap.coe_zero, Pi.zero_apply, Pi.zero_apply]))
  refine ⟨J, hJ, f.range, (f.equivOfRange hinj f.range_toSubmodule.symm).isIrreducible hσ,
    fun h ↦ hf0 ((IntertwiningMap.eq_zero_iff_range_eq_bot _).2
      ((Subrepresentation.subtype_eq_zero_iff _).1 h)),
    mem_fixedTypeHom.2 fun v ↦ ⟨?_, fun z hz ↦ ?_⟩⟩
  · obtain ⟨s, hs⟩ := (IntertwiningMap.mem_range _ _ f v).1 v.property
    rw [Subrepresentation.coe_subtype, ← hs, hf]
    exact GKSubmodule.mem_toLieSubmodule.1 (σ.subtype s).property
  · rw [Ideal.mem_bot.1 hz, map_zero, LinearMap.zero_apply]

/-- **The centre acts on an irreducible admissible module through a finite-dimensional quotient.**
If the actions of `K` and of the centre of the enveloping algebra commute, and `G` is nonarchimedean
and locally compact, the annihilator of an irreducible admissible action in the centre has finite
codimension. The hypothesis `hZ` holds when `K` acts on `𝔤` by inner automorphisms
(`TauCeti.GKModule.map_centralAction_of_mem_intLieAlgebra`). -/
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
  -- A central element composes with the inclusion of the type `U`, and vanishes if this does.
  let t := (centralActionComp hZ U.subtype).codRestrict
    (B.fixedTypeHom U.toRepresentation J.toSubgroup ⊥) fun z ↦ mem_fixedTypeHom.2 fun v ↦ by
      rw [centralActionComp_apply]
      refine ⟨B.mem_invariants.2 fun g ↦ ?_, fun y hy ↦ ?_⟩
      · rw [B.map_centralAction, B.mem_invariants.1 (mem_fixedTypeHom.1 hj v).1 g]
      · rw [Ideal.mem_bot.1 hy, map_zero, LinearMap.zero_apply]
  refine (Submodule.cofg_restrictScalars_iff_finite_quotient k _).1
    (Submodule.CoFG.of_le (S := t.ker) (fun z hz ↦ ?_) (Submodule.CoFG.ker t))
  rw [LinearMap.ker_codRestrict, LinearMap.mem_ker] at hz
  refine hB.centralAction_eq_zero (hZ · z) (Subtype.coe_ne_coe.2 hu) ?_
  have h := DFunLike.congr_fun hz u
  rwa [centralActionComp_apply, Subrepresentation.coe_subtype] at h

/-- **Finite multiplicity from fixed-type finiteness.** Let `G` be nonarchimedean and locally
compact, and let `A` have finite fixed types. An irreducible smooth action on which the centre of
the enveloping algebra acts through a finite-dimensional quotient has finite multiplicity in `A`. -/
theorem HasFiniteFixedTypes.multiplicity_lt_top_of_finiteDimensional_quotient_ker
    [NonarchimedeanGroup G] [WeaklyLocallyCompactSpace G] (hA : A.HasFiniteFixedTypes)
    (hB : B.IsIrreducible) [B.ρ.IsSmooth]
    [FiniteDimensional k (Z ⧸ RingHom.ker (centralAction k 𝔤 W : Z →+* Module.End k W))] :
    A.multiplicity B < ⊤ := by
  have := hB.nontrivial
  obtain ⟨J, hJ, U, hU, hU0, hj⟩ := B.exists_isIrreducible_subtype_mem_fixedTypeHom
  have := hA.finiteDimensional U.toRepresentation J hJ
    (RingHom.ker (centralAction k 𝔤 W : Z →+* Module.End k W))
  refine multiplicity_lt_top_iff.2 <| hB.finiteDimensional_jointHom (J := J.toSubgroup)
    (I := RingHom.ker (centralAction k 𝔤 W : Z →+* Module.End k W)) (mem_fixedTypeHom.2 fun u ↦
      ⟨(mem_fixedTypeHom.1 hj u).1, fun z hz ↦ ?_⟩) hU0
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

end Group

end TauCeti.GKModule.CommutingAction
