/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GKModule.CommutingAction
public import TauCeti.RepresentationTheory.GKModule.InfinitesimalCharacter
import TauCeti.RepresentationTheory.Subrepresentation.Core

/-!
# Vectors of a given level that are finite under the centre

Let `M` be a `(𝔤, K)`-module with a commuting action `A` of a group `G`, and let `Z(U(𝔤))` be the
centre of the enveloping algebra. For a subgroup `J` of `G` and an ideal `I` of `Z(U(𝔤))`, this file
defines the largest `K`-stable space of vectors that are fixed by `J` and killed by `I`. For
automorphic forms with `J` compact open and `I` of finite codimension, each `K`-type has finite
multiplicity in it, by the finiteness theorem of Harish-Chandra. Every vector that is fixed by `J`
and has a `K`-orbit finite under `Z(U(𝔤))` lies in such a space for some `I` of finite codimension.

A vector `u` that is finite under `Z(U(𝔤))` and under `J` lies in a finite-dimensional space that is
stable under `K`, `J` and `Z(U(𝔤))` and is contained in every submodule stable under all the actions
that contains `u`.

## Main definitions

* `TauCeti.GKModule.CommutingAction.killedInvariants`: the largest `K`-stable space of vectors
  fixed by a subgroup of `G` and killed by an ideal of `Z(U(𝔤))`.

## Main statements

* `TauCeti.GKModule.CommutingAction.map_centralAction`: a commuting action commutes with
  `Z(U(𝔤))`.
* `TauCeti.GKModule.CommutingAction.exists_isCompact_mem_killedInvariants`: for a smooth action of a
  locally profinite group, a vector whose `K`-orbit is finite under `Z(U(𝔤))` lies in such a space
  for a compact open subgroup and an ideal of finite codimension.
* `TauCeti.GKModule.CommutingAction.exists_finiteDimensional_hull`: a finite-dimensional space
  containing a given vector and stable under `K`, a subgroup of `G` and `Z(U(𝔤))`.

## References

* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*,
  Proc. Sympos. Pure Math. 33, Part 1 (1979), §4.3, p. 195.
-/

public section

namespace TauCeti.GKModule.CommutingAction

open Module Representation _root_.TauCeti.UniversalEnvelopingAlgebra

variable {k 𝔤 K : Type*} [Field k] [LieRing 𝔤] [LieAlgebra k 𝔤]
  {V : Type*} [AddCommGroup V] [Module k V] [LieRingModule 𝔤 V] [LieModule k 𝔤 V]

local notation "Z" => Subalgebra.center k (UniversalEnvelopingAlgebra k 𝔤)

/-- An action commuting with `𝔤` and `K` commutes with the centre of `U(𝔤)`. -/
theorem map_centralAction [Monoid K] {Ad : Representation k K 𝔤} [IsLieAction Ad]
    {M : GKModule Ad V} {H : Type*} [Monoid H] (C : CommutingAction M H) (h : H) (z : Z) (v : V) :
    C.ρ h (centralAction k 𝔤 V z v) = centralAction k 𝔤 V z (C.ρ h v) := by
  let f : V →ₗ⁅k,𝔤⁆ V := { C.ρ h with map_lie' := C.map_lie h _ _ }
  have hf (w : V) : f w = C.ρ h w := congrFun (LieModuleHom.coe_mk ..) w
  rw [← hf, ← hf, UniversalEnvelopingAlgebra.map_centralAction]

section Level

variable [Monoid K] {Ad : Representation k K 𝔤} [IsLieAction Ad] {M : GKModule Ad V}
  {G : Type*} [Group G] {A : CommutingAction M G}

/-- The largest `K`-stable space of vectors that are fixed by the subgroup `J` of `G` and killed by
the ideal `I` of the centre of `U(𝔤)`. -/
noncomputable def killedInvariants (A : CommutingAction M G) (J : Subgroup G) (I : Ideal Z) :
    Subrepresentation M.ρ :=
  Subrepresentation.core M.ρ ((A.invariants J).toLieSubmodule.toSubmodule ⊓
    ⨅ z ∈ I, LinearMap.ker (centralAction k 𝔤 V z))

@[simp]
theorem mem_killedInvariants {J : Subgroup G} {I : Ideal Z} {v : V} :
    v ∈ A.killedInvariants J I ↔
      v ∈ A.invariants J ∧ ∀ z ∈ I, ∀ a, centralAction k 𝔤 V z (M.ρ a v) = 0 := by
  simp only [killedInvariants, Subrepresentation.mem_core, Submodule.mem_inf, Submodule.mem_iInf,
    LinearMap.mem_ker, LieSubmodule.mem_toSubmodule, GKSubmodule.mem_toLieSubmodule]
  exact ⟨fun h ↦ ⟨by simpa using (h 1).1, fun z hz a ↦ (h a).2 z hz⟩,
    fun h a ↦ ⟨(A.invariants J).apply_mem a h.1, fun z hz ↦ h.2 z hz a⟩⟩

/-- The vectors of `A.killedInvariants J I` are killed by `I`. -/
theorem centralAction_eq_zero_of_mem_killedInvariants {J : Subgroup G} {I : Ideal Z} {v : V}
    (hv : v ∈ A.killedInvariants J I) {z : Z} (hz : z ∈ I) : centralAction k 𝔤 V z v = 0 := by
  simpa using (mem_killedInvariants.1 hv).2 z hz 1

/-- Let `v` be fixed by the subgroup `J` of `G`, and let each vector of its `K`-orbit be killed by
an ideal of finite codimension in `Z(U(𝔤))`. Then one such ideal kills the whole orbit. When `K` is
a group, it is enough that `v` is killed by such an ideal, by
`TauCeti.GKModule.isCenterFinite_apply`. -/
theorem exists_mem_killedInvariants {J : Subgroup G} {v : V} (hJ : v ∈ A.invariants J)
    (hv : ∀ a, IsCenterFinite k 𝔤 (M.ρ a v)) :
    ∃ I : Ideal Z, Module.Finite k (Z ⧸ I) ∧ v ∈ A.killedInvariants J I := by
  obtain ⟨s, hs⟩ := Module.Finite.iff_fg.1 ((M.ρ.isGFinite_iff v).1 (M.isGFinite v))
  have hle : Submodule.span k (Set.range fun a ↦ M.ρ a v) ≤
      (centerFiniteSubmodule k 𝔤 V).toSubmodule :=
    Submodule.span_le.2 <| Set.range_subset_iff.2 fun a ↦ mem_centerFiniteSubmodule.2 (hv a)
  obtain ⟨I, hI, hIv⟩ := exists_ideal_forall_mem_span_centralAction_eq_zero s.finite_toSet
    fun w hw ↦ mem_centerFiniteSubmodule.1 (hle (hs ▸ Submodule.subset_span hw))
  rw [hs] at hIv
  exact ⟨I, hI, mem_killedInvariants.2
    ⟨hJ, fun z hz a ↦ hIv z hz _ (Submodule.subset_span ⟨a, rfl⟩)⟩⟩

/-- For a smooth action of a locally profinite group `G`, every vector whose `K`-orbit consists of
vectors finite under `Z(U(𝔤))` is fixed by a compact open subgroup and killed, together with its
`K`-orbit, by an ideal of finite codimension. -/
theorem exists_isCompact_mem_killedInvariants [TopologicalSpace G] [NonarchimedeanGroup G]
    [WeaklyLocallyCompactSpace G] [A.ρ.IsSmooth] {v : V}
    (hv : ∀ a, IsCenterFinite k 𝔤 (M.ρ a v)) :
    ∃ J : OpenSubgroup G, IsCompact (J : Set G) ∧ ∃ I : Ideal Z, Module.Finite k (Z ⧸ I) ∧
      v ∈ A.killedInvariants J.toSubgroup I :=
  have ⟨J, hJ, hJv⟩ := isSmooth_iff_exists_isCompact_openSubgroup.1 ‹A.ρ.IsSmooth› v
  ⟨J, hJ, exists_mem_killedInvariants (A.mem_invariants.2 fun g ↦ hJv g.property) hv⟩

end Level

variable [Group K] {Ad : Representation k K 𝔤} [IsLieAction Ad] {M : GKModule Ad V}
  {G : Type*} [Group G] {A : CommutingAction M G}

/-- **A finite-dimensional hull.** Let `u` be a vector that is finite under `Z(U(𝔤))` and whose
translates under the subgroup `J` of `G` span a finite-dimensional space. Then `u` lies in a
finite-dimensional space that is stable under `K`, `J` and `Z(U(𝔤))` and is contained in every
stable submodule containing `u`. The space is in general not stable under `𝔤`. -/
theorem exists_finiteDimensional_hull {J : Subgroup G} {u : V}
    (hJ : IsGFinite (A.ρ.comp J.subtype) u) (hu : IsCenterFinite k 𝔤 u) :
    ∃ X : Submodule k V, FiniteDimensional k X ∧ u ∈ X ∧ (∀ a, ∀ x ∈ X, M.ρ a x ∈ X) ∧
      (∀ g ∈ J, ∀ x ∈ X, A.ρ g x ∈ X) ∧ (∀ z, ∀ x ∈ X, centralAction k 𝔤 V z x ∈ X) ∧
        ∀ U : GKSubmodule M, A.IsStable U → u ∈ U → ∀ x ∈ X, x ∈ U := by
  let Y := cyclicSubrepresentation (A.ρ.comp J.subtype) u
  let W := ⨆ a, Y.toSubmodule.map (M.ρ a)
  let X := Submodule.map₂ (centralAction k 𝔤 V).toLinearMap ⊤ W
  have : Module.Finite k Y.toSubmodule := by
    rw [toSubmodule_cyclicSubrepresentation]
    exact (isGFinite_iff _ u).1 hJ
  have hYc : Y.toSubmodule ≤ (centerFiniteSubmodule k 𝔤 V).toSubmodule := by
    rw [toSubmodule_cyclicSubrepresentation, Submodule.span_le, Set.range_subset_iff]
    refine fun g ↦ mem_centerFiniteSubmodule.2 ?_
    exact hu.map_of_intertwining (A.ρ g) Function.surjective_id (A.map_centralAction _ · u)
  have : Module.Finite k W := by
    obtain ⟨s, hs⟩ := Module.Finite.iff_fg.1 ‹Module.Finite k Y.toSubmodule›
    obtain ⟨W', _, hsW'⟩ := exists_finiteDimensional_subrepresentation_of_finset s
      fun y _ ↦ M.isGFinite y
    exact Submodule.finiteDimensional_of_le <| iSup_le fun a ↦ Submodule.map_le_iff_le_comap.2 <|
      hs ▸ Submodule.span_le.2 fun y hy ↦ W'.apply_mem_toSubmodule a (hsW' y hy)
  have hWc : W ≤ (centerFiniteSubmodule k 𝔤 V).toSubmodule :=
    iSup_le fun a ↦ Submodule.map_le_iff_le_comap.2 fun y hy ↦
      mem_centerFiniteSubmodule.2 (M.isCenterFinite_apply (mem_centerFiniteSubmodule.1 (hYc hy)) a)
  have hX : Module.Finite k X := .of_fg <| IsCenterFinite.fg_map₂_centralAction
    (Module.Finite.iff_fg.1 this) fun w hw ↦ mem_centerFiniteSubmodule.1 (hWc hw)
  have hXmem {z y a} (hy : y ∈ Y.toSubmodule) : centralAction k 𝔤 V z (M.ρ a y) ∈ X :=
    Submodule.apply_mem_map₂ (centralAction k 𝔤 V).toLinearMap (Submodule.mem_top (x := z)) <|
      Submodule.mem_iSup_of_mem a <| Submodule.mem_map_of_mem hy
  -- `X` is spanned by the vectors `z a y` with `z` central, `a ∈ K` and `y ∈ Y`.
  have hXle {X' : Submodule k V}
      (h : ∀ z a, ∀ y ∈ Y.toSubmodule, centralAction k 𝔤 V z (M.ρ a y) ∈ X') : X ≤ X' :=
    Submodule.map₂_le.2 fun z _ _ hw ↦
      (iSup_le fun a ↦ Submodule.map_le_iff_le_comap.2 fun y hy ↦ h z a y hy :
        W ≤ X'.comap (centralAction k 𝔤 V z)) hw
  refine ⟨X, hX, ?_, fun a ↦ hXle (X' := X.comap (M.ρ a)) fun z b y hy ↦ ?_,
    fun g hg ↦ hXle (X' := X.comap (A.ρ g)) fun z b y hy ↦ ?_,
    fun z ↦ hXle (X' := X.comap (centralAction k 𝔤 V z)) fun z' b y hy ↦ ?_,
    fun U hU huU ↦ hXle (X' := U.toLieSubmodule.toSubmodule) fun z b y hy ↦ ?_⟩
  · simpa using hXmem (z := 1) (a := 1) (mem_cyclicSubrepresentation_self (ρ := _) u)
  · obtain ⟨e, -, he⟩ := M.exists_algEquiv_map_centralAction a
    rw [Submodule.mem_comap, he, ← mul_apply_eq_comp (M.ρ a), ← map_mul]
    exact hXmem hy
  · rw [Submodule.mem_comap, A.map_centralAction, A.map_ρ]
    exact hXmem (Y.apply_mem_toSubmodule ⟨g, hg⟩ hy)
  · rw [Submodule.mem_comap, ← mul_apply_eq_comp, ← map_mul]
    exact hXmem hy
  · have hyU : y ∈ U := (cyclicSubrepresentation_le_iff (σ := (⟨U.toLieSubmodule.toSubmodule,
      fun g _ hv ↦ A.isStable_iff.1 hU g hv⟩ : Subrepresentation (A.ρ.comp J.subtype)))).2 huU hy
    let w : U.toLieSubmodule := ⟨M.ρ b y, U.apply_mem b hyU⟩
    have h : (centralAction k 𝔤 U.toLieSubmodule z w : V) = centralAction k 𝔤 V z (M.ρ b y) :=
      UniversalEnvelopingAlgebra.map_centralAction U.toLieSubmodule.incl z w
    exact h ▸ (centralAction k 𝔤 U.toLieSubmodule z w).property

end TauCeti.GKModule.CommutingAction
