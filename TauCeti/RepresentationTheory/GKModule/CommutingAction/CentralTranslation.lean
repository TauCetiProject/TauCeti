/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GKModule.CommutingAction
public import TauCeti.RepresentationTheory.GKModule.InfinitesimalCharacter
public import TauCeti.RepresentationTheory.Admissible
import TauCeti.RepresentationTheory.Admissible.Quotient
import TauCeti.RepresentationTheory.Subrepresentation.Core

/-!
# Finiteness of central translations

Let `M` be a `(𝔤, K)`-module with a commuting action `A` of a group `G`, as the space of
automorphic forms on a reductive group is with `G` the finite adelic points. The centre of the
adelic group acts on automorphic forms by translation, and this action `C` commutes with `𝔤`, `K`
and `G`. It does not act by scalars in general, even up to finite sums: on `GL₁` the function
`log |x|` satisfies `log |x z| = log |x| + log |z|`.

This file shows that the translates of a vector under `C` nevertheless span a finite-dimensional
space. The vector `v` has to be fixed by a subgroup `J` of `G` and killed by an ideal of finite
codimension in the centre `Z(U(𝔤))`, and the vectors with these two properties, for a given ideal,
have to contain each `K`-type with finite multiplicity. For automorphic forms this is the finiteness
theorem of Harish-Chandra. The translates of `v` share its level and its `K`-types, and one ideal of
finite codimension kills them all.

For the resulting decomposition of `M` into joint generalized eigenspaces of `C`, over an
algebraically closed field and for commuting operators, see
`TauCeti.GKModule.CommutingAction.isInternal_genWeightSubmodule`, in
`TauCeti/RepresentationTheory/GKModule/CommutingAction/GenWeight.lean`.

The acting object `H` is any monoid. In the application it is the group of adelic points of the
centre, which acts at infinity too, so it need not act through `G`.

## Main statements

* `TauCeti.GKModule.CommutingAction.map_centralAction`: a commuting action commutes with
  `Z(U(𝔤))`.
* `TauCeti.GKModule.CommutingAction.isGFinite_of_isCenterFinite`: the translates of one vector under
  a commuting action span a finite-dimensional space.
* `TauCeti.GKModule.CommutingAction.isGFinite_of_isSmooth`: the same for every vector finite
  under `Z(U(𝔤))`, when the action of `G` is smooth.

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

variable [Group K] {Ad : Representation k K 𝔤} [IsLieAction Ad] {M : GKModule Ad V}
  {G H : Type*} [Group G] [Monoid H] {A : CommutingAction M G} {C : CommutingAction M H}

/-- **Finiteness of central translations.** Let `C` be an action on a `(𝔤, K)`-module that commutes
with the action `A` of `G`. Let `v` be fixed by the subgroup `J` of `G` and killed by an ideal of
finite codimension in `Z(U(𝔤))`. Suppose that for every such ideal `I`, each `K`-stable space of
vectors fixed by `J` and killed by `I` has finite multiplicities. Then the translates of `v` under
`C` span a finite-dimensional space. -/
theorem isGFinite_of_isCenterFinite {J : Subgroup G} (hc : ∀ h g, Commute (C.ρ h) (A.ρ g))
    (hfin : ∀ I : Ideal Z, Module.Finite k (Z ⧸ I) → ∀ P : Subrepresentation M.ρ,
      (∀ w ∈ P, w ∈ A.invariants J ∧ ∀ z ∈ I, centralAction k 𝔤 V z w = 0) →
        HasFiniteMultiplicities P.toRepresentation)
    {v : V} (hJ : v ∈ A.invariants J) (hv : IsCenterFinite k 𝔤 v) : C.ρ.IsGFinite v := by
  -- One ideal `I` of finite codimension kills the span of the `K`-orbit of `v`.
  obtain ⟨s, hs⟩ := Module.Finite.iff_fg.1 ((M.ρ.isGFinite_iff v).1 (M.isGFinite v))
  have hle : Submodule.span k (Set.range fun a ↦ M.ρ a v) ≤
      (centerFiniteSubmodule k 𝔤 V).toSubmodule :=
    Submodule.span_le.2 <| Set.range_subset_iff.2 fun a ↦
      mem_centerFiniteSubmodule.2 (M.isCenterFinite_apply hv a)
  obtain ⟨I, hI, hIv⟩ := exists_ideal_forall_mem_span_centralAction_eq_zero s.finite_toSet
    fun w hw ↦ mem_centerFiniteSubmodule.1 (hle (hs ▸ Submodule.subset_span hw))
  rw [hs] at hIv
  -- `P` is the largest `K`-stable space of vectors fixed by `J` and killed by `I`.
  let N : Submodule k V := (A.invariants J).toLieSubmodule.toSubmodule ⊓
    ⨅ z ∈ I, LinearMap.ker (centralAction k 𝔤 V z)
  have hN {w : V} : w ∈ N ↔ w ∈ A.invariants J ∧ ∀ z ∈ I, centralAction k 𝔤 V z w = 0 := by
    simp only [N, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker,
      LieSubmodule.mem_toSubmodule, GKSubmodule.mem_toLieSubmodule]
  refine (hfin I hI (Subrepresentation.core M.ρ N) fun w hw ↦
    hN.1 (Subrepresentation.toSubmodule_core_le hw)).isGFinite_of_commute
      (fun a h ↦ LinearMap.ext fun w ↦ (C.map_ρ h a w).symm) (M.isGFinite v) fun h ↦
        Subrepresentation.mem_core.2 fun a ↦ hN.2 ⟨A.mem_invariants.2 fun g ↦ ?_, fun z hz ↦ ?_⟩
  · rw [← C.map_ρ]
    refine (DFunLike.congr_fun (hc h g) (M.ρ a v)).symm.trans (congrArg (C.ρ h) ?_)
    exact A.mem_invariants.1 ((A.invariants J).apply_mem a hJ) g
  · rw [← C.map_ρ, ← C.map_centralAction, hIv z hz _ (Submodule.subset_span ⟨a, rfl⟩), map_zero]

/-- **Finiteness of central translations** for a smooth action of a locally profinite group `G`: if
the vectors of each compact open level killed by each ideal of finite codimension have finite
multiplicities for `K`, then the translates of every vector that is finite under `Z(U(𝔤))` span a
finite-dimensional space, for every action commuting with `𝔤`, `K` and `G`. -/
theorem isGFinite_of_isSmooth [TopologicalSpace G] [NonarchimedeanGroup G]
    [WeaklyLocallyCompactSpace G] [A.ρ.IsSmooth] (hc : ∀ h g, Commute (C.ρ h) (A.ρ g))
    (hfin : ∀ J : OpenSubgroup G, IsCompact (J : Set G) → ∀ I : Ideal Z,
      Module.Finite k (Z ⧸ I) → ∀ P : Subrepresentation M.ρ,
        (∀ w ∈ P, w ∈ A.invariants J.toSubgroup ∧ ∀ z ∈ I, centralAction k 𝔤 V z w = 0) →
          HasFiniteMultiplicities P.toRepresentation)
    {v : V} (hv : IsCenterFinite k 𝔤 v) : C.ρ.IsGFinite v := by
  obtain ⟨J, hJ, hJv⟩ := isSmooth_iff_exists_isCompact_openSubgroup.1 ‹A.ρ.IsSmooth› v
  exact isGFinite_of_isCenterFinite hc (hfin J hJ) (A.mem_invariants.2 fun g ↦ hJv g.property) hv

end TauCeti.GKModule.CommutingAction
