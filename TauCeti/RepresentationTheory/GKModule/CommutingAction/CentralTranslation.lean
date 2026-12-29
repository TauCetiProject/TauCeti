/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GKModule.CommutingAction
public import TauCeti.RepresentationTheory.GKModule.InfinitesimalCharacter
public import TauCeti.RepresentationTheory.Admissible
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Basic
import TauCeti.LinearAlgebra.Eigenspace.JointGenEigenspace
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

Suppose that the translates of every vector under `C` span a finite-dimensional space and that the
operators of `C` commute with each other, as they do for the action of the centre. Then, over an
algebraically closed field, `M` is the direct sum of the joint generalized eigenspaces of `C`,
indexed by characters. Each summand is a `(𝔤, K)`-submodule stable under `G`.

The acting object `H` is any monoid. In the application it is the group of adelic points of the
centre, which acts at infinity too, so it need not act through `G`.

## Main definitions

* `TauCeti.GKModule.CommutingAction.genWeightSubmodule C χ`: the joint generalized eigenspace of the
  action `C` for the character `χ`, as a `(𝔤, K)`-submodule.

## Main statements

* `TauCeti.GKModule.CommutingAction.isGFinite_of_isCenterFinite`: the translates of one vector under
  a commuting action span a finite-dimensional space.
* `TauCeti.GKModule.CommutingAction.isGFinite_of_isSmooth`: the same for all vectors, when the
  action of `G` is smooth and every vector is finite under `Z(U(𝔤))`.
* `TauCeti.GKModule.CommutingAction.isInternal_genWeightSubmodule`: over an algebraically closed
  field, the decomposition into generalized characters under an action by commuting operators with
  finite-dimensional orbit spans.

## References

* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*,
  Proc. Sympos. Pure Math. 33, Part 1 (1979), §4.3, p. 195.
-/

public section

namespace TauCeti.GKModule.CommutingAction

open Module Representation _root_.TauCeti.UniversalEnvelopingAlgebra

variable {k 𝔤 K : Type*} [Field k] [LieRing 𝔤] [LieAlgebra k 𝔤]
  {V : Type*} [AddCommGroup V] [Module k V] [LieRingModule 𝔤 V] [LieModule k 𝔤 V]
  {W : Type*} [AddCommGroup W] [Module k W] [LieRingModule 𝔤 W] [LieModule k 𝔤 W]
  {G H : Type*}

local notation "Z" => Subalgebra.center k (UniversalEnvelopingAlgebra k 𝔤)

/-! ### Finiteness of the translates -/

section Finite

variable [Group K] {Ad : Representation k K 𝔤} [IsLieAction Ad] {M : GKModule Ad V}
  [Group G] [Monoid H] {A : CommutingAction M G} {C : CommutingAction M H}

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
  · rw [← C.map_ρ]
    let f : V →ₗ⁅k,𝔤⁆ V := { C.ρ h with map_lie' := C.map_lie h _ _ }
    exact (map_centralAction f z (M.ρ a v)).symm.trans <|
      (congrArg f (hIv z hz _ (Submodule.subset_span ⟨a, rfl⟩))).trans (map_zero f)

/-- **Finiteness of central translations** for a smooth action of a locally profinite group `G`, on
a module in which every vector is finite under `Z(U(𝔤))`: if the vectors of each compact open level
killed by each ideal of finite codimension have finite multiplicities for `K`, then every vector has
finite-dimensional span under every action commuting with `𝔤`, `K` and `G`. -/
theorem isGFinite_of_isSmooth [TopologicalSpace G] [NonarchimedeanGroup G]
    [WeaklyLocallyCompactSpace G] [A.ρ.IsSmooth] (hc : ∀ h g, Commute (C.ρ h) (A.ρ g))
    (hfin : ∀ J : OpenSubgroup G, IsCompact (J : Set G) → ∀ I : Ideal Z,
      Module.Finite k (Z ⧸ I) → ∀ P : Subrepresentation M.ρ,
        (∀ w ∈ P, w ∈ A.invariants J.toSubgroup ∧ ∀ z ∈ I, centralAction k 𝔤 V z w = 0) →
          HasFiniteMultiplicities P.toRepresentation)
    (hv : ∀ v : V, IsCenterFinite k 𝔤 v) (v : V) : C.ρ.IsGFinite v := by
  obtain ⟨J, hJ, hJv⟩ := isSmooth_iff_exists_isCompact_openSubgroup.1 ‹A.ρ.IsSmooth› v
  exact isGFinite_of_isCenterFinite hc (hfin J hJ) (A.mem_invariants.2 fun g ↦ hJv g.property)
    (hv v)

end Finite

/-! ### The decomposition into generalized characters -/

section GenWeight

variable [Monoid K] {Ad : Representation k K 𝔤} [IsLieAction Ad] {M : GKModule Ad V}
  {N : GKModule Ad W} [Monoid G] [Monoid H]

/-- The joint generalized eigenspace of a commuting action `C` of `H` for the character `χ`, as a
`(𝔤, K)`-submodule: the vectors killed by a power of `C.ρ h - χ h` for every `h`. -/
def genWeightSubmodule (C : CommutingAction M H) (χ : H →* k) : GKSubmodule M where
  toLieSubmodule :=
    { toSubmodule := ⨅ h, End.maxGenEigenspace (C.ρ h) (χ h)
      lie_mem {x _} hv := End.mapsTo_iInf_genEigenspace_of_comm (g := LieModule.toEnd k 𝔤 V x)
        (fun h ↦ LinearMap.ext fun w ↦ C.map_lie h x w) (fun h ↦ χ h) ⊤ hv }
  apply_mem a _ hv := End.mapsTo_iInf_genEigenspace_of_comm (g := M.ρ a)
    (fun h ↦ LinearMap.ext fun w ↦ C.map_ρ h a w) (fun h ↦ χ h) ⊤ hv

variable {C : CommutingAction M H} {χ : H →* k}

theorem toSubmodule_genWeightSubmodule (C : CommutingAction M H) (χ : H →* k) :
    (C.genWeightSubmodule χ).toLieSubmodule.toSubmodule =
      ⨅ h, End.maxGenEigenspace (C.ρ h) (χ h) :=
  (rfl)

@[simp]
theorem mem_genWeightSubmodule {v : V} :
    v ∈ C.genWeightSubmodule χ ↔ ∀ h, ∃ n : ℕ, ((C.ρ h - χ h • 1) ^ n) v = 0 :=
  End.mem_iInf_maxGenEigenspace_iff (fun h ↦ C.ρ h) _ v

/-- The generalized eigenspaces of an action commuting with `A` are stable under `A`. -/
theorem isStable_genWeightSubmodule {A : CommutingAction M G}
    (hc : ∀ h g, Commute (C.ρ h) (A.ρ g)) : A.IsStable (C.genWeightSubmodule χ) :=
  A.isStable_iff.2 fun g _ hv ↦
    End.mapsTo_iInf_genEigenspace_of_comm (fun h ↦ hc h g) (fun h ↦ χ h) ⊤ hv

/-- A joint intertwiner carries generalized eigenspaces into those for the same character. -/
theorem map_mem_genWeightSubmodule {C' : CommutingAction N H} {f : M.Hom N}
    (hf : C.ρ.IsIntertwiningMap C'.ρ f.toLieModuleHom.toLinearMap) {v : V}
    (hv : v ∈ C.genWeightSubmodule χ) : f v ∈ C'.genWeightSubmodule χ := by
  refine (Submodule.mem_iInf _).2 fun h ↦ ?_
  exact End.mapsTo_genEigenspace_of_comp f.toLieModuleHom.toLinearMap
    (LinearMap.ext fun w ↦ (hf.isIntertwining h w).symm) (χ h) ⊤ ((Submodule.mem_iInf _).1 hv h)

/-- The generalized eigenspaces of a commuting action for distinct characters are independent. -/
theorem iSupIndep_genWeightSubmodule (C : CommutingAction M H) :
    iSupIndep fun χ : H →* k ↦ (C.genWeightSubmodule χ).toLieSubmodule.toSubmodule :=
  Representation.iSupIndep_iInf_maxGenEigenspace C.ρ

variable [IsAlgClosed k]

/-- **Decomposition into generalized characters.** Over an algebraically closed field, let `C` be an
action by commuting operators under which every vector has finite-dimensional span. Then the module
is the direct sum of the generalized eigenspaces of `C`. For the finiteness see
`TauCeti.GKModule.CommutingAction.isGFinite_of_isSmooth`. -/
theorem isInternal_genWeightSubmodule [DecidableEq (H →* k)]
    (hcomm : ∀ h h', Commute (C.ρ h) (C.ρ h')) (hfin : ∀ v, C.ρ.IsGFinite v) :
    DirectSum.IsInternal fun χ : H →* k ↦
      (C.genWeightSubmodule χ).toLieSubmodule.toSubmodule := by
  refine (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2
    ⟨C.iSupIndep_genWeightSubmodule, ?_⟩
  simpa only [top_inf_eq, toSubmodule_genWeightSubmodule] using
    iSup_inf_iInf_maxGenEigenspace_eq_of_isGFinite hcomm (p := ⊤)
      (fun _ _ _ ↦ Submodule.mem_top) fun v _ ↦ hfin v

end GenWeight

end TauCeti.GKModule.CommutingAction
