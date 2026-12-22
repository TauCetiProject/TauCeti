/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.SheafCohomology.FilteredColimit
public import TauCeti.Topology.Sheaves.Cohomology.Instances
public import Mathlib.Topology.Sheaves.Sheaf
public import Mathlib.Topology.Spectral.Prespectral
public import Mathlib.Topology.QuasiSeparated

/-!
# Sheaf cohomology of quasi-compact open sets commutes with filtered colimits

Let `X` be a quasi-separated space with a basis of quasi-compact open sets, for example the space
of a quasi-separated scheme. The quasi-compact open sets and their finite coverings by
quasi-compact open sets satisfy the conditions of `TauCeti.CategoryTheory.IsFiniteCechBasis`, so
the cohomology of a quasi-compact open set commutes with small filtered colimits of abelian
sheaves. The space `X` itself need not be quasi-compact.

## Main results

* `TauCeti.Topology.isFiniteCechBasis_finiteCompactCoverings`: the conditions hold.
* `TauCeti.Topology.preservesColimitsOfShape_cohomologyPresheafFunctor`: `Hⁿ(U, -)` preserves small
  filtered colimits for `U` quasi-compact and open.
* `TauCeti.Topology.preservesColimitsOfShape_functorH`: the same for `Hⁿ(X, -)` when `X` is
  quasi-compact.

## References

* [Stacks: Tag 0739](https://stacks.math.columbia.edu/tag/0739).
-/

public section

universe u

open CategoryTheory Limits Opposite TopologicalSpace TauCeti.CategoryTheory

namespace TauCeti.Topology

variable (X : TopCat.{u})

/-- The finite coverings of a quasi-compact open set by quasi-compact open sets. -/
@[expose]
def finiteCompactCoverings (U : Opens X) : Set (PreZeroHypercover.{u} U) :=
  {E | IsCompact (U : Set X) ∧ Finite E.I₀ ∧ (∀ i, IsCompact (E.X i : Set X)) ∧
    ∀ x ∈ U, ∃ i, x ∈ E.X i}

variable {X}

/-- In the category of open sets, the fibre product of a nonempty finite family is its
intersection. -/
private lemma widePullback_eq_iInf {U : Opens X} {n : ℕ} (V : Fin (n + 1) → Opens X)
    (f : ∀ k, V k ⟶ U) : widePullback U V f = ⨅ k, V k :=
  le_antisymm (le_iInf fun k ↦ leOfHom (WidePullback.π f k))
    (leOfHom (WidePullback.lift (homOfLE ((iInf_le V 0).trans (leOfHom (f 0))))
      (fun k ↦ homOfLE (iInf_le V k)) fun _ ↦ Subsingleton.elim _ _))

/-- In a quasi-separated space, a nonempty finite intersection of quasi-compact open sets is
quasi-compact. -/
private lemma isCompact_iInf [QuasiSeparatedSpace X] {n : ℕ} (V : Fin (n + 1) → Opens X)
    (hV : ∀ k, IsCompact (V k : Set X)) : IsCompact ((⨅ k, V k : Opens X) : Set X) := by
  induction n with
  | zero => simpa [iInf_unique] using hV 0
  | succ n ih =>
    have h : (⨅ k, V k) = V 0 ⊓ ⨅ k : Fin (n + 1), V k.succ :=
      le_antisymm (le_inf (iInf_le _ _) (le_iInf fun k ↦ iInf_le _ _))
        (le_iInf (Fin.cases inf_le_left fun k ↦ inf_le_right.trans (iInf_le _ k)))
    rw [h, Opens.coe_inf]
    exact QuasiSeparatedSpace.inter_isCompact _ _ (V 0).isOpen (hV 0) (Opens.isOpen _)
      (ih _ fun k ↦ hV k.succ)

/-- On a quasi-separated space with a basis of quasi-compact open sets, the finite coverings of
quasi-compact open sets by quasi-compact open sets satisfy the conditions of `IsFiniteCechBasis`. -/
theorem isFiniteCechBasis_finiteCompactCoverings [PrespectralSpace X] [QuasiSeparatedSpace X] :
    IsFiniteCechBasis (Opens.grothendieckTopology X) (fun U ↦ IsCompact (U : Set X))
      (finiteCompactCoverings X) where
  finite hE := hE.2.1
  sieve₀_mem {U E} hE x hx := by
    obtain ⟨i, hi⟩ := hE.2.2.2 x hx
    exact ⟨E.X i, E.f i, E.sieve₀_f i, hi⟩
  target_mem hE := hE.1
  X_mem hE := hE.2.2.1
  hasWidePullback _ _ _ := inferInstance
  widePullback_mem hE n a _ := by
    rw [widePullback_eq_iInf]
    exact isCompact_iInf _ fun k ↦ hE.2.2.1 _
  exists_sieve₀_le {U} hU S hS := by
    -- Choose a quasi-compact open neighbourhood in the sieve for each point, then finitely many.
    have h (x : X) (hx : x ∈ U) : ∃ V : Opens X, IsCompact (V : Set X) ∧ x ∈ V ∧
        ∃ f : V ⟶ U, S f := by
      obtain ⟨W, f, hf, hxW⟩ := hS x hx
      obtain ⟨V, ⟨hVo, hVc⟩, hxV, hVW⟩ :=
        PrespectralSpace.isTopologicalBasis.exists_subset_of_mem_open hxW W.isOpen
      exact ⟨⟨V, hVo⟩, hVc, hxV, (homOfLE hVW : (⟨V, hVo⟩ : Opens X) ⟶ W) ≫ f,
        S.downward_closed hf _⟩
    choose! V hVc hxV f hf using h
    obtain ⟨t, htU, ht⟩ := hU.elim_nhds_subcover (fun x ↦ (V x : Set X))
      fun x hx ↦ (V x).isOpen.mem_nhds (hxV x hx)
    let E : PreZeroHypercover.{u} U :=
      { I₀ := t
        X := fun x ↦ V x
        f := fun x ↦ (f x (htU x x.2)) }
    refine ⟨E, ⟨hU, inferInstanceAs (Finite t), fun x ↦ hVc _ (htU _ x.2), fun x hx ↦ ?_⟩, ?_⟩
    · obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (ht hx)
      exact ⟨⟨y, hy⟩, hxy⟩
    · refine (Sieve.generate_le_iff _ _).2 ?_
      rintro _ _ ⟨x⟩
      exact hf _ (htU _ x.2)

/-- On a quasi-separated space with a basis of quasi-compact open sets, the cohomology of a
quasi-compact open set commutes with filtered colimits of abelian sheaves. -/
theorem preservesColimitsOfShape_cohomologyPresheafFunctor [PrespectralSpace X]
    [QuasiSeparatedSpace X] {U : Opens X} (hU : IsCompact (U : Set X)) (n : ℕ) (I : Type u)
    [SmallCategory I] [IsFiltered I] :
    PreservesColimitsOfShape I
      (Sheaf.cohomologyPresheafFunctor.{u} (Opens.grothendieckTopology X) n ⋙
        (evaluation _ _).obj (op U)) :=
  isFiniteCechBasis_finiteCompactCoverings.preservesColimitsOfShape_cohomologyPresheafFunctor
    hU n I

/-- On a quasi-compact and quasi-separated space with a basis of quasi-compact open sets, sheaf
cohomology commutes with filtered colimits of abelian sheaves. -/
theorem preservesColimitsOfShape_functorH [CompactSpace X] [PrespectralSpace X]
    [QuasiSeparatedSpace X] (n : ℕ) (I : Type u) [SmallCategory I] [IsFiltered I] :
    PreservesColimitsOfShape I (Sheaf.functorH (Opens.grothendieckTopology X) n :
      Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} ⥤ AddCommGrpCat.{u}) :=
  isFiniteCechBasis_finiteCompactCoverings.preservesColimitsOfShape_functorH isTerminalTop
    isCompact_univ n I

end TauCeti.Topology
