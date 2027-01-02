/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.SheafCohomology.FilteredColimit
public import TauCeti.Topology.Sheaves.Cohomology.Instances
import TauCeti.CategoryTheory.Functor.OfSequence
import TauCeti.CategoryTheory.Limits.ConcreteCategory.Basic
import TauCeti.CategoryTheory.Limits.Lattice
import TauCeti.Topology.QuasiSeparated
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.Topology.Sheaves.Sheaf
public import Mathlib.Topology.Spectral.Prespectral
public import Mathlib.Topology.QuasiSeparated

/-!
# Sheaf cohomology of quasi-compact open sets commutes with filtered colimits

Let `X` be a space with a basis of quasi-compact open sets, for example the space of a scheme. The
quasi-compact and quasi-separated open sets, and their finite coverings by quasi-compact open sets,
satisfy the conditions of `TauCeti.CategoryTheory.IsFiniteCechBasis`. So the cohomology of a
quasi-compact and quasi-separated open set commutes with small filtered colimits of abelian sheaves.
The space `X` itself need be neither quasi-compact nor quasi-separated.

When `X` is quasi-compact and quasi-separated, this applies in particular to the colimit of a
sequence `G 0 → G 1 → ⋯` of abelian sheaves: its cohomology `Hⁿ` is the colimit of
`Hⁿ(G 0) → Hⁿ(G 1) → ⋯`, so every class of it comes from some stage. For the sequence
`G →φ G →φ ⋯` of an endomorphism `φ` of an abelian sheaf `G`, a class from a stage vanishes exactly
when some iterate of `φ` kills it.

## Main results

* `TauCeti.Topology.isFiniteCechBasis_finiteCompactCoverings`: the conditions hold.
* `TauCeti.Topology.preservesColimitsOfShape_cohomologyPresheafFunctor_comp_evaluation`:
  `Hⁿ(U, -)` preserves small filtered colimits for `U` open, quasi-compact and quasi-separated.
* `TauCeti.Topology.preservesColimitsOfShape_sheafSections`: the case `n = 0`, for the sections
  over `U` themselves, and `TauCeti.Topology.preservesColimitsOfShape_sheafSections_moduleCat`: the
  same for sheaves of modules.
* `TauCeti.Topology.preservesColimitsOfShape_functorH`: the same for `Hⁿ(X, -)` when `X` is
  quasi-compact and quasi-separated.
* `TauCeti.Topology.isColimitFunctorHOfSequence`: for `X` quasi-compact and quasi-separated, the
  cohomology of the colimit of `G 0 → G 1 → ⋯` is the colimit of `Hⁿ(G 0) → Hⁿ(G 1) → ⋯`.
* `TauCeti.Topology.isColimit_ofSequence_exists_H_map_eq`: every class of this cohomology comes
  from some stage.
* `TauCeti.Topology.isColimit_ofSequence_H_map_eq_zero_iff` and
  `TauCeti.Topology.isColimit_ofSequence_subsingleton_H_iff`: for the sequence `G →φ G →φ ⋯` of an
  endomorphism, the vanishing of a class from a stage, and of the whole group.

## References

* [Stacks: Tag 0739](https://stacks.math.columbia.edu/tag/0739).
-/

public section

universe w w' u

open CategoryTheory Limits Opposite TopologicalSpace TauCeti.CategoryTheory

namespace TauCeti.Topology

variable (X : TopCat.{u})

/-- The finite coverings of an open set by quasi-compact open sets. -/
def finiteCompactCoverings (U : Opens X) : Set (PreZeroHypercover.{u} U) :=
  {E | Finite E.I₀ ∧ (∀ i, IsCompact (E.X i : Set X)) ∧ ∀ x ∈ U, ∃ i, x ∈ E.X i}

variable {X}

@[simp]
lemma mem_finiteCompactCoverings_iff {U : Opens X} {E : PreZeroHypercover.{u} U} :
    E ∈ finiteCompactCoverings X U ↔
      Finite E.I₀ ∧ (∀ i, IsCompact (E.X i : Set X)) ∧ ∀ x ∈ U, ∃ i, x ∈ E.X i :=
  Iff.rfl

/-- On a space with a basis of quasi-compact open sets, the quasi-compact and quasi-separated open
sets and their finite coverings by quasi-compact open sets satisfy the conditions of
`IsFiniteCechBasis`. -/
theorem isFiniteCechBasis_finiteCompactCoverings [PrespectralSpace X] :
    IsFiniteCechBasis (Opens.grothendieckTopology X)
      (fun U ↦ IsCompact (U : Set X) ∧ IsQuasiSeparated (U : Set X))
      (finiteCompactCoverings X) where
  finite _ _ hE := (mem_finiteCompactCoverings_iff.1 hE).1
  sieve₀_mem {U} _ {E} hE x hx := by
    obtain ⟨i, hi⟩ := (mem_finiteCompactCoverings_iff.1 hE).2.2 x hx
    exact ⟨E.X i, E.f i, E.sieve₀_f i, hi⟩
  hasWidePullback _ _ _ _ _ := inferInstance
  widePullback_mem {_} hU {E} hE n a _ := by
    refine ⟨?_, hU.2.of_subset
      (SetLike.coe_subset_coe.2 (leOfHom (WidePullback.base fun k ↦ E.f (a k))))⟩
    rw [CompleteLattice.widePullback_eq_iInf, Opens.coe_iInf, ← Set.sInter_range]
    exact hU.2.isCompact_sInter_of_nonempty (Set.finite_range _) (Set.range_nonempty _)
      (Set.forall_mem_range.2 fun k ↦ SetLike.coe_subset_coe.2 (leOfHom (E.f (a k))))
      (Set.forall_mem_range.2 fun k ↦ (E.X (a k)).isOpen)
      (Set.forall_mem_range.2 fun k ↦ (mem_finiteCompactCoverings_iff.1 hE).2.1 _)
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
    obtain ⟨t, htU, ht⟩ := hU.1.elim_nhds_subcover (fun x ↦ (V x : Set X))
      fun x hx ↦ (V x).isOpen.mem_nhds (hxV x hx)
    let E : PreZeroHypercover.{u} U :=
      { I₀ := t
        X := fun x ↦ V x
        f := fun x ↦ (f x (htU x x.property)) }
    refine ⟨E, mem_finiteCompactCoverings_iff.2 ⟨inferInstanceAs (Finite t),
      fun x ↦ hVc _ (htU _ x.property), fun x hx ↦ ?_⟩, ?_⟩
    · obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (ht hx)
      exact ⟨⟨y, hy⟩, hxy⟩
    · refine (Sieve.generate_le_iff _ _).2 ?_
      rintro _ _ ⟨x⟩
      exact hf _ (htU _ x.property)

/-- On a space with a basis of quasi-compact open sets, the cohomology of a quasi-compact and
quasi-separated open set commutes with filtered colimits of abelian sheaves. -/
theorem preservesColimitsOfShape_cohomologyPresheafFunctor_comp_evaluation [PrespectralSpace X]
    {U : Opens X} (hU : IsCompact (U : Set X)) (hU' : IsQuasiSeparated (U : Set X)) (n : ℕ)
    (I : Type w) [Category.{w'} I] [EssentiallySmall.{u} I] [IsFiltered I] :
    PreservesColimitsOfShape I
      (Sheaf.cohomologyPresheafFunctor.{u} (Opens.grothendieckTopology X) n ⋙
        (evaluation _ _).obj (op U)) :=
  (isFiniteCechBasis_finiteCompactCoverings
    (X := X)).preservesColimitsOfShape_cohomologyPresheafFunctor_comp_evaluation ⟨hU, hU'⟩ n I

/-- On a space with a basis of quasi-compact open sets, the sections of abelian sheaves over a
quasi-compact and quasi-separated open set commute with filtered colimits. -/
theorem preservesColimitsOfShape_sheafSections [PrespectralSpace X] {U : Opens X}
    (hU : IsCompact (U : Set X)) (hU' : IsQuasiSeparated (U : Set X)) (I : Type w)
    [Category.{w'} I] [EssentiallySmall.{u} I] [IsFiltered I] :
    PreservesColimitsOfShape I
      ((sheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj (op U)) :=
  (isFiniteCechBasis_finiteCompactCoverings (X := X)).preservesColimitsOfShape_sheafSections
    ⟨hU, hU'⟩ I

/-- On a space with a basis of quasi-compact open sets, the sections of sheaves of modules over a
quasi-compact and quasi-separated open set commute with filtered colimits. -/
theorem preservesColimitsOfShape_sheafSections_moduleCat (Λ : Type u) [Ring Λ] [PrespectralSpace X]
    {U : Opens X} (hU : IsCompact (U : Set X)) (hU' : IsQuasiSeparated (U : Set X)) (I : Type w)
    [Category.{w'} I] [EssentiallySmall.{u} I] [IsFiltered I] :
    PreservesColimitsOfShape I
      ((sheafSections (Opens.grothendieckTopology X) (ModuleCat.{u} Λ)).obj (op U)) := by
  have := GrothendieckTopology.instPreservesSheafification (Opens.grothendieckTopology X)
    (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})
  have h := isFiniteCechBasis_finiteCompactCoverings (X := X)
  exact h.preservesColimitsOfShape_sheafSections_moduleCat Λ ⟨hU, hU'⟩ I

/-- On a quasi-compact and quasi-separated space with a basis of quasi-compact open sets, sheaf
cohomology commutes with filtered colimits of abelian sheaves. -/
theorem preservesColimitsOfShape_functorH [CompactSpace X] [PrespectralSpace X]
    [QuasiSeparatedSpace X] (n : ℕ) (I : Type w) [Category.{w'} I] [EssentiallySmall.{u} I]
    [IsFiltered I] :
    PreservesColimitsOfShape I (Sheaf.functorH (Opens.grothendieckTopology X) n :
      Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} ⥤ AddCommGrpCat.{u}) :=
  (isFiniteCechBasis_finiteCompactCoverings (X := X)).preservesColimitsOfShape_functorH
    isTerminalTop ⟨isCompact_univ, isQuasiSeparated_univ⟩ n I

/-! ### Sequential colimits -/

section Sequence

variable {G : ℕ → TopCat.Sheaf AddCommGrpCat.{u} X} (f : ∀ n, G n ⟶ G (n + 1))
  {c : Cocone (Functor.ofSequence f)}

/-- The cocone over `Hⁿ(G 0) → Hⁿ(G 1) → ⋯` with vertex `Hⁿ(c.pt)` and the maps induced by those
of `c`. -/
private noncomputable abbrev functorHCocone (c : Cocone (Functor.ofSequence f)) (n : ℕ) :
    Cocone (Functor.ofSequence fun k ↦
      (Sheaf.functorH (Opens.grothendieckTopology X) n).map (f k)) :=
  (Cocone.precompose (Functor.ofSequenceCompIso f (Sheaf.functorH _ n)).inv).obj
    ((Sheaf.functorH _ n).mapCocone c)

/-- The maps of `functorHCocone` are induced by those of `c`. -/
private theorem functorHCocone_ι_app (n k : ℕ) :
    (functorHCocone f c n).ι.app k = (Sheaf.functorH _ n).map (c.ι.app k) := by
  simp only [Cocone.precompose_obj_ι, NatTrans.comp_app, Functor.ofSequenceCompIso_inv_app,
    Functor.mapCocone_ι_app]
  -- The identity is that of `Hⁿ(G k)`, while the source of the map is written as the cohomology of
  -- the `k`-th object of the sequence, so `simp` does not see `Category.id_comp` apply.
  exact Category.id_comp _

variable [CompactSpace X] [PrespectralSpace X] [QuasiSeparatedSpace X]

/-- On a quasi-compact and quasi-separated space with a basis of quasi-compact open sets, let `c` be
a colimit cocone over a sequence `G 0 → G 1 → ⋯` of abelian sheaves. Then `Hⁿ(c.pt)` is the colimit
of `Hⁿ(G 0) → Hⁿ(G 1) → ⋯`: a cocone over the latter is a colimit cocone as soon as its vertex is
identified with `Hⁿ(c.pt)`, compatibly with the maps induced by those of `c`. -/
noncomputable def isColimitFunctorHOfSequence (hc : IsColimit c) (n : ℕ)
    {c' : Cocone (Functor.ofSequence fun k ↦
      (Sheaf.functorH (Opens.grothendieckTopology X) n).map (f k))}
    (e : (Sheaf.functorH _ n).obj c.pt ≅ c'.pt)
    (he : ∀ k, (Sheaf.functorH _ n).map (c.ι.app k) ≫ e.hom = c'.ι.app k) : IsColimit c' :=
  have := preservesColimitsOfShape_functorH.{0, 0, u} (X := X) n ℕ
  Functor.isColimitOfPreservesOfSequence _ hc (fun _ ↦ rfl) e he

/-- `functorHCocone` is a colimit cocone. -/
private noncomputable def isColimitFunctorHCocone (hc : IsColimit c) (n : ℕ) :
    IsColimit (functorHCocone f c n) :=
  isColimitFunctorHOfSequence f hc n (Iso.refl _) fun k ↦ by
    rw [functorHCocone_ι_app, Iso.refl_hom]
    -- The target of the map is written as the `k`-th object of the constant functor at `Hⁿ(c.pt)`,
    -- so `rw` and `simp` do not see `Category.comp_id` apply.
    exact Category.comp_id _

/-- On a quasi-compact and quasi-separated space with a basis of quasi-compact open sets, every
class of `Hⁿ(c.pt)`, for `c` a colimit cocone over a sequence `G 0 → G 1 → ⋯` of abelian sheaves,
is the image of a class of some `Hⁿ(G k)` under the map induced by `c.ι.app k`. -/
theorem isColimit_ofSequence_exists_H_map_eq (hc : IsColimit c) {n : ℕ} (x : Sheaf.H c.pt n) :
    ∃ (k : ℕ) (y : Sheaf.H (G k) n), Sheaf.H.map (c.ι.app k) n y = x := by
  have := preservesSmallestFilteredColimits_of_preservesFilteredColimits
    (CategoryTheory.forget AddCommGrpCat.{u})
  obtain ⟨k, y, hy⟩ := Concrete.isColimit_exists_rep _ (isColimitFunctorHCocone f hc n) x
  simp only [functorHCocone_ι_app, Sheaf.functorH_map] at hy
  -- `hy` applies `AddCommGrpCat.ofHom (Sheaf.H.map _ n)` to `y`, whose type is written as the
  -- `k`-th object of the sequence, so `AddCommGrpCat.ofHom_apply` does not match syntactically.
  exact ⟨k, y, hy⟩

end Sequence

/-! ### Sequential colimits along an endomorphism -/

section Endomorphism

variable {G : TopCat.Sheaf AddCommGrpCat.{u} X} (φ : G ⟶ G)
  {c : Cocone (Functor.ofSequence fun _ : ℕ ↦ φ)}
  [CompactSpace X] [PrespectralSpace X] [QuasiSeparatedSpace X]

/-- On a quasi-compact and quasi-separated space with a basis of quasi-compact open sets, let `c` be
a colimit cocone over `G →φ G →φ ⋯`. The image in `Hⁿ(c.pt)` of a class `y` of `Hⁿ(G)` under the
map induced by `c.ι.app k` vanishes if and only if some iterate of the map induced by `φ` kills
`y`. -/
theorem isColimit_ofSequence_H_map_eq_zero_iff (hc : IsColimit c) {n : ℕ} (k : ℕ)
    (y : Sheaf.H G n) :
    Sheaf.H.map (c.ι.app k) n y = 0 ↔ ∃ m, (⇑(Sheaf.H.map φ n))^[m] y = 0 := by
  have := preservesSmallestFilteredColimits_of_preservesFilteredColimits
    (CategoryTheory.forget AddCommGrpCat.{u})
  have h := Concrete.isColimit_ofSequence_rep_eq_iff_exists_iterate _
    (isColimitFunctorHCocone (fun _ ↦ φ) hc n) k y 0
  simp only [functorHCocone_ι_app, Sheaf.functorH_map, map_zero, iterate_map_zero] at h
  -- As in `isColimit_ofSequence_exists_H_map_eq`, `h` is the claim up to
  -- `AddCommGrpCat.ofHom_apply`.
  exact h

/-- On a quasi-compact and quasi-separated space with a basis of quasi-compact open sets, let `c` be
a colimit cocone over `G →φ G →φ ⋯`. Then `Hⁿ(c.pt)` vanishes if and only if the map induced by `φ`
on `Hⁿ(G)` is locally nilpotent: every class is killed by some iterate. -/
theorem isColimit_ofSequence_subsingleton_H_iff (hc : IsColimit c) {n : ℕ} :
    Subsingleton (Sheaf.H c.pt n) ↔ ∀ y : Sheaf.H G n, ∃ m, (⇑(Sheaf.H.map φ n))^[m] y = 0 := by
  refine ⟨fun _ y ↦ (isColimit_ofSequence_H_map_eq_zero_iff φ hc 0 y).1
    (Subsingleton.elim (α := Sheaf.H c.pt n) _ _),
    fun h ↦ subsingleton_of_forall_eq 0 fun x ↦ ?_⟩
  obtain ⟨k, y, rfl⟩ := isColimit_ofSequence_exists_H_map_eq _ hc x
  exact (isColimit_ofSequence_H_map_eq_zero_iff φ hc k y).2 (h y)

end Endomorphism

end TauCeti.Topology
