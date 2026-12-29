/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.EpiMono
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.Topology.Sheaves.Abelian
public import TauCeti.Topology.Sheaves.Cohomology.Instances
public import TauCeti.Topology.Spectral.WLocal.Basic
import Mathlib.Topology.Sheaves.LocalPredicate
import TauCeti.Algebra.Homology.Ext.Basic
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.CategoryTheory.Sites.SheafCohomology.FreeYoneda
import TauCeti.CategoryTheory.Sites.SheafCohomology.LongExactSequence
import TauCeti.CategoryTheory.Sites.SheafCohomology.Terminal
import TauCeti.Topology.Sets.Opens
import TauCeti.Topology.Sheaves.Cohomology.Restriction
import TauCeti.Topology.Sheaves.DisjointGluing
import TauCeti.Topology.Sheaves.Exact
import TauCeti.Topology.Sheaves.LocallyConstant.Basic

/-!
# Split open covers and exactness of global sections

An open cover `𝒰` of a topological space `X` splits when it admits a locally constant choice, at
every point `x`, of a member of `𝒰` containing `x` (`TauCeti.OpenCoversSplit`). Spaces all of whose
open covers split are those on which taking global sections of sheaves is exact. This is the
topological input to the cohomology of totally disconnected perfectoid spaces: their sheaf
cohomology vanishes in positive degrees.

This file proves Fargues' characterisation (`TauCeti.openCoversSplit_tfae`): for any topological
space `X`, the following are equivalent.
1. Every open cover of `X` splits.
2. Every epimorphism of sheaves of sets on `X` is surjective on global sections.
3. Every epimorphism of sheaves of abelian groups on `X` is surjective on global sections.
4. Every sheaf of abelian groups on `X` has vanishing cohomology in positive degrees.
5. Every sheaf of abelian groups on `X` has vanishing first cohomology.

For a spectral space these are also equivalent to every connected component having a unique closed
point (`TauCeti.openCoversSplit_iff`); the six conditions together are
`TauCeti.openCoversSplit_tfae_of_spectralSpace`.

A global section of the target of a locally surjective map of sheaves, for instance of an
epimorphism, lifts on the members of an open cover. If the cover splits, the lifts restrict to the
pairwise disjoint opens on which the splitting is constant, and glue
(`TauCeti.OpenCoversSplit.surjective_app_top_of_isLocallySurjective`).
Conversely, the locally constant choices of members of an open cover `𝒰` form a sheaf of sets, and
its map to the terminal sheaf is an epimorphism whose global preimages are exactly the splittings
of `𝒰`. For abelian groups, the locally constant integer combinations of members of `𝒰`
containing the point form a sheaf, and summing coefficients is an epimorphism onto the locally
constant integer multiples of `X` itself; a global preimage of `1` has nonzero coefficients
everywhere, and choosing one of them is a splitting. Positive-degree vanishing follows by
dimension shifting along an embedding into an injective sheaf, and vanishing of `H¹` gives back
the surjectivity of global sections by the long exact cohomology sequence.

## Main results

* `TauCeti.OpenCoversSplit.surjective_app_top_of_isLocallySurjective`,
  `TauCeti.OpenCoversSplit.surjective_app_top_of_epi`: if the open covers of `X` split, every
  locally surjective map of sheaves valued in a concrete category, and every epimorphism of
  sheaves of sets, abelian groups or modules, is surjective on global sections.
* `TauCeti.openCoversSplit_iff_surjective_app_top_of_epi_types`,
  `TauCeti.openCoversSplit_iff_surjective_app_top_of_epi_addCommGrp`: the converses for sheaves of
  sets and of abelian groups.
* `TauCeti.OpenCoversSplit.subsingleton_H_succ`: if the open covers of `X` split, every sheaf of
  abelian groups on `X` has vanishing cohomology in positive degrees.
* `TauCeti.OpenCoversSplit.subsingleton_H'_succ_of_isClosed`: if the open covers of `X` split,
  the same vanishing holds on every open subset of `X` which is also closed.
* `TauCeti.openCoversSplit_tfae`: Fargues' characterisation.
* `TauCeti.openCoversSplit_tfae_of_spectralSpace`: Fargues' characterisation on a spectral space,
  adding that every connected component has a unique closed point.

## References

* P. Scholze, *Étale cohomology of diamonds*, arXiv:1709.07343, §7, Lemma 7.2 and its proof.
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace Topology

universe u u' v' w

namespace TauCeti

section ConcreteCategory

variable {X : TopCat.{u}}
  {A : Type u'} [Category.{v'} A] {FA : A → A → Type*} {CA : A → Type w}
  [∀ a b, FunLike (FA a b) (CA a) (CA b)] [ConcreteCategory.{w} A FA]
  [(Opens.grothendieckTopology X).HasSheafCompose (CategoryTheory.forget A)]

/-- If every open cover of `X` splits, every locally surjective map of sheaves on `X`, valued in
a concrete category, is surjective on global sections. -/
theorem OpenCoversSplit.surjective_app_top_of_isLocallySurjective (hX : OpenCoversSplit X)
    {F G : CategoryTheory.Sheaf (Opens.grothendieckTopology X) A} (π : F ⟶ G)
    [CategoryTheory.Sheaf.IsLocallySurjective π] :
    Function.Surjective (π.hom.app (op ⊤)) := by
  intro s
  -- lift `s` near every point `x`, on an open `V x`, to a section `t x` of `F`
  choose V f hlift hxV using fun x : X ↦
    CategoryTheory.Presheaf.imageSieve_mem (Opens.grothendieckTopology X) π.hom s x trivial
  choose t ht using hlift
  obtain ⟨g, hg, hglc⟩ := hX.exists_isLocallyConstant_index (U := fun x ↦ (V x : Set X))
    (fun x ↦ (V x).isOpen) (Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.2 ⟨x, hxV x⟩)
  let W : X → Opens X := fun y ↦ ⟨g ⁻¹' {y}, hglc.isOpen_fiber y⟩
  have hWV (y : X) : W y ≤ V y := fun x (hx : g x = y) ↦ hx ▸ hg x
  have hW : ⊤ ≤ iSup W := fun x _ ↦ Opens.mem_iSup.2 ⟨g x, rfl⟩
  have hF : TopCat.Presheaf.IsSheaf (F.obj ⋙ forget A) :=
    GrothendieckTopology.HasSheafCompose.isSheaf _ F.property
  have hG : TopCat.Presheaf.IsSheaf (G.obj ⋙ forget A) :=
    GrothendieckTopology.HasSheafCompose.isSheaf _ G.property
  -- the lifts `t y`, restricted to the pairwise disjoint fibres `W y` of `g`, glue
  have hdisj : Pairwise (Function.onFun Disjoint W) := fun y z hyz ↦
    disjoint_iff.2 (eq_bot_iff.2 fun x hx ↦ hyz (hx.1.symm.trans hx.2))
  obtain ⟨u, hu⟩ := hF.exists_isGluing_of_pairwise_disjoint hdisj
    fun y ↦ F.obj.map (homOfLE (hWV y)).op (t y)
  refine ⟨F.obj.map (homOfLE hW).op u, ?_⟩
  -- the image of the gluing `u` is the restriction of `s`, by uniqueness of gluings in `G`
  have key : π.hom.app (op (iSup W)) u = G.obj.map (homOfLE le_top).op s := by
    let sg : ∀ y, (G.obj ⋙ forget A).obj (op (W y)) := fun y ↦ G.obj.map (homOfLE le_top).op s
    have hcompat' : TopCat.Presheaf.IsCompatible (G.obj ⋙ forget A) W sg := fun y z ↦ by
      -- the restriction maps of `G.obj ⋙ forget A` are those of `G` applied to elements
      change G.obj.map _ (G.obj.map _ s) = G.obj.map _ (G.obj.map _ s)
      rw [← Functor.map_comp_apply, ← Functor.map_comp_apply]
      rfl
    obtain ⟨_, -, huniq⟩ := TopCat.Presheaf.IsSheaf.isSheafUniqueGluing_types hG sg hcompat'
    refine (huniq _ fun y ↦ ?_).trans (huniq _ fun y ↦ ?_).symm
    · -- the restriction maps of `G.obj ⋙ forget A` are those of `G` applied to elements
      change G.obj.map _ (π.hom.app _ u) = G.obj.map _ s
      rw [← NatTrans.naturality_apply]
      -- and conversely for `F`, to use that `u` glues the restricted lifts
      change π.hom.app _ ((F.obj ⋙ forget A).map _ u) = _
      rw [hu y, NatTrans.naturality_apply, ht y, ← Functor.map_comp_apply]
      rfl
    · exact (Functor.map_comp_apply _ _ _ s).symm
  rw [NatTrans.naturality_apply, key, ← Functor.map_comp_apply,
    Subsingleton.elim (_ ≫ _) (𝟙 (op ⊤)), G.obj.map_id, ConcreteCategory.id_apply]

/-- If every open cover of `X` splits, every epimorphism of sheaves on `X` valued in a concrete
category satisfying the hypotheses of `CategoryTheory.Sheaf.isLocallySurjective_iff_epi'` (for
instance sets, abelian groups or modules) is surjective on global sections. -/
theorem OpenCoversSplit.surjective_app_top_of_epi
    [ConcreteCategory.HasFunctorialSurjectiveInjectiveFactorization A]
    [(Opens.grothendieckTopology X).WEqualsLocallyBijective A]
    [HasSheafify (Opens.grothendieckTopology X) A]
    [Balanced (CategoryTheory.Sheaf (Opens.grothendieckTopology X) A)] (hX : OpenCoversSplit X)
    {F G : CategoryTheory.Sheaf (Opens.grothendieckTopology X) A} (π : F ⟶ G) [Epi π] :
    Function.Surjective (π.hom.app (op ⊤)) :=
  have := (CategoryTheory.Sheaf.isLocallySurjective_iff_epi' _ π).2 inferInstance
  hX.surjective_app_top_of_isLocallySurjective π

end ConcreteCategory

variable {X : TopCat.{u}}

/-! ### Sheaves of choices of members of an open cover -/

/-- The sheaf of locally constant choices, at each point `x`, of a member of `𝒰` containing `x`.
Its global sections are the splittings of `𝒰` in the sense of `TauCeti.OpenCoversSplit`. -/
private def coverChoiceSheaf (𝒰 : Set (Set X)) : TopCat.Sheaf (Type u) X :=
  TopCat.subsheafToTypes <|
    TopCat.isLocallyConstantLocalPredicate (T := fun x ↦ {U : Set X // U ∈ 𝒰 ∧ x ∈ U})
      fun _ ↦ Subtype.val

/-- The constant choice of a member `U ∈ 𝒰` on an open contained in `U`. -/
private def coverChoiceSheaf.const {𝒰 : Set (Set X)} {U : Set X} (hU : U ∈ 𝒰) {V : Opens X}
    (hV : (V : Set X) ⊆ U) : (coverChoiceSheaf 𝒰).obj.obj (op V) :=
  ⟨fun x ↦ ⟨U, hU, hV x.property⟩,
    (TopCat.isLocallyConstantLocalPredicate_pred _ _).2 (IsLocallyConstant.const U)⟩

/-- The map from the sheaf of choices of members of `𝒰` to the sheaf of choices of `Set.univ`,
which has a single section over every open. -/
private def coverChoiceSheaf.toUniv (𝒰 : Set (Set X)) :
    coverChoiceSheaf 𝒰 ⟶ coverChoiceSheaf {Set.univ} :=
  ObjectProperty.homMk
    { app _ := TypeCat.ofHom fun _ ↦ coverChoiceSheaf.const rfl (Set.subset_univ _)
      naturality _ _ _ := rfl }

/-- **Fargues' set-valued criterion**: the open covers of a topological space `X` split if and only
if every epimorphism of sheaves of sets on `X` is surjective on global sections. -/
theorem openCoversSplit_iff_surjective_app_top_of_epi_types :
    OpenCoversSplit X ↔ ∀ ⦃F G : TopCat.Sheaf (Type u) X⦄ (π : F ⟶ G) [Epi π],
      Function.Surjective (π.hom.app (op ⊤)) := by
  refine ⟨fun hX _ _ π _ ↦ hX.surjective_app_top_of_epi π, fun h ↦ ?_⟩
  rw [openCoversSplit_iff_isLocallyConstant]
  intro 𝒰 h𝒰o h𝒰c
  have : Epi (coverChoiceSheaf.toUniv 𝒰) := by
    refine TopCat.Sheaf.epi_of_isBasis (Opens.isBasis_setOf_exists_mem_subset h𝒰o h𝒰c) _
      fun _ ⟨U, hU, hVU⟩ t ↦ ?_
    -- the only member of `{Set.univ}` is `Set.univ`, so all sections of the target agree
    exact ⟨coverChoiceSheaf.const hU hVU,
      Subtype.ext <| funext fun x ↦ Subtype.ext (t.val x).property.1.symm⟩
  obtain ⟨f, -⟩ := h (coverChoiceSheaf.toUniv 𝒰) (coverChoiceSheaf.const rfl (Set.subset_univ _))
  exact ⟨fun x ↦ (f.val ⟨x, trivial⟩).val, fun x ↦ (f.val ⟨x, trivial⟩).property,
    ((TopCat.isLocallyConstantLocalPredicate_pred _ _).1 f.property).comp_continuous
      (by fun_prop)⟩

/-! ### Sheaves of integer combinations of members of an open cover -/

/-- The finitely supported integer combinations of members of `𝒰` containing `x`. -/
private abbrev CoverCombination (𝒰 : Set (Set X)) (x : X) : Type u :=
  Finsupp.supported ℤ ℤ {U : Set X | U ∈ 𝒰 ∧ x ∈ U}

/-- Integer combinations of members of `𝒰` which are locally constant as functions to
`Set X →₀ ℤ`. -/
private def coverCombinationPredicate (𝒰 : Set (Set X)) :
    TopCat.LocalPredicate (CoverCombination 𝒰) :=
  TopCat.isLocallyConstantLocalPredicate fun _ a ↦ (a : Set X →₀ ℤ)

/-- The locally constant integer combinations of members of `𝒰`, over an open `V`, as a subgroup
of all functions on `V`. -/
private def coverCombinationSubgroup (𝒰 : Set (Set X)) (V : Opens X) :
    AddSubgroup (∀ x : V, CoverCombination 𝒰 x) where
  carrier := {f | (coverCombinationPredicate 𝒰).pred f}
  add_mem' {f g} hf hg := (TopCat.isLocallyConstantLocalPredicate_pred _ _).2
    (((TopCat.isLocallyConstantLocalPredicate_pred _ _).1 hf).add
        ((TopCat.isLocallyConstantLocalPredicate_pred _ _).1 hg) :
      IsLocallyConstant fun x ↦ (f x : Set X →₀ ℤ) + g x)
  zero_mem' := (TopCat.isLocallyConstantLocalPredicate_pred _ _).2 (IsLocallyConstant.const 0)
  neg_mem' {f} hf := (TopCat.isLocallyConstantLocalPredicate_pred _ _).2
    (((TopCat.isLocallyConstantLocalPredicate_pred _ _).1 hf).neg :
      IsLocallyConstant fun x ↦ -(f x : Set X →₀ ℤ))

/-- The presheaf of abelian groups of locally constant integer combinations of members of `𝒰`
containing the point. -/
private noncomputable def coverCombinationPresheaf (𝒰 : Set (Set X)) :
    X.Presheaf AddCommGrpCat.{u} where
  obj V := AddCommGrpCat.of (coverCombinationSubgroup 𝒰 V.unop)
  map i := AddCommGrpCat.ofHom
    { toFun f := ⟨fun x ↦ f.val (i.unop x),
        (coverCombinationPredicate 𝒰).res i.unop f.val f.property⟩
      map_zero' := rfl
      map_add' _ _ := rfl }

/-- The sheaf of abelian groups of locally constant integer combinations of members of `𝒰`
containing the point: its underlying presheaf of sets is the subsheaf of functions cut out by a
local predicate. -/
private noncomputable def coverCombinationSheaf (𝒰 : Set (Set X)) :
    TopCat.Sheaf AddCommGrpCat.{u} X :=
  ⟨coverCombinationPresheaf 𝒰,
    (Presheaf.isSheaf_iff_isSheaf_comp _ _ (forget AddCommGrpCat)).2 <|
      TopCat.Presheaf.isSheaf_of_iso
        (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ rfl :
          TopCat.subpresheafToTypes (coverCombinationPredicate 𝒰).toPrelocalPredicate ≅
            coverCombinationPresheaf 𝒰 ⋙ forget AddCommGrpCat)
        (TopCat.subpresheafToTypes.isSheaf (coverCombinationPredicate 𝒰))⟩

/-- The combination `n • U` of a single member `U ∈ 𝒰`, for a locally constant coefficient `n`
on an open contained in `U`. -/
private noncomputable def coverCombinationSheaf.single {𝒰 : Set (Set X)} {U : Set X}
    (hU : U ∈ 𝒰) {V : Opens X} (hV : (V : Set X) ⊆ U) (n : V → ℤ) (hn : IsLocallyConstant n) :
    ToType ((coverCombinationSheaf 𝒰).obj.obj (op V)) :=
  ⟨fun x ↦ ⟨Finsupp.single U (n x), Finsupp.single_mem_supported ℤ _ ⟨hU, hV x.property⟩⟩,
    (TopCat.isLocallyConstantLocalPredicate_pred _ _).2
      (hn.comp (Finsupp.single U) : IsLocallyConstant fun x ↦ Finsupp.single U (n x))⟩

/-- The values of `coverCombinationSheaf.single`. -/
private lemma coverCombinationSheaf.coe_single_apply {𝒰 : Set (Set X)} {U : Set X}
    (hU : U ∈ 𝒰) {V : Opens X} (hV : (V : Set X) ⊆ U) (n : V → ℤ) (hn : IsLocallyConstant n)
    (x : V) :
    ((coverCombinationSheaf.single hU hV n hn).val x : Set X →₀ ℤ) = Finsupp.single U (n x) :=
  rfl

/-- Summing the coefficients of an integer combination of members of `𝒰`, as a map to the
integer combinations of `Set.univ`. -/
private noncomputable def coverCombinationSheaf.sum (𝒰 : Set (Set X)) :
    coverCombinationSheaf 𝒰 ⟶ coverCombinationSheaf {Set.univ} :=
  ObjectProperty.homMk
    { app _ := AddCommGrpCat.ofHom
        { toFun f := coverCombinationSheaf.single rfl (Set.subset_univ _)
            (fun x ↦ Finsupp.liftAddHom (fun _ ↦ AddMonoidHom.id ℤ) (f.val x : Set X →₀ ℤ))
            (((TopCat.isLocallyConstantLocalPredicate_pred _ _).1 f.property).comp _)
          map_zero' := Subtype.ext <| funext fun _ ↦ Subtype.ext <| by
            simp [coverCombinationSheaf.single]
          map_add' _ _ := Subtype.ext <| funext fun _ ↦ Subtype.ext <| by
            simp only [coverCombinationSheaf.single, AddSubgroup.coe_add, Pi.add_apply,
              Submodule.coe_add, map_add, Finsupp.single_add, AddMemClass.mk_add_mk] }
      naturality _ _ _ := rfl }

/-- The values of `coverCombinationSheaf.sum`. -/
private lemma coverCombinationSheaf.coe_sum_app_apply (𝒰 : Set (Set X)) (V : (Opens X)ᵒᵖ)
    (f : ToType ((coverCombinationSheaf 𝒰).obj.obj V)) (x : V.unop) :
    (((coverCombinationSheaf.sum 𝒰).hom.app V f).val x : Set X →₀ ℤ) =
      Finsupp.single Set.univ
        (Finsupp.liftAddHom (fun _ ↦ AddMonoidHom.id ℤ) (f.val x : Set X →₀ ℤ)) :=
  rfl

/-- **Fargues' abelian criterion**: the open covers of a topological space `X` split if and only
if every epimorphism of sheaves of abelian groups on `X` is surjective on global sections. -/
theorem openCoversSplit_iff_surjective_app_top_of_epi_addCommGrp :
    OpenCoversSplit X ↔ ∀ ⦃F G : TopCat.Sheaf AddCommGrpCat.{u} X⦄ (π : F ⟶ G) [Epi π],
      Function.Surjective (π.hom.app (op ⊤)) := by
  refine ⟨fun hX _ _ π _ ↦ hX.surjective_app_top_of_epi π, fun h ↦ ?_⟩
  rw [openCoversSplit_iff_isLocallyConstant]
  intro 𝒰 h𝒰o h𝒰c
  have : Epi (coverCombinationSheaf.sum 𝒰) := by
    refine TopCat.Sheaf.epi_of_isBasis (Opens.isBasis_setOf_exists_mem_subset h𝒰o h𝒰c) _
      fun _ ⟨U, hU, hVU⟩ t ↦ ?_
    refine ⟨coverCombinationSheaf.single hU hVU (fun x ↦ (t.val x : Set X →₀ ℤ) Set.univ)
      (((TopCat.isLocallyConstantLocalPredicate_pred _ _).1 t.property).comp
        fun a : Set X →₀ ℤ ↦ a Set.univ),
      Subtype.ext <| funext fun x ↦ Subtype.ext ?_⟩
    -- every value of `t` is supported on `{Set.univ}`
    have ht : (t.val x : Set X →₀ ℤ).support ⊆ {Set.univ} := fun W hW ↦
      Finset.mem_singleton.2 ((Finsupp.mem_supported _ _).1 (t.val x).property hW).1
    rw [coverCombinationSheaf.coe_sum_app_apply, coverCombinationSheaf.coe_single_apply,
      Finsupp.liftAddHom_apply_single, AddMonoidHom.id_apply]
    exact (Finsupp.support_subset_singleton.1 ht).symm
  obtain ⟨f, hf⟩ := h (coverCombinationSheaf.sum 𝒰)
    (coverCombinationSheaf.single rfl (Set.subset_univ _) (fun _ ↦ 1) (IsLocallyConstant.const 1))
  -- the coefficients of `f` sum to `1` at every point, so `f` has nonzero support everywhere
  have hne (x : X) : (f.val ⟨x, trivial⟩ : Set X →₀ ℤ).support.Nonempty := by
    refine Finsupp.support_nonempty_iff.2 fun h0 ↦ one_ne_zero (α := ℤ) ?_
    have hx := congrArg (fun g ↦ (g.val ⟨x, trivial⟩ : Set X →₀ ℤ)) hf
    simp only [coverCombinationSheaf.coe_sum_app_apply, h0, map_zero] at hx
    exact (Finsupp.single_injective _ hx).symm
  -- choose a member of the support, as a function of the value of `f` only
  let c : (Set X →₀ ℤ) → Set X := fun a ↦ if ha : a.support.Nonempty then ha.choose else ∅
  refine ⟨fun x ↦ c (f.val ⟨x, trivial⟩), fun x ↦ ?_,
    (((TopCat.isLocallyConstantLocalPredicate_pred _ _).1 f.property).comp c).comp_continuous
      (by fun_prop)⟩
  have hc : c (f.val ⟨x, trivial⟩) ∈ (f.val ⟨x, trivial⟩ : Set X →₀ ℤ).support := by
    simp only [c, hne x, ↓reduceDIte]
    exact (hne x).choose_spec
  exact (Finsupp.mem_supported _ _).1 (f.val ⟨x, trivial⟩).property hc

/-! ### Vanishing of cohomology -/

/-- If the open covers of `X` split, every sheaf of abelian groups on `X` has vanishing cohomology
in every positive degree. -/
theorem OpenCoversSplit.subsingleton_H_succ (hX : OpenCoversSplit X)
    (F : TopCat.Sheaf AddCommGrpCat.{u} X) (n : ℕ) : Subsingleton (F.H.{u} (n + 1)) := by
  rw [Sheaf.subsingleton_H_iff_subsingleton_H' F _ isTerminalTop]
  -- dimension shift along the embedding `0 ⟶ F ⟶ I ⟶ Q ⟶ 0` into an injective sheaf `I`
  have hI (F : TopCat.Sheaf AddCommGrpCat.{u} X) (m : ℕ) :
      Subsingleton ((Injective.under F).H'.{u} (m + 1) ⊤) := by
    rw [TauCeti.CategoryTheory.sheafH'_eq]
    exact Abelian.Ext.subsingleton_of_injective _ _ m
  induction n generalizing F with
  | zero =>
    exact Sheaf.H'.subsingleton_X₁_one (injectiveCokernelSequence_shortExact F) ⊤
      (hX.surjective_app_top_of_epi _) (hI F 0)
  | succ n ih =>
    exact Sheaf.H'.subsingleton_X₁ (injectiveCokernelSequence_shortExact F) ⊤ (n + 1) (ih _)
      (hI F (n + 1))

/-- If the open covers of `X` split, every sheaf of abelian groups on `X` has vanishing cohomology
in every positive degree on each open subset of `X` which is also closed. -/
theorem OpenCoversSplit.subsingleton_H'_succ_of_isClosed (hX : OpenCoversSplit X)
    (F : TopCat.Sheaf AddCommGrpCat.{u} X) {U : Opens X} (hU : IsClosed (U : Set X)) (n : ℕ) :
    Subsingleton (F.H'.{u} (n + 1) U) :=
  have := OpenCoversSplit.subsingleton_H_succ (X := TopCat.of U) (hU.openCoversSplit hX)
    (U.sheafRestrict.obj F) n
  (U.cohomologyPresheafObjIsoSheafRestrictH F
    (n + 1)).addCommGroupIsoToAddEquiv.toEquiv.subsingleton

/-- **Fargues' characterisation** of the topological spaces whose open covers split: the
following are equivalent for a topological space `X`.
1. Every open cover of `X` splits.
2. Every epimorphism of sheaves of sets on `X` is surjective on global sections.
3. Every epimorphism of sheaves of abelian groups on `X` is surjective on global sections.
4. Every sheaf of abelian groups on `X` has vanishing cohomology in positive degrees.
5. Every sheaf of abelian groups on `X` has vanishing first cohomology.

On a spectral space, these are also equivalent to every connected component containing a unique
closed point (`TauCeti.openCoversSplit_tfae_of_spectralSpace`). -/
theorem openCoversSplit_tfae : List.TFAE
    [OpenCoversSplit X,
      ∀ ⦃F G : TopCat.Sheaf (Type u) X⦄ (π : F ⟶ G) [Epi π],
        Function.Surjective (π.hom.app (op ⊤)),
      ∀ ⦃F G : TopCat.Sheaf AddCommGrpCat.{u} X⦄ (π : F ⟶ G) [Epi π],
        Function.Surjective (π.hom.app (op ⊤)),
      ∀ (F : TopCat.Sheaf AddCommGrpCat.{u} X) (n : ℕ), Subsingleton (F.H.{u} (n + 1)),
      ∀ F : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (F.H.{u} 1)] := by
  tfae_have 1 ↔ 2 := openCoversSplit_iff_surjective_app_top_of_epi_types
  tfae_have 1 ↔ 3 := openCoversSplit_iff_surjective_app_top_of_epi_addCommGrp
  tfae_have 1 → 4 := fun hX F n ↦ hX.subsingleton_H_succ F n
  tfae_have 4 → 5 := fun h F ↦ h F 0
  tfae_have 5 → 3 := fun h F G π _ ↦
    Sheaf.H'.g_hom_app_surjective (kernelSequence_shortExact π) ⊤
      ((Sheaf.subsingleton_H_iff_subsingleton_H' _ 1 isTerminalTop).1 (h _))
  tfae_finish

/-- **Fargues' characterisation** of the spectral spaces whose open covers split: the following
are equivalent for a spectral space `X`.
1. Every open cover of `X` splits.
2. Every connected component of `X` contains a unique closed point.
3. Every epimorphism of sheaves of sets on `X` is surjective on global sections.
4. Every epimorphism of sheaves of abelian groups on `X` is surjective on global sections.
5. Every sheaf of abelian groups on `X` has vanishing cohomology in positive degrees.
6. Every sheaf of abelian groups on `X` has vanishing first cohomology.

Conditions 1 and 2 are equivalent by `TauCeti.openCoversSplit_iff`, and the others by
`TauCeti.openCoversSplit_tfae`, which holds on any topological space. -/
theorem openCoversSplit_tfae_of_spectralSpace [SpectralSpace X] : List.TFAE
    [OpenCoversSplit X,
      ∀ x : X, ∃! y : X, y ∈ connectedComponent x ∧ IsClosed {y},
      ∀ ⦃F G : TopCat.Sheaf (Type u) X⦄ (π : F ⟶ G) [Epi π],
        Function.Surjective (π.hom.app (op ⊤)),
      ∀ ⦃F G : TopCat.Sheaf AddCommGrpCat.{u} X⦄ (π : F ⟶ G) [Epi π],
        Function.Surjective (π.hom.app (op ⊤)),
      ∀ (F : TopCat.Sheaf AddCommGrpCat.{u} X) (n : ℕ), Subsingleton (F.H.{u} (n + 1)),
      ∀ F : TopCat.Sheaf AddCommGrpCat.{u} X, Subsingleton (F.H.{u} 1)] := by
  have h := openCoversSplit_tfae (X := X)
  tfae_have 1 ↔ 2 := openCoversSplit_iff X
  tfae_have 1 ↔ 3 := h.out 1 2
  tfae_have 1 ↔ 4 := h.out 1 3
  tfae_have 1 ↔ 5 := h.out 1 4
  tfae_have 1 ↔ 6 := h.out 1 5
  tfae_finish

end TauCeti
