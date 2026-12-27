/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import Mathlib.CategoryTheory.SmallObject.TransfiniteCompositionLifting
public import Mathlib.Topology.Category.TopCat.Limits.Basic
public import Mathlib.Topology.Separation.Regular
public import TauCeti.Topology.Homotopy.Extension.Basic
import TauCeti.Topology.Category.TopCat.ClosedEmbedding
import TauCeti.Topology.Category.TopCat.Pushout

/-!
# Extending disjoint open sets along maps of `TopCat`

A map `f : X ⟶ Y` of topological spaces *extends disjoint open sets*
(`TauCeti.TopCat.extendsDisjointOpens`) if every pair of disjoint open subsets of `X` is the
preimage of a pair of disjoint open subsets of `Y` (`TauCeti.TopCat.extendsDisjointOpens_iff`).
A pair of disjoint open subsets of `X` is the same as a continuous map from `X` to the space
`TauCeti.TopCat.disjointOpensClassifier` of pairs of propositions which are not both true, a
subspace of the square of the Sierpiński space `Prop`. So these are the maps with the left lifting
property with respect to the map from that space to a point, and the general theory of lifting
properties shows that they are stable under cobase change, coproducts and transfinite composition.
In particular a relative cell complex in `TopCat` whose cells extend disjoint open sets extends
disjoint open sets. A map with a continuous retraction on a neighbourhood of its range extends
disjoint open sets (`TauCeti.TopCat.extendsDisjointOpens_of_continuousOn`), and so does an
inducing map whose range has the homotopy extension property
(`TauCeti.TopCat.extendsDisjointOpens_of_hasHomotopyExtensionProperty`).

The application is to Hausdorffness of cell complexes: two points separated by open sets stay
separated after a map which extends disjoint open sets.

* `TauCeti.TopCat.t2Space_of_isColimit`: the colimit of a filtered diagram of Hausdorff spaces is
  Hausdorff if the maps to the colimit extend disjoint open sets. For a sequence it suffices that
  the bonding maps extend disjoint open sets (`TauCeti.TopCat.t2Space_of_isColimit_nat`).
* `TauCeti.TopCat.t2Space_of_isPushout`: attaching a regular Hausdorff space `B` to a Hausdorff
  space `X` along a map `A ⟶ B` with closed range gives a Hausdorff space if the map from `X` to
  the result extends disjoint open sets, for instance if `A ⟶ B` does.
* `TauCeti.TopCat.t2Space_of_isPushout_of_isClosedEmbedding`: gluing two Hausdorff spaces along
  closed embeddings of a common subspace gives a Hausdorff space, with no regularity assumption.

All three rest on the description of the open sets of a colimit in `TopCat` through their preimages:
in a pushout square, two compatible pairs of disjoint open sets of the two sides glue to a pair of
disjoint open sets of the corner (`TauCeti.TopCat.exists_disjoint_isOpen_of_isPushout`).

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Appendix: the open neighbourhoods `N_ε(A)` of subsets of a cell complex, which are built cell by
  cell in the same way, and the proof of Proposition A.3 that cell complexes are normal.
-/

public section

open CategoryTheory Limits MorphismProperty Topology

universe w u

namespace TauCeti.TopCat

/-- The space classifying pairs of disjoint open sets: the pairs `(p, q)` of propositions which
are not both true, as a subspace of the square of the Sierpiński space `Prop`, lifted to universe
`u`. A pair `(U, V)` of disjoint open subsets of a space `X` corresponds to the continuous map
`x ↦ (x ∈ U, x ∈ V)`. -/
abbrev disjointOpensClassifier : TopCat.{u} :=
  TopCat.of (ULift.{u} {p : Prop × Prop // ¬(p.1 ∧ p.2)})

/-- The maps of `TopCat` which extend disjoint open sets: the maps with the left lifting property
with respect to the map from `TauCeti.TopCat.disjointOpensClassifier` to a point. By
`TauCeti.TopCat.extendsDisjointOpens_iff`, a map `f : X ⟶ Y` extends disjoint open sets if and
only if every pair of disjoint open subsets of `X` is the preimage under `f` of a pair of disjoint
open subsets of `Y`. -/
def extendsDisjointOpens : MorphismProperty TopCat.{u} :=
  (MorphismProperty.ofHoms fun _ : Unit ↦
    TopCat.isTerminalPUnit.from disjointOpensClassifier.{u}).llp

instance : extendsDisjointOpens.{u}.IsMultiplicative :=
  inferInstanceAs (MorphismProperty.llp _).IsMultiplicative

instance : extendsDisjointOpens.{u}.IsStableUnderRetracts :=
  inferInstanceAs (MorphismProperty.llp _).IsStableUnderRetracts

instance : extendsDisjointOpens.{u}.IsStableUnderCobaseChange :=
  inferInstanceAs (MorphismProperty.llp _).IsStableUnderCobaseChange

instance : IsStableUnderCoproducts.{w} extendsDisjointOpens.{u} :=
  inferInstanceAs (IsStableUnderCoproducts.{w} (MorphismProperty.llp _))

instance : extendsDisjointOpens.{u}.IsStableUnderTransfiniteComposition.{w} :=
  inferInstanceAs (MorphismProperty.llp _).IsStableUnderTransfiniteComposition

section Classifier

variable {X : TopCat.{u}}

/-- The map to `disjointOpensClassifier` classifying two disjoint open sets. -/
private def classify {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (h : Disjoint U V) :
    X ⟶ disjointOpensClassifier.{u} :=
  TopCat.ofHom ⟨fun x ↦ ULift.up ⟨(x ∈ U, x ∈ V), fun hx ↦ Set.disjoint_left.1 h hx.1 hx.2⟩,
    continuous_uliftUp.comp <|
      ((continuous_Prop.2 hU).prodMk (continuous_Prop.2 hV)).subtype_mk _⟩

private lemma setOf_classify_fst {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (h : Disjoint U V) : {x | (classify hU hV h x).down.val.1} = U :=
  rfl

private lemma setOf_classify_snd {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (h : Disjoint U V) : {x | (classify hU hV h x).down.val.2} = V :=
  rfl

private lemma preimage_setOf_fst {Y : TopCat.{u}} (f : X ⟶ Y)
    (σ : Y ⟶ disjointOpensClassifier.{u}) :
    f ⁻¹' {y | (σ y).down.val.1} = {x | ((f ≫ σ) x).down.val.1} :=
  rfl

private lemma preimage_setOf_snd {Y : TopCat.{u}} (f : X ⟶ Y)
    (σ : Y ⟶ disjointOpensClassifier.{u}) :
    f ⁻¹' {y | (σ y).down.val.2} = {x | ((f ≫ σ) x).down.val.2} :=
  rfl

private lemma isOpen_setOf_fst (σ : X ⟶ disjointOpensClassifier.{u}) :
    IsOpen {x | (σ x).down.val.1} :=
  continuous_Prop.1 <| continuous_fst.comp <| continuous_subtypeVal.comp <|
    continuous_uliftDown.comp σ.hom.continuous

private lemma isOpen_setOf_snd (σ : X ⟶ disjointOpensClassifier.{u}) :
    IsOpen {x | (σ x).down.val.2} :=
  continuous_Prop.1 <| continuous_snd.comp <| continuous_subtypeVal.comp <|
    continuous_uliftDown.comp σ.hom.continuous

private lemma disjoint_setOf (σ : X ⟶ disjointOpensClassifier.{u}) :
    Disjoint {x | (σ x).down.val.1} {x | (σ x).down.val.2} :=
  Set.disjoint_left.2 fun x h₁ h₂ ↦ (σ x).down.property ⟨h₁, h₂⟩

/-- Two maps to `disjointOpensClassifier` agree if they classify the same pair of open sets. -/
private lemma hom_ext_classifier {σ τ : X ⟶ disjointOpensClassifier.{u}}
    (h₁ : {x | (σ x).down.val.1} = {x | (τ x).down.val.1})
    (h₂ : {x | (σ x).down.val.2} = {x | (τ x).down.val.2}) : σ = τ := by
  ext x
  exacts [Set.ext_iff.1 h₁ x, Set.ext_iff.1 h₂ x]

end Classifier

/-- A map `f : X ⟶ Y` of `TopCat` extends disjoint open sets if and only if every pair of disjoint
open subsets of `X` is the preimage under `f` of a pair of disjoint open subsets of `Y`. -/
theorem extendsDisjointOpens_iff {X Y : TopCat.{u}} (f : X ⟶ Y) :
    extendsDisjointOpens f ↔ ∀ U V : Set X, IsOpen U → IsOpen V → Disjoint U V →
      ∃ U' V' : Set Y, IsOpen U' ∧ IsOpen V' ∧ Disjoint U' V' ∧ f ⁻¹' U' = U ∧ f ⁻¹' V' = V := by
  rw [extendsDisjointOpens, llp_ofHoms_iff_hasLiftingProperty]
  constructor
  · intro _ U V hU hV h
    have sq : CommSq (classify hU hV h) f (TopCat.isTerminalPUnit.from _)
        (TopCat.isTerminalPUnit.from Y) := ⟨TopCat.isTerminalPUnit.hom_ext _ _⟩
    exact ⟨_, _, isOpen_setOf_fst sq.lift, isOpen_setOf_snd sq.lift, disjoint_setOf sq.lift,
      by rw [preimage_setOf_fst, sq.fac_left, setOf_classify_fst],
      by rw [preimage_setOf_snd, sq.fac_left, setOf_classify_snd]⟩
  · intro h
    refine ⟨fun {σ _} sq ↦ ?_⟩
    obtain ⟨U', V', hU', hV', hUV', hU, hV⟩ :=
      h _ _ (isOpen_setOf_fst σ) (isOpen_setOf_snd σ) (disjoint_setOf σ)
    refine ⟨⟨⟨classify hU' hV' hUV', ?_, TopCat.isTerminalPUnit.hom_ext _ _⟩⟩⟩
    exact hom_ext_classifier (by rw [← preimage_setOf_fst, setOf_classify_fst, hU])
      (by rw [← preimage_setOf_snd, setOf_classify_snd, hV])

/-- A map `m : X ⟶ Y` of `TopCat` extends disjoint open sets if it has a continuous retraction
near its range, read through an inducing map `μ : X → Z`: a map `ρ : Y → Z` continuous on an open
neighbourhood `N` of the range of `m`, sending `N` into the range of `μ`, with `ρ ∘ m = μ`. An open
subset `μ ⁻¹' W` of `X` is then the trace of the open set `N ∩ ρ ⁻¹' W`, and these sets are
disjoint over disjoint sets. For the boundary sphere of a disk, `ρ` is the radial projection. -/
theorem extendsDisjointOpens_of_continuousOn {X Y : TopCat.{u}} {Z : Type*} [TopologicalSpace Z]
    (m : X ⟶ Y) {μ : X → Z} (hμ : IsInducing μ) {N : Set Y} (hN : IsOpen N) {ρ : Y → Z}
    (hρ : ContinuousOn ρ N) (hmN : ∀ x, m x ∈ N) (hρN : Set.MapsTo ρ N (Set.range μ))
    (hρm : ∀ x, ρ (m x) = μ x) : extendsDisjointOpens m := by
  rw [extendsDisjointOpens_iff]
  intro U V hU hV hUV
  obtain ⟨W, hW, rfl⟩ := hμ.isOpen_iff.1 hU
  obtain ⟨W', hW', rfl⟩ := hμ.isOpen_iff.1 hV
  refine ⟨N ∩ ρ ⁻¹' W, N ∩ ρ ⁻¹' W', hρ.isOpen_inter_preimage hN hW,
    hρ.isOpen_inter_preimage hN hW', Set.disjoint_left.2 ?_, ?_, ?_⟩
  · rintro y ⟨hyN, hyW⟩ ⟨-, hyW'⟩
    obtain ⟨x, hx⟩ := hρN hyN
    rw [Set.mem_preimage, ← hx] at hyW hyW'
    exact Set.disjoint_left.1 hUV hyW hyW'
  · ext x
    simp [hmN, hρm]
  · ext x
    simp [hmN, hρm]

/-- **An inducing map whose image has the homotopy extension property extends disjoint open
sets.** If `m : X ⟶ Y` is inducing and `range m` has the homotopy extension property in `Y`, then
any two disjoint open subsets of `X` are the preimages under `m` of two disjoint open subsets
of `Y`. -/
theorem extendsDisjointOpens_of_hasHomotopyExtensionProperty {X Y : TopCat.{u}}
    (m : X ⟶ Y) (hm : IsInducing m) (h : HasHomotopyExtensionProperty (Set.range m)) :
    extendsDisjointOpens m := by
  -- A retraction `r` of `[0, 1] × Y` onto `{0} × Y ∪ [0, 1] × range m` sends the open
  -- neighbourhood `{y | 0 < (r (1, y)).1}` of `range m` into `[0, 1] × range m`, so
  -- `y ↦ (r (1, y)).2` is a continuous retraction of that neighbourhood onto `range m`.
  obtain ⟨r, hr, hr'⟩ := h.exists_retraction
  have hrm (x : X) : r (1, m x) = (1, m x) := hr' _ (mem_cylinderExtensionDomain_of_mem ⟨x, rfl⟩)
  refine extendsDisjointOpens_of_continuousOn m hm (N := {y | 0 < (r (1, y)).1})
    (isOpen_lt continuous_const (by fun_prop)) (ρ := fun y ↦ (r (1, y)).2)
    (by fun_prop : Continuous fun y ↦ (r (1, y)).2).continuousOn (fun x ↦ ?_) (fun y hy ↦ ?_)
    (fun x ↦ by simp [hrm])
  · simp [hrm]
  · exact (mem_cylinderExtensionDomain_iff.1 (hr (1, y))).resolve_left (ne_of_gt hy)

/-- If two points of a Hausdorff space `X` are mapped by `f : X ⟶ Y` to distinct points and `f`
extends disjoint open sets, then their images are separated by disjoint open sets of `Y`. -/
private lemma exists_disjoint_isOpen_apply {X Y : TopCat.{u}} [T2Space X] {f : X ⟶ Y}
    (hf : extendsDisjointOpens f) {x x' : X} (h : f x ≠ f x') :
    ∃ U V : Set Y, IsOpen U ∧ IsOpen V ∧ f x ∈ U ∧ f x' ∈ V ∧ Disjoint U V := by
  obtain ⟨U, V, hU, hV, hx, hx', hUV⟩ := t2_separation (ne_of_apply_ne f h)
  obtain ⟨U', V', hU', hV', hUV', rfl, rfl⟩ := (extendsDisjointOpens_iff f).1 hf U V hU hV hUV
  exact ⟨U', V', hU', hV', hx, hx', hUV'⟩

/-- The colimit of a filtered diagram of Hausdorff spaces is Hausdorff if the maps from the
spaces of the diagram to the colimit extend disjoint open sets. -/
theorem t2Space_of_isColimit {J : Type*} [Category J] [IsFilteredOrEmpty J] {F : J ⥤ TopCat.{u}}
    [∀ j, T2Space (F.obj j)] {c : Cocone F} (hc : IsColimit c)
    (h : ∀ j, extendsDisjointOpens (c.ι.app j)) : T2Space c.pt := by
  have hc' := isColimitOfPreserves (forget TopCat) hc
  refine ⟨fun y y' hyy' ↦ ?_⟩
  obtain ⟨i, x, hx⟩ := Types.jointly_surjective_of_isColimit hc' y
  obtain ⟨i', x', hx'⟩ := Types.jointly_surjective_of_isColimit hc' y'
  have hy : c.ι.app _ (F.map (IsFiltered.leftToMax i i') x) = y := by
    rw [← ConcreteCategory.comp_apply, c.w]
    exact hx
  have hy' : c.ι.app _ (F.map (IsFiltered.rightToMax i i') x') = y' := by
    rw [← ConcreteCategory.comp_apply, c.w]
    exact hx'
  rw [← hy, ← hy'] at hyy' ⊢
  exact exists_disjoint_isOpen_apply (h _) hyy'

/-- The colimit of a sequence of Hausdorff spaces in `TopCat` is Hausdorff if the bonding maps
extend disjoint open sets, for instance if they are embeddings whose images have the homotopy
extension property (`TauCeti.TopCat.extendsDisjointOpens_of_hasHomotopyExtensionProperty`). -/
theorem t2Space_of_isColimit_nat {F : ℕ ⥤ TopCat.{u}} [∀ n, T2Space (F.obj n)]
    (hF : ∀ n : ℕ, extendsDisjointOpens (F.map (homOfLE n.le_succ))) {c : Cocone F}
    (hc : IsColimit c) : T2Space c.pt :=
  -- Each map `F.obj n ⟶ c.pt` is a transfinite composition of the bonding maps from `n` on.
  let h : extendsDisjointOpens.TransfiniteCompositionOfShape ℕ (c.ι.app 0) :=
    { F := F
      isoBot := Iso.refl _
      incl := c.ι
      isColimit := hc
      map_mem n _ := hF n }
  t2Space_of_isColimit hc h.mem_incl_app

section Pushout

variable {A B X P : TopCat.{u}} {g : A ⟶ X} {m : A ⟶ B} {f : X ⟶ P} {g₂ : B ⟶ P}

/-- In a pushout square in `TopCat`, compatible pairs of disjoint open sets of the two sides glue
to a pair of disjoint open sets of the corner. -/
theorem exists_disjoint_isOpen_of_isPushout (sq : IsPushout g m f g₂) {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (h : Disjoint U V) {U' V' : Set B} (hU' : IsOpen U')
    (hV' : IsOpen V') (h' : Disjoint U' V') (hUU' : g ⁻¹' U = m ⁻¹' U')
    (hVV' : g ⁻¹' V = m ⁻¹' V') :
    ∃ W W' : Set P, IsOpen W ∧ IsOpen W' ∧ Disjoint W W' ∧ f ⁻¹' W = U ∧ f ⁻¹' W' = V ∧
      g₂ ⁻¹' W = U' ∧ g₂ ⁻¹' W' = V' := by
  have w : g ≫ classify hU hV h = m ≫ classify hU' hV' h' :=
    hom_ext_classifier
      (by rw [← preimage_setOf_fst, ← preimage_setOf_fst, setOf_classify_fst,
        setOf_classify_fst, hUU'])
      (by rw [← preimage_setOf_snd, ← preimage_setOf_snd, setOf_classify_snd,
        setOf_classify_snd, hVV'])
  let σ := sq.desc _ _ w
  exact ⟨_, _, isOpen_setOf_fst σ, isOpen_setOf_snd σ, disjoint_setOf σ,
    by rw [preimage_setOf_fst, sq.inl_desc, setOf_classify_fst],
    by rw [preimage_setOf_snd, sq.inl_desc, setOf_classify_snd],
    by rw [preimage_setOf_fst, sq.inr_desc, setOf_classify_fst],
    by rw [preimage_setOf_snd, sq.inr_desc, setOf_classify_snd]⟩

/-- In a pushout square in `TopCat` along a map `m : A ⟶ B` with closed range to a regular space,
a point coming from `B` but not from `A` is separated from every point coming from the other
side. -/
private lemma exists_disjoint_isOpen_of_isPushout_of_notMem [RegularSpace B]
    (sq : IsPushout g m f g₂) (hm : IsClosed (Set.range m)) {b : B} (hb : b ∉ Set.range m)
    (x : X) : ∃ W W' : Set P, IsOpen W ∧ IsOpen W' ∧ g₂ b ∈ W ∧ f x ∈ W' ∧ Disjoint W W' := by
  obtain ⟨t, ht, htc, htm⟩ := exists_mem_nhds_isClosed_subset (hm.isOpen_compl.mem_nhds hb)
  have hint : Disjoint (interior t) tᶜ := disjoint_compl_right.mono_left interior_subset
  obtain ⟨W, W', hW, hW', hWW', -, hfW', hg₂W, -⟩ := exists_disjoint_isOpen_of_isPushout sq
    isOpen_empty isOpen_univ (Set.empty_disjoint _) isOpen_interior htc.isOpen_compl hint
    (by
      ext a
      simpa using fun h ↦ htm (interior_subset h) ⟨a, rfl⟩)
    (by
      ext a
      simpa using fun h ↦ htm h ⟨a, rfl⟩)
  refine ⟨W, W', hW, hW', ?_, ?_, hWW'⟩
  · rw [← Set.mem_preimage, hg₂W]
    exact mem_interior_iff_mem_nhds.2 ht
  · rw [← Set.mem_preimage, hfW']
    trivial

/-- Attaching a regular Hausdorff space `B` to a Hausdorff space `X` along a map `m : A ⟶ B` with
closed range gives a Hausdorff space if the map from `X` extends disjoint open sets: in a pushout
square in `TopCat` with sides `m : A ⟶ B` and `f : X ⟶ P`, the corner `P` is Hausdorff. The
condition on `f` holds if `m` extends disjoint open sets, by `MorphismProperty.of_isPushout`. -/
theorem t2Space_of_isPushout (sq : IsPushout g m f g₂) [T2Space X] [T2Space B] [RegularSpace B]
    (hf : extendsDisjointOpens f) (hm : IsClosed (Set.range m)) : T2Space P := by
  have sq' := (forget TopCat).map_isPushout sq
  refine ⟨fun p q hpq ↦ ?_⟩
  obtain ⟨x, rfl⟩ | ⟨b, rfl, hb⟩ := Types.eq_or_eq_of_isPushout' sq' p <;>
    obtain ⟨x', rfl⟩ | ⟨b', rfl, hb'⟩ := Types.eq_or_eq_of_isPushout' sq' q
  · exact exists_disjoint_isOpen_apply hf hpq
  · obtain ⟨W, W', hW, hW', hb', hx, hWW'⟩ :=
      exists_disjoint_isOpen_of_isPushout_of_notMem sq hm hb' x
    exact ⟨W', W, hW', hW, hx, hb', hWW'.symm⟩
  · exact exists_disjoint_isOpen_of_isPushout_of_notMem sq hm hb x'
  · obtain ⟨U, U', hU, hU', hbU, hbU', hUU'⟩ := t2_separation (ne_of_apply_ne g₂ hpq)
    obtain ⟨W, W', hW, hW', hWW', -, -, hg₂W, hg₂W'⟩ := exists_disjoint_isOpen_of_isPushout sq
      isOpen_empty isOpen_empty (Set.empty_disjoint _) (hU.inter hm.isOpen_compl)
      (hU'.inter hm.isOpen_compl) (hUU'.mono Set.inter_subset_left Set.inter_subset_left)
      (by ext a; simp) (by ext a; simp)
    exact ⟨W, W', hW, hW', (Set.ext_iff.1 hg₂W b).2 ⟨hbU, hb⟩,
      (Set.ext_iff.1 hg₂W' b').2 ⟨hbU', hb'⟩, hWW'⟩

/-- An open set `U` of `X` with the image of the complement of an open set `S` of `A` removed, for
a closed embedding `g : A ⟶ X`, is open. -/
private lemma isOpen_diff_image_compl (hg : IsClosedEmbedding g) {U : Set X} (hU : IsOpen U)
    {S : Set A} (hS : IsOpen S) : IsOpen (U \ g '' Sᶜ) :=
  hU.sdiff (hg.isClosedMap _ hS.isClosed_compl)

/-- Removing from `U` the image of the complement of `S ⊆ g ⁻¹' U` under an injective map `g`
leaves a set whose preimage is `S`. -/
private lemma preimage_diff_image_compl (hg : Function.Injective g) {U : Set X} {S : Set A}
    (hSU : S ⊆ g ⁻¹' U) : g ⁻¹' (U \ g '' Sᶜ) = S := by
  rw [Set.preimage_sdiff, hg.preimage_image, Set.sdiff_compl, Set.inter_eq_right.2 hSU]

/-- In a pushout square in `TopCat`, a point `p` lies in an open set `W` of the corner whose
preimages are `U` and `U'` with the images of the complement of `g ⁻¹' U ∩ m ⁻¹' U'` removed, as
soon as all preimages of `p` lie in `U` and `U'`. -/
private lemma mem_of_preimage_eq_diff_image_compl (sq : IsPushout g m f g₂) {U : Set X}
    {U' : Set B} {W : Set P} (hW : f ⁻¹' W = U \ g '' (g ⁻¹' U ∩ m ⁻¹' U')ᶜ)
    (hW' : g₂ ⁻¹' W = U' \ m '' (g ⁻¹' U ∩ m ⁻¹' U')ᶜ) {p : P} (hp : f ⁻¹' {p} ⊆ U)
    (hp' : g₂ ⁻¹' {p} ⊆ U') : p ∈ W := by
  obtain ⟨x, rfl⟩ | ⟨b, rfl⟩ := (range_union_range_of_isPushout sq).symm ▸ Set.mem_univ p
  · rw [← Set.mem_preimage, hW]
    refine ⟨hp rfl, ?_⟩
    rintro ⟨a, ha, rfl⟩
    exact ha ⟨hp rfl, hp' (sq.w_apply a).symm⟩
  · rw [← Set.mem_preimage, hW']
    refine ⟨hp' rfl, ?_⟩
    rintro ⟨a, ha, rfl⟩
    exact ha ⟨hp (sq.w_apply a), hp' rfl⟩

/-- Gluing two Hausdorff spaces along closed embeddings of a common subspace gives a Hausdorff
space: in a pushout square in `TopCat` whose two legs `g : A ⟶ X` and `m : A ⟶ B` are closed
embeddings, the corner `P` is Hausdorff. Unlike `TauCeti.TopCat.t2Space_of_isPushout`, no
regularity is needed. -/
theorem t2Space_of_isPushout_of_isClosedEmbedding (sq : IsPushout g m f g₂) [T2Space X]
    [T2Space B] (hg : IsClosedEmbedding g) (hm : IsClosedEmbedding m) : T2Space P := by
  have hf := injective_of_isPushout sq hm.injective
  have hg₂ := injective_of_isPushout sq.flip hg.injective
  -- The preimages of two distinct points of `P` are disjoint and have at most one point each, so
  -- they are separated on each side.
  have hsep {Y : Type u} [TopologicalSpace Y] [T2Space Y] {h : Y → P} (hh : Function.Injective h)
      {p q : P} (hpq : p ≠ q) : SeparatedNhds (h ⁻¹' {p}) (h ⁻¹' {q}) :=
    .of_isCompact_isCompact (Set.subsingleton_singleton.preimage hh).isCompact
      (Set.subsingleton_singleton.preimage hh).isCompact
      ((Set.disjoint_singleton.2 hpq).preimage h)
  refine ⟨fun p q hpq ↦ ?_⟩
  obtain ⟨U, V, hU, hV, hpU, hqV, hUV⟩ := hsep hf hpq
  obtain ⟨U', V', hU', hV', hpU', hqV', hUV'⟩ := hsep hg₂ hpq
  -- Shrink the four sets so that the two sides of each pair agree along `A`.
  have hS := (hU.preimage g.hom.continuous).inter (hU'.preimage m.hom.continuous)
  have hT := (hV.preimage g.hom.continuous).inter (hV'.preimage m.hom.continuous)
  obtain ⟨W, W', hW, hW', hWW', hfW, hfW', hg₂W, hg₂W'⟩ := exists_disjoint_isOpen_of_isPushout sq
    (isOpen_diff_image_compl hg hU hS) (isOpen_diff_image_compl hg hV hT)
    (hUV.mono Set.sdiff_subset Set.sdiff_subset) (isOpen_diff_image_compl hm hU' hS)
    (isOpen_diff_image_compl hm hV' hT) (hUV'.mono Set.sdiff_subset Set.sdiff_subset)
    (by rw [preimage_diff_image_compl hg.injective Set.inter_subset_left,
      preimage_diff_image_compl hm.injective Set.inter_subset_right])
    (by rw [preimage_diff_image_compl hg.injective Set.inter_subset_left,
      preimage_diff_image_compl hm.injective Set.inter_subset_right])
  exact ⟨W, W', hW, hW', mem_of_preimage_eq_diff_image_compl sq hfW hg₂W hpU hpU',
    mem_of_preimage_eq_diff_image_compl sq hfW' hg₂W' hqV hqV', hWW'⟩

end Pushout

end TauCeti.TopCat
