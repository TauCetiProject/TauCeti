/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Lattice
public import Mathlib.Topology.Sheaves.KSheaf
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Colimit
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Total.Colimit
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import TauCeti.Topology.Sheaves.KSheaf.ToPresheaf

/-!
# Čech cohomology of K-presheaves for finite compact covers

Let `X` be a compact Hausdorff space. A *finite compact cover* of `X` is a finite indexed family of
compact subsets whose union is `X` (`TauCeti.Topology.FiniteCompactCover`). Ordered towards finer
covers, these form a small directed preorder: the pairwise intersections of two covers are a common
refinement, because compact subsets of a Hausdorff space are closed under finite intersections.

The compact subsets of `X` have finite products (intersections, with `X` as the empty product), so
every K-presheaf `F` on `X` has a Čech complex for each finite compact cover. Following Pardon
(Definition A.4.10), the compact-cover Čech cohomology of `F` is the colimit of the cohomology of
these Čech complexes over the finite compact covers, and the compact-cover Čech hypercohomology of a
complex of K-presheaves is the colimit of the cohomology of the total Čech complexes
(`TauCeti.Topology.compactCoverCechCohomology`,
`TauCeti.Topology.compactCoverCechHypercohomology`). The transition maps are induced by refinement
maps and do not depend on their choice; for complexes this is the total Čech prism of
`TauCeti.CategoryTheory.cechHypercohomology`. On the empty space both vanish, whatever the value of
the K-presheaf on the empty compact set.

The first two K-sheaf axioms, that `F(∅)` is terminal and that `F` takes the square of
`K₁ ∩ K₂ ⊆ K₁, K₂ ⊆ K₁ ∪ K₂` to a pullback square, already imply the sheaf condition for every
finite compact cover of a compact set (`TopCat.KPresheaf.isSheafFor_ofArrows`), by induction on
the number of members. Hence the augmentation of the Čech complex of every finite compact cover is
a quasi-isomorphism in degree `0`, and the degree `0` compact-cover Čech cohomology of `F` is
`F(X)` (Pardon, Lemma A.4.15; `TopCat.KPresheaf.compactCoverCechCohomologyZeroIso`). No local
compactness and no third K-sheaf axiom is used.

## Main definitions

* `TauCeti.Topology.FiniteCompactCover X`: finite indexed covers of `X` by compact sets, ordered
  towards refinements.
* `TauCeti.Topology.compactCoverCechCohomology X A n`: degree `n` Čech cohomology of K-presheaves on
  a compact Hausdorff space for finite compact covers.
* `TauCeti.Topology.compactCoverCechHypercohomology X A n`: degree `n` Čech hypercohomology of
  complexes of K-presheaves for finite compact covers (Pardon, Definition A.4.10).
* `TopCat.KPresheaf.compactCoverCechCohomologyZeroIso`: `F(X) ≅ H⁰(X; F)` for a K-presheaf
  satisfying the first two K-sheaf axioms (Pardon, Lemma A.4.15).

## Main results

* `TopCat.KPresheaf.isSheafFor_ofArrows`: a K-presheaf of types satisfying the first two K-sheaf
  axioms is a sheaf for every finite family of compact sets covering a compact set.
* `TopCat.KPresheaf.quasiIsoAt_cechAugmentation_zero`: under the same axioms, the augmentation of
  the Čech complex of a finite compact cover is a quasi-isomorphism in degree `0`.
* `TauCeti.Topology.isZero_compactCoverCechCohomology_obj_of_isEmpty`,
  `TauCeti.Topology.isZero_compactCoverCechHypercohomology_obj_of_isEmpty`: vanishing on the empty
  space.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), arXiv:1309.2370v6, Appendix A,
  Definitions A.1.4 and A.4.10 and Lemma A.4.15.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace

universe v v' u u'

namespace TauCeti.Topology

/-- A finite indexed cover of `X` by compact sets. The lifted index type lives in the universe of
`X`, so the collection of all these covers is small in that same universe. Repetitions and empty
members are allowed. A space with such a cover is compact. -/
@[ext]
structure FiniteCompactCover (X : Type u) [TopologicalSpace X] where
  /-- The number of indexed members, possibly zero. -/
  n : ℕ
  /-- The indexed compact sets; different indices may name the same set. -/
  compacts : ULift.{u} (Fin n) → Compacts X
  /-- The members cover the whole space. -/
  iUnion_eq_univ : ⋃ i, (compacts i : Set X) = Set.univ

namespace FiniteCompactCover

variable {X : Type u} [TopologicalSpace X]

/-- The native family underlying a finite compact cover. -/
@[simps]
abbrev toFormalCoproduct (U : FiniteCompactCover X) : FormalCoproduct.{u} (Compacts X) :=
  ⟨ULift (Fin U.n), U.compacts⟩

/-- Finite compact covers are ordered towards finer covers, forgetting the refinement function. -/
instance : Preorder (FiniteCompactCover X) where
  le U V := Nonempty (V.toFormalCoproduct ⟶ U.toFormalCoproduct)
  le_refl U := ⟨𝟙 _⟩
  le_trans _ _ _ hUV hVW := ⟨hVW.some ≫ hUV.some⟩

/-- Comparison of finite compact covers means existence of an actual refinement. -/
theorem le_iff (U V : FiniteCompactCover X) :
    U ≤ V ↔ Nonempty (V.toFormalCoproduct ⟶ U.toFormalCoproduct) := Iff.rfl

/-- Any finite family of compact sets covering `X` can be enumerated by a lifted `Fin n`, preserving
the entire indexed family up to a native formal-coproduct isomorphism. -/
theorem exists_iso {ι : Type u} [Finite ι] (K : ι → Compacts X)
    (hK : ⋃ i, (K i : Set X) = Set.univ) :
    ∃ V : FiniteCompactCover X, Nonempty (V.toFormalCoproduct ≅ FormalCoproduct.mk ι K) := by
  classical
  let := Fintype.ofFinite ι
  let e : ULift.{u} (Fin (Fintype.card ι)) ≃ ι := Equiv.ulift.trans (Fintype.equivFin ι).symm
  refine ⟨⟨Fintype.card ι, fun i ↦ K (e i), ?_⟩,
    ⟨FormalCoproduct.isoOfComponents e (fun _ ↦ Iso.refl _)⟩⟩
  rw [← hK]
  exact e.iSup_comp (g := fun i ↦ (K i : Set X))

/-- The cover of a compact space by the single compact set `X`. -/
instance [CompactSpace X] : Inhabited (FiniteCompactCover X) :=
  ⟨⟨1, fun _ ↦ ⊤, by simp only [Compacts.coe_top]; exact Set.iUnion_const _⟩⟩

/-- Any two finite compact covers of a Hausdorff space have a common refinement, by pairwise
intersections. -/
instance [T2Space X] : IsDirectedOrder (FiniteCompactCover X) where
  directed U V := by
    let W (i : ULift.{u} (Fin U.n) × ULift.{u} (Fin V.n)) := U.compacts i.1 ⊓ V.compacts i.2
    have hW : ⋃ i, (W i : Set X) = Set.univ := by
      simp only [W, Compacts.coe_inf, Set.iUnion_prod', ← Set.iUnion_inter_iUnion,
        U.iUnion_eq_univ, V.iUnion_eq_univ, Set.univ_inter]
    obtain ⟨T, ⟨e⟩⟩ := exists_iso W hW
    exact ⟨T, ⟨e.hom ≫ ⟨Prod.fst, fun _ ↦ homOfLE inf_le_left⟩⟩,
      ⟨e.hom ≫ ⟨Prod.snd, fun _ ↦ homOfLE inf_le_right⟩⟩⟩

/-- On a compact Hausdorff space the finite compact covers form a nonempty directed preorder, hence
a connected category. -/
instance [CompactSpace X] [T2Space X] : IsConnected (FiniteCompactCover X) :=
  IsFiltered.isConnected _

/-- The empty indexed family is a compact cover of the empty space. -/
def empty [IsEmpty X] : FiniteCompactCover X where
  n := 0
  compacts i := Fin.elim0 i.down
  iUnion_eq_univ := Subsingleton.elim _ _

@[simp]
theorem empty_n [IsEmpty X] : (empty : FiniteCompactCover X).n = 0 := (rfl)

/-- The empty cover refines every cover of the empty space, so it is a greatest element in the
refinement preorder. -/
theorem le_empty [IsEmpty X] (U : FiniteCompactCover X) : U ≤ empty :=
  ⟨⟨fun i ↦ Fin.elim0 i.down, fun i ↦ Fin.elim0 i.down⟩⟩

end FiniteCompactCover

/-! ### Compact-cover Čech cohomology and hypercohomology -/

section Cohomology

variable (X : TopCat.{u}) [CompactSpace X] [T2Space X] (A : Type u') [Category.{v'} A]
  [Preadditive A] [HasProducts.{u} A] [CategoryWithHomology A]
  [HasColimitsOfShape (FiniteCompactCover X) A]

/-- The degree `n` Čech cohomology of K-presheaves on a compact Hausdorff space `X` with values in
`A`: the colimit over the finite compact covers `U`, ordered by refinement, of the degree `n`
cohomology of the Čech complexes `Č(U, F)`. The transition maps are induced by refinement maps
(`TauCeti.CategoryTheory.cechCohomologyDiagram_map`). -/
abbrev compactCoverCechCohomology (n : ℕ) : ((Compacts X)ᵒᵖ ⥤ A) ⥤ A :=
  TauCeti.CategoryTheory.cechCohomology A FiniteCompactCover.toFormalCoproduct
    (fun _ _ h ↦ h) n

/-- **Compact-cover Čech cohomology vanishes on the empty space.** The only finite compact cover of
the empty space up to refinement is the empty family, whose Čech complex is zero, so the Čech
cohomology of every K-presheaf vanishes in every degree, even if its value on `∅` is nonzero. -/
theorem isZero_compactCoverCechCohomology_obj_of_isEmpty [IsEmpty X] (n : ℕ)
    (F : (Compacts X)ᵒᵖ ⥤ A) : IsZero ((compactCoverCechCohomology X A n).obj F) := by
  refine (IsZero.iff_id_eq_zero _).2
    (TauCeti.CategoryTheory.cechCohomology_obj_hom_ext fun U ↦ ?_)
  -- the structure map at `U` factors through the empty cover, whose Čech complex is zero
  have hzero : (TauCeti.CategoryTheory.cechCohomologyι
      (FiniteCompactCover.toFormalCoproduct (X := X)) (fun _ _ h ↦ h) n
        FiniteCompactCover.empty).app F = 0 :=
    have : IsEmpty (ULift.{u} (Fin (FiniteCompactCover.empty (X := X)).n)) :=
      inferInstanceAs (IsEmpty (ULift (Fin 0)))
    ((HomologicalComplex.homologyFunctor A _ n).map_isZero
      (TauCeti.CategoryTheory.isZero_cechComplexFunctor_obj
        (FiniteCompactCover.empty (X := X)).compacts F)).eq_of_src _ _
  have hι := NatTrans.congr_app
    (TauCeti.CategoryTheory.cechCohomologyDiagram_map_comp_cechCohomologyι
      (FiniteCompactCover.toFormalCoproduct (X := X)) (fun _ _ h ↦ h) n
      (homOfLE (FiniteCompactCover.le_empty U))) F
  rw [NatTrans.comp_app, hzero, comp_zero] at hι
  rw [← hι, zero_comp, zero_comp]

variable [HasZeroObject A] [HasCoproducts.{0} A]

/-- The degree `n` Čech hypercohomology of complexes of K-presheaves on a compact Hausdorff space
`X` with values in `A` (Pardon, Definition A.4.10): the colimit over the finite compact covers,
ordered by refinement, of the degree `n` cohomology of the total Čech complexes, with the
direct-sum total and differential `δ + (-1)^p d`. The transition maps are independent of the
refinement maps by the total Čech prism. -/
abbrev compactCoverCechHypercohomology (n : ℤ) : ((Compacts X)ᵒᵖ ⥤ CochainComplex A ℤ) ⥤ A :=
  TauCeti.CategoryTheory.cechHypercohomology A FiniteCompactCover.toFormalCoproduct
    (fun _ _ h ↦ h) n

/-- **Compact-cover Čech hypercohomology vanishes on the empty space**, for every complex of
K-presheaves, even one whose value on `∅` is nonzero. -/
theorem isZero_compactCoverCechHypercohomology_obj_of_isEmpty [IsEmpty X] (n : ℤ)
    (F : (Compacts X)ᵒᵖ ⥤ CochainComplex A ℤ) :
    IsZero ((compactCoverCechHypercohomology X A n).obj F) :=
  TauCeti.CategoryTheory.isZero_cechHypercohomology_obj _ _ n
    (fun U ↦ ⟨FiniteCompactCover.empty, FiniteCompactCover.le_empty U,
      inferInstanceAs (IsEmpty (ULift (Fin 0)))⟩) F

end Cohomology

end TauCeti.Topology

/-! ### Finite gluing for K-presheaves -/

namespace TopCat.KPresheaf

open TauCeti.Topology

variable {X : TopCat.{u}} [T2Space X]

section Types

variable (G : KPresheaf (Type v) X)

variable {G} (hG₀ : Nonempty (IsTerminal (G.obj (op ⊥))))
  (hG : ∀ {K₁ K₂ K₃ K₄ : Compacts X} (h : Lattice.BicartSq K₁ K₂ K₃ K₄),
    IsPullback (G.map (opHomOfLE h.le₂₄)) (G.map (opHomOfLE h.le₃₄)) (G.map (opHomOfLE h.le₁₂))
      (G.map (opHomOfLE h.le₁₃)))
  {ι : Type*} (K : ι → Compacts X)

include hG₀ hG

/-- Uniqueness of gluing: two elements of `G(L)`, for `L` covered by the members `K i`, `i ∈ s`,
agree if they agree on every compact subset of `L` lying in a single member. -/
private theorem eq_of_forall_map_eq (s : Finset ι) :
    ∀ (L : Compacts X), L ≤ s.sup K → ∀ x y : G.obj (op L),
      (∀ i ∈ s, ∀ (M : Compacts X) (hM : M ≤ L), M ≤ K i →
        G.map (opHomOfLE hM) x = G.map (opHomOfLE hM) y) → x = y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro L hL x y _
    obtain rfl : L = ⊥ := le_bot_iff.1 hL
    have := Types.isTerminalEquivUnique _ hG₀.some
    exact Subsingleton.elim x y
  | insert a s _ ih =>
    intro L hL x y h
    rw [Finset.sup_insert] at hL
    have hL' : L ⊓ K a ⊔ L ⊓ s.sup K = L := by rw [← inf_sup_left, inf_eq_left.2 hL]
    refine Types.ext_of_isPullback (hG ⟨hL', rfl⟩)
      (h a (Finset.mem_insert_self a s) _ inf_le_left inf_le_right) ?_
    refine ih _ inf_le_right _ _ fun i hi M hM hMi ↦ ?_
    rw [map_opHomOfLE_comp_map_opHomOfLE_apply, map_opHomOfLE_comp_map_opHomOfLE_apply]
    exact h i (Finset.mem_insert_of_mem hi) _ _ hMi

/-- Existence of gluing: a family of elements of `G(K i)` agreeing on every compact set lying in two
members glues to an element of `G(L)`, for `L` covered by the members `K i`, `i ∈ s`. -/
private theorem exists_forall_map_eq (x : ∀ i, G.obj (op (K i)))
    (hx : ∀ i j (M : Compacts X) (hi : M ≤ K i) (hj : M ≤ K j),
      G.map (opHomOfLE hi) (x i) = G.map (opHomOfLE hj) (x j)) (s : Finset ι) :
    ∀ (L : Compacts X), L ≤ s.sup K → ∃ y : G.obj (op L),
      ∀ i ∈ s, ∀ (M : Compacts X) (hM : M ≤ L) (hMi : M ≤ K i),
        G.map (opHomOfLE hM) y = G.map (opHomOfLE hMi) (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro L hL
    obtain rfl : L = ⊥ := le_bot_iff.1 hL
    exact ⟨(Types.isTerminalEquivUnique _ hG₀.some).default,
      fun i hi ↦ absurd hi (Finset.notMem_empty i)⟩
  | insert a s _ ih =>
    intro L hL
    rw [Finset.sup_insert] at hL
    have hL' : L ⊓ K a ⊔ L ⊓ s.sup K = L := by rw [← inf_sup_left, inf_eq_left.2 hL]
    obtain ⟨y₂, hy₂⟩ := ih (L ⊓ s.sup K) inf_le_right
    obtain ⟨y, hy₁, hy₂'⟩ := Types.exists_of_isPullback
      (hG (K₁ := L ⊓ K a ⊓ (L ⊓ s.sup K)) ⟨hL', rfl⟩)
      (G.map (opHomOfLE (inf_le_right : L ⊓ K a ≤ K a)) (x a)) y₂ <| by
        -- both sides agree on every compact set in a member `K i` with `i ∈ s`
        refine eq_of_forall_map_eq hG₀ hG K s _ (inf_le_right.trans inf_le_right) _ _
          fun i hi M hM hMi ↦ ?_
        rw [map_opHomOfLE_comp_map_opHomOfLE_apply, map_opHomOfLE_comp_map_opHomOfLE_apply,
          map_opHomOfLE_comp_map_opHomOfLE_apply, hy₂ i hi _ _ hMi]
        exact hx a i M _ hMi
    refine ⟨y, fun i hi M hM hMi ↦ ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · have hM' : M ≤ L ⊓ K i := le_inf hM hMi
      rw [← map_opHomOfLE_comp_map_opHomOfLE_apply G inf_le_left hM', hy₁,
        map_opHomOfLE_comp_map_opHomOfLE_apply]
    · have hM' : M ≤ L ⊓ s.sup K := le_inf hM (hMi.trans (Finset.le_sup hi))
      rw [← map_opHomOfLE_comp_map_opHomOfLE_apply G inf_le_left hM', hy₂', hy₂ i hi]

omit [T2Space X] hG₀ hG in
/-- A family of elements over a family of compact sets is compatible for `Presieve.ofArrows` if and
only if any two of its members agree on every compact set lying in both. -/
private theorem arrows_compatible_iff {L : Compacts X} (π : ∀ i, K i ⟶ L)
    (x : ∀ i, G.obj (op (K i))) :
    Presieve.Arrows.Compatible G π x ↔ ∀ i j (M : Compacts X) (hi : M ≤ K i) (hj : M ≤ K j),
      G.map (opHomOfLE hi) (x i) = G.map (opHomOfLE hj) (x j) :=
  ⟨fun hx i j M hi hj ↦ hx i j M (homOfLE hi) (homOfLE hj) (Subsingleton.elim _ _),
    fun hx i j M gi gj _ ↦ hx i j M (leOfHom gi) (leOfHom gj)⟩

/-- **Finite gluing.** A K-presheaf of types on a Hausdorff space satisfying the first two K-sheaf
axioms (`G(∅)` is terminal, and `G` takes the square of `K₁ ∩ K₂ ⊆ K₁, K₂ ⊆ K₁ ∪ K₂` to a pullback)
is a sheaf for every finite family of compact sets `K i ⊆ L` covering the compact set `L`. -/
theorem isSheafFor_ofArrows [Finite ι] {L : Compacts X} (π : ∀ i, K i ⟶ L)
    (hL : (L : Set X) ⊆ ⋃ i, (K i : Set X)) : (Presieve.ofArrows K π).IsSheafFor G := by
  classical
  let := Fintype.ofFinite ι
  have hL' : L ≤ Finset.univ.sup K := fun p hp ↦ by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hL hp)
    exact Finset.le_sup (f := K) (Finset.mem_univ i) hi
  rw [Presieve.isSheafFor_arrows_iff]
  intro x hx
  rw [arrows_compatible_iff] at hx
  obtain ⟨y, hy⟩ := exists_forall_map_eq hG₀ hG K x hx Finset.univ L hL'
  refine ⟨y, fun i ↦ ?_, fun y' hy' ↦ ?_⟩
  · have h := hy i (Finset.mem_univ i) (K i) (leOfHom (π i)) le_rfl
    rw [(Subsingleton.elim _ _ : (π i).op = opHomOfLE (leOfHom (π i))), h,
      map_opHomOfLE_refl_apply]
  · refine eq_of_forall_map_eq hG₀ hG K Finset.univ L hL' _ _ fun i _ M hM hMi ↦ ?_
    rw [hy i (Finset.mem_univ i) M hM hMi,
      ← map_opHomOfLE_comp_map_opHomOfLE_apply G (leOfHom (π i)) hMi]
    exact congrArg _ (hy' i)

end Types

section Cohomology

variable [CompactSpace X] {A : Type u'} [Category.{v'} A] [Preadditive A] [HasProducts.{u} A]
  [HasZeroObject A] [CategoryWithHomology A] (F : KPresheaf A X)
  (hF₀ : Nonempty (IsTerminal (F.obj (op ⊥))))
  (hF : ∀ {K₁ K₂ K₃ K₄ : Compacts X} (h : Lattice.BicartSq K₁ K₂ K₃ K₄),
    IsPullback (F.map (opHomOfLE h.le₂₄)) (F.map (opHomOfLE h.le₃₄)) (F.map (opHomOfLE h.le₁₂))
      (F.map (opHomOfLE h.le₁₃)))

include hF₀ hF

/-- For a K-presheaf satisfying the first two K-sheaf axioms, the augmentation
`F(X) ⟶ Č(U, F)` of the Čech complex of a finite compact cover `U` is a quasi-isomorphism in
degree `0`: `0 ⟶ F(X) ⟶ Č⁰(U, F) ⟶ Č¹(U, F)` is exact. -/
theorem quasiIsoAt_cechAugmentation_zero (U : FiniteCompactCover X) :
    QuasiIsoAt (TauCeti.CategoryTheory.cechAugmentation U.compacts isTerminalTop F) 0 := by
  refine (TauCeti.CategoryTheory.quasiIsoAt_cechAugmentation_zero_iff _ _ F).2 fun E ↦ ?_
  -- `Hom(E, F(-))` is a K-presheaf of types satisfying the same two axioms
  exact isSheafFor_ofArrows ⟨hF₀.some.isTerminalObj (coyoneda.obj E)⟩
    (fun h ↦ (hF h).map (coyoneda.obj E)) U.compacts _
    (by simp [U.iUnion_eq_univ])

variable [HasColimitsOfShape (FiniteCompactCover X) A]

/-- **Pardon, Lemma A.4.15.** For a K-presheaf `F` on a compact Hausdorff space satisfying the
first two K-sheaf axioms, the augmentations identify `F(X)` with the degree `0` compact-cover Čech
cohomology `H⁰(X; F)`. -/
def compactCoverCechCohomologyZeroIso :
    F.obj (op ⊤) ≅ (compactCoverCechCohomology X A 0).obj F :=
  TauCeti.CategoryTheory.cechCohomologyZeroIso _ _ isTerminalTop F fun U ↦
    quasiIsoAt_cechAugmentation_zero F hF₀ hF U

/-- The identification of `F(X)` with the degree `0` compact-cover Čech cohomology is the
augmentation of the Čech complex of any finite compact cover `U`, followed by the structure map of
the colimit at `U`. -/
theorem compactCoverCechCohomologyZeroIso_hom (U : FiniteCompactCover X) :
    (compactCoverCechCohomologyZeroIso F hF₀ hF).hom =
      (HomologicalComplex.singleObjHomologySelfIso _ 0 _).inv ≫
        HomologicalComplex.homologyMap
          (TauCeti.CategoryTheory.cechAugmentation U.compacts isTerminalTop F) 0 ≫
            (TauCeti.CategoryTheory.cechCohomologyι FiniteCompactCover.toFormalCoproduct
              (fun _ _ h ↦ h) 0 U).app F :=
  TauCeti.CategoryTheory.cechCohomologyZeroIso_hom _ _ isTerminalTop F _ U

omit hF₀ hF in
/-- The identification of `F(X)` with the degree `0` compact-cover Čech cohomology is natural in
the K-presheaf. -/
@[reassoc]
theorem compactCoverCechCohomologyZeroIso_hom_naturality {G : KPresheaf A X} (α : F ⟶ G)
    (hF₀ : Nonempty (IsTerminal (F.obj (op ⊥))))
    (hF : ∀ {K₁ K₂ K₃ K₄ : Compacts X} (h : Lattice.BicartSq K₁ K₂ K₃ K₄),
      IsPullback (F.map (opHomOfLE h.le₂₄)) (F.map (opHomOfLE h.le₃₄))
        (F.map (opHomOfLE h.le₁₂)) (F.map (opHomOfLE h.le₁₃)))
    (hG₀ : Nonempty (IsTerminal (G.obj (op ⊥))))
    (hG : ∀ {K₁ K₂ K₃ K₄ : Compacts X} (h : Lattice.BicartSq K₁ K₂ K₃ K₄),
      IsPullback (G.map (opHomOfLE h.le₂₄)) (G.map (opHomOfLE h.le₃₄))
        (G.map (opHomOfLE h.le₁₂)) (G.map (opHomOfLE h.le₁₃))) :
    α.app (op ⊤) ≫ (compactCoverCechCohomologyZeroIso G hG₀ hG).hom =
      (compactCoverCechCohomologyZeroIso F hF₀ hF).hom ≫
        (compactCoverCechCohomology X A 0).map α :=
  TauCeti.CategoryTheory.cechCohomologyZeroIso_hom_naturality _ _ isTerminalTop F α _ _

end Cohomology

end TopCat.KPresheaf
