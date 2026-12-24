/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Sheaves.SheafCondition.Sites
public import Mathlib.CategoryTheory.Sites.DenseSubsite.InducedTopology
public import Mathlib.Topology.InductiveDimension.Classes
public import Mathlib.Topology.Sets.Closeds
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.Topology.Separation.Regular
import TauCeti.CategoryTheory.Sites.FiniteGluing
import TauCeti.CategoryTheory.Sites.IsSheafFor

/-!
# Sheaves on a profinite space are functors on its clopens

Let `X` be a compact space with a basis of clopen sets, for example a profinite space. A sheaf
on `X` is the same as a contravariant functor `P` on the Boolean algebra of clopens of `X` such that
`P ⊥` is terminal and `P (U ⊔ V)` is the product of `P U` and `P V` for disjoint clopens `U`, `V`.
This holds with coefficients in every category with the limits that the comparison of sites needs,
for example in sets or in abelian groups.

## Main definitions

* `TopologicalSpace.Clopens.toOpensFunctor`: the inclusion of the clopens into the open sets.
* `TopologicalSpace.Clopens.grothendieckTopology`: the topology on the clopens induced by the open
  sets.
* `TopologicalSpace.Clopens.IsClopenSheaf`: the two conditions on a functor on the clopens.
* `TopologicalSpace.Clopens.sheafEquivalence`: the equivalence between sheaves on `X` and functors
  on the clopens with these two conditions.
* `TopologicalSpace.Clopens.sheafEquivalenceFunctorCompι`: the functor of this equivalence is
  restriction to the clopens.

## Main results

* `TopologicalSpace.Clopens.mem_grothendieckTopology_iff`: the covering sieves of this topology.
* `TopologicalSpace.Clopens.isSheaf_grothendieckTopology_iff`: a presheaf on the clopens is a sheaf
  for the induced topology if and only if it satisfies `IsClopenSheaf`.
* `TopologicalSpace.Clopens.IsClopenSheaf.nonempty_isLimit_fan`: such a functor takes finite
  disjoint unions to products.

## References

* B. Bhatt and A. Mathew, *The arc-topology*.
-/

public section

universe w v u' u

open CategoryTheory Limits Opposite

namespace TopologicalSpace.Clopens

variable (X : Type u) [TopologicalSpace X]

/-- The inclusion of the clopens of a space into its open sets, as a functor. -/
def toOpensFunctor : Clopens X ⥤ Opens X :=
  (show Monotone (Clopens.toOpens : Clopens X → Opens X) from fun _ _ h => h).functor

/-- The functor sends a clopen to the underlying open set. -/
@[simp]
theorem toOpensFunctor_obj (U : Clopens X) : (toOpensFunctor X).obj U = U.toOpens :=
  (rfl)

/-- Inclusions of clopens are the inclusions of their underlying open sets. -/
instance : (toOpensFunctor X).Full :=
  ⟨fun f => ⟨homOfLE f.le, Subsingleton.elim _ _⟩⟩

section Types

variable {X}

variable (F : (Clopens X)ᵒᵖ ⥤ Type w)

/-- Restriction of a section to a smaller clopen. An `abbrev`, so that the lemmas on `F.map`
apply to it. -/
private abbrev res {U V : Clopens X} (h : U ≤ V) (s : F.obj (op V)) : F.obj (op U) :=
  F.map (homOfLE h).op s

/-- Restriction in two steps is restriction in one step. -/
private theorem res_res {U V W : Clopens X} (h : U ≤ V) (h' : V ≤ W) (s : F.obj (op W)) :
    res F h (res F h' s) = res F (h.trans h') s := by
  simp only [res, ← ConcreteCategory.comp_apply, ← F.map_comp, ← op_comp, homOfLE_comp]

/-- Sections over a disjoint union are pairs of sections. An `abbrev`, so that a proof of it can be
applied to two clopens. -/
private abbrev BijectiveOnDisjoint (F : (Clopens X)ᵒᵖ ⥤ Type w) : Prop :=
  ∀ U V : Clopens X, Disjoint U V → Function.Bijective fun s : F.obj (op (U ⊔ V)) =>
    (res F le_sup_left s, res F le_sup_right s)

variable {F}

/-- The condition on disjoint unions, for a clopen that is equal to a disjoint union. -/
private theorem bijective_of_sup_eq (h2 : BijectiveOnDisjoint F)
    {U V W : Clopens X} (hd : Disjoint U V) (hU : U ≤ W)
    (hV : V ≤ W) (hW : U ⊔ V = W) :
    Function.Bijective fun s : F.obj (op W) => (res F hU s, res F hV s) := by
  subst hW
  exact h2 U V hd

/-- Two sections over `U ⊔ V` that agree on `U` and on `V` are equal. -/
private theorem eq_of_res_sup (h2 : BijectiveOnDisjoint F)
    {U V : Clopens X} {s s' : F.obj (op (U ⊔ V))}
    (hU : res F le_sup_left s = res F le_sup_left s')
    (hV : res F le_sup_right s = res F le_sup_right s') : s = s' := by
  have hle : V \ U ≤ V := sdiff_le
  refine (bijective_of_sup_eq h2 disjoint_sdiff_self_right le_sup_left (hle.trans le_sup_right)
    (sup_sdiff_self_right _ _)).1 (Prod.ext hU ?_)
  simpa only [res_res] using congrArg (res F hle) hV

/-- Sections over `U` and `V` that agree on `U ⊓ V` glue to a section over `U ⊔ V`. -/
private theorem exists_res_sup (h2 : BijectiveOnDisjoint F)
    {U V : Clopens X} (a : F.obj (op U)) (b : F.obj (op V))
    (hab : res F inf_le_left a = res F inf_le_right b) :
    ∃ s : F.obj (op (U ⊔ V)), res F le_sup_left s = a ∧ res F le_sup_right s = b := by
  have hle : V \ U ≤ V := sdiff_le
  obtain ⟨s, hs⟩ := (bijective_of_sup_eq h2 disjoint_sdiff_self_right le_sup_left
    (hle.trans le_sup_right) (sup_sdiff_self_right _ _)).2 (a, res F hle b)
  obtain ⟨hsa, hsb⟩ := Prod.ext_iff.1 hs
  refine ⟨s, hsa, (bijective_of_sup_eq h2 (disjoint_sdiff_self_right.mono_left
    (inf_le_left : U ⊓ V ≤ U)) inf_le_right hle (by rw [inf_comm]; exact sup_inf_sdiff V U)).1
    (Prod.ext ?_ ?_)⟩
  · have := congrArg (res F (inf_le_left : U ⊓ V ≤ U)) hsa
    rw [hab] at this
    simpa only [res_res] using this
  · simpa only [res_res] using hsb

/-- A presheaf which takes disjoint unions to products takes the square of `U ⊓ V, U, V, U ⊔ V` to
a pullback square. -/
private theorem isPullback_of_bijective (h2 : BijectiveOnDisjoint F) {a b c d : Clopens X}
    (h : Lattice.BicartSq a b c d) :
    IsPullback (F.map (homOfLE h.le₂₄).op) (F.map (homOfLE h.le₃₄).op) (F.map (homOfLE h.le₁₂).op)
      (F.map (homOfLE h.le₁₃).op) := by
  obtain ⟨rfl, rfl⟩ : d = b ⊔ c ∧ a = b ⊓ c := ⟨h.sup_eq.symm, h.inf_eq.symm⟩
  refine (Types.isPullback_iff _ _ _ _).2 ⟨?_, fun s s' hs => eq_of_res_sup h2 hs.1 hs.2,
    fun s t hst => exists_res_sup h2 s t hst⟩
  simp only [← F.map_comp, ← op_comp, homOfLE_comp]

end Types

variable [ZeroDimensionalSpace X]

/-- The clopens form a basis of a zero-dimensional space. -/
instance : (toOpensFunctor X).IsCoverDense (Opens.grothendieckTopology X) := by
  refine (TopCat.Opens.coverDense_iff_isBasis (X := TopCat.of X) (toOpensFunctor X)).2
    (Opens.isBasis_iff_nbhd.2 fun {U x} hx => ?_)
  obtain ⟨V, hV, hxV, hVU⟩ := isTopologicalBasis_isClopen.exists_subset_of_mem_open hx U.isOpen
  exact ⟨_, ⟨⟨V, hV⟩, rfl⟩, by simpa [← SetLike.mem_coe] using hxV,
    fun y hy => hVU (by simpa [← SetLike.mem_coe] using hy)⟩

/-- The Grothendieck topology on the clopens of a zero-dimensional space, for
example a profinite space, induced by its open sets. -/
def grothendieckTopology : GrothendieckTopology (Clopens X) :=
  (toOpensFunctor X).inducedTopology (Opens.grothendieckTopology X)

variable {X}

/-- A sieve on a clopen `U` is covering if and only if its members cover every point of `U`. -/
theorem mem_grothendieckTopology_iff {U : Clopens X} {R : Sieve U} :
    R ∈ grothendieckTopology X U ↔ ∀ x ∈ U, ∃ V, ∃ h : V ≤ U, R (homOfLE h) ∧ x ∈ V := by
  rw [grothendieckTopology, Functor.mem_inducedTopology_iff_of_isCoverDense]
  constructor
  · intro h x hx
    obtain ⟨_, _, ⟨V, g, i, hg, -⟩, hxV⟩ := h x hx
    exact ⟨V, g.le, hg, i.le hxV⟩
  · intro h x hx
    obtain ⟨V, hV, hR, hxV⟩ := h x hx
    exact ⟨(toOpensFunctor X).obj V, (toOpensFunctor X).map (homOfLE hV),
      ⟨V, homOfLE hV, 𝟙 _, hR, (Category.id_comp _).symm⟩, hxV⟩

/-- The empty sieve covers the empty clopen. -/
private theorem bot_mem_grothendieckTopology :
    (⊥ : Sieve (⊥ : Clopens X)) ∈ grothendieckTopology X ⊥ :=
  mem_grothendieckTopology_iff.2 fun x hx => by simp [← SetLike.mem_coe] at hx

/-- A sheaf of types on the clopens has a terminal value on the empty clopen. -/
private theorem nonempty_isTerminal_of_isSheaf {F : (Clopens X)ᵒᵖ ⥤ Type w}
    (hF : Presieve.IsSheaf (grothendieckTopology X) F) :
    Nonempty (IsTerminal (F.obj (op (⊥ : Clopens X)))) :=
  ⟨Sheaf.isTerminalOfBotCover ⟨F, (isSheaf_iff_isSheaf_of_type _ _).2 hF⟩ ⊥
    bot_mem_grothendieckTopology⟩

/-- A sheaf of types on the clopens takes disjoint unions to products. -/
private theorem bijectiveOnDisjoint_of_isSheaf {F : (Clopens X)ᵒᵖ ⥤ Type w}
    (hF : Presieve.IsSheaf (grothendieckTopology X) F) : BijectiveOnDisjoint F := by
  intro U V hd
  let Z : Bool → Clopens X := fun i => cond i U V
  have hZ : ∀ i, Z i ≤ U ⊔ V := Bool.rec le_sup_right le_sup_left
  have mem : Sieve.generate (Presieve.ofArrows Z fun i => homOfLE (hZ i)) ∈
      grothendieckTopology X (U ⊔ V) := mem_grothendieckTopology_iff.2 fun x hx => by
    obtain hx | hx : x ∈ U ∨ x ∈ V := by simpa [← SetLike.mem_coe] using hx
    · exact ⟨U, le_sup_left, Sieve.le_generate _ _ _ (Presieve.ofArrows.mk true), hx⟩
    · exact ⟨V, le_sup_right, Sieve.le_generate _ _ _ (Presieve.ofArrows.mk false), hx⟩
  have h := (Presieve.isSheafFor_iff_generate _).2 (hF _ mem)
  rw [Presieve.isSheafFor_arrows_iff] at h
  -- A clopen below both `U` and `V` is empty, so there is only one section over it.
  have key : ∀ W : Clopens X, W ≤ U → W ≤ V → Subsingleton (F.obj (op W)) := by
    intro W hU hV
    obtain rfl : W = ⊥ := le_bot_iff.1 (hd hU hV)
    obtain ⟨h0⟩ := nonempty_isTerminal_of_isSheaf hF
    have := Types.isTerminalEquivUnique _ h0
    infer_instance
  refine (Function.bijective_iff_existsUnique _).2 fun ⟨a, b⟩ => ?_
  let y : ∀ i, F.obj (op (Z i)) := Bool.rec b a
  have hy : Presieve.Arrows.Compatible F (fun i => homOfLE (hZ i)) y := by
    rw [Presieve.Arrows.compatible_homOfLE_iff]
    rintro (_ | _) (_ | _)
    · rfl
    · exact (key _ inf_le_right inf_le_left).elim _ _
    · exact (key _ inf_le_left inf_le_right).elim _ _
    · rfl
  refine (existsUnique_congr fun s => ?_).1 (h y hy)
  exact Bool.forall_bool.trans (and_comm.trans Prod.mk_inj.symm)

variable [CompactSpace X]

/-- A covering sieve on a clopen contains a finite family of clopens which covers it. -/
private theorem exists_finset_le_sup {U : Clopens X} {R : Sieve U}
    (hR : R ∈ grothendieckTopology X U) :
    ∃ t : Finset {V : Clopens X // ∃ h : V ≤ U, R (homOfLE h)}, U ≤ t.sup Subtype.val := by
  rw [mem_grothendieckTopology_iff] at hR
  obtain ⟨s, hs⟩ := U.isClopen.isClosed.isCompact.elim_finite_subcover
    (fun V : {V : Clopens X // ∃ h : V ≤ U, R (homOfLE h)} => (V.val : Set X))
    (fun V => V.val.isClopen.isOpen) fun x hx => by
      obtain ⟨V, h, hV, hxV⟩ := hR x hx
      exact Set.mem_iUnion.2 ⟨⟨V, h, hV⟩, hxV⟩
  refine ⟨s, fun x hx => ?_⟩
  obtain ⟨V, hV, hxV⟩ := Set.mem_iUnion₂.1 (hs hx)
  exact (Finset.le_sup (f := Subtype.val) hV : V.val ≤ _) hxV

/-- A presheaf of types with the two conditions is a sheaf for the topology on the clopens. -/
private theorem isSheaf_of_bijective {F : (Clopens X)ᵒᵖ ⥤ Type w} (h2 : BijectiveOnDisjoint F)
    (h0 : Nonempty (IsTerminal (F.obj (op (⊥ : Clopens X))))) :
    Presieve.IsSheaf (grothendieckTopology X) F := by
  intro W R hR x hx
  rw [Presieve.compatible_iff_sieveCompatible] at hx
  obtain ⟨t, htW⟩ := exists_finset_le_sup hR
  let K : {V : Clopens X // ∃ h : V ≤ W, R (homOfLE h)} → Clopens X := Subtype.val
  let y (i) : F.obj (op (K i)) := x (homOfLE i.property.choose) i.property.choose_spec
  have hG {a b c d : Clopens X} (h : Lattice.BicartSq a b c d) := isPullback_of_bijective h2 h
  -- The member at `i`, restricted to a smaller clopen, is the member of the family at that clopen.
  have hy : ∀ i (M : Clopens X) (hM : M ≤ W) (hR : R (homOfLE hM)) (hMi : M ≤ K i),
      res F hMi (y i) = x (homOfLE hM) hR :=
    fun i M _ _ hMi => (hx (homOfLE i.property.choose) (homOfLE hMi) i.property.choose_spec).symm
  obtain ⟨s, hs⟩ := F.exists_forall_map_eq_of_finset h0 hG K y
    (fun i j M hi hj => by
      have hM : M ≤ W := hi.trans i.property.choose
      have hRM : R (homOfLE hM) := R.downward_closed i.property.choose_spec (homOfLE hi)
      exact (hy i M hM hRM hi).trans (hy j M hM hRM hj).symm)
    t htW
  have hamalg : x.IsAmalgamation s := by
    intro M f hf
    obtain ⟨hM, rfl⟩ : ∃ hM : M ≤ W, f = homOfLE hM := ⟨f.le, Subsingleton.elim _ _⟩
    refine F.eq_of_forall_map_eq_of_finset h0 hG K t (hM.trans htW) fun i hi N hN hNi => ?_
    exact (res_res F hN hM s).trans <| (hs i hi N (hN.trans hM) hNi).trans <|
      (hy i N (hN.trans hM) (R.downward_closed hf (homOfLE hN)) hNi).trans
        (hx _ (homOfLE hN) hf)
  refine ⟨s, hamalg, fun s' hs' => ?_⟩
  refine F.eq_of_forall_map_eq_of_finset h0 hG K t htW fun i _ N _ hNi => ?_
  have h : res F i.property.choose s' = res F i.property.choose s :=
    (hs' _ i.property.choose_spec).trans (hamalg _ i.property.choose_spec).symm
  exact (res_res F hNi i.property.choose s').symm.trans <|
    (congrArg (res F hNi) h).trans (res_res F hNi i.property.choose s)

variable {A : Type u'} [Category.{v} A]

/-- A presheaf on the clopens sends the empty clopen to a terminal object and a disjoint union of
two clopens to the product. -/
structure IsClopenSheaf (P : (Clopens X)ᵒᵖ ⥤ A) : Prop where
  /-- The value on the empty clopen is terminal. -/
  nonempty_isTerminal : Nonempty (IsTerminal (P.obj (op ⊥)))
  /-- The value on a disjoint union is the product of the two values. -/
  nonempty_isLimit : ∀ U V : Clopens X, Disjoint U V → Nonempty (IsLimit (BinaryFan.mk
    (P.map (homOfLE (le_sup_left : U ≤ U ⊔ V)).op)
    (P.map (homOfLE (le_sup_right : V ≤ U ⊔ V)).op)))

omit [ZeroDimensionalSpace X] [CompactSpace X] in
/-- The sections from a fixed object of a presheaf with the two conditions have a terminal value
on the empty clopen. -/
private theorem IsClopenSheaf.nonempty_isTerminal_coyoneda {P : (Clopens X)ᵒᵖ ⥤ A}
    (hP : IsClopenSheaf P) (E : A) :
    Nonempty (IsTerminal ((P ⋙ coyoneda.obj (op E)).obj (op (⊥ : Clopens X)))) := by
  obtain ⟨h0⟩ := hP.nonempty_isTerminal
  exact ⟨(Types.isTerminalEquivUnique _).symm
    { default := h0.from E
      uniq := fun f => h0.hom_ext _ _ }⟩

omit [ZeroDimensionalSpace X] [CompactSpace X] in
/-- The sections from a fixed object of a presheaf with the two conditions take disjoint unions to
products. -/
private theorem IsClopenSheaf.bijectiveOnDisjoint_coyoneda {P : (Clopens X)ᵒᵖ ⥤ A}
    (hP : IsClopenSheaf P) (E : A) : BijectiveOnDisjoint (P ⋙ coyoneda.obj (op E)) := by
  intro U V hd
  obtain ⟨hl⟩ := hP.nonempty_isLimit U V hd
  refine ⟨fun f g h => ?_, fun ⟨a, b⟩ => ?_⟩
  · obtain ⟨ha, hb⟩ := Prod.ext_iff.1 h
    exact BinaryFan.IsLimit.hom_ext hl ha hb
  · obtain ⟨l, ha, hb⟩ := BinaryFan.IsLimit.lift' hl a b
    exact ⟨l, Prod.ext ha hb⟩

omit [ZeroDimensionalSpace X] [CompactSpace X] in
/-- A presheaf with the two conditions takes a finite disjoint union of clopens to the product. -/
theorem IsClopenSheaf.nonempty_isLimit_fan {P : (Clopens X)ᵒᵖ ⥤ A} (hP : IsClopenSheaf P)
    {ι : Type*} [Fintype ι] {U : ι → Clopens X} (hd : Pairwise fun i j => Disjoint (U i) (U j)) :
    Nonempty (IsLimit (Fan.mk (P.obj (op (Finset.univ.sup U)))
      fun i => P.map (homOfLE (Finset.le_sup (f := U) (Finset.mem_univ i))).op)) := by
  have glue (E : A) (f : ∀ i, E ⟶ P.obj (op (U i))) :
      ∃ g : E ⟶ P.obj (op (Finset.univ.sup U)),
        (∀ i, g ≫ P.map (homOfLE (Finset.le_sup (f := U) (Finset.mem_univ i))).op = f i) ∧
        ∀ g' : E ⟶ P.obj (op (Finset.univ.sup U)),
          (∀ i, g' ≫ P.map (homOfLE (Finset.le_sup (f := U) (Finset.mem_univ i))).op = f i) →
            g' = g := by
    let G := P ⋙ coyoneda.obj (op E)
    have h0 := hP.nonempty_isTerminal_coyoneda E
    have hG {a b c d : Clopens X} (h : Lattice.BicartSq a b c d) :=
      isPullback_of_bijective (hP.bijectiveOnDisjoint_coyoneda E) h
    obtain ⟨g, hg⟩ := G.exists_forall_map_eq_of_finset h0 hG U f (fun i j M hi hj => by
      obtain rfl | hij := eq_or_ne i j
      · rfl
      obtain rfl : M = ⊥ := le_bot_iff.1 (hd hij hi hj)
      have := Types.isTerminalEquivUnique _ h0.some
      exact Subsingleton.elim (α := G.obj (op (⊥ : Clopens X))) _ _) Finset.univ le_rfl
    have hfac (i : ι) : res G (Finset.le_sup (f := U) (Finset.mem_univ i)) g = f i :=
      (hg i (Finset.mem_univ i) (U i) (Finset.le_sup (Finset.mem_univ i)) le_rfl).trans
        (ConcreteCategory.congr_hom (G.map_id (op (U i))) (f i))
    refine ⟨g, hfac, fun g' hg' => ?_⟩
    refine G.eq_of_forall_map_eq_of_finset h0 hG U Finset.univ le_rfl fun i _ M _ hMi => ?_
    have hi := Finset.le_sup (f := U) (Finset.mem_univ i)
    exact (res_res G hMi hi g').symm.trans <|
      (congrArg (res G hMi) ((hg' i).trans (hfac i).symm)).trans (res_res G hMi hi g)
  choose lift hfac huniq using fun s : Fan fun i => P.obj (op (U i)) => glue s.pt s.proj
  exact ⟨Fan.IsLimit.mk _ lift hfac huniq⟩

/-- A presheaf on the clopens of a compact zero-dimensional space is
a sheaf if and only if it sends the empty
clopen to a terminal object and disjoint unions to products. -/
theorem isSheaf_grothendieckTopology_iff (P : (Clopens X)ᵒᵖ ⥤ A) :
    Presheaf.IsSheaf (grothendieckTopology X) P ↔ IsClopenSheaf P := by
  constructor
  · intro hP
    refine ⟨⟨Sheaf.isTerminalOfBotCover ⟨P, hP⟩ ⊥ bot_mem_grothendieckTopology⟩,
      fun U V hd => ?_⟩
    have hb (E : A) := bijectiveOnDisjoint_of_isSheaf (hP E) U V hd
    choose lift hlift using fun s : BinaryFan (P.obj (op U)) (P.obj (op V)) =>
      (hb s.pt).2 (s.fst, s.snd)
    exact ⟨BinaryFan.IsLimit.mk _ (fun {T} f g => lift (BinaryFan.mk f g))
      (fun f g => (Prod.ext_iff.1 (hlift (BinaryFan.mk f g))).1)
      (fun f g => (Prod.ext_iff.1 (hlift (BinaryFan.mk f g))).2)
      fun f g m hf hg => (hb _).1 <|
        (Prod.ext hf hg).trans (hlift (BinaryFan.mk f g)).symm⟩
  · exact fun hP E => isSheaf_of_bijective (hP.bijectiveOnDisjoint_coyoneda E)
      (hP.nonempty_isTerminal_coyoneda E)

variable (X A)

/-- On a compact zero-dimensional space, for example a profinite space, sheaves are equivalent to
presheaves on the clopens which send the empty clopen to a terminal object and disjoint unions to
products. The functor restricts a sheaf to the clopens. -/
noncomputable def sheafEquivalence
    [∀ U : (Opens X)ᵒᵖ, HasLimitsOfShape (StructuredArrow U (toOpensFunctor X).op) A] :
    Sheaf (Opens.grothendieckTopology X) A ≌
      ObjectProperty.FullSubcategory (IsClopenSheaf (X := X) (A := A)) :=
  ((toOpensFunctor X).sheafInducedTopologyEquivOfIsCoverDense
    (Opens.grothendieckTopology X) A).symm.trans
    (ObjectProperty.fullSubcategoryCongr (by ext P; exact isSheaf_grothendieckTopology_iff P))

/-- The functor of `sheafEquivalence` is restriction of sheaves to the clopens. -/
noncomputable def sheafEquivalenceFunctorCompι
    [∀ U : (Opens X)ᵒᵖ, HasLimitsOfShape (StructuredArrow U (toOpensFunctor X).op) A] :
    (sheafEquivalence X A).functor ⋙ ObjectProperty.ι _ ≅
      sheafToPresheaf _ A ⋙ (Functor.whiskeringLeft _ _ _).obj (toOpensFunctor X).op :=
  -- Both functors unfold to precomposition with `(toOpensFunctor X).op`.
  (Iso.refl _)

/-- The value on a clopen of the functor attached to a sheaf is the value of the sheaf. -/
theorem sheafEquivalence_functor_obj_obj_obj
    [∀ U : (Opens X)ᵒᵖ, HasLimitsOfShape (StructuredArrow U (toOpensFunctor X).op) A]
    (F : Sheaf (Opens.grothendieckTopology X) A) (U : (Clopens X)ᵒᵖ) :
    ((sheafEquivalence X A).functor.obj F).obj.obj U = F.obj.obj ((toOpensFunctor X).op.obj U) :=
  (rfl)

@[simp]
theorem sheafEquivalenceFunctorCompι_hom_app_app
    [∀ U : (Opens X)ᵒᵖ, HasLimitsOfShape (StructuredArrow U (toOpensFunctor X).op) A]
    (F : Sheaf (Opens.grothendieckTopology X) A) (U : (Clopens X)ᵒᵖ) :
    ((sheafEquivalenceFunctorCompι X A).hom.app F).app U =
      eqToHom (sheafEquivalence_functor_obj_obj_obj X A F U) :=
  (rfl)

@[simp]
theorem sheafEquivalenceFunctorCompι_inv_app_app
    [∀ U : (Opens X)ᵒᵖ, HasLimitsOfShape (StructuredArrow U (toOpensFunctor X).op) A]
    (F : Sheaf (Opens.grothendieckTopology X) A) (U : (Clopens X)ᵒᵖ) :
    ((sheafEquivalenceFunctorCompι X A).inv.app F).app U =
      eqToHom (sheafEquivalence_functor_obj_obj_obj X A F U).symm :=
  (rfl)

end TopologicalSpace.Clopens
