/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Sheaves.SheafCondition.Sites
public import Mathlib.CategoryTheory.Sites.DenseSubsite.InducedTopology
public import Mathlib.Topology.Sets.Closeds
import Mathlib.Topology.Separation.Regular

/-!
# Sheaves on a profinite space are functors on its clopens

Let `X` be a profinite space, that is, a compact, Hausdorff and totally disconnected space. A sheaf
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

## Main results

* `TopologicalSpace.Clopens.mem_grothendieckTopology_iff`: the covering sieves of this topology.
* `TopologicalSpace.Clopens.isSheaf_grothendieckTopology_iff`: a presheaf on the clopens is a sheaf
  for the induced topology if and only if it satisfies `IsClopenSheaf`.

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

/-- Sections over a finite union are determined by their restrictions to its members. -/
private theorem eq_of_res_finset (h2 : BijectiveOnDisjoint F)
    (h0 : Nonempty (Unique (F.obj (op (⊥ : Clopens X))))) (t : Finset (Clopens X))
    {W : Clopens X} (hW : t.sup id = W)
    (hle : ∀ V ∈ t, V ≤ W) (s s' : F.obj (op W))
    (h : ∀ V (hV : V ∈ t), res F (hle V hV) s = res F (hle V hV) s') : s = s' := by
  classical
  subst hW
  induction t using Finset.induction_on with
  | empty =>
    obtain ⟨_⟩ := h0
    exact (Subsingleton.elim (α := F.obj (op (⊥ : Clopens X))) s s')
  | insert a t _ ih =>
    have hsup : (insert a t).sup id = a ⊔ t.sup id := Finset.sup_insert
    have key : ∀ s s' : F.obj (op (a ⊔ t.sup id)),
        res F le_sup_left s = res F le_sup_left s' →
        res F le_sup_right s = res F le_sup_right s' → s = s' :=
      fun _ _ => eq_of_res_sup h2
    revert s s' h hle
    rw [hsup]
    intro hle s s' h
    refine key s s' (h a (Finset.mem_insert_self _ _))
      (ih (fun V hV => Finset.le_sup (f := id) hV) _ _ fun V hV => ?_)
    simpa only [res_res] using h V (Finset.mem_insert_of_mem hV)

/-- A compatible family on a finite set of clopens glues to a section over their union. -/
private theorem exists_res_finset (h2 : BijectiveOnDisjoint F)
    (h0 : Nonempty (Unique (F.obj (op (⊥ : Clopens X))))) (t : Finset (Clopens X))
    (y : ∀ V ∈ t, F.obj (op V))
    (hy : ∀ V (hV : V ∈ t) V' (hV' : V' ∈ t),
      res F inf_le_left (y V hV) = res F inf_le_right (y V' hV')) :
    ∃ s : F.obj (op (t.sup id)), ∀ V (hV : V ∈ t),
      res F (Finset.le_sup (f := id) hV) s = y V hV := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    obtain ⟨_⟩ := h0
    exact ⟨(default : F.obj (op (⊥ : Clopens X))), fun V hV => absurd hV (Finset.notMem_empty V)⟩
  | insert a t _ ih =>
    obtain ⟨s', hs'⟩ := ih (fun V hV => y V (Finset.mem_insert_of_mem hV))
      fun V hV V' hV' => hy _ _ _ _
    have hsup : (t.image (a ⊓ ·)).sup id = a ⊓ t.sup id := by
      rw [Finset.sup_image, Finset.sup_inf_distrib_left]
      rfl
    have hle : ∀ V ∈ t.image (a ⊓ ·), V ≤ a ⊓ t.sup id := fun V hV =>
      hsup ▸ Finset.le_sup (f := id) hV
    have hagree : res F inf_le_left (y a (Finset.mem_insert_self _ _)) =
        res F inf_le_right s' := by
      refine eq_of_res_finset h2 h0 _ hsup hle _ _ fun Z hZ => ?_
      obtain ⟨V, hV, rfl⟩ := Finset.mem_image.1 hZ
      have h := congrArg (res F (show a ⊓ V ≤ a ⊓ V from le_rfl))
        (hy a (Finset.mem_insert_self _ _) V (Finset.mem_insert_of_mem hV))
      rw [← hs' V hV] at h
      simpa only [res_res] using h
    obtain ⟨s, hsa, hst⟩ := exists_res_sup h2 _ _ hagree
    have hins : (insert a t).sup id = a ⊔ t.sup id := Finset.sup_insert
    refine ⟨res F hins.le s, fun V hV => ?_⟩
    rw [res_res]
    obtain rfl | hV' := Finset.mem_insert.1 hV
    · exact hsa
    · have h := congrArg (res F (Finset.le_sup (f := id) hV')) hst
      rw [hs' V hV', res_res] at h
      exact h

end Types

variable [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X]

/-- The clopens form a basis of a profinite space. -/
instance : (toOpensFunctor X).IsCoverDense (Opens.grothendieckTopology X) :=
  ⟨fun U x hx => by
    obtain ⟨V, hV, hxV, hVU⟩ := exists_isClopen_mem_of_isOpen U.isOpen hx
    let W : Clopens X := ⟨V, hV⟩
    have hWU : (toOpensFunctor X).obj W ≤ U := fun y hy => hVU hy
    exact ⟨_, homOfLE hWU, ⟨⟨W, 𝟙 _, homOfLE hWU, (Category.id_comp _).symm⟩⟩,
      by simpa [W, ← SetLike.mem_coe] using hxV⟩⟩

/-- The Grothendieck topology on the clopens of a profinite space induced by its open sets. -/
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

/-- A covering sieve on a clopen contains a finite family of clopens with that union. -/
private theorem exists_finset_sup_eq {U : Clopens X} {R : Sieve U}
    (hR : R ∈ grothendieckTopology X U) :
    ∃ t : Finset (Clopens X), (∀ V ∈ t, ∃ h : V ≤ U, R (homOfLE h)) ∧ t.sup id = U := by
  classical
  rw [mem_grothendieckTopology_iff] at hR
  obtain ⟨s, hs⟩ := U.isClopen.isClosed.isCompact.elim_finite_subcover
    (fun V : {V : Clopens X // ∃ h : V ≤ U, R (homOfLE h)} => (V.val : Set X))
    (fun V => V.val.isClopen.isOpen) fun x hx => by
      obtain ⟨V, h, hV, hxV⟩ := hR x hx
      exact Set.mem_iUnion.2 ⟨⟨V, h, hV⟩, hxV⟩
  have ht : ∀ V ∈ s.image Subtype.val, ∃ h : V ≤ U, R (homOfLE h) := fun V hV => by
    obtain ⟨W, -, rfl⟩ := Finset.mem_image.1 hV
    exact W.property
  refine ⟨_, ht, le_antisymm (Finset.sup_le fun V hV => (ht V hV).choose) fun x hx => ?_⟩
  obtain ⟨V, hV, hxV⟩ := Set.mem_iUnion₂.1 (hs hx)
  exact (Finset.le_sup (f := id) (Finset.mem_image_of_mem _ hV) : V.val ≤ _) hxV

/-- A presheaf of types with the two conditions is a sheaf for the topology on the clopens. -/
private theorem isSheaf_of_bijective {F : (Clopens X)ᵒᵖ ⥤ Type w} (h2 : BijectiveOnDisjoint F)
    (h0 : Nonempty (Unique (F.obj (op (⊥ : Clopens X))))) :
    Presieve.IsSheaf (grothendieckTopology X) F := by
  classical
  intro W R hR x hx
  rw [Presieve.compatible_iff_sieveCompatible] at hx
  obtain ⟨t, ht, htW⟩ := exists_finset_sup_eq hR
  -- The members of the family only depend on the clopen.
  have hx' : ∀ {Z Z' : Clopens X} (h : Z' ≤ Z) (hZ : Z ≤ W) (hR : R (homOfLE hZ)),
      x (homOfLE (h.trans hZ)) (R.downward_closed hR (homOfLE h)) =
        res F h (x (homOfLE hZ) hR) :=
    fun h hZ hR => hx (homOfLE hZ) (homOfLE h) hR
  obtain ⟨s, hs⟩ := exists_res_finset h2 h0 t
    (fun V hV => x _ (ht V hV).choose_spec) fun V hV V' hV' =>
      (hx' inf_le_left _ (ht V hV).choose_spec).symm.trans
        (hx' inf_le_right _ (ht V' hV').choose_spec)
  subst htW
  have hamalg : x.IsAmalgamation s := by
    intro Z f hf
    obtain ⟨hZ, rfl⟩ : ∃ hZ : Z ≤ t.sup id, f = homOfLE hZ := ⟨f.le, Subsingleton.elim _ _⟩
    have hsup : (t.image (Z ⊓ ·)).sup id = Z := by
      rw [Finset.sup_image]
      exact (Finset.sup_inf_distrib_left t id Z).symm.trans (inf_eq_left.2 hZ)
    refine eq_of_res_finset h2 h0 _ hsup (fun V hV => hsup ▸ Finset.le_sup (f := id) hV) _ _
      fun Y hY => ?_
    obtain ⟨V, hV, rfl⟩ := Finset.mem_image.1 hY
    change res F inf_le_left (res F hZ s) = res F inf_le_left (x (homOfLE hZ) hf)
    rw [res_res, ← hx' inf_le_left hZ hf]
    refine Eq.trans ?_ (hx' inf_le_right _ (ht V hV).choose_spec).symm
    rw [← hs V hV, res_res]
  refine ⟨s, hamalg, fun s' hs' => ?_⟩
  refine eq_of_res_finset h2 h0 t rfl (fun V hV => Finset.le_sup (f := id) hV) _ _ fun V hV => ?_
  exact (hs' _ (ht V hV).choose_spec).trans (hamalg _ (ht V hV).choose_spec).symm

/-- A sheaf of types on the clopens has exactly one section over the empty clopen. -/
private theorem nonempty_unique_of_isSheaf {F : (Clopens X)ᵒᵖ ⥤ Type w}
    (hF : Presieve.IsSheaf (grothendieckTopology X) F) :
    Nonempty (Unique (F.obj (op (⊥ : Clopens X)))) := by
  have hR : (⊥ : Sieve (⊥ : Clopens X)) ∈ grothendieckTopology X ⊥ :=
    mem_grothendieckTopology_iff.2 fun x hx => by simp [← SetLike.mem_coe] at hx
  obtain ⟨s, -, hs⟩ := hF _ hR (fun _ _ h => h.elim) fun _ _ _ _ _ _ _ h => h.elim
  exact ⟨{ default := s, uniq := fun t => hs t fun _ _ h => h.elim }⟩

/-- The sieve of the clopens that lie in `U` or in `V` covers `U ⊔ V`. -/
private def sieveSup (U V : Clopens X) : Sieve (U ⊔ V) where
  arrows Z _ := Z ≤ U ∨ Z ≤ V
  downward_closed h g := h.imp g.le.trans g.le.trans

/-- The sieve `sieveSup U V` is covering. -/
private theorem sieveSup_mem (U V : Clopens X) : sieveSup U V ∈ grothendieckTopology X (U ⊔ V) :=
  mem_grothendieckTopology_iff.2 fun x hx => by
    obtain hx | hx : x ∈ U ∨ x ∈ V := by simpa [← SetLike.mem_coe] using hx
    · exact ⟨U, le_sup_left, Or.inl le_rfl, hx⟩
    · exact ⟨V, le_sup_right, Or.inr le_rfl, hx⟩

/-- Sections of a sheaf of types over two disjoint clopens glue. -/
private theorem exists_res_of_isSheaf {F : (Clopens X)ᵒᵖ ⥤ Type w}
    (hF : Presieve.IsSheaf (grothendieckTopology X) F) {U V : Clopens X} (hd : Disjoint U V)
    (a : F.obj (op U)) (b : F.obj (op V)) :
    ∃ s : F.obj (op (U ⊔ V)), res F le_sup_left s = a ∧ res F le_sup_right s = b := by
  classical
  have h0 := nonempty_unique_of_isSheaf hF
  let x : Presieve.FamilyOfElements F (sieveSup U V).arrows := fun Z _ hf =>
    if h : Z ≤ U then res F h a else res F (Or.resolve_left hf h) b
  have hx : x.Compatible := by
    rw [Presieve.compatible_iff_sieveCompatible]
    intro Z Z' f g hf
    change _ = F.map g.op _
    obtain ⟨hg, rfl⟩ : ∃ hg : Z' ≤ Z, g = homOfLE hg := ⟨g.le, Subsingleton.elim _ _⟩
    by_cases hZ : Z ≤ U
    · simp only [x, dite_eq_left hZ, dite_eq_left (hg.trans hZ)]
      exact (res_res F hg hZ a).symm
    · by_cases hZ' : Z' ≤ U
      · have hbot : Z' = ⊥ :=
          le_bot_iff.1 (hd hZ' (hg.trans (Or.resolve_left hf hZ)))
        subst hbot
        obtain ⟨_⟩ := h0
        exact Subsingleton.elim (α := F.obj (op (⊥ : Clopens X))) _ _
      · simp only [x, dite_eq_right hZ, dite_eq_right hZ']
        exact (res_res F hg _ b).symm
  obtain ⟨s, hs, -⟩ := hF _ (sieveSup_mem U V) x hx
  refine ⟨s, ?_, ?_⟩
  · exact (hs (homOfLE le_sup_left) (Or.inl le_rfl)).trans (by simp [x, res])
  · refine (hs (homOfLE le_sup_right) (Or.inr le_rfl)).trans ?_
    by_cases h : V ≤ U
    · have hbot : V = ⊥ := le_bot_iff.1 (hd h le_rfl)
      subst hbot
      obtain ⟨_⟩ := h0
      exact Subsingleton.elim (α := F.obj (op (⊥ : Clopens X))) _ _
    · simp [x, h, res]

/-- A sheaf of types on the clopens takes disjoint unions to products. -/
private theorem bijectiveOnDisjoint_of_isSheaf {F : (Clopens X)ᵒᵖ ⥤ Type w}
    (hF : Presieve.IsSheaf (grothendieckTopology X) F) : BijectiveOnDisjoint F := by
  refine fun U V hd => ⟨fun s s' h => ?_, fun ⟨a, b⟩ => ?_⟩
  · obtain ⟨ha, hb⟩ := Prod.ext_iff.1 h
    refine (hF _ (sieveSup_mem U V)).isSeparatedFor.ext fun Z f hf => ?_
    obtain ⟨g, rfl⟩ : ∃ g : Z ≤ U ⊔ V, f = homOfLE g := ⟨f.le, Subsingleton.elim _ _⟩
    rcases hf with hZ | hZ
    · simpa only [res_res] using congrArg (res F hZ) ha
    · simpa only [res_res] using congrArg (res F hZ) hb
  · obtain ⟨s, ha, hb⟩ := exists_res_of_isSheaf hF hd a b
    exact ⟨s, Prod.ext ha hb⟩

variable {A : Type u'} [Category.{v} A]

/-- A presheaf on the clopens sends the empty clopen to a terminal object and a disjoint union of
two clopens to the product. -/
structure IsClopenSheaf (P : (Clopens X)ᵒᵖ ⥤ A) : Prop where
  /-- The value on the empty clopen is terminal. -/
  isTerminal : Nonempty (IsTerminal (P.obj (op ⊥)))
  /-- The value on a disjoint union is the product of the two values. -/
  isLimit : ∀ U V : Clopens X, Disjoint U V → Nonempty (IsLimit (BinaryFan.mk
    (P.map (homOfLE (le_sup_left : U ≤ U ⊔ V)).op)
    (P.map (homOfLE (le_sup_right : V ≤ U ⊔ V)).op)))

/-- A presheaf on the clopens of a profinite space is a sheaf if and only if it sends the empty
clopen to a terminal object and disjoint unions to products. -/
theorem isSheaf_grothendieckTopology_iff (P : (Clopens X)ᵒᵖ ⥤ A) :
    Presheaf.IsSheaf (grothendieckTopology X) P ↔ IsClopenSheaf P := by
  constructor
  · intro hP
    have h0 := fun E => nonempty_unique_of_isSheaf (hP E)
    have h2 := fun E => bijectiveOnDisjoint_of_isSheaf (hP E)
    refine ⟨?_, fun U V hd => ?_⟩
    · have (E : A) : Unique (E ⟶ P.obj (op ⊥)) := Classical.choice (h0 E)
      exact ⟨IsTerminal.ofUnique _⟩
    · have hb (E : A) := h2 E U V hd
      choose lift hlift using fun s : BinaryFan (P.obj (op U)) (P.obj (op V)) =>
        (hb s.pt).2 (s.fst, s.snd)
      exact ⟨BinaryFan.IsLimit.mk _ (fun {T} f g => lift (BinaryFan.mk f g))
        (fun f g => (Prod.ext_iff.1 (hlift (BinaryFan.mk f g))).1)
        (fun f g => (Prod.ext_iff.1 (hlift (BinaryFan.mk f g))).2)
        fun f g m hf hg => (hb _).1 <|
          (Prod.ext hf hg).trans (hlift (BinaryFan.mk f g)).symm⟩
  · rintro ⟨⟨h0⟩, h2⟩ E
    refine isSheaf_of_bijective (fun U V hd => ?_) ⟨{
      default := h0.from E
      uniq := fun f => h0.hom_ext _ _ }⟩
    obtain ⟨hl⟩ := h2 U V hd
    refine ⟨fun f g h => ?_, fun ⟨a, b⟩ => ?_⟩
    · obtain ⟨ha, hb⟩ := Prod.ext_iff.1 h
      exact BinaryFan.IsLimit.hom_ext hl ha hb
    · obtain ⟨l, ha, hb⟩ := BinaryFan.IsLimit.lift' hl a b
      exact ⟨l, Prod.ext ha hb⟩

variable (X A)

/-- On a profinite space, sheaves are equivalent to presheaves on the clopens which send the empty
clopen to a terminal object and disjoint unions to products. The functor restricts a sheaf to the
clopens. -/
noncomputable def sheafEquivalence [HasLimitsOfSize.{u, u} A] :
    Sheaf (Opens.grothendieckTopology X) A ≌
      ObjectProperty.FullSubcategory (IsClopenSheaf (X := X) (A := A)) :=
  ((toOpensFunctor X).sheafInducedTopologyEquivOfIsCoverDense
    (Opens.grothendieckTopology X) A).symm.trans
    { functor := ObjectProperty.ιOfLE fun P h => (isSheaf_grothendieckTopology_iff P).1 h
      inverse := ObjectProperty.ιOfLE fun P h => (isSheaf_grothendieckTopology_iff P).2 h
      unitIso := Iso.refl _
      counitIso := Iso.refl _ }

/-- The value on a clopen of the functor attached to a sheaf is the value of the sheaf. -/
noncomputable def sheafEquivalenceFunctorObjIso [HasLimitsOfSize.{u, u} A]
    (F : Sheaf (Opens.grothendieckTopology X) A) :
    ((sheafEquivalence X A).functor.obj F).obj ≅ (toOpensFunctor X).op ⋙ F.obj :=
  (Iso.refl _)

end TopologicalSpace.Clopens
