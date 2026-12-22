/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Invariants
public import TauCeti.RepresentationTheory.GKModule.Hom
public import TauCeti.RepresentationTheory.GKModule.Irreducible
public import TauCeti.RepresentationTheory.Smooth.Basic

/-!
# Commuting actions on a `(𝔤, K)`-module

The finite adelic group acts on automorphic forms by operators commuting with the
`(𝔤, K)`-action at infinity. Only the `K`-orbits have to span finite-dimensional
spaces. Thus one cannot simply use a `(𝔤, K × G)`-module for this purpose.

A subquotient for the joint action is the target of a surjective equivariant map
from a `G`-stable `(𝔤, K)`-submodule. For an irreducible target a nonzero map suffices.
At each compact open level, admissibility tests the multiplicity of each `K`-type.
The fixed space at that level may itself be infinite-dimensional.

This supplies the algebraic subquotient test in AutomorphicFormsOnReductiveGroups §3.2.
-/

public section

namespace TauCeti.GKModule

variable {k 𝔤 K : Type*} [Field k] [LieRing 𝔤] [LieAlgebra k 𝔤] [Monoid K]
  {Ad : Representation k K 𝔤} [Representation.IsLieAction Ad]
  {V : Type*} [AddCommGroup V] [Module k V] [LieRingModule 𝔤 V] [LieModule k 𝔤 V]
  {W : Type*} [AddCommGroup W] [Module k W] [LieRingModule 𝔤 W] [LieModule k 𝔤 W]
  {D : Type*} [AddCommGroup D] [Module k D] [LieRingModule 𝔤 D] [LieModule k 𝔤 D]

/-- A representation of a monoid `G` by endomorphisms of the `(𝔤, K)`-module `M`. -/
structure CommutingAction (M : GKModule Ad V) (G : Type*) [Monoid G] where
  /-- The additional action on the underlying vector space. -/
  ρ : Representation k G V
  /-- The additional action commutes with the Lie algebra action. -/
  map_lie (g : G) (x : 𝔤) (v : V) : ρ g ⁅x, v⁆ = ⁅x, ρ g v⁆
  /-- The additional action commutes with the action of `K`. -/
  map_ρ (g : G) (a : K) (v : V) : ρ g (M.ρ a v) = M.ρ a (ρ g v)

namespace CommutingAction

variable {M : GKModule Ad V} {N : GKModule Ad W} {P : GKModule Ad D} {G : Type*}

section Monoid

variable [Monoid G] (A : CommutingAction M G) (B : CommutingAction N G)

/-- A `(𝔤, K)`-submodule is stable if the additional action preserves it. -/
@[expose]
def IsStable (U : GKSubmodule M) : Prop :=
  ∀ (g : G) ⦃v : V⦄, v ∈ U → A.ρ g v ∈ U

/-- Restrict the commuting action to a stable submodule. -/
def submodule (U : GKSubmodule M) (hU : A.IsStable U) : (M.submodule U).CommutingAction G where
  ρ := A.ρ.subrepresentation U.toLieSubmodule.toSubmodule fun g _ hv ↦ hU g hv
  map_lie g x v := Subtype.ext (A.map_lie g x v)
  map_ρ g a v := by
    apply Subtype.ext
    rw [submodule_ρ_apply_coe]
    change A.ρ g (((M.submodule U).ρ a v).val) = M.ρ a (A.ρ g v)
    rw [submodule_ρ_apply_coe, A.map_ρ]

@[simp]
theorem submodule_ρ_apply_coe (U : GKSubmodule M) (hU : A.IsStable U) (g : G)
    (v : U.toLieSubmodule) : ((A.submodule U hU).ρ g v : V) = A.ρ g v :=
  (rfl)

/-- Irreducibility for the joint action of `𝔤`, `K` and `G`. -/
structure IsIrreducible : Prop where
  /-- An irreducible representation is nonzero. -/
  nontrivial : Nontrivial V
  /-- No proper nonzero submodule is stable under all three actions. -/
  eq_top : ∀ U : GKSubmodule M, A.IsStable U → U ≠ ⊥ → U = ⊤

/-- Irreducibility for `(𝔤, K)` alone suffices for joint irreducibility. -/
theorem isIrreducible (h : M.IsIrreducible) : A.IsIrreducible :=
  ⟨h.nontrivial, fun U _ hU ↦ (h.eq_bot_or_eq_top U).resolve_left hU⟩

/-- `B` occurs as a subquotient of `A` for the three actions simultaneously. -/
@[expose]
def IsSubquotientOf (B : CommutingAction N G) (A : CommutingAction M G) : Prop :=
  ∃ (U : GKSubmodule M) (hU : A.IsStable U) (f : (M.submodule U).Hom N),
    (A.submodule U hU).ρ.IsIntertwiningMap B.ρ f.toLieModuleHom.toLinearMap ∧
      Function.Surjective f

variable {A B} {C : CommutingAction P G}

/-- The image of a joint intertwiner is stable under the additional action. -/
theorem isStable_range {f : M.Hom N}
    (hf : A.ρ.IsIntertwiningMap B.ρ f.toLieModuleHom.toLinearMap) :
    B.IsStable f.range := by
  intro g w hw
  obtain ⟨v, rfl⟩ := Hom.mem_range.mp hw
  exact Hom.mem_range.mpr ⟨_, hf.isIntertwining g v⟩

/-- Any nonzero joint intertwiner to an irreducible target is surjective. -/
theorem IsIrreducible.surjective (hB : B.IsIrreducible) {f : M.Hom N}
    (hf : A.ρ.IsIntertwiningMap B.ρ f.toLieModuleHom.toLinearMap)
    (hne : ∃ v, f v ≠ 0) : Function.Surjective f := by
  apply Hom.range_eq_top_iff.mp
  apply hB.eq_top _ (isStable_range hf)
  obtain ⟨v, hv⟩ := hne
  have hm : f v ∈ f.range := Hom.mem_range.mpr ⟨v, rfl⟩
  intro h
  rw [h, GKSubmodule.mem_bot] at hm
  exact hv hm

/-- To detect an irreducible subquotient it suffices to find a nonzero joint
intertwiner from a stable submodule. -/
theorem isSubquotientOf_iff_exists_ne_zero (hB : B.IsIrreducible) :
    B.IsSubquotientOf A ↔
      ∃ (U : GKSubmodule M) (hU : A.IsStable U) (f : (M.submodule U).Hom N),
        (A.submodule U hU).ρ.IsIntertwiningMap B.ρ f.toLieModuleHom.toLinearMap ∧
          ∃ v, f v ≠ 0 := by
  constructor
  · rintro ⟨U, hU, f, hf, hs⟩
    have : Nontrivial W := hB.nontrivial
    obtain ⟨w, hw⟩ := exists_ne (0 : W)
    obtain ⟨v, rfl⟩ := hs w
    exact ⟨U, hU, f, hf, v, hw⟩
  · rintro ⟨U, hU, f, hf, hn⟩
    exact ⟨U, hU, f, hf, hB.surjective hf hn⟩

/-- A quotient of a subquotient is still a subquotient. -/
theorem IsSubquotientOf.of_surjective (h : B.IsSubquotientOf A) (q : N.Hom P)
    (hq : B.ρ.IsIntertwiningMap C.ρ q.toLieModuleHom.toLinearMap) (hs : Function.Surjective q) :
    C.IsSubquotientOf A := by
  obtain ⟨U, hU, f, hf, hf'⟩ := h
  refine ⟨U, hU, q.comp f, ⟨fun g v ↦ ?_⟩, ?_⟩
  · change (q.comp f) ((A.submodule U hU).ρ g v) = C.ρ g ((q.comp f) v)
    rw [Hom.comp_apply, Hom.comp_apply]
    exact (congrArg q (hf.isIntertwining g v)).trans (hq.isIntertwining g (f v))
  · rw [Hom.coe_comp]
    exact hs.comp hf'

/-- An irreducible joint action stays irreducible on a nonzero quotient. -/
theorem IsIrreducible.of_surjective [Nontrivial D] (hB : B.IsIrreducible)
    (q : N.Hom P) (hq : B.ρ.IsIntertwiningMap C.ρ q.toLieModuleHom.toLinearMap)
    (hs : Function.Surjective q) : C.IsIrreducible := by
  refine ⟨inferInstance, fun U hu hn ↦ ?_⟩
  let T : GKSubmodule N :=
    { toLieSubmodule := U.toLieSubmodule.comap q.toLieModuleHom
      apply_mem := fun a w hw ↦ by
        change q (N.ρ a w) ∈ U
        rw [q.map_ρ_apply]
        exact U.apply_mem a hw }
  have ht : B.IsStable T := by
    intro g w hw
    have e : q (B.ρ g w) = C.ρ g (q w) := hq.isIntertwining g w
    change q (B.ρ g w) ∈ U
    rw [e]
    exact hu g hw
  have hne : T ≠ ⊥ := by
    intro he
    apply hn
    apply bot_unique
    intro d hd
    obtain ⟨w, rfl⟩ := hs d
    have hw : w ∈ T := hd
    rw [he, GKSubmodule.mem_bot] at hw
    rw [hw, map_zero, GKSubmodule.mem_bot]
  apply top_unique
  intro d _
  obtain ⟨w, rfl⟩ := hs d
  change w ∈ T
  rw [hB.eq_top T ht hne]
  exact GKSubmodule.mem_top _

/-- The inverse of a bijective joint intertwiner commutes with the three actions. -/
theorem exists_inverse (q : N.Hom P)
    (hq : B.ρ.IsIntertwiningMap C.ρ q.toLieModuleHom.toLinearMap)
    (hb : Function.Bijective q) :
    ∃ t : P.Hom N, C.ρ.IsIntertwiningMap B.ρ t.toLieModuleHom.toLinearMap ∧
      Function.LeftInverse t q ∧ Function.RightInverse t q := by
  let e := Equiv.ofBijective q hb
  have hq' (d : D) : q (e.symm d) = d := e.apply_symm_apply d
  let t : P.Hom N :=
    { toLieModuleHom := q.toLieModuleHom.inverse e.symm e.symm_apply_apply e.apply_symm_apply
      map_ρ := fun a d ↦ by
        apply hb.injective
        change q (e.symm (P.ρ a d)) = q (N.ρ a (e.symm d))
        rw [q.map_ρ_apply, hq', hq'] }
  refine ⟨t, ⟨fun g d ↦ ?_⟩, e.symm_apply_apply, e.apply_symm_apply⟩
  apply hb.injective
  change q (e.symm (C.ρ g d)) = q (B.ρ g (e.symm d))
  have h : q (B.ρ g (e.symm d)) = C.ρ g (q (e.symm d)) := hq.isIntertwining g (e.symm d)
  rw [h, hq', hq']

/-- Changing the candidate by a bijective joint intertwiner preserves occurrence. -/
theorem isSubquotientOf_iff_of_bijective (q : N.Hom P)
    (hq : B.ρ.IsIntertwiningMap C.ρ q.toLieModuleHom.toLinearMap)
    (hb : Function.Bijective q) : B.IsSubquotientOf A ↔ C.IsSubquotientOf A := by
  obtain ⟨t, ht, htq, _⟩ := exists_inverse q hq hb
  exact ⟨fun h ↦ h.of_surjective q hq hb.2, fun h ↦ h.of_surjective t ht htq.surjective⟩

/-- A joint embedding exhibits its source as a subquotient of its target. -/
theorem isSubquotientOf_of_injective (q : N.Hom P)
    (hq : B.ρ.IsIntertwiningMap C.ρ q.toLieModuleHom.toLinearMap)
    (hi : Function.Injective q) : B.IsSubquotientOf C := by
  let i : N.Hom (P.submodule q.range) :=
    { toLieModuleHom := q.toLieModuleHom.codRestrict q.range.toLieSubmodule
        (fun w ↦ Hom.mem_range.mpr ⟨w, rfl⟩)
      map_ρ := fun a w ↦ by
        apply Subtype.ext
        rw [GKModule.submodule_ρ_apply_coe]
        exact q.map_ρ_apply a w }
  have hi' : Function.Bijective i := by
    refine ⟨fun _ _ h ↦ hi (congrArg Subtype.val h), fun d ↦ ?_⟩
    obtain ⟨w, hw⟩ := Hom.mem_range.mp d.property
    exact ⟨w, Subtype.ext hw⟩
  have hs := isStable_range hq
  have h : B.ρ.IsIntertwiningMap (C.submodule q.range hs).ρ i.toLieModuleHom.toLinearMap := by
    refine ⟨fun g w ↦ ?_⟩
    apply Subtype.ext
    rw [submodule_ρ_apply_coe]
    exact hq.isIntertwining g w
  obtain ⟨t, ht, htq, _⟩ := exists_inverse i h hi'
  exact ⟨_, hs, t, ht, htq.surjective⟩

/-- Every joint action is a subquotient of itself. -/
theorem isSubquotientOf_self (A : CommutingAction M G) : A.IsSubquotientOf A := by
  apply isSubquotientOf_of_injective (Hom.id M)
  · refine ⟨fun g v ↦ ?_⟩
    change (Hom.id M) _ = A.ρ g ((Hom.id M) v)
    simp
  · rw [Hom.coe_id]
    exact Function.injective_id

/-- Enlarging the ambient module by a joint embedding preserves occurrence. -/
theorem IsSubquotientOf.of_injective (h : B.IsSubquotientOf A) (q : M.Hom P)
    (hq : A.ρ.IsIntertwiningMap C.ρ q.toLieModuleHom.toLinearMap)
    (hi : Function.Injective q) : B.IsSubquotientOf C := by
  obtain ⟨U, hU, f, hf, hs⟩ := h
  let i : (M.submodule U).Hom M :=
    { toLieModuleHom := U.toLieSubmodule.incl
      map_ρ := fun a v ↦ M.submodule_ρ_apply_coe U a v }
  have hi' : Function.Injective (q.comp i) := by
    rw [Hom.coe_comp]
    exact hi.comp (fun _ _ h ↦ Subtype.ext h)
  have he : (A.submodule U hU).IsSubquotientOf C := by
    refine isSubquotientOf_of_injective (q.comp i) ⟨fun g v ↦ ?_⟩ hi'
    change (q.comp i) _ = C.ρ g ((q.comp i) v)
    rw [Hom.comp_apply, Hom.comp_apply]
    exact hq.isIntertwining g v
  exact he.of_surjective f hf hs

end Monoid

section Group

variable [Group G] (A : CommutingAction M G) (B : CommutingAction N G)

/-- The vectors fixed by the additional action of a subgroup `J` form a `(𝔤, K)`-submodule. -/
noncomputable def fixed (J : Subgroup G) : GKSubmodule M where
  toLieSubmodule :=
    { toSubmodule := Representation.invariants (A.ρ.comp J.subtype)
      lie_mem := by
        intro x v hv g
        change A.ρ g.val ⁅x, v⁆ = ⁅x, v⁆
        have hg : A.ρ g.val v = v := hv g
        rw [A.map_lie, hg] }
  apply_mem := by
    intro a v hv g
    change A.ρ g.val (M.ρ a v) = M.ρ a v
    have hg : A.ρ g.val v = v := hv g
    rw [A.map_ρ, hg]

@[simp]
theorem mem_fixed_iff {J : Subgroup G} {v : V} :
    v ∈ A.fixed J ↔ ∀ g : J, A.ρ g.val v = v :=
  (Iff.rfl)

variable {B} {C : CommutingAction P G}

/-- Restriction of a joint intertwiner to the `J`-fixed vectors. -/
def fixedMap (q : N.Hom P) (hq : B.ρ.IsIntertwiningMap C.ρ q.toLieModuleHom.toLinearMap)
    (J : Subgroup G) : (N.submodule (B.fixed J)).Hom (P.submodule (C.fixed J)) where
  toLieModuleHom :=
    { toFun := fun w ↦ ⟨q w.val, C.mem_fixed_iff.mpr fun g ↦ by
        have h : q (B.ρ g.val w) = C.ρ g.val (q w) := hq.isIntertwining g.val w
        rw [← h, (B.mem_fixed_iff.mp w.property) g]⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add q _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul q _ _)
      map_lie' := fun {x w} ↦ Subtype.ext (q.map_lie x w.val) }
  map_ρ := by
    intro a v
    apply Subtype.ext
    rw [GKModule.submodule_ρ_apply_coe]
    change q (((N.submodule (B.fixed J)).ρ a v).val) = P.ρ a (q v.val)
    rw [GKModule.submodule_ρ_apply_coe, q.map_ρ_apply]

@[simp]
theorem fixedMap_apply_coe (q : N.Hom P)
    (hq : B.ρ.IsIntertwiningMap C.ρ q.toLieModuleHom.toLinearMap)
    (J : Subgroup G) (v : (B.fixed J).toLieSubmodule) : (fixedMap q hq J v : D) = q v :=
  (rfl)

variable [TopologicalSpace G]

/-- The additional representation is smooth, and each `K`-type has finite multiplicity
on the vectors fixed by any compact open subgroup of `G`. -/
structure IsAdmissible : Prop where
  /-- Every vector has an open stabilizer for the additional action. -/
  isSmooth : A.ρ.IsSmooth
  /-- At each compact open level all the compact multiplicities are finite. -/
  finiteMultiplicities : ∀ J : OpenSubgroup G, IsCompact (J : Set G) →
    (M.submodule (A.fixed J.toSubgroup)).ρ.HasFiniteMultiplicities

/-- An irreducible admissible subquotient for all three actions. -/
structure IsConstituentOf (B : CommutingAction N G) (A : CommutingAction M G) : Prop where
  /-- Irreducibility of the candidate for the joint action. -/
  irreducible : B.IsIrreducible
  /-- Admissibility of the candidate. -/
  admissible : B.IsAdmissible
  /-- Occurrence as a quotient of a joint submodule of the ambient representation. -/
  subquotient : B.IsSubquotientOf A

variable {A}

/-- Smoothness of the additional action passes to a joint subquotient. -/
theorem IsSubquotientOf.isSmooth [SeparatelyContinuousMul G] [A.ρ.IsSmooth]
    (h : B.IsSubquotientOf A) : B.ρ.IsSmooth := by
  obtain ⟨U, hU, f, hf, hs⟩ := h
  have : (A.submodule U hU).ρ.IsSmooth :=
    inferInstanceAs (A.ρ.subrepresentation U.toLieSubmodule.toSubmodule
      (fun g _ hv ↦ hU g hv)).IsSmooth
  exact Representation.IsSmooth.of_surjective
    (f.toLieModuleHom.toLinearMap.intertwiningMap_of_isIntertwiningMap
      (A.submodule U hU).ρ B.ρ hf.isIntertwining) hs

/-- A subrepresentation for all three actions inherits admissibility. -/
theorem IsAdmissible.of_injective (hC : C.IsAdmissible) (q : N.Hom P)
    (hq : B.ρ.IsIntertwiningMap C.ρ q.toLieModuleHom.toLinearMap)
    (hi : Function.Injective q) : B.IsAdmissible := by
  have : C.ρ.IsSmooth := hC.isSmooth
  let t := q.toLieModuleHom.toLinearMap.intertwiningMap_of_isIntertwiningMap B.ρ C.ρ
    hq.isIntertwining
  refine ⟨Representation.IsSmooth.of_injective t hi, fun J hJ ↦ ?_⟩
  apply (hC.finiteMultiplicities J hJ).of_injective (fixedMap q hq J.toSubgroup).toIntertwiningMap
  rw [Hom.coe_toIntertwiningMap]
  exact fun x y h ↦ Subtype.ext (hi (congrArg Subtype.val h))

/-- Being an irreducible admissible subquotient depends only on the joint
isomorphism class of the candidate. -/
theorem isConstituentOf_iff_of_bijective (q : N.Hom P)
    (hq : B.ρ.IsIntertwiningMap C.ρ q.toLieModuleHom.toLinearMap)
    (hb : Function.Bijective q) : B.IsConstituentOf A ↔ C.IsConstituentOf A := by
  obtain ⟨t, ht, htq, hqt⟩ := exists_inverse q hq hb
  constructor
  · rintro ⟨hi, ha, ho⟩
    have : Nontrivial W := hi.nontrivial
    have : Nontrivial D := hb.1.nontrivial
    exact ⟨hi.of_surjective q hq hb.2, ha.of_injective t ht hqt.injective,
      ho.of_surjective q hq hb.2⟩
  · rintro ⟨hi, ha, ho⟩
    have : Nontrivial D := hi.nontrivial
    have : Nontrivial W := hqt.injective.nontrivial
    exact ⟨hi.of_surjective t ht htq.surjective, ha.of_injective q hq hb.1,
      ho.of_surjective t ht htq.surjective⟩

end Group

end CommutingAction

end TauCeti.GKModule
