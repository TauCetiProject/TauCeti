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
import Mathlib.Algebra.Lie.IdealOperations
import TauCeti.RepresentationTheory.Intertwining
import TauCeti.RepresentationTheory.Invariants

/-!
# Commuting actions on a `(𝔤, K)`-module

The finite adelic group acts on automorphic forms by operators commuting with the
`(𝔤, K)`-action at infinity. Only the `K`-orbits have to span finite-dimensional
spaces. Thus one cannot simply use a `(𝔤, K × G)`-module for this purpose.

A subquotient for the joint action is the target of a surjective equivariant map
from a `G`-stable `(𝔤, K)`-submodule. For an irreducible target a nonzero map suffices.
At each compact open level, admissibility tests the multiplicity of each `K`-type.
The fixed space at that level may itself be infinite-dimensional.

## References

* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations* (1979),
  §4.6, p. 196, for the definition by occurrence as a subquotient.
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

@[ext]
theorem ext {A A' : CommutingAction M G} (h : A.ρ = A'.ρ) : A = A' := by
  cases A
  cases A'
  congr

/-- A `(𝔤, K)`-submodule is stable if the additional action preserves it. -/
def IsStable (U : GKSubmodule M) : Prop :=
  ∀ (g : G) ⦃v : V⦄, v ∈ U → A.ρ g v ∈ U

theorem isStable_iff {U : GKSubmodule M} :
    A.IsStable U ↔ ∀ (g : G) ⦃v : V⦄, v ∈ U → A.ρ g v ∈ U :=
  Iff.rfl

/-- Restrict the commuting action to a stable submodule. -/
def submodule (U : GKSubmodule M) (hU : A.IsStable U) : (M.submodule U).CommutingAction G where
  ρ := A.ρ.subrepresentation U.toLieSubmodule.toSubmodule fun g _ hv ↦ hU g hv
  map_lie g x v := Subtype.ext (A.map_lie g x v)
  map_ρ g a v := by
    apply Subtype.ext
    rw [submodule_ρ_apply_coe]
    exact (congrArg (A.ρ g) (M.submodule_ρ_apply_coe U a v)).trans (A.map_ρ g a v)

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
def IsSubquotientOf (B : CommutingAction N G) (A : CommutingAction M G) : Prop :=
  ∃ (U : GKSubmodule M) (hU : A.IsStable U) (f : (M.submodule U).Hom N),
    (A.submodule U hU).ρ.IsIntertwiningMap B.ρ f.toLieModuleHom.toLinearMap ∧
      Function.Surjective f

theorem isSubquotientOf_iff :
    B.IsSubquotientOf A ↔
      ∃ (U : GKSubmodule M) (hU : A.IsStable U) (f : (M.submodule U).Hom N),
        (A.submodule U hU).ρ.IsIntertwiningMap B.ρ f.toLieModuleHom.toLinearMap ∧
          Function.Surjective f :=
  Iff.rfl

variable {A B} {C : CommutingAction P G}

/-- The image of a joint intertwiner is stable under the additional action. -/
theorem _root_.Representation.IsIntertwiningMap.isStable_range {f : M.Hom N}
    (hf : A.ρ.IsIntertwiningMap B.ρ f.toLieModuleHom.toLinearMap) :
    B.IsStable f.range := by
  intro g w hw
  have h : Function.Semiconj f (A.ρ g) (B.ρ g) := hf.isIntertwining g
  exact Hom.mem_range.mpr (h.mapsTo_range (Hom.mem_range.mp hw))

/-- The inverse image of a stable submodule under a joint intertwiner is stable. -/
theorem _root_.Representation.IsIntertwiningMap.isStable_comap {f : M.Hom N}
    (hf : A.ρ.IsIntertwiningMap B.ρ f.toLieModuleHom.toLinearMap)
    {U : GKSubmodule N} (hU : B.IsStable U) : A.IsStable (U.comap f) := by
  intro g v hv
  have e : f (A.ρ g v) = B.ρ g (f v) := hf.isIntertwining g v
  rw [GKSubmodule.mem_comap, e]
  exact hU g (GKSubmodule.mem_comap.mp hv)

/-- Any nonzero joint intertwiner to an irreducible target is surjective. -/
theorem IsIrreducible.surjective_of_exists_ne_zero (hB : B.IsIrreducible) {f : M.Hom N}
    (hf : A.ρ.IsIntertwiningMap B.ρ f.toLieModuleHom.toLinearMap)
    (hne : ∃ v, f v ≠ 0) : Function.Surjective f := by
  apply Hom.range_eq_top_iff.mp
  apply hB.eq_top _ hf.isStable_range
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
    exact ⟨U, hU, f, hf, hB.surjective_of_exists_ne_zero hf hn⟩

/-- A quotient of a subquotient is still a subquotient. -/
theorem IsSubquotientOf.of_surjective (h : B.IsSubquotientOf A) (q : N.Hom P)
    (hq : B.ρ.IsIntertwiningMap C.ρ q.toLieModuleHom.toLinearMap) (hs : Function.Surjective q) :
    C.IsSubquotientOf A := by
  obtain ⟨U, hU, f, hf, hf'⟩ := h
  refine ⟨U, hU, q.comp f, ⟨fun g v ↦ ?_⟩, ?_⟩
  · have h : Function.Semiconj f ((A.submodule U hU).ρ g) (B.ρ g) := hf.isIntertwining g
    rw [LieModuleHom.coe_toLinearMap, Hom.coe_toLieModuleHom, Hom.coe_comp]
    exact h.trans (hq.isIntertwining g) v
  · rw [Hom.coe_comp]
    exact hs.comp hf'

/-- An irreducible joint action stays irreducible on a nonzero quotient. -/
theorem IsIrreducible.of_surjective [Nontrivial D] (hB : B.IsIrreducible)
    (q : N.Hom P) (hq : B.ρ.IsIntertwiningMap C.ρ q.toLieModuleHom.toLinearMap)
    (hs : Function.Surjective q) : C.IsIrreducible := by
  refine ⟨inferInstance, fun U hu hn ↦ ?_⟩
  let T := U.comap q
  have ht : B.IsStable T := hq.isStable_comap hu
  have hr : q.toLieModuleHom.range = ⊤ := (LieModuleHom.range_eq_top q.toLieModuleHom).mpr hs
  have him : T.toLieSubmodule.map q.toLieModuleHom = U.toLieSubmodule := by
    rw [show T = U.comap q from rfl, GKSubmodule.toLieSubmodule_comap]
    exact LieSubmodule.map_comap_eq U.toLieSubmodule q.toLieModuleHom (by rw [hr]; exact le_top)
  have hne : T ≠ ⊥ := by
    intro he
    apply hn
    apply GKSubmodule.toLieSubmodule_injective
    rw [← him, he, GKSubmodule.toLieSubmodule_bot, LieSubmodule.map_bot,
      GKSubmodule.toLieSubmodule_bot]
  apply GKSubmodule.toLieSubmodule_injective
  rw [← him, hB.eq_top T ht hne, GKSubmodule.toLieSubmodule_top, LieModuleHom.map_top,
    hr, GKSubmodule.toLieSubmodule_top]

/-- The inverse of a bijective joint intertwiner commutes with the three actions. -/
theorem exists_inverse (q : N.Hom P)
    (hq : B.ρ.IsIntertwiningMap C.ρ q.toLieModuleHom.toLinearMap)
    (hb : Function.Bijective q) :
    ∃ t : P.Hom N, C.ρ.IsIntertwiningMap B.ρ t.toLieModuleHom.toLinearMap ∧
      Function.LeftInverse t q ∧ Function.RightInverse t q := by
  let e := Equiv.ofBijective q hb
  let t : P.Hom N :=
    { toLieModuleHom := q.toLieModuleHom.inverse e.symm e.symm_apply_apply e.apply_symm_apply
      map_ρ := fun a ↦
        Function.Semiconj.inverse_left (q.map_ρ_apply a) e.symm_apply_apply e.apply_symm_apply }
  exact ⟨t, ⟨fun g ↦ Function.Semiconj.inverse_left (hq.isIntertwining g)
    e.symm_apply_apply e.apply_symm_apply⟩, e.symm_apply_apply, e.apply_symm_apply⟩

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
  let i := q.codRestrict q.range (fun w ↦ Hom.mem_range.mpr ⟨w, rfl⟩)
  let e : Set.range q ≃ q.range.toLieSubmodule :=
    Equiv.subtypeEquivRight fun w ↦ (Hom.mem_range (φ := q) (w := w)).symm
  have hi' : Function.Bijective i := by
    have hi' := e.bijective.comp (Set.rangeFactorization_bijective.mpr hi)
    convert hi' using 1
    funext w
    apply Subtype.ext
    exact q.codRestrict_apply_coe _ _ w
  have hs := hq.isStable_range
  have h : B.ρ.IsIntertwiningMap (C.submodule q.range hs).ρ i.toLieModuleHom.toLinearMap := by
    refine ⟨fun g w ↦ ?_⟩
    apply Subtype.ext
    simp only [LieModuleHom.coe_toLinearMap, Hom.coe_toLieModuleHom, i,
      submodule_ρ_apply_coe, Hom.codRestrict_apply_coe]
    exact hq.isIntertwining g w
  obtain ⟨t, ht, htq, _⟩ := exists_inverse i h hi'
  exact ⟨_, hs, t, ht, htq.surjective⟩

/-- Every joint action is a subquotient of itself. -/
@[simp]
theorem isSubquotientOf_self (A : CommutingAction M G) : A.IsSubquotientOf A := by
  apply isSubquotientOf_of_injective (Hom.id M)
  · refine ⟨fun g v ↦ ?_⟩
    simp only [LieModuleHom.coe_toLinearMap, Hom.coe_toLieModuleHom, Hom.id_apply]
  · rw [Hom.coe_id]
    exact Function.injective_id

/-- Enlarging the ambient module by a joint embedding preserves occurrence. -/
theorem IsSubquotientOf.of_injective (h : B.IsSubquotientOf A) (q : M.Hom P)
    (hq : A.ρ.IsIntertwiningMap C.ρ q.toLieModuleHom.toLinearMap)
    (hi : Function.Injective q) : B.IsSubquotientOf C := by
  obtain ⟨U, hU, f, hf, hs⟩ := h
  have hi' : Function.Injective (q.comp U.incl) := by
    rw [Hom.coe_comp, GKSubmodule.coe_incl]
    exact hi.comp Subtype.val_injective
  have he : (A.submodule U hU).IsSubquotientOf C := by
    refine isSubquotientOf_of_injective (q.comp U.incl) ⟨fun g v ↦ ?_⟩ hi'
    simp only [LieModuleHom.coe_toLinearMap, Hom.coe_toLieModuleHom, Hom.comp_apply,
      GKSubmodule.coe_incl, submodule_ρ_apply_coe]
    exact hq.isIntertwining g v
  exact he.of_surjective f hf hs

/-- Subquotients of subquotients are subquotients. Lift the inner stable submodule
through the outer surjection before composing the quotient maps. -/
theorem IsSubquotientOf.trans (h : B.IsSubquotientOf A) (h' : A.IsSubquotientOf C) :
    B.IsSubquotientOf C := by
  obtain ⟨U, hU, f, hf, sf⟩ := h
  obtain ⟨T, hT, q, hq, sq⟩ := h'
  have hpre : (A.submodule U hU).IsSubquotientOf (C.submodule T hT) := by
    let r := q.comp (U.comap q).incl
    have hr (v : (U.comap q).toLieSubmodule) : r v ∈ U := by
      simp only [r, Hom.comp_apply, GKSubmodule.coe_incl]
      exact GKSubmodule.mem_comap.mp v.property
    refine ⟨_, hq.isStable_comap hU, r.codRestrict U hr, ⟨fun g v ↦ ?_⟩, ?_⟩
    · apply Subtype.ext
      simp only [LieModuleHom.coe_toLinearMap, Hom.coe_toLieModuleHom, Hom.codRestrict_apply_coe,
        submodule_ρ_apply_coe, r, Hom.comp_apply, GKSubmodule.coe_incl]
      exact hq.isIntertwining g v.val
    · intro u
      obtain ⟨t, ht⟩ := sq u.val
      have ht' : t ∈ U.comap q := GKSubmodule.mem_comap.mpr (ht.symm ▸ u.property)
      refine ⟨⟨t, ht'⟩, Subtype.ext ?_⟩
      simpa only [Hom.codRestrict_apply_coe, r, Hom.comp_apply, GKSubmodule.coe_incl] using ht
  have hi : (C.submodule T hT).ρ.IsIntertwiningMap C.ρ T.incl.toLieModuleHom.toLinearMap := by
    refine ⟨fun g t ↦ ?_⟩
    simp only [LieModuleHom.coe_toLinearMap, Hom.coe_toLieModuleHom, GKSubmodule.coe_incl,
      submodule_ρ_apply_coe]
  have hinj : Function.Injective T.incl := by
    rw [GKSubmodule.coe_incl]
    exact Subtype.val_injective
  exact (hpre.of_injective T.incl hi hinj).of_surjective f hf sf

end Monoid

section Group

variable [Group G] (A : CommutingAction M G) (B : CommutingAction N G)

/-- The vectors fixed by the additional action of a subgroup `J` form a `(𝔤, K)`-submodule. -/
noncomputable def fixed (J : Subgroup G) : GKSubmodule M where
  toLieSubmodule :=
    { toSubmodule := Representation.invariants (A.ρ.comp J.subtype)
      lie_mem := by
        intro x v hv g
        have h := (Representation.mem_invariants (A.ρ.comp J.subtype) v).mp hv g
        exact (A.map_lie g.val x v).trans (congrArg (fun w ↦ ⁅x, w⁆) h) }
  apply_mem := by
    intro a v hv g
    have h := (Representation.mem_invariants (A.ρ.comp J.subtype) v).mp hv g
    exact (A.map_ρ g.val a v).trans (congrArg (M.ρ a) h)

@[simp]
theorem mem_fixed {J : Subgroup G} {v : V} :
    v ∈ A.fixed J ↔ ∀ g : J, A.ρ g.val v = v :=
  (Iff.rfl)

variable {B} {C : CommutingAction P G}

private theorem coe_fixedMap_aux (q : N.Hom P)
    (hq : B.ρ.IsIntertwiningMap C.ρ q.toLieModuleHom.toLinearMap)
    (J : Subgroup G) (v : (B.fixed J).toLieSubmodule) :
    let t := q.toLieModuleHom.toLinearMap.intertwiningMap_of_isIntertwiningMap B.ρ C.ρ
      hq.isIntertwining
    ((t.res J.subtype).invariantsMap v : D) = q v := by
  intro t
  exact ((t.res J.subtype).coe_invariantsMap_apply v).trans
    (congrFun (t.coe_res J.subtype) (v : W))

/-- Restriction of a joint intertwiner to the `J`-fixed vectors. -/
noncomputable def fixedMap (q : N.Hom P)
    (hq : B.ρ.IsIntertwiningMap C.ρ q.toLieModuleHom.toLinearMap)
    (J : Subgroup G) : (N.submodule (B.fixed J)).Hom (P.submodule (C.fixed J)) :=
  let t := q.toLieModuleHom.toLinearMap.intertwiningMap_of_isIntertwiningMap B.ρ C.ρ
    hq.isIntertwining
  let he := coe_fixedMap_aux q hq J
  { toLieModuleHom :=
      { toLinearMap := (t.res J.subtype).invariantsMap
        map_lie' := fun {x v} ↦ Subtype.ext <| (he ⁅x, v⁆).trans <|
          (q.map_lie x v.val).trans (congrArg (fun w ↦ ⁅x, w⁆) (he v).symm) }
    map_ρ := fun a v ↦ by
      apply Subtype.ext
      rw [GKModule.submodule_ρ_apply_coe]
      exact (he _).trans <| (congrArg q (N.submodule_ρ_apply_coe _ a v)).trans <|
        (q.map_ρ_apply a v).trans (congrArg (P.ρ a) (he v).symm) }

@[simp]
theorem fixedMap_apply_coe (q : N.Hom P)
    (hq : B.ρ.IsIntertwiningMap C.ρ q.toLieModuleHom.toLinearMap)
    (J : Subgroup G) (v : (B.fixed J).toLieSubmodule) : (fixedMap q hq J v : D) = q v :=
  coe_fixedMap_aux q hq J v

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
structure IsIrreducibleAdmissibleSubquotientOf
    (B : CommutingAction N G) (A : CommutingAction M G) : Prop where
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
  exact (t.res J.toSubgroup.subtype).invariantsMap_injective (by
    rw [Representation.IntertwiningMap.coe_res]
    exact hi)

/-- Being an irreducible admissible subquotient depends only on the joint
isomorphism class of the candidate. -/
theorem isIrreducibleAdmissibleSubquotientOf_iff_of_bijective (q : N.Hom P)
    (hq : B.ρ.IsIntertwiningMap C.ρ q.toLieModuleHom.toLinearMap)
    (hb : Function.Bijective q) :
    B.IsIrreducibleAdmissibleSubquotientOf A ↔ C.IsIrreducibleAdmissibleSubquotientOf A := by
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
