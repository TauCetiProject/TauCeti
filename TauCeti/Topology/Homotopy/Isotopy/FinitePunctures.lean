/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.Isotopy.MappingClassGroup.Relative
public import TauCeti.Topology.Homeomorph.FinitePunctures.Basic
public import Mathlib.GroupTheory.Index
import TauCeti.Data.Set.Function
import TauCeti.Topology.Homotopy.Isotopy.Restrict
import TauCeti.GroupTheory.Index.Ker

/-!
# Ambient isotopy across finite punctures

An ambient isotopy of the complement extends to an ambient isotopy fixing each puncture.
Restriction identifies ambient isotopy classes relative to the punctures with ambient isotopy
classes on the complement. Their action on the punctures defines a permutation homomorphism.
Its kernel consists of the classes with a compact representative fixing every marked point.
Since the punctures form a finite set, this kernel has finite index, dividing `(#P)!`.
-/

public section

open Set Topology

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] {P : Set X}

/-- An ambient isotopy on the complement extends uniquely to one fixing every puncture. -/
theorem existsUnique_ambientIsotopy_extension (hP : P.Finite)
    (hloc : HasConnectedPunctureBasis P) (Φ : AmbientIsotopy (Pᶜ : Set X)) :
    ∃! Ψ : AmbientIsotopy X,
      (∀ (t : unitInterval) (y : (Pᶜ : Set X)),
        Ψ.toContinuousMap (t, (y : X)) = (Φ.toContinuousMap (t, y) : X)) ∧
      ∀ (t : unitInterval) (p : X), p ∈ P → Ψ.toContinuousMap (t, p) = p := by
  obtain ⟨E, hE, ht, hEnd⟩ := exists_puncture_total_homeomorph hP hloc Φ.totalHomeomorph
    (fun z ↦ by simp only [AmbientIsotopy.totalHomeomorph_apply])
  have he (t : unitInterval) (y : (Pᶜ : Set X)) :
      (E (t, y.val)).2 = (Φ.toContinuousMap (t, y) : X) :=
    by simpa only [AmbientIsotopy.totalHomeomorph_apply]
      using congrArg Prod.snd (hE (t, y))
  have hzero : (fun x ↦ (E (0, x)).2) = id :=
    (hloc.dense_compl hP).denseRange_subtypeVal.equalizer
      (continuous_snd.comp (E.continuous.comp (continuous_const.prodMk continuous_id)))
      continuous_id (funext fun y ↦ (he 0 y).trans (congrArg Subtype.val (Φ.map_zero_left y)))
  let Ψ := E.toAmbientIsotopy ht (congrFun hzero)
  have hΨ (t : unitInterval) (y : (Pᶜ : Set X)) :
      Ψ.toContinuousMap (t, (y : X)) = (Φ.toContinuousMap (t, y) : X) := by
    simpa only [Ψ, Homeomorph.toAmbientIsotopy_apply] using he t y
  have hfix (t : unitInterval) (p : X) (hp : p ∈ P) : Ψ.toContinuousMap (t, p) = p := by
    obtain ⟨q, -, hq⟩ := hEnd p hp
    simpa only [Ψ, Homeomorph.toAmbientIsotopy_apply, id_eq] using
      (hq t).trans ((hq 0).symm.trans (congrFun hzero p))
  refine ⟨Ψ, ⟨hΨ, hfix⟩, ?_⟩
  rintro Θ ⟨hΘ, hΘP⟩
  apply AmbientIsotopy.ext
  rintro ⟨t, p⟩
  by_cases hp : p ∈ P
  · exact (hΘP t p hp).trans (hfix t p hp).symm
  · exact (hΘ t ⟨p, hp⟩).trans (hΨ t ⟨p, hp⟩).symm

/-- Isotopy from the identity acts trivially on the punctures. -/
theorem puncturePerm_finalHomeomorph (hP : P.Finite) (hloc : HasConnectedPunctureBasis P)
    (Φ : AmbientIsotopy (Pᶜ : Set X)) : puncturePerm hP hloc Φ.finalHomeomorph = 1 := by
  obtain ⟨Ψ, ⟨hΨ, hfix⟩, -⟩ := existsUnique_ambientIsotopy_extension hP hloc Φ
  have hpoint (p : X) (hp : p ∈ P) : Ψ.finalHomeomorph p = p := by
    simpa only [AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply] using hfix 1 p hp
  have hmarked : Ψ.finalHomeomorph ∈ homeomorphPreservingSet P := by
    rw [mem_homeomorphPreservingSet]
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      rwa [hpoint q hq]
    · intro hp
      exact ⟨p, hp, hpoint p hp⟩
  let e : homeomorphPreservingSet P := ⟨Ψ.finalHomeomorph, hmarked⟩
  have he : restrictComplHomeomorphEquiv hP hloc e = Φ.finalHomeomorph := by
    apply DFunLike.ext
    intro y
    apply Subtype.ext
    rw [restrictComplHomeomorphEquiv_apply, coe_restrictComplHomeomorph_apply]
    simpa only [e, AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply] using hΨ 1 y
  rw [← he, puncturePerm_restrictComplHomeomorphEquiv]
  exact (markedSetPerm_eq_one_iff e).2 hpoint

/-- The permutation of the punctures descends to ambient isotopy classes. -/
noncomputable def punctureMappingClassPerm (hP : P.Finite)
    (hloc : HasConnectedPunctureBasis P) :
    AmbientMappingClassGroup (Pᶜ : Set X) →* Equiv.Perm P :=
  QuotientGroup.lift _ (puncturePerm hP hloc) fun _ hf ↦ by
    obtain ⟨Φ, rfl⟩ := mem_ambientIsotopicToIdSubgroup.1 hf
    exact puncturePerm_finalHomeomorph hP hloc Φ

@[simp]
theorem punctureMappingClassPerm_mk (hP : P.Finite) (hloc : HasConnectedPunctureBasis P)
    (f : (Pᶜ : Set X) ≃ₜ (Pᶜ : Set X)) :
    punctureMappingClassPerm hP hloc (QuotientGroup.mk f) = puncturePerm hP hloc f := by
  rw [punctureMappingClassPerm, QuotientGroup.lift_mk']

/-- An isotopy to a homeomorphism of the punctured complement fixing an additional subset
corresponds to an ambient isotopy fixing the marks and the image of that subset. -/
theorem exists_ambientIsotopy_restrictComplHomeomorph_iff (hP : P.Finite)
    (hloc : HasConnectedPunctureBasis P) (e : homeomorphPreservingSet P) (C : Set (Pᶜ : Set X)) :
    (∃ Φ : AmbientIsotopy (Pᶜ : Set X), Φ.finalHomeomorph = restrictComplHomeomorph P e ∧
      ∀ t, EqOn (fun y ↦ Φ.toContinuousMap (t, y)) id C) ↔
    ∃ Ψ : AmbientIsotopy X, Ψ.finalHomeomorph = e.val ∧
      ∀ t, EqOn (fun x ↦ Ψ.toContinuousMap (t, x)) id (P ∪ Subtype.val '' C) := by
  constructor
  · rintro ⟨Φ, hΦ, hΦC⟩
    obtain ⟨Ψ, ⟨hΨ, hΨP⟩, -⟩ := existsUnique_ambientIsotopy_extension hP hloc Φ
    refine ⟨Ψ, ?_, fun t x hx ↦ ?_⟩
    · refine (existsUnique_homeomorph_extension hP hloc Φ.finalHomeomorph).unique ?_ ?_
      · simpa only [AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply] using hΨ 1
      · intro y
        rw [hΦ, coe_restrictComplHomeomorph_apply]
    · rcases hx with hx | ⟨y, hy, rfl⟩
      · exact hΨP t x hx
      · exact (hΨ t y).trans (congrArg Subtype.val (hΦC t hy))
  · rintro ⟨Ψ, hΨ, hfix⟩
    have hkeep (t : unitInterval) :=
      (Ψ.isHomeomorph_apply t).injective.apply_mem_iff_of_eq_self (K := Pᶜ)
        (fun x hx ↦ hfix t (mem_union_left _ (not_notMem.mp hx))) Subset.rfl
    refine ⟨Ψ.restrict Pᶜ hkeep, ?_, fun t y hy ↦ ?_⟩
    · apply DFunLike.ext
      intro y
      apply Subtype.ext
      rw [coe_restrictComplHomeomorph_apply, ← hΨ]
      simp only [AmbientIsotopy.finalHomeomorph_apply, AmbientIsotopy.final_apply,
        AmbientIsotopy.coe_restrict_apply]
    · apply Subtype.ext
      simpa only [AmbientIsotopy.coe_restrict_apply, id_eq] using
        hfix t (mem_union_right _ (mem_image_of_mem _ hy))

/-- A marked homeomorphism lies in the relative isotopy subgroup exactly when it is joined to
the identity by an ambient isotopy fixing the marked set pointwise. -/
theorem mem_ambientIsotopicToIdRelSubgroup_iff (hP : P.Finite)
    (hloc : HasConnectedPunctureBasis P) (e : homeomorphPreservingSet P) :
    e ∈ ambientIsotopicToIdRelSubgroup P ↔
      ∃ Ψ : AmbientIsotopy X, Ψ.finalHomeomorph = e.val ∧
        ∀ (t : unitInterval) (p : X), p ∈ P → Ψ.toContinuousMap (t, p) = p := by
  rw [mem_ambientIsotopicToIdRelSubgroup, mem_ambientIsotopicToIdSubgroup]
  simpa only [EqOn, id_eq, mem_empty_iff_false, false_implies, implies_true, and_true, image_empty,
    union_empty] using
    exists_ambientIsotopy_restrictComplHomeomorph_iff hP hloc e ∅

/-- Restriction identifies isotopy classes relative to the marks with ambient isotopy classes of
homeomorphisms of the punctured complement. -/
noncomputable def restrictComplAmbientMappingClassEquiv (hP : P.Finite)
    (hloc : HasConnectedPunctureBasis P) :
    (homeomorphPreservingSet P ⧸ ambientIsotopicToIdRelSubgroup P) ≃*
      AmbientMappingClassGroup (Pᶜ : Set X) :=
  MulEquiv.ofBijective (restrictComplAmbientMappingClassHom P)
    ⟨restrictComplAmbientMappingClassHom_injective P, by
      refine QuotientGroup.mk_surjective.forall.mpr fun f ↦ ?_
      refine ⟨QuotientGroup.mk ((restrictComplHomeomorphEquiv hP hloc).symm f), ?_⟩
      rw [restrictComplAmbientMappingClassHom_mk, ← restrictComplHomeomorphEquiv_apply hP hloc,
        MulEquiv.apply_symm_apply]⟩

/-- For finite punctures with a connected puncture basis, the restriction homomorphism
is the underlying homomorphism of the ambient mapping-class equivalence. -/
theorem restrictComplAmbientMappingClassEquiv_toMonoidHom (hP : P.Finite)
    (hloc : HasConnectedPunctureBasis P) :
    (restrictComplAmbientMappingClassEquiv hP hloc).toMonoidHom =
      restrictComplAmbientMappingClassHom P :=
  MonoidHom.ext fun _ ↦ MulEquiv.ofBijective_apply _ _ _

/-- The mapping-class equivalence sends a representative to its restriction. -/
@[simp]
theorem restrictComplAmbientMappingClassEquiv_mk (hP : P.Finite)
    (hloc : HasConnectedPunctureBasis P) (e : homeomorphPreservingSet P) :
    restrictComplAmbientMappingClassEquiv hP hloc (QuotientGroup.mk e) =
      QuotientGroup.mk (restrictComplHomeomorph P e) := by
  rw [← MulEquiv.coe_toMonoidHom, restrictComplAmbientMappingClassEquiv_toMonoidHom,
    restrictComplAmbientMappingClassHom_mk]

/-- The restriction of a compact representative is in the puncture kernel exactly when the
representative fixes every marked point. -/
theorem restrictComplAmbientMappingClassEquiv_mk_mem_ker_iff (hP : P.Finite)
    (hloc : HasConnectedPunctureBasis P) (e : homeomorphPreservingSet P) :
    restrictComplAmbientMappingClassEquiv hP hloc (QuotientGroup.mk e) ∈
      (punctureMappingClassPerm hP hloc).ker ↔ ∀ x ∈ P, e.val x = x := by
  rw [MonoidHom.mem_ker, restrictComplAmbientMappingClassEquiv_mk, punctureMappingClassPerm_mk,
    puncturePerm_restrictComplHomeomorph, markedSetPerm_eq_one_iff]

/-- The puncture kernel consists exactly of the classes with a compact representative fixing
every marked point. -/
theorem mem_punctureMappingClassPerm_ker_iff_exists (hP : P.Finite)
    (hloc : HasConnectedPunctureBasis P) (g : AmbientMappingClassGroup (Pᶜ : Set X)) :
    g ∈ (punctureMappingClassPerm hP hloc).ker ↔
      ∃ e : homeomorphPreservingSet P,
        restrictComplAmbientMappingClassEquiv hP hloc (QuotientGroup.mk e) = g ∧
        ∀ x ∈ P, e.val x = x := by
  constructor
  · intro hg
    obtain ⟨a, ha⟩ := (restrictComplAmbientMappingClassEquiv hP hloc).surjective g
    obtain ⟨e, he⟩ := QuotientGroup.mk_surjective a
    have hrep := (congrArg (restrictComplAmbientMappingClassEquiv hP hloc) he).trans ha
    exact ⟨e, hrep,
      (restrictComplAmbientMappingClassEquiv_mk_mem_ker_iff hP hloc e).1 (hrep.symm ▸ hg)⟩
  · rintro ⟨e, he, hfix⟩
    rw [← he]
    exact (restrictComplAmbientMappingClassEquiv_mk_mem_ker_iff hP hloc e).2 hfix

/-- The pure mapping classes of a space with finitely many punctures have index dividing the
factorial of the number of punctures. -/
theorem index_punctureMappingClassPerm_ker_dvd (hP : P.Finite)
    (hloc : HasConnectedPunctureBasis P) :
    (punctureMappingClassPerm hP hloc).ker.index ∣ (Nat.card P).factorial :=
  have : Finite P := hP.to_subtype
  (punctureMappingClassPerm hP hloc).index_ker_dvd_factorial

/-- The pure mapping classes of a space with finitely many punctures have finite index. -/
theorem finiteIndex_punctureMappingClassPerm_ker (hP : P.Finite)
    (hloc : HasConnectedPunctureBasis P) :
    (punctureMappingClassPerm hP hloc).ker.FiniteIndex :=
  have : Finite P := hP.to_subtype
  Subgroup.finiteIndex_ker _

end TauCeti
