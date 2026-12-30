/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Smooth.Basic
public import TauCeti.RingTheory.Syntomic.Basic
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.RingHom.LocallyStandardSmooth
import TauCeti.RingTheory.Extension.Cotangent.Basic
import TauCeti.RingTheory.Extension.Cotangent.FlatLift
import TauCeti.RingTheory.Extension.Smooth
import TauCeti.RingTheory.Finiteness.Projective
import TauCeti.RingTheory.Regular.Presentation

/-!
# Algebras with finite projective conormal module

Let `S` be an `R`-algebra of finite type. This file studies the condition that the conormal module
`I/I²` of a formally smooth presentation `P → S` of finite type with kernel `I` is finite projective
over `S`. The condition does not depend on the presentation, because the conormal module of one
formally smooth presentation `Q` is a direct summand of the sum of the conormal module of another
one and `S ⊗[Q] Ω[Q⁄R]`. For the same reason, it then holds for every formally smooth presentation
`Q` such that `S ⊗[Q] Ω[Q⁄R]` is finite, for instance if `Q` is essentially of finite type. It is
local on `Spec S`, it passes from `S` to a smooth `S`-algebra, and it holds for syntomic algebras.

## Main definitions

* `TauCeti.Algebra.HasFiniteProjectiveConormal R S`: some, or equivalently every, formally smooth
  presentation of `S` of finite type over `R` has finite projective conormal module.

## Main results

* `Algebra.Extension.finite_and_projective_cotangent_of_span_eq_top`: the condition is local.
* `Algebra.Extension.finite_and_projective_cotangent_of_isSyntomic`: the condition holds for a
  syntomic algebra.
* `TauCeti.Algebra.HasFiniteProjectiveConormal.finite_and_projective_cotangent`: the condition
  does not depend on the presentation.
* `TauCeti.Algebra.HasFiniteProjectiveConormal.of_extension`: it is enough to treat one
  presentation.
* `TauCeti.Algebra.HasFiniteProjectiveConormal.of_smooth`: the condition passes to smooth algebras.

## References

* The Stacks Project, [Tag 00S0](https://stacks.math.columbia.edu/tag/00S0) (the naive cotangent
  complex) and [Tag 00SV](https://stacks.math.columbia.edu/tag/00SV) (relative global complete
  intersections).
-/

public section

open Module TensorProduct Algebra

namespace Algebra.Extension

universe w w'

attribute [local instance] SMulCommClass.of_commMonoid

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra S T]
  [Algebra R T] [IsScalarTower R S T]

/-- For formally smooth presentations `P` and `Q` of `S`, the conormal module of `Q` is a direct
summand of the sum of the conormal module of `P` and `S ⊗[Q] Ω[Q⁄R]`. -/
theorem exists_comp_eq_id_of_formallySmooth (P : Extension.{w} R S) (Q : Extension.{w'} R S)
    [FormallySmooth R P.Ring] [FormallySmooth R Q.Ring] :
    ∃ (i : Q.Cotangent →ₗ[S] P.Cotangent × Q.CotangentSpace)
      (r : P.Cotangent × Q.CotangentSpace →ₗ[S] Q.Cotangent), r ∘ₗ i = LinearMap.id := by
  let a := LinearEquiv.ofBijective _ (Cotangent.map_toInfinitesimal_bijective P)
  let b := LinearEquiv.ofBijective _ (Cotangent.map_toInfinitesimal_bijective Q)
  let c := LinearEquiv.ofBijective _ (CotangentSpace.map_toInfinitesimal_bijective Q)
  let f := P.homInfinitesimal Q
  let g := Q.homInfinitesimal P
  let h := (Hom.id Q.infinitesimal).sub (f.comp g)
  refine ⟨(a.symm.toLinearMap ∘ₗ Cotangent.map g ∘ₗ b.toLinearMap).prod Q.cotangentComplex,
    (b.symm.toLinearMap ∘ₗ Cotangent.map f ∘ₗ a.toLinearMap).coprod
      (b.symm.toLinearMap ∘ₗ h ∘ₗ c.toLinearMap), LinearMap.ext fun x ↦ b.injective ?_⟩
  have hx : c (Q.cotangentComplex x) = Q.infinitesimal.cotangentComplex (b x) :=
    CotangentSpace.map_cotangentComplex Q.toInfinitesimal x
  have hh := LinearMap.congr_fun (Cotangent.map_sub_map (.id Q.infinitesimal) (f.comp g)) (b x)
  simp only [Cotangent.map_id, Cotangent.map_comp, LinearMap.sub_apply, LinearMap.id_apply,
    LinearMap.comp_apply] at hh
  -- The composite of the comparison maps `Q → P → Q` is homotopic to the identity.
  simp [hx, h, ← hh]

/-- Finiteness of the conormal module passes from a formally smooth presentation `P` to a formally
smooth presentation `Q` for which `S ⊗[Q] Ω[Q⁄R]` is finite. -/
theorem finite_cotangent_of_formallySmooth (P : Extension.{w} R S) (Q : Extension.{w'} R S)
    [FormallySmooth R P.Ring] [FormallySmooth R Q.Ring] [Module.Finite S P.Cotangent]
    [Module.Finite S Q.CotangentSpace] : Module.Finite S Q.Cotangent :=
  have ⟨_, r, h⟩ := P.exists_comp_eq_id_of_formallySmooth Q
  .of_surjective r (LinearMap.surjective_of_comp_eq_id _ _ h)

/-- Projectivity of the conormal module passes from one formally smooth presentation to another. -/
theorem projective_cotangent_of_projective (P : Extension.{w} R S) (Q : Extension.{w'} R S)
    [FormallySmooth R P.Ring] [FormallySmooth R Q.Ring] [Projective S P.Cotangent] :
    Projective S Q.Cotangent :=
  have ⟨i, r, h⟩ := P.exists_comp_eq_id_of_formallySmooth Q
  .of_split i r h

/-- **Finite projectivity of the conormal module is local.** Let `Q` be a formally smooth
presentation of `S` such that `S ⊗[Q] Ω[Q⁄R]` is finite. If `Spec S` is covered by principal opens,
each of which has a formally smooth presentation with finite projective conormal module, then the
conormal module of `Q` is finite projective. -/
theorem finite_and_projective_cotangent_of_span_eq_top (Q : Extension.{w} R S)
    [FormallySmooth R Q.Ring] [Module.Finite S Q.CotangentSpace] (s : Set S) (hs : Ideal.span s = ⊤)
    (h : ∀ g : s, ∃ P : Extension.{w'} R (Localization.Away g.val), FormallySmooth R P.Ring ∧
      Module.Finite (Localization.Away g.val) P.Cotangent ∧
        Projective (Localization.Away g.val) P.Cotangent) :
    Module.Finite S Q.Cotangent ∧ Projective S Q.Cotangent := by
  have key (g : s) : ∃ (E : Extension.{w} R (Localization.Away g.val)) (q : Q.Hom E),
      IsBaseChange (Localization.Away g.val) (Cotangent.map q) ∧
        Module.Finite (Localization.Away g.val) E.Cotangent ∧
          Projective (Localization.Away g.val) E.Cotangent := by
    have : IsStandardSmooth S (Localization.Away g.val) := .localization_away g.val
    obtain ⟨E, q, hE, hq⟩ :=
      Q.exists_hom_isStandardSmooth_isBaseChange_cotangentMap (B := Localization.Away g.val)
    have := q.formallySmooth_ring hE.smooth.formallySmooth
    have : Module.Finite (Localization.Away g.val) E.CotangentSpace :=
      q.finite_cotangentSpace <| by
        let := q.toRingHom.toAlgebra
        have : IsStandardSmooth Q.Ring E.Ring := hE
        infer_instance
    obtain ⟨P, _, _, _⟩ := h g
    exact ⟨E, q, hq, P.finite_cotangent_of_formallySmooth E,
      P.projective_cotangent_of_projective E⟩
  choose E q hq _ _ using key
  have (g : s) : IsLocalizedModule (.powers g.val) (Cotangent.map (q g)) :=
    (isLocalizedModule_iff_isBaseChange _ (Localization.Away g.val) _).mpr (hq g)
  exact Module.finite_and_projective_of_isLocalized_span s hs
    (Rₚ := fun g ↦ Localization.Away g.val) fun g ↦ Cotangent.map (q g)

/-- Let `T` be smooth over `S`. If a formally smooth presentation of `S` has finite projective
conormal module, then so has every formally smooth presentation `Q` of `T` such that
`T ⊗[Q] Ω[Q⁄R]` is finite. -/
theorem finite_and_projective_cotangent_of_smooth [Smooth S T] (P : Extension.{w} R S)
    (Q : Extension.{w'} R T) [FormallySmooth R P.Ring]
    [FormallySmooth R Q.Ring] [Module.Finite T Q.CotangentSpace] [Module.Finite S P.Cotangent]
    [Projective S P.Cotangent] : Module.Finite T Q.Cotangent ∧ Projective T Q.Cotangent := by
  obtain ⟨s, hs, hstd⟩ := Smooth.exists_span_eq_top_isStandardSmooth S T
  refine Q.finite_and_projective_cotangent_of_span_eq_top s hs fun g ↦ ?_
  have : IsStandardSmooth S (Localization.Away g.val) := hstd g g.property
  obtain ⟨E, f, hE, hf⟩ :=
    P.exists_hom_isStandardSmooth_isBaseChange_cotangentMap (B := Localization.Away g.val)
  exact ⟨E, f.formallySmooth_ring hE.smooth.formallySmooth, .equiv hf.equiv, .of_equiv hf.equiv⟩

/-- Every formally smooth presentation `Q` of a syntomic algebra `S` such that `S ⊗[Q] Ω[Q⁄R]` is
finite has finite projective conormal module. -/
theorem finite_and_projective_cotangent_of_isSyntomic [TauCeti.Algebra.IsSyntomic R S]
    (Q : Extension.{w} R S) [FormallySmooth R Q.Ring] [Module.Finite S Q.CotangentSpace] :
    Module.Finite S Q.Cotangent ∧ Projective S Q.Cotangent := by
  -- Locally the algebra is a relative global complete intersection, and the conormal module of its
  -- presentation is free.
  obtain ⟨s, hs, hstd⟩ := TauCeti.Algebra.IsSyntomic.exists_cover (R := R) (S := S)
  refine Q.finite_and_projective_cotangent_of_span_eq_top s hs fun g ↦ ?_
  obtain ⟨n, hn⟩ := hstd g g.property
  obtain ⟨ι, σ, _, _, P, hP⟩ := hn.exists_presentation
  let b := P.basisCotangent hP hn.ringKrullDim_fiber_le
  exact ⟨P.toExtension, inferInstance, .of_basis b, .of_basis b⟩

end Algebra.Extension

namespace TauCeti.Algebra

universe u w

variable (R : Type u) (S : Type*) [CommRing R] [CommRing S] [Algebra R S]

/-- An `R`-algebra `S` **has finite projective conormal module** if it has a formally smooth
presentation of finite type whose conormal module is finite projective over `S`. Every such
presentation then has this property
(`TauCeti.Algebra.HasFiniteProjectiveConormal.finite_and_projective_cotangent`). -/
class HasFiniteProjectiveConormal : Prop where
  /-- A formally smooth presentation of finite type with finite projective conormal module. -/
  exists_extension : ∃ P : Extension.{u} R S, FormallySmooth R P.Ring ∧ FiniteType R P.Ring ∧
    Module.Finite S P.Cotangent ∧ Projective S P.Cotangent

variable {R S} in
/-- If `S` has finite projective conormal module over `R`, then every formally smooth presentation
`Q` of `S` such that `S ⊗[Q] Ω[Q⁄R]` is finite has finite projective conormal module. -/
theorem HasFiniteProjectiveConormal.finite_and_projective_cotangent
    [h : HasFiniteProjectiveConormal R S] (Q : Extension R S) [FormallySmooth R Q.Ring]
    [Module.Finite S Q.CotangentSpace] :
    Module.Finite S Q.Cotangent ∧ Projective S Q.Cotangent := by
  obtain ⟨P, _, _, _, _⟩ := h.exists_extension
  exact ⟨P.finite_cotangent_of_formallySmooth Q, P.projective_cotangent_of_projective Q⟩

variable {R S} in
/-- An algebra with finite projective conormal module is of finite type. -/
theorem HasFiniteProjectiveConormal.finiteType [h : HasFiniteProjectiveConormal R S] :
    FiniteType R S :=
  have ⟨P, _, _, _, _⟩ := h.exists_extension
  .of_surjective (IsScalarTower.toAlgHom R P.Ring S) P.algebraMap_surjective

variable {R S} in
/-- To show that an algebra `S` of finite type has finite projective conormal module over `R`, it is
enough to treat one formally smooth presentation. The presentation need not be of finite type. -/
theorem HasFiniteProjectiveConormal.of_extension (P : Extension.{w} R S) [FormallySmooth R P.Ring]
    [FiniteType R S] [Module.Finite S P.Cotangent] [Projective S P.Cotangent] :
    HasFiniteProjectiveConormal R S := by
  obtain ⟨Q, _, _⟩ := FiniteType.exists_extension_formallySmooth R S
  exact ⟨Q, ‹_›, ‹_›, P.finite_cotangent_of_formallySmooth Q,
    P.projective_cotangent_of_projective Q⟩

/-- A syntomic algebra has finite projective conormal module. -/
instance [IsSyntomic R S] : HasFiniteProjectiveConormal R S := by
  obtain ⟨P, _, _⟩ := FiniteType.exists_extension_formallySmooth R S
  exact ⟨P, ‹_›, ‹_›, P.finite_and_projective_cotangent_of_isSyntomic⟩

/-- A smooth algebra over an algebra with finite projective conormal module has finite projective
conormal module. -/
theorem HasFiniteProjectiveConormal.of_smooth [h : HasFiniteProjectiveConormal R S] (T : Type*)
    [CommRing T] [Algebra R T] [Algebra S T] [IsScalarTower R S T] [Smooth S T] :
    HasFiniteProjectiveConormal R T := by
  obtain ⟨P, _, _, _, _⟩ := h.exists_extension
  have := h.finiteType
  have : FiniteType R T := .trans (S := S) inferInstance inferInstance
  obtain ⟨Q, _, _⟩ := FiniteType.exists_extension_formallySmooth R T
  exact ⟨Q, ‹_›, ‹_›, P.finite_and_projective_cotangent_of_smooth Q⟩

end TauCeti.Algebra
