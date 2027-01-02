/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import TauCeti.RingTheory.Syntomic.Basic
import Mathlib.RingTheory.Extension.ExtendScalars
import Mathlib.RingTheory.RingHom.LocallyStandardSmooth
import TauCeti.RingTheory.Extension.Cotangent.Basic
import TauCeti.RingTheory.Extension.Cotangent.Coefficients
import TauCeti.RingTheory.Extension.Cotangent.FlatLift
import TauCeti.RingTheory.Extension.Cotangent.Smooth
import TauCeti.RingTheory.Extension.Smooth
import TauCeti.RingTheory.Finiteness.Projective
import TauCeti.RingTheory.Regular.Presentation

/-!
# Algebras with finite projective conormal module

Let `S` be an `R`-algebra. This file studies the condition that the conormal module `I/I²` of a
formally smooth presentation `P → S` with kernel `I` is finite projective over `S`. Projectivity
does not depend on the presentation, and neither does finiteness, as long as only presentations such
that `S ⊗[P] Ω[P⁄R]` is finite are compared, for instance those that are essentially of finite type.
The reason is that the conormal module of one formally smooth presentation `Q` is a direct summand
of the sum of the conormal module of another one and `S ⊗[Q] Ω[Q⁄R]`
(`Algebra.Extension.Cotangent.exists_comp_eq_id_of_formallySmooth`). The condition passes from `S`
to a smooth `S`-algebra, and it holds for syntomic and for formally smooth algebras. If `S` has a
formally smooth presentation `Q → S` such that `S ⊗[Q] Ω[Q⁄R]` is finite, for instance if `S` is
essentially of finite type over `R`, then the condition can be checked on a cover of `Spec S` by
principal opens.

## Main definitions

* `TauCeti.Algebra.HasFiniteProjectiveConormal R S`: some formally smooth presentation of `S` over
  `R` has finite projective conormal module.

## Main results

* `Algebra.Extension.finite_and_projective_cotangent_of_span_eq_top`: for a formally smooth
  presentation `Q → S` such that `S ⊗[Q] Ω[Q⁄R]` is finite, the condition can be checked on a cover
  by principal opens.
* `Algebra.Extension.finite_and_projective_cotangent_of_isSyntomic`: the condition holds for a
  syntomic algebra.
* `Algebra.Extension.rankAtStalk_cotangent_add_eq_of_locally_isStandardSyntomicOfRelativeDimension`:
  the rank of the conormal module for a locally standard syntomic algebra.
* `Algebra.Extension.projective_cotangent_of_hasFiniteProjectiveConormal`: the conormal module is
  then projective for every formally smooth presentation.
* `Algebra.Extension.finite_cotangent_of_hasFiniteProjectiveConormal`: it is finite for every
  formally smooth presentation `Q → S` such that `S ⊗[Q] Ω[Q⁄R]` is finite.
* `TauCeti.Algebra.HasFiniteProjectiveConormal.of_locally_isStandardSyntomicOfRelativeDimension`:
  the condition holds for a locally standard syntomic algebra.
* `TauCeti.Algebra.HasFiniteProjectiveConormal.of_smooth`: the condition passes to smooth algebras.
* `TauCeti.Algebra.HasFiniteProjectiveConormal.of_formallySmooth`: the condition holds for a
  formally smooth algebra.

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

/-- **Finite projectivity of the conormal module can be checked on a cover.** Let `Q` be a formally
smooth presentation of `S` such that `S ⊗[Q] Ω[Q⁄R]` is finite. If `Spec S` is covered by principal
opens, each of which has a formally smooth presentation with finite projective conormal module, then
the conormal module of `Q` is finite projective. -/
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
    exact ⟨E, q, hq, P.finite_cotangent_of_finite E,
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

section Rank

universe u

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] {n : ℕ}
  (hn : RingHom.Locally (TauCeti.IsStandardSyntomicOfRelativeDimension n) (algebraMap R S))
  (Q : Extension.{w} R S) [FormallySmooth R Q.Ring] [Module.Finite S Q.CotangentSpace]

include hn

/-- Let `S` be locally standard syntomic of relative dimension `n`. At a field-valued point of `S`,
the dimension of the fibre of the conormal module of a formally smooth presentation `Q` is `n` less
than that of the fibre of `S ⊗[Q] Ω[Q⁄R]`, if `S ⊗[Q] Ω[Q⁄R]` is a finite `S`-module. -/
theorem finrank_tensor_cotangent_add_eq_of_locally_isStandardSyntomicOfRelativeDimension
    (F : Type*) [Field F] [Algebra S F] :
    finrank F (F ⊗[S] Q.Cotangent) + n = finrank F (F ⊗[S] Q.CotangentSpace) := by
  have := TauCeti.Algebra.IsSyntomic.of_locally hn
  have := Q.finite_and_projective_cotangent_of_isSyntomic.1
  -- Choose a standard syntomic principal open `S[1/g]` that contains the point.
  obtain ⟨g, hdisj, hg⟩ :=
    TauCeti.exists_disjoint_powers_isStandardSyntomicOfRelativeDimension_of_locally hn
      (RingHom.ker (algebraMap S F)) (RingHom.ker_ne_top _)
  have hgF : IsUnit (algebraMap S F g) := isUnit_iff_ne_zero.2 fun h ↦
    Set.disjoint_left.1 hdisj h (Submonoid.mem_powers g)
  let := (IsLocalization.Away.lift (S := Localization.Away g) g hgF).toAlgebra
  have : IsScalarTower S (Localization.Away g) F :=
    .of_algebraMap_eq fun x ↦ (IsLocalization.Away.lift_eq g hgF x).symm
  have : Nontrivial (Localization.Away g) := (algebraMap (Localization.Away g) F).domain_nontrivial
  obtain ⟨ι, σ, _, _, P, hP⟩ := hg.exists_presentation
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite σ
  let b := P.basisCotangent hP hg.ringKrullDim_fiber_le
  let b' := P.cotangentSpaceBasis
  have : Module.Finite (Localization.Away g) P.toExtension.Cotangent := .of_basis b
  have : Module.Finite (Localization.Away g) P.toExtension.CotangentSpace := .of_basis b'
  have h := Q.finrank_tensor_cotangent_add_finrank_tensor_cotangentSpace F P.toExtension
  rw [finrank_eq_card_basis (b.baseChange F), finrank_eq_card_basis (b'.baseChange F),
    ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hP] at h
  lia

/-- **The rank of the conormal module.** Let `S` be locally standard syntomic over `R` of relative
dimension `n`. For a formally smooth presentation `Q → S` with kernel `I` for which the `S`-module
`S ⊗[Q] Ω[Q⁄R]` is finite, the rank of `I/I²` at each prime is `n` less than that of
`S ⊗[Q] Ω[Q⁄R]`. -/
theorem rankAtStalk_cotangent_add_eq_of_locally_isStandardSyntomicOfRelativeDimension
    (p : PrimeSpectrum S) :
    rankAtStalk Q.Cotangent p + n = rankAtStalk Q.CotangentSpace p := by
  have := TauCeti.Algebra.IsSyntomic.of_locally hn
  obtain ⟨_, _⟩ := Q.finite_and_projective_cotangent_of_isSyntomic
  rw [rankAtStalk_eq, rankAtStalk_eq]
  exact Q.finrank_tensor_cotangent_add_eq_of_locally_isStandardSyntomicOfRelativeDimension hn _

end Rank

end Algebra.Extension

namespace TauCeti.Algebra

universe v u

variable (R : Type u) (S : Type*) [CommRing R] [CommRing S] [Algebra R S]

/-- An `R`-algebra `S` **has finite projective conormal module** if it has a formally smooth
presentation `P` whose conormal module is finite projective over `S`. The conormal module is then
projective for every formally smooth presentation `P`
(`Algebra.Extension.projective_cotangent_of_hasFiniteProjectiveConormal`), and it is finite if
`S ⊗[P] Ω[P⁄R]` is finite (`Algebra.Extension.finite_cotangent_of_hasFiniteProjectiveConormal`).

The universe `v` of the ring of `P` is a parameter of the class, so that `S` need not be small
relative to the universe of `R`. If `S` is essentially of finite type over `R`, the universe of `R`
is large enough (`TauCeti.Algebra.HasFiniteProjectiveConormal.shrink_of_essFiniteType`). -/
class HasFiniteProjectiveConormal : Prop where
  /-- A formally smooth presentation with finite projective conormal module. -/
  exists_extension : ∃ P : Extension.{v} R S, FormallySmooth R P.Ring ∧
    Module.Finite S P.Cotangent ∧ Projective S P.Cotangent

end TauCeti.Algebra

namespace Algebra.Extension

universe v

open TauCeti.Algebra (HasFiniteProjectiveConormal)

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [h : HasFiniteProjectiveConormal.{v} R S] (Q : Extension R S) [FormallySmooth R Q.Ring]

/-- If `S` has finite projective conormal module over `R`, then every formally smooth presentation
of `S` has projective conormal module. -/
theorem projective_cotangent_of_hasFiniteProjectiveConormal : Projective S Q.Cotangent :=
  have ⟨P, _, _, _⟩ := h.exists_extension
  P.projective_cotangent_of_projective Q

/-- If `S` has finite projective conormal module over `R`, then every formally smooth presentation
`Q` of `S` such that `S ⊗[Q] Ω[Q⁄R]` is finite has finite conormal module. -/
theorem finite_cotangent_of_hasFiniteProjectiveConormal [Module.Finite S Q.CotangentSpace] :
    Module.Finite S Q.Cotangent :=
  have ⟨P, _, _, _⟩ := h.exists_extension
  P.finite_cotangent_of_finite Q

end Algebra.Extension

namespace TauCeti.Algebra

universe v u

variable (R : Type u) (S : Type*) [CommRing R] [CommRing S] [Algebra R S]

/-- If `S` is essentially of finite type over `R` and has finite projective conormal module, then
the presentation can be chosen in the universe of `R`. -/
theorem HasFiniteProjectiveConormal.shrink_of_essFiniteType [HasFiniteProjectiveConormal.{v} R S]
    [EssFiniteType R S] : HasFiniteProjectiveConormal.{u} R S := by
  obtain ⟨Q, _, _⟩ := EssFiniteType.exists_extension_formallySmooth R S
  exact ⟨Q, ‹_›, Q.finite_cotangent_of_hasFiniteProjectiveConormal.{v},
    Q.projective_cotangent_of_hasFiniteProjectiveConormal.{v}⟩

/-- A syntomic algebra has finite projective conormal module. -/
instance [IsSyntomic R S] : HasFiniteProjectiveConormal.{u} R S := by
  obtain ⟨P, _, _⟩ := FiniteType.exists_extension_formallySmooth R S
  exact ⟨P, ‹_›, P.finite_and_projective_cotangent_of_isSyntomic⟩

/-- An algebra that is locally standard syntomic of one relative dimension `n` has finite projective
conormal module. -/
theorem HasFiniteProjectiveConormal.of_locally_isStandardSyntomicOfRelativeDimension {R S : Type u}
    [CommRing R] [CommRing S] [Algebra R S] {n : ℕ}
    (h : RingHom.Locally (TauCeti.IsStandardSyntomicOfRelativeDimension n) (algebraMap R S)) :
    HasFiniteProjectiveConormal.{u} R S :=
  have := IsSyntomic.of_locally h
  inferInstance

/-- A formally smooth algebra has finite projective conormal module: its presentation by itself has
kernel zero. This is not an instance, because for a syntomic algebra the presentation can be chosen
in the universe of `R`. -/
theorem HasFiniteProjectiveConormal.of_formallySmooth (S : Type v) [CommRing S] [Algebra R S]
    [FormallySmooth R S] : HasFiniteProjectiveConormal.{v} R S := by
  let P : Extension.{v} R S := .self R S
  -- By definition, `P.Ring` is `S` and its map to `S` is the identity.
  have hP : Function.Injective (algebraMap P.Ring S) := Function.injective_id
  have : Subsingleton P.ker := Submodule.subsingleton_iff_eq_bot.mpr <|
    (RingHom.injective_iff_ker_eq_bot _).mp hP
  have : Subsingleton P.Cotangent := Extension.Cotangent.mk_surjective.subsingleton
  exact ⟨P, ‹FormallySmooth R S›, inferInstance, inferInstance⟩

/-- A smooth algebra over an algebra with finite projective conormal module has finite projective
conormal module. -/
theorem HasFiniteProjectiveConormal.of_smooth [h : HasFiniteProjectiveConormal.{v} R S] (T : Type*)
    [CommRing T] [Algebra R T] [Algebra S T] [IsScalarTower R S T] [Smooth S T] :
    HasFiniteProjectiveConormal.{v} R T := by
  obtain ⟨P, _, _, _⟩ := h.exists_extension
  obtain ⟨Q, f, hf⟩ := P.exists_hom_smooth (T := T)
  let := f.toRingHom.toAlgebra
  have : Smooth P.Ring Q.Ring := hf
  let := ((algebraMap S T).comp (algebraMap P.Ring S)).toAlgebra
  have : IsScalarTower P.Ring S T := .of_algebraMap_eq' rfl
  have : IsScalarTower P.Ring Q.Ring T :=
    .of_algebraMap_eq fun r ↦ (f.algebraMap_toRingHom r).symm
  -- Regard `P` and `Q` as presentations over the ring of `P`. There `P` is formally smooth and the
  -- differentials of `Q` are finite. By definition, `Q'` has the same conormal module as `Q`.
  let Q' : Extension P.Ring T := { Q with algebra₁ := ‹_›, isScalarTower := ‹_› }
  have : FormallySmooth P.Ring P.extendScalars.Ring :=
    inferInstanceAs (FormallySmooth P.Ring P.Ring)
  have : Smooth P.Ring Q'.Ring := hf
  have : Module.Finite S P.extendScalars.Cotangent := .equiv P.cotangentExtendScalarsEquiv.symm
  have : Projective S P.extendScalars.Cotangent := .of_equiv P.cotangentExtendScalarsEquiv.symm
  exact ⟨Q, f.formallySmooth_ring hf.formallySmooth,
    P.extendScalars.finite_and_projective_cotangent_of_smooth Q'⟩

end TauCeti.Algebra
