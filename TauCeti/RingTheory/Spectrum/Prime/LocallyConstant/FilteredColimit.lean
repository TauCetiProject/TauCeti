/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Filtered
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.CategoryTheory.Limits.Types.Filtered
import TauCeti.CategoryTheory.Limits.ConcreteCategory.Basic
import TauCeti.RingTheory.Spectrum.Prime.LocallyConstant.Basic

/-!
# Locally constant functions on `PrimeSpectrum` preserve filtered colimits

For any type `α : Type v`, `PrimeSpectrum.locallyConstantFunctor.{u, v} α` sends a commutative ring
`R : CommRingCat.{u}` to `LocallyConstant (PrimeSpectrum R) α` and a ring homomorphism `f : R ⟶ S`
to pullback along `PrimeSpectrum.comap f.hom`. This file proves it preserves filtered colimits
(`PrimeSpectrum.preservesFilteredColimitsOfSize_locallyConstantFunctor`,
`PrimeSpectrum.isColimit_mapCocone_locallyConstantFunctor`, `PrimeSpectrum.exists_comap_eq`,
`PrimeSpectrum.exists_comap_eq_of_comap_eq`).

## Attribution

Adapted from `New.Variety.isFilteredColimit_locConstSpec` in
`grh/src/Lib/Cohomology/Etale/FilteredLimits.lean` of grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC), generalized to arbitrary target types `α : Type v` and
categorical `CategoryTheory.Limits.PreservesFilteredColimitsOfSize` (Stacks Project Tag 09YQ;
P. Scholze, *Berkovich Motives*, arXiv:2412.03382, Lemma 4.7).
-/

public section
noncomputable section

universe u v w w'
open CategoryTheory Limits

namespace PrimeSpectrum

/-- The functor sending a commutative ring `R` to `LocallyConstant (PrimeSpectrum R) α`, acting on
morphisms by pullback along `PrimeSpectrum.comap`. -/
@[expose] def locallyConstantFunctor (α : Type v) : CommRingCat.{u} ⥤ Type (max u v) where
  obj R := LocallyConstant (PrimeSpectrum R) α
  map f := TypeCat.ofHom (LocallyConstant.comap ⟨comap f.hom, continuous_comap f.hom⟩)
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

@[simp]
theorem locallyConstantFunctor_obj (α : Type v) (R : CommRingCat.{u}) :
    (locallyConstantFunctor.{u, v} α).obj R = LocallyConstant (PrimeSpectrum R) α :=
  rfl

@[simp]
theorem locallyConstantFunctor_map_apply {α : Type v} {R S : CommRingCat.{u}} (f : R ⟶ S)
    (g : LocallyConstant (PrimeSpectrum R) α) :
    (locallyConstantFunctor.{u, v} α).map f g =
      g.comap ⟨comap f.hom, continuous_comap f.hom⟩ :=
  rfl

section FilteredColimit

variable {J : Type w} [Category.{w'} J] [IsFiltered J]

/-- If two locally constant functions on `Spec (L.obj j)` agree after pulling back to the filtered
colimit `Spec c.pt`, they already agree at some later stage `i`. -/
theorem exists_comap_eq_of_comap_eq {α : Type v} {L : J ⥤ CommRingCat.{u}}
    [PreservesColimit L (forget CommRingCat.{u})] {c : Cocone L} (hc : IsColimit c) {j : J}
    (f g : LocallyConstant (PrimeSpectrum (L.obj j)) α)
    (hfg : (locallyConstantFunctor.{u, v} α).map (c.ι.app j) f =
      (locallyConstantFunctor.{u, v} α).map (c.ι.app j) g) :
    ∃ (i : J) (u : j ⟶ i),
      (locallyConstantFunctor.{u, v} α).map (L.map u) f =
        (locallyConstantFunctor.{u, v} α).map (L.map u) g := by
  classical
  let d : LocallyConstant (PrimeSpectrum (L.obj j)) Bool :=
    ⟨fun p ↦ decide (f p ≠ g p),
      f.isLocallyConstant.comp₂ g.isLocallyConstant fun a b ↦ decide (a ≠ b)⟩
  let e : L.obj j := fiberIdempotent d.isLocallyConstant true
  have he0 : (c.ι.app j).hom e = 0 := by
    rw [map_fiberIdempotent_comap, fiberIdempotent_eq_zero_iff]
    rintro ⟨p, hp⟩
    have heq : f (comap (c.ι.app j).hom p) = g (comap (c.ι.app j).hom p) :=
      congrArg (fun h : LocallyConstant (PrimeSpectrum c.pt) α ↦ h p) hfg
    simp [d, heq] at hp
  have hcol := isColimitOfPreserves (forget CommRingCat.{u}) hc
  obtain ⟨i, u, hu⟩ := (Types.FilteredColimit.isColimit_eq_iff' hcol e 0).1 (by simpa using he0)
  have hu0 : (L.map u).hom e = 0 := by simpa using hu
  refine ⟨i, u, LocallyConstant.ext fun p ↦ by_contra fun hne ↦ ?_⟩
  have hnot : e ∉ (comap (L.map u).hom p).asIdeal :=
    (mem_basicOpen_fiberIdempotent d.isLocallyConstant).2 (decide_eq_true hne)
  exact hnot (by rw [comap_asIdeal, Ideal.mem_comap, hu0]; exact p.asIdeal.zero_mem)

/-- Every locally constant function on the spectrum of a filtered colimit `c.pt` of commutative
rings is the pullback of a locally constant function at some finite stage `j`. -/
theorem exists_comap_eq {α : Type v} {L : J ⥤ CommRingCat.{u}}
    [PreservesColimit L (forget CommRingCat.{u})] {c : Cocone L} (hc : IsColimit c)
    (y : LocallyConstant (PrimeSpectrum c.pt) α) :
    ∃ (j : J) (x : LocallyConstant (PrimeSpectrum (L.obj j)) α),
      (locallyConstantFunctor.{u, v} α).map (c.ι.app j) x = y := by
  classical
  let S : Finset α := y.isLocallyConstant.range_finite.toFinset
  let e := fiberIdempotent y.isLocallyConstant
  obtain ⟨j₁, f, hf⟩ := Concrete.isColimit_exists_rep_fin L hc fun a : S ↦ e a.val
  have hkill {j : J} {x : L.obj j} (hx : (c.ι.app j).hom x = 0) :
      ∃ (i : J) (u : j ⟶ i), (L.map u).hom x = 0 := by
    simpa using (Types.FilteredColimit.isColimit_eq_iff'
      (isColimitOfPreserves (forget CommRingCat.{u}) hc) x 0).1 (by simpa using hx)
  have hkill_fin (s : Finset (S × S)) (hs : ∀ p ∈ s, (c.ι.app j₁).hom (f p.1 * f p.2) = 0) :
      ∃ (i : J) (u : j₁ ⟶ i), ∀ p ∈ s, (L.map u).hom (f p.1 * f p.2) = 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨j₁, 𝟙 j₁, by simp⟩
    | @insert p s _ ih =>
      obtain ⟨i₁, u₁, hu₁⟩ := ih fun q hq ↦ hs q (Finset.mem_insert_of_mem hq)
      obtain ⟨i₂, u₂, hu₂⟩ := hkill (x := (L.map u₁).hom (f p.1 * f p.2)) <|
        (ConcreteCategory.congr_hom (c.w u₁) _).trans (hs p (Finset.mem_insert_self p s))
      refine ⟨i₂, u₁ ≫ u₂, fun q hq ↦ (Finset.mem_insert.1 hq).elim (fun h ↦ ?_) fun h ↦ ?_⟩
      · simpa [h, Functor.map_comp] using hu₂
      · simp [Functor.map_comp, hu₁ q h]
  obtain ⟨j₂, u₁, hu₁⟩ := hkill_fin ((S.attach ×ˢ S.attach).filter fun p ↦ p.1 ≠ p.2) fun p hp ↦
    (map_mul ..).trans <| hf p.1 ▸ hf p.2 ▸ fiberIdempotent_mul_fiberIdempotent_of_ne
      y.isLocallyConstant (Subtype.coe_ne_coe.2 (Finset.mem_filter.1 hp).2)
  obtain ⟨k, u₂, hu₂⟩ := hkill (x := ∑ a ∈ S.attach, (L.map u₁).hom (f a) - 1) (by
    have hsum (a : S) : (c.ι.app j₂).hom ((L.map u₁).hom (f a)) = e a.val :=
      (ConcreteCategory.congr_hom (c.w u₁) (f a)).trans (hf a)
    rw [map_sub, map_sum, map_one, Finset.sum_congr rfl fun a _ ↦ hsum a, Finset.attach_eq_univ,
      (completeOrthogonalIdempotents_fiberIdempotent y.isLocallyConstant
        fun a ha ↦ y.isLocallyConstant.range_finite.mem_toFinset.2 ha).complete, sub_self])
  let g (a : S) : L.obj k := (L.map (u₁ ≫ u₂)).hom (f a)
  have hg_sum : ∑ a ∈ S.attach, g a = 1 := by simpa [g, Functor.map_comp, sub_eq_zero] using hu₂
  have hg_orth (a b : S) (hab : a ≠ b) : g a * g b = 0 := by
    simpa [g, Functor.map_comp, map_mul] using congrArg (L.map u₂).hom (hu₁ (a, b) (by simp [hab]))
  choose φ hφ using fun p : PrimeSpectrum (L.obj k) ↦ (by_contra fun hall ↦
    p.isPrime.one_notMem (hg_sum ▸ p.asIdeal.sum_mem fun a _ ↦
      not_not.1 (not_exists.1 hall a)) : ∃ a : S, g a ∉ p.asIdeal)
  have huniq p a (ha : g a ∉ p.asIdeal) : φ p = a := by_contra fun hne ↦
    (p.isPrime.mem_or_mem (hg_orth (φ p) a hne ▸ p.asIdeal.zero_mem)).elim (hφ p) ha
  have hloc : IsLocallyConstant (fun p ↦ (φ p).val) :=
    IsLocallyConstant.iff_isOpen_fiber.2 fun a ↦ if ha : a ∈ S then by
      convert (basicOpen (g ⟨a, ha⟩)).isOpen using 1; ext p
      exact ⟨fun h ↦ (Subtype.ext h : φ p = ⟨a, ha⟩) ▸ hφ p,
        fun h ↦ congrArg Subtype.val (huniq p ⟨a, ha⟩ h)⟩
    else by
      convert isOpen_empty
      exact Set.eq_empty_of_forall_notMem fun p (hp : (φ p).val = a) ↦ ha (hp ▸ (φ p).property)
  refine ⟨k, ⟨fun p ↦ (φ p).val, hloc⟩, LocallyConstant.ext fun q ↦ ?_⟩
  let a : S := ⟨y q, y.isLocallyConstant.range_finite.mem_toFinset.2 ⟨q, rfl⟩⟩
  have hgk : (c.ι.app k).hom (g a) = e a.val := (ConcreteCategory.congr_hom (c.w _) _).trans (hf a)
  exact congrArg Subtype.val (huniq (comap (c.ι.app k).hom q) a <| by
    rw [comap_asIdeal, Ideal.mem_comap, hgk]; exact (mem_basicOpen_fiberIdempotent _).2 rfl)

/-- `PrimeSpectrum.locallyConstantFunctor α` sends filtered colimit cocones of commutative rings
to colimit cocones in `Type (max u v)`. -/
def isColimit_mapCocone_locallyConstantFunctor {α : Type v} {L : J ⥤ CommRingCat.{u}}
    [PreservesColimit L (forget CommRingCat.{u})] {c : Cocone L} (hc : IsColimit c) :
    IsColimit ((locallyConstantFunctor.{u, v} α).mapCocone c) :=
  Types.FilteredColimit.isColimitOf' _ ((locallyConstantFunctor.{u, v} α).mapCocone c)
    (fun y ↦ let ⟨j, x, hx⟩ := exists_comap_eq hc y; ⟨j, x, hx.symm⟩)
    (fun _ f g hfg ↦ exists_comap_eq_of_comap_eq hc f g hfg)

instance preservesColimitsOfShape_locallyConstantFunctor (α : Type v)
    [PreservesColimitsOfShape J (forget CommRingCat.{u})] :
    PreservesColimitsOfShape J (locallyConstantFunctor.{u, v} α) where
  preservesColimit := ⟨fun hc ↦ ⟨isColimit_mapCocone_locallyConstantFunctor hc⟩⟩

end FilteredColimit

instance preservesFilteredColimitsOfSize_locallyConstantFunctor (α : Type v) :
    PreservesFilteredColimitsOfSize.{u, u} (locallyConstantFunctor.{u, v} α) where
  preserves_filtered_colimits _ _ _ := inferInstance

end PrimeSpectrum
