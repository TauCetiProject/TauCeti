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
`PrimeSpectrum.isColimitMapCoconeLocallyConstantFunctor`,
`PrimeSpectrum.locallyConstantFunctor_isColimit_exists_rep`,
`PrimeSpectrum.locallyConstantFunctor_isColimit_exists_of_rep_eq`).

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

/-- Not a simp lemma: rewriting `obj` inside the implicit type arguments of
`(locallyConstantFunctor α).map f g` would take that term out of the simp-normal form used by
`locallyConstantFunctor_map_apply`. -/
theorem locallyConstantFunctor_obj (α : Type v) (R : CommRingCat.{u}) :
    (locallyConstantFunctor.{u, v} α).obj R = LocallyConstant (PrimeSpectrum R) α :=
  rfl

@[simp]
theorem locallyConstantFunctor_map_apply {α : Type v} {R S : CommRingCat.{u}} (f : R ⟶ S)
    (g : LocallyConstant (PrimeSpectrum R) α) :
    (locallyConstantFunctor.{u, v} α).map f g =
      g.comap ⟨comap f.hom, continuous_comap f.hom⟩ :=
  rfl

/-- Pointwise form of `locallyConstantFunctor_map_apply`. Not a simp lemma: simp already
reaches the right-hand side through `locallyConstantFunctor_map_apply`. -/
theorem locallyConstantFunctor_map_apply_apply {α : Type v} {R S : CommRingCat.{u}} (f : R ⟶ S)
    (g : LocallyConstant (PrimeSpectrum R) α) (p : PrimeSpectrum S) :
    DFunLike.coe (F := LocallyConstant (PrimeSpectrum S) α)
      ((locallyConstantFunctor.{u, v} α).map f g) p = g (comap f.hom p) :=
  rfl

section FilteredColimit

variable {J : Type w} [Category.{w'} J] [IsFiltered J]

/-- If two locally constant functions on `Spec (L.obj j)` agree after pulling back to the filtered
colimit `Spec c.pt`, they already agree at some later stage `i`. -/
theorem locallyConstantFunctor_isColimit_exists_of_rep_eq {α : Type v} {L : J ⥤ CommRingCat.{u}}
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
    have heq : f (comap (c.ι.app j).hom p) = g (comap (c.ι.app j).hom p) := by
      simpa only [locallyConstantFunctor_map_apply_apply] using
        congrArg (fun h : LocallyConstant (PrimeSpectrum c.pt) α ↦ h p) hfg
    simp [d, heq] at hp
  obtain ⟨i, u, hu⟩ := Concrete.isColimit_exists_of_rep_eq_fin L hc
    (x := fun _ : Unit ↦ e) (y := fun _ ↦ 0) fun _ ↦ by simpa using he0
  have hu0 : (L.map u).hom e = 0 := by simpa using hu ()
  refine ⟨i, u, LocallyConstant.ext fun p ↦ by_contra fun hne ↦ ?_⟩
  rw [locallyConstantFunctor_map_apply_apply, locallyConstantFunctor_map_apply_apply] at hne
  have hnot : comap (L.map u).hom p ∈ basicOpen e :=
    (mem_basicOpen_fiberIdempotent d.isLocallyConstant).2 (by simpa [d] using hne)
  exact (mem_basicOpen e _).1 hnot
    (by rw [comap_asIdeal, Ideal.mem_comap, hu0]; exact p.asIdeal.zero_mem)

/-- Every locally constant function on the spectrum of a filtered colimit `c.pt` of commutative
rings is the pullback of a locally constant function at some finite stage `j`. -/
theorem locallyConstantFunctor_isColimit_exists_rep {α : Type v} {L : J ⥤ CommRingCat.{u}}
    [PreservesColimit L (forget CommRingCat.{u})] {c : Cocone L} (hc : IsColimit c)
    (y : LocallyConstant (PrimeSpectrum c.pt) α) :
    ∃ (j : J) (x : LocallyConstant (PrimeSpectrum (L.obj j)) α),
      (locallyConstantFunctor.{u, v} α).map (c.ι.app j) x = y := by
  classical
  let S : Finset α := y.isLocallyConstant.range_finite.toFinset
  let e := fiberIdempotent y.isLocallyConstant
  obtain ⟨j₁, f, hf⟩ := Concrete.isColimit_exists_rep_fin L hc fun a : S ↦ e a.val
  obtain ⟨j₂, u₁, hu₁⟩ := Concrete.isColimit_exists_of_rep_eq_fin L hc
    (ι := {p : S × S // p.1 ≠ p.2})
    (x := fun p ↦ f p.val.1 * f p.val.2) (y := fun _ ↦ 0) fun p ↦ by
      rw [map_mul, map_zero, hf p.val.1, hf p.val.2]
      exact fiberIdempotent_mul_fiberIdempotent_of_ne y.isLocallyConstant
        (Subtype.coe_ne_coe.2 p.property)
  have hsum_one : (c.ι.app j₂).hom (∑ a : S, (L.map u₁).hom (f a)) = (c.ι.app j₂).hom 1 := by
    have hsum (a : S) : (c.ι.app j₂).hom ((L.map u₁).hom (f a)) = e a.val := by
      rw [← ConcreteCategory.comp_apply, c.w u₁, hf a]
    rw [map_sum, map_one, Finset.sum_congr rfl fun a _ ↦ hsum a]
    exact (completeOrthogonalIdempotents_fiberIdempotent y.isLocallyConstant
      fun a ha ↦ y.isLocallyConstant.range_finite.mem_toFinset.2 ha).complete
  obtain ⟨k, u₂, hu₂⟩ := Concrete.isColimit_exists_of_rep_eq_fin L hc
    (x := fun _ : Unit ↦ ∑ a : S, (L.map u₁).hom (f a)) (y := fun _ ↦ 1) fun _ ↦ hsum_one
  let g (a : S) : L.obj k := (L.map (u₁ ≫ u₂)).hom (f a)
  have hg_sum : ∑ a : S, g a = 1 := by simpa [g, Functor.map_comp] using hu₂ ()
  have hg_orth : ∀ {a b : S}, a ≠ b → g a * g b = 0 := fun hab ↦ by
    simpa [g, Functor.map_comp, map_mul] using congrArg (L.map u₂).hom (hu₁ ⟨(_, _), hab⟩)
  have hg_coi : CompleteOrthogonalIdempotents g :=
    CompleteOrthogonalIdempotents.iff_ortho_complete.2 ⟨fun _ _ hab ↦ hg_orth hab, hg_sum⟩
  refine ⟨k, (ofCompleteOrthogonalIdempotents hg_coi).map Subtype.val,
    LocallyConstant.ext fun q ↦ ?_⟩
  let a : S := ⟨y q, y.isLocallyConstant.range_finite.mem_toFinset.2 ⟨q, rfl⟩⟩
  have hgk : (c.ι.app k).hom (g a) = e a.val := by
    rw [← ConcreteCategory.comp_apply, c.w, hf a]
  rw [locallyConstantFunctor_map_apply_apply, LocallyConstant.map_apply, Function.comp_apply]
  exact congrArg Subtype.val ((ofCompleteOrthogonalIdempotents_apply_eq_iff hg_coi _ a).2 <| by
    simp only [mem_basicOpen, comap_asIdeal, Ideal.mem_comap, hgk, e]
    exact (mem_basicOpen _ _).1 ((mem_basicOpen_fiberIdempotent y.isLocallyConstant).2 rfl))

/-- `PrimeSpectrum.locallyConstantFunctor α` sends filtered colimit cocones of commutative rings
to colimit cocones in `Type (max u v)`. -/
def isColimitMapCoconeLocallyConstantFunctor {α : Type v} {L : J ⥤ CommRingCat.{u}}
    [PreservesColimit L (forget CommRingCat.{u})] {c : Cocone L} (hc : IsColimit c) :
    IsColimit ((locallyConstantFunctor.{u, v} α).mapCocone c) :=
  Types.FilteredColimit.isColimitOf' _ ((locallyConstantFunctor.{u, v} α).mapCocone c)
    (fun y ↦ let ⟨j, x, hx⟩ := locallyConstantFunctor_isColimit_exists_rep hc y; ⟨j, x, hx.symm⟩)
    (fun _ f g hfg ↦ locallyConstantFunctor_isColimit_exists_of_rep_eq hc f g hfg)

instance preservesColimitsOfShape_locallyConstantFunctor (α : Type v)
    [PreservesColimitsOfShape J (forget CommRingCat.{u})] :
    PreservesColimitsOfShape J (locallyConstantFunctor.{u, v} α) where
  preservesColimit := ⟨fun hc ↦ ⟨isColimitMapCoconeLocallyConstantFunctor hc⟩⟩

end FilteredColimit

instance preservesFilteredColimitsOfSize_locallyConstantFunctor (α : Type v) :
    PreservesFilteredColimitsOfSize.{u, u} (locallyConstantFunctor.{u, v} α) where
  preserves_filtered_colimits _ _ _ := inferInstance

end PrimeSpectrum
