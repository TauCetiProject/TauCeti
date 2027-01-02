/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Projectivization.Basic
public import TauCeti.RepresentationTheory.Irreducible
public import TauCeti.RepresentationTheory.Smooth.Basic
import TauCeti.Algebra.Module.LinearMap.UnitSMul

/-!
# Ranges of intertwining maps

The range of an intertwiner from a smooth representation consists of smooth vectors.
Every nonzero intertwiner from an irreducible representation identifies it with its range.
`Projectivization.intertwiningRange` sends lines of intertwiners onto all such copies in a
fixed target. If the source has only scalar endomorphisms, two nonzero intertwiners with
the same range differ by a scalar, so this parametrization is bijective.
-/

public noncomputable section

open Representation

section Smooth

variable {k G V W : Type*} [Semiring k] [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
  [AddCommMonoid V] [Module k V] [AddCommMonoid W] [Module k W]
  {ρ : Representation k G V} {σ : Representation k G W} [ρ.IsSmooth] (f : ρ.IntertwiningMap σ)

/-- The image of a smooth representation lies in the smooth vectors of the target. -/
theorem Representation.IntertwiningMap.range_le_smoothVectors : f.range ≤ σ.smoothVectors := by
  intro w hw
  obtain ⟨v, rfl⟩ := (IntertwiningMap.mem_range ρ σ f w).mp hw
  exact f.apply_mem_smoothVectors (IsSmooth.mem_smoothVectors v)

/-- The representation on the range of an intertwiner with smooth source is smooth. -/
instance : f.range.toRepresentation.IsSmooth :=
  le_smoothVectors_iff.mp f.range_le_smoothVectors

end Smooth

variable {k G V W : Type*} [Monoid G]

open Representation.IntertwiningMap

/-- The inverse of the equivalence onto the range recovers the original vector. -/
@[simp]
theorem Representation.IntertwiningMap.equivOfRange_symm_apply [Semiring k]
    [AddCommMonoid V] [Module k V] [AddCommMonoid W] [Module k W]
    {ρ : Representation k G V} {σ : Representation k G W} (f : ρ.IntertwiningMap σ)
    (hf : Function.Injective f) {P : Subrepresentation σ}
    (hP : LinearMap.range f.toLinearMap = P.toSubmodule) (v : V) :
    (f.equivOfRange hf hP).symm ⟨f v, hP.le (LinearMap.mem_range_self _ v)⟩ = v :=
  (congrArg _ (Subtype.ext (f.equivOfRange_apply_coe hf hP v).symm)).trans
    ((f.equivOfRange hf hP).symm_apply_apply v)

/-- An equivalence onto a subrepresentation followed by the inclusion has that range. -/
@[simp]
theorem Representation.Equiv.range_subtype_comp [Semiring k] [AddCommMonoid V] [Module k V]
    [AddCommMonoid W] [Module k W] {ρ : Representation k G V} {σ : Representation k G W}
    {P : Subrepresentation σ} (e : ρ.Equiv P.toRepresentation) :
    (P.subtype.comp e.toIntertwiningMap).range = P := by
  apply Subrepresentation.toSubmodule_injective
  rw [range_toSubmodule, comp_toLinearMap,
    LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr e.surjective),
    Subrepresentation.toLinearMap_subtype, Submodule.range_subtype]

/-- Rescaling an intertwiner can only shrink its range. -/
theorem Representation.IntertwiningMap.range_smul_le [CommSemiring k] [AddCommMonoid V]
    [Module k V] [AddCommMonoid W] [Module k W]
    {ρ : Representation k G V} {σ : Representation k G W} (f : ρ.IntertwiningMap σ)
    (c : k) : (c • f).range ≤ f.range := by
  rw [← Subrepresentation.toSubmodule_le_toSubmodule, range_toSubmodule, range_toSubmodule,
    toLinearMap_smul]
  exact LinearMap.range_smul_le_range _ _

/-- Rescaling by a unit preserves the range of an intertwiner. -/
@[simp]
theorem Representation.IntertwiningMap.range_smul_of_isUnit [CommSemiring k] [AddCommMonoid V]
    [Module k V] [AddCommMonoid W] [Module k W]
    {ρ : Representation k G V} {σ : Representation k G W} (f : ρ.IntertwiningMap σ)
    {c : k} (hc : IsUnit c) : (c • f).range = f.range := by
  apply Subrepresentation.toSubmodule_injective
  rw [range_toSubmodule, range_toSubmodule, toLinearMap_smul, LinearMap.range_smul_of_isUnit _ hc]

/-- If the source has only scalar endomorphisms, every intertwiner landing in the range
of an injective intertwiner is a scalar multiple of it. -/
theorem Representation.IntertwiningMap.range_le_range_iff [CommSemiring k] [AddCommMonoid V]
    [Module k V] [AddCommMonoid W] [Module k W] {ρ : Representation k G V}
    {σ : Representation k G W} (f : ρ.IntertwiningMap σ)
    (hscalar : Function.Surjective (algebraMap k (ρ.IntertwiningMap ρ)))
    {g : ρ.IntertwiningMap σ} (hg : Function.Injective g) :
    f.range ≤ g.range ↔ ∃ c : k, c • g = f := by
  constructor
  · intro h
    let F := f.codRestrict g.range fun v ↦ h ⟨v, rfl⟩
    let e := g.equivOfRange hg (P := g.range) g.range_toSubmodule.symm
    obtain ⟨c, hc⟩ := hscalar (e.symm.toIntertwiningMap.comp F)
    have hv (v : V) : c • v = e.symm (F v) := by
      simpa using DFunLike.congr_fun hc v
    refine ⟨c, DFunLike.ext _ _ fun v ↦ ?_⟩
    rw [smul_apply, ← map_smul, hv]
    simpa only [e, F, equivOfRange_apply_coe, codRestrict_apply_coe] using
      congrArg Subtype.val (e.apply_symm_apply (F v))
  · rintro ⟨c, rfl⟩
    exact g.range_smul_le c

variable [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {ρ : Representation k G V} {σ : Representation k G W} [hρ : ρ.IsIrreducible]

/-- When the irreducible source has only scalar endomorphisms, equality of nonzero
ranges is equivalent to proportionality. -/
theorem Representation.IntertwiningMap.range_eq_range_iff (f : ρ.IntertwiningMap σ)
    (hscalar : Function.Surjective (algebraMap k (ρ.IntertwiningMap ρ)))
    {g : ρ.IntertwiningMap σ} (hf : f ≠ 0) :
    f.range = g.range ↔ ∃ c : k, c • g = f := by
  constructor
  · intro h
    have hg : g ≠ 0 := by rwa [ne_eq, eq_zero_iff_range_eq_bot, ← h, ← eq_zero_iff_range_eq_bot]
    exact (f.range_le_range_iff hscalar
      ((IsIrreducible.injective_or_eq_zero g).resolve_right hg)).mp h.le
  · rintro ⟨c, rfl⟩
    exact IntertwiningMap.range_smul_of_isUnit _ (isUnit_iff_ne_zero.mpr
      (fun hc ↦ hf (by rw [hc, zero_smul])))

namespace Projectivization

/-- The copy of an irreducible representation cut out by a line of intertwiners. -/
def intertwiningRange (L : Projectivization k (ρ.IntertwiningMap σ)) :
    {P : Subrepresentation σ // Nonempty (ρ.Equiv P.toRepresentation)} :=
  Projectivization.lift (fun f ↦ ⟨f.val.range, ⟨f.val.equivOfRange
    ((IsIrreducible.injective_or_eq_zero _).resolve_right f.property)
    f.val.range_toSubmodule.symm⟩⟩) (by
      intro f g c h
      have hc : c ≠ 0 := fun hc ↦ f.property (by rw [h, hc, zero_smul])
      exact Subtype.ext (by
        dsimp only
        rw [h, IntertwiningMap.range_smul_of_isUnit _ (isUnit_iff_ne_zero.mpr hc)])) L

/-- The line through a nonzero intertwiner gives its range. -/
@[simp]
theorem intertwiningRange_mk (f : ρ.IntertwiningMap σ) (hf : f ≠ 0) :
    (mk k f hf).intertwiningRange.val = f.range := (rfl)

/-- Every embedded copy is the range of a line of intertwiners. -/
theorem intertwiningRange_surjective :
    Function.Surjective (intertwiningRange (ρ := ρ) (σ := σ)) := by
  rintro ⟨P, ⟨e⟩⟩
  have hf : P.subtype.comp e.toIntertwiningMap ≠ 0 := by
    rw [ne_eq, IntertwiningMap.eq_zero_iff_range_eq_bot, Representation.Equiv.range_subtype_comp]
    have := hρ.nontrivial
    have hP := e.toLinearEquiv.toEquiv.symm.nontrivial
    exact fun h ↦ (Submodule.nontrivial_iff_ne_bot.mp hP)
      (by rw [h, Subrepresentation.toSubmodule_bot])
  exact ⟨mk k _ hf, Subtype.ext e.range_subtype_comp⟩

/-- Under the scalar endomorphism condition the range determines the line. -/
theorem intertwiningRange_injective
    (hscalar : Function.Surjective (algebraMap k (ρ.IntertwiningMap ρ))) :
    Function.Injective (intertwiningRange (ρ := ρ) (σ := σ)) := by
  intro L L'
  induction L with | h f hf =>
  induction L' with | h g hg =>
  rw [Subtype.ext_iff, intertwiningRange_mk, intertwiningRange_mk,
    mk_eq_mk_iff', f.range_eq_range_iff hscalar hf]
  exact id

end Projectivization
