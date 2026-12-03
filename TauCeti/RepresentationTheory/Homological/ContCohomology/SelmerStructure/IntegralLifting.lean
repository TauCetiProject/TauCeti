/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.FixedSubmodule.WeaklySemisimple
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Flat.Localization

/-!
# Integral lifting for procyclic invariants

`Module.End.isWeaklySemisimple_and_finrank_eq_of_residueField` lifts the invariants–coinvariants
decomposition from the residue field of a discrete valuation ring when the fixed-space dimension
does not jump.
`Module.End.isWeaklySemisimple_of_residueField_injective` gives the integral splitting
from injectivity of the reduction of the restriction of `σ - 1` to its image.
-/

public section

open IsLocalRing Module

namespace Module.End

open LinearMap

/-- Over a local ring, an endomorphism `σ` of a finite free module is weakly
semisimple if `σ - 1` on its image is injective after reduction into the ambient module. -/
theorem isWeaklySemisimple_of_residueField_injective
    {R N : Type*} [CommRing R] [IsLocalRing R]
    [AddCommGroup N] [Module R N] [Module.Free R N] [Module.Finite R N]
    (σ : Module.End R N)
    (h : Function.Injective
      (((σ - 1).comp (range (σ - 1)).subtype).baseChange (ResidueField R))) :
    σ.IsWeaklySemisimple := by
  let f := σ - 1
  let i := (range f).subtype
  obtain ⟨r, hr⟩ :=
    (IsLocalRing.split_injective_iff_lTensor_residueField_injective (f.comp i)).mpr h
  apply (Module.End.isWeaklySemisimple_iff_surjective σ).mpr
  rw [surjective_invariantCoinvariantMap_iff, fixedSubmodule_eq_ker,
    Submodule.codisjoint_iff_exists_add_eq]
  let g : Module.End R (range f) := f.rangeRestrict.comp i
  have hleft : Function.LeftInverse (r.comp i) g := LinearMap.congr_fun hr
  have hright := hleft.rightInverse_of_injective
    (OrzechProperty.injective_of_surjective_endomorphism (r.comp i) hleft.surjective)
  intro x
  let y := i (r (f x))
  have hy : f y = f x := congrArg Subtype.val (hright (f.rangeRestrict x))
  have hxy : f (x - y) = 0 := by rw [map_sub, hy, sub_self]
  exact ⟨x - y, y, mem_ker.mpr hxy, (r (f x)).property,
    sub_add_cancel x y⟩

end Module.End

namespace LinearMap

variable {O K M : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Field K] [Algebra O K] [IsFractionRing O K] [AddCommGroup M] [Module O M]
  [Free O M] [Module.Finite O M]

/-- For an endomorphism `σ` of a finite free module over a DVR, residual weak
semisimplicity and the lower bound on the generic fixed-space dimension give weak
semisimplicity both integrally and generically, and equality of fixed-space dimensions. -/
theorem isWeaklySemisimple_and_finrank_eq_of_residueField (σ : Module.End O M)
    (hres : Module.End.IsWeaklySemisimple (σ.baseChange (ResidueField O)))
    (hdim : finrank (ResidueField O) (ker (σ.baseChange (ResidueField O) - .id)) ≤
      finrank K (ker (σ.baseChange K - .id))) :
    Module.End.IsWeaklySemisimple σ ∧ Module.End.IsWeaklySemisimple (σ.baseChange K) ∧
      finrank K (ker (σ.baseChange K - .id)) =
        finrank (ResidueField O) (ker (σ.baseChange (ResidueField O) - .id)) := by
  let f : Module.End O M := σ - 1
  let i := (range f).subtype
  have hrk : range (i.baseChange (ResidueField O)) = range (f.baseChange (ResidueField O)) :=
    (range_baseChange f).symm
  have hfk : f.baseChange (ResidueField O) = σ.baseChange (ResidueField O) - .id := by
    simp only [f, Module.End.one_eq_id, baseChange_sub, baseChange_id]
  have hfK : f.baseChange K = σ.baseChange K - .id := by
    simp only [f, Module.End.one_eq_id, baseChange_sub, baseChange_id]
  have : Module.Flat O K := IsLocalization.flat K (nonZeroDivisors O)
  have hiK : Function.Injective (i.baseChange K) :=
    Module.Flat.lTensor_preserves_injective_linearMap i Subtype.val_injective
  have hK : finrank K (range (f.baseChange K)) = finrank O (range f) := by
    rw [range_baseChange, Submodule.baseChange, finrank_range_of_inj hiK,
      Module.finrank_baseChange]
  have hk := (f.baseChange (ResidueField O)).finrank_range_add_finrank_ker
  have hK' := (f.baseChange K).finrank_range_add_finrank_ker
  rw [Module.finrank_baseChange] at hk hK'
  rw [← hfk, ← hfK] at hdim
  have hik : Function.Injective (i.baseChange (ResidueField O)) := by
    have h := (i.baseChange (ResidueField O)).finrank_range_add_finrank_ker
    rw [Module.finrank_baseChange, hrk] at h
    exact ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))
  have hd : Disjoint (ker (f.baseChange (ResidueField O)))
      (range (f.baseChange (ResidueField O))) := by
    rw [hfk]
    simpa only [fixedSubmodule_eq_ker, Module.End.one_eq_id] using
      ((Module.End.isWeaklySemisimple_iff_isCompl _).mp hres).disjoint
  have hinj : Function.Injective ((f.comp i).baseChange (ResidueField O)) := by
    rw [baseChange_comp, ← ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    apply hik
    rw [map_zero]
    exact Submodule.disjoint_def.mp hd _ (mem_ker.mpr (mem_ker.mp hx))
      (hrk ▸ mem_range_self (i.baseChange (ResidueField O)) x)
  have hσ := Module.End.isWeaklySemisimple_of_residueField_injective σ hinj
  refine ⟨hσ, ?_, ?_⟩
  · apply (Module.End.isWeaklySemisimple_iff_surjective _).mpr
    rw [Module.End.surjective_invariantCoinvariantMap_iff, codisjoint_iff, fixedSubmodule_eq_ker]
    have htop : ker f ⊔ range f = ⊤ := by
      simpa only [f, fixedSubmodule_eq_ker, Module.End.one_eq_id] using
        ((Module.End.isWeaklySemisimple_iff_isCompl σ).mp hσ).sup_eq_top
    have htopK := congrArg (Submodule.baseChange K) htop
    simpa only [Submodule.baseChange_sup, Submodule.baseChange_top, ← ker_baseChange,
      ← range_baseChange, hfK, Module.End.one_eq_id] using htopK
  · rw [← hfK, ← hfk]
    have h := finrank_range_of_inj hik
    rw [Module.finrank_baseChange, hrk] at h
    omega

end LinearMap
