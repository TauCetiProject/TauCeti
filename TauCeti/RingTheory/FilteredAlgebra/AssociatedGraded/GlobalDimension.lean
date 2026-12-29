/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.FilteredAlgebra.AssociatedGraded.ShiftedFree
public import TauCeti.RingTheory.FilteredAlgebra.AssociatedGraded.Opposite
public import TauCeti.RingTheory.GlobalDimension
import Mathlib.Data.DFinsupp.Small
import Mathlib.RingTheory.Finiteness.Cardinality
import TauCeti.Logic.Small.Opposite
import TauCeti.RingTheory.Morita.GlobalDimension

/-!
# Global dimension of a complete filtered ring

A strict presentation of a submodule of a finite shifted free module gives a presentation
of its initial submodule over the associated graded ring. In particular the initial submodule
of the kernel is exactly the kernel of the matrix of symbols. This lets us iterate strict
generation while tracking the projective dimension of each successive kernel.

We use the strict generators and projectivity lifting of
`TauCeti.RingTheory.FilteredAlgebra.AssociatedGraded.ShiftedFree`, and Auslander's theorem
via `TauCeti.globalDimension_eq_iSup_finite`.
-/

public section

open CategoryTheory

namespace TauCeti.AlgFiltration

universe u v

variable {A : Type u} [Ring A] {F : AlgFiltration A}

/-- Projective dimension bounds for the graded presentation lift to the original
quotient. The shifts can vary from generator to generator. -/
private theorem hasProjectiveDimensionLE_quotient_of_initialSubmodule
    [IsNoetherianRing F.AssociatedGraded] (hF : IsCompleteFiltration F.ideal)
    {ι : Type v} [Finite ι] (w : ι → ℕ) (K : Submodule A (ι → A)) (n : ℕ)
    (h : HasProjectiveDimensionLE (ModuleCat.of F.AssociatedGraded
      ((ι → F.AssociatedGraded) ⧸ F.initialSubmodule w K)) n) :
    HasProjectiveDimensionLE (ModuleCat.of A ((ι → A) ⧸ K)) n := by
  induction n generalizing ι with
  | zero =>
    rw [← projective_iff_hasProjectiveDimensionLE_zero] at h ⊢
    have := ModuleCat.projective_of_module_projective
      (ModuleCat.of F.AssociatedGraded ((ι → F.AssociatedGraded) ⧸ F.initialSubmodule w K))
    have := projective_quotient_of_projective_quotient_initialSubmodule hF w K
    infer_instance
  | succ n ih =>
    rw [K.mkQ.hasProjectiveDimensionLE_succ_iff_ker K.mkQ_surjective, K.ker_mkQ]
    rw [(F.initialSubmodule w K).mkQ.hasProjectiveDimensionLE_succ_iff_ker
      (F.initialSubmodule w K).mkQ_surjective, Submodule.ker_mkQ] at h
    have hfg : (F.initialSubmodule w K).FG := IsNoetherian.noetherian _
    obtain ⟨k, d₀, g₀, hg₀, hs₀⟩ := exists_span_shiftedSymbol hfg
    -- Keep the free index type in the universe of the induction hypothesis.
    let d : ULift.{v} (Fin k) → ℕ := fun j => d₀ j.down
    let g : ∀ j, F.shiftedPi w (d j) := fun j => g₀ j.down
    have hg : F.initialSubmodule w K = Submodule.span F.AssociatedGraded
        (Set.range fun j => F.shiftedSymbol w (d j) (g j)) := by
      refine hs₀.trans (congrArg (Submodule.span F.AssociatedGraded) ?_)
      exact (Equiv.ulift.{v}.surjective.range_comp
        (fun j => F.shiftedSymbol w (d₀ j) (g₀ j))).symm
    let f := Fintype.linearCombination A fun j => (g j).val
    let L := Fintype.linearCombination F.AssociatedGraded
      fun j => F.shiftedSymbol w (d j) (g j)
    have hs (i : ℕ) : (F.shiftedPi d i).map f = F.shiftedPi w i ⊓ K := by
      rw [map_linearCombination_eq_inf_iInf_sup hF g (fun j => hg₀ j.down) hg.le,
        iInf_sup_shiftedPi_eq hF hfg]
    have hf : LinearMap.range f = K := by
      simpa only [shiftedPi_zero, Submodule.map_top, top_inf_eq] using hs 0
    have hL : LinearMap.range L = F.initialSubmodule w K :=
      (Fintype.range_linearCombination ..).trans hg.symm
    -- Present the two kernels by the same generators before and after taking symbols.
    rw [← hL] at h
    have hq : HasProjectiveDimensionLE (ModuleCat.of F.AssociatedGraded
        ((ULift.{v} (Fin k) → F.AssociatedGraded) ⧸ F.initialSubmodule d (LinearMap.ker f))) n := by
      rw [← ker_linearCombination_shiftedSymbol g (by intro i; rw [hf]; exact hs i)]
      exact hasProjectiveDimensionLT_of_iso L.quotKerEquivRange.toModuleIso.symm (n + 1)
    have := ih d (LinearMap.ker f) hq
    rw [← hf]
    exact hasProjectiveDimensionLT_of_iso f.quotKerEquivRange.toModuleIso (n + 1)

/-- The projective dimension of a quotient of a finite free module is bounded by that
of the graded quotient for any choice of generator weights. Both dimensions refer to
ordinary modules. -/
theorem projectiveDimension_quotient_le_of_initialSubmodule
    [IsNoetherianRing F.AssociatedGraded] (hF : IsCompleteFiltration F.ideal)
    {ι : Type v} [Finite ι] (w : ι → ℕ) (K : Submodule A (ι → A)) :
    projectiveDimension (ModuleCat.of A ((ι → A) ⧸ K)) ≤
      projectiveDimension (ModuleCat.of F.AssociatedGraded
        ((ι → F.AssociatedGraded) ⧸ F.initialSubmodule w K)) := by
  apply projectiveDimension_le_projectiveDimension_iff.mpr
  intro n h
  cases n with
  | zero =>
    rw [hasProjectiveDimensionLT_zero_iff_isZero, ModuleCat.isZero_iff_subsingleton,
      Submodule.Quotient.subsingleton_iff] at h ⊢
    exact (initialSubmodule_eq_top_iff hF).mp h
  | succ n => exact hasProjectiveDimensionLE_quotient_of_initialSubmodule hF w K n h

/-- To bound global dimension it suffices to bound the projective dimensions of
the graded quotients arising from finite presentations with all weights zero.
In particular one only needs bounds on finitely generated graded modules. -/
theorem globalDimension_le_iSup_quotient_initialSubmodule
    [Small.{v} A] [IsNoetherianRing F.AssociatedGraded] (hF : IsCompleteFiltration F.ideal) :
    globalDimension.{v} A ≤ ⨆ (k : ℕ) (K : Submodule A (Fin k → A)),
      projectiveDimension (ModuleCat.of F.AssociatedGraded
        ((Fin k → F.AssociatedGraded) ⧸ F.initialSubmodule (fun _ => 0) K)) := by
  rw [globalDimension_eq_globalDimension.{v, u} A, globalDimension_eq_iSup_finite.{u} A]
  refine iSup₂_le fun M hM => ?_
  obtain ⟨k, K, ⟨e⟩⟩ := Module.Finite.exists_fin_quot_equiv A M
  rw [← projectiveDimension_eq_of_iso e.toModuleIso]
  exact le_iSup₂_of_le k K (projectiveDimension_quotient_le_of_initialSubmodule hF _ K)

/-- The left global dimension of a complete separated filtered ring is at most
that of its associated graded ring when the latter is left noetherian. -/
theorem globalDimension_le_associatedGraded [Small.{v} A]
    [IsNoetherianRing F.AssociatedGraded] (hF : IsCompleteFiltration F.ideal) :
    globalDimension.{v} A ≤ globalDimension.{v} F.AssociatedGraded := by
  have (n : ℕ) : Small.{v} (F.GradedPiece n) :=
    small_of_surjective QuotientAddGroup.mk_surjective
  have : Small.{v} F.AssociatedGraded := DFinsupp.small
  rw [globalDimension_eq_globalDimension.{v, u} F.AssociatedGraded]
  exact (globalDimension_le_iSup_quotient_initialSubmodule hF).trans
    (iSup₂_le fun _ _ => Abelian.projectiveDimension_le_globalDimension _)

/-- The right global dimension bound, with no left noetherianity assumption. -/
theorem globalDimension_mulOpposite_le_associatedGraded
    [Small.{v} A]
    [IsNoetherianRing F.AssociatedGradedᵐᵒᵖ] (hF : IsCompleteFiltration F.ideal) :
    globalDimension.{v} Aᵐᵒᵖ ≤ globalDimension.{v} F.AssociatedGradedᵐᵒᵖ := by
  have := isNoetherianRing_of_ringEquiv _ F.associatedGradedOpEquiv.symm
  exact (globalDimension_le_associatedGraded (isCompleteFiltration_op hF)).trans_eq
    F.associatedGradedOpEquiv.globalDimension_eq

end TauCeti.AlgFiltration
