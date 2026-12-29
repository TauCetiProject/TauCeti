/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Ext.Basic
public import TauCeti.RepresentationTheory.StratifiedAlgebras.AdaptedOrder.CommonFactor
import Mathlib.Order.Preorder.Finite
import TauCeti.Algebra.Category.ModuleCat.EssentialQuotient

/-!
# Extending maps across quotients supported on a lower set

For an adapted preorder, each nonzero module receives a nonzero map from a
standard at a maximal label in its support. This tests extension of maps across
monomorphisms with lower-supported cokernel, even if the cokernel has infinite length.
-/

public section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Abelian (Ext)

namespace TauCeti.StratifiedAlgebras.IsAdapted

universe t u v w

variable {R : Type u} [Ring R] {I : Type w} [Preorder I] {D : LabelledCovers.{u, v} R I}
  {s : Set I} {M X Y : ModuleCat.{v} R}

/-- A nonzero module supported on a set receives a nonzero map from a standard
at a label in that set. -/
theorem exists_standardQuotient_hom_ne_zero (h : IsAdapted D)
    (hX : D.supportedOn s X) (hne : ¬ IsZero X) :
    ∃ i ∈ s, ∃ f : standardQuotient D.P i ⟶ X, f ≠ 0 := by
  have : Finite I := D.finite
  let t := {i | ∃ f : D.P i ⟶ X, f ≠ 0}
  have ht : t.Nonempty := by
    by_contra ht
    apply hne
    rw [← D.supportedOn_empty]
    exact (D.supportedOn_iff _ _).mpr fun i _ f ↦ by
      by_contra hf
      exact ht ⟨i, f, hf⟩
  obtain ⟨i, hi⟩ := t.toFinite.exists_maximal ht
  obtain ⟨g, hg⟩ := hi.prop
  obtain ⟨f, hf, -⟩ := (existsUnique_standardQuotientπ_comp_eq_iff_supportedOn_range D i g).mpr
    (h.supportedOn_of_maximal g fun _ ↦ hi.not_gt)
  exact ⟨i, D.mem_of_supportedOn_of_ne_zero hX g hg, f, fun e ↦ hg (by rw [← hf, e, comp_zero])⟩

variable [HasExt.{t} (ModuleCat.{v} R)]

/-- Maps into a module right orthogonal to a lower support category extend across
monomorphisms with cokernel in that category if first extensions from the
corresponding standards vanish. -/
theorem exists_comp_of_supportedOn_cokernel (h : IsAdapted D) (hs : IsLowerSet s)
    (hM : (D.supportedOn s).rightOrthogonal M)
    (he : ∀ i ∈ s, ∀ x : Ext.{t} (standardQuotient D.P i) M 1, x = 0)
    (u : X ⟶ Y) [Mono u] (hu : D.supportedOn s (cokernel u)) (a : X ⟶ M) :
    ∃ b : Y ⟶ M, u ≫ b = a := by
  -- Make M essential in a quotient of the pushout, keeping the square commutative.
  obtain ⟨Z, q, _, hq⟩ := ModuleCat.exists_epi_isEssentialMono_comp (pushout.inr u a)
  let m := pushout.inr u a ≫ q
  have : Mono m := hq.mono
  let g := pushout.inl u a ≫ q
  have w : u ≫ g = a ≫ m := pushout.condition_assoc q
  suffices hz : g ≫ cokernel.π m = 0 by
    refine ⟨Abelian.monoLift m g hz, (cancel_mono m).mp ?_⟩
    rw [Category.assoc, Abelian.monoLift_comp, w]
  -- A nonzero obstruction would give a standard mapping nontrivially to Z/M.
  let d := cokernel.desc u (g ≫ cokernel.π m) (by
    rw [← Category.assoc, w, Category.assoc, cokernel.condition, comp_zero])
  have hdπ : cokernel.π u ≫ d = g ≫ cokernel.π m := cokernel.π_desc ..
  by_contra hn
  have hd : d ≠ 0 := fun e ↦ hn (by rw [← hdπ, e, comp_zero])
  obtain ⟨i, hi, f, hf⟩ := h.exists_standardQuotient_hom_ne_zero
    ((D.supportedOn s).prop_of_epi (factorThruImage d) hu)
    (fun hz ↦ hd (by rw [← image.fac d, hz.eq_of_src (image.ι d) 0, comp_zero]))
  obtain ⟨b, hb⟩ : ∃ b : standardQuotient D.P i ⟶ Z, b ≫ cokernel.π m = f ≫ image.ι d :=
    ((cokernelSequence_shortExact m).mk₀_comp_extClass_eq_zero_iff (f ≫ image.ι d)).mp (he i hi _)
  have hne : b ≠ 0 := fun e ↦ hf (zero_of_comp_mono (image.ι d)
    (hb.symm.trans (by rw [e, zero_comp])))
  -- The lift has image supported on s. Its intersection with M is zero,
  -- contradicting essentiality of M in Z.
  apply cokernel_not_mono_of_ne_zero hne
  apply hq.mono_of_mono_comp
  apply Abelian.mono_of_kernel_ι_eq_zero
  have hΔ := (D.supportedOn_le_supportedOn_iff _ s).mpr (fun _ hk ↦ hs hk hi) _
    (supportedOn_standardQuotient D i)
  exact hM _ ((D.supportedOn s).prop_of_mono
    (kernel.map (m ≫ cokernel.π b) (cokernel.π b) m (𝟙 _) (Category.comp_id _))
    ((D.supportedOn s).prop_of_epi (Abelian.factorThruImage b) hΔ))

end TauCeti.StratifiedAlgebras.IsAdapted
