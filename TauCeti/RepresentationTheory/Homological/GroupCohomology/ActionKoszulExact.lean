/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.GroupCohomology.ActionKoszulFunctor
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LongExactSequence

/-!
# Exactness in the coefficients of the action Koszul functor

A lift of coefficients can be chosen to preserve zero, so it respects
the support condition on Koszul cochains without any splitting hypothesis.
-/

public section

namespace TauCeti

open CategoryTheory

universe u

variable {ι : Type} [LinearOrder ι] {k G : Type u} [CommRing k] [Group G]
  (g : ι → G) (hg : Pairwise fun i j ↦ Commute (g i) (g j))
  {A B : Rep k G}

theorem actionKoszulMap_range (φ : A ⟶ B) (n : ℕ) (y : (actionKoszul B g hg).X n)
    (hy : ∀ J, ∃ a, φ.hom a = y.val J) :
    ∃ x, (actionKoszulMap g hg φ).f n x = y := by
  classical
  choose f hf using hy
  let x (J : Finset ι) := if y.val J = 0 then (0 : A.V) else f J
  have hx : x ∈ koszulCochainsInt k ι A.V (n : ℤ) := by
    refine mem_koszulCochainsInt.mpr fun J hJ ↦ ?_
    simp [x, mem_koszulCochainsInt.mp y.property J hJ]
  refine ⟨⟨x, hx⟩, Subtype.ext ?_⟩
  funext J
  change φ.hom (x J) = y.val J
  by_cases h : y.val J = 0 <;> simp [x, h, hf]

theorem actionKoszul_shortExact {S : ShortComplex (Rep k G)} (h : S.ShortExact) :
    (S.map (actionKoszulFunctor k g hg)).ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦ ?_
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · rw [ShortComplex.moduleCat_exact_iff]
    intro y hy
    have ex := h.exact.map (forget₂ (Rep k G) (ModuleCat k))
    rw [ShortComplex.moduleCat_exact_iff] at ex
    refine actionKoszulMap_range g hg S.f n y fun J ↦ ex _ ?_
    exact congrFun (congrArg Subtype.val hy) J
  · rw [ModuleCat.mono_iff_injective]
    intro x y e
    refine Subtype.ext (funext fun J ↦ (Rep.mono_iff_injective S.f).mp h.mono_f ?_)
    exact congrFun (congrArg Subtype.val e) J
  · rw [ModuleCat.epi_iff_surjective]
    exact fun y ↦ actionKoszulMap_range g hg S.g n y fun _ ↦
      (Rep.epi_iff_surjective S.g).mp h.epi_g _

end TauCeti
