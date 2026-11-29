/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.LocalCohomology
public import Mathlib.RingTheory.Depth.Basic

import TauCeti.Algebra.Homology.Ext.Basic
import TauCeti.RingTheory.Depth.Basic

/-!
# Injectivity on Ext for quotient maps up to the depth

The quotient map `R/J → R/K` for `J ≤ K` induces an injection
`Ext^d(R/K, M) → Ext^d(R/J, M)` when `V(J) ⊆ V(I)` and `d ≤ I.depth M`.
The kernel of the quotient is finite and supported in `V(I)`, so its Ext group in the
preceding degree vanishes. This gives injectivity in the power tower used to compute local
cohomology and is the transition step in the nonvanishing argument of
[Stacks Project, Lemma 47.11.1](https://stacks.math.columbia.edu/tag/0AVZ).

Both statements use derived-category Ext. The power-tower statement uses the quotient maps
in Mathlib's native diagram, where the stages are expressed using the left-derived Ext functor.
-/

public section

universe u

open CategoryTheory Limits Abelian Opposite

namespace localCohomology

variable {R : Type u} [CommRing R]

/-- In degrees up to the `I`-depth, the quotient map `R/J ⟶ R/K` induces an
injection on derived-category `Ext` when `V(J) ⊆ V(I)`. -/
theorem injective_ext_precomp_ringModIdeals_of_le_depth [IsNoetherianRing R]
    (I : Ideal R) {J K : Ideal R} (a : J ⟶ K) (hIJ : I ≤ J.radical)
    (M : ModuleCat.{u} R) [Module.Finite R M] {d : ℕ} (hd : (d : ℕ∞) ≤ I.depth M) :
    Function.Injective ((Abelian.Ext.mk₀ ((ringModIdeals (𝟭 (Ideal R))).map a)).precomp M
      (zero_add d)) := by
  let p : ModuleCat.of R (R ⧸ J) ⟶ ModuleCat.of R (R ⧸ K) := (ringModIdeals (𝟭 (Ideal R))).map a
  have hp : Epi p := (ModuleCat.epi_iff_surjective p).2 (by
    intro z
    obtain ⟨r, rfl⟩ := Submodule.mkQ_surjective (K : Submodule R R) z
    exact ⟨Submodule.mkQ (J : Submodule R R) r, rfl⟩)
  let S := ShortComplex.mk (kernel.ι p) p (kernel.condition p)
  have hS : S.ShortExact :=
    { exact := ShortComplex.exact_kernel p, mono_f := inferInstance, epi_g := hp }
  have hinj : Function.Injective (kernel.ι p).hom :=
    (ModuleCat.mono_iff_injective (kernel.ι p)).1 inferInstance
  have : IsNoetherian R (kernel p : ModuleCat.{u} R) :=
    isNoetherian_of_injective (kernel.ι p).hom hinj
  have hSupport : Module.support R (kernel p : ModuleCat.{u} R) ⊆ PrimeSpectrum.zeroLocus I := by
    refine (Module.support_subset_of_injective (kernel.ι p).hom hinj).trans ?_
    rw [Module.support_eq_zeroLocus, Ideal.annihilator_quotient]
    exact (PrimeSpectrum.zeroLocus_subset_zeroLocus_iff J I).2 hIJ
  apply hS.precomp_mk₀_g_injective M
  intro m hm x
  have hm' : (m : ℕ∞) < I.depth M :=
    (Nat.cast_lt.2 (by omega : m < d)).trans_le hd
  have hDepth := ModuleCat.depth_le_depth_of_support_subset I (kernel p) M hSupport
  have : Subsingleton (Abelian.Ext (kernel p : ModuleCat.{u} R) M m) :=
    ModuleCat.subsingleton_ext_of_lt_depth (hm'.trans_le hDepth)
  exact ⟨0, Subsingleton.elim _ _⟩

/-- The power-tower transitions on derived-category `Ext` are injective in degrees up to the
depth. The powers and quotient maps are those in Mathlib's native local cohomology diagram. -/
theorem injective_ext_precomp_idealPowers_of_le_depth [IsNoetherianRing R]
    (I : Ideal R) (M : ModuleCat.{u} R) [Module.Finite R M] {d : ℕ}
    (hd : (d : ℕ∞) ≤ I.depth M) {m n : ℕᵒᵖ} (a : m ⟶ n) :
    Function.Injective ((Abelian.Ext.mk₀ ((ringModIdeals (idealPowersDiagram I)).map a)).precomp M
      (zero_add d)) :=
  injective_ext_precomp_ringModIdeals_of_le_depth I ((idealPowersDiagram I).map a)
    (fun _ hr ↦ ⟨unop m, Ideal.pow_mem_pow hr _⟩) M hd

end localCohomology
