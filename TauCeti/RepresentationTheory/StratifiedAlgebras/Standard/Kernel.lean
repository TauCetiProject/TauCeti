/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.Standard.Support
import TauCeti.Algebra.Category.ModuleCat.Simple
import TauCeti.Algebra.Module.Submodule.Map

/-!
# Comparing standard kernels

One standard kernel lies in another exactly when the second standard quotient
is supported on the labels allowed by the first relation.

The simple quotients of a standard kernel have excluded labels. Conversely, any
submodule all of whose simple quotients have excluded labels lies in the kernel
if its submodule lattice is coatomic.

## References

* A. Rodriguez Rasmussen, [Quasi-hereditary skew group algebras](https://arxiv.org/abs/2305.06825),
  Lemma 2.6(1), for simple quotients of trace kernels.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti.StratifiedAlgebras

universe u v w

variable {R : Type u} [Ring R] {I : Type w} (D : LabelledCovers.{u, v} R I)

variable [LE I]

/-- The trace kernel has no maps into a target orthogonal to the excluded generators. -/
theorem standardKernel_hom_eq_zero {P : I → ModuleCat.{v} R} {i : I} {N : ModuleCat.{v} R}
    (hN : ∀ k, ¬ k ≤ i → ∀ f : P k ⟶ N, f = 0)
    (f : ModuleCat.of R (standardKernel P i) ⟶ N) : f = 0 := by
  let Q := fun k : {k // ¬ k ≤ i} ↦ P k
  have h := Module.traceFamily_le_ker_of_hom_eq_zero Q _ N (fun k ↦ hN k k.property) f
  apply ModuleCat.hom_ext
  exact LinearMap.ker_eq_top.mp (top_unique
    ((Module.traceFamily_traceFamily R (fun k ↦ ↥(Q k)) (P i)).ge.trans h))

/-- The standard kernel has no maps into modules supported on the allowed labels. -/
theorem standardKernel_hom_eq_zero_of_supportedOn {D : LabelledCovers.{u, v} R I}
    {i : I} {N : ModuleCat.{v} R} (hN : D.supportedOn {k | k ≤ i} N)
    (f : ModuleCat.of R (standardKernel D.P i) ⟶ N) : f = 0 :=
  standardKernel_hom_eq_zero ((D.supportedOn_iff _ _).mp hN) f

/-- The simple quotients of the standard kernel are among the excluded labels. -/
theorem not_le_of_standardKernel_hom_ne_zero (i j : I)
    {f : ModuleCat.of R (standardKernel D.P i) ⟶ D.L j} (hf : f ≠ 0) : ¬ j ≤ i :=
  fun hji ↦ hf (standardKernel_hom_eq_zero_of_supportedOn
    ((D.supportedOn_simple_iff {k | k ≤ i} j).mpr hji) f)

/-- If every simple quotient of a submodule is excluded at `i`, the standard projection
kills it, provided every proper submodule lies in a maximal one. -/
theorem le_standardKernel_of_forall_hom_ne_zero (i : I) (K : Submodule R (D.P i))
    [IsCoatomic (Submodule R K)] (h : ∀ j, ∀ f : ModuleCat.of R K ⟶ D.L j, f ≠ 0 → ¬ j ≤ i) :
    K ≤ standardKernel D.P i := by
  let g := (standardQuotientπ D.P i).hom.comp K.subtype
  let M := ModuleCat.of R (LinearMap.range g)
  have hsurj := g.surjective_rangeRestrict
  have : IsCoatomic (Submodule R M) := g.isCoatomic_submodule_range
  have hm : IsZero M := by
    by_contra hn
    obtain ⟨S, hS, p, hp⟩ := ModuleCat.exists_epi_simple M hn
    obtain ⟨j, ⟨e⟩⟩ := D.complete S
    let q : ModuleCat.of R K ⟶ M := ModuleCat.ofHom g.rangeRestrict
    have : Epi q := (ModuleCat.epi_iff_surjective q).2 hsurj
    have hj := h j (q ≫ p ≫ e.hom) (fun hz ↦ Simple.not_isZero (D.L j)
      (IsZero.of_epi_eq_zero _ hz))
    have hM := supportedOn_standardQuotient D i
    have : Mono (ModuleCat.ofHom (LinearMap.range g).subtype) :=
      (ModuleCat.mono_iff_injective _).2 (Submodule.injective_subtype _)
    have hsub := (D.supportedOn {k | k ≤ i}).prop_of_mono
      (ModuleCat.ofHom (LinearMap.range g).subtype) hM
    exact hj ((D.supportedOn_simple_iff _ j).mp
      ((D.supportedOn {k | k ≤ i}).prop_of_epi (p ≫ e.hom) hsub))
  rw [← ker_standardQuotientπ]
  intro x hx
  rw [LinearMap.mem_ker]
  have hx' := (ModuleCat.isZero_iff_subsingleton.mp hm).elim (g.rangeRestrict ⟨x, hx⟩) 0
  simpa [g] using congrArg Subtype.val hx'

/-- Testing an old standard against a new support condition compares the two kernels. -/
theorem standardKernel_le_standardKernel_iff (s : I → I → Prop) (i : I) :
    @standardKernel R _ I ⟨s⟩ D.P i ≤ standardKernel D.P i ↔
      D.supportedOn {k | s k i} (standardQuotient D.P i) := by
  rw [← ker_standardQuotientπ D.P i]
  exact @standardKernel_le_ker_iff_supportedOn R _ I D ⟨s⟩ i _ (standardQuotientπ D.P i) _

end TauCeti.StratifiedAlgebras
