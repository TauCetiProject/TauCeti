/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import TauCeti.RingTheory.FittingIdeal.Basic

import TauCeti.GroupTheory.Index.Exact
import TauCeti.RingTheory.FittingIdeal.Determinant
import TauCeti.RingTheory.FittingIdeal.ValuationRing
import TauCeti.RingTheory.PruferDomain.Dedekind

/-!
# The absolute norm of the zeroth Fitting ideal and the annihilator

Over an infinite Dedekind domain, the absolute norm of the zeroth Fitting ideal of a finitely
generated module equals its cardinality. The norm of its annihilator divides that cardinality.
For a quotient of two nested lattices, this bounds the norm of the ideal that carries the larger
lattice into the smaller one by the lattice index.

## Main results

* `TauCeti.absNorm_fittingIdeal_zero_eq_natCard`: the norm of the zeroth Fitting ideal.
* `Module.absNorm_annihilator_dvd_natCard`: the annihilator's norm divides the cardinality.
-/

public section

open Function LinearMap Submodule

namespace TauCeti

/-- Over an infinite Dedekind domain, the absolute norm of the zeroth Fitting ideal of a
finitely generated module equals its cardinality, interpreted as zero for an infinite module. -/
theorem absNorm_fittingIdeal_zero_eq_natCard {R M : Type*} [CommRing R] [IsDedekindDomain R]
    [Infinite R] [AddCommGroup M] [Module R M] [Module.Finite R M] :
    (fittingIdeal R M 0).absNorm = Nat.card M := by
  suffices h : ∀ N : Submodule R M, (fittingIdeal R N 0).absNorm = Nat.card N by
    simpa only [fittingIdeal_congr (topEquiv : (⊤ : Submodule R M) ≃ₗ[R] M) 0,
      Nat.card_congr (topEquiv : (⊤ : Submodule R M) ≃ₗ[R] M).toEquiv] using h ⊤
  intro N
  refine fg_sup_span_induction (motive := fun Q _ ↦ (fittingIdeal R Q 0).absNorm = Nat.card Q)
    ?_ (fun N x _ ih ↦ ?_) N (isNoetherian_def.mp inferInstance N)
  · rw [fittingIdeal_zero_eq_top_iff.mpr inferInstance, Ideal.absNorm_top,
      Nat.card_of_subsingleton 0]
  -- Adjoining one generator gives a cyclic quotient of the larger submodule.
  set P := N ⊔ R ∙ x
  let i : N →ₗ[R] P := inclusion le_sup_left
  have hi : Injective i := inclusion_injective _
  let Q := range i
  let xP : P := ⟨x, mem_sup_right (mem_span_singleton_self x)⟩
  let g := toSpanSingleton R (P ⧸ Q) (Q.mkQ xP)
  have hg : Surjective g := by
    rw [← range_eq_top]
    dsimp only [g]
    rw [range_toSpanSingleton, ← Set.image_singleton, ← Submodule.map_span, map_mkQ_eq_top]
    apply map_injective_of_injective P.injective_subtype
    simp only [Submodule.map_sup, Q, i, map_subtype_range_inclusion, map_subtype_span_singleton,
      map_subtype_top, xP, P]
  have hQ : (fittingIdeal R (P ⧸ Q) 0).absNorm = Nat.card (P ⧸ Q) := by
    let e := g.quotKerEquivOfSurjective hg
    rw [← fittingIdeal_congr e 0, fittingIdeal_quotient_zero, Ideal.absNorm_eq_natCard]
    exact Nat.card_congr e.toEquiv
  have hex : Exact i Q.mkQ := exact_iff.mpr (ker_mkQ Q)
  have := Module.finitePresentation_of_finite R (P ⧸ Q)
  rw [fittingIdeal_zero_eq_mul_of_exact_of_isPruferDomain hi Q.mkQ_surjective hex, map_mul, ih, hQ]
  symm
  refine AddMonoidHom.card_eq_card_mul_card_of_exact i.toAddMonoidHom Q.mkQ.toAddMonoidHom
    hi ?_ Q.mkQ_surjective
  rw [← range_toAddSubgroup, ← ker_toAddSubgroup, hex.linearMap_ker_eq]

end TauCeti

/-- The absolute norm of the annihilator of a module over an infinite Dedekind domain divides
its cardinality. For infinite modules the cardinality is zero by the convention for `Nat.card`. -/
theorem Module.absNorm_annihilator_dvd_natCard (R : Type*) (M : Type*)
    [CommRing R] [IsDedekindDomain R] [Infinite R] [AddCommGroup M] [Module R M] :
    (Module.annihilator R M).absNorm ∣ Nat.card M := by
  rcases finite_or_infinite M with hM | hM
  · rw [← TauCeti.absNorm_fittingIdeal_zero_eq_natCard (R := R) (M := M)]
    exact Ideal.absNorm_dvd_absNorm_of_le TauCeti.fittingIdeal_zero_le_annihilator
  · rw [Nat.card_eq_zero_of_infinite]
    exact dvd_zero _
