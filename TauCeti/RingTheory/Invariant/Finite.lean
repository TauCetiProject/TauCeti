/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Invariant.Defs
public import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Trace.Basic
import TauCeti.RingTheory.Localization.FiniteDimensional

/-!
# Finiteness over a Noetherian ring of invariants

Let a finite group `G` act on a domain `A`, and let `R` be a Noetherian ring with a map to `A` whose
image contains the invariants of `G`. We show that `A` is a finite `R`-module.

Let `L` be the fraction field of `A` and `K` the fixed field of `G` in `L`, so that `L / K` is a
finite Galois extension. It has a basis `b i` in `A`, and the traces `Tr (a * b i)` of elements
`a : A` are invariants in `A`, hence come from `R`. So the coordinates of `a` in the dual basis for
the trace form come from `R`. Multiplication by a common denominator of the dual basis therefore
embeds `A` in a finitely generated `R`-module.

## Main results

* `TauCeti.Algebra.IsInvariant.moduleFinite`: `A` is a finite `R`-module.
-/

public section

open scoped nonZeroDivisors

namespace TauCeti.Algebra.IsInvariant

/-- The trace of an element of `A` over the fixed field of `G` in `L = Frac A` comes from `R`. -/
private theorem exists_algebraMap_eq_trace {R A G : Type*} [CommRing R]
    [CommRing A] [Algebra R A] [Group G] [Finite G] [MulSemiringAction G A]
    [Algebra.IsInvariant R A G] (L : Type*) [Field L] [Algebra A L] [IsFractionRing A L]
    [MulSemiringAction G L] [SMulDistribClass G A L] (a : A) :
    ∃ r : R, algebraMap A L (algebraMap R A r) =
      Algebra.trace (FixedPoints.subfield G L) L (algebraMap A L a) := by
  let K := FixedPoints.subfield G L
  choose g hg using FixedPoints.toAlgAut_surjective G L
  have ht : algebraMap A L (∑ σ : Gal(L/K), g σ • a) = Algebra.trace K L (algebraMap A L a) := by
    refine Eq.trans ?_ (trace_eq_sum_automorphisms (K := K) (algebraMap A L a)).symm
    rw [map_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [algebraMap.smul', ← DFunLike.congr_fun (hg σ), MulSemiringAction.toAlgAut_apply,
      MulSemiringAction.toAlgEquiv_apply]
  obtain ⟨r, hr⟩ := Algebra.IsInvariant.isInvariant (A := R) (G := G)
    (∑ σ : Gal(L/K), g σ • a) fun h ↦ IsFractionRing.injective A L <| by
      rw [algebraMap.smul', ht]
      rw [← Subfield.subtype_apply, ← FixedPoints.coe_algebraMap]
      exact smul_algebraMap h _
  exact ⟨r, by rw [hr, ht]⟩

/-- **Finiteness over a Noetherian ring of invariants.** Let a finite group `G` act on a domain `A`,
and let `A` be an algebra over a Noetherian ring `R` whose image contains every invariant of `G`.
Then `A` is a finite `R`-module. Neither faithfulness of the action, nor its compatibility with
`R`, nor integral closedness of `R` is assumed. -/
theorem moduleFinite (R A G : Type*) [CommRing R] [IsNoetherianRing R]
    [CommRing A] [IsDomain A] [Algebra R A] [Group G] [Finite G] [MulSemiringAction G A]
    [Algebra.IsInvariant R A G] : Module.Finite R A := by
  classical
  let L := FractionRing A
  let := IsFractionRing.mulSemiringAction G A L
  let K := FixedPoints.subfield G L
  have hspan := (span_range_algebraMap_eq_top (B := A) (L := L) K).ge
  let b := Module.Basis.ofSpan hspan
  have hb : Set.range b ⊆ Set.range (algebraMap A L) := Module.Basis.ofSpan_subset hspan
  choose c hc using fun i ↦ hb (Set.mem_range_self i)
  have := FiniteDimensional.fintypeBasisIndex b
  obtain ⟨s, hs⟩ := IsLocalization.exist_integer_multiples_of_finite A⁰ b.traceDual
  choose d hd using hs
  have := isNoetherian_span_of_finite R (Set.finite_range d)
  refine .of_injective (LinearMap.codRestrict (Submodule.span R (Set.range d))
    (LinearMap.mulLeft R (s : A)) fun a ↦ ?_) ?_
  · choose r hr using fun i ↦ exists_algebraMap_eq_trace (R := R) (G := G) L (a * c i)
    have hcoord i : (b.traceDual.repr (algebraMap A L a) i : L) =
        algebraMap A L (algebraMap R A (r i)) := by
      rw [Module.Basis.traceDual_repr_apply, Algebra.traceForm_apply, ← hc, ← map_mul, hr]
    have hsum : (s : A) * a = ∑ i, r i • d i := IsFractionRing.injective A L <| by
      rw [map_mul, ← b.traceDual.sum_repr (algebraMap A L a), Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Algebra.smul_def (r i), map_mul, hd, Subfield.smul_def, hcoord, smul_eq_mul,
        Algebra.smul_def (s : A), mul_left_comm]
    rw [LinearMap.mulLeft_apply, hsum]
    exact sum_mem fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · refine (LinearMap.injective_codRestrict_iff _).2 fun x y h ↦
      mul_left_cancel₀ (nonZeroDivisors.ne_zero s.property) ?_
    simpa only [LinearMap.mulLeft_apply] using h

end TauCeti.Algebra.IsInvariant
