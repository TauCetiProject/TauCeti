/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.FinitePresentation
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import TauCeti.RingTheory.FinitePresentation.AlgHomFactorization

/-!
# Flatness from factorizations through flat algebras

Let `S` be an `R`-algebra. If every `R`-algebra map from a finitely presented `R`-algebra to `S`
factors through a flat `R`-algebra, then `S` is flat over `R`; if every such map factors through
a faithfully flat `R`-algebra, then `S` is faithfully flat over `R`. Both conditions concern only
finitely many elements of `S` at a time, which is why they suit ind-objects: they apply to
filtered colimits and to the classes of ind-syntomic and ind-fppf algebras, defined by such
factorizations.

Both proofs encode a finite piece of data of `S` as an algebra map out of a finitely presented
algebra, and lift it along a factorization with
`MvPolynomial.exists_aeval_eq_zero_of_forall_exists_algHom_factorization`. For flatness this is a
relation `∑ fᵢ xᵢ = 0`, the image of the universal relation in `R[X₁, …, Xₗ] ⧸ (∑ fᵢ Xᵢ)`, which
the equational criterion for flatness asks to be trivial. For faithful flatness it is an equation
`1 = ∑ cᵢ aᵢ` with the `aᵢ` in an ideal `I` of `R`, the image of the universal one in
`R[X₁, …, Xₗ] ⧸ (∑ aᵢ Xᵢ - 1)`; it shows that `I` generates the unit ideal of a faithfully flat
algebra, so that `I = R`.

## Main results

* `Module.Flat.of_forall_exists_algHom_factorization`: `S` is flat if every map from a finitely
  presented algebra to `S` factors through a flat algebra.
* `Module.FaithfullyFlat.of_forall_exists_algHom_factorization`: `S` is faithfully flat if every map
  from a finitely presented algebra to `S` factors through a faithfully flat algebra.

## References

* [Stacks Project, Tag 058D](https://stacks.math.columbia.edu/tag/058D), the equational criterion
  for flatness (Mathlib's `Module.Flat.of_forall_isTrivialRelation`); faithful flatness is tested
  on ideals through Mathlib's `Module.FaithfullyFlat.iff_flat_and_ideal_smul_eq_top`.
-/

public section

universe u v w

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

namespace Module

/-- If every `R`-algebra map from a finitely presented `R`-algebra to `S` factors through a flat
`R`-algebra, then `S` is flat over `R`. -/
theorem Flat.of_forall_exists_algHom_factorization
    (H : ∀ (B : Type u) [CommRing B] [Algebra R B] [Algebra.FinitePresentation R B]
      (f : B →ₐ[R] S), ∃ (T : Type w) (_ : CommRing T) (_ : Algebra R T), Module.Flat R T ∧
        ∃ (g : B →ₐ[R] T) (h : T →ₐ[R] S), h.comp g = f) :
    Module.Flat R S := by
  -- By the equational criterion, every relation `∑ fᵢ xᵢ = 0` in `S` must be shown trivial.
  refine Module.Flat.of_forall_isTrivialRelation fun {l f x} hfx ↦ ?_
  -- In a flat algebra `T` through which the universal relation `∑ fᵢ Xᵢ` factors, the image of
  -- that relation is trivial.
  obtain ⟨T, _, _, _, y, h, hy, hyx⟩ :=
    MvPolynomial.exists_aeval_eq_zero_of_forall_exists_algHom_factorization.{u, 0, v, w}
      (fun T _ _ ↦ Module.Flat R T) H (∑ i, f i • MvPolynomial.X i) x (by simpa using hfx)
  obtain ⟨k, a, z, hyz, ha⟩ :=
    Module.Flat.isTrivialRelation_of_sum_smul_eq_zero (by simpa using hy)
  -- Mapping a trivialization in `T` to `S` along `h` trivializes the relation in `S`.
  refine ⟨k, a, h ∘ z, fun i ↦ ?_, ha⟩
  simp [← hyx i, hyz i]

/-- If every `R`-algebra map from a finitely presented `R`-algebra to `S` factors through a
faithfully flat `R`-algebra, then `S` is faithfully flat over `R`. -/
theorem FaithfullyFlat.of_forall_exists_algHom_factorization
    (H : ∀ (B : Type u) [CommRing B] [Algebra R B] [Algebra.FinitePresentation R B]
      (f : B →ₐ[R] S), ∃ (T : Type w) (_ : CommRing T) (_ : Algebra R T),
        Module.FaithfullyFlat R T ∧ ∃ (g : B →ₐ[R] T) (h : T →ₐ[R] S), h.comp g = f) :
    Module.FaithfullyFlat R S := by
  refine (Module.FaithfullyFlat.iff_flat_and_ideal_smul_eq_top R S).mpr
    ⟨Flat.of_forall_exists_algHom_factorization.{u, v, w} fun B _ _ _ f ↦ ?_, fun I hI ↦ ?_⟩
  · obtain ⟨T, _, _, _, hf⟩ := H B f
    exact ⟨T, inferInstance, inferInstance, inferInstance, hf⟩
  -- If `I` generates the unit ideal of `S`, write `1 = ∑ cₐ a` over finitely many `a ∈ I`.
  rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_eq_top_iff] at hI
  have h1 : (1 : S) ∈ I.map (algebraMap R S) := hI ▸ Submodule.mem_top
  obtain ⟨t, htI, c, hc⟩ := (Submodule.mem_span_image_iff_exists_fun S).mp h1
  -- The universal such equation `∑ a Xₐ = 1` holds in a faithfully flat algebra `T`.
  have hr : MvPolynomial.aeval c
      (∑ a : t, MvPolynomial.C (a : R) * MvPolynomial.X a - 1) = 0 := by
    simp only [map_sub, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, map_one]
    rw [sub_eq_zero, ← hc]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [smul_eq_mul, mul_comm]
  obtain ⟨T, _, _, _, y, -, hy, -⟩ :=
    MvPolynomial.exists_aeval_eq_zero_of_forall_exists_algHom_factorization.{u, u, v, w}
      (fun T _ _ ↦ Module.FaithfullyFlat R T) H _ c hr
  -- In `T` the same equation shows that `I` generates the unit ideal.
  have hT : (1 : T) ∈ I.map (algebraMap R T) := by
    have hsum : ∑ a : t, algebraMap R T a * y a = 1 := by
      simpa [sub_eq_zero, MvPolynomial.aeval_C] using hy
    rw [← hsum]
    exact sum_mem fun a _ ↦
      Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (htI a.property))
  rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := T) I, (Ideal.eq_top_iff_one _).mpr hT,
    Ideal.comap_top]

end Module
