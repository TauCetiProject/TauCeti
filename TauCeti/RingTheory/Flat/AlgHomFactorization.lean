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

/-!
# Flatness from factorizations through flat algebras

Let `S` be an `R`-algebra. If every `R`-algebra map from a finitely presented `R`-algebra to `S`
factors through a flat `R`-algebra, then `S` is flat over `R`; if every such map factors through
a faithfully flat `R`-algebra, then `S` is faithfully flat over `R`. Both conditions concern only
finitely many elements of `S` at a time, which is why they suit ind-objects: they apply to
filtered colimits and to the classes of ind-syntomic and ind-fppf algebras, defined by such
factorizations.

Both proofs encode a finite piece of data of `S` as an algebra map out of a finitely presented
algebra. For flatness this is a relation `∑ fᵢ xᵢ = 0`, the image of the universal relation in
`R[X₁, …, Xₗ] ⧸ (∑ fᵢ Xᵢ)`, which the equational criterion for flatness asks to be trivial. For
faithful flatness it is an equation `1 = ∑ cᵢ aᵢ` with the `aᵢ` in an ideal `I` of `R`, the image of
the universal one in `R[X₁, …, Xₗ] ⧸ (∑ aᵢ Xᵢ - 1)`; it shows that `I` generates the unit ideal of
a faithfully flat algebra, so that `I = R`.

## Main results

* `Module.Flat.of_forall_exists_algHom_factorization`: `S` is flat if every map from a finitely
  presented algebra to `S` factors through a flat algebra.
* `Module.FaithfullyFlat.of_forall_exists_algHom_factorization`: `S` is faithfully flat if every map
  from a finitely presented algebra to `S` factors through a faithfully flat algebra.
* `Module.FaithfullyFlat.of_algHom`: a flat `R`-algebra with an algebra map to a faithfully flat
  `R`-algebra is faithfully flat.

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
  -- The universal relation `∑ fᵢ Xᵢ` and the finitely presented algebra it cuts out.
  let r : MvPolynomial (Fin l) R := ∑ i, f i • MvPolynomial.X i
  let π := Ideal.Quotient.mkₐ R (Ideal.span {r})
  have : Algebra.FinitePresentation R (MvPolynomial (Fin l) R ⧸ Ideal.span {r}) :=
    Algebra.FinitePresentation.quotient (Submodule.fg_span_singleton r)
  have hr : MvPolynomial.aeval x r = 0 := by simpa [r] using hfx
  have hker : ∀ a ∈ Ideal.span {r}, MvPolynomial.aeval x a = 0 := fun a ha ↦ by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    simp [hr]
  let φ := Ideal.Quotient.liftₐ (Ideal.span {r}) (MvPolynomial.aeval x) hker
  obtain ⟨T, _, _, _, g, h, hgh⟩ := H _ φ
  -- In the flat algebra `T` the image of the universal relation is trivial.
  let y : Fin l → T := fun i ↦ g (π (MvPolynomial.X i))
  have hy : ∑ i, f i • y i = 0 := by
    have : g (π r) = 0 := by
      rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.mem_span_singleton_self r), map_zero]
    simpa [y, r] using this
  obtain ⟨k, a, z, hyz, ha⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero hy
  -- Mapping a trivialization in `T` to `S` along `h` trivializes the relation in `S`.
  refine ⟨k, a, h ∘ z, fun i ↦ ?_, ha⟩
  have hx : x i = h (y i) := by
    have hXi := DFunLike.congr_fun hgh (π (MvPolynomial.X i))
    rw [AlgHom.comp_apply] at hXi
    simp only [y, hXi]
    -- The goal is `x i = φ (π (X i))`, and `φ (π (X i))` is `aeval x (X i)` by definition of
    -- the quotient lift (`Ideal.Quotient.lift_mk` holds by `rfl`).
    exact (MvPolynomial.aeval_X x i).symm
  simp [hx, hyz i]

/-- A flat `R`-algebra `T` admitting an `R`-algebra map to a faithfully flat `R`-algebra is
faithfully flat: an ideal of `R` generating the unit ideal of `T` generates that of `S`. -/
theorem FaithfullyFlat.of_algHom {T : Type w} [CommRing T] [Algebra R T] [Module.Flat R T]
    [Module.FaithfullyFlat R S] (h : T →ₐ[R] S) : Module.FaithfullyFlat R T := by
  refine (Module.FaithfullyFlat.iff_flat_and_ideal_smul_eq_top R T).mpr
    ⟨inferInstance, fun I hI ↦ ?_⟩
  rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_eq_top_iff] at hI
  have hS : I.map (algebraMap R S) = ⊤ := by
    rw [← h.comp_algebraMap, ← Ideal.map_map, hI, Ideal.map_top]
  rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := S) I, hS, Ideal.comap_top]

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
  -- The universal such equation `∑ a Xₐ = 1` and the finitely presented algebra it cuts out.
  let r : MvPolynomial t R := ∑ a : t, MvPolynomial.C (a : R) * MvPolynomial.X a - 1
  let π := Ideal.Quotient.mkₐ R (Ideal.span {r})
  have : Algebra.FinitePresentation R (MvPolynomial t R ⧸ Ideal.span {r}) :=
    Algebra.FinitePresentation.quotient (Submodule.fg_span_singleton r)
  have hr : MvPolynomial.aeval c r = 0 := by
    simp only [r, map_sub, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, map_one]
    rw [sub_eq_zero, ← hc]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [smul_eq_mul, mul_comm]
  have hker : ∀ x ∈ Ideal.span {r}, MvPolynomial.aeval c x = 0 := fun x hx ↦ by
    obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    simp [hr]
  obtain ⟨T, _, _, _, g, -, -⟩ :=
    H _ (Ideal.Quotient.liftₐ (Ideal.span {r}) (MvPolynomial.aeval c) hker)
  -- In the faithfully flat algebra `T` the same equation shows that `I` generates the unit ideal.
  have hT : (1 : T) ∈ I.map (algebraMap R T) := by
    have hπ : π (∑ a : t, MvPolynomial.C (a : R) * MvPolynomial.X a) = π 1 := by
      rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq]
      exact Ideal.mem_span_singleton_self r
    have hsum : ∑ a : t, algebraMap R T a * g (π (MvPolynomial.X a)) = 1 := by
      have := congrArg g hπ
      simpa only [map_sum, map_mul, map_one, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
        using this
    rw [← hsum]
    exact sum_mem fun a _ ↦
      Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (htI a.property))
  rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := T) I, (Ideal.eq_top_iff_one _).mpr hT,
    Ideal.comap_top]

end Module
