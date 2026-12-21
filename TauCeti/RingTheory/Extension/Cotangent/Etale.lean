/-
Copyright (c) 2026 GromovWitten Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude, Codex
-/
module

public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.OrzechProperty
public import Mathlib.RingTheory.Smooth.Basic

/-!
# Étale slices of formally smooth algebras

A quotient of a formally smooth algebra is formally étale if the differentials of the
defining equations form a basis of the base-changed module of Kähler differentials.
For a finite family, it suffices that the differentials generate and that this module is
free on an index set of the same cardinality. These are the affine criteria used in
[Stacks, Theorem 101.21.6](https://stacks.math.columbia.edu/tag/06N3).

Adapted from Claude, GromovWitten, `GromovWitten/AlgebraicGeometry/Stacks/EtaleSlice.lean`,
[commit f27f369](https://github.com/Paul-Lez/GromovWitten/blob/f27f369076556f42df6f09bb02cdd802fc0bfa2f/GromovWitten/AlgebraicGeometry/Stacks/EtaleSlice.lean)
(Apache 2.0).
-/

public section

open TensorProduct KaehlerDifferential

namespace Algebra.Extension

universe u v w

variable {A : Type u} {C : Type v} [CommRing A] [CommRing C] [Algebra A C]
variable (P : Extension.{w} A C)

/-- A formally smooth presentation presents a formally étale algebra exactly when its
cotangent complex is bijective. -/
theorem formallyEtale_iff_bijective_cotangentComplex [FormallySmooth A P.Ring] :
    FormallyEtale A C ↔ Function.Bijective P.cotangentComplex := by
  refine ⟨fun h ↦ ?_, fun hbij ↦ ?_⟩
  · have : FormallyEtale A C := h
    refine ⟨P.cotangentComplex_injective_iff.mpr inferInstance, ?_⟩
    intro x
    exact (P.exact_cotangentComplex_toKaehler x).mp (Subsingleton.elim _ _)
  have hSmooth : FormallySmooth A C := by
    rw [P.formallySmooth_iff_split_injection]
    exact ⟨(LinearEquiv.ofBijective P.cotangentComplex hbij).symm.toLinearMap, by
      ext x
      simp⟩
  have hUnram : FormallyUnramified A C := by
    constructor
    have hzero (x : Ω[C⁄A]) : x = 0 := by
      obtain ⟨y, rfl⟩ := P.toKaehler_surjective x
      obtain ⟨z, rfl⟩ := hbij.2 y
      exact P.exact_cotangentComplex_toKaehler.apply_apply_eq_zero z
    exact ⟨fun x y ↦ (hzero x).trans (hzero y).symm⟩
  exact FormallyEtale.of_formallyUnramified_and_formallySmooth

/-- If the differentials of generators of the kernel of a formally smooth extension form
a basis of its relative cotangent space, the quotient is formally étale. -/
theorem formallyEtale_of_span_eq_ker_of_basis_D [FormallySmooth A P.Ring] {ι : Type*}
    (b : ι → P.Ring) (hker : Ideal.span (Set.range b) = P.ker)
    (bas : Module.Basis ι C P.CotangentSpace)
    (hbas : ∀ i, bas i = (1 : C) ⊗ₜ[P.Ring] D A P.Ring (b i)) :
    FormallyEtale A C := by
  let s : P.CotangentSpace →ₗ[C] P.Cotangent := bas.constr C fun i ↦
    Extension.Cotangent.mk ⟨b i, hker.le (Ideal.subset_span ⟨i, rfl⟩)⟩
  have hs : Function.Surjective s := by
    rw [← LinearMap.range_eq_top, Module.Basis.constr_range]
    exact Extension.Cotangent.span_eq_top_of_span_eq_ker b hker
  have hright : P.cotangentComplex ∘ₗ s = LinearMap.id := by
    apply bas.ext
    intro i
    simp [s, ← hbas]
  have hsection : Function.LeftInverse P.cotangentComplex s := DFunLike.congr_fun hright
  have hbij : Function.Bijective P.cotangentComplex :=
    ⟨(hsection.rightInverse_of_surjective hs).injective, hsection.surjective⟩
  exact P.formallyEtale_iff_bijective_cotangentComplex.mpr hbij

/-- In a formally smooth extension, a finite family of defining equations cuts out a formally
étale quotient if their differentials generate a free cotangent space of the same rank. -/
theorem formallyEtale_of_span_eq_ker_of_span_D_eq_top [FormallySmooth A P.Ring] {ι : Type*}
    [Finite ι]
    (b : ι → P.Ring) (hker : Ideal.span (Set.range b) = P.ker)
    (bas : Module.Basis ι C P.CotangentSpace)
    (hspan : Submodule.span C
      (Set.range fun i ↦ (1 : C) ⊗ₜ[P.Ring] D A P.Ring (b i)) = ⊤) :
    FormallyEtale A C := by
  let f := bas.constr C fun i ↦ (1 : C) ⊗ₜ[P.Ring] D A P.Ring (b i)
  have hfin : Module.Finite C P.CotangentSpace := Module.Finite.of_basis bas
  have hsurj : Function.Surjective f := by
    rw [← LinearMap.range_eq_top, Module.Basis.constr_range]
    exact hspan
  let e := LinearEquiv.ofBijective f (OrzechProperty.bijective_of_surjective_endomorphism _ hsurj)
  exact P.formallyEtale_of_span_eq_ker_of_basis_D b hker (bas.map e) fun i ↦ by
    simp [e, f]

end Algebra.Extension
