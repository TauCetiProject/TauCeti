/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.FinitePresentation

/-!
# Lifting polynomial solutions along factorizations of finitely presented algebras

Let `S` be an `R`-algebra such that every `R`-algebra map from a finitely presented `R`-algebra to
`S` factors through an `R`-algebra with some property `P`. A solution `x : ι → S` of a polynomial
equation `r = 0` in finitely many variables defines the map `R[Xᵢ : i ∈ ι] ⧸ (r) → S` sending `Xᵢ`
to `xᵢ`, out of a finitely presented algebra. Factoring it through some `T` with `P` gives a
solution `y : ι → T` of `r = 0` mapping to `x`
(`MvPolynomial.exists_aeval_eq_zero_of_forall_exists_algHom_factorization`).

This is how criteria for ind-objects, such as flatness of an algebra all of whose maps from finitely
presented algebras factor through flat algebras, reduce to finitely many elements at a time.
-/

public section

universe u u' v w

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

namespace MvPolynomial

/-- If every `R`-algebra map from a finitely presented `R`-algebra to `S` factors through an
`R`-algebra with property `P`, then every solution `x : ι → S` of a polynomial equation `r = 0` in
finitely many variables is the image, under an `R`-algebra map `h : T →ₐ[R] S`, of a solution
`y : ι → T` of `r = 0` in an `R`-algebra `T` with property `P`. -/
theorem exists_aeval_eq_zero_of_forall_exists_algHom_factorization {ι : Type u'}
    [Finite ι] (P : ∀ (T : Type w) [CommRing T] [Algebra R T], Prop)
    (H : ∀ (B : Type (max u u')) [CommRing B] [Algebra R B] [Algebra.FinitePresentation R B]
      (f : B →ₐ[R] S), ∃ (T : Type w) (_ : CommRing T) (_ : Algebra R T), P T ∧
        ∃ (g : B →ₐ[R] T) (h : T →ₐ[R] S), h.comp g = f)
    (r : MvPolynomial ι R) (x : ι → S) (hr : aeval x r = 0) :
    ∃ (T : Type w) (_ : CommRing T) (_ : Algebra R T), P T ∧ ∃ (y : ι → T) (h : T →ₐ[R] S),
      aeval y r = 0 ∧ ∀ i, h (y i) = x i := by
  -- `x` defines a map out of the finitely presented `R[Xᵢ] ⧸ (r)`; factor it through `T`.
  let π := Ideal.Quotient.mkₐ R (Ideal.span {r})
  have : Algebra.FinitePresentation R (MvPolynomial ι R ⧸ Ideal.span {r}) :=
    Algebra.FinitePresentation.quotient (Submodule.fg_span_singleton r)
  have hker : ∀ a ∈ Ideal.span {r}, aeval x a = 0 := fun a ha ↦ by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    simp [hr]
  obtain ⟨T, _, _, hT, g, h, hgh⟩ :=
    H _ (Ideal.Quotient.liftₐ (Ideal.span {r}) (aeval x) hker)
  -- The images `yᵢ ∈ T` of the `Xᵢ` map to the `xᵢ` and satisfy `r`, as `r` is `0` in the quotient.
  have hhgπ : (h.comp g).comp π = aeval x := hgh ▸ Ideal.Quotient.liftₐ_comp _ _ _
  refine ⟨T, inferInstance, inferInstance, hT, fun i ↦ g (π (X i)), h, ?_,
    fun i ↦ by simpa using DFunLike.congr_fun hhgπ (X i)⟩
  have hgπ : g.comp π = aeval fun i ↦ g (π (X i)) :=
    algHom_ext fun i ↦ by simp
  rw [← hgπ, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self r), map_zero]

end MvPolynomial
