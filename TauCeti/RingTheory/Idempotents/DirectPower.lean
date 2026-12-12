/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Idempotents.Primitive.Basic

/-!
# A principal left ideal as a finite direct power of another

Let `A` be a semiring, `f` an idempotent of `A` and `ι` a finite type. Suppose given elements
`gₐ ∈ Af` and `tₐ ∈ Ae`, for `a : ι`, with

* `tₐ g_b = δ_(ab) f` for all `a`, `b`, and
* `∑ₐ gₐ tₐ = e`.

Then `e` is idempotent, and `TauCeti.piSpanSingletonLinearEquiv` identifies the left ideal `Ae`
with the direct power `(Af)^ι`, by `x ↦ (x gₐ)ₐ`, with inverse `(hₐ)ₐ ↦ ∑ₐ hₐ tₐ`. Equivalently,
`e` is the sum of the orthogonal idempotents `gₐ tₐ`, each equivalent to `f`.

Conversely, every isomorphism of left `A`-modules `Ae ≃ (Af)^ι` between left ideals of
idempotents is of this form (`TauCeti.exists_mul_eq_ite_and_sum_mul_eq_of_linearEquiv`): `gₐ` is
the `a`-th component of the image of `e`, and `tₐ` is the preimage of `f` placed in position `a`.
This turns an abstract decomposition of a regular module into elements, which then transport
along ring homomorphisms; this is how the decomposition of a nilHecke algebra into divided
powers passes to the quiver Hecke algebras containing it as a corner.

The case of a single summand is the classical criterion `Ae ≅ Af` iff `e = gt`, `f = tg` for
some `g ∈ eAf`, `t ∈ fAe` (Lam, Proposition 21.20).

## References

* T. Y. Lam, *A First Course in Noncommutative Rings*, 2nd ed., GTM 131, Springer (2001), §21.
-/

public section

namespace TauCeti

variable {A : Type*} [Semiring A] {ι : Type*} [Fintype ι] [DecidableEq ι] {e f : A}
  {g t : ι → A}

section OfElements

variable (hg : ∀ a, g a * f = g a) (htg : ∀ a b, t a * g b = if a = b then f else 0)
  (hgt : ∑ a, g a * t a = e)

include hg htg hgt in
/-- If `∑ₐ gₐ tₐ = e`, with `gₐ f = gₐ` and `tₐ g_b = δ_(ab) f`, then `e` is idempotent. -/
theorem isIdempotentElem_of_sum_mul_eq : IsIdempotentElem e := by
  have hab (a b : ι) : g a * t a * (g b * t b) = if a = b then g a * t a else 0 := by
    rw [mul_assoc, ← mul_assoc (t a), htg]
    split_ifs with h
    · subst h; rw [← mul_assoc, hg]
    · simp
  rw [IsIdempotentElem, ← hgt, Finset.sum_mul_sum]
  simp [hab]

variable (ht : ∀ a, t a * e = t a) (hf : IsIdempotentElem f)

include hg htg hgt ht hf in
/-- **Splitting `Ae` as `(Af)^ι`.** Given `gₐ ∈ Af` and `tₐ ∈ Ae` with `tₐ g_b = δ_(ab) f` and
`∑ₐ gₐ tₐ = e`, the map `x ↦ (x gₐ)ₐ` is an isomorphism of left modules `Ae ≃ (Af)^ι`, with
inverse `(hₐ)ₐ ↦ ∑ₐ hₐ tₐ`. -/
def piSpanSingletonLinearEquiv :
    (Ideal.span {e} : Ideal A) ≃ₗ[A] (ι → (Ideal.span {f} : Ideal A)) where
  toFun x a := ⟨x * g a, (mem_span_singleton_iff_mul_eq_self hf).2 (by rw [mul_assoc, hg])⟩
  map_add' x x' := funext fun a => Subtype.ext (by simp [add_mul])
  map_smul' c x := funext fun a => Subtype.ext (by simp [mul_assoc])
  invFun h := ⟨∑ a, h a * t a, Submodule.sum_mem _ fun a _ =>
    Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton'.2 ⟨t a, ht a⟩)⟩
  left_inv x := by
    have hx := (mem_span_singleton_iff_mul_eq_self
      (isIdempotentElem_of_sum_mul_eq hg htg hgt)).1 x.property
    ext
    simp [mul_assoc, ← Finset.mul_sum, hgt, hx]
  right_inv h := by
    funext a
    ext
    simp only [Finset.sum_mul, mul_assoc, htg, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    exact (mem_span_singleton_iff_mul_eq_self hf).1 (h a).property

@[simp]
theorem coe_piSpanSingletonLinearEquiv_apply (x : (Ideal.span {e} : Ideal A)) (a : ι) :
    (piSpanSingletonLinearEquiv hg htg hgt ht hf x a : A) = (x : A) * g a :=
  (rfl)

@[simp]
theorem coe_piSpanSingletonLinearEquiv_symm_apply (h : ι → (Ideal.span {f} : Ideal A)) :
    ((piSpanSingletonLinearEquiv hg htg hgt ht hf).symm h : A) = ∑ a, (h a : A) * t a :=
  (rfl)

end OfElements

section OfLinearEquiv

variable (φ : (Ideal.span {e} : Ideal A) ≃ₗ[A] (ι → (Ideal.span {f} : Ideal A)))

omit [Fintype ι] in
/-- For an isomorphism `φ : Ae ≃ (Af)^ι`, the preimage `tₐ` of `f` in position `a` and the
components `g_b` of `φ e` satisfy `tₐ g_b = δ_(ab) f`. -/
theorem coe_symm_single_mul_coe_apply_eq_ite (he : IsIdempotentElem e) (a b : ι) :
    (φ.symm (Pi.single a (spanSingletonGenerator f)) : A) * (φ (spanSingletonGenerator e) b : A) =
      if a = b then f else 0 := by
  -- `tₐ • e = tₐ` as elements of `Ae`, so `φ (tₐ • e) = Pi.single a f`.
  have h := congrArg (fun z => (z b : A))
    (show φ ((φ.symm (Pi.single a (spanSingletonGenerator f)) : A) • spanSingletonGenerator e) =
        Pi.single a (spanSingletonGenerator f) by
      rw [smul_spanSingletonGenerator he, LinearEquiv.apply_symm_apply])
  simpa [Pi.single_apply, eq_comm, apply_ite Subtype.val] using h

/-- For an isomorphism `φ : Ae ≃ (Af)^ι`, the components `gₐ` of `φ e` and the preimages `tₐ`
of `f` in position `a` satisfy `∑ₐ gₐ tₐ = e`. -/
theorem sum_coe_apply_mul_coe_symm_single_eq (hf : IsIdempotentElem f) :
    ∑ a, (φ (spanSingletonGenerator e) a : A) *
      (φ.symm (Pi.single a (spanSingletonGenerator f)) : A) = e := by
  -- `φ e = ∑ₐ gₐ • Pi.single a f`.
  have hφe : φ (spanSingletonGenerator e) =
      ∑ a, (φ (spanSingletonGenerator e) a : A) • Pi.single a (spanSingletonGenerator f) := by
    conv_lhs => rw [← Finset.univ_sum_single (φ (spanSingletonGenerator e))]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Pi.single_smul, smul_spanSingletonGenerator hf]
  have h := congrArg (Subtype.val : _ → A) (φ.symm_apply_apply (spanSingletonGenerator e))
  rw [hφe, map_sum] at h
  simpa only [map_smul, Submodule.coe_sum, Submodule.coe_smul, smul_eq_mul,
    coe_spanSingletonGenerator] using h

end OfLinearEquiv

/-- **Every isomorphism `Ae ≃ (Af)^ι` comes from elements.** For idempotents `e` and `f`, an
isomorphism of left modules `Ae ≃ (Af)^ι` yields `gₐ ∈ Af` and `tₐ ∈ Ae` with
`tₐ g_b = δ_(ab) f` and `∑ₐ gₐ tₐ = e`: the `gₐ` are the components of the image of `e`, and
`tₐ` is the preimage of `f` in position `a`
(`TauCeti.coe_symm_single_mul_coe_apply_eq_ite`, `TauCeti.sum_coe_apply_mul_coe_symm_single_eq`).
-/
theorem exists_mul_eq_ite_and_sum_mul_eq_of_linearEquiv (he : IsIdempotentElem e)
    (hf : IsIdempotentElem f)
    (φ : (Ideal.span {e} : Ideal A) ≃ₗ[A] (ι → (Ideal.span {f} : Ideal A))) :
    ∃ g t : ι → A, (∀ a, g a * f = g a) ∧ (∀ a, t a * e = t a) ∧
      (∀ a b, t a * g b = if a = b then f else 0) ∧ ∑ a, g a * t a = e :=
  ⟨fun a => φ (spanSingletonGenerator e) a,
    fun a => φ.symm (Pi.single a (spanSingletonGenerator f)),
    fun a => (mem_span_singleton_iff_mul_eq_self hf).1 (φ _ a).property,
    fun _ => (mem_span_singleton_iff_mul_eq_self he).1 (φ.symm _).property,
    coe_symm_single_mul_coe_apply_eq_ite φ he, sum_coe_apply_mul_coe_symm_single_eq φ hf⟩

end TauCeti
