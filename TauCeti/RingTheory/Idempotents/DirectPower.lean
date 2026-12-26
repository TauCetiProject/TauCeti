/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Idempotents.Module

/-!
# A principal left ideal as a finite direct power of another

Let `A` be a semiring and `ι` a finite type. Suppose given elements
`gₐ` satisfying `gₐ f = gₐ` and elements `tₐ`, for `a : ι`, with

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

The same elements split every left `A`-module `M`: `TauCeti.smulTopPiLinearEquiv` identifies the
piece `e • M` with `(f • M)^ι`, by `x ↦ (tₐ x)ₐ`, with inverse `(yₐ)ₐ ↦ ∑ₐ gₐ yₐ`. This is the
form in which a decomposition of an idempotent passes to the functors `M ↦ eM` cutting out a
piece of a module.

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

omit [Fintype ι] in
include hg htg in
private theorem isIdempotentElem_of_mul_eq_ite (a : ι) : IsIdempotentElem f := by
  have ha : t a * g a = f := by simp [htg]
  calc f * f = t a * (g a * f) := by rw [← mul_assoc, ha]
    _ = f := by rw [hg, ha]

include htg hgt in
private theorem mul_eq_mul_of_mul_eq_ite (a : ι) : t a * e = f * t a := by
  rw [← hgt, Finset.mul_sum]
  simp only [← mul_assoc, htg, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

variable (ht : ∀ a, t a * e = t a)

include htg hgt ht in
/-- Each `tₐ` lies in `fA`. -/
theorem mul_eq_self_of_mul_eq_ite (a : ι) : f * t a = t a := by
  exact (mul_eq_mul_of_mul_eq_ite htg hgt a).symm.trans (ht a)

include hg htg hgt in
/-- Each `gₐ` lies in `eA`. -/
theorem mul_eq_self_of_sum_mul_eq (a : ι) : e * g a = g a := by
  rw [← hgt, Finset.sum_mul]
  simp only [mul_assoc, htg, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hg]

include htg hgt in
/-- Each `gₐ` lies in `Af`, provided that `e` fixes it on the left. This is the column counterpart
of `mul_eq_self_of_mul_eq_ite`. -/
theorem mul_eq_left_of_mul_eq_ite (heg : ∀ a, e * g a = g a) (a : ι) : g a * f = g a := by
  conv_rhs => rw [← heg a, ← hgt, Finset.sum_mul]
  simp [mul_assoc, htg]

include hg htg hgt in
/-- **Splitting `Ae` as `(Af)^ι`.** Given `gₐ f = gₐ` and `tₐ g_b = δ_(ab) f` and
`∑ₐ gₐ tₐ = e`, the map `x ↦ (x gₐ)ₐ` is an isomorphism of left modules `Ae ≃ (Af)^ι`, with
inverse `(hₐ)ₐ ↦ ∑ₐ hₐ tₐ`. -/
def piSpanSingletonLinearEquiv :
    (Ideal.span {e} : Ideal A) ≃ₗ[A] (ι → (Ideal.span {f} : Ideal A)) :=
  (LinearEquiv.funUnique Unit A _).symm.trans <|
    piSpanSingletonLinearEquivOfMatrix (e := fun _ : Unit => e) (f := fun _ => f)
      (u := fun _ a => g a) (v := fun a _ => t a)
      (fun _ => isIdempotentElem_of_sum_mul_eq hg htg hgt)
      (isIdempotentElem_of_mul_eq_ite hg htg)
      (fun _ _ => by simpa using hgt) (fun a b => by simpa using htg a b)

@[simp]
theorem coe_piSpanSingletonLinearEquiv_apply (x : (Ideal.span {e} : Ideal A)) (a : ι) :
    (piSpanSingletonLinearEquiv hg htg hgt x a : A) = (x : A) * g a := by
  rw [piSpanSingletonLinearEquiv, LinearEquiv.trans_apply]
  exact (coe_piSpanSingletonLinearEquivOfMatrix_apply _ _ _ _ _ a).trans (by simp)

@[simp]
theorem coe_piSpanSingletonLinearEquiv_symm_apply (h : ι → (Ideal.span {f} : Ideal A)) :
    ((piSpanSingletonLinearEquiv hg htg hgt).symm h : A) = ∑ a, (h a : A) * t a := by
  rw [piSpanSingletonLinearEquiv, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
    LinearEquiv.symm_symm, LinearEquiv.funUnique_apply]
  exact coe_piSpanSingletonLinearEquivOfMatrix_symm_apply _ _ _ _ h _

section Module

open scoped Pointwise

variable {S M : Type*} [Semiring S] [AddCommMonoid M] [Module A M] [Module S M]
  [SMulCommClass A S M]

include hg htg hgt in
/-- **Splitting `eM` as `(fM)^ι`.** Given `gₐ f = gₐ` and `tₐ g_b = δ_(ab) f` and
`∑ₐ gₐ tₐ = e`, the map `x ↦ (tₐ x)ₐ` is an isomorphism `e • M ≃ (f • M)^ι` for every left
`A`-module `M`, with inverse `(yₐ)ₐ ↦ ∑ₐ gₐ yₐ`. It is linear over every ring `S` whose action
on `M` commutes with that of `A`. -/
def smulTopPiLinearEquiv :
    ↥(e • (⊤ : Submodule S M)) ≃ₗ[S] (ι → ↥(f • (⊤ : Submodule S M))) where
  toFun x a := ⟨t a • (x : M),
    by
      obtain ⟨y, -, hy⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp x.property
      rw [← hy, ← mul_smul, mul_eq_mul_of_mul_eq_ite htg hgt, mul_smul]
      exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨_, Submodule.mem_top, rfl⟩⟩
  map_add' x x' := funext fun a => Subtype.ext (smul_add _ _ _)
  map_smul' c x := funext fun a => Subtype.ext (smul_comm _ _ _)
  invFun y := ⟨∑ a, g a • (y a : M), Submodule.sum_mem _ fun a _ =>
    smul_mem_smul_top_of_mul_eq_self (mul_eq_self_of_sum_mul_eq hg htg hgt a) _⟩
  left_inv x := by
    ext
    simp only [smul_smul, ← Finset.sum_smul, hgt,
      (isIdempotentElem_of_sum_mul_eq hg htg hgt).smul_eq_self_of_mem_smul_top x.property]
  right_inv y := by
    funext a
    ext
    simp only [Finset.smul_sum, smul_smul, htg, ite_smul, zero_smul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    exact (isIdempotentElem_of_mul_eq_ite hg htg a).smul_eq_self_of_mem_smul_top (y a).property

@[simp]
theorem coe_smulTopPiLinearEquiv_apply (x : ↥(e • (⊤ : Submodule S M))) (a : ι) :
    (smulTopPiLinearEquiv hg htg hgt x a : M) = t a • (x : M) :=
  (rfl)

@[simp]
theorem coe_smulTopPiLinearEquiv_symm_apply (y : ι → ↥(f • (⊤ : Submodule S M))) :
    ((smulTopPiLinearEquiv hg htg hgt).symm y : M) = ∑ a, g a • (y a : M) :=
  (rfl)

end Module

end OfElements

section OfLinearEquiv

variable (φ : (Ideal.span {e} : Ideal A) ≃ₗ[A] (ι → (Ideal.span {f} : Ideal A)))

omit [Fintype ι] in
/-- For an isomorphism `φ : Ae ≃ (Af)^ι`, the preimage `tₐ` of `f` in position `a` and the
components `g_b` of `φ e` satisfy `tₐ g_b = δ_(ab) f`. -/
theorem coe_symm_single_mul_coe_apply_eq_ite (he : IsIdempotentElem e) (a b : ι) :
    (φ.symm (Pi.single a (spanSingletonGenerator f)) : A) * (φ (spanSingletonGenerator e) b : A) =
      if a = b then f else 0 := by
  -- The `b`-th component of `φ` is right multiplication by `g_b`.
  have h := coe_apply_eq_mul_apply_generator he ((LinearMap.proj b).comp φ.toLinearMap)
    (φ.symm (Pi.single a (spanSingletonGenerator f)))
  simpa [Pi.single_apply, eq_comm, apply_ite Subtype.val] using h.symm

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
