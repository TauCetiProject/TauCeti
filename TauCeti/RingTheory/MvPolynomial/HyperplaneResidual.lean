/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Colon
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Algebra.MvPolynomial.Degrees
import TauCeti.Algebra.MvPolynomial.Rename
import TauCeti.Data.Fintype.Card.Embedding
import TauCeti.LinearAlgebra.Dimension.RankNullity
import TauCeti.RingTheory.Derivation.Ideal
import TauCeti.RingTheory.Ideal.Quotient.Colon

/-!
# Residual and trace of an ideal along a coordinate hyperplane

Let `H` be the hyperplane `X a = 0` of the affine space with coordinates `σ`, and let the injective
map `f : τ → σ` with range `{a}ᶜ` index the coordinates of `H`. For an ideal `I` of `R[σ]`, defining
a closed subscheme `Z`,

* the *residual* of `Z` along `H` is defined by the colon ideal `(I : X a)`, `I.colon {X a}`;
* the *trace* of `Z` on `H` is defined by the image `I.map (killCompl hf)` of `I` in the
  coordinate ring `R[τ]` of `H`, where `MvPolynomial.killCompl hf` sets `X a` to zero.

Multiplication by `X a` and restriction to `H` give the exact sequence

`0 → R[σ] ⧸ (I : X a) → R[σ] ⧸ I → R[τ] ⧸ I.map (killCompl hf) → 0`.

Over a field, in finitely many variables, write `V_d` for the polynomials of total degree at most
`d` and `h(I, d) = dim (V_d + I) / I` for the number of conditions that `Z` imposes on them.
Counting dimensions along the exact sequence gives the **Castelnuovo inequality**

`h(I.map (killCompl hf), d + 1) + h((I : X a), d) ≤ h(I, d + 1)`,

and equivalently a bound for the polynomials of degree at most `d + 1` in `I` by those of degree
at most `d + 1` in the trace ideal and those of degree at most `d` in the residual ideal. This is
the inductive step of the Horace method for bounding the number of conditions imposed by a
subscheme.

The residual and trace of a point and of a double point are computed here. A point `P` off `H`, in
the sense that `P a` is a unit, is its own residual and has empty trace, and so does its double. If
`P` lies on `H`, the double point at `P` has residual the reduced point `P` and trace the double
point at `P` in `H`.

## Main results

* `MvPolynomial.map_killCompl_ker_eval`, `MvPolynomial.map_killCompl_ker_eval_eq_top`: the trace
  of a point on `H`, and of a point off `H`.
* `MvPolynomial.colon_X_ker_eval_sq_of_apply_eq_zero`: the residual of a double point on `H`.
* `MvPolynomial.colon_X_ker_eval_pow_of_isUnit`: the residual of any power of the ideal of a point
  off `H`.
* `MvPolynomial.finrank_restrictTotalDegree_succ`: Pascal's rule for the dimensions of the spaces
  `V_d`.
* `MvPolynomial.finrank_map_mk_restrictTotalDegree_add_finrank_inf`: the number of conditions
  imposed by an ideal is the codimension in `V_d` of the space of polynomials in the ideal.
* `MvPolynomial.finrank_map_mk_map_killCompl_add_finrank_map_mk_colon_le`: the Castelnuovo
  inequality for the numbers of conditions.
* `MvPolynomial.finrank_restrictTotalDegree_inf_le`: the Castelnuovo inequality for the spaces of
  polynomials in the ideals.

## References

* M. C. Brambilla, G. Ottaviani, *On the Alexander–Hirschowitz theorem*, J. Pure Appl. Algebra
  212 (2008), no. 5, 1229–1251, §4.
-/

public section

namespace MvPolynomial

open Module

variable {σ τ R k : Type*} {f : τ → σ} (hf : Function.Injective f) {a : σ}

section Points

variable [CommSemiring R] {P : σ → R}

/-- The trace on the hyperplane `X a = 0` of a point of the hyperplane is that point: the ideal of
`P` maps onto the ideal of the restriction `P ∘ f` of `P` to the remaining coordinates. -/
theorem map_killCompl_ker_eval (ha : Set.range f = {a}ᶜ) (hP : P a = 0) :
    (RingHom.ker (eval P)).map (killCompl (R := R) hf) = RingHom.ker (eval (P ∘ f)) := by
  have hP' : ∀ b ∉ Set.range f, P b = 0 := by simp [ha, hP]
  refine le_antisymm (Ideal.map_le_iff_le_comap.2 fun p hp ↦ ?_) fun p hp ↦ ?_
  · rwa [Ideal.mem_comap, RingHom.mem_ker, RingHom.coe_coe, eval_comp_killCompl hf hP']
  · rw [← killCompl_rename_app hf p]
    exact Ideal.mem_map_of_mem _ (by rwa [RingHom.mem_ker, eval_rename])

/-- The residual along the hyperplane `X a = 0` of the double point at a point `P` of the
hyperplane is the reduced point `P`. -/
theorem colon_X_ker_eval_sq_of_apply_eq_zero (hP : P a = 0) :
    (RingHom.ker (eval P) ^ 2).colon {X a} = RingHom.ker (eval P) := by
  ext p
  rw [Submodule.mem_colon_singleton, smul_eq_mul]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · -- the derivative of `p * X a` in the direction `a` has value `p(P)` at `P`
    simpa [RingHom.mem_ker, Derivation.leibniz, hP] using (pderiv a).apply_mem_of_mem_sq h
  · rw [sq]
    exact Ideal.mul_mem_mul h (by simp [RingHom.mem_ker, hP])

end Points

section PointsOff

variable [CommRing R] {P : σ → R}

/-- The trace on the hyperplane `X a = 0` of a point off the hyperplane is empty. -/
theorem map_killCompl_ker_eval_eq_top (ha : a ∉ Set.range f) (hP : IsUnit (P a)) :
    (RingHom.ker (eval P)).map
      (killCompl (R := R) hf : MvPolynomial σ R →+* MvPolynomial τ R) = ⊤ := by
  refine Ideal.eq_top_of_isUnit_mem _
    (Ideal.mem_map_of_mem _ (x := C (P a) - X a) (by simp [RingHom.mem_ker])) ?_
  rw [RingHom.coe_coe, map_sub, killCompl_C, killCompl_X_of_notMem_range hf ha, sub_zero]
  exact hP.map C

/-- A point off the hyperplane `X a = 0`, with any multiplicity `n`, is its own residual along the
hyperplane. -/
theorem colon_X_ker_eval_pow_of_isUnit (hP : IsUnit (P a)) (n : ℕ) :
    (RingHom.ker (eval P) ^ n).colon {X a} = RingHom.ker (eval P) ^ n := by
  refine le_antisymm (fun p hp ↦ ?_) Ideal.le_colon
  rw [Submodule.mem_colon_singleton, smul_eq_mul] at hp
  -- `X a` is a unit modulo the ideal of `P`, hence modulo its powers
  have hcop : IsCoprime (Ideal.span {X a}) (RingHom.ker (eval P) ^ n) := by
    refine IsCoprime.pow_right (Ideal.isCoprime_iff_exists.2 ?_)
    obtain ⟨u, hu⟩ := hP.exists_left_inv
    exact ⟨C u * X a, Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _),
      1 - C u * X a, by simp [RingHom.mem_ker, hu], by ring⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := Ideal.isCoprime_iff_exists.1 hcop
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hx
  rw [← mul_one p, ← hxy, mul_add, mul_left_comm]
  exact add_mem (Ideal.mul_mem_left _ _ hp) (Ideal.mul_mem_left _ _ hy)

end PointsOff

section Castelnuovo

/-- **Pascal's rule for bounded-degree polynomials.** If `f : τ → σ` is injective with range
`{a}ᶜ`, the polynomials of total degree at most `d + 1` in the variables `σ` have the dimension of
those in the variables `τ` plus that of the polynomials of total degree at most `d` in the
variables `σ`. -/
theorem finrank_restrictTotalDegree_succ [CommSemiring R] [StrongRankCondition R] [Finite σ]
    (hf : Function.Injective f) (ha : Set.range f = {a}ᶜ) (d : ℕ) :
    finrank R (restrictTotalDegree σ R (d + 1)) =
      finrank R (restrictTotalDegree τ R (d + 1)) + finrank R (restrictTotalDegree σ R d) := by
  have : Finite τ := Finite.of_injective f hf
  cases nonempty_fintype σ
  cases nonempty_fintype τ
  rw [TauCeti.finrank_restrictTotalDegree, TauCeti.finrank_restrictTotalDegree,
    TauCeti.finrank_restrictTotalDegree,
    Fintype.card_eq_card_add_one_of_range_eq_compl_singleton hf ha, ← add_assoc (d + 1),
    Nat.choose_succ_succ', add_right_comm d 1, add_assoc d]

/-- Over a field `k` and in finitely many variables, the number of conditions that an ideal `I`
imposes on the polynomials of total degree at most `d`, that is, the dimension of their image in
`k[σ] ⧸ I`, plus the dimension of the space of those lying in `I`, is the dimension of the space of
all polynomials of total degree at most `d`. -/
theorem finrank_map_mk_restrictTotalDegree_add_finrank_inf [Field k] [Finite σ]
    (I : Ideal (MvPolynomial σ k)) (d : ℕ) :
    finrank k ((restrictTotalDegree σ k d).map (Ideal.Quotient.mkₐ k I).toLinearMap) +
      finrank k ↥(restrictTotalDegree σ k d ⊓ I.restrictScalars k) =
        finrank k (restrictTotalDegree σ k d) := by
  have hker : LinearMap.ker (Ideal.Quotient.mkₐ k I).toLinearMap = I.restrictScalars k := by
    ext p; simp [Ideal.Quotient.eq_zero_iff_mem]
  rw [← hker]
  exact LinearMap.finrank_map_add_finrank_inf_ker _ _

variable [Field k] [Finite σ] (ha : Set.range f = {a}ᶜ) (I : Ideal (MvPolynomial σ k)) (d : ℕ)
include ha

/-- **Castelnuovo inequality.** Let `I` be an ideal of `k[σ]`, for a field `k` and finite `σ`. The
number of conditions that the trace of `I` on the hyperplane `X a = 0` imposes on the polynomials
of total degree at most `d + 1` in the remaining variables, plus the number of conditions that the
residual ideal `(I : X a)` imposes on the polynomials of total degree at most `d`, is at most the
number of conditions that `I` imposes on the polynomials of total degree at most `d + 1`. -/
theorem finrank_map_mk_map_killCompl_add_finrank_map_mk_colon_le :
    finrank k ((restrictTotalDegree τ k (d + 1)).map
        (Ideal.Quotient.mkₐ k (I.map (killCompl (R := k) hf))).toLinearMap) +
      finrank k ((restrictTotalDegree σ k d).map
        (Ideal.Quotient.mkₐ k (I.colon {X a})).toLinearMap) ≤
      finrank k ((restrictTotalDegree σ k (d + 1)).map (Ideal.Quotient.mkₐ k I).toLinearMap) := by
  have hX (p) (hp : p ∈ restrictTotalDegree σ k d) : X a * p ∈ restrictTotalDegree σ k (d + 1) := by
    rw [add_comm]
    exact mul_mem_restrictTotalDegree
      ((mem_restrictTotalDegree _ _ _).2 (TauCeti.totalDegree_X_le a)) hp
  -- the trace of a polynomial in `I + (X a)` lies in the trace of `I`
  have hle : I ⊔ Ideal.span {X a} ≤ (I.map (killCompl (R := k) hf)).comap
      (killCompl (R := k) hf : MvPolynomial σ k →+* MvPolynomial τ k) := by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_sup, Ideal.map_span, Set.image_singleton,
      RingHom.coe_coe, killCompl_X_of_notMem_range hf (by simp [ha])]
    simp
  have htrace : finrank k ((restrictTotalDegree τ k (d + 1)).map
      (Ideal.Quotient.mkₐ k (I.map (killCompl (R := k) hf))).toLinearMap) ≤
      finrank k ((restrictTotalDegree σ k (d + 1)).map
        (Ideal.Quotient.mkₐ k (I ⊔ Ideal.span {X a})).toLinearMap) := by
    rw [← map_killCompl_restrictTotalDegree hf, ← Submodule.map_comp]
    have h₁ := finrank_map_mk_restrictTotalDegree_add_finrank_inf (I ⊔ Ideal.span {X a}) (d + 1)
    have h₂ := LinearMap.finrank_map_add_finrank_inf_ker
      ((Ideal.Quotient.mkₐ k (I.map (killCompl (R := k) hf))).toLinearMap ∘ₗ
        (killCompl hf).toLinearMap) (restrictTotalDegree σ k (d + 1))
    have h₃ := Submodule.finrank_mono (R := k) (inf_le_inf_left (restrictTotalDegree σ k (d + 1))
      (show (I ⊔ Ideal.span {X a}).restrictScalars k ≤ LinearMap.ker
        ((Ideal.Quotient.mkₐ k (I.map (killCompl (R := k) hf))).toLinearMap ∘ₗ
          (killCompl hf).toLinearMap) from
        fun p hp ↦ by simpa [Ideal.Quotient.eq_zero_iff_mem] using hle hp))
    omega
  exact (Nat.add_le_add_right htrace _).trans
    (TauCeti.ColonQuotient.finrank_map_sup_span_singleton_add_finrank_map_colon_le (I := I) hX)

include hf in
/-- **Castelnuovo inequality**, for the polynomials in the ideals. Let `I` be an ideal of `k[σ]`,
for a field `k` and finite `σ`. The space of polynomials of total degree at most `d + 1` in `I` has
dimension at most that of the polynomials of total degree at most `d + 1` in the trace of `I` on the
hyperplane `X a = 0`, plus that of the polynomials of total degree at most `d` in the residual ideal
`(I : X a)`. -/
theorem finrank_restrictTotalDegree_inf_le :
    finrank k ↥(restrictTotalDegree σ k (d + 1) ⊓ I.restrictScalars k) ≤
      finrank k ↥(restrictTotalDegree τ k (d + 1) ⊓
        (I.map (killCompl (R := k) hf)).restrictScalars k) +
      finrank k ↥(restrictTotalDegree σ k d ⊓ (I.colon {X a}).restrictScalars k) := by
  have : Finite τ := Finite.of_injective f hf
  have h₁ := finrank_map_mk_map_killCompl_add_finrank_map_mk_colon_le hf ha I d
  have h₂ := finrank_restrictTotalDegree_succ (R := k) hf ha d
  have h₃ := finrank_map_mk_restrictTotalDegree_add_finrank_inf I (d + 1)
  have h₄ := finrank_map_mk_restrictTotalDegree_add_finrank_inf
    (I.map (killCompl (R := k) hf : MvPolynomial σ k →+* MvPolynomial τ k)) (d + 1)
  have h₅ := finrank_map_mk_restrictTotalDegree_add_finrank_inf (I.colon {X a}) d
  omega

end Castelnuovo

end MvPolynomial
