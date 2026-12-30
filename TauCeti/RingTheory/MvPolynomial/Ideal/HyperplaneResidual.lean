/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Colon
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import TauCeti.RingTheory.MvPolynomial.DoublePoint
public import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Algebra.MvPolynomial.Degrees
import TauCeti.Algebra.MvPolynomial.Rename
import TauCeti.RingTheory.Derivation.Ideal
import TauCeti.RingTheory.Ideal.Maps
import TauCeti.RingTheory.Ideal.Quotient.Colon
import TauCeti.RingTheory.Ideal.Quotient.Coprime
import TauCeti.RingTheory.Ideal.Quotient.Finrank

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
point at `P` in `H`. Double points at a family of points on and off `H`, repetitions allowed, are
treated in the same way. The computations of traces and the first Castelnuovo inequality hold more
generally for a coordinate subspace contained in `H`, that is, for an injective `f` whose range does
not contain `a`. For the trace of double points on such a subspace, the points off it need not lie
off a common hyperplane: each needs a unit among its coordinates outside the range of `f`.

## Main results

* `MvPolynomial.map_killCompl_ker_eval`, `MvPolynomial.map_killCompl_ker_eval_eq_top`: the trace
  of a point on `H`, or on a smaller coordinate subspace, and of a point off `H`.
* `MvPolynomial.colon_X_ker_eval_sq_of_apply_eq_zero`: the residual of a double point on `H`.
* `MvPolynomial.colon_X_ker_eval_pow_of_isUnit`: the residual of any power of the ideal of a point
  off `H`.
* `MvPolynomial.colon_X_iInf_ker_eval_sq`: the residual of the intersection of the squared ideals of
  a family of points on and off `H`.
* `TauCeti.map_killCompl_doubleIdeal_sumElim`: the trace of double points at points on and off a
  coordinate subspace consists of the double points of the subspace at the points on it.
* `TauCeti.colon_X_doubleIdeal_sumElim`: their residual consists of the reduced points on `H` and
  the double points off it.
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

/-- The trace of a point on a coordinate subspace containing it is that point: if the coordinates of
`P` outside the range of `f` vanish, the ideal of `P` maps onto the ideal of the restriction `P ∘ f`
of `P` to the remaining coordinates. -/
theorem map_killCompl_ker_eval (hP : ∀ b ∉ Set.range f, P b = 0) :
    (RingHom.ker (eval P)).map (killCompl (R := R) hf) = RingHom.ker (eval (P ∘ f)) := by
  refine le_antisymm (Ideal.map_le_iff_le_comap.2 fun p hp ↦ ?_) fun p hp ↦ ?_
  · rwa [Ideal.mem_comap, RingHom.mem_ker, RingHom.coe_coe, eval_comp_killCompl hf hP]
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
  -- `X a` is a unit modulo the ideal of `P`, hence modulo its powers
  have hcop : IsCoprime (Ideal.span {X a}) (RingHom.ker (eval P) ^ n) := by
    refine IsCoprime.pow_right (Ideal.isCoprime_iff_exists.2 ?_)
    obtain ⟨u, hu⟩ := hP.exists_left_inv
    exact ⟨C u * X a, Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _),
      1 - C u * X a, by simp [RingHom.mem_ker, hu], by ring⟩
  have hunit := Ideal.Quotient.isUnit_mk_iff.2 hcop.sup_eq
  exact ((isSMulRegular_algebraMap_iff (MvPolynomial σ R ⧸ RingHom.ker (eval P) ^ n)).1
    (hunit.isSMulRegular _)).colon_singleton_eq

/-- The residual along the hyperplane `X a = 0` of the intersection of the squared ideals of points
`P i` on the hyperplane and `Q j` off it is the intersection of the ideals of the `P i` and the
squared ideals of the `Q j`. The families may be infinite and may contain repeated points. -/
theorem colon_X_iInf_ker_eval_sq {ι κ : Type*} {P : ι → σ → R} {Q : κ → σ → R}
    (hP : ∀ i, P i a = 0) (hQ : ∀ j, IsUnit (Q j a)) :
    (⨅ z, RingHom.ker (eval (Sum.elim P Q z)) ^ 2).colon {X a} =
      (⨅ i, RingHom.ker (eval (P i))) ⊓ ⨅ j, RingHom.ker (eval (Q j)) ^ 2 := by
  rw [iInf_sum, Submodule.inf_colon, Submodule.iInf_colon, Submodule.iInf_colon]
  congr 1
  · exact iInf_congr fun i ↦ colon_X_ker_eval_sq_of_apply_eq_zero (hP i)
  · exact iInf_congr fun j ↦ colon_X_ker_eval_pow_of_isUnit (hQ j) 2

end PointsOff

section Castelnuovo

variable [Field k] [Finite σ] (I : Ideal (MvPolynomial σ k)) (d : ℕ)

/-- **Castelnuovo inequality.** Let `I` be an ideal of `k[σ]`, for a field `k` and finite `σ`, and
let `L` be the coordinate subspace on which the variables outside the range of `f` vanish, contained
in the hyperplane `X a = 0`. The number of conditions that the trace of `I` on `L` imposes on the
polynomials of total degree at most `d + 1` in the variables of `L`, plus the number of conditions
that the residual ideal `(I : X a)` imposes on the polynomials of total degree at most `d`, is at
most the number of conditions that `I` imposes on the polynomials of total degree at most
`d + 1`. -/
theorem finrank_map_mk_map_killCompl_add_finrank_map_mk_colon_le (ha : a ∉ Set.range f) :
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
      (killCompl (R := k) hf : MvPolynomial σ k →+* MvPolynomial τ k) :=
    Ideal.map_le_iff_le_comap.1 (Ideal.map_sup_span_of_forall_eq_zero _ I
      (by simpa using killCompl_X_of_notMem_range hf ha)).le
  have htrace : finrank k ((restrictTotalDegree τ k (d + 1)).map
      (Ideal.Quotient.mkₐ k (I.map (killCompl (R := k) hf))).toLinearMap) ≤
      finrank k ((restrictTotalDegree σ k (d + 1)).map
        (Ideal.Quotient.mkₐ k (I ⊔ Ideal.span {X a})).toLinearMap) := by
    rw [← map_killCompl_restrictTotalDegree hf, ← Submodule.map_comp, ← AlgHom.comp_toLinearMap,
      ← Ideal.quotient_map_comp_mkₐ (R₁ := k) (I := I ⊔ Ideal.span {X a}) _ _ hle,
      AlgHom.comp_toLinearMap, Submodule.map_comp]
    exact Submodule.finrank_map_le _ _
  exact (Nat.add_le_add_right htrace _).trans
    (TauCeti.ColonQuotient.finrank_map_sup_span_singleton_add_finrank_map_colon_le (I := I) hX)

include hf in
/-- **Castelnuovo inequality**, for the polynomials in the ideals. Let `I` be an ideal of `k[σ]`,
for a field `k` and finite `σ`. The space of polynomials of total degree at most `d + 1` in `I` has
dimension at most that of the polynomials of total degree at most `d + 1` in the trace of `I` on the
hyperplane `X a = 0`, plus that of the polynomials of total degree at most `d` in the residual ideal
`(I : X a)`. -/
theorem finrank_restrictTotalDegree_inf_le (ha : Set.range f = {a}ᶜ) :
    finrank k ↥(restrictTotalDegree σ k (d + 1) ⊓ I.restrictScalars k) ≤
      finrank k ↥(restrictTotalDegree τ k (d + 1) ⊓
        (I.map (killCompl (R := k) hf)).restrictScalars k) +
      finrank k ↥(restrictTotalDegree σ k d ⊓ (I.colon {X a}).restrictScalars k) := by
  have : Finite τ := Finite.of_injective f hf
  have h₁ := finrank_map_mk_map_killCompl_add_finrank_map_mk_colon_le hf I d
    (show a ∉ Set.range f by simp [ha])
  have h₂ := finrank_restrictTotalDegree_succ (R := k) hf ha d
  have h₃ := I.finrank_map_mk_add_finrank_inf (restrictTotalDegree σ k (d + 1))
  have h₄ := Ideal.finrank_map_mk_add_finrank_inf
    (I.map (killCompl (R := k) hf : MvPolynomial σ k →+* MvPolynomial τ k))
    (restrictTotalDegree τ k (d + 1))
  have h₅ := (I.colon {X a}).finrank_map_mk_add_finrank_inf (restrictTotalDegree σ k d)
  omega

end Castelnuovo

end MvPolynomial

namespace TauCeti

open MvPolynomial

variable {ι κ σ τ : Type*}

/-- Let `L` be the coordinate subspace on which the variables outside the range of `f` vanish. The
trace on `L` of the double points at points `P i` of `L` and at finitely many points `Q j` off `L`
consists of the double points of `L` at the `P i`. Here `Q j` is off `L` in the sense that one of
its coordinates outside the range of `f`, which may depend on `j`, is a unit. -/
theorem map_killCompl_doubleIdeal_sumElim {R : Type*} [CommRing R] {f : τ → σ}
    (hf : Function.Injective f) {P : ι → σ → R} {Q : κ → σ → R} [Finite κ]
    (hP : ∀ i, ∀ b ∉ Set.range f, P i b = 0) (hQ : ∀ j, ∃ a ∉ Set.range f, IsUnit (Q j a)) :
    (doubleIdeal (Sum.elim P Q)).map (killCompl (R := R) hf) = doubleIdeal fun i ↦ P i ∘ f := by
  rw [doubleIdeal_def, doubleIdeal_def, Ideal.map_pow]
  congr 1
  refine le_antisymm (le_iInf fun i ↦ ?_) fun g hg ↦ ?_
  · rw [← map_killCompl_ker_eval hf (hP i)]
    exact Ideal.map_mono (iInf_le _ (Sum.inl i))
  -- Multiply the extension of `g` by a polynomial that restricts to `1` on `L` and vanishes at
  -- every `Q j`.
  cases nonempty_fintype κ
  choose a ha hu using hQ
  choose u hu using fun j ↦ (hu j).exists_left_inv
  have hmem : rename f g * ∏ j, (1 - C (u j) * X (a j)) ∈
      ⨅ z, RingHom.ker (eval (Sum.elim P Q z)) := by
    simp only [Ideal.mem_iInf, RingHom.mem_ker] at hg ⊢
    rintro (i | j)
    · simp [eval_rename, hg i]
    · rw [map_mul, map_prod, Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hu]), mul_zero]
  have := Ideal.mem_map_of_mem (killCompl (R := R) hf : MvPolynomial σ R →+* MvPolynomial τ R) hmem
  simpa [killCompl_rename_app, killCompl_X_of_notMem_range hf (ha _)] using this

/-- The residual along the hyperplane `X a = 0` of the double points at finitely many points, the
`P i` on the hyperplane and the `Q j` off it, consists of the reduced points `P i` and the double
points at the `Q j`. The points need not be distinct. -/
theorem colon_X_doubleIdeal_sumElim {k : Type*} [Field k] {a : σ} {P : ι → σ → k}
    {Q : κ → σ → k} [Finite ι] [Finite κ] (hP : ∀ i, P i a = 0) (hQ : ∀ j, Q j a ≠ 0) :
    (doubleIdeal (Sum.elim P Q)).colon {X a} =
      (⨅ i, RingHom.ker (eval (P i))) ⊓ doubleIdeal Q := by
  rw [doubleIdeal_eq_iInf, doubleIdeal_eq_iInf,
    colon_X_iInf_ker_eval_sq hP fun j ↦ (hQ j).isUnit]

end TauCeti
