/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.JetInterpolation
import TauCeti.Data.Fintype.Card.Embedding
import TauCeti.RingTheory.Ideal.Quotient.Finrank
import TauCeti.RingTheory.MvPolynomial.Finrank
import TauCeti.RingTheory.MvPolynomial.FirstJet
import TauCeti.RingTheory.MvPolynomial.Ideal.HyperplaneResidual

/-!
# The Horace method for double points

Let `k` be a field, `H` the hyperplane `X a = 0` of the affine space with finitely many coordinates
`σ`, and `f : τ → σ` an injective map with range `{a}ᶜ`, indexing the coordinates of `H`. Consider
points `P i` on `H` and points `Q j` off `H`. The Horace method bounds the rank of the first-jet
matrix of all these points in degree `d + 1`, that is, the number of conditions that their double
points impose on the polynomials of total degree at most `d + 1`, in terms of

* the *trace*: the double points of `H` at the points `P i ∘ f`, in degree `d + 1`;
* the *residual*: the reduced points `P i` and the double points at the `Q j`, in degree `d`. The
  conditions they impose are the values at the `P i` and the first jets at the `Q j`, the entries
  of the linear map `(firstJetValueMap P d).prod (firstJetMap Q d)`.

The rank for all the points is at least the rank of the trace plus the rank of the residual. This
is the Castelnuovo inequality
`MvPolynomial.finrank_map_mk_map_killCompl_add_finrank_map_mk_colon_le` for the ideal of the double
points, whose trace and residual ideals are computed in
`TauCeti.RingTheory.MvPolynomial.Ideal.HyperplaneResidual`. If the trace and the residual both have
maximal rank, and in both the number of prescribed scalar conditions is at most the number of
monomials in the respective variables and degree bound, or in both it is at least that number, then
all the points together have maximal rank: this is the ordinary Horace criterion, by which maximal
rank is proved by induction on the degree and the number of variables.

## Main results

* `TauCeti.rank_firstJetMatrix_add_finrank_range_le`: the rank of the trace plus the rank of the
  residual is at most the rank for all the points.
* `TauCeti.rank_firstJetMatrix_sumElim_eq_min`: the ordinary Horace criterion.

## References

* M. C. Brambilla, G. Ottaviani, *On the Alexander–Hirschowitz theorem*, J. Pure Appl. Algebra
  212 (2008), no. 5, 1229–1251, §4, Theorem 4.1.
-/

public section

namespace TauCeti

open MvPolynomial Module

variable {ι κ σ τ k : Type*} [Field k] {f : τ → σ} (hf : Function.Injective f) {a : σ}
  {P : ι → σ → k} {Q : κ → σ → k}

include hf in
/-- **Castelnuovo inequality for double points.** Let `L` be the coordinate subspace on which the
variables outside the range of `f` vanish, contained in the hyperplane `X a = 0`. Let `P i` be
finitely many points of `L` and `Q j` finitely many points off the hyperplane. The rank in degree
`d + 1` of the first jets of `L` at the points `P i ∘ f` (the trace), plus the rank in degree `d` of
the values at the `P i` and the first jets at the `Q j` (the residual), is at most the rank in
degree `d + 1` of the first jets at all the points. The points need not be distinct. -/
theorem rank_firstJetMatrix_add_finrank_range_le [Finite ι] [Finite κ] [Finite σ]
    (ha : a ∉ Set.range f) (hP : ∀ i, ∀ b ∉ Set.range f, P i b = 0) (hQ : ∀ j, Q j a ≠ 0) (d : ℕ) :
    (firstJetMatrix (fun i ↦ P i ∘ f) (d + 1)).rank +
        finrank k (LinearMap.range ((firstJetValueMap P d).prod (firstJetMap Q d))) ≤
      (firstJetMatrix (Sum.elim P Q) (d + 1)).rank := by
  have : Finite τ := Finite.of_injective f hf
  set I := ⨅ z, RingHom.ker (eval (Sum.elim P Q z)) ^ 2
  have hres : finrank k (LinearMap.range ((firstJetValueMap P d).prod (firstJetMap Q d))) =
      finrank k ((restrictTotalDegree σ k d).map
        (Ideal.Quotient.mkₐ k (I.colon {X a})).toLinearMap) := by
    refine Ideal.finrank_range_eq_finrank_map_mk _ _ fun p ↦ ?_
    rw [← LinearMap.mem_ker, LinearMap.ker_prod, Submodule.mem_inf, mem_ker_firstJetValueMap,
      mem_ker_firstJetMap_iff,
      colon_X_iInf_ker_eval_sq (fun i ↦ hP i a ha) fun j ↦ (hQ j).isUnit]
    simp [mem_ker_eval_sq_iff]
  have htr : I.map (killCompl (R := k) hf) ≤ ⨅ i, RingHom.ker (eval (P i ∘ f)) ^ 2 := by
    refine le_iInf fun i ↦ ?_
    rw [← map_killCompl_ker_eval hf (hP i), ← Ideal.map_pow]
    exact Ideal.map_mono (iInf_le _ (Sum.inl i))
  rw [hres, rank_firstJetMatrix_eq_finrank_map_mk, rank_firstJetMatrix_eq_finrank_map_mk]
  refine le_trans (Nat.add_le_add_right ?_ _)
    (finrank_map_mk_map_killCompl_add_finrank_map_mk_colon_le hf I d ha)
  rw [← Ideal.Quotient.factorₐ_comp_mk k htr, AlgHom.comp_toLinearMap, Submodule.map_comp]
  exact Submodule.finrank_map_le _ _

include hf in
/-- **Ordinary Horace criterion.** Let `P i` be points of the hyperplane `X a = 0` and `Q j` points
off it. Suppose that the trace, the first jets of the hyperplane at the points `P i ∘ f` in degree
`d + 1`, and the residual, the values at the `P i` and the first jets at the `Q j` in degree `d`,
both have maximal rank. If in both the number of conditions is at most the number of monomials, or
in both it is at least the number of monomials, then the first jets at all the points have maximal
rank in degree `d + 1`. -/
theorem rank_firstJetMatrix_sumElim_eq_min [Fintype ι] [Fintype κ] [Fintype σ] [Fintype τ]
    (ha : Set.range f = {a}ᶜ) (hP : ∀ i, P i a = 0) (hQ : ∀ j, Q j a ≠ 0) {d : ℕ}
    (htr : (firstJetMatrix (fun i ↦ P i ∘ f) (d + 1)).rank =
      min ((d + 1 + Fintype.card τ).choose (Fintype.card τ))
        (Fintype.card ι * (Fintype.card τ + 1)))
    (hres : finrank k (LinearMap.range ((firstJetValueMap P d).prod (firstJetMap Q d))) =
      min ((d + Fintype.card σ).choose (Fintype.card σ))
        (Fintype.card ι + Fintype.card κ * (Fintype.card σ + 1)))
    (h : Fintype.card ι * (Fintype.card τ + 1) ≤
          (d + 1 + Fintype.card τ).choose (Fintype.card τ) ∧
        Fintype.card ι + Fintype.card κ * (Fintype.card σ + 1) ≤
          (d + Fintype.card σ).choose (Fintype.card σ) ∨
      (d + 1 + Fintype.card τ).choose (Fintype.card τ) ≤
          Fintype.card ι * (Fintype.card τ + 1) ∧
        (d + Fintype.card σ).choose (Fintype.card σ) ≤
          Fintype.card ι + Fintype.card κ * (Fintype.card σ + 1)) :
    (firstJetMatrix (Sum.elim P Q) (d + 1)).rank =
      min ((d + 1 + Fintype.card σ).choose (Fintype.card σ))
        ((Fintype.card ι + Fintype.card κ) * (Fintype.card σ + 1)) := by
  have hle := rank_firstJetMatrix_add_finrank_range_le hf (a := a) (by simp [ha])
    (fun i ↦ by simpa [ha] using hP i) hQ d
  have hge := rank_firstJetMatrix_le (Sum.elim P Q) (d + 1)
  have hN := finrank_restrictTotalDegree_succ (R := k) hf ha d
  rw [finrank_restrictTotalDegree, finrank_restrictTotalDegree, finrank_restrictTotalDegree] at hN
  have hcard := Fintype.card_eq_card_add_one_of_range_eq_compl_singleton hf ha
  rw [Fintype.card_sum] at hge
  have hι : Fintype.card ι * (Fintype.card σ + 1) =
      Fintype.card ι * (Fintype.card τ + 1) + Fintype.card ι := by rw [hcard]; ring
  rw [add_mul] at hge ⊢
  omega

end TauCeti
