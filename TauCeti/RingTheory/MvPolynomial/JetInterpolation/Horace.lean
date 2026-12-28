/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.DoublePoint
public import TauCeti.RingTheory.MvPolynomial.JetInterpolation
import TauCeti.Algebra.MvPolynomial.Rename
import TauCeti.Data.Fintype.Card.Embedding
import TauCeti.RingTheory.MvPolynomial.HyperplaneResidual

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
points, whose trace and residual ideals are computed here. If the trace and the residual both have
maximal rank, and both have at most as many conditions as there are polynomials, or both at least as
many, then all the points together have maximal rank: this is the ordinary Horace criterion, by
which maximal rank is proved by induction on the degree and the number of variables.

## Main results

* `TauCeti.map_killCompl_doubleIdeal_sumElim`: the trace on `H` of the double points at the `P i`
  and `Q j` consists of the double points of `H` at the `P i ∘ f`.
* `TauCeti.colon_X_doubleIdeal_sumElim`: for distinct points, their residual consists of the reduced
  points `P i` and the double points at the `Q j`.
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

/-- The trace on the hyperplane `X a = 0` of the double points at points `P i` of the hyperplane
and at finitely many points `Q j` off the hyperplane consists of the double points of the
hyperplane at the `P i`. -/
theorem map_killCompl_doubleIdeal_sumElim [Finite κ] (ha : Set.range f = {a}ᶜ)
    (hP : ∀ i, P i a = 0) (hQ : ∀ j, Q j a ≠ 0) :
    (doubleIdeal (Sum.elim P Q)).map (killCompl (R := k) hf) = doubleIdeal fun i ↦ P i ∘ f := by
  rw [doubleIdeal_def, doubleIdeal_def, Ideal.map_pow]
  congr 1
  refine le_antisymm (le_iInf fun i ↦ ?_) fun g hg ↦ ?_
  · rw [← map_killCompl_ker_eval hf ha (hP i)]
    exact Ideal.map_mono (iInf_le _ (Sum.inl i))
  -- Correct the extension of `g` by a multiple of `X a` so that it also vanishes at the `Q j`.
  obtain ⟨h, hh⟩ := Ideal.exists_forall_sub_mem_ideal
    (I := fun x : Set.range Q ↦ RingHom.ker (eval (x : σ → k)))
    (fun x y hxy ↦ isCoprime_ker_eval (Subtype.coe_injective.ne hxy))
    fun x ↦ C (-(eval ((x : σ → k) ∘ f) g) / (x : σ → k) a)
  have hmem : rename f g + X a * h ∈ ⨅ z, RingHom.ker (eval (Sum.elim P Q z)) := by
    simp only [Ideal.mem_iInf, RingHom.mem_ker] at hg ⊢
    rintro (i | j)
    · simp [eval_rename, hg i, hP i]
    · have hj := hh ⟨Q j, j, rfl⟩
      rw [RingHom.mem_ker, map_sub, eval_C, sub_eq_zero] at hj
      simp [eval_rename, hj, mul_div_cancel₀ _ (hQ j)]
  have := Ideal.mem_map_of_mem (killCompl (R := k) hf : MvPolynomial σ k →+* MvPolynomial τ k) hmem
  simpa [killCompl_rename_app, killCompl_X_of_notMem_range hf (show a ∉ Set.range f by simp [ha])]
    using this

/-- The residual along the hyperplane `X a = 0` of the intersection of the squared ideals of points
`P i` on the hyperplane and `Q j` off it, which need not be distinct. -/
private theorem colon_X_iInf_ker_eval_sq (hP : ∀ i, P i a = 0) (hQ : ∀ j, Q j a ≠ 0) :
    (⨅ z, RingHom.ker (eval (Sum.elim P Q z)) ^ 2).colon {X a} =
      (⨅ i, RingHom.ker (eval (P i))) ⊓ ⨅ j, RingHom.ker (eval (Q j)) ^ 2 := by
  rw [iInf_sum, Submodule.inf_colon, Submodule.iInf_colon, Submodule.iInf_colon]
  congr 1
  · exact iInf_congr fun i ↦ colon_X_ker_eval_sq_of_apply_eq_zero (hP i)
  · exact iInf_congr fun j ↦ colon_X_ker_eval_pow_of_isUnit (hQ j).isUnit 2

/-- The residual along the hyperplane `X a = 0` of the double points at finitely many distinct
points, the `P i` on the hyperplane and the `Q j` off it, consists of the reduced points `P i` and
the double points at the `Q j`. -/
theorem colon_X_doubleIdeal_sumElim [Finite ι] [Finite κ]
    (hPQ : Function.Injective (Sum.elim P Q)) (hP : ∀ i, P i a = 0) (hQ : ∀ j, Q j a ≠ 0) :
    (doubleIdeal (Sum.elim P Q)).colon {X a} =
      (⨅ i, RingHom.ker (eval (P i))) ⊓ doubleIdeal Q := by
  have hQ' : Function.Injective Q := hPQ.comp Sum.inr_injective
  rw [doubleIdeal_eq_iInf hPQ, doubleIdeal_eq_iInf hQ', colon_X_iInf_ker_eval_sq hP hQ]

/-- If the kernel of a linear map `g` on the polynomials of total degree at most `d` consists of
those in an ideal `I`, its rank is the dimension of the image of these polynomials modulo `I`. -/
private theorem finrank_range_eq_finrank_map_mk [Finite σ] {d : ℕ} {M : Type*} [AddCommGroup M]
    [Module k M] (g : restrictTotalDegree σ k d →ₗ[k] M) (I : Ideal (MvPolynomial σ k))
    (hg : ∀ p, g p = 0 ↔ (p : MvPolynomial σ k) ∈ I) :
    finrank k (LinearMap.range g) =
      finrank k ((restrictTotalDegree σ k d).map (Ideal.Quotient.mkₐ k I).toLinearMap) := by
  have hker : LinearMap.ker g = LinearMap.ker
      ((Ideal.Quotient.mkₐ k I).toLinearMap ∘ₗ (restrictTotalDegree σ k d).subtype) := by
    ext p
    simp [hg, Ideal.Quotient.eq_zero_iff_mem]
  have h₁ := g.finrank_range_add_finrank_ker
  have h₂ := LinearMap.finrank_range_add_finrank_ker
    ((Ideal.Quotient.mkₐ k I).toLinearMap ∘ₗ (restrictTotalDegree σ k d).subtype)
  rw [LinearMap.range_comp, Submodule.range_subtype, ← hker] at h₂
  omega

/-- The rank of the first-jet matrix is the number of conditions that the intersection of the
squared ideals of the points imposes on the polynomials of total degree at most `d`. -/
private theorem rank_firstJetMatrix_eq_finrank_map_mk [Finite ι] [Finite σ] (P : ι → σ → k)
    (d : ℕ) :
    (firstJetMatrix P d).rank = finrank k ((restrictTotalDegree σ k d).map
      (Ideal.Quotient.mkₐ k (⨅ i, RingHom.ker (eval (P i)) ^ 2)).toLinearMap) := by
  rw [rank_firstJetMatrix_eq_finrank_range]
  refine finrank_range_eq_finrank_map_mk _ _ fun p ↦ ?_
  rw [← LinearMap.mem_ker, mem_ker_firstJetMap_iff]
  simp [mem_ker_eval_sq_iff]

include hf in
/-- **Castelnuovo inequality for double points.** Let `P i` be finitely many points of the
hyperplane `X a = 0` and `Q j` finitely many points off it. The rank in degree `d + 1` of the first
jets of the hyperplane at the points `P i ∘ f` (the trace), plus the rank in degree `d` of the
values at the `P i` and the first jets at the `Q j` (the residual), is at most the rank in degree
`d + 1` of the first jets at all the points. The points need not be distinct. -/
theorem rank_firstJetMatrix_add_finrank_range_le [Finite ι] [Finite κ] [Finite σ]
    (ha : Set.range f = {a}ᶜ) (hP : ∀ i, P i a = 0) (hQ : ∀ j, Q j a ≠ 0) (d : ℕ) :
    (firstJetMatrix (fun i ↦ P i ∘ f) (d + 1)).rank +
        finrank k (LinearMap.range ((firstJetValueMap P d).prod (firstJetMap Q d))) ≤
      (firstJetMatrix (Sum.elim P Q) (d + 1)).rank := by
  have : Finite τ := Finite.of_injective f hf
  set I := ⨅ z, RingHom.ker (eval (Sum.elim P Q z)) ^ 2
  have hres : finrank k (LinearMap.range ((firstJetValueMap P d).prod (firstJetMap Q d))) =
      finrank k ((restrictTotalDegree σ k d).map
        (Ideal.Quotient.mkₐ k (I.colon {X a})).toLinearMap) := by
    refine finrank_range_eq_finrank_map_mk _ _ fun p ↦ ?_
    rw [← LinearMap.mem_ker, LinearMap.ker_prod, Submodule.mem_inf, mem_ker_firstJetValueMap,
      mem_ker_firstJetMap_iff, colon_X_iInf_ker_eval_sq hP hQ]
    simp [mem_ker_eval_sq_iff]
  have htr : I.map (killCompl (R := k) hf) ≤ ⨅ i, RingHom.ker (eval (P i ∘ f)) ^ 2 := by
    refine le_iInf fun i ↦ ?_
    rw [← map_killCompl_ker_eval hf ha (hP i), ← Ideal.map_pow]
    exact Ideal.map_mono (iInf_le _ (Sum.inl i))
  rw [hres, rank_firstJetMatrix_eq_finrank_map_mk, rank_firstJetMatrix_eq_finrank_map_mk]
  refine le_trans (Nat.add_le_add_right ?_ _)
    (finrank_map_mk_map_killCompl_add_finrank_map_mk_colon_le hf ha I d)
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
  have hle := rank_firstJetMatrix_add_finrank_range_le hf ha hP hQ d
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
