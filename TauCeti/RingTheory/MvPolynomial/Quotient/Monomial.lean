/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Independent monomials in a polynomial quotient over a field

Let `I` be an ideal of `k[X_s : s ∈ σ]` over a field `k` and `S` a set of exponents. The classes
modulo `I` of the monomials in `S` span a subspace of `k[X] ⧸ I`.

* `TauCeti.eq_zero_of_ncard_le_finrank`: if `S` is finite and that subspace has dimension at least
  the number of elements of `S`, then no nonzero polynomial supported on `S` lies in `I`.
* `TauCeti.exists_linearIndependent_mk_monomial`: as many of the monomials in `S` as the dimension
  (`Module.finrank`) of that subspace are independent modulo `I`.

## References

* Ported from leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
  descended from https://github.com/lsernau/grh-lean), file
  `src/Lib/Shimura/ThetaModuli/FlatClosure.lean` (steps of
  `New.Variety.ThetaNull.eq_map_and_flat_of_isCutOut`).
-/

public section

open MvPolynomial Module Submodule Ideal.Quotient

namespace TauCeti

variable {σ k : Type*} [Field k]

/-- If the monomials in a finite set `S` span modulo `I` a space of dimension at least their
number, then no nonzero polynomial supported on `S` lies in `I`. -/
theorem eq_zero_of_ncard_le_finrank {I : Ideal (MvPolynomial σ k)} {S : Set (σ →₀ ℕ)} [Finite S]
    (h_rank : S.ncard ≤ finrank k ((restrictSupport k S).map (mkₐ k I).toLinearMap))
    {s : MvPolynomial σ k} (hs : s ∈ restrictSupport k S) (hsI : s ∈ I) : s = 0 := by
  let b : Basis S k (restrictSupport k S) := basisRestrictSupport k S
  have : Module.Finite k (restrictSupport k S) := .of_basis b
  have h_disj : Disjoint (restrictSupport k S) (LinearMap.ker (mkₐ k I).toLinearMap) :=
    Submodule.disjoint_ker_of_finrank_le _ ((finrank_eq_nat_card_basis b).trans_le h_rank)
  have hs_ker : s ∈ LinearMap.ker (mkₐ k I).toLinearMap := by
    rw [LinearMap.mem_ker, AlgHom.toLinearMap_apply, mkₐ_eq_mk, eq_zero_iff_mem]
    exact hsI
  exact disjoint_def.mp h_disj s hs hs_ker

/-- Among the monomials in a set `S` there are as many independent ones modulo `I` as the
dimension (`Module.finrank`) of the space they span modulo `I`. -/
theorem exists_linearIndependent_mk_monomial (I : Ideal (MvPolynomial σ k)) (S : Set (σ →₀ ℕ)) :
    ∃ e : Fin (finrank k ((restrictSupport k S).map (mkₐ k I).toLinearMap)) → S,
      LinearIndependent k fun b ↦ mkₐ k I (monomial (e b : σ →₀ ℕ) 1) := by
  by_cases hS : Module.Finite k ((restrictSupport k S).map (mkₐ k I).toLinearMap)
  swap
  · -- An infinite-dimensional space has `finrank` zero.
    rw [Module.finrank_of_not_finite hS]
    exact ⟨Fin.elim0, linearIndependent_empty_type⟩
  rw [restrictSupport_eq_span, ← span_image, Set.image_image] at hS ⊢
  -- The classes of the monomials in `S` contain a basis `v` of their span.
  obtain ⟨v, hv, -, h_indep⟩ := exists_fun_fin_finrank_span_eq k
    ((fun m : σ →₀ ℕ ↦ (mkₐ k I).toLinearMap (monomial m 1)) '' S)
  choose e he hev using hv
  exact ⟨fun b ↦ ⟨e b, he b⟩, by rwa [← funext hev] at h_indep⟩

end TauCeti
