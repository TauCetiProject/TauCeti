/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Cyclotomic.TaylorProduct

import TauCeti.LinearAlgebra.Submodule.Quotient
import TauCeti.NumberTheory.Divisors

/-!
# The jet basis of the finite Taylor quotients

Let `TaylorProduct R = ∏_{m ≥ 1} A_m(R)⟦u⟧` be the universal Taylor product, where
`A_m(R) = R[q]/(Φ_m)` has the universal root `z_m`, and let
`P_{R,N} = TauCeti.TaylorProduct.weightIdeal R N` be its weighted Taylor filtration. The jet
coordinates at precision `N` are the reduced coordinates `γ_{m,k+1,j}` with weight `m (k + 1) < N`
and `j < φ(m)`. They all vanish exactly on `P_{R,N}`, and they take every value. So they are the
coordinates in a basis of the finite Taylor quotient `TaylorProduct R ⧸ P_{R,N}`, the *jet basis*.
Its vector of index `(m, k, j)` is the class of the collection with `z_m ^ j u ^ k` in order `m` and
zero in every other order.

For `N ≠ 0` the weight `m (k + 1)` is `N` exactly when `m` divides `N` and `k = N / m - 1`. So there
are `∑_{m ∣ N} φ(m) = N` jet indices of weight `N`, and `1 + 2 + ⋯ + (N - 1) = N (N - 1) / 2` at
precision `N`. This is the rank of `TaylorProduct R ⧸ P_{R,N}` over a nontrivial ring.

## Main definitions

* `TauCeti.TaylorProduct.jetBasis R N`: the jet basis of `TaylorProduct R ⧸ P_{R,N}`.

## Main results

* `TauCeti.TaylorProduct.jetBasis_repr_mk`, `TauCeti.TaylorProduct.jetBasis_apply`: the coordinates
  of the class of a collection are its jet coordinates, and the basis vectors are the classes of the
  `z_m ^ j u ^ k`.
* `TauCeti.TaylorProduct.instFreeQuotientWeightIdeal`,
  `TauCeti.TaylorProduct.instFiniteQuotientWeightIdeal`: `TaylorProduct R ⧸ P_{R,N}` is a free and
  finite `R`-module.
* `TauCeti.TaylorProduct.ncard_setOf_weight_eq`, `TauCeti.TaylorProduct.ncard_jetIndex`: there are
  `N` jet indices of weight `N`, and `N (N - 1) / 2` at precision `N`.
* `TauCeti.TaylorProduct.finrank_quotient_weightIdeal`: over a nontrivial ring,
  `TaylorProduct R ⧸ P_{R,N}` has rank `N (N - 1) / 2`.

## References

* S. Garoufalidis, P. Scholze, C. Wheeler, D. Zagier, *The Habiro ring of a number field*,
  arXiv:2412.04241v2, §5.1, (299)–(300), pp. 59–60, and the discussion before (312), p. 61.
-/

public section

open scoped Nat

open Polynomial (cyclotomic)

namespace TauCeti.TaylorProduct

variable {R : Type*} [CommRing R]

variable (R) in
/-- **The jet basis** of the finite Taylor quotient `TaylorProduct R ⧸ P_{R,N}`, indexed by the jet
indices `(m, k, j)` at precision `N`. The coordinates of the class of `x` are the jet coordinates of
`x` (`jetBasis_repr_mk`), and the vector of index `(m, k, j)` is the class of `z_m ^ j u ^ k` in
order `m` (`jetBasis_apply`). -/
noncomputable def jetBasis (N : ℕ) :
    Module.Basis (jetIndex N) R (TaylorProduct R ⧸ weightIdeal R N) :=
  .ofEquivFun <| (Submodule.quotEquivOfEqRestrictScalars _ _ (ker_jet N)).symm ≪≫ₗ
    (jet N).quotKerEquivOfSurjective (jet_surjective N)

/-- The coordinates of the class of a collection in the jet basis are its jet coordinates. -/
@[simp]
theorem jetBasis_repr_mk (N : ℕ) (x : TaylorProduct R) (i : jetIndex N) :
    (jetBasis R N).repr (Ideal.Quotient.mk _ x) i = coord i.val.1 i.val.2.1 i.val.2.2 x := by
  rw [← Ideal.Quotient.mk_eq_mk, jetBasis, Module.Basis.ofEquivFun_repr_apply,
    LinearEquiv.trans_apply, Submodule.quotEquivOfEqRestrictScalars_symm_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk, jet_apply]

/-- The jet basis vector of index `(m, k, j)` is the class of the collection with `z_m ^ j u ^ k` in
order `m` and zero in every other order. -/
@[simp]
theorem jetBasis_apply (N : ℕ) (i : jetIndex N) :
    jetBasis R N i = Ideal.Quotient.mk _ (Pi.single i.val.1 (PowerSeries.monomial i.val.2.1
      (AdjoinRoot.root (cyclotomic (i.val.1 : ℕ) R) ^ i.val.2.2))) := by
  classical
  refine (jetBasis R N).ext_elem fun i' ↦ ?_
  nontriviality R
  -- As `j < φ(m)`, the reduced coordinates of `z_m ^ j` are `1` at `j` and zero elsewhere.
  have h := (AdjoinRoot.isAdjoinRootMonic _ (cyclotomic.monic (i.val.1 : ℕ) R)).coeff_root_pow
    (n := i.val.2.2) (by rw [Polynomial.natDegree_cyclotomic]; exact (mem_jetIndex.1 i.property).2)
  rw [AdjoinRoot.isAdjoinRootMonic_toAdjoinRoot, AdjoinRoot.isAdjoinRoot_root_eq_root] at h
  rw [jetBasis_repr_mk, coord_single_monomial, h, Module.Basis.repr_self, Finsupp.single_apply,
    Pi.single_apply, ← ite_and]
  simp [Subtype.ext_iff, Prod.ext_iff, and_assoc, eq_comm]

/-- `TaylorProduct R ⧸ P_{R,N}` is a free `R`-module. -/
instance instFreeQuotientWeightIdeal (N : ℕ) : Module.Free R (TaylorProduct R ⧸ weightIdeal R N) :=
  .of_basis (jetBasis R N)

/-- `TaylorProduct R ⧸ P_{R,N}` is a finite `R`-module. -/
instance instFiniteQuotientWeightIdeal (N : ℕ) :
    Module.Finite R (TaylorProduct R ⧸ weightIdeal R N) :=
  .of_basis (jetBasis R N)

/-- There are `N` jet indices of weight `N`. For `N ≠ 0` they are the `(m, N / m - 1, j)`, where `m`
divides `N` and `j < φ(m)`, and `∑_{m ∣ N} φ(m) = N`. -/
theorem ncard_setOf_weight_eq (N : ℕ) :
    {i : ℕ+ × ℕ × ℕ | (i.1 : ℕ) * (i.2.1 + 1) = N ∧ i.2.2 < φ i.1}.ncard = N := by
  have h : Set.BijOn (fun i : ℕ+ × ℕ × ℕ ↦ (⟨i.1, i.2.2⟩ : Σ _ : ℕ, ℕ))
      {i | (i.1 : ℕ) * (i.2.1 + 1) = N ∧ i.2.2 < φ i.1}
      (N.divisors.sigma fun m ↦ Finset.range (φ m)) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨m, k, j⟩ ⟨rfl, hj⟩
      simpa using hj
    · rintro ⟨m, k, j⟩ ⟨hw, -⟩ ⟨m', k', j'⟩ ⟨hw', -⟩ h
      simp only [Sigma.mk.injEq, PNat.coe_inj, heq_eq_eq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain rfl : k = k' :=
        Nat.succ_injective (Nat.eq_of_mul_eq_mul_left m.pos (hw.trans hw'.symm))
      rfl
    · rintro ⟨d, j⟩ hd
      obtain ⟨hd, hj⟩ : d ∈ N.divisors ∧ j < φ d := by simpa using hd
      exact ⟨(⟨d, Nat.pos_of_mem_divisors hd⟩, N / d - 1, j),
        ⟨(Nat.mul_add_one_eq_iff (Nat.ne_zero_of_mem_divisors hd)).2
          ⟨Nat.dvd_of_mem_divisors hd, rfl⟩, hj⟩, rfl⟩
  rw [← h.injOn.ncard_image, h.image_eq, Set.ncard_coe_finset, Finset.card_sigma]
  simp [Nat.sum_totient]

/-- There are `N (N - 1) / 2` jet indices at precision `N`: `n` of each weight `n < N`. -/
theorem ncard_jetIndex (N : ℕ) : (jetIndex N).ncard = N * (N - 1) / 2 := by
  induction N with
  | zero =>
    rw [Set.eq_empty_of_forall_notMem fun i hi ↦ Nat.not_lt_zero _ (mem_jetIndex.1 hi).1,
      Set.ncard_empty]
  | succ N ih =>
    have h : jetIndex (N + 1) =
        jetIndex N ∪ {i | (i.1 : ℕ) * (i.2.1 + 1) = N ∧ i.2.2 < φ i.1} := by
      ext i
      simp [le_iff_lt_or_eq, or_and_right]
    have hdisj : Disjoint (jetIndex N)
        {i | (i.1 : ℕ) * (i.2.1 + 1) = N ∧ i.2.2 < φ i.1} :=
      Set.disjoint_left.2 fun _ hi hi' ↦ (mem_jetIndex.1 hi).1.ne hi'.1
    have hfin := (finite_jetIndex (N + 1)).subset (h ▸ Set.subset_union_right)
    rw [h, Set.ncard_union_eq hdisj (finite_jetIndex N) hfin, ih, ncard_setOf_weight_eq,
      Nat.triangle_succ]

/-- Over a nontrivial ring `TaylorProduct R ⧸ P_{R,N}` has rank
`1 + 2 + ⋯ + (N - 1) = N (N - 1) / 2`. -/
theorem finrank_quotient_weightIdeal [Nontrivial R] (N : ℕ) :
    Module.finrank R (TaylorProduct R ⧸ weightIdeal R N) = N * (N - 1) / 2 := by
  rw [Module.finrank_eq_nat_card_basis (jetBasis R N), Nat.card_coe_set_eq, ncard_jetIndex]

end TauCeti.TaylorProduct
