/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdjoinRoot.Comp
public import TauCeti.RingTheory.AffineGrassmannian.Polynomial.DiagonalLattice
import Mathlib.Algebra.Divisibility.Prod
import Mathlib.LinearAlgebra.Lagrange
import TauCeti.Logic.Equiv.Fin.Basic
import TauCeti.Logic.Equiv.Fin.Rotate
import TauCeti.RingTheory.AdjoinRoot.ChineseRemainder

/-!
# Restriction of scalars for polynomial windows

Let `R` be a commutative ring and let `q ∈ R[X]`. Let `a (k, l)`, for `k` in a finite type `κ` and
`l < e`, and `b k` be elements of `R` such that `q - b k = ∏ l, (X - a (k, l))` for all `k`. Put
`S_a = ∏ (X - a (k, l)) ^ N` and `S_b = ∏ (X - b k) ^ N`. Then `S_a = S_b(q)`, so that `X ↦ q`
defines a map of window rings `R[X] ⧸ S_b² → R[X] ⧸ S_a²`. The powers `1, X, …, X ^ (e - 1)` form a
basis of the target over the source. So the window `(R[X] ⧸ S_a²)ⁿ` for `GLₙ` is isomorphic to the
window `(R[X] ⧸ S_b²)^(n e)` for `GL_{n e}`, linearly along `X ↦ q`.

Let `ν (k, l) ∈ ℤⁿ` be coweights, and let `restrictScalarsCoweight ν k ∈ ℤ^(n e)` consist of the
entries of the `ν (k, l)` for `l < e`. The isomorphism above need not map the diagonal lattice of
`restrictScalarsCoweight ν` at the points `b` into that of `ν` at the points `a`. When the
differences of the points `a (k, l)` are invertible, `R[X] ⧸ S_a²` is a product of `e` copies of
`R[X] ⧸ S_b²` by the Chinese remainder theorem, and this decomposition gives another isomorphism of
windows, linear along `X ↦ q`, that does map the first diagonal lattice into the second.

## Main declarations

* `TauCeti.AffineGrassmannian.restrictScalarsCoweight`: the coweights of `GL_{n e}`.
* `TauCeti.AffineGrassmannian.restrictScalarsWindowRingHom`: the map `X ↦ q` of window rings.
* `TauCeti.AffineGrassmannian.restrictScalarsWindowEquiv`: the isomorphism of windows. It is linear
  along `X ↦ q` (`restrictScalarsWindowEquiv_smul`) and compatible with a change of the base ring
  (`restrictScalarsWindowEquiv_algebraMap_comp`).
* `TauCeti.AffineGrassmannian.exists_linearEquiv_map_splitWindowPoint`: the comparison of diagonal
  lattices when the differences of the points `a (k, l)` are invertible.

## References

* M. Kisin, G. Pappas, R. Zhou, *Integral models of Shimura varieties with parahoric level
  structure, II*, §3.3.18 and Proposition 3.3.20.
* B. Levin, *Local models for Weil-restricted groups*, Compositio Math. 152 (2016), §4.2.
-/

public section

open Module.Grassmannian Polynomial

namespace TauCeti.AffineGrassmannian

section Coweight

variable {κ : Type*} {e n : ℕ}

/-- The coweights of `GL_{n e}` attached to a family `ν` of coweights of `GLₙ` indexed by
`κ × Fin e`: the coweight at `k` has the entries of the `e` coweights `ν (k, l)`. The entry
`ν (k, l) j` has the index `finProdFinEquiv (j, l)`. -/
def restrictScalarsCoweight (ν : κ × Fin e → Fin n → ℤ) (k : κ) (m : Fin (n * e)) : ℤ :=
  ν (k, m.modNat) m.divNat

/-- The `m`-th entry of `restrictScalarsCoweight ν k` is the entry of index `m / e` of the coweight
`ν (k, m % e)`. -/
theorem restrictScalarsCoweight_def (ν : κ × Fin e → Fin n → ℤ) (k : κ) (m : Fin (n * e)) :
    restrictScalarsCoweight ν k m = ν (k, m.modNat) m.divNat :=
  (rfl)

/-- The entries of `restrictScalarsCoweight ν k` are the entries of the coweights `ν (k, l)`. -/
@[simp]
theorem restrictScalarsCoweight_finProdFinEquiv (ν : κ × Fin e → Fin n → ℤ) (k : κ) (j : Fin n)
    (l : Fin e) : restrictScalarsCoweight ν k (finProdFinEquiv (j, l)) = ν (k, l) j := by
  rw [restrictScalarsCoweight_def, Fin.modNat_finProdFinEquiv, Fin.divNat_finProdFinEquiv]

/-- A bound for the entries of the coweights `ν` is a bound for the entries of
`restrictScalarsCoweight ν`. -/
theorem abs_restrictScalarsCoweight_le {ν : κ × Fin e → Fin n → ℤ} {N : ℕ}
    (hν : ∀ i j, |ν i j| ≤ N) (k : κ) (m : Fin (n * e)) :
    |restrictScalarsCoweight ν k m| ≤ N := by
  rw [restrictScalarsCoweight_def]
  exact hν _ _

/-- The truncated sums `splitRank N ν` and `splitRank N (restrictScalarsCoweight ν)` are equal. When
`|ν i j| ≤ N`, they are the ranks of the quotients of the windows by the diagonal lattices. -/
@[simp]
theorem splitRank_restrictScalarsCoweight [Fintype κ] (N : ℕ) (ν : κ × Fin e → Fin n → ℤ) :
    splitRank N (restrictScalarsCoweight ν) = splitRank N ν := by
  rw [splitRank_def, splitRank_def, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [restrictScalarsCoweight_finProdFinEquiv]
  rw [Finset.sum_comm, Fintype.sum_prod_type]

end Coweight

section Window

variable {R : Type*} [CommRing R] {κ : Type*} [Fintype κ] {e n N : ℕ}
  {a : κ × Fin e → R} {b : κ → R} {q : R[X]}
  (hq : ∀ k, q - C (b k) = ∏ l, (X - C (a (k, l))))

include hq in
/-- If `q - b k = ∏ l, (X - a (k, l))`, then the divisor of the points `a` is the preimage under `q`
of the divisor of the points `b`. -/
theorem splitPole_comp : (splitPole b N).comp q = splitPole a N := by
  simp only [splitPole_def, prod_comp, pow_comp, sub_comp, X_comp, C_comp, hq,
    Fintype.prod_prod_type, Finset.prod_pow]

include hq in
private theorem splitPole_mul_comp :
    (splitPole b N * splitPole b N).comp q = splitPole a N * splitPole a N := by
  rw [mul_comp, splitPole_comp hq]

variable (N) in
/-- The map `R[X] ⧸ S_b² → R[X] ⧸ S_a²` of window rings given by `X ↦ q`, for polynomials with
`q - b k = ∏ l, (X - a (k, l))`. -/
noncomputable def restrictScalarsWindowRingHom : SplitWindowRing b N →ₐ[R] SplitWindowRing a N :=
  AdjoinRoot.compAlgHom (splitPole_mul_comp hq).symm.dvd

/-- The map of window rings sends the class of `p` to the class of `p(q)`. -/
@[simp]
theorem restrictScalarsWindowRingHom_mk (p : R[X]) :
    restrictScalarsWindowRingHom N hq (AdjoinRoot.mk _ p) = AdjoinRoot.mk _ (p.comp q) := by
  rw [restrictScalarsWindowRingHom, AdjoinRoot.compAlgHom_mk]

/-- The map of window rings sends the class of `X` to the class of `q`. -/
@[simp]
theorem restrictScalarsWindowRingHom_root :
    restrictScalarsWindowRingHom N hq (AdjoinRoot.root _) = AdjoinRoot.mk _ q := by
  rw [restrictScalarsWindowRingHom, AdjoinRoot.compAlgHom_root]

/-- The linear map underlying `restrictScalarsWindowEquiv`. -/
private noncomputable def restrictScalarsWindowMap :
    (Fin (n * e) → SplitWindowRing b N) →ₗ[R] (Fin n → SplitWindowRing a N) :=
  LinearMap.pi fun j ↦ ∑ l : Fin e, Algebra.lmul R _ (AdjoinRoot.root _ ^ (l : ℕ)) ∘ₗ
    (restrictScalarsWindowRingHom N hq).toLinearMap ∘ₗ LinearMap.proj (finProdFinEquiv (j, l))

private theorem restrictScalarsWindowMap_apply (t : Fin (n * e) → SplitWindowRing b N)
    (j : Fin n) : restrictScalarsWindowMap hq t j = ∑ l : Fin e,
      AdjoinRoot.root _ ^ (l : ℕ) *
        restrictScalarsWindowRingHom N hq (t (finProdFinEquiv (j, l))) := by
  simp [restrictScalarsWindowMap]

private theorem restrictScalarsWindowMap_bijective :
    Function.Bijective (restrictScalarsWindowMap (n := n) (N := N) hq) := by
  obtain hκ | ⟨⟨k⟩⟩ := isEmpty_or_nonempty κ
  · exact ⟨Function.injective_of_subsingleton _, Function.surjective_to_subsingleton _⟩
  obtain rfl | he := eq_or_ne e 0
  · have : IsEmpty (Fin (n * 0)) := by rw [mul_zero]; infer_instance
    exact ⟨Function.injective_of_subsingleton _, Function.surjective_to_subsingleton _⟩
  have := NeZero.mk he
  cases subsingleton_or_nontrivial R
  · have := Module.subsingleton R (SplitWindowRing b N)
    have := Module.subsingleton R (SplitWindowRing a N)
    exact ⟨Function.injective_of_subsingleton _, Function.surjective_to_subsingleton _⟩
  -- `q` is monic of degree `e`, so the powers of `X` form a basis over `R[X] ⧸ S_b²`
  have hqk := sub_eq_iff_eq_add.1 (hq k)
  have hd : (∏ l, (X - C (a (k, l)))).natDegree = e := by simp
  have hm : q.Monic := hqk ▸ (monic_prod_X_sub_C _ _).add_of_left
    (degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.1 (hd.symm ▸ NeZero.pos e)))
  have hqe : q.natDegree = e := by rw [hqk, natDegree_add_C, hd]
  let := AdjoinRoot.algebraOfCompEq (splitPole_mul_comp (N := N) hq)
  let B := AdjoinRoot.compBasis (splitPole_mul_comp (N := N) hq) hm hqe
  convert (((finProdFinEquiv.arrowCongr (.refl _)).symm.trans (.curry _ _ _)).trans
    (.piCongrRight fun _ : Fin n ↦ B.equivFun.symm.toEquiv)).bijective using 1
  ext t j
  rw [restrictScalarsWindowMap_apply]
  simp [B, Module.Basis.equivFun_symm_apply, Algebra.smul_def, AdjoinRoot.algebraMap_of_comp_eq,
    mul_comm, restrictScalarsWindowRingHom]

variable (n N) in
/-- **The window under restriction of scalars.** Let `q ∈ R[X]` with
`q - b k = ∏ l, (X - a (k, l))`. The isomorphism `(R[X] ⧸ S_b²)^(n e) ≃ (R[X] ⧸ S_a²)ⁿ` for which
the basis vector of index `finProdFinEquiv (j, l)` corresponds to `X ^ l` times the `j`-th basis
vector, and `R[X]` acts on the right hand side through `X ↦ q`. -/
noncomputable def restrictScalarsWindowEquiv :
    (Fin (n * e) → SplitWindowRing b N) ≃ₗ[R] (Fin n → SplitWindowRing a N) :=
  .ofBijective (restrictScalarsWindowMap hq) (restrictScalarsWindowMap_bijective hq)

variable (n N) in
/-- The `j`-th coordinate of the image of `t` under `restrictScalarsWindowEquiv` is
`∑ l, X ^ l * σ (t (j, l))`, with `σ` the map `X ↦ q` of window rings. -/
theorem restrictScalarsWindowEquiv_apply (t : Fin (n * e) → SplitWindowRing b N) (j : Fin n) :
    restrictScalarsWindowEquiv n N hq t j = ∑ l : Fin e, AdjoinRoot.root _ ^ (l : ℕ) *
      restrictScalarsWindowRingHom N hq (t (finProdFinEquiv (j, l))) := by
  rw [restrictScalarsWindowEquiv, LinearEquiv.ofBijective_apply, restrictScalarsWindowMap_apply]

/-- In terms of polynomials, `restrictScalarsWindowEquiv` sends a vector `p` to the vector with
coordinates `∑ l, X ^ l * p (j, l) (q)`. -/
theorem restrictScalarsWindowEquiv_mk (p : Fin (n * e) → R[X]) (j : Fin n) :
    restrictScalarsWindowEquiv n N hq (fun m ↦ AdjoinRoot.mk _ (p m)) j =
      AdjoinRoot.mk _ (∑ l : Fin e, X ^ (l : ℕ) * (p (finProdFinEquiv (j, l))).comp q) := by
  simp [restrictScalarsWindowEquiv_apply]

/-- The isomorphism of windows is linear along the map `X ↦ q` of window rings. -/
theorem restrictScalarsWindowEquiv_smul (c : SplitWindowRing b N)
    (t : Fin (n * e) → SplitWindowRing b N) :
    restrictScalarsWindowEquiv n N hq (c • t) =
      restrictScalarsWindowRingHom N hq c • restrictScalarsWindowEquiv n N hq t := by
  ext j
  simp only [restrictScalarsWindowEquiv_apply, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ ↦ mul_left_comm _ _ _

omit [Fintype κ] in
include hq in
private theorem eval_eq (k : κ) (l : Fin e) : q.eval (a (k, l)) = b k := by
  have h := congrArg (eval (a (k, l))) (hq k)
  rwa [eval_sub, eval_C, eval_prod, Finset.prod_eq_zero (Finset.mem_univ l) (by simp),
    sub_eq_zero] at h

section Separated

variable (ha : Pairwise fun x y ↦ IsUnit (a x - a y))

omit [Fintype κ] in
include hq ha in
private theorem isUnit_eval_sub_eval (l : Fin e) :
    Pairwise fun k k' ↦ IsUnit (q.eval (a (k, l)) - q.eval (a (k', l))) := fun k k' hk ↦ by
  have h := congrArg (eval (a (k, l))) (hq k')
  rw [eval_sub, eval_C, eval_prod] at h
  beta_reduce
  rw [eval_eq hq k', h]
  simpa using fun l' ↦ ha (by simp [hk])

omit [Fintype κ] in
include hq ha in
private theorem isUnit_eval_derivative (k : κ) (l : Fin e) :
    IsUnit (q.derivative.eval (a (k, l))) := by
  have h := congrArg derivative (sub_eq_iff_eq_add.1 (hq k))
  rw [derivative_add, derivative_C, add_zero] at h
  have := Lagrange.eval_nodal_derivative_eval_node_eq (v := fun l ↦ a (k, l)) (Finset.mem_univ l)
  rw [Lagrange.nodal, ← h, Lagrange.eval_nodal] at this
  rw [this]
  simp only [IsUnit.prod_iff, Finset.mem_erase, Finset.mem_univ, and_true]
  exact fun l' hl ↦ ha (by simp [hl.symm])

variable (N a) in
/-- The part of `S_a²` at the points `a (k, l)`, for `l` fixed. -/
private noncomputable def sheetPole (l : Fin e) : R[X] := ∏ k, (X - C (a (k, l))) ^ (N + N)

private theorem splitPole_mul_eq_prod_sheetPole :
    splitPole a N * splitPole a N = ∏ l, sheetPole N a l := by
  simp only [splitPole_def, sheetPole, ← Finset.prod_mul_distrib, ← pow_add]
  exact Fintype.prod_prod_type_right _

include hq in
private theorem sheetPole_dvd_comp (l : Fin e) :
    sheetPole N a l ∣ (splitPole b N * splitPole b N).comp q := by
  rw [splitPole_mul_comp hq, splitPole_mul_eq_prod_sheetPole]
  exact Finset.dvd_prod_of_mem _ (Finset.mem_univ l)

include hq ha in
private theorem sheet_bijective (l : Fin e) :
    Function.Bijective (AdjoinRoot.compAlgHom (sheetPole_dvd_comp (N := N) hq l)) :=
  AdjoinRoot.compAlgHom_bijective (f := splitPole b N * splitPole b N) (c := fun k ↦ a (k, l))
    (M := fun _ ↦ N + N)
    (fun k ↦ isUnit_eval_derivative hq ha k l) (isUnit_eval_sub_eval hq ha l)
    (by simp only [eval_eq hq, splitPole_def, ← Finset.prod_mul_distrib, ← pow_add])
    (by rw [sheetPole]) _

include ha in
private theorem pairwise_isCoprime_sheetPole :
    Pairwise fun l l' ↦ IsCoprime (sheetPole N a l) (sheetPole N a l') := fun l l' hl ↦
  .prod_left fun k _ ↦ .prod_right fun k' _ ↦
    (isCoprime_X_sub_C_of_isUnit_sub (ha (by simp [hl]))).pow

include hq ha in
/-- On the sheet `l`, the divisor of `ν` at `j` divides the preimage of the divisor of
`restrictScalarsCoweight ν` at `(j, l)`. -/
private theorem mk_splitDivisor_dvd (ν : κ × Fin e → Fin n → ℤ) (j : Fin n) (l : Fin e) :
    AdjoinRoot.mk (sheetPole N a l) (splitDivisor a N ν j) ∣ AdjoinRoot.mk (sheetPole N a l)
      ((splitDivisor b N (restrictScalarsCoweight ν) (finProdFinEquiv (j, l))).comp q) := by
  have hu : IsUnit (AdjoinRoot.mk (sheetPole N a l)
      (∏ l' ∈ Finset.univ.erase l, ∏ k, (X - C (a (k, l'))) ^ (N + ν (k, l') j).toNat)) :=
    AdjoinRoot.isUnit_mk_iff_isCoprime.2 <| .prod_left fun k _ ↦ .prod_right fun l' hl ↦
      .prod_right fun k' _ ↦ (isCoprime_X_sub_C_of_isUnit_sub (ha (by
        simp [(Finset.ne_of_mem_erase hl).symm]))).pow
  rw [splitDivisor_def, Fintype.prod_prod_type_right,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ l), map_mul, hu.mul_right_dvd]
  refine map_dvd _ ?_
  simp only [splitDivisor_def, prod_comp, pow_comp, sub_comp, X_comp, C_comp, hq,
    restrictScalarsCoweight_finProdFinEquiv]
  exact Finset.prod_dvd_prod_of_dvd _ _ fun k _ ↦
    pow_dvd_pow_of_dvd (Finset.dvd_prod_of_mem (fun l ↦ X - C (a (k, l))) (Finset.mem_univ l)) _

include ha in
/-- **Diagonal lattices under restriction of scalars.** Suppose that the differences of the points
`a` are invertible. Then the diagonal lattice of the coweights `restrictScalarsCoweight ν` at the
points `b` is mapped into the diagonal lattice of `ν` at the points `a` by some isomorphism of
windows that is linear along the map `X ↦ q` of window rings. -/
theorem exists_linearEquiv_map_splitWindowPoint {ν : κ × Fin e → Fin n → ℤ}
    (hν : ∀ i j, |ν i j| ≤ N) :
    ∃ θ : (Fin (n * e) → SplitWindowRing b N) ≃ₗ[R] (Fin n → SplitWindowRing a N),
      (∀ c t, θ (c • t) = restrictScalarsWindowRingHom N hq c • θ t) ∧
      ∀ t ∈ (splitWindowPoint b (abs_restrictScalarsCoweight_le hν)).toSubmodule,
        θ t ∈ (splitWindowPoint a hν).toSubmodule := by
  -- `R[X] ⧸ S_a²` is the product over `l` of the rings of the sheets, and each of these is
  -- isomorphic to `R[X] ⧸ S_b²` through `X ↦ q`
  let E := AdjoinRoot.equivPiOfPairwiseCoprime (pairwise_isCoprime_sheetPole (N := N) ha)
    (.of_eq (splitPole_mul_eq_prod_sheetPole (a := a) (N := N)))
  let σ (l : Fin e) := AlgEquiv.ofBijective _ (sheet_bijective (N := N) hq ha l)
  let F : (Fin (n * e) → SplitWindowRing b N) ≃ₗ[R]
      (Fin n → ∀ l, AdjoinRoot (sheetPole N a l)) :=
    (LinearEquiv.funCongrLeft R _ finProdFinEquiv).trans <| (LinearEquiv.curry R _ _ _).trans <|
      .piCongrRight fun _ ↦ .piCongrRight fun l ↦ (σ l).toLinearEquiv
  let θ := F.trans (.piCongrRight fun _ ↦ E.symm.toLinearEquiv)
  have hθ (t j l) : E (θ t j) l = σ l (t (finProdFinEquiv (j, l))) := by
    simp [θ, F]
  refine ⟨θ, fun c t ↦ funext fun j ↦ E.injective (funext fun l ↦ ?_), fun t ht ↦ ?_⟩
  · obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective c
    rw [hθ, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, map_mul, Pi.mul_apply,
      hθ, restrictScalarsWindowRingHom_mk]
    simp [E, σ]
  · rw [mem_splitWindowPoint_iff] at ht ⊢
    refine fun j ↦ (map_dvd_iff E).1 (pi_dvd_iff.2 fun l ↦ ?_)
    rw [hθ, AdjoinRoot.equivPiOfPairwiseCoprime_mk]
    refine (mk_splitDivisor_dvd hq ha ν j l).trans ?_
    simpa [σ] using map_dvd (σ l) (ht (finProdFinEquiv (j, l)))

end Separated

section BaseChange

variable (R' : Type*) [CommRing R'] [Algebra R R']

omit [Fintype κ] in
include hq in
/-- The factorizations of the polynomials `q - b k` persist after a change of the base ring `R`. -/
theorem map_sub_C_eq_prod_X_sub_C (k : κ) :
    q.map (algebraMap R R') - C ((algebraMap R R' ∘ b) k) =
      ∏ l, (X - C ((algebraMap R R' ∘ a) (k, l))) := by
  simpa [Polynomial.map_prod] using congrArg (Polynomial.map (algebraMap R R')) (hq k)

attribute [local instance] splitWindowAlgebra

/-- The isomorphism of windows is compatible with a change of the base ring `R`. -/
theorem restrictScalarsWindowEquiv_algebraMap_comp (t : Fin (n * e) → SplitWindowRing b N) :
    restrictScalarsWindowEquiv n N (map_sub_C_eq_prod_X_sub_C hq R')
        (algebraMap (SplitWindowRing b N) (SplitWindowRing (algebraMap R R' ∘ b) N) ∘ t) =
      algebraMap (SplitWindowRing a N) (SplitWindowRing (algebraMap R R' ∘ a) N) ∘
        restrictScalarsWindowEquiv n N hq t := by
  choose p hp using fun m ↦ AdjoinRoot.mk_surjective (t m)
  obtain rfl : (fun m ↦ AdjoinRoot.mk _ (p m)) = t := funext hp
  have h : algebraMap (SplitWindowRing b N) (SplitWindowRing (algebraMap R R' ∘ b) N) ∘
      (fun m ↦ AdjoinRoot.mk _ (p m)) = fun m ↦ AdjoinRoot.mk _ ((p m).map (algebraMap R R')) :=
    funext fun m ↦ algebraMap_splitWindowRing_mk b R' _
  ext j
  rw [h, Function.comp_apply, restrictScalarsWindowEquiv_mk, restrictScalarsWindowEquiv_mk,
    algebraMap_splitWindowRing_mk]
  simp [Polynomial.map_sum, Polynomial.map_comp]

end BaseChange

end Window

end TauCeti.AffineGrassmannian
