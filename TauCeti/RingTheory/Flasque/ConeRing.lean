/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Flasque.InfiniteSum
import Mathlib.LinearAlgebra.Finsupp.Pi
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# The cone ring

The *cone ring* of a ring `R` is the ring of infinite matrices over `R` with finitely many nonzero
entries in each row and in each column. Column-finite matrices indexed by `ι × ι` are the
endomorphisms of the right module `R^(ι)` of finitely supported functions: the entry of `f` in row
`i` and column `j` is `f (single j 1) i`. So the cone ring is defined as the subring
`TauCeti.coneRing ι R` of `End(R^(ι))` of the endomorphisms with finite rows. The usual cone ring
is the case `ι = ℕ`. No uniform bound is imposed on the numbers of nonzero entries.

A bijection `ℕ × ι ≃ ι` cuts such a matrix into blocks indexed by `ℕ × ℕ`. The block diagonal
matrix `r^∞` with all diagonal blocks equal to `r` is then an infinite sum of copies of `r`, and
this makes the cone ring an infinite sum ring. In particular the cone ring is flasque
for every infinite `ι`.

## Main definitions

* `TauCeti.coneRing ι R`: the ring of row-and-column-finite `ι × ι` matrices over `R`.
* `TauCeti.coneRingInfiniteSumData`: the infinite sum data on the cone ring given by a bijection
  `ℕ × ι ≃ ι`.

## Main results

* `TauCeti.mem_coneRing_iff` and `TauCeti.mem_coneRing_iff_exists_finset`: the rows of `f` are
  finite exactly when each coordinate of `f v` depends only on finitely many coordinates of `v`.
* `TauCeti.isFlasqueRing_coneRing`: the cone ring is flasque.

## References

* C. A. Weibel, *The K-book*, Grad. Stud. Math. 145 (2013), Chapter I, Exercise 1.8, p. 5, for the
  cone ring, and Chapter II, Example 2.1.3, p. 69, for flasque rings.
-/

public section

open MulOpposite Finsupp

namespace TauCeti

section

variable {ι R : Type*} [Ring R]

/-- A linear map has finite `i`-th row exactly when the `i`-th coordinate of its values depends only
on finitely many coordinates of the argument. -/
private theorem finite_row_iff (f : Module.End Rᵐᵒᵖ (ι →₀ R)) (i : ι) :
    {j | f (single j 1) i ≠ 0}.Finite ↔
      ∃ K : Finset ι, ∀ v : ι →₀ R, (∀ k ∈ K, v k = 0) → f v i = 0 := by
  refine ⟨fun h ↦ ⟨h.toFinset, fun v hv ↦ ?_⟩, fun ⟨K, hK⟩ ↦ K.finite_toSet.subset fun j hj ↦ ?_⟩
  · have hf : f v i = v.sum fun k r ↦ f (single k 1) i * r := by
      conv_lhs => rw [← v.sum_single]
      rw [Finsupp.sum, map_sum, sum_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have : single k (v k) = op (v k) • single k (1 : R) := by simp
      rw [this, map_smul, smul_apply, op_smul_eq_mul]
    rw [hf]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk : f (single k 1) i = 0
    · simp [hk]
    · simp [hv k (by simpa using hk)]
  · by_contra hjK
    exact hj (hK _ fun k hk ↦ single_eq_of_ne (ne_of_mem_of_not_mem hk hjK))

variable (ι R) in
/-- **The cone ring**: the ring of `ι × ι` matrices over `R` with finite rows and columns, as the
subring of the endomorphisms of the right module `ι →₀ R` with finitely many nonzero entries
`f (single j 1) i` in each row `i`. The columns `f (single j 1)` are finite by construction. -/
def coneRing : Subring (Module.End Rᵐᵒᵖ (ι →₀ R)) where
  carrier := {f | ∀ i, {j | f (single j 1) i ≠ 0}.Finite}
  mul_mem' {f g} hf hg i := by
    classical
    obtain ⟨K, hK⟩ := (finite_row_iff f i).1 (hf i)
    choose L hL using fun k ↦ (finite_row_iff g k).1 (hg k)
    exact (finite_row_iff (f * g) i).2 ⟨K.biUnion L, fun v hv ↦ hK _ fun k hk ↦
      hL k v fun l hl ↦ hv l (Finset.mem_biUnion.2 ⟨k, hk, hl⟩)⟩
  one_mem' i := (finite_row_iff 1 i).2 ⟨{i}, fun v hv ↦ hv i (by simp)⟩
  add_mem' {f g} hf hg i := by
    classical
    obtain ⟨K, hK⟩ := (finite_row_iff f i).1 (hf i)
    obtain ⟨L, hL⟩ := (finite_row_iff g i).1 (hg i)
    refine (finite_row_iff (f + g) i).2 ⟨K ∪ L, fun v hv ↦ ?_⟩
    simp [hK v fun k hk ↦ hv k (by simp [hk]), hL v fun k hk ↦ hv k (by simp [hk])]
  zero_mem' i := by simp
  neg_mem' {f} hf i := by simpa using hf i

/-- An endomorphism is in the cone ring exactly when its rows are finite. -/
theorem mem_coneRing_iff {f : Module.End Rᵐᵒᵖ (ι →₀ R)} :
    f ∈ coneRing ι R ↔ ∀ i, {j | f (single j 1) i ≠ 0}.Finite := .rfl

/-- An endomorphism `f` is in the cone ring exactly when each coordinate of `f v` depends only on
finitely many coordinates of `v`. -/
theorem mem_coneRing_iff_exists_finset {f : Module.End Rᵐᵒᵖ (ι →₀ R)} :
    f ∈ coneRing ι R ↔
      ∀ i, ∃ K : Finset ι, ∀ v : ι →₀ R, (∀ k ∈ K, v k = 0) → f v i = 0 :=
  forall_congr' (finite_row_iff f)

/-- Membership in the cone ring, checked on rows indexed by `ℕ × ι ≃ ι`. -/
private theorem mem_coneRing_of_equiv (e : ℕ × ι ≃ ι) {f : Module.End Rᵐᵒᵖ (ι →₀ R)}
    (h : ∀ n i, ∃ K : Finset ι, ∀ v : ι →₀ R, (∀ k ∈ K, v k = 0) → f v (e (n, i)) = 0) :
    f ∈ coneRing ι R :=
  mem_coneRing_iff_exists_finset.2 <| e.forall_congr_right.1 fun x ↦ h x.1 x.2

/-- The decomposition of `ι →₀ R` into countably many copies of itself given by a bijection
`ℕ × ι ≃ ι`. -/
private noncomputable def blockEquiv (e : ℕ × ι ≃ ι) : (ℕ →₀ ι →₀ R) ≃ₗ[Rᵐᵒᵖ] (ι →₀ R) :=
  (curryLinearEquiv Rᵐᵒᵖ).symm ≪≫ₗ Finsupp.domLCongr e

private theorem apply_eq_blockEquiv_symm_apply (e : ℕ × ι ≃ ι) (v : ι →₀ R) (n : ℕ) (i : ι) :
    v (e (n, i)) = (blockEquiv e).symm v n i := by
  simp [blockEquiv]

/-- **The cone ring is an infinite sum ring.** A bijection `ℕ × ι ≃ ι` identifies `ι →₀ R` with
countably many copies of itself. The infinite sum data of the endomorphism ring given by this
identification consists of matrices with finite rows, and `r ↦ r^∞`, which repeats `r` along the
diagonal, preserves the finiteness of rows. -/
noncomputable def coneRingInfiniteSumData (e : ℕ × ι ≃ ι) : InfiniteSumData (coneRing ι R) :=
  (InfiniteSumData.ofFinsuppEquiv (blockEquiv e)).restrict (coneRing ι R)
    (mem_coneRing_iff_exists_finset.2 fun i ↦ ⟨{e (0, i)}, fun v hv ↦ by
      simpa [apply_eq_blockEquiv_symm_apply] using hv⟩)
    (mem_coneRing_of_equiv e fun n i ↦ ⟨{e (n + 1, i)}, fun v hv ↦ by
      simpa [apply_eq_blockEquiv_symm_apply] using hv⟩)
    (mem_coneRing_of_equiv e fun n i ↦ ⟨{i}, fun v hv ↦ by
      cases n with
      | zero => simpa [apply_eq_blockEquiv_symm_apply] using hv
      | succ n => simp [apply_eq_blockEquiv_symm_apply]⟩)
    (mem_coneRing_of_equiv e fun n i ↦ by
      cases n with
      | zero => exact ⟨∅, fun v _ ↦ by simp [apply_eq_blockEquiv_symm_apply]⟩
      | succ n => exact ⟨{e (n, i)}, fun v hv ↦ by
          simpa [apply_eq_blockEquiv_symm_apply] using hv⟩)
    fun f hf ↦ mem_coneRing_of_equiv e fun n i ↦ by
      obtain ⟨K, hK⟩ := mem_coneRing_iff_exists_finset.1 hf i
      refine ⟨K.map ⟨fun k ↦ e (n, k), fun k l h ↦ by simpa using h⟩, fun v hv ↦ ?_⟩
      rw [apply_eq_blockEquiv_symm_apply, InfiniteSumData.symm_ofFinsuppEquiv_infty_apply]
      exact hK _ fun k hk ↦ by
        rw [← apply_eq_blockEquiv_symm_apply]
        exact hv _ (Finset.mem_map_of_mem _ hk)

end

/-- **The cone ring is flasque**, for every infinite index type. -/
instance isFlasqueRing_coneRing (ι R : Type*) [Infinite ι] [Ring R] :
    IsFlasqueRing (coneRing ι R) := by
  have h : Cardinal.mk (ℕ × ι) = Cardinal.mk ι := by simp
  exact (coneRingInfiniteSumData (Cardinal.eq.1 h).some).isFlasqueRing

end TauCeti
