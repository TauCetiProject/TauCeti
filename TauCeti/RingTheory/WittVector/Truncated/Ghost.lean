/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.WittVector.Truncated
public import Mathlib.RingTheory.WittVector.Verschiebung
public import Mathlib.Algebra.Ring.Pi

import Mathlib.RingTheory.WittVector.Teichmuller
import TauCeti.RingTheory.WittVector.Ramified.PTypical
import TauCeti.RingTheory.WittVector.Units

/-!
# Ghost components of truncated Witt vectors

The first `n` ghost components of a Witt vector depend only on its truncation
to length `n`; together they form the ghost map `W_n(R) → R ^ n`
(`TruncatedWittVector.ghostMap`). When multiplication by `p` on the coefficient ring is
injective, these components determine the entire truncated vector
(`TruncatedWittVector.ghostMap_injective`).

Over any commutative ring the cokernel of the ghost map is killed by `p ^ (n - 1)`
(`TruncatedWittVector.exists_ghostMap_eq_pow_smul`). The ghost vector of `p ^ (n - 1 - j) V^j [a]`
is `p ^ (n - 1)` times `(0, …, 0, a, a ^ p, a ^ (p ^ 2), …)`, with `a` in position `j`
(`WittVector.ghostComponent_iterate_verschiebung`), so subtracting these vectors clears the
entries of `p ^ (n - 1) • y` one position at a time. For a `p`-torsion-free ring the ghost map is
therefore a bounded isogeny, the input of Bhatt–Morrow–Scholze's proof that `W_r(O_C)` is
coherent.

## References

* Langer and Zink, *De Rham–Witt cohomology for a proper and smooth morphism*,
  §1.1.
* B. Bhatt, M. Morrow and P. Scholze, *Integral `p`-adic Hodge theory*,
  Publ. Math. IHÉS 128 (2018), proof of Proposition 3.24.
-/

public section

namespace WittVector

variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]

/-- The ghost components of an iterated Verschiebung: `V^j x` has ghost component `p ^ j` times the
`(m - j)`th ghost component of `x` in positions `m ≥ j`, and `0` below. -/
theorem ghostComponent_iterate_verschiebung (x : WittVector p R) (j m : ℕ) :
    ghostComponent m (verschiebung^[j] x) =
      if j ≤ m then (p : R) ^ j * ghostComponent (m - j) x else 0 := by
  induction j generalizing m with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    cases m with
    | zero => simp [ghostComponent_zero_verschiebung]
    | succ m =>
      rw [ghostComponent_verschiebung, ih]
      split_ifs with hjm hjm' hjm'
      · rw [pow_succ', mul_assoc, Nat.add_sub_add_right]
      · omega
      · omega
      · rw [mul_zero]

end WittVector

namespace TruncatedWittVector

open scoped nonZeroDivisors

variable {p n : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]

/-- The `i`th ghost component of a Witt vector truncated to length `n`. -/
noncomputable def ghostComponent (i : Fin n) : TruncatedWittVector p n R →+* R :=
  (WittVector.truncate n).liftOfRightInverse out truncateFun_out
    ⟨WittVector.ghostComponent i.val, by
      intro x hx
      rw [WittVector.mem_ker_truncate] at hx
      rw [RingHom.mem_ker, WittVector.ghostComponent_apply, aeval_wittPolynomial]
      apply Finset.sum_eq_zero
      intro j hj
      have hj' := Finset.mem_range.mp hj
      rw [hx j (hj'.trans_le i.isLt), zero_pow, mul_zero]
      exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩

/-- Computing a retained ghost component commutes with truncation from full Witt vectors. -/
@[simp]
theorem ghostComponent_wittVector_truncate (i : Fin n) (x : WittVector p R) :
    ghostComponent i (WittVector.truncate n x) = WittVector.ghostComponent i.val x :=
  RingHom.liftOfRightInverse_comp_apply _ _ _ _ _

/-- The finite ghost component is the full ghost component of the zero-padded vector. -/
theorem ghostComponent_apply (i : Fin n) (x : TruncatedWittVector p n R) :
    ghostComponent i x = WittVector.ghostComponent i.val x.out := by
  have hout : WittVector.truncate n x.out = x := truncateFun_out x
  simpa only [hout] using ghostComponent_wittVector_truncate i x.out

/-- Restriction preserves each retained ghost component. -/
@[simp]
theorem ghostComponent_truncate {m : ℕ} (h : n ≤ m) (i : Fin n)
    (x : TruncatedWittVector p m R) :
    ghostComponent i (truncate h x) = ghostComponent (Fin.castLE h i) x := by
  obtain ⟨x, rfl⟩ := WittVector.truncate_surjective p m R x
  simp only [truncate_wittVector_truncate, ghostComponent_wittVector_truncate, Fin.val_castLE]

/-- The zeroth ghost component of a nonempty truncation is its zeroth Witt coordinate. -/
@[simp low]
theorem ghostComponent_zero (x : TruncatedWittVector p (n + 1) R) :
    ghostComponent 0 x = x.coeff 0 := by
  obtain ⟨x, rfl⟩ := WittVector.truncate_surjective p (n + 1) R x
  simp only [ghostComponent_wittVector_truncate, WittVector.ghostComponent_apply,
    WittVector.coeff_truncate, Fin.val_zero, wittPolynomial_zero, MvPolynomial.aeval_X]

/-- At every length at least two, the first ghost component is `x₀ ^ p + p * x₁`. -/
theorem ghostComponent_one (x : TruncatedWittVector p (n + 2) R) :
    ghostComponent 1 x = x.coeff 0 ^ p + p * x.coeff 1 := by
  obtain ⟨x, rfl⟩ := WittVector.truncate_surjective p (n + 2) R x
  simp only [ghostComponent_wittVector_truncate, WittVector.ghostComponent_one,
    WittVector.coeff_truncate, Fin.val_zero, Fin.val_one]

/-- The ghost map of Witt vectors truncated to length `n`: it sends `x` to its `n` retained ghost
components. -/
noncomputable def ghostMap : TruncatedWittVector p n R →+* (Fin n → R) :=
  RingHom.pi fun i ↦ ghostComponent i

@[simp]
theorem ghostMap_apply (x : TruncatedWittVector p n R) (i : Fin n) :
    ghostMap x i = ghostComponent i x :=
  (rfl)

/-- If `p` is a nonzerodivisor, the retained ghost components determine a truncated Witt vector. -/
theorem ghostMap_injective (hp : (p : R) ∈ R⁰) :
    Function.Injective (ghostMap : TruncatedWittVector p n R →+* (Fin n → R)) := by
  intro x y h
  ext i
  have hp' : algebraMap ℤ R (p : ℤ) ∈ R⁰ := by simpa using hp
  have hi := TauCeti.eq_of_forall_le_ramifiedGhost_eq (q := p)
    (x := x.out.coeff) (y := y.out.coeff) (n := i.val) hp' (fun j hj ↦ by
      have hghost := congrFun h (⟨j, hj.trans_lt i.isLt⟩ : Fin n)
      simpa only [ghostMap_apply, ghostComponent_apply,
        TauCeti.ramifiedGhost_natCast_self_coeff] using hghost)
    i.val le_rfl
  simpa only [coeff_out] using hi

/-- **The cokernel of the ghost map is killed by `p ^ (n - 1)`.** For every `y : Fin n → R` there is
a truncated Witt vector whose ghost vector is `p ^ (n - 1) • y`; no hypothesis on `R` is needed.
The preimage is a sum of the vectors `p ^ (n - 1 - j) V^j [a]`. -/
theorem exists_ghostMap_eq_pow_smul (y : Fin n → R) :
    ∃ x : TruncatedWittVector p n R, ghostMap x = p ^ (n - 1) • y := by
  -- Induct on the number `k` of trailing positions in which `y` may be nonzero.
  suffices h : ∀ k (y : Fin n → R), (∀ m : Fin n, m.val + k < n → y m = 0) →
      ∃ x : TruncatedWittVector p n R, ghostMap x = p ^ (n - 1) • y from
    h n y fun m hm ↦ by omega
  intro k
  induction k with
  | zero =>
    intro y hy
    refine ⟨0, funext fun m ↦ ?_⟩
    simp [hy m (by simp)]
  | succ k ih =>
    intro y hy
    by_cases hk : n ≤ k
    · exact ih y fun m hm ↦ by omega
    -- Clear position `j = n - (k + 1)` with `p ^ (n - 1 - j) V^j [y j]`.
    set j := n - (k + 1)
    have hjn : j < n := by omega
    set a := y ⟨j, hjn⟩
    let z : WittVector p R := (p : WittVector p R) ^ (n - 1 - j) *
      (WittVector.verschiebung^[j] (WittVector.teichmuller p a))
    have hz (m : Fin n) : ghostMap (WittVector.truncate n z) m =
        p ^ (n - 1) * if j ≤ m.val then a ^ p ^ (m.val - j) else 0 := by
      simp only [z, ghostMap_apply, ghostComponent_wittVector_truncate, map_mul, map_pow,
        map_natCast, WittVector.ghostComponent_iterate_verschiebung,
        WittVector.ghostComponent_teichmuller]
      split_ifs
      · rw [← mul_assoc, ← pow_add]
        congr 2
        omega
      · simp
    let y' : Fin n → R := fun m ↦ y m - if j ≤ m.val then a ^ p ^ (m.val - j) else 0
    obtain ⟨x, hx⟩ := ih y' fun m hm ↦ by
      rcases lt_or_eq_of_le (show m.val ≤ j by omega) with hmj | hmj
      · simp [y', hy m (by omega), not_le.mpr hmj]
      · have hm : m = ⟨j, hjn⟩ := Fin.ext hmj
        simp [y', a, hm]
    refine ⟨x + WittVector.truncate n z, funext fun m ↦ ?_⟩
    rw [map_add, Pi.add_apply, hx, hz, Pi.smul_apply, Pi.smul_apply, nsmul_eq_mul, nsmul_eq_mul,
      Nat.cast_pow, ← mul_add]
    simp [y']

end TruncatedWittVector
