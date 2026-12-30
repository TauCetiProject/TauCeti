/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import TauCeti.RingTheory.MvPolynomial.Dunkl.Pairing
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import TauCeti.RingTheory.MvPolynomial.Finrank
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic

/-!
# Positivity of the Dunkl pairing

Over an ordered field `R` and for a multiplicity `0 ≤ k`, the Dunkl pairing
`[p, q]_k = (p(D) q)(0)` is positive definite: `0 < [p, p]_k` for every nonzero polynomial `p`.
At `k = 0` it is the Fischer pairing. Positivity makes the Dunkl pairing an inner product on the
real polynomials, the setting for orthogonal bases such as the Jack polynomials and for the
expansion of the Dunkl kernel. For negative `k` it can fail: with two variables,
`[X₀, X₀]_k = 1 + k`.

The proof is algebraic, by induction on the degree, and uses no integration. For a homogeneous `q`
of degree `n + 1`, Euler's identity for Dunkl operators
(`TauCeti.two_smul_sum_X_mul_dunkl`) gives `E q = (n + 1) q + k ∑_{i < j} (q - sᵢⱼ q)` for the
Dunkl Euler operator `E = ∑ᵢ Xᵢ Dᵢ`. Write `β(p, q) = ∑ᵢ [Dᵢ p, Dᵢ q]_k`, which is positive
definite in degree `n + 1` by the induction hypothesis in degree `n`, once one knows that only
constants are killed by all Dunkl operators. Since `β` is invariant under transpositions,
`β(q - s q, q) = β(q - s q, q - s q) / 2 ≥ 0`, so `β(E q, q) ≥ (n + 1) β(q, q)`. Adjointness of
`Xᵢ` and `Dᵢ` gives `[E q, E q]_k = β(E q, q)`, which is therefore positive for `q ≠ 0`. Hence `E`
is injective, so bijective, in degree `n + 1`, and `[p, p]_k > 0` for every nonzero `p` of that
degree. The kernel statement follows from the same estimate for the Fischer pairing, the case
`k = 0`, whose positivity is `TauCeti.jetPairing_self_pos`.

## Main results

* `TauCeti.dunklPairing_self_pos`: `0 < [p, p]_k` exactly when `p ≠ 0`, for `0 ≤ k`.
* `TauCeti.dunklPairing_self_nonneg`, `TauCeti.dunklPairing_self_eq_zero`: nonnegativity, and
  `[p, p]_k = 0` only for `p = 0`.
* `TauCeti.posDef_toQuadraticMap_dunklPairing`: the Dunkl pairing is positive definite.

## References

* C. F. Dunkl, *Integral kernels with reflection group invariance*, Canad. J. Math. 43 (1991),
  1213–1227, for the pairing and its positive definiteness for `k ≥ 0`.
* M. Rösler, *Dunkl operators: theory and applications*, arXiv:math/0210366v1 (2002), §2.3,
  where positivity is deduced from a Gaussian integral formula for the pairing; the argument
  here avoids integration.
-/

public section

namespace TauCeti

open MvPolynomial

variable {R σ : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [Fintype σ]
  [DecidableEq σ] {k : R}

omit [LinearOrder R] [IsStrictOrderedRing R] [Fintype σ] in
/-- For a symmetric bilinear form invariant under renaming along the transposition `s`,
`2 β(q - s q, q) = β(q - s q, q - s q)`. -/
private theorem two_mul_apply_sub_rename_swap {β : LinearMap.BilinForm R (MvPolynomial σ R)}
    (hβ : ∀ p q, β p q = β q p) {a b : σ}
    (hs : ∀ p q, β (rename (Equiv.swap a b) p) (rename (Equiv.swap a b) q) = β p q)
    (q : MvPolynomial σ R) :
    2 * β (q - rename (Equiv.swap a b) q) q =
      β (q - rename (Equiv.swap a b) q) (q - rename (Equiv.swap a b) q) := by
  simp only [map_sub, LinearMap.sub_apply, hs]
  rw [hβ q (rename (Equiv.swap a b) q)]
  ring

/-- The estimate behind positivity: if a symmetric bilinear form `β` is invariant under all
transpositions of the variables and nonnegative on the homogeneous polynomials of degree `n`, then
for `0 ≤ k` the Dunkl Euler operator satisfies `n β(q, q) ≤ β(∑ᵢ Xᵢ Dᵢ q, q)` on them. -/
private theorem natCast_mul_le_apply_sum_X_mul_dunkl (hk : 0 ≤ k)
    {β : LinearMap.BilinForm R (MvPolynomial σ R)} (hβ : ∀ p q, β p q = β q p)
    (hs : ∀ a b p q, β (rename (Equiv.swap a b) p) (rename (Equiv.swap a b) q) = β p q)
    {n : ℕ} (hpos : ∀ r : MvPolynomial σ R, r.IsHomogeneous n → 0 ≤ β r r)
    {q : MvPolynomial σ R} (hq : q.IsHomogeneous n) :
    n * β q q ≤ β (∑ i, X i * dunkl k i q) q := by
  have h := congrArg (β · q) (two_smul_sum_X_mul_dunkl k hq)
  simp only [map_nsmul, map_add, map_smul, map_sum, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.sum_apply] at h
  simp only [nsmul_eq_mul, smul_eq_mul, Nat.cast_mul, Nat.cast_ofNat] at h
  have hsum : 0 ≤ ∑ a, ∑ b, β (q - rename (Equiv.swap a b) q) q := by
    refine Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ ?_
    have h2 := two_mul_apply_sub_rename_swap hβ (hs a b) q
    have h3 := hpos _ (hq.sub (hq.rename_isHomogeneous (f := Equiv.swap a b)))
    linarith
  rw [map_sum, LinearMap.sum_apply]
  linarith [mul_nonneg hk hsum]

omit [IsStrictOrderedRing R] [Fintype σ] [DecidableEq σ] in
/-- Nonnegativity of a bilinear form on a set from positivity on its nonzero elements. -/
private theorem self_nonneg_of_pos {β : LinearMap.BilinForm R (MvPolynomial σ R)}
    {P : MvPolynomial σ R → Prop} (h : ∀ r, P r → r ≠ 0 → 0 < β r r) {r : MvPolynomial σ R}
    (hr : P r) : 0 ≤ β r r := by
  rcases eq_or_ne r 0 with rfl | hr0
  · simp
  · exact (h r hr hr0).le

/-- For `0 ≤ k`, a homogeneous polynomial of positive degree killed by all Dunkl operators is zero.
This is `TauCeti.eq_zero_of_forall_dunkl_eq_zero` over an ordered field instead of `ℝ` or `ℂ`,
deduced from the positivity of the Fischer pairing, the Dunkl pairing at `k = 0`. -/
private theorem eq_zero_of_forall_dunkl_eq_zero_of_nonneg (hk : 0 ≤ k) {n : ℕ}
    {q : MvPolynomial σ R} (hq : q.IsHomogeneous (n + 1)) (h : ∀ i, dunkl k i q = 0) : q = 0 := by
  by_contra hq0
  have h1 := natCast_mul_le_apply_sum_X_mul_dunkl hk (dunklPairing_comm 0)
    (fun a b ↦ dunklPairing_rename_rename 0 (Equiv.swap a b))
    (fun r _ ↦ (dunklPairing_zero r r).symm ▸ jetPairing_self_nonneg r) hq
  simp only [h, mul_zero, Finset.sum_const_zero, map_zero, LinearMap.zero_apply] at h1
  have h2 := (dunklPairing_zero q q).symm ▸ jetPairing_self_pos hq0
  have h3 : (0 : R) < (n + 1 : ℕ) := by positivity
  nlinarith

omit [IsStrictOrderedRing R] in
/-- Positivity in degree `n + 1` from positivity on the image of the Dunkl Euler operator
`E = ∑ᵢ Xᵢ Dᵢ`: if `0 < [E q, E q]_k` for every nonzero `q` of degree `n + 1`, then `E` is
injective, hence bijective, in that degree. -/
private theorem dunklPairing_self_pos_of_sum_X_mul_dunkl {n : ℕ}
    (hE : ∀ q : MvPolynomial σ R, q.IsHomogeneous (n + 1) → q ≠ 0 →
      0 < dunklPairing k (∑ i, X i * dunkl k i q) (∑ i, X i * dunkl k i q))
    {p : MvPolynomial σ R} (hp : p.IsHomogeneous (n + 1)) (hp0 : p ≠ 0) :
    0 < dunklPairing k p p := by
  set E : Module.End R (MvPolynomial σ R) :=
    ∑ i, LinearMap.mulLeft R (X i) ∘ₗ dunkl k i with hEdef
  have hEapply (q : MvPolynomial σ R) : E q = ∑ i, X i * dunkl k i q := by
    simp [hEdef, LinearMap.sum_apply]
  simp only [← hEapply] at hE
  let V := homogeneousSubmodule σ R (n + 1)
  have hmaps : ∀ q ∈ V, E q ∈ V := by
    intro q hq
    rw [mem_homogeneousSubmodule] at hq ⊢
    rw [hEapply]
    refine IsHomogeneous.sum _ _ _ fun i _ ↦ ?_
    simpa [add_comm] using (isHomogeneous_X R i).mul (dunkl_isHomogeneous k i hq)
  have hinj : Function.Injective (E.restrict hmaps) := by
    refine (injective_iff_map_eq_zero _).2 fun q hq ↦ ?_
    by_contra hq0
    have h := hE q ((mem_homogeneousSubmodule _ _).1 q.property) fun h ↦ hq0 (Subtype.ext h)
    have h0 : E q = 0 := congrArg Subtype.val hq
    simp [h0] at h
  obtain ⟨q, hq⟩ :=
    LinearMap.injective_iff_surjective.1 hinj ⟨p, (mem_homogeneousSubmodule _ _).2 hp⟩
  have hpq : E q = p := congrArg Subtype.val hq
  rw [← hpq]
  refine hE q ((mem_homogeneousSubmodule _ _).1 q.property) fun h ↦ hp0 ?_
  rw [← hpq, h, map_zero]

/-- The induction step: positivity in degree `n` gives positivity in degree `n + 1`. -/
private theorem dunklPairing_self_pos_succ (hk : 0 ≤ k) {n : ℕ}
    (ih : ∀ r : MvPolynomial σ R, r.IsHomogeneous n → r ≠ 0 → 0 < dunklPairing k r r)
    {p : MvPolynomial σ R} (hp : p.IsHomogeneous (n + 1)) (hp0 : p ≠ 0) :
    0 < dunklPairing k p p := by
  have hD {q : MvPolynomial σ R} (hq : q.IsHomogeneous (n + 1)) (i : σ) :
      (dunkl k i q).IsHomogeneous n := by
    simpa using dunkl_isHomogeneous k i hq
  -- The form `β(p, q) = ∑ᵢ [Dᵢ p, Dᵢ q]_k`, positive definite in degree `n + 1`.
  set β : LinearMap.BilinForm R (MvPolynomial σ R) :=
    ∑ i, (dunklPairing k).compl₁₂ (dunkl k i) (dunkl k i) with hβdef
  have hβ (p q : MvPolynomial σ R) : β p q = ∑ i, dunklPairing k (dunkl k i p) (dunkl k i q) := by
    simp [hβdef, LinearMap.sum_apply]
  have hβsymm (p q : MvPolynomial σ R) : β p q = β q p := by
    simp only [hβ, dunklPairing_comm k (dunkl k _ p)]
  have hβswap (a b : σ) (p q : MvPolynomial σ R) :
      β (rename (Equiv.swap a b) p) (rename (Equiv.swap a b) q) = β p q := by
    have hr (f : MvPolynomial σ R) (i : σ) : dunkl k i (rename (Equiv.swap a b) f) =
        rename (Equiv.swap a b) (dunkl k (Equiv.swap a b i) f) := by
      rw [rename_dunkl, Equiv.swap_apply_self]
    simp only [hβ, hr, dunklPairing_rename_rename]
    exact Equiv.sum_comp (Equiv.swap a b) fun i ↦ dunklPairing k (dunkl k i p) (dunkl k i q)
  have hβpos {q : MvPolynomial σ R} (hq : q.IsHomogeneous (n + 1)) : 0 ≤ β q q := by
    rw [hβ]
    exact Finset.sum_nonneg fun i _ ↦ self_nonneg_of_pos ih (hD hq i)
  have hβpos' {q : MvPolynomial σ R} (hq : q.IsHomogeneous (n + 1)) (hq0 : q ≠ 0) :
      0 < β q q := by
    obtain ⟨i, hi⟩ : ∃ i, dunkl k i q ≠ 0 := by
      by_contra! h
      exact hq0 (eq_zero_of_forall_dunkl_eq_zero_of_nonneg hk hq h)
    rw [hβ]
    exact Finset.sum_pos' (fun j _ ↦ self_nonneg_of_pos ih (hD hq j))
      ⟨i, Finset.mem_univ i, ih _ (hD hq i) hi⟩
  -- `[E q, E q]_k = β(E q, q) ≥ (n + 1) β(q, q)` for the Dunkl Euler operator `E`.
  refine dunklPairing_self_pos_of_sum_X_mul_dunkl (fun q hq hq0 ↦ ?_) hp hp0
  have h1 : dunklPairing k (∑ i, X i * dunkl k i q) (∑ i, X i * dunkl k i q) =
      β (∑ i, X i * dunkl k i q) q := by
    rw [map_sum, hβ]
    simp_rw [dunklPairing_X_mul_right]
  rw [h1]
  refine lt_of_lt_of_le ?_ (natCast_mul_le_apply_sum_X_mul_dunkl hk hβsymm hβswap
    (fun r hr ↦ hβpos hr) hq)
  exact mul_pos (by positivity) (hβpos' hq hq0)

/-- Positivity on the nonzero homogeneous polynomials. -/
private theorem dunklPairing_self_pos_of_isHomogeneous (hk : 0 ≤ k) {n : ℕ}
    {p : MvPolynomial σ R} (hp : p.IsHomogeneous n) (hp0 : p ≠ 0) :
    0 < dunklPairing k p p := by
  induction n generalizing p with
  | zero =>
    rw [hp.eq_C_constantCoeff] at hp0 ⊢
    have hc : constantCoeff p ≠ 0 := fun h ↦ hp0 (by rw [h, C_0])
    rw [dunklPairing_C_left, constantCoeff_C]
    exact mul_self_pos.2 hc
  | succ n ih => exact dunklPairing_self_pos_succ hk (fun r hr hr0 ↦ ih hr hr0) hp hp0

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- The Dunkl pairing of a polynomial with itself is the sum of those of its homogeneous
components. -/
private theorem dunklPairing_self_eq_sum (k : R) (p : MvPolynomial σ R) :
    dunklPairing k p p = ∑ m ∈ Finset.range (p.totalDegree + 1),
      dunklPairing k (homogeneousComponent m p) (homogeneousComponent m p) := by
  conv_lhs => rw [← sum_homogeneousComponent p]
  simp only [map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_eq_single_of_mem a ha fun b _ hba ↦ ?_
  exact dunklPairing_eq_zero_of_isHomogeneous k (homogeneousComponent_isHomogeneous _ p)
    (homogeneousComponent_isHomogeneous _ p) (by omega)

/-- **Positivity of the Dunkl pairing**: for `0 ≤ k`, `0 < [p, p]_k` exactly when `p ≠ 0`. -/
theorem dunklPairing_self_pos (hk : 0 ≤ k) {p : MvPolynomial σ R} :
    0 < dunklPairing k p p ↔ p ≠ 0 := by
  refine ⟨fun h hp ↦ by simp [hp] at h, fun hp ↦ ?_⟩
  obtain ⟨m, hm⟩ : ∃ m, homogeneousComponent m p ≠ 0 := by
    by_contra! h
    exact hp (by rw [← sum_homogeneousComponent p]; simp [h])
  rw [dunklPairing_self_eq_sum]
  refine Finset.sum_pos'
    (fun a _ ↦ self_nonneg_of_pos (fun r hr hr0 ↦ dunklPairing_self_pos_of_isHomogeneous hk hr hr0)
      (homogeneousComponent_isHomogeneous a p))
    ⟨m, Finset.mem_range.2 (Nat.lt_succ_of_le ?_),
      dunklPairing_self_pos_of_isHomogeneous hk (homogeneousComponent_isHomogeneous m p) hm⟩
  by_contra! h
  exact hm (homogeneousComponent_eq_zero m p h)

/-- For `0 ≤ k` the Dunkl pairing of a polynomial with itself is nonnegative. -/
theorem dunklPairing_self_nonneg (hk : 0 ≤ k) (p : MvPolynomial σ R) :
    0 ≤ dunklPairing k p p := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  · exact ((dunklPairing_self_pos hk).2 hp).le

/-- For `0 ≤ k` the Dunkl pairing of a polynomial with itself vanishes only at `0`. -/
theorem dunklPairing_self_eq_zero (hk : 0 ≤ k) {p : MvPolynomial σ R} :
    dunklPairing k p p = 0 ↔ p = 0 :=
  ⟨fun h ↦ by_contra fun hp ↦ ((dunklPairing_self_pos hk).2 hp).ne' h, fun h ↦ by simp [h]⟩

/-- **The Dunkl pairing is positive definite** for `0 ≤ k`. -/
theorem posDef_toQuadraticMap_dunklPairing (hk : 0 ≤ k) :
    (LinearMap.BilinMap.toQuadraticMap (dunklPairing (σ := σ) k)).PosDef :=
  fun _ hp ↦ (dunklPairing_self_pos hk).2 hp

end TauCeti
