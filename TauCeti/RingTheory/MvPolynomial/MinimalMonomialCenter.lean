/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Ideal.AffineBlowup.Coordinates
public import TauCeti.RingTheory.MvPolynomial.OrderAt

/-!
# Minimal monomial centres and the decrease of monomial order

At the end of the Bierstone–Milman desingularization algorithm the remaining marked ideal is a
monomial `M = ∏ₕ xₕ ^ eₕ` in the equations of the boundary hypersurfaces, with a mark `d`. In
the weights `Ωₕ = eₕ / d` of the source, a point `a` lies in the cosupport of `(M, d)` when the
weights of the hypersurfaces through `a` add up to at least one. A *minimal monomial centre* is
a set `s` of boundary components whose weights add up to at least one, and for which the excess
`∑_{j ∈ s} Ωⱼ - 1` is smaller than every weight `Ωᵢ`, `i ∈ s`. The algorithm blows up the
intersection of such a set of hypersurfaces.

This file works in the coordinate model, with the boundary hypersurfaces the coordinate
hyperplanes `Xᵢ = 0` of a polynomial ring and the weights recorded by their numerators: the
exponents `e : σ →₀ ℕ` with the common mark `d`. Every transformed weight below again has
numerator a natural number over the same mark `d`, which is how the fixed common mark bounds the
denominators of the weights.

* `TauCeti.IsMinimalMonomialCenter e d s` is the predicate above. It holds exactly when removing
  any one element of `s` drops the sum of the exponents below `d`
  (`TauCeti.isMinimalMonomialCenter_iff_sum_erase_lt`), that is, when `s` is minimal among the
  sets whose exponents add up to at least `d` (`TauCeti.isMinimalMonomialCenter_iff_minimal`).
  A point `a` lies in the cosupport of the marked monomial `(Xᵉ, d)` exactly when some minimal
  monomial centre consists of coordinates vanishing at `a`
  (`TauCeti.natCast_le_orderAt_monomial_iff`).
* In the chart of the pivot variable `Xₚ` of the blowup of `{Xᵢ = 0 : i ∈ s}`, the pullback of
  `Xᵉ` is `Xₚ ^ d` times the monomial with exponents `TauCeti.monomialControlledExponent e d s p`:
  the new exceptional hypersurface `Xₚ = 0` gets the exponent `∑_{j ∈ s} eⱼ - d` and every other
  exponent is unchanged (`TauCeti.coordinateBlowupSubst_monomial_eq_X_pow_mul`).
* `TauCeti.orderAt_monomialControlledExponent_lt`: blowing up a minimal monomial centre strictly
  lowers the order of the monomial, from a point of the centre to every point of the chart over
  it. In weights, the sum `μ` of the weights of the boundary components through the point
  decreases.

## References

* E. Bierstone and P. D. Milman, *Canonical desingularization in characteristic zero by blowing
  up the maximum strata of a local invariant*, Invent. Math. 128 (1997), Theorem 1.14(4), p. 220,
  and its proof at the end of §6, pp. 259–260.
-/

public section

namespace TauCeti

open MvPolynomial

variable {σ : Type*}

section Combinatorics

/-- A set `s` of coordinates is a minimal monomial centre for the exponents `e` and the mark `d`
when the exponents along `s` add up to at least `d`, and the excess `∑_{j ∈ s} e j - d` is
smaller than each exponent `e i`, `i ∈ s`. -/
def IsMinimalMonomialCenter (e : σ →₀ ℕ) (d : ℕ) (s : Finset σ) : Prop :=
  d ≤ ∑ j ∈ s, e j ∧ ∀ i ∈ s, ∑ j ∈ s, e j - d < e i

variable {e : σ →₀ ℕ} {d : ℕ} {s t : Finset σ}

theorem isMinimalMonomialCenter_iff :
    IsMinimalMonomialCenter e d s ↔ d ≤ ∑ j ∈ s, e j ∧ ∀ i ∈ s, ∑ j ∈ s, e j - d < e i :=
  Iff.rfl

/-- A minimal monomial centre is a set whose exponents add up to at least `d`, but where removing
any one element drops the sum below `d`. -/
theorem isMinimalMonomialCenter_iff_sum_erase_lt [DecidableEq σ] :
    IsMinimalMonomialCenter e d s ↔ d ≤ ∑ j ∈ s, e j ∧ ∀ i ∈ s, ∑ j ∈ s.erase i, e j < d := by
  refine and_congr_right fun hd ↦ forall₂_congr fun i hi ↦ ?_
  rw [← Finset.add_sum_erase s e hi] at hd ⊢
  omega

/-- The minimal monomial centres are the minimal sets, for inclusion, whose exponents add up to
at least `d`. -/
theorem isMinimalMonomialCenter_iff_minimal :
    IsMinimalMonomialCenter e d s ↔ Minimal (fun t : Finset σ ↦ d ≤ ∑ j ∈ t, e j) s := by
  classical
  rw [Finset.minimal_iff_forall_erase fun _ _ ht hts ↦
      ht.trans (Finset.sum_le_sum_of_subset hts),
    isMinimalMonomialCenter_iff_sum_erase_lt]
  simp only [not_le]

/-- The exponents along a minimal monomial centre add up to at least the mark. -/
theorem IsMinimalMonomialCenter.le_sum (hs : IsMinimalMonomialCenter e d s) :
    d ≤ ∑ j ∈ s, e j :=
  hs.1

/-- The excess of the exponents along a minimal monomial centre over the mark is smaller than
each exponent of the centre. -/
theorem IsMinimalMonomialCenter.sum_sub_lt (hs : IsMinimalMonomialCenter e d s) {i : σ}
    (hi : i ∈ s) : ∑ j ∈ s, e j - d < e i :=
  hs.2 i hi

/-- Every set whose exponents add up to at least `d` contains a minimal monomial centre. -/
theorem exists_isMinimalMonomialCenter_subset (h : d ≤ ∑ j ∈ t, e j) :
    ∃ s ⊆ t, IsMinimalMonomialCenter e d s := by
  obtain ⟨s, hst, hs⟩ :=
    exists_minimal_le_of_wellFoundedLT (fun t : Finset σ ↦ d ≤ ∑ j ∈ t, e j) t h
  exact ⟨s, hst, isMinimalMonomialCenter_iff_minimal.mpr hs⟩

/-- Removing one element from a minimal monomial centre drops the sum of the exponents
below `d`. -/
theorem IsMinimalMonomialCenter.sum_erase_lt [DecidableEq σ] (hs : IsMinimalMonomialCenter e d s)
    {i : σ} (hi : i ∈ s) : ∑ j ∈ s.erase i, e j < d :=
  (isMinimalMonomialCenter_iff_sum_erase_lt.mp hs).2 i hi

/-- The exponents of the controlled transform of the marked monomial `(Xᵉ, d)` in the chart of
the pivot variable `Xₚ` of the blowup with coordinate centre `s`: the exponent of the new
exceptional hypersurface `Xₚ = 0` is the excess `∑_{j ∈ s} e j - d`, and every other exponent is
unchanged. -/
noncomputable def monomialControlledExponent (e : σ →₀ ℕ) (d : ℕ) (s : Finset σ) (p : σ) :
    σ →₀ ℕ :=
  e.update p (∑ j ∈ s, e j - d)

variable {p i : σ}

@[simp]
theorem monomialControlledExponent_apply_self :
    monomialControlledExponent e d s p p = ∑ j ∈ s, e j - d := by
  classical
  simp [monomialControlledExponent, Finsupp.update_apply]

@[simp]
theorem monomialControlledExponent_apply_of_ne (h : i ≠ p) :
    monomialControlledExponent e d s p i = e i := by
  classical
  simp [monomialControlledExponent, Finsupp.update_apply, h]

/-- Blowing up a minimal monomial centre, the exponent of the new exceptional hypersurface is
smaller than the exponent of each hypersurface of the centre. -/
theorem IsMinimalMonomialCenter.monomialControlledExponent_apply_self_lt
    (hs : IsMinimalMonomialCenter e d s) (hi : i ∈ s) :
    monomialControlledExponent e d s p p < e i := by
  rw [monomialControlledExponent_apply_self]
  exact hs.sum_sub_lt hi

end Combinatorics

section Chart

variable {R : Type*} [CommSemiring R]

/-- In the chart of the pivot variable `Xₚ` of the blowup with coordinate centre `s`, the
pullback of a monomial is the monomial times `Xₚ` to the sum of its exponents along the other
centre variables. -/
theorem coordinateBlowupSubst_monomial [DecidableEq σ] (s : Finset σ) (p : σ) (e : σ →₀ ℕ)
    (c : R) :
    coordinateBlowupSubst (s : Set σ) p (monomial e c) =
      X p ^ (∑ j ∈ s.erase p, e j) * monomial e c := by
  have hX (i : σ) (n : ℕ) : coordinateBlowupSubst (R := R) (s : Set σ) p (X i ^ n) =
      X p ^ (if i ∈ s.erase p then n else 0) * X i ^ n := by
    rw [map_pow]
    by_cases hi : i ∈ s.erase p
    · obtain ⟨hip, his⟩ := Finset.mem_erase.mp hi
      rw [coordinateBlowupSubst_X_of_mem _ _ (Finset.mem_coe.mpr his) hip, mul_pow, mul_comm]
      simp only [hi, ↓reduceIte]
    · simp only [hi, ↓reduceIte, pow_zero, one_mul]
      by_cases hip : i = p
      · rw [hip, coordinateBlowupSubst_X_pivot]
      · rw [coordinateBlowupSubst_X_of_notMem _ _ fun his ↦
          hi (Finset.mem_erase.mpr ⟨hip, Finset.mem_coe.mp his⟩)]
  have hsum : ∑ i ∈ e.support, (if i ∈ s.erase p then e i else 0) = ∑ j ∈ s.erase p, e j := by
    rw [Finset.sum_ite_mem]
    refine Finset.sum_subset Finset.inter_subset_right fun j hj hj' ↦ ?_
    by_contra h
    exact hj' (Finset.mem_inter.mpr ⟨Finsupp.mem_support_iff.mpr h, hj⟩)
  rw [monomial_eq, map_mul, algHom_C, algebraMap_eq, Finsupp.prod, map_prod,
    Finset.prod_congr rfl fun i _ ↦ hX i (e i), Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, hsum, mul_left_comm]

/-- A monomial is the power of `Xₚ` to its `p`-th exponent times the monomial with that exponent
removed. -/
private theorem monomial_eq_X_pow_mul_monomial_erase (f : σ →₀ ℕ) (p : σ) (c : R) :
    monomial f c = X p ^ f p * monomial (f.erase p) c := by
  rw [X_pow_eq_monomial, monomial_mul_monomial, one_mul, Finsupp.single_add_erase]

/-- In the chart of the pivot variable `Xₚ` of the blowup with coordinate centre `s` containing
`p`, if the exponents along `s` add up to at least `d`, then the pullback of the monomial `Xᵉ` is
`Xₚ ^ d` times the monomial with the exponents `monomialControlledExponent e d s p`. -/
theorem coordinateBlowupSubst_monomial_eq_X_pow_mul {e : σ →₀ ℕ} {d : ℕ} {s : Finset σ} {p : σ}
    (hp : p ∈ s) (hd : d ≤ ∑ j ∈ s, e j) (c : R) :
    coordinateBlowupSubst (s : Set σ) p (monomial e c) =
      X p ^ d * monomial (monomialControlledExponent e d s p) c := by
  classical
  rw [coordinateBlowupSubst_monomial, monomial_eq_X_pow_mul_monomial_erase e p,
    monomial_eq_X_pow_mul_monomial_erase (monomialControlledExponent e d s p) p,
    monomialControlledExponent_apply_self, monomialControlledExponent,
    Finsupp.erase_update_eq_erase, ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add,
    Finset.sum_erase_add s e hp, Nat.add_sub_of_le hd]

/-- The controlled transform of the marked monomial `(Xᵉ, d)` in the chart of `Xₚ`, the
polynomial `f` with `Xₚ ^ d * f` the pullback of `Xᵉ`, is the monomial with the exponents
`monomialControlledExponent e d s p`. -/
theorem eq_monomial_monomialControlledExponent_of_coordinateBlowupSubst_eq {e : σ →₀ ℕ} {d : ℕ}
    {s : Finset σ} {p : σ} (hp : p ∈ s) (hd : d ≤ ∑ j ∈ s, e j) {c : R} {f : MvPolynomial σ R}
    (h : coordinateBlowupSubst (s : Set σ) p (monomial e c) = X p ^ d * f) :
    f = monomial (monomialControlledExponent e d s p) c :=
  (isRegular_X_pow d).left (h.symm.trans (coordinateBlowupSubst_monomial_eq_X_pow_mul hp hd c))

end Chart

section Order

variable {R : Type*} [CommSemiring R] [NoZeroDivisors R] {e : σ →₀ ℕ} {d : ℕ} {s : Finset σ}
  {p : σ} {c : R} {a : σ → R}

/-- A point `a` lies in the cosupport of the marked monomial `(c Xᵉ, d)`, for `c ≠ 0`, exactly
when the coordinates vanishing at `a` contain a minimal monomial centre. -/
theorem natCast_le_orderAt_monomial_iff (hc : c ≠ 0) :
    (d : ℕ∞) ≤ (monomial e c).orderAt a ↔
      ∃ s, IsMinimalMonomialCenter e d s ∧ ∀ i ∈ s, a i = 0 := by
  classical
  refine ⟨fun h ↦ ?_, fun ⟨s, hs, has⟩ ↦
    (Nat.cast_le.mpr hs.le_sum).trans (sum_le_orderAt_monomial e c has)⟩
  rw [orderAt_monomial e hc, Nat.cast_le] at h
  obtain ⟨s, hst, hs⟩ := exists_isMinimalMonomialCenter_subset h
  exact ⟨s, hs, fun i hi ↦ (Finset.mem_filter.mp (hst hi)).2⟩

/-- At a point `b` of the chart of `Xₚ` lying on the new exceptional hypersurface `Xₚ = 0`, the
controlled transform `M'` of the marked monomial `(M, d)` satisfies
`d + ord_b(M') = ∑_{j ∈ s, j ≠ p} e j + ord_b(M)`. -/
private theorem natCast_add_orderAt_monomialControlledExponent [DecidableEq σ] (hp : p ∈ s)
    (hd : d ≤ ∑ j ∈ s, e j) {b : σ → R} (hb : b p = 0) :
    d + (monomial (monomialControlledExponent e d s p) c).orderAt b =
      (∑ j ∈ s.erase p, e j : ℕ) + (monomial e c).orderAt b := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  have : Nontrivial R := ⟨⟨c, 0, hc⟩⟩
  have h := (coordinateBlowupSubst_monomial s p e c).symm.trans
    (coordinateBlowupSubst_monomial_eq_X_pow_mul hp hd c)
  have h' := congrArg (orderAt · b) h
  classical
  simp only [orderAt_mul, orderAt_pow, orderAt_X, hb, ↓reduceIte, nsmul_eq_mul, mul_one] at h'
  exact h'.symm

/-- Blowing up a minimal monomial centre `s` lowers the order of the monomial: at every point `b`
of the chart of a pivot `p ∈ s` lying over the centre, the controlled transform of `(c Xᵉ, d)`
has smaller order than `c Xᵉ` has at the image of `b`, a point of the centre. -/
theorem orderAt_monomialControlledExponent_lt (hs : IsMinimalMonomialCenter e d s) (hp : p ∈ s)
    (hc : c ≠ 0) {b : σ → R} (hb : b p = 0) :
    (monomial (monomialControlledExponent e d s p) c).orderAt b <
      (monomial e c).orderAt fun i ↦ eval b (coordinateBlowupSubst (s : Set σ) p (X i)) := by
  classical
  have h := natCast_add_orderAt_monomialControlledExponent (c := c) hp hs.le_sum hb
  have hle := orderAt_monomial_le_orderAt_monomial e c
    (a := fun i ↦ eval b (coordinateBlowupSubst (s : Set σ) p (X i))) (b := b) fun i hi ↦ by
      by_cases his : i ∈ s ∧ i ≠ p
      · rw [coordinateBlowupSubst_X_of_mem _ _ (Finset.mem_coe.mpr his.1) his.2]
        simp [hi]
      · by_cases hip : i = p
        · subst hip
          simp [hb]
        · rw [coordinateBlowupSubst_X_of_notMem _ _ fun h ↦ his ⟨Finset.mem_coe.mp h, hip⟩]
          simp [hi]
  have hlt := hs.sum_erase_lt hp
  simp only [orderAt_monomial _ hc] at h hle ⊢
  norm_cast at h hle ⊢
  omega

end Order

end TauCeti
