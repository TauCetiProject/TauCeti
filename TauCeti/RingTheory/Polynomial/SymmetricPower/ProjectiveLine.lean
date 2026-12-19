/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.SymmetricPower
public import TauCeti.LinearAlgebra.Projectivization.AffineChart
public import TauCeti.RingTheory.Polynomial.DegreeLT.Projectivization
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
public import TauCeti.RingTheory.Polynomial.Monic.OfCoeff.Basic
public import TauCeti.Algebra.Polynomial.Homogenize.Substitution

/-!
# The symmetric power of the projective line is projective space

A point `[v₀ : v₁]` of the projective line `ℙ¹ = ℙ K (Fin 2 → K)` is the zero of the linear form
`v₁ X - v₀ Y`, which it determines up to a nonzero scalar. An unordered `n`-tuple of points of `ℙ¹`
is therefore the zero set, counted with multiplicity, of the binary form of degree `n`

`F(X, Y) = ∏ᵢ (vᵢ₁ X - vᵢ₀ Y)`,

again determined up to a nonzero scalar, and the `n + 1` coefficients of `F` are the homogeneous
coordinates of a point of `ℙⁿ = ℙ K (Fin (n + 1) → K)` (`Sym.binaryForm`). The `k`-th coordinate
is the coefficient of `X ^ k * Y ^ (n - k)`, which is the coefficient of `X ^ k` in the
dehomogenization `F(X, 1) = ∏ᵢ (vᵢ₁ X - vᵢ₀)` (`TauCeti.binaryFormCoeff`).

Over any field the tuple is recovered from its binary form (`Sym.binaryForm_injective`): the roots
of `F(X, 1)` are the affine coordinates `vᵢ₀ / vᵢ₁` of the points with `vᵢ₁ ≠ 0`, and the other
points are all the point `[1 : 0]` at infinity, as many as `n` minus the number of roots. Over an
algebraically closed field every nonzero binary form of degree `n` splits into linear forms, so the
map is onto, and `Sym.binaryFormEquiv : Sym ℙ¹ n ≃ ℙⁿ` is a bijection. For `K = ℂ` this is the
classical identification of the `n`-th symmetric power of the Riemann sphere with `ℂPⁿ`; its
topological form is `Sym.binaryFormHomeomorph` in
`TauCeti.Analysis.Polynomial.SymmetricPower.ProjectiveLine`.

The finite points `[t : 1]` of `ℙ¹` form the affine line `K`, embedded by Mathlib's
`OnePoint.equivProjectivization`, and the unordered tuples of finite points the affine part
`Sym K n` of `Sym ℙ¹ n`. On it the binary form is the monic polynomial
`Sym.toMonic s` of degree `n`, so in the standard affine chart of `ℙⁿ` where the top coordinate is
`1` the map is the elementary symmetric chart `Sym.coeffEquiv` of the symmetric product
(`Sym.binaryForm_map_eq_affineChart_symm_coeffEquiv`).

Möbius transformations of `ℙ¹` act on binary forms by linear substitutions. For the transformation
`[v₀ : v₁] ↦ [v₁ : v₀ - a v₁]`, that is `z ↦ 1 / (z - a)`, the substitution is
`F(X, Y) ↦ F(a X + Y, X)` (`TauCeti.binaryFormCoeff_invSub`), a linear automorphism of the
coefficient vectors over any commutative ring (`TauCeti.binaryFormSubstEquiv`), with inverse
`G(X, Y) ↦ G(Y, X - a Y)` (`TauCeti.binaryFormSubstEquiv_symm_apply`); both are homogeneous
substitutions `Polynomial.homogSubst` of the dehomogenizations. It carries the
affine-chart description above to the tuples containing the point at infinity.

## Main declarations

* `TauCeti.binaryFormCoeff`: the coefficients of the binary form `∏ᵢ (vᵢ₁ X - vᵢ₀ Y)` of a tuple
  of vectors, nonzero when every vector is (`TauCeti.binaryFormCoeff_ne_zero`), and multiplied by
  `∏ᵢ cᵢ` when each `vᵢ` is multiplied by `cᵢ` (`TauCeti.binaryFormCoeff_smul`).
* `TauCeti.binaryFormSubstEquiv`, `TauCeti.binaryFormCoeff_invSub`: the substitution
  `F(X, Y) ↦ F(a X + Y, X)`, as a linear automorphism, and the action of `z ↦ 1 / (z - a)` on
  binary forms.
* `Sym.binaryForm`: the point of `ℙⁿ` of the binary form of an unordered `n`-tuple of points of
  `ℙ¹`, computed from any homogeneous coordinates of the points by `Sym.binaryForm_ofFn_mk`.
* `Sym.binaryForm_replicate_append_ofFn_mk`: the binary form of `k` copies of `[u]` together with
  the points `[vᵢ]` has the coefficients of `(u₁ X - u₀) ^ k ∏ᵢ (vᵢ₁ X - vᵢ₀)`.
* `Sym.binaryForm_injective`: over any field, an unordered tuple is determined by its binary form.
* `Sym.binaryForm_surjective`: over an algebraically closed field, every point of `ℙⁿ` is the
  binary form of an unordered tuple.
* `Sym.binaryFormEquiv`: the resulting bijection `Sym ℙ¹ n ≃ ℙⁿ`.
* `Sym.binaryForm_map_eq_affineChart_symm_coeffEquiv`: on tuples of finite points the binary form
  is the elementary symmetric chart, read through the standard affine chart of `ℙⁿ`.
* `Sym.binaryForm_replicate_infinity`: the tuple of `n` points at infinity has binary form `Y ^ n`.

## References

* I. G. Macdonald, *Symmetric products of an algebraic curve*, Topology **1** (1962), 319–343, for
  the symmetric products of curves, of which `Sym^n(ℙ¹) ≅ ℙⁿ` is the genus-zero case.
-/

public section

open Multiset Polynomial Projectivization
open scoped LinearAlgebra.Projectivization OnePoint

namespace TauCeti

/-! ### The coefficients of the binary form of a tuple of vectors -/

section BinaryFormCoeff

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The coefficients of the binary form `∏ᵢ (vᵢ₁ X - vᵢ₀ Y)` of degree `n` of a tuple of vectors
`vᵢ = (vᵢ₀, vᵢ₁)`. The `k`-th entry is the coefficient of `X ^ k * Y ^ (n - k)`, that is, the
coefficient of `X ^ k` in the dehomogenization `∏ᵢ (vᵢ₁ X - vᵢ₀)`. -/
noncomputable def binaryFormCoeff (v : Fin n → Fin 2 → R) : Fin (n + 1) → R :=
  fun k => (∏ i, (C (v i 1) * X - C (v i 0))).coeff k

theorem binaryFormCoeff_apply (v : Fin n → Fin 2 → R) (k : Fin (n + 1)) :
    binaryFormCoeff v k = (∏ i, (C (v i 1) * X - C (v i 0))).coeff k :=
  (rfl)

/-- Rescaling each vector `vᵢ` by `cᵢ` rescales the binary form by `∏ᵢ cᵢ`. -/
theorem binaryFormCoeff_smul (c : Fin n → R) (v : Fin n → Fin 2 → R) :
    binaryFormCoeff (fun i => c i • v i) = (∏ i, c i) • binaryFormCoeff v := by
  funext k
  have h (i : Fin n) : C ((c i • v i) 1) * X - C ((c i • v i) 0) =
      C (c i) * (C (v i 1) * X - C (v i 0)) := by
    simp only [Pi.smul_apply, smul_eq_mul, map_mul]
    ring
  rw [binaryFormCoeff_apply, Finset.prod_congr rfl fun i _ => h i, Finset.prod_mul_distrib,
    ← map_prod, coeff_C_mul, Pi.smul_apply, binaryFormCoeff_apply, smul_eq_mul]

/-- The linear form `v₁ X - v₀` of a nonzero vector is nonzero: its constant and linear
coefficients are `-v₀` and `v₁`. -/
private theorem C_mul_X_sub_C_ne_zero {v : Fin 2 → R} (hv : v ≠ 0) :
    C (v 1) * X - C (v 0) ≠ 0 := by
  intro h
  refine hv (funext fun i => ?_)
  fin_cases i
  · simpa using congrArg (·.coeff 0) h
  · simpa using congrArg (·.coeff 1) h

private theorem natDegree_C_mul_X_sub_C_le (v : Fin 2 → R) :
    (C (v 1) * X - C (v 0)).natDegree ≤ 1 := by
  rw [sub_eq_add_neg, ← C_neg]
  exact natDegree_linear_le

/-- A product of `#s` linear forms `vᵢ₁ X - vᵢ₀` has degree at most `#s`. -/
theorem natDegree_prod_C_mul_X_sub_C_le {ι : Type*} (v : ι → Fin 2 → R) (s : Finset ι) :
    (∏ i ∈ s, (C (v i 1) * X - C (v i 0))).natDegree ≤ s.card :=
  (natDegree_prod_le _ _).trans (by
    simpa using Finset.sum_le_sum fun i (_ : i ∈ s) => natDegree_C_mul_X_sub_C_le (v i))

/-- The binary form of a tuple of nonzero vectors over a domain is nonzero. -/
theorem binaryFormCoeff_ne_zero [IsDomain R] {v : Fin n → Fin 2 → R} (hv : ∀ i, v i ≠ 0) :
    binaryFormCoeff v ≠ 0 := by
  refine coeff_fin_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => C_mul_X_sub_C_ne_zero (hv i))
    ?_
  simpa using natDegree_prod_C_mul_X_sub_C_le v Finset.univ

end BinaryFormCoeff

/-! ### The substitution of a Möbius transformation in binary forms -/

section BinaryFormSubst

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The substitution `F(X, Y) ↦ F(a X + Y, X)` in binary forms of degree `n`, as a linear
automorphism of their coefficient vectors. In the dehomogenization `p(X) = F(X, 1)`, whose
coefficient of `X ^ k` is the `k`-th entry, it is the homogeneous substitution
`Polynomial.homogSubst` along the matrix with rows `(a, 1)` and `(1, 0)`
(`TauCeti.binaryFormSubstEquiv_apply`), that is, the reflection in degree `n` of the Taylor shift
`p(X + a)`: the Taylor shift on coefficient vectors `TauCeti.Polynomial.translateCoeffLinearEquiv a`
followed by the reversal of the entries.
It is the action on binary forms of the Möbius transformation `[v₀ : v₁] ↦ [v₁ : v₀ - a v₁]`, that
is `z ↦ 1 / (z - a)` (`TauCeti.binaryFormCoeff_invSub`). -/
noncomputable def binaryFormSubstEquiv (a : R) : (Fin (n + 1) → R) ≃ₗ[R] Fin (n + 1) → R :=
  (Polynomial.translateCoeffLinearEquiv a).trans (LinearEquiv.funCongrLeft R R Fin.revPerm)

/-- The substitution `F(X, Y) ↦ F(a X + Y, X)` is the homogeneous substitution along the matrix
with rows `(a, 1)` and `(1, 0)`, applied to the dehomogenization `p`, the polynomial with
coefficient vector `c` assembled by `Polynomial.degreeLTEquiv`. -/
theorem binaryFormSubstEquiv_apply (a : R) (c : Fin (n + 1) → R) (k : Fin (n + 1)) :
    binaryFormSubstEquiv a c k =
      (((degreeLTEquiv R (n + 1)).symm c : R[X]).homogSubst n !![a, 1; 1, 0]).coeff k := by
  have hp := mem_degreeLT_succ_iff_natDegree_le.1 ((degreeLTEquiv R (n + 1)).symm c).property
  have hM : !![a, 1; 1, 0] = !![1, a; 0, 1] * !![0, 1; 1, 0] := by simp
  rw [hM, homogSubst_mul_matrix, homogSubst_eq_comp _ hp, C_1, one_mul, ← taylor_apply,
    homogSubst_eq_reflect ((natDegree_taylor _ _).trans_le hp)]
  simp only [binaryFormSubstEquiv, LinearEquiv.trans_apply, LinearEquiv.funCongrLeft_apply,
    LinearMap.funLeft_apply, Polynomial.translateCoeffLinearEquiv_apply, degreeLTEquiv_apply,
    coe_taylorLinearEquiv_apply, coeff_reflect, revAt_le (Nat.lt_succ_iff.1 k.isLt),
    Fin.revPerm_apply, Fin.val_rev, Nat.add_sub_add_right]

/-- The inverse of the substitution `F(X, Y) ↦ F(a X + Y, X)` is the substitution
`G(X, Y) ↦ G(Y, X - a Y)`, the homogeneous substitution along the matrix with rows `(0, 1)` and
`(1, -a)`, applied to the dehomogenization `q`, the polynomial with coefficient vector `d`. -/
theorem binaryFormSubstEquiv_symm_apply (a : R) (d : Fin (n + 1) → R) (k : Fin (n + 1)) :
    (binaryFormSubstEquiv a).symm d k =
      (((degreeLTEquiv R (n + 1)).symm d : R[X]).homogSubst n !![0, 1; 1, -a]).coeff k := by
  have hq : ((degreeLTEquiv R (n + 1)).symm d : R[X]).homogSubst n !![0, 1; 1, -a] ∈
      degreeLT R (n + 1) :=
    mem_degreeLT_succ_iff_natDegree_le.2 (natDegree_homogSubst_le _ _ _)
  suffices h : binaryFormSubstEquiv a (degreeLTEquiv R (n + 1) ⟨_, hq⟩) = d by
    rw [(LinearEquiv.symm_apply_eq _).2 h.symm, degreeLTEquiv_apply]
  have hM : !![0, 1; 1, -a] * !![a, 1; 1, 0] = 1 := by
    simp [Matrix.one_fin_two]
  funext j
  rw [binaryFormSubstEquiv_apply, LinearEquiv.symm_apply_apply, ← homogSubst_mul_matrix, hM,
    homogSubst_one _ (mem_degreeLT_succ_iff_natDegree_le.1
      ((degreeLTEquiv R (n + 1)).symm d).property), ← degreeLTEquiv_apply,
    LinearEquiv.apply_symm_apply]

/-- The coefficient vector of the binary form, read off its dehomogenization by
`Polynomial.degreeLTEquiv`. -/
private theorem binaryFormCoeff_eq_degreeLTEquiv (v : Fin n → Fin 2 → R)
    (hv : ∏ i, (C (v i 1) * X - C (v i 0)) ∈ degreeLT R (n + 1)) :
    binaryFormCoeff v = degreeLTEquiv R (n + 1) ⟨_, hv⟩ := by
  funext k
  rw [degreeLTEquiv_apply, binaryFormCoeff_apply]

/-- **The Möbius transformation `z ↦ 1 / (z - a)` acts on binary forms by a substitution.**
Replacing each vector `vᵢ = (vᵢ₀, vᵢ₁)` by `(vᵢ₁, vᵢ₀ - a vᵢ₁)` turns the binary form
`∏ᵢ (vᵢ₁ X - vᵢ₀ Y)` into `(-1) ^ n` times its substitution `F(X, Y) ↦ F(a X + Y, X)`. -/
theorem binaryFormCoeff_invSub (a : R) (v : Fin n → Fin 2 → R) :
    binaryFormCoeff (fun i => ![v i 1, v i 0 - a * v i 1]) =
      ((-1) ^ n : R) • binaryFormSubstEquiv a (binaryFormCoeff v) := by
  funext k
  have hdeg : ∏ i, (C (v i 1) * X - C (v i 0)) ∈ degreeLT R (n + 1) := by
    simpa [mem_degreeLT_succ_iff_natDegree_le] using
      natDegree_prod_C_mul_X_sub_C_le v Finset.univ
  have hlin (i : Fin n) : (C (v i 1) * X - C (v i 0)).homogSubst 1 !![a, 1; 1, 0] =
      -(C (v i 0 - a * v i 1) * X - C (v i 1)) := by
    rw [homogSubst_eq_sum]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, coeff_sub, coeff_C_mul_X,
      coeff_C_zero, coeff_C_succ, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, zero_ne_one, ite_false,
      ite_true, C_sub, C_mul, _root_.map_zero, _root_.map_one]
    ring
  have hprod := prod_homogSubst Finset.univ (fun i => C (v i 1) * X - C (v i 0)) (fun _ => 1)
    (fun i _ => natDegree_C_mul_X_sub_C_le (v i)) !![a, 1; 1, 0]
  rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin] at hprod
  rw [Pi.smul_apply, binaryFormSubstEquiv_apply, binaryFormCoeff_eq_degreeLTEquiv v hdeg,
    LinearEquiv.symm_apply_apply]
  simp only [binaryFormCoeff_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
  rw [hprod, Finset.prod_congr rfl fun i _ => hlin i, Finset.prod_neg, ← C_1, ← C_neg, ← C_pow,
    coeff_C_mul]
  simp [← mul_assoc, ← mul_pow]

end BinaryFormSubst

end TauCeti

namespace Sym

open TauCeti

variable {K : Type*} [Field K] {n : ℕ}

/-! ### The binary form of an unordered tuple of points of the projective line -/

/-- The dehomogenized binary form `∏ₓ (x₁ X - x₀)` of a multiset of points of the projective line,
computed from the chosen representatives `x.rep`; it is well defined up to a nonzero scalar. -/
private noncomputable def repPoly (m : Multiset (ℙ K (Fin 2 → K))) : K[X] :=
  (m.map fun x => C (x.rep 1) * X - C (x.rep 0)).prod

private theorem repPoly_cons (x : ℙ K (Fin 2 → K)) (m : Multiset (ℙ K (Fin 2 → K))) :
    repPoly (x ::ₘ m) = (C (x.rep 1) * X - C (x.rep 0)) * repPoly m := by
  simp [repPoly]

private theorem repPoly_ne_zero (m : Multiset (ℙ K (Fin 2 → K))) : repPoly m ≠ 0 := by
  induction m using Multiset.induction_on with
  | empty => simp [repPoly]
  | cons x m ih => rw [repPoly_cons]; exact mul_ne_zero (C_mul_X_sub_C_ne_zero x.rep_ne_zero) ih

private theorem natDegree_repPoly_le (m : Multiset (ℙ K (Fin 2 → K))) :
    (repPoly m).natDegree ≤ Multiset.card m := by
  induction m using Multiset.induction_on with
  | empty => simp [repPoly]
  | cons x m ih =>
    rw [repPoly_cons, Multiset.card_cons]
    refine (natDegree_mul_le).trans ?_
    have := natDegree_C_mul_X_sub_C_le x.rep
    omega

/-- The roots of the binary form are the affine coordinates `x₁⁻¹ x₀` of the finite points. -/
private theorem roots_repPoly [DecidableEq K] (m : Multiset (ℙ K (Fin 2 → K))) :
    (repPoly m).roots =
      (m.filter fun x => x.rep 1 ≠ 0).map fun x => (x.rep 1)⁻¹ * x.rep 0 := by
  induction m using Multiset.induction_on with
  | empty => simp [repPoly]
  | cons x m ih =>
    rw [repPoly_cons, roots_mul (mul_ne_zero (C_mul_X_sub_C_ne_zero x.rep_ne_zero)
      (repPoly_ne_zero m)), ih, Multiset.filter_cons]
    by_cases hx : x.rep 1 = 0
    · simp [hx, roots_C]
    · have : C (x.rep 1) * X - C (x.rep 0) = C (x.rep 1) * (X - C ((x.rep 1)⁻¹ * x.rep 0)) := by
        rw [mul_sub, ← C_mul, mul_inv_cancel_left₀ hx]
      rw [this, roots_C_mul _ hx, roots_X_sub_C]
      simp [hx]

/-- The point of `OnePoint K` corresponding to `x` under `OnePoint.equivProjectivization`, in
terms of the chosen representative: `∞` when `x₁ = 0`, and `x₁⁻¹ x₀` otherwise. -/
private theorem equivProjectivization_symm_eq_ite [DecidableEq K] (x : ℙ K (Fin 2 → K)) :
    (OnePoint.equivProjectivization K).symm x =
      if x.rep 1 = 0 then ∞ else ↑((x.rep 1)⁻¹ * x.rep 0) := by
  conv_lhs => rw [← mk_rep x]
  exact OnePoint.equivProjectivization_symm_apply_mk K _ _

/-- A multiset of points of the projective line is recovered from the roots of its binary form,
which are the finite points, and its cardinality, which counts the points at infinity too. -/
private theorem eq_map_roots_repPoly_add_replicate [DecidableEq K]
    (m : Multiset (ℙ K (Fin 2 → K))) :
    m = (repPoly m).roots.map (fun t : K => OnePoint.equivProjectivization K t) +
      Multiset.replicate (Multiset.card m - Multiset.card (repPoly m).roots)
        (OnePoint.equivProjectivization K ∞) := by
  have hfin : ((m.filter fun x => x.rep 1 ≠ 0).map fun x => (x.rep 1)⁻¹ * x.rep 0).map
      (fun t : K => OnePoint.equivProjectivization K t) = m.filter fun x => x.rep 1 ≠ 0 := by
    rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id (m.filter fun x => x.rep 1 ≠ 0)]
    refine Multiset.map_congr rfl fun x hx => ?_
    refine ((Equiv.symm_apply_eq _).1 ?_).symm
    rw [id_eq, equivProjectivization_symm_eq_ite, ite_eq_right (Multiset.mem_filter.1 hx).2]
  have hinf : m.filter (fun x => ¬x.rep 1 ≠ 0) = Multiset.replicate
      (Multiset.card (m.filter fun x => ¬x.rep 1 ≠ 0)) (OnePoint.equivProjectivization K ∞) :=
    Multiset.eq_replicate_card.2 fun x hx => (Equiv.symm_apply_eq _).1 <| by
      rw [equivProjectivization_symm_eq_ite, ite_eq_left (not_not.1 (Multiset.mem_filter.1 hx).2)]
  have hcard := congrArg Multiset.card (Multiset.filter_add_not (fun x => x.rep 1 ≠ 0) m)
  rw [Multiset.card_add] at hcard
  rw [roots_repPoly, hfin, Multiset.card_map]
  conv_lhs => rw [← Multiset.filter_add_not (fun x => x.rep 1 ≠ 0) m]
  rw [hinf]
  congr 2
  omega

/-- `repPoly` of an unordered `n`-tuple, of degree at most `n`. -/
private noncomputable def symPoly (s : Sym (ℙ K (Fin 2 → K)) n) : K[X] :=
  repPoly (s : Multiset (ℙ K (Fin 2 → K)))

private theorem natDegree_symPoly_le (s : Sym (ℙ K (Fin 2 → K)) n) : (symPoly s).natDegree ≤ n := by
  simpa [symPoly] using natDegree_repPoly_le (s : Multiset (ℙ K (Fin 2 → K)))

/-- The **binary form** of an unordered `n`-tuple `s` of points of the projective line: the point
of `ℙⁿ` whose homogeneous coordinates are the coefficients of `∏ₓ (x₁ X - x₀ Y)`, the product over
the points `x = [x₀ : x₁]` of `s`, counted with multiplicity. The `k`-th coordinate is the
coefficient of `X ^ k * Y ^ (n - k)`. It does not depend on the choice of homogeneous coordinates
of the points (`Sym.binaryForm_ofFn_mk`). -/
noncomputable def binaryForm (s : Sym (ℙ K (Fin 2 → K)) n) : ℙ K (Fin (n + 1) → K) :=
  Projectivization.mk K (fun k : Fin (n + 1) => (symPoly s).coeff k)
    (coeff_fin_ne_zero (repPoly_ne_zero _) (natDegree_symPoly_le s))

private theorem binaryForm_def (s : Sym (ℙ K (Fin 2 → K)) n) :
    binaryForm s = Projectivization.mk K (fun k : Fin (n + 1) => (symPoly s).coeff k)
      (coeff_fin_ne_zero (repPoly_ne_zero _) (natDegree_symPoly_le s)) :=
  (rfl)

/-- The binary form of the tuple of points `[vᵢ]`, computed from the homogeneous coordinates
`vᵢ`: its homogeneous coordinates are `TauCeti.binaryFormCoeff v`. -/
@[simp]
theorem binaryForm_ofFn_mk (v : Fin n → Fin 2 → K) (hv : ∀ i, v i ≠ 0) :
    binaryForm (ofFn fun i => Projectivization.mk K (v i) (hv i)) =
      Projectivization.mk K (binaryFormCoeff v) (binaryFormCoeff_ne_zero hv) := by
  choose a ha using fun i => exists_smul_eq_mk_rep K (v i) (hv i)
  have hpoly : symPoly (ofFn fun i => Projectivization.mk K (v i) (hv i)) =
      ∏ i, (C (((a i : K) • v i) 1) * X - C (((a i : K) • v i) 0)) := by
    simp only [symPoly, repPoly, Sym.coe_ofFn, Multiset.map_coe, Multiset.prod_coe,
      List.map_ofFn, List.prod_ofFn, Function.comp_apply, ← ha, Units.smul_def]
  have hvec : (fun k : Fin (n + 1) =>
      (symPoly (ofFn fun i => Projectivization.mk K (v i) (hv i))).coeff k) =
      (∏ i, (a i : K)) • binaryFormCoeff v := by
    funext k
    rw [← binaryFormCoeff_smul, hpoly, binaryFormCoeff_apply]
  rw [binaryForm_def]
  exact (mk_eq_mk_iff' K _ _ _ _).2 ⟨∏ i, (a i : K), hvec.symm⟩

/-- **The binary form with a repeated point.** The binary form of `k` copies of `[u]` together
with the points `[vᵢ]` has the coefficients of `(u₁ X - u₀) ^ k ∏ᵢ (vᵢ₁ X - vᵢ₀)`. -/
theorem binaryForm_replicate_append_ofFn_mk {m : ℕ} (k : ℕ) {u : Fin 2 → K} (hu : u ≠ 0)
    {v : Fin m → Fin 2 → K} (hv : ∀ i, v i ≠ 0) :
    ∃ h, binaryForm ((Sym.replicate k (Projectivization.mk K u hu)).append
        (ofFn fun i => Projectivization.mk K (v i) (hv i))) =
      Projectivization.mk K (fun j : Fin (k + m + 1) =>
        ((C (u 1) * X - C (u 0)) ^ k * ∏ i, (C (v i 1) * X - C (v i 0))).coeff j) h := by
  set V : Fin (k + m) → Fin 2 → K := Fin.append (fun _ => u) v
  have hV : ∀ i, V i ≠ 0 :=
    Fin.addCases (fun _ => by simpa [V] using hu) fun i => by simpa [V] using hv i
  have htuple : (Sym.replicate k (Projectivization.mk K u hu)).append
      (ofFn fun i => Projectivization.mk K (v i) (hv i)) =
      ofFn fun i => Projectivization.mk K (V i) (hV i) := by
    rw [← ofFn_const, ← ofFn_fin_append]
    congr 1
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [V]
  have hcoeff : binaryFormCoeff V = fun j : Fin (k + m + 1) =>
      ((C (u 1) * X - C (u 0)) ^ k * ∏ i, (C (v i 1) * X - C (v i 0))).coeff j := by
    funext j
    simp [binaryFormCoeff_apply, Fin.prod_univ_add, V]
  refine ⟨hcoeff ▸ binaryFormCoeff_ne_zero hV, ?_⟩
  rw [htuple, binaryForm_ofFn_mk]
  simp_rw [hcoeff]

/-- **An unordered tuple of points of the projective line is determined by its binary form**, over
any field: the finite points are the roots of the dehomogenized form, and the remaining points are
at infinity. -/
theorem binaryForm_injective : Function.Injective (binaryForm (K := K) (n := n)) := by
  intro s t h
  rw [binaryForm_def, binaryForm_def] at h
  obtain ⟨c, hc, hst⟩ := exists_eq_C_mul_of_mk_eq (natDegree_symPoly_le s)
    (natDegree_symPoly_le t) _ _ h
  apply Sym.coe_injective
  classical
  rw [eq_map_roots_repPoly_add_replicate (s : Multiset (ℙ K (Fin 2 → K))),
    eq_map_roots_repPoly_add_replicate (t : Multiset (ℙ K (Fin 2 → K)))]
  simp only [symPoly] at hst
  rw [hst, roots_C_mul _ hc, Sym.card_coe, Sym.card_coe]

/-- The unordered tuple of `n` points whose finite points are the roots of `p`, counted with
multiplicity, completed by points at infinity. -/
private noncomputable def ofRoots [DecidableEq K] (p : K[X]) (hp : p.natDegree ≤ n)
    (hroots : Multiset.card p.roots = p.natDegree) : Sym (ℙ K (Fin 2 → K)) n :=
  ⟨p.roots.map (fun t : K => OnePoint.equivProjectivization K t) +
    Multiset.replicate (n - p.natDegree) (OnePoint.equivProjectivization K ∞), by
      simp [hroots, Nat.add_sub_cancel' hp]⟩

private theorem coe_ofRoots [DecidableEq K] (p : K[X]) (hp : p.natDegree ≤ n)
    (hroots : Multiset.card p.roots = p.natDegree) :
    (ofRoots p hp hroots : Multiset (ℙ K (Fin 2 → K))) =
      p.roots.map (fun t : K => OnePoint.equivProjectivization K t) +
        Multiset.replicate (n - p.natDegree) (OnePoint.equivProjectivization K ∞) :=
  (rfl)

private theorem roots_repPoly_ofRoots [DecidableEq K] (p : K[X]) (hp : p.natDegree ≤ n)
    (hroots : Multiset.card p.roots = p.natDegree) :
    (symPoly (ofRoots p hp hroots)).roots = p.roots := by
  -- read off the coordinates of `[t : 1]` and `[1 : 0]` from the inverse of the equivalence
  have hsymm (y : OnePoint K) :
      (if (OnePoint.equivProjectivization K y).rep 1 = 0 then ∞
        else ↑(((OnePoint.equivProjectivization K y).rep 1)⁻¹ *
          (OnePoint.equivProjectivization K y).rep 0)) = y := by
    rw [← equivProjectivization_symm_eq_ite, Equiv.symm_apply_apply]
  have hinf : (Multiset.replicate (n - p.natDegree)
      (OnePoint.equivProjectivization K ∞)).filter (fun x => x.rep 1 ≠ 0) = 0 :=
    Multiset.filter_eq_nil.2 fun x hx => by
      rw [Multiset.eq_of_mem_replicate hx, not_not]
      by_contra h
      have h' := hsymm ∞
      rw [ite_eq_right h] at h'
      exact OnePoint.coe_ne_infty _ h'
  have hcoe (t : K) : (OnePoint.equivProjectivization K t).rep 1 ≠ 0 ∧
      ((OnePoint.equivProjectivization K t).rep 1)⁻¹ *
        (OnePoint.equivProjectivization K t).rep 0 = t := by
    have h := hsymm t
    by_cases h1 : (OnePoint.equivProjectivization K t).rep 1 = 0
    · rw [ite_eq_left h1] at h
      exact absurd h (OnePoint.infty_ne_coe t)
    · rw [ite_eq_right h1] at h
      exact ⟨h1, OnePoint.coe_injective h⟩
  have hfin : (p.roots.map fun t : K => OnePoint.equivProjectivization K t).filter
      (fun x => x.rep 1 ≠ 0) = p.roots.map fun t : K => OnePoint.equivProjectivization K t :=
    Multiset.filter_eq_self.2 fun x hx => by
      obtain ⟨t, -, rfl⟩ := Multiset.mem_map.1 hx
      exact (hcoe t).1
  rw [symPoly, roots_repPoly, coe_ofRoots, Multiset.filter_add, hinf, hfin, add_zero,
    Multiset.map_map]
  conv_rhs => rw [← Multiset.map_id p.roots]
  exact Multiset.map_congr rfl fun t _ => (hcoe t).2

/-- **Every point of `ℙⁿ` is the binary form of an unordered tuple of points of the projective
line** over an algebraically closed field: a nonzero binary form of degree `n` splits into linear
forms. -/
theorem binaryForm_surjective [IsAlgClosed K] :
    Function.Surjective (binaryForm (K := K) (n := n)) := by
  classical
  intro x
  induction x using Projectivization.ind with | h a ha =>
  -- the polynomial `p` with coefficients `a`, of degree at most `n`
  set p : K[X] := ((degreeLTEquiv K (n + 1)).symm a : K[X]) with hp_def
  have hcoeff (k : Fin (n + 1)) : p.coeff k = a k :=
    congrFun ((degreeLTEquiv K (n + 1)).apply_symm_apply a) k
  have hp : p.natDegree ≤ n := by
    have := mem_degreeLT.1 ((degreeLTEquiv K (n + 1)).symm a).prop
    rw [← hp_def] at this
    exact natDegree_le_of_degree_le (Order.le_of_lt_succ (by exact_mod_cast this))
  have hp₀ : (fun k : Fin (n + 1) => p.coeff k) ≠ 0 := by
    simpa [funext hcoeff] using ha
  have hp0 : p ≠ 0 := fun h => hp₀ (funext fun k => by simp [h])
  have hroots : Multiset.card p.roots = p.natDegree :=
    splits_iff_card_roots.mp (IsAlgClosed.splits p)
  refine ⟨ofRoots p hp hroots, ?_⟩
  -- the binary form of the tuple has the same roots as `p`, so they differ by a scalar
  obtain ⟨u, hu⟩ := (IsAlgClosed.associated_iff_roots_eq_roots
    (p := symPoly (ofRoots p hp hroots)) (repPoly_ne_zero _) hp0).2
    (roots_repPoly_ofRoots p hp hroots)
  obtain ⟨r, hr0, hr⟩ := Polynomial.isUnit_iff.1 u.isUnit
  rw [binaryForm_def]
  refine (mk_eq_mk_iff' K _ _ _ _).2 ⟨r⁻¹, funext fun k => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, ← hcoeff]
  conv_lhs => rw [← hu, ← hr, coeff_mul_C]
  rw [mul_left_comm, inv_mul_cancel₀ hr0.ne_zero, mul_one]

/-- **The symmetric power of the projective line is projective space**: over an algebraically
closed field, sending an unordered `n`-tuple of points of `ℙ¹` to its binary form is a bijection
`Sym ℙ¹ n ≃ ℙⁿ`. -/
noncomputable def binaryFormEquiv [IsAlgClosed K] :
    Sym (ℙ K (Fin 2 → K)) n ≃ ℙ K (Fin (n + 1) → K) :=
  Equiv.ofBijective binaryForm ⟨binaryForm_injective, binaryForm_surjective⟩

@[simp]
theorem coe_binaryFormEquiv [IsAlgClosed K] : ⇑(binaryFormEquiv (K := K) (n := n)) = binaryForm :=
  (rfl)

/-- On unordered tuples of finite points `[t : 1]`, the images of `t : K` under
`OnePoint.equivProjectivization`, the binary form is the monic polynomial `∏ₜ (X - t)` of the
tuple, normalized to have top coordinate `1`: it is the elementary symmetric chart
`Sym.coeffEquiv`, read through the standard affine chart of `ℙⁿ` at the top coordinate. -/
theorem binaryForm_map_eq_affineChart_symm_coeffEquiv [IsAlgClosed K] [DecidableEq K]
    (s : Sym K n) :
    binaryForm (s.map fun t : K => OnePoint.equivProjectivization K t) =
      (affineChart (Fin.last n)).symm (coeffEquiv K n s) := by
  obtain ⟨g, rfl⟩ := ofFn_surjective s
  simp only [Sym.map_ofFn, Function.comp_def, OnePoint.equivProjectivization_apply_coe]
  refine (binaryForm_ofFn_mk (fun i => ![g i, 1]) fun i => by simp).trans ?_
  rw [affineChart_symm_apply]
  refine (mk_eq_mk_iff' K _ _ _ _).2 ⟨1, funext fun k => ?_⟩
  have hprod : ∏ i, (C ((fun i => ![g i, 1]) i 1) * X - C ((fun i => ![g i, 1]) i 0)) =
      (toMonic (ofFn g) : K[X]) := by
    simp [toMonic_ofFn]
  rw [one_smul, binaryFormCoeff_apply, hprod]
  induction k using Fin.lastCases with
  | last =>
    have h := (monic_toMonic (ofFn g)).coeff_natDegree
    rw [natDegree_toMonic] at h
    rw [Fin.insertNth_apply_same, Fin.val_last, h]
  | cast k =>
    rw [Fin.insertNth_last', Fin.snoc_castSucc, Fin.val_castSucc, coeffEquiv_apply_eq_coeff]

/-- The tuple of `n` points at infinity has binary form `Y ^ n`, the coordinate point of the
coefficient of `X ^ 0`. -/
@[simp]
theorem binaryForm_replicate_infinity :
    binaryForm (Sym.replicate n (Projectivization.mk K ![1, 0] (by simp))) =
      Projectivization.mk K (Pi.single 0 1) (by simp) := by
  rw [← ofFn_const]
  refine (binaryForm_ofFn_mk (fun _ => ![1, 0]) fun _ => by simp).trans
    ((mk_eq_mk_iff' K _ _ _ _).2 ⟨(-1) ^ n, funext fun k => ?_⟩)
  have hprod : ∏ _i : Fin n, (C ((![1, 0] : Fin 2 → K) 1) * X - C ((![1, 0] : Fin 2 → K) 0)) =
      C ((-1) ^ n) := by
    simp
  rw [binaryFormCoeff_apply, hprod, coeff_C, Pi.smul_apply, smul_eq_mul]
  induction k using Fin.cases with
  | zero => simp
  | succ k => simp [Fin.succ_ne_zero]

end Sym
