/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.SymmetricPower
public import TauCeti.LinearAlgebra.Projectivization.AffineChart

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
topological form is `Sym.binaryFormHomeomorph` in `TauCeti.Topology.Sym.ProjectiveLine`.

The finite points `[t : 1]` of `ℙ¹` form the affine line `K`, and the unordered tuples of finite
points the affine part `Sym K n` of `Sym ℙ¹ n`. On it the binary form is the monic polynomial
`Sym.toMonic s` of degree `n`, so in the standard affine chart of `ℙⁿ` where the top coordinate is
`1` the map is the elementary symmetric chart `Sym.coeffEquiv` of the symmetric product
(`Sym.binaryForm_map_eq_affineChart_symm_coeffEquiv`).

## Main declarations

* `TauCeti.binaryFormCoeff`: the coefficients of the binary form `∏ᵢ (vᵢ₁ X - vᵢ₀ Y)` of a tuple
  of vectors, nonzero when every vector is (`TauCeti.binaryFormCoeff_ne_zero`), and multiplied by
  `∏ᵢ cᵢ` when each `vᵢ` is multiplied by `cᵢ` (`TauCeti.binaryFormCoeff_smul`).
* `Sym.binaryForm`: the point of `ℙⁿ` of the binary form of an unordered `n`-tuple of points of
  `ℙ¹`, computed from any homogeneous coordinates of the points by `Sym.binaryForm_ofFn_mk`.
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
open scoped LinearAlgebra.Projectivization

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

/-- The coefficient vector of a nonzero polynomial of degree at most `n` is nonzero. -/
private theorem coeff_vector_ne_zero {p : R[X]} (hp : p ≠ 0)
    (hn : p.natDegree ≤ n) :
    (fun k : Fin (n + 1) => p.coeff k) ≠ 0 := by
  intro h
  have := congrFun h ⟨p.natDegree, Nat.lt_succ_of_le hn⟩
  exact hp (leadingCoeff_eq_zero.1 this)

/-- The binary form of a tuple of nonzero vectors over a domain is nonzero. -/
theorem binaryFormCoeff_ne_zero [IsDomain R] {v : Fin n → Fin 2 → R} (hv : ∀ i, v i ≠ 0) :
    binaryFormCoeff v ≠ 0 := by
  refine coeff_vector_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => C_mul_X_sub_C_ne_zero (hv i))
    ?_
  refine (natDegree_prod_le _ _).trans ?_
  simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => natDegree_C_mul_X_sub_C_le (v i)

end BinaryFormCoeff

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

/-- The roots of the binary form are the affine coordinates `x₀ / x₁` of the finite points. -/
private theorem roots_repPoly [DecidableEq K] (m : Multiset (ℙ K (Fin 2 → K))) :
    (repPoly m).roots =
      (m.filter fun x => x.rep 1 ≠ 0).map fun x => x.rep 0 / x.rep 1 := by
  induction m using Multiset.induction_on with
  | empty => simp [repPoly]
  | cons x m ih =>
    rw [repPoly_cons, roots_mul (mul_ne_zero (C_mul_X_sub_C_ne_zero x.rep_ne_zero)
      (repPoly_ne_zero m)), ih, Multiset.filter_cons]
    by_cases hx : x.rep 1 = 0
    · simp [hx, roots_C]
    · have : C (x.rep 1) * X - C (x.rep 0) = C (x.rep 1) * (X - C (x.rep 0 / x.rep 1)) := by
        rw [mul_sub, ← C_mul, mul_div_cancel₀ _ hx]
      simp [hx, this, roots_C_mul _ hx]

private theorem affine_ne_zero (t : K) : ![t, 1] ≠ 0 := fun h => by
  simpa using congrFun h 1

private theorem infinity_ne_zero : (![1, 0] : Fin 2 → K) ≠ 0 := fun h => by
  simpa using congrFun h 0

/-- The finite point `[t : 1]` of the projective line. -/
private noncomputable def affinePt (t : K) : ℙ K (Fin 2 → K) :=
  Projectivization.mk K ![t, 1] (affine_ne_zero t)

/-- The point `[1 : 0]` at infinity of the projective line. -/
private noncomputable def infinityPt : ℙ K (Fin 2 → K) :=
  Projectivization.mk K ![1, 0] infinity_ne_zero

/-- A finite point is `[x₀ / x₁ : 1]`. -/
private theorem mk_rep_div_rep {x : ℙ K (Fin 2 → K)} (hx : x.rep 1 ≠ 0) :
    Projectivization.mk K ![x.rep 0 / x.rep 1, 1] (affine_ne_zero _) = x := by
  conv_rhs => rw [← mk_rep x]
  refine (mk_eq_mk_iff' K _ _ _ _).2 ⟨(x.rep 1)⁻¹, funext fun i => ?_⟩
  fin_cases i
  · simp [div_eq_inv_mul]
  · simp [hx]

/-- A point with `x₁ = 0` is the point at infinity. -/
private theorem eq_infinity {x : ℙ K (Fin 2 → K)} (hx : x.rep 1 = 0) :
    x = infinityPt := by
  conv_lhs => rw [← mk_rep x]
  refine (mk_eq_mk_iff' K _ _ _ _).2 ⟨x.rep 0, funext fun i => ?_⟩
  fin_cases i <;> simp [hx]

private theorem rep_affine (t : K) :
    (affinePt t).rep 1 ≠ 0 ∧
      (affinePt t).rep 0 / (affinePt t).rep 1 = t := by
  obtain ⟨a, ha⟩ := exists_smul_eq_mk_rep K ![t, 1] (affine_ne_zero t)
  rw [affinePt, ← ha]
  refine ⟨by simp [Units.smul_def], ?_⟩
  simp [Units.smul_def]

private theorem rep_infinity : (infinityPt : ℙ K (Fin 2 → K)).rep 1 = 0 := by
  obtain ⟨a, ha⟩ := exists_smul_eq_mk_rep K (![1, 0] : Fin 2 → K) infinity_ne_zero
  rw [infinityPt, ← ha]
  simp

/-- A multiset of points of the projective line is recovered from the roots of its binary form,
which are the finite points, and its cardinality, which counts the points at infinity too. -/
private theorem eq_map_roots_repPoly_add_replicate (m : Multiset (ℙ K (Fin 2 → K))) :
    m = (repPoly m).roots.map affinePt +
      Multiset.replicate (Multiset.card m - Multiset.card (repPoly m).roots)
        infinityPt := by
  classical
  have hfin : ((m.filter fun x => x.rep 1 ≠ 0).map fun x => x.rep 0 / x.rep 1).map
      affinePt = m.filter fun x => x.rep 1 ≠ 0 := by
    rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id (m.filter fun x => x.rep 1 ≠ 0)]
    exact Multiset.map_congr rfl fun x hx => mk_rep_div_rep (Multiset.mem_filter.1 hx).2
  have hinf : m.filter (fun x => ¬x.rep 1 ≠ 0) = Multiset.replicate
      (Multiset.card (m.filter fun x => ¬x.rep 1 ≠ 0)) infinityPt :=
    Multiset.eq_replicate_card.2 fun x hx => eq_infinity (not_not.1 (Multiset.mem_filter.1 hx).2)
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
    (coeff_vector_ne_zero (repPoly_ne_zero _) (natDegree_symPoly_le s))

private theorem binaryForm_def (s : Sym (ℙ K (Fin 2 → K)) n) :
    binaryForm s = Projectivization.mk K (fun k : Fin (n + 1) => (symPoly s).coeff k)
      (coeff_vector_ne_zero (repPoly_ne_zero _) (natDegree_symPoly_le s)) :=
  (rfl)

/-- Two polynomials of degree at most `n` whose coefficient vectors span the same point of `ℙⁿ`
differ by a nonzero scalar. -/
private theorem exists_eq_C_mul_of_mk_eq {p q : K[X]} (hp : p.natDegree ≤ n)
    (hq : q.natDegree ≤ n) (hp₀ : (fun k : Fin (n + 1) => p.coeff k) ≠ 0)
    (hq₀ : (fun k : Fin (n + 1) => q.coeff k) ≠ 0)
    (h : Projectivization.mk K (fun k : Fin (n + 1) => p.coeff k) hp₀ =
      Projectivization.mk K (fun k : Fin (n + 1) => q.coeff k) hq₀) :
    ∃ c : K, c ≠ 0 ∧ p = C c * q := by
  obtain ⟨a, ha⟩ := (mk_eq_mk_iff K _ _ hp₀ hq₀).1 h
  refine ⟨a, a.ne_zero, ?_⟩
  ext k
  rw [coeff_C_mul]
  by_cases hk : k ≤ n
  · simpa [Units.smul_def] using (congrFun ha ⟨k, Nat.lt_succ_of_le hk⟩).symm
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega),
      mul_zero]

/-- The binary form of the tuple of points `[vᵢ]`, computed from the homogeneous coordinates
`vᵢ`: its homogeneous coordinates are `TauCeti.binaryFormCoeff v`. -/
@[simp]
theorem binaryForm_ofFn_mk (v : Fin n → Fin 2 → K) (hv : ∀ i, v i ≠ 0) :
    binaryForm (ofFn fun i => Projectivization.mk K (v i) (hv i)) =
      Projectivization.mk K (binaryFormCoeff v) (binaryFormCoeff_ne_zero hv) := by
  choose a ha using fun i => exists_smul_eq_mk_rep K (v i) (hv i)
  have hpoly : symPoly (ofFn fun i => Projectivization.mk K (v i) (hv i)) =
      ∏ i, (C ((fun i => (a i : K) • v i) i 1) * X - C ((fun i => (a i : K) • v i) i 0)) := by
    simp only [symPoly, repPoly, Sym.coe_ofFn, Multiset.map_coe, Multiset.prod_coe,
      List.map_ofFn, List.prod_ofFn, Function.comp_apply, ← ha, Units.smul_def]
  have hvec : (fun k : Fin (n + 1) =>
      (symPoly (ofFn fun i => Projectivization.mk K (v i) (hv i))).coeff k) =
      (∏ i, (a i : K)) • binaryFormCoeff v := by
    rw [← binaryFormCoeff_smul, hpoly]
    rfl
  rw [binaryForm_def]
  exact (mk_eq_mk_iff' K _ _ _ _).2 ⟨∏ i, (a i : K), hvec.symm⟩

/-- **An unordered tuple of points of the projective line is determined by its binary form**, over
any field: the finite points are the roots of the dehomogenized form, and the remaining points are
at infinity. -/
theorem binaryForm_injective : Function.Injective (binaryForm (K := K) (n := n)) := by
  intro s t h
  rw [binaryForm_def, binaryForm_def] at h
  obtain ⟨c, hc, hst⟩ := exists_eq_C_mul_of_mk_eq (natDegree_symPoly_le s)
    (natDegree_symPoly_le t) _ _ h
  apply Sym.coe_injective
  rw [eq_map_roots_repPoly_add_replicate (s : Multiset (ℙ K (Fin 2 → K))),
    eq_map_roots_repPoly_add_replicate (t : Multiset (ℙ K (Fin 2 → K)))]
  simp only [symPoly] at hst
  rw [hst, roots_C_mul _ hc, Sym.card_coe, Sym.card_coe]

/-- The unordered tuple of `n` points whose finite points are the roots of `p`, counted with
multiplicity, completed by points at infinity. -/
private noncomputable def ofRoots (p : K[X]) (hp : p.natDegree ≤ n)
    (hroots : Multiset.card p.roots = p.natDegree) : Sym (ℙ K (Fin 2 → K)) n :=
  ⟨p.roots.map affinePt +
    Multiset.replicate (n - p.natDegree) infinityPt, by
      simp [hroots, Nat.add_sub_cancel' hp]⟩

private theorem coe_ofRoots (p : K[X]) (hp : p.natDegree ≤ n)
    (hroots : Multiset.card p.roots = p.natDegree) :
    (ofRoots p hp hroots : Multiset (ℙ K (Fin 2 → K))) =
      p.roots.map affinePt +
        Multiset.replicate (n - p.natDegree) infinityPt :=
  (rfl)

private theorem roots_repPoly_ofRoots (p : K[X]) (hp : p.natDegree ≤ n)
    (hroots : Multiset.card p.roots = p.natDegree) :
    (symPoly (ofRoots p hp hroots)).roots = p.roots := by
  classical
  have hinf : (Multiset.replicate (n - p.natDegree)
      (infinityPt : ℙ K (Fin 2 → K))).filter
        (fun x => x.rep 1 ≠ 0) = 0 :=
    Multiset.filter_eq_nil.2 fun x hx => by
      rw [Multiset.eq_of_mem_replicate hx]
      exact not_not.2 rep_infinity
  have hfin : (p.roots.map affinePt).filter
      (fun x => x.rep 1 ≠ 0) = p.roots.map affinePt :=
    Multiset.filter_eq_self.2 fun x hx => by
      obtain ⟨t, -, rfl⟩ := Multiset.mem_map.1 hx
      exact (rep_affine t).1
  rw [symPoly, roots_repPoly, coe_ofRoots, Multiset.filter_add, hinf, hfin, add_zero,
    Multiset.map_map]
  conv_rhs => rw [← Multiset.map_id p.roots]
  exact Multiset.map_congr rfl fun t _ => (rep_affine t).2

/-- Over an algebraically closed field, polynomials with the same roots differ by the ratio of
their leading coefficients: both split. -/
private theorem eq_C_mul_of_roots_eq [IsAlgClosed K] {p q : K[X]} (hp0 : p ≠ 0)
    (h : q.roots = p.roots) : q = C (q.leadingCoeff * p.leadingCoeff⁻¹) * p := by
  have hp := C_leadingCoeff_mul_prod_multiset_X_sub_C
    (splits_iff_card_roots.mp (IsAlgClosed.splits p))
  have hq := C_leadingCoeff_mul_prod_multiset_X_sub_C
    (splits_iff_card_roots.mp (IsAlgClosed.splits q))
  rw [h] at hq
  calc q = C q.leadingCoeff * (p.roots.map fun t => X - C t).prod := hq.symm
    _ = C (q.leadingCoeff * p.leadingCoeff⁻¹) *
        (C p.leadingCoeff * (p.roots.map fun t => X - C t).prod) := by
      rw [← mul_assoc, ← C_mul, mul_assoc, inv_mul_cancel₀ (leadingCoeff_ne_zero.2 hp0), mul_one]
    _ = C (q.leadingCoeff * p.leadingCoeff⁻¹) * p := by rw [hp]

/-- **Every point of `ℙⁿ` is the binary form of an unordered tuple of points of the projective
line** over an algebraically closed field: a nonzero binary form of degree `n` splits into linear
forms. -/
theorem binaryForm_surjective [IsAlgClosed K] :
    Function.Surjective (binaryForm (K := K) (n := n)) := by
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
  have hp0 : p ≠ 0 := fun h => hp₀ (by simp [h]; rfl)
  have hroots : Multiset.card p.roots = p.natDegree :=
    splits_iff_card_roots.mp (IsAlgClosed.splits p)
  refine ⟨ofRoots p hp hroots, ?_⟩
  -- the binary form of the tuple has the same roots as `p`, so they differ by a scalar
  have hq := eq_C_mul_of_roots_eq hp0 (roots_repPoly_ofRoots p hp hroots)
  rw [binaryForm_def]
  refine (mk_eq_mk_iff' K _ _ _ _).2
    ⟨(symPoly (ofRoots p hp hroots)).leadingCoeff *
      p.leadingCoeff⁻¹, funext fun k => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, ← hcoeff]
  conv_rhs => rw [hq]
  rw [coeff_C_mul]

/-- **The symmetric power of the projective line is projective space**: over an algebraically
closed field, sending an unordered `n`-tuple of points of `ℙ¹` to its binary form is a bijection
`Sym ℙ¹ n ≃ ℙⁿ`. -/
noncomputable def binaryFormEquiv [IsAlgClosed K] :
    Sym (ℙ K (Fin 2 → K)) n ≃ ℙ K (Fin (n + 1) → K) :=
  Equiv.ofBijective binaryForm ⟨binaryForm_injective, binaryForm_surjective⟩

@[simp]
theorem coe_binaryFormEquiv [IsAlgClosed K] : ⇑(binaryFormEquiv (K := K) (n := n)) = binaryForm :=
  (rfl)

/-- On unordered tuples of finite points `[t : 1]`, the binary form is the monic polynomial
`∏ₜ (X - t)` of the tuple, normalized to have top coordinate `1`: it is the elementary symmetric
chart `Sym.coeffEquiv`, read through the standard affine chart of `ℙⁿ` at the top coordinate. -/
theorem binaryForm_map_eq_affineChart_symm_coeffEquiv [IsAlgClosed K] (s : Sym K n) :
    binaryForm (s.map fun t => Projectivization.mk K ![t, 1] (by simp)) =
      (affineChart (Fin.last n)).symm (coeffEquiv K n s) := by
  obtain ⟨g, rfl⟩ := ofFn_surjective s
  rw [Sym.map_ofFn]
  refine (binaryForm_ofFn_mk (fun i => ![g i, 1]) fun i => affine_ne_zero (g i)).trans ?_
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
  have hrep : Sym.replicate n (Projectivization.mk K (![1, 0] : Fin 2 → K) infinity_ne_zero) =
      ofFn fun _ => Projectivization.mk K (![1, 0] : Fin 2 → K) infinity_ne_zero :=
    Sym.coe_injective (by simp [Sym.coe_ofFn, List.ofFn_const, Sym.coe_replicate,
      Multiset.coe_replicate])
  rw [hrep]
  refine (binaryForm_ofFn_mk (fun _ => ![1, 0]) fun _ => infinity_ne_zero).trans
    ((mk_eq_mk_iff' K _ _ _ _).2 ⟨(-1) ^ n, funext fun k => ?_⟩)
  have hprod : ∏ _i : Fin n, (C ((![1, 0] : Fin 2 → K) 1) * X - C ((![1, 0] : Fin 2 → K) 0)) =
      C ((-1) ^ n) := by
    simp
  rw [binaryFormCoeff_apply, hprod, coeff_C, Pi.smul_apply, smul_eq_mul]
  induction k using Fin.cases with
  | zero => simp
  | succ k => simp [Fin.succ_ne_zero]

end Sym
