/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.ForwardDiff.List
public import TauCeti.RingTheory.MvPolynomial.Line.IteratedDerivation
public import TauCeti.RingTheory.MvPolynomial.MultiHomogeneous.Basic
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import TauCeti.RingTheory.MvPolynomial.HasseDeriv.Taylor
import TauCeti.RingTheory.MvPolynomial.Homogeneous.PDeriv

/-!
# Polar forms of a polynomial and its finite differences

Let `f` be a polynomial in variables `σ`, and `m` a natural number. Its polar
forms of order `m` are the `σ`-indexed family of polynomials `Ψ_j(u¹, …, uᵐ)` in `m` vectors
`uⁱ`, obtained by differentiating `∂f/∂Xⱼ` in the directions `u¹, …, uᵐ` and taking the
constant term. Writing `D_u = ∑ₗ uₗ ∂/∂Xₗ` for the derivative `MvPolynomial.lineDerivation u`,
`Ψ_j(u¹, …, uᵐ) = (D_{u¹} ⋯ D_{uᵐ} ∂ⱼ f)(0)`.

Only the homogeneous component of degree `m + 1` of `f` contributes. If that component is
`∑ c_{j₁ ⋯ j_{m+1}} X_{j₁} ⋯ X_{j_{m+1}}`, summed over all tuples of indices, with coefficients
`c` symmetric in their indices, then `Ψ_j(u¹, …, uᵐ) = (m + 1)! ∑ c_{j₁ ⋯ jₘ j} u¹_{j₁} ⋯ uᵐ_{jₘ}`.
The description through derivatives needs no division and makes sense over every commutative
ring: at standard basis vectors `Ψ_j` gives the partial derivatives of order `m + 1` of `f` at
`0`. On the diagonal, `Ψ_j(u, …, u) = m! ∂ⱼ f(u)` when `f` is homogeneous of degree `m + 1`.

Polar forms describe finite differences. If `f` has total degree at most `m + 1`, then the
`m`-fold forward difference `Δ_{y¹} ⋯ Δ_{yᵐ}` of the polynomial function `a ↦ f(a)` is affine
in `a`, with linear part `∑ⱼ aⱼ Ψ_j(y¹, …, yᵐ)`. Hence the difference is independent of `a`
exactly when `(y¹, …, yᵐ)` is a common zero of the polar forms. This is the algebraic input of
Weyl differencing for a polynomial phase of degree `m + 1`: the locus of increments along which
the iterated difference of the phase is constant is the common zero locus of its polar forms.

## Main definitions

* `MvPolynomial.polarForm f m j`: the polar form `Ψ_j`, a polynomial in the variables
  `Fin m × σ`, the variable `(i, l)` being the coordinate `l` of the `i`-th vector.

## Main results

* `MvPolynomial.aeval_polarForm`: the value of `Ψ_j` at vectors with entries in any algebra is
  the constant term of iterated directional derivatives of `∂ⱼ f`.
* `MvPolynomial.isMultiHomogeneous_polarForm`, `MvPolynomial.aeval_polarForm_update_add`,
  `MvPolynomial.aeval_polarForm_update_smul`: `Ψ_j` is homogeneous of degree one in each of its `m`
  vectors, and multilinear in them.
* `MvPolynomial.rename_polarForm`, `MvPolynomial.sum_mul_aeval_polarForm_eq_of_perm`: `Ψ_j` is
  symmetric in its `m` vectors, and `∑ⱼ vⱼ Ψ_j(u¹, …, uᵐ)` is symmetric in the `m + 1` vectors
  `v, u¹, …, uᵐ`.
* `MvPolynomial.eval_single_polarForm`: at standard basis vectors the polar form gives the
  iterated partial derivatives of `f` at `0`, and
  `MvPolynomial.eval_single_polarForm_eq_of_perm` shows that these coefficients are symmetric.
* `MvPolynomial.polarForm_add`, `MvPolynomial.polarForm_smul`, `MvPolynomial.map_polarForm`:
  the polar forms are linear in `f` and commute with coefficient maps.
* `MvPolynomial.polarForm_homogeneousComponent`: only the component of degree `m + 1` of `f`
  contributes.
* `MvPolynomial.aeval_polarForm_diag`: for `f` homogeneous of degree `m + 1`, on the diagonal
  `Ψ_j(u, …, u) = m! ∂ⱼ f(u)`.
* `MvPolynomial.eq_zero_of_forall_eval_polarForm_diag_eq_zero`: for a form of degree `m + 1` whose
  projective hypersurface is smooth, over a ring without zero divisors in which `(m + 1)!` is
  nonzero, the diagonal meets the common zero locus of the polar forms only at `0`.
* `MvPolynomial.fwdDiffList_eval_eq_add_constantCoeff`: the iterated forward difference along `m`
  increments of a polynomial function of degree at most `m + 1`, for arbitrarily many variables, as
  its value at `0` plus the constant term of an iterated directional derivative.
* `MvPolynomial.fwdDiffList_eval_eq`: for finitely many variables, the `m`-fold forward difference
  of a polynomial function of degree at most `m + 1` is its value at `0` plus
  `∑ⱼ aⱼ Ψ_j(y¹, …, yᵐ)`.
* `MvPolynomial.forall_fwdDiffList_eval_eq_iff`: the difference is independent of the base point
  exactly when all polar forms vanish at the increments.

## References

* T. D. Browning and W. Sawin, *A geometric version of the circle method*, Ann. of Math.
  (2) 191 (2020), 893–948, §§5–6.
-/

public section

open scoped Nat

namespace MvPolynomial

open TauCeti

variable {R σ : Type*}

section Semiring

variable [CommSemiring R]

/-- The polar form `Ψ_j` of order `m` of `f`: the constant term of the derivative of `∂ⱼ f` in
the `m` generic directions `uⁱ = (X (i, l))ₗ`. Only the homogeneous component of degree `m + 1`
of `f` contributes (`MvPolynomial.polarForm_homogeneousComponent`), and its values at standard
basis vectors are the partial derivatives of order `m + 1` of `f` at `0`
(`MvPolynomial.eval_single_polarForm`). -/
noncomputable def polarForm (f : MvPolynomial σ R) (m : ℕ) (j : σ) :
    MvPolynomial (Fin m × σ) R :=
  constantCoeff (iteratedLineDerivation
    (List.ofFn fun (i : Fin m) (l : σ) ↦ (X (i, l) : MvPolynomial (Fin m × σ) R))
      (map C (pderiv j f)))

/-! ### Values -/

/-- The value of the polar form `Ψ_j` at vectors `u (i, ·)` with entries in an algebra is the
constant term of the derivative of `∂ⱼ f` in the directions `u (0, ·), …, u (m - 1, ·)`. -/
theorem aeval_polarForm {S : Type*} [CommSemiring S] [Algebra R S] (f : MvPolynomial σ R)
    (m : ℕ) (j : σ) (u : Fin m × σ → S) :
    aeval u (polarForm f m j) =
      constantCoeff (iteratedLineDerivation (List.ofFn fun i l ↦ u (i, l))
        (map (algebraMap R S) (pderiv j f))) := by
  rw [polarForm, ← AlgHom.coe_toRingHom, ← constantCoeff_map, map_iteratedLineDerivation,
    List.map_ofFn, map_map]
  simp only [Function.comp_def, AlgHom.coe_toRingHom, aeval_X]
  congr 3
  exact RingHom.ext fun r ↦ congrArg (fun g ↦ map g r) (RingHom.ext fun c ↦ by simp)

/-- The value of the polar form `Ψ_j` at vectors with entries in the coefficient ring. -/
theorem eval_polarForm (f : MvPolynomial σ R) (m : ℕ) (j : σ) (u : Fin m × σ → R) :
    eval u (polarForm f m j) =
      constantCoeff (iteratedLineDerivation (List.ofFn fun i l ↦ u (i, l)) (pderiv j f)) := by
  rw [← aeval_eq_eval, aeval_polarForm, Algebra.algebraMap_self, map_id]

/-- At the standard basis vectors `e_{ι 0}, …, e_{ι (m - 1)}` the polar form `Ψ_j` is the
partial derivative `∂_{ι 0} ⋯ ∂_{ι (m - 1)} ∂ⱼ f` at `0`. For the homogeneous component of
degree `m + 1` of `f` written with symmetric coefficients `c`, this is
`(m + 1)! c_{ι 0 ⋯ ι (m - 1) j}`. -/
theorem eval_single_polarForm [DecidableEq σ] (f : MvPolynomial σ R) (m : ℕ) (j : σ)
    (ι : Fin m → σ) :
    eval (fun p ↦ (Pi.single (ι p.1) (1 : R) : σ → R) p.2) (polarForm f m j) =
      constantCoeff ((List.ofFn ι).foldr (fun i q ↦ pderiv i q) (pderiv j f)) := by
  rw [eval_polarForm, ← iteratedLineDerivation_map_single, List.map_ofFn]
  rfl

/-! ### Multilinearity -/

/-- The polar form `Ψ_j` is additive in each of its vectors. -/
theorem aeval_polarForm_update_add {S : Type*} [CommSemiring S] [Algebra R S]
    (f : MvPolynomial σ R) {m : ℕ} (j : σ) (u : Fin m → σ → S) (i : Fin m) (v w : σ → S) :
    aeval (fun p ↦ Function.update u i (v + w) p.1 p.2) (polarForm f m j) =
      aeval (fun p ↦ Function.update u i v p.1 p.2) (polarForm f m j) +
        aeval (fun p ↦ Function.update u i w p.1 p.2) (polarForm f m j) := by
  simp only [aeval_polarForm, iteratedLineDerivation_ofFn_update_add, LinearMap.add_apply, map_add]

/-- The polar form `Ψ_j` commutes with scalar multiplication in each of its vectors. -/
theorem aeval_polarForm_update_smul {S : Type*} [CommSemiring S] [Algebra R S]
    (f : MvPolynomial σ R) {m : ℕ} (j : σ) (u : Fin m → σ → S) (i : Fin m) (c : S) (v : σ → S) :
    aeval (fun p ↦ Function.update u i (c • v) p.1 p.2) (polarForm f m j) =
      c * aeval (fun p ↦ Function.update u i v p.1 p.2) (polarForm f m j) := by
  simp only [aeval_polarForm, iteratedLineDerivation_ofFn_update_smul, LinearMap.smul_apply,
    constantCoeff_smul, smul_eq_mul]

/-- Differentiating in the generic direction `(X (h, l))ₗ` raises the degree of all coefficients
in the variables of block `h` by one, and preserves their degree in the other blocks. -/
private theorem isMultiHomogeneous_coeff_lineDerivation {κ : Type*} [DecidableEq κ] {e : κ → ℕ}
    (h : κ) {q : MvPolynomial σ (MvPolynomial (κ × σ) R)}
    (hq : ∀ d, IsMultiHomogeneous e (q.coeff d)) (d : σ →₀ ℕ) :
    IsMultiHomogeneous (Pi.single h 1 + e) ((lineDerivation (fun l ↦ X (h, l)) q).coeff d) := by
  rw [lineDerivation_apply_of_vars_subset _ subset_rfl, coeff_sum]
  refine IsMultiHomogeneous.sum _ _ fun i _ ↦ ?_
  rw [smul_eq_C_mul, coeff_C_mul, coeff_pderiv]
  refine (isMultiHomogeneous_X h i).mul ?_
  simpa using (hq (d + Finsupp.single i 1)).mul
    (isMultiHomogeneous_C (κ := κ) (ι := σ) ((d i : R) + 1))

/-- The polar form `Ψ_j` is multihomogeneous of degree one in each of its `m` vectors. -/
theorem isMultiHomogeneous_polarForm (f : MvPolynomial σ R) (m : ℕ) (j : σ) :
    IsMultiHomogeneous (fun _ ↦ 1) (polarForm f m j) := by
  have key (is : List (Fin m)) (d : σ →₀ ℕ) :
      IsMultiHomogeneous (is.map fun i ↦ (Pi.single i 1 : Fin m → ℕ)).sum
        ((iteratedLineDerivation (is.map fun i l ↦ (X (i, l) : MvPolynomial (Fin m × σ) R))
          (map C (pderiv j f))).coeff d) := by
    induction is generalizing d with
    | nil => simp [coeff_map]
    | cons i is ih =>
      simpa using isMultiHomogeneous_coeff_lineDerivation i ih d
  have hsum : ((List.finRange m).map fun i ↦ (Pi.single i 1 : Fin m → ℕ)).sum = fun _ ↦ 1 := by
    rw [← List.ofFn_eq_map, List.sum_ofFn, Finset.univ_sum_single (fun _ : Fin m ↦ 1)]
  rw [← hsum, polarForm, constantCoeff_eq, List.ofFn_eq_map]
  exact key _ 0

/-- The polar form `Ψ_j` of order `m` is homogeneous of degree `m`. -/
theorem isHomogeneous_polarForm (f : MvPolynomial σ R) (m : ℕ) (j : σ) :
    (polarForm f m j).IsHomogeneous m := by
  simpa using (isMultiHomogeneous_polarForm f m j).isHomogeneous

/-! ### Symmetry -/

/-- The polar form `Ψ_j` is symmetric in its `m` vectors. -/
theorem rename_polarForm (f : MvPolynomial σ R) {m : ℕ} (j : σ) (e : Equiv.Perm (Fin m)) :
    rename (Prod.map e id) (polarForm f m j) = polarForm f m j := by
  conv_rhs => rw [← aeval_X_left_apply (polarForm f m j)]
  rw [rename_eq_aeval, aeval_polarForm, aeval_polarForm]
  have hperm := e.ofFn_comp_perm fun i l ↦ (X (i, l) : MvPolynomial (Fin m × σ) R)
  rw [← iteratedLineDerivation_eq_of_perm hperm]
  rfl

/-- The combination `∑ⱼ vⱼ Ψ_j(u¹, …, uᵐ)` of the polar forms is the constant term of the
derivative of `f` in the `m + 1` directions `v, u¹, …, uᵐ`. -/
theorem sum_mul_aeval_polarForm [Fintype σ] {S : Type*} [CommSemiring S] [Algebra R S]
    (f : MvPolynomial σ R) {m : ℕ} (v : σ → S) (u : Fin m → σ → S) :
    ∑ j, v j * aeval (fun p ↦ u p.1 p.2) (polarForm f m j) =
      constantCoeff (iteratedLineDerivation (v :: List.ofFn u) (map (algebraMap R S) f)) := by
  rw [← iteratedLineDerivation_lineDerivation, lineDerivation_apply]
  simp only [aeval_polarForm, map_sum, map_smul, constantCoeff_smul, smul_eq_mul, pderiv_map]

/-- The combination `∑ⱼ vⱼ Ψ_j(u¹, …, uᵐ)` of the polar forms is symmetric in the `m + 1` vectors
`v, u¹, …, uᵐ`. -/
theorem sum_mul_aeval_polarForm_eq_of_perm [Fintype σ] {S : Type*} [CommSemiring S] [Algebra R S]
    (f : MvPolynomial σ R) {m : ℕ} {v v' : σ → S} {u u' : Fin m → σ → S}
    (h : (v :: List.ofFn u).Perm (v' :: List.ofFn u')) :
    ∑ j, v j * aeval (fun p ↦ u p.1 p.2) (polarForm f m j) =
      ∑ j, v' j * aeval (fun p ↦ u' p.1 p.2) (polarForm f m j) := by
  rw [sum_mul_aeval_polarForm, sum_mul_aeval_polarForm, iteratedLineDerivation_eq_of_perm h]

/-- The polar coefficients are symmetric: the value of `Ψ_j` at the standard basis vectors
`e_{ι 0}, …, e_{ι (m - 1)}` only depends on the indices `j, ι 0, …, ι (m - 1)` up to order. -/
theorem eval_single_polarForm_eq_of_perm [DecidableEq σ] (f : MvPolynomial σ R) {m : ℕ}
    {j j' : σ} {ι ι' : Fin m → σ} (h : (j :: List.ofFn ι).Perm (j' :: List.ofFn ι')) :
    eval (fun p ↦ (Pi.single (ι p.1) (1 : R) : σ → R) p.2) (polarForm f m j) =
      eval (fun p ↦ (Pi.single (ι' p.1) (1 : R) : σ → R) p.2) (polarForm f m j') := by
  have hcons (j : σ) (ι : Fin m → σ) :
      eval (fun p ↦ (Pi.single (ι p.1) (1 : R) : σ → R) p.2) (polarForm f m j) =
        constantCoeff (iteratedLineDerivation
          ((j :: List.ofFn ι).map fun i ↦ (Pi.single i 1 : σ → R)) f) := by
    rw [eval_single_polarForm, ← iteratedLineDerivation_map_single, List.map_cons,
      ← iteratedLineDerivation_lineDerivation, lineDerivation_single]
  rw [hcons, hcons, iteratedLineDerivation_eq_of_perm (h.map _)]

/-! ### Dependence on the polynomial -/

/-- The polar forms are additive in the polynomial. -/
@[simp]
theorem polarForm_add (f g : MvPolynomial σ R) (m : ℕ) (j : σ) :
    polarForm (f + g) m j = polarForm f m j + polarForm g m j := by
  simp only [polarForm, map_add]

/-- The polar forms commute with scalar multiplication of the polynomial. -/
@[simp]
theorem polarForm_smul (c : R) (f : MvPolynomial σ R) (m : ℕ) (j : σ) :
    polarForm (c • f) m j = c • polarForm f m j := by
  rw [polarForm, polarForm, Derivation.map_smul, smul_eq_C_mul, map_mul, map_C, ← smul_eq_C_mul,
    map_smul, smul_eq_C_mul, map_mul, constantCoeff_C, smul_eq_C_mul]

/-- The polar forms of the zero polynomial vanish. -/
@[simp]
theorem polarForm_zero (m : ℕ) (j : σ) : polarForm (0 : MvPolynomial σ R) m j = 0 := by
  simp only [polarForm, map_zero]

/-- Only the homogeneous component of degree `m + 1` of `f` contributes to its polar forms of
order `m`. -/
@[simp]
theorem polarForm_homogeneousComponent (f : MvPolynomial σ R) (m : ℕ) (j : σ) :
    polarForm (homogeneousComponent (m + 1) f) m j = polarForm f m j := by
  rw [polarForm, polarForm, constantCoeff_iteratedLineDerivation,
    constantCoeff_iteratedLineDerivation (p := map C (pderiv j f)), List.length_ofFn,
    ← map_homogeneousComponent, ← map_homogeneousComponent, homogeneousComponent_pderiv,
    homogeneousComponent_pderiv, homogeneousComponent_eq_self
      (homogeneousComponent_isHomogeneous _ _)]

/-- The polar forms commute with coefficient maps. -/
@[simp]
theorem map_polarForm {S : Type*} [CommSemiring S] (g : R →+* S) (f : MvPolynomial σ R)
    (m : ℕ) (j : σ) : map g (polarForm f m j) = polarForm (map g f) m j := by
  have hC : (map g).comp (C : R →+* MvPolynomial (Fin m × σ) R) = C.comp g :=
    RingHom.ext fun r ↦ map_C g r
  rw [polarForm, polarForm, ← constantCoeff_map, map_iteratedLineDerivation, List.map_ofFn,
    map_map, hC, pderiv_map, map_map]
  simp only [Function.comp_def, map_X]

/-! ### The diagonal -/

/-- On the diagonal, the polar form of a homogeneous polynomial of degree `m + 1` is `m!` times
the corresponding partial derivative: `Ψ_j(u, …, u) = m! ∂ⱼ f(u)`. -/
theorem aeval_polarForm_diag {S : Type*} [CommSemiring S] [Algebra R S] {m : ℕ}
    {f : MvPolynomial σ R} (hf : f.IsHomogeneous (m + 1)) (j : σ) (u : σ → S) :
    aeval (fun p ↦ u p.2) (polarForm f m j) = m ! * aeval u (pderiv j f) := by
  rw [aeval_polarForm, show (List.ofFn fun (_ : Fin m) (l : σ) ↦ u l) = List.replicate m u from
    List.ofFn_const m u, IsHomogeneous.constantCoeff_iteratedLineDerivation_replicate
      (by simpa using (hf.pderiv (i := j)).map _), eval_map, aeval_def]

/-- If the projective hypersurface of a form `f` of degree `m + 1` is smooth, in the sense that no
nonzero zero of `f` is a common zero of its partial derivatives, and `(m + 1)!` is nonzero in a
coefficient ring without zero divisors, then the diagonal `(u, …, u)` meets the common zero locus
of the polar forms of order `m` only at `u = 0`. -/
theorem eq_zero_of_forall_eval_polarForm_diag_eq_zero [NoZeroDivisors R] {m : ℕ}
    {f : MvPolynomial σ R} (hf : f.IsHomogeneous (m + 1)) (hm : ((m + 1)! : R) ≠ 0)
    (hsmooth : ∀ a : σ → R, a ≠ 0 → eval a f = 0 → ∃ j, eval a (pderiv j f) ≠ 0)
    {u : σ → R} (hu : ∀ j, eval (fun p ↦ u p.2) (polarForm f m j) = 0) : u = 0 := by
  rw [Nat.factorial_succ, Nat.cast_mul, mul_ne_zero_iff] at hm
  have hderiv (j : σ) : eval u (pderiv j f) = 0 := by
    have h := aeval_polarForm_diag (S := R) hf j u
    rw [aeval_eq_eval, aeval_eq_eval, hu j, zero_eq_mul] at h
    exact h.resolve_left hm.2
  have heuler : ((m + 1 : ℕ) : R) * eval u f = 0 := by
    rw [← hf.eval_lineDerivation_self u, lineDerivation_apply_of_vars_subset u subset_rfl]
    simp [smul_eval, hderiv]
  by_contra hne
  obtain ⟨j, hj⟩ := hsmooth u hne ((mul_eq_zero.mp heuler).resolve_left hm.1)
  exact hj (hderiv j)

end Semiring

/-! ### Finite differences -/

section Ring

variable [CommRing R]

/-- The polynomial `Δ_{y¹} ⋯ Δ_{yᵏ} f`, built from Taylor shifts, represents the iterated
forward difference of the polynomial function of `f`. -/
theorem eval_foldr_taylor_sub (ys : List (σ → R)) (p : MvPolynomial σ R) (a : σ → R) :
    eval a (ys.foldr (fun h q ↦ taylor h q - q) p) = fwdDiffList ys (fun a ↦ eval a p) a := by
  induction ys generalizing a with
  | nil => simp
  | cons h ys ih =>
    simp only [List.foldr_cons, map_sub, eval_taylor, ih, fwdDiffList_cons, fwdDiff, add_comm]

/-- Each forward difference lowers the degree by one and replaces the top component by its
directional derivative. -/
private theorem foldr_taylor_sub_aux (ys : List (σ → R)) {m : ℕ} {p : MvPolynomial σ R}
    (hp : p.totalDegree ≤ m + ys.length) :
    (ys.foldr (fun h q ↦ taylor h q - q) p).totalDegree ≤ m ∧
      homogeneousComponent m (ys.foldr (fun h q ↦ taylor h q - q) p) =
        iteratedLineDerivation ys (homogeneousComponent (m + ys.length) p) := by
  induction ys generalizing m with
  | nil => exact ⟨hp, by simp⟩
  | cons h ys ih =>
    have hp' : p.totalDegree ≤ m + 1 + ys.length := by rw [List.length_cons] at hp; omega
    obtain ⟨ih₁, ih₂⟩ := ih hp'
    refine ⟨totalDegree_taylor_sub_le ih₁ h, ?_⟩
    rw [List.foldr_cons, homogeneousComponent_taylor_sub ih₁, ih₂,
      iteratedLineDerivation_cons_apply, List.length_cons, Nat.add_right_comm, Nat.add_assoc]

/-- The iterated forward difference of the polynomial function of `f` along a list `ys` of
increments, where `f` has total degree at most one more than the length of `ys`, is affine in the
base point `a`: it is its value at `0` plus the constant term of the derivative of `f` in the
direction `a` and the directions `ys`. -/
theorem fwdDiffList_eval_eq_add_constantCoeff (ys : List (σ → R)) {f : MvPolynomial σ R}
    (hf : f.totalDegree ≤ ys.length + 1) (a : σ → R) :
    fwdDiffList ys (fun a ↦ eval a f) a =
      fwdDiffList ys (fun a ↦ eval a f) 0 +
        constantCoeff (iteratedLineDerivation (a :: ys) f) := by
  obtain ⟨hQ₁, hQ₂⟩ := foldr_taylor_sub_aux ys (m := 1) (p := f) (by omega)
  rw [← eval_foldr_taylor_sub, ← eval_foldr_taylor_sub]
  set Q := ys.foldr (fun h q ↦ taylor h q - q) f
  -- By Euler's identity the linear part of `Q` is `a ↦ (∂_a Q₁)(0)`.
  have hlin (b : σ → R) : eval b (homogeneousComponent 1 Q) =
      constantCoeff (iteratedLineDerivation (b :: ys) f) := by
    have hhom : (homogeneousComponent 1 Q).IsHomogeneous (0 + 1) :=
      homogeneousComponent_isHomogeneous 1 Q
    have h := hhom.eval_lineDerivation_self b
    rw [← homogeneousComponent_eq_self (hhom.lineDerivation b), homogeneousComponent_zero,
      eval_C, zero_add, Nat.cast_one, one_mul, ← constantCoeff_eq] at h
    rw [← h, hQ₂, ← iteratedLineDerivation_cons_apply, constantCoeff_iteratedLineDerivation _ f,
      List.length_cons, Nat.add_comm]
  have hQ : Q = C (Q.coeff 0) + homogeneousComponent 1 Q := by
    rw [← homogeneousComponent_zero]
    simpa [Finset.sum_range_succ] using (sum_homogeneousComponent_of_totalDegree_le hQ₁).symm
  rw [hQ, map_add, map_add, hlin, hlin]
  simp

/-- The `m`-fold forward difference of the polynomial function of `f`, of total degree at most
`m + 1`, along increments `y 0, …, y (m - 1)` is affine in the base point `a`: it is its value at
`0` plus `∑ⱼ aⱼ Ψ_j(y 0, …, y (m - 1))`, where `Ψ_j` are the polar forms of `f`. -/
theorem fwdDiffList_eval_eq [Fintype σ] {m : ℕ} {f : MvPolynomial σ R}
    (hf : f.totalDegree ≤ m + 1) (y : Fin m → σ → R) (a : σ → R) :
    fwdDiffList (List.ofFn y) (fun a ↦ eval a f) a =
      fwdDiffList (List.ofFn y) (fun a ↦ eval a f) 0 +
        ∑ j, a j * eval (fun p ↦ y p.1 p.2) (polarForm f m j) := by
  rw [fwdDiffList_eval_eq_add_constantCoeff _ (by rwa [List.length_ofFn])]
  simpa [aeval_eq_eval, MvPolynomial.map_id] using (sum_mul_aeval_polarForm f a y).symm

/-- The `m`-fold forward difference of the polynomial function of `f`, of total degree at most
`m + 1`, along increments `y 0, …, y (m - 1)` is independent of the base point exactly when the
increments are a common zero of the polar forms of `f`. -/
theorem forall_fwdDiffList_eval_eq_iff {m : ℕ} {f : MvPolynomial σ R}
    (hf : f.totalDegree ≤ m + 1) (y : Fin m → σ → R) :
    (∀ a, fwdDiffList (List.ofFn y) (fun a ↦ eval a f) a =
        fwdDiffList (List.ofFn y) (fun a ↦ eval a f) 0) ↔
      ∀ j, eval (fun p ↦ y p.1 p.2) (polarForm f m j) = 0 := by
  classical
  have hdiff (a : σ → R) := fwdDiffList_eval_eq_add_constantCoeff (List.ofFn y)
    (by rwa [List.length_ofFn]) (f := f) a
  simp only [eval_polarForm]
  refine ⟨fun h j ↦ ?_, fun h a ↦ ?_⟩
  · have h' := hdiff (Pi.single j 1)
    rwa [h, left_eq_add, ← iteratedLineDerivation_lineDerivation, lineDerivation_single] at h'
  · rw [hdiff, iteratedLineDerivation_cons_apply, lineDerivation_apply_of_vars_subset a subset_rfl]
    simp [constantCoeff_smul, pderiv_iteratedLineDerivation, h]

end Ring

end MvPolynomial
