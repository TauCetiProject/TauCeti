/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.RingTheory.MvPolynomial.OrderAt
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.RingTheory.MvPolynomial.HasseDeriv.Taylor
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import TauCeti.RingTheory.MvPolynomial.Homogeneous.PDeriv

/-!
# Polar forms of a polynomial and its finite differences

Let `f` be a polynomial in finitely many variables `σ`, and `m` a natural number. Its polar
forms of order `m` are the `σ`-indexed family of polynomials `Ψ_j(u¹, …, uᵐ)` in `m` vectors
`uⁱ`, obtained by differentiating `∂f/∂Xⱼ` in the directions `u¹, …, uᵐ` and taking the
constant term. Writing `D_u = ∑ₗ uₗ ∂/∂Xₗ` for the derivative in the direction `u`,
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
* `MvPolynomial.eval_single_polarForm`: at standard basis vectors the polar form gives the
  iterated partial derivatives of `f` at `0`, and
  `MvPolynomial.eval_single_polarForm_eq_of_perm` shows that these coefficients are symmetric.
* `MvPolynomial.polarForm_add`, `MvPolynomial.polarForm_smul`, `MvPolynomial.map_polarForm`:
  the polar forms are linear in `f` and commute with coefficient maps.
* `MvPolynomial.polarForm_homogeneousComponent`: only the component of degree `m + 1` of `f`
  contributes.
* `MvPolynomial.aeval_polarForm_diag`: on the diagonal, `Ψ_j(u, …, u) = m! ∂ⱼ f(u)`.
* `MvPolynomial.eq_zero_of_forall_eval_polarForm_diag_eq_zero`: for a form whose projective
  hypersurface is smooth, the diagonal meets the common zero locus of the polar forms only at `0`.
* `MvPolynomial.homogeneousComponent_taylor_sub`: the difference `f(X + h) - f(X)` of a
  polynomial of degree at most `m + 1` has degree at most `m`, and its component of degree `m`
  is the derivative in the direction `h` of the component of degree `m + 1` of `f`.
* `MvPolynomial.foldr_fwdDiff_eval_eq`: the `m`-fold forward difference of a polynomial
  function of degree at most `m + 1` is its value at `0` plus `∑ⱼ aⱼ Ψ_j(y¹, …, yᵐ)`.
* `MvPolynomial.forall_foldr_fwdDiff_eval_eq_iff`: the difference is independent of the base point
  exactly when all polar forms vanish at the increments.

## References

* T. D. Browning and W. Sawin, *A geometric version of the circle method*, Ann. of Math.
  (2) 191 (2020), 893–948, §§5–6.
-/

public section

open scoped Nat

namespace MvPolynomial

variable {R σ : Type*}

section Semiring

variable [CommSemiring R] [Fintype σ]

/-! ### Iterated directional derivatives -/

section Directional

/-- Coefficient maps commute with iterated directional derivatives. -/
private theorem map_foldr_sum_smul_pderiv {A B : Type*} [CommSemiring A] [CommSemiring B]
    (g : A →+* B) (vs : List (σ → A)) (p : MvPolynomial σ A) :
    map g (vs.foldr (fun v q ↦ ∑ l, v l • pderiv l q) p) =
      (vs.map fun v l ↦ g (v l)).foldr (fun v q ↦ ∑ l, v l • pderiv l q) (map g p) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    rw [List.foldr_cons, List.map_cons, List.foldr_cons, ← ih]
    simp only [map_sum, smul_eq_C_mul, map_mul, map_C, pderiv_map]

/-- Iterated directional derivatives are additive. -/
private theorem foldr_sum_smul_pderiv_add {A : Type*} [CommSemiring A] (vs : List (σ → A))
    (p q : MvPolynomial σ A) :
    vs.foldr (fun v q ↦ ∑ l, v l • pderiv l q) (p + q) =
      vs.foldr (fun v q ↦ ∑ l, v l • pderiv l q) p +
        vs.foldr (fun v q ↦ ∑ l, v l • pderiv l q) q := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp only [List.foldr_cons, ih, map_add, smul_add, Finset.sum_add_distrib]

/-- Iterated directional derivatives commute with scalar multiplication. -/
private theorem foldr_sum_smul_pderiv_smul {A : Type*} [CommSemiring A] (vs : List (σ → A))
    (c : A) (p : MvPolynomial σ A) :
    vs.foldr (fun v q ↦ ∑ l, v l • pderiv l q) (c • p) =
      c • vs.foldr (fun v q ↦ ∑ l, v l • pderiv l q) p := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.foldr_cons, ih, Derivation.map_smul, Finset.smul_sum, smul_comm (v _) c]

/-- Iterated directional derivatives commute with a partial derivative. -/
private theorem pderiv_foldr_sum_smul_pderiv (vs : List (σ → R)) (j : σ)
    (p : MvPolynomial σ R) :
    pderiv j (vs.foldr (fun v q ↦ ∑ l, v l • pderiv l q) p) =
      vs.foldr (fun v q ↦ ∑ l, v l • pderiv l q) (pderiv j p) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.foldr_cons, map_sum, Derivation.map_smul, pderiv_comm j, ih]

/-- Iterated derivatives in the directions of a list lower homogeneous components by the length
of the list. -/
private theorem homogeneousComponent_foldr_sum_smul_pderiv (vs : List (σ → R)) (n : ℕ)
    (p : MvPolynomial σ R) :
    homogeneousComponent n (vs.foldr (fun v q ↦ ∑ l, v l • pderiv l q) p) =
      vs.foldr (fun v q ↦ ∑ l, v l • pderiv l q) (homogeneousComponent (n + vs.length) p) := by
  induction vs generalizing n with
  | nil => rfl
  | cons v vs ih =>
    rw [List.foldr_cons, List.foldr_cons, List.length_cons,
      show n + (vs.length + 1) = n + 1 + vs.length by omega, ← ih]
    simp only [map_sum, map_smul, homogeneousComponent_pderiv]

/-- The constant term of iterated derivatives in the directions of a list only sees the
homogeneous component whose degree is the length of the list. -/
private theorem constantCoeff_foldr_sum_smul_pderiv (vs : List (σ → R)) (p : MvPolynomial σ R) :
    constantCoeff (vs.foldr (fun v q ↦ ∑ l, v l • pderiv l q) p) =
      constantCoeff (vs.foldr (fun v q ↦ ∑ l, v l • pderiv l q)
        (homogeneousComponent vs.length p)) := by
  have h := congrArg constantCoeff (homogeneousComponent_foldr_sum_smul_pderiv vs 0 p)
  rwa [homogeneousComponent_zero, constantCoeff_C, ← constantCoeff_eq, zero_add] at h

/-- Differentiating a homogeneous polynomial in the direction `v` as often as its degree gives
`n!` times its value at `v`. -/
private theorem constantCoeff_foldr_replicate_sum_smul_pderiv (v : σ → R) {n : ℕ}
    {p : MvPolynomial σ R} (hp : p.IsHomogeneous n) :
    constantCoeff ((List.replicate n v).foldr (fun v q ↦ ∑ l, v l • pderiv l q) p) =
      n ! * eval v p := by
  induction n generalizing p with
  | zero =>
    rw [totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp hp.totalDegree_le)]
    simp
  | succ n ih =>
    have hhom : (∑ l, v l • pderiv l p).IsHomogeneous n :=
      IsHomogeneous.sum _ _ _ fun l _ ↦ by
        simpa [smul_eq_C_mul] using (isHomogeneous_C σ (v l)).mul hp.pderiv
    have heuler : eval v (∑ l, v l • pderiv l p) = (n + 1 : ℕ) * eval v p := by
      simpa [nsmul_eq_mul, smul_eval] using congrArg (eval v) hp.sum_X_mul_pderiv
    rw [List.replicate_succ', List.foldr_append, List.foldr_cons, List.foldr_nil, ih hhom,
      heuler, Nat.factorial_succ, Nat.cast_mul]
    ring

end Directional

/-! ### Polar forms -/

/-- The polar form `Ψ_j` of order `m` of `f`: the constant term of the derivative of `∂ⱼ f` in
the `m` generic directions `uⁱ = (X (i, l))ₗ`. Only the homogeneous component of degree `m + 1`
of `f` contributes (`MvPolynomial.polarForm_homogeneousComponent`), and its values at standard
basis vectors are the partial derivatives of order `m + 1` of `f` at `0`
(`MvPolynomial.eval_single_polarForm`). -/
noncomputable def polarForm (f : MvPolynomial σ R) (m : ℕ) (j : σ) :
    MvPolynomial (Fin m × σ) R :=
  constantCoeff
    ((List.ofFn fun i : Fin m ↦ fun l : σ ↦ (X (i, l) : MvPolynomial (Fin m × σ) R)).foldr
      (fun v q ↦ ∑ l, v l • pderiv l q) (map C (pderiv j f)))

/-- The value of the polar form `Ψ_j` at vectors `u (i, ·)` with entries in an algebra is the
constant term of the derivative of `∂ⱼ f` in the directions `u (0, ·), …, u (m - 1, ·)`. -/
theorem aeval_polarForm {S : Type*} [CommSemiring S] [Algebra R S] (f : MvPolynomial σ R)
    (m : ℕ) (j : σ) (u : Fin m × σ → S) :
    aeval u (polarForm f m j) =
      constantCoeff ((List.ofFn fun i l ↦ u (i, l)).foldr (fun v q ↦ ∑ l, v l • pderiv l q)
        (map (algebraMap R S) (pderiv j f))) := by
  rw [polarForm, ← AlgHom.coe_toRingHom, ← constantCoeff_map, map_foldr_sum_smul_pderiv,
    List.map_ofFn, map_map]
  simp only [Function.comp_def, AlgHom.coe_toRingHom, aeval_X]
  congr 3
  exact RingHom.ext fun r ↦ congrArg (fun g ↦ map g r) (RingHom.ext fun c ↦ by simp)

/-- The value of the polar form `Ψ_j` at vectors with entries in the coefficient ring. -/
theorem eval_polarForm (f : MvPolynomial σ R) (m : ℕ) (j : σ) (u : Fin m × σ → R) :
    eval u (polarForm f m j) =
      constantCoeff ((List.ofFn fun i l ↦ u (i, l)).foldr (fun v q ↦ ∑ l, v l • pderiv l q)
        (pderiv j f)) := by
  rw [← aeval_eq_eval, aeval_polarForm, Algebra.algebraMap_self, map_id]

/-- At the standard basis vectors `e_{ι 0}, …, e_{ι (m - 1)}` the polar form `Ψ_j` is the
partial derivative `∂_{ι 0} ⋯ ∂_{ι (m - 1)} ∂ⱼ f` at `0`. For the homogeneous component of
degree `m + 1` of `f` written with symmetric coefficients `c`, this is
`(m + 1)! c_{ι 0 ⋯ ι (m - 1) j}`. -/
theorem eval_single_polarForm [DecidableEq σ] (f : MvPolynomial σ R) (m : ℕ) (j : σ)
    (ι : Fin m → σ) :
    eval (fun p ↦ (Pi.single (ι p.1) (1 : R) : σ → R) p.2) (polarForm f m j) =
      constantCoeff ((List.ofFn ι).foldr (fun i q ↦ pderiv i q) (pderiv j f)) := by
  have hlist : (List.ofFn fun i (l : σ) ↦ (Pi.single (ι i) (1 : R) : σ → R) l) =
      (List.ofFn ι).map fun i l ↦ (Pi.single i (1 : R) : σ → R) l := by
    simp [List.map_ofFn, Function.comp_def]
  rw [eval_polarForm]
  dsimp only
  rw [hlist, List.foldr_map]
  congr 2
  funext i q
  simp [Pi.single_apply, ite_smul]

/-- The polar coefficients are symmetric: the value of `Ψ_j` at the standard basis vectors
`e_{ι 0}, …, e_{ι (m - 1)}` only depends on the indices `j, ι 0, …, ι (m - 1)` up to order. -/
theorem eval_single_polarForm_eq_of_perm [DecidableEq σ] (f : MvPolynomial σ R) {m : ℕ}
    {j j' : σ} {ι ι' : Fin m → σ} (h : (j :: List.ofFn ι).Perm (j' :: List.ofFn ι')) :
    eval (fun p ↦ (Pi.single (ι p.1) (1 : R) : σ → R) p.2) (polarForm f m j) =
      eval (fun p ↦ (Pi.single (ι' p.1) (1 : R) : σ → R) p.2) (polarForm f m j') := by
  have hcomm (l : List σ) (j : σ) :
      l.foldr (fun i q ↦ pderiv i q) (pderiv j f) = (j :: l).foldr (fun i q ↦ pderiv i q) f := by
    induction l with
    | nil => rfl
    | cons i l ih => rw [List.foldr_cons, ih, List.foldr_cons, List.foldr_cons, List.foldr_cons,
        pderiv_comm]
  have : LeftCommutative fun (i : σ) (q : MvPolynomial σ R) ↦ pderiv i q :=
    ⟨fun i i' q ↦ pderiv_comm i i' q⟩
  rw [eval_single_polarForm, eval_single_polarForm, hcomm, hcomm, h.foldr_eq]

/-- The polar forms are additive in the polynomial. -/
theorem polarForm_add (f g : MvPolynomial σ R) (m : ℕ) (j : σ) :
    polarForm (f + g) m j = polarForm f m j + polarForm g m j := by
  rw [polarForm, polarForm, polarForm, map_add, map_add, foldr_sum_smul_pderiv_add, map_add]

/-- The polar forms commute with scalar multiplication of the polynomial. -/
theorem polarForm_smul (c : R) (f : MvPolynomial σ R) (m : ℕ) (j : σ) :
    polarForm (c • f) m j = c • polarForm f m j := by
  rw [polarForm, polarForm, Derivation.map_smul, smul_eq_C_mul, map_mul, map_C, ← smul_eq_C_mul,
    foldr_sum_smul_pderiv_smul, smul_eq_C_mul, map_mul, constantCoeff_C, smul_eq_C_mul]

/-- The polar forms of the zero polynomial vanish. -/
@[simp]
theorem polarForm_zero (m : ℕ) (j : σ) : polarForm (0 : MvPolynomial σ R) m j = 0 := by
  simpa using polarForm_smul (0 : R) 0 m j

/-- Only the homogeneous component of degree `m + 1` of `f` contributes to its polar forms of
order `m`. -/
@[simp]
theorem polarForm_homogeneousComponent (f : MvPolynomial σ R) (m : ℕ) (j : σ) :
    polarForm (homogeneousComponent (m + 1) f) m j = polarForm f m j := by
  rw [polarForm, polarForm, constantCoeff_foldr_sum_smul_pderiv,
    constantCoeff_foldr_sum_smul_pderiv (p := map C (pderiv j f)), List.length_ofFn,
    ← map_homogeneousComponent, ← map_homogeneousComponent, homogeneousComponent_pderiv,
    homogeneousComponent_pderiv, homogeneousComponent_eq_self
      (homogeneousComponent_isHomogeneous _ _)]

/-- The polar forms commute with coefficient maps. -/
@[simp]
theorem map_polarForm {S : Type*} [CommSemiring S] (g : R →+* S) (f : MvPolynomial σ R)
    (m : ℕ) (j : σ) : map g (polarForm f m j) = polarForm (map g f) m j := by
  have hC : (map g).comp (C : R →+* MvPolynomial (Fin m × σ) R) = C.comp g :=
    RingHom.ext fun r ↦ map_C g r
  rw [polarForm, polarForm, ← constantCoeff_map, map_foldr_sum_smul_pderiv, List.map_ofFn,
    map_map, hC, pderiv_map, map_map]
  simp only [Function.comp_def, map_X]

/-- On the diagonal, the polar form of a homogeneous polynomial of degree `m + 1` is `m!` times
the corresponding partial derivative: `Ψ_j(u, …, u) = m! ∂ⱼ f(u)`. -/
theorem aeval_polarForm_diag {S : Type*} [CommSemiring S] [Algebra R S] {m : ℕ}
    {f : MvPolynomial σ R} (hf : f.IsHomogeneous (m + 1)) (j : σ) (u : σ → S) :
    aeval (fun p ↦ u p.2) (polarForm f m j) = m ! * aeval u (pderiv j f) := by
  rw [aeval_polarForm, show (List.ofFn fun (_ : Fin m) (l : σ) ↦ u l) = List.replicate m u from
    List.ofFn_const m u,
    constantCoeff_foldr_replicate_sum_smul_pderiv u (by simpa using (hf.pderiv (i := j)).map _),
    eval_map, aeval_def]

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
    simpa [nsmul_eq_mul, hderiv] using (congrArg (eval u) hf.sum_X_mul_pderiv).symm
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
    eval a (ys.foldr (fun h q ↦ taylor h q - q) p) = ys.foldr fwdDiff (fun a ↦ eval a p) a := by
  induction ys generalizing a with
  | nil => rfl
  | cons h ys ih => simp only [List.foldr_cons, map_sub, eval_taylor, ih, fwdDiff, add_comm]

/-- The Taylor shift `f(X + h)` is `f`, plus the Taylor form of order one at `(X, h)`, plus terms
whose components of every degree `m ≥ deg f - 1` vanish. -/
private theorem exists_taylor_eq (h : σ → R) (p : MvPolynomial σ R) :
    ∃ r : MvPolynomial σ R,
      taylor h p = p + eval₂ (RingHom.id _) (fun i ↦ C (h i)) (taylorForm p 1) + r ∧
        ∀ m, p.totalDegree ≤ m + 1 →
          (eval₂ (RingHom.id _) (fun i ↦ C (h i)) (taylorForm p 1)).totalDegree ≤ m ∧
            r.totalDegree ≤ m ∧ homogeneousComponent m r = 0 := by
  set ψ := eval₂Hom (RingHom.id (MvPolynomial σ R)) fun i ↦ C (h i)
  set N := (taylor (X : σ → MvPolynomial σ R) (map C p)).totalDegree
  -- Substituting `h` for the direction variables in `p(X + Y)` gives `p(X + h)`.
  have hψ (q : MvPolynomial σ R) :
      ψ (taylor (X : σ → MvPolynomial σ R) (map C q)) = taylor h q := by
    induction q using MvPolynomial.induction_on with
    | C r => simp [ψ]
    | add q q' hq hq' => simp [hq, hq']
    | mul_X q i hq => simp [ψ, ← hq, add_comm]
  -- Substituting constants for the direction variables does not raise the total degree beyond
  -- that of the coefficients.
  have hdeg {Q : MvPolynomial σ (MvPolynomial σ R)} {n : ℕ}
      (hQ : ∀ d, (Q.coeff d).totalDegree ≤ n) : (ψ Q).totalDegree ≤ n := by
    rw [coe_eval₂Hom, eval₂_eq]
    refine totalDegree_finsetSum_le fun d _ ↦ (totalDegree_mul _ _).trans ?_
    simp only [← map_pow, ← map_prod, totalDegree_C, RingHom.id_apply, add_zero]
    exact hQ d
  -- Group the Taylor expansion `p(X + Y)` by the degree `s` in `Y` and substitute `Y = h`.
  have hsum : taylor h p = ∑ s ∈ Finset.range (N + 1 + 1), ψ (taylorForm p s) := by
    simp only [taylorForm_def, ← map_sum,
      sum_homogeneousComponent_of_totalDegree_le (Nat.le_succ N), hψ]
  have hterm (m s : ℕ) (hp : p.totalDegree ≤ m + 1) :
      (ψ (taylorForm p (s + 2))).totalDegree ≤ m ∧
        homogeneousComponent m (ψ (taylorForm p (s + 2))) = 0 := by
    by_cases hs : p.totalDegree < s + 2
    · simp [taylorForm_eq_zero_of_totalDegree_lt hs]
    · have hle := hdeg (totalDegree_coeff_taylorForm_le p (s + 2))
      exact ⟨hle.trans (by omega), homogeneousComponent_eq_zero _ _ (hle.trans_lt (by omega))⟩
  refine ⟨∑ s ∈ Finset.range N, ψ (taylorForm p (s + 2)), ?_, fun m hp ↦ ⟨?_, ?_, ?_⟩⟩
  · rw [hsum, Finset.sum_range_succ', Finset.sum_range_succ', taylorForm_zero]
    simp only [ψ, coe_eval₂Hom, eval₂_C, RingHom.id_apply, zero_add]
    abel
  · exact (hdeg (totalDegree_coeff_taylorForm_le p 1)).trans (by omega)
  · exact totalDegree_finsetSum_le fun s _ ↦ (hterm m s hp).1
  · rw [map_sum]
    exact Finset.sum_eq_zero fun s _ ↦ (hterm m s hp).2

/-- The difference `f(X + h) - f(X)` of a polynomial of degree at most `m + 1` has degree at
most `m`. -/
theorem totalDegree_taylor_sub_le {m : ℕ} {p : MvPolynomial σ R} (hp : p.totalDegree ≤ m + 1)
    (h : σ → R) : (taylor h p - p).totalDegree ≤ m := by
  obtain ⟨r, hr, hr'⟩ := exists_taylor_eq h p
  rw [hr, add_assoc, add_sub_cancel_left]
  exact (totalDegree_add _ _).trans (max_le (hr' m hp).1 (hr' m hp).2.1)

variable [Fintype σ]

/-- The component of degree `m` of the difference `f(X + h) - f(X)` of a polynomial of degree at
most `m + 1` is the derivative in the direction `h` of the component of degree `m + 1` of `f`. -/
theorem homogeneousComponent_taylor_sub {m : ℕ} {p : MvPolynomial σ R}
    (hp : p.totalDegree ≤ m + 1) (h : σ → R) :
    homogeneousComponent m (taylor h p - p) =
      ∑ l, h l • pderiv l (homogeneousComponent (m + 1) p) := by
  obtain ⟨r, hr, hr'⟩ := exists_taylor_eq h p
  rw [hr, add_assoc, add_sub_cancel_left, map_add, (hr' m hp).2.2, add_zero, taylorForm_one]
  simp only [eval₂_sum, eval₂_mul, eval₂_C, eval₂_X, RingHom.id_apply, map_sum, smul_eq_C_mul,
    mul_comm _ (C (h _)), homogeneousComponent_C_mul, homogeneousComponent_pderiv]

/-- Each forward difference lowers the degree by one and replaces the top component by its
directional derivative. -/
private theorem foldr_taylor_sub_aux (ys : List (σ → R)) {m : ℕ} {p : MvPolynomial σ R}
    (hp : p.totalDegree ≤ m + ys.length) :
    (ys.foldr (fun h q ↦ taylor h q - q) p).totalDegree ≤ m ∧
      homogeneousComponent m (ys.foldr (fun h q ↦ taylor h q - q) p) =
        ys.foldr (fun v q ↦ ∑ l, v l • pderiv l q) (homogeneousComponent (m + ys.length) p) := by
  induction ys generalizing m with
  | nil => exact ⟨hp, rfl⟩
  | cons h ys ih =>
    have hp' : p.totalDegree ≤ m + 1 + ys.length := by rw [List.length_cons] at hp; omega
    obtain ⟨ih₁, ih₂⟩ := ih hp'
    refine ⟨totalDegree_taylor_sub_le ih₁ h, ?_⟩
    rw [List.foldr_cons, homogeneousComponent_taylor_sub ih₁, ih₂, List.foldr_cons,
      List.length_cons, Nat.add_right_comm, Nat.add_assoc]

/-- The `m`-fold forward difference of the polynomial function of `f`, of total degree at most
`m + 1`, along increments `y 0, …, y (m - 1)` is affine in the base point `a`: it is its value at
`0` plus `∑ⱼ aⱼ Ψ_j(y 0, …, y (m - 1))`, where `Ψ_j` are the polar forms of `f`. -/
theorem foldr_fwdDiff_eval_eq {m : ℕ} {f : MvPolynomial σ R} (hf : f.totalDegree ≤ m + 1)
    (y : Fin m → σ → R) (a : σ → R) :
    (List.ofFn y).foldr fwdDiff (fun a ↦ eval a f) a =
      (List.ofFn y).foldr fwdDiff (fun a ↦ eval a f) 0 +
        ∑ j, a j * eval (fun p ↦ y p.1 p.2) (polarForm f m j) := by
  classical
  obtain ⟨hQ₁, hQ₂⟩ := foldr_taylor_sub_aux (List.ofFn y) (m := 1) (p := f)
    (by rw [List.length_ofFn]; omega)
  rw [← eval_foldr_taylor_sub, ← eval_foldr_taylor_sub]
  set Q := (List.ofFn y).foldr (fun h q ↦ taylor h q - q) f
  -- `Q` has degree at most one; its linear coefficients are the polar forms.
  have hcoeff (j : σ) :
      Q.coeff (Finsupp.single j 1) = eval (fun p ↦ y p.1 p.2) (polarForm f m j) := by
    have h₁ : Q.coeff (Finsupp.single j 1) =
        constantCoeff (pderiv j (homogeneousComponent 1 Q)) := by
      rw [constantCoeff_eq, coeff_pderiv, coeff_homogeneousComponent]
      simp
    rw [h₁, hQ₂, pderiv_foldr_sum_smul_pderiv, List.length_ofFn, Nat.add_comm,
      ← homogeneousComponent_pderiv, eval_polarForm]
    conv_rhs => rw [constantCoeff_foldr_sum_smul_pderiv, List.length_ofFn]
  have hQ : Q = C (Q.coeff 0) + homogeneousComponent 1 Q := by
    rw [← homogeneousComponent_zero]
    simpa [Finset.sum_range_succ] using (sum_homogeneousComponent_of_totalDegree_le hQ₁).symm
  rw [hQ, homogeneousComponent_one_eq_sum]
  simp only [map_add, eval_C, map_sum, smul_eval, eval_X, Pi.zero_apply, mul_zero,
    Finset.sum_const_zero, add_zero, hcoeff]
  exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ mul_comm _ _)

/-- The `m`-fold forward difference of the polynomial function of `f`, of total degree at most
`m + 1`, along increments `y 0, …, y (m - 1)` is independent of the base point exactly when the
increments are a common zero of the polar forms of `f`. -/
theorem forall_foldr_fwdDiff_eval_eq_iff {m : ℕ} {f : MvPolynomial σ R}
    (hf : f.totalDegree ≤ m + 1) (y : Fin m → σ → R) :
    (∀ a, (List.ofFn y).foldr fwdDiff (fun a ↦ eval a f) a =
        (List.ofFn y).foldr fwdDiff (fun a ↦ eval a f) 0) ↔
      ∀ j, eval (fun p ↦ y p.1 p.2) (polarForm f m j) = 0 := by
  classical
  refine ⟨fun h j ↦ ?_, fun h a ↦ by simp [foldr_fwdDiff_eval_eq hf y a, h]⟩
  have h' := foldr_fwdDiff_eval_eq hf y (Pi.single j 1)
  rw [h, left_eq_add] at h'
  simpa [Pi.single_apply] using h'

end Ring

end MvPolynomial
