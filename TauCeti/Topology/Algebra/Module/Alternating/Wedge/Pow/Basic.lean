/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.Normed.Operator.Mul
public import TauCeti.Topology.Algebra.Module.Alternating.Wedge.Assoc
import TauCeti.Data.Fin.Tuple.Basic
import TauCeti.Logic.Equiv.Fin.Basic

/-!
# Wedge powers of real alternating forms

For a real continuous alternating form `φ` of degree `k`, the wedge power
`ContinuousAlternatingMap.wedgePow φ m` is the form `φ ∧ ⋯ ∧ φ` of degree `k * m`, with `m`
factors, for the real wedge `ContinuousAlternatingMap.pairedWedge` along multiplication. The empty
power is the constant `0`-form `1`.

For a two-form `ω`, inserting a vector into a wedge power obeys the power rule

`ι_v (ω ^ (m + 1)) = (m + 1) • (ι_v ω ∧ ω ^ m)`

(`ContinuousAlternatingMap.wedgePow_succ_apply_vecCons`), which follows from the antiderivation
rule of the interior product together with associativity and graded commutativity of the wedge. It
computes the top power of `ω` on a standard family: if vectors `qᵢ, pᵢ` satisfy
`ω(qᵢ, qⱼ) = 0` and `ω(qᵢ, pⱼ) = δᵢⱼ`, then `ω ^ m` takes the value `m!` on
`(q₀, p₀, q₁, p₁, …)` (`ContinuousAlternatingMap.wedgePow_apply_finProdFinEquiv`). Applied to a
Darboux basis this is the classical normalization of the symplectic volume form `ωⁿ / n!`. More
generally, if `ω(qᵢ, qⱼ) = 0` and `ω(qᵢ, pⱼ) = cᵢ δᵢⱼ`, the value is `m! ∏ᵢ cᵢ`
(`ContinuousAlternatingMap.wedgePow_apply_finProdFinEquiv_eq_mul_prod`). Both are the case of no
further vectors of the splitting rule: if the `m` pairs are followed by `2 n` further vectors
`w` with `ω(qᵢ, wₖ) = 0`, then
`ω ^ (n + m) (q₀, p₀, …, q_{m-1}, p_{m-1}, w) = ((n + m)! / n!) (∏ᵢ cᵢ) ω ^ n (w)`
(`ContinuousAlternatingMap.wedgePow_add_apply_finProdFinEquiv_eq_mul_prod`). For standard pairs
(`ContinuousAlternatingMap.wedgePow_add_apply_finProdFinEquiv`), dividing by `(n + m)!`, the
symplectic volume form `ω ^ (n + m) / (n + m)!` takes the value `ω ^ n (w) / n!`
(`ContinuousAlternatingMap.inv_factorial_mul_wedgePow_add_apply_finProdFinEquiv`).

The same identity is also stated for `m` pairs followed by an arbitrary block of vectors
`k₁, …, k_{2r}` with `ω(qᵢ, kₗ) = 0`, glued by `Fin.append` rather than read as further pairs,

`ω ^ (r + m) (q₀, p₀, …, k₁, …, k_{2r}) = ((r + m)! / r!) (∏ᵢ cᵢ) ω ^ r (k₁, …, k_{2r})`

(`ContinuousAlternatingMap.wedgePow_add_apply_append_eq_mul_prod`), proved by induction on `m`,
splitting off the first pair (`TauCeti.comp_finProdFinEquiv_symm_succ`) with
`ContinuousAlternatingMap.wedgePow_succ_apply_vecCons_vecCons`. For standard pairs, `cᵢ = 1`, the
factor is `(r + m)! / r!` (`ContinuousAlternatingMap.wedgePow_add_apply_append`), so the
normalized powers `ω ^ (r + m) / (r + m)!` and `ω ^ r / r!` agree
(`ContinuousAlternatingMap.inv_factorial_mul_wedgePow_add_apply_append`). Nothing is assumed about
the pairings `ω(pᵢ, pⱼ)` and `ω(pᵢ, kₗ)`. This is the pointwise content of the symplectic volume
in coordinates adapted to a Hamiltonian torus action: the orbit directions `qᵢ` are isotropic, pair
with the directions `pᵢ` of a section of the moment map by `δᵢⱼ`, and vanish against the
directions `kₗ` along a level, so the symplectic volume factors as the volume of the angle–action
pairs times the reduced volume of the `kₗ`.

## Main definitions

* `ContinuousAlternatingMap.wedgePow φ m`: the `m`-th wedge power of a real alternating form.

## Main results

Below, `m` pairs `(qᵢ, pᵢ)` are *diagonal* with entries `cᵢ` if `ω(qᵢ, qⱼ) = 0` and
`ω(qᵢ, pⱼ) = cᵢ δᵢⱼ` for all `i` and `j`, and *standard* if moreover `cᵢ = 1`.

* `ContinuousAlternatingMap.wedgePow_one_apply`: the first power of a form is the form itself.
* `ContinuousAlternatingMap.wedgePow_compContinuousLinearMap`: wedge powers commute with
  pullback along continuous linear maps.
* `ContinuousAlternatingMap.wedgePow_smul`: `(c φ) ^ m = c ^ m φ ^ m`.
* `ContinuousAlternatingMap.wedgePow_succ_apply_vecCons`: the power rule for inserting a vector
  into a wedge power of a two-form.
* `ContinuousAlternatingMap.wedgePow_succ_apply_vecCons_vecCons`: splitting off a pair `(x, y)`
  with `ω(x, ·)` vanishing on the remaining vectors.
* `ContinuousAlternatingMap.pairedWedge_curryLeftTopological_wedgePow_succ_apply`: inserting a
  vector `q` into `φ ^ (k + 1)` and wedging with `ψ` gives `(k + 1) φ(q, p) (φ ^ k ∧ ψ)(R)` on
  `(p, R)` when `φ(q, ·)` kills `R`.
* `ContinuousAlternatingMap.curryLeftTopological_wedgePow_succ_eq_zero`: a vector in the kernel
  of a two-form lies in the kernel of each of its positive powers.
* `ContinuousAlternatingMap.pairedWedge_wedgePow_apply_vecCons_of_forall`: for a vector `v` in
  the kernel of a two-form `ω` and a covector `a`, `ι_v (a ∧ ωᵐ) = a(v) ωᵐ`.
* `ContinuousAlternatingMap.wedgePow_succ_pairedWedge_apply_vecCons`: for a form `κ` killed by
  `X`, `ι_X (ω ^ (m + 1) ∧ κ) = (m + 1) ι_X ω ∧ (ω ^ m ∧ κ)`.
* `ContinuousAlternatingMap.pairedWedge_wedgePow_pairedWedge_left_comm`: a two-form `β` commutes
  past a wedge power, `β ∧ (ω ^ m ∧ κ) = ω ^ m ∧ (β ∧ κ)`.
* `ContinuousAlternatingMap.wedgePow_add_apply_finProdFinEquiv_eq_mul_prod`: the value of
  `ω ^ (n + m)` on `m` diagonal pairs followed by `n` further pairs of vectors `w` with
  `ω(qᵢ, w) = 0`.
* `ContinuousAlternatingMap.wedgePow_add_apply_finProdFinEquiv`: the value of `ω ^ (n + m)` on
  `m` standard pairs followed by `n` further pairs of vectors `w` with `ω(qᵢ, w) = 0`.
* `ContinuousAlternatingMap.inv_factorial_mul_wedgePow_add_apply_finProdFinEquiv`: the same for the
  normalized powers `ω ^ k / k!`.
* `ContinuousAlternatingMap.wedgePow_add_apply_append_eq_mul_prod`: the `(r + m)`-th power of a
  two-form on `m` diagonal pairs with entries `cᵢ` followed by `2r` vectors `kₗ` with
  `ω(qᵢ, kₗ) = 0` takes the value `((r + m)! / r!) (∏ᵢ cᵢ) ω ^ r (k)`.
* `ContinuousAlternatingMap.wedgePow_add_apply_append`: the value of `ω ^ (r + m)` on `m`
  standard pairs followed by `2r` vectors `kₗ` with `ω(qᵢ, kₗ) = 0`.
* `ContinuousAlternatingMap.inv_factorial_mul_wedgePow_add_apply_append`: the same for the
  normalized powers.
* `ContinuousAlternatingMap.wedgePow_apply_finProdFinEquiv_eq_mul_prod`: the `m`-th power of a
  two-form takes the value `m! ∏ᵢ cᵢ` on a family of `m` diagonal pairs with entries `cᵢ`.
* `ContinuousAlternatingMap.wedgePow_apply_finProdFinEquiv`: the `m`-th power of a two-form takes
  the value `m!` on a family of `m` standard pairs.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Chapter 14 (the wedge product and Lemma 14.13 on interior products).
* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford University
  Press, 2017, Chapter 3 (the volume form `ωⁿ / n!`).
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 30 (the symplectic volume near a regular level of a torus moment map).
-/

public section

noncomputable section

open TauCeti

namespace ContinuousAlternatingMap

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-! ### Wedge powers -/

/-- The `m`-th wedge power `φ ∧ ⋯ ∧ φ` of a real alternating form `φ` of degree `k`, a form of
degree `k * m`. The empty power is the constant `0`-form `1`, and `φ ^ (m + 1) = φ ^ m ∧ φ`. -/
def wedgePow {k : ℕ} (φ : E [⋀^Fin k]→L[ℝ] ℝ) : (m : ℕ) → E [⋀^Fin (k * m)]→L[ℝ] ℝ
  | 0 => constOfIsEmpty ℝ E (Fin 0) 1
  | m + 1 => pairedWedge (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂
      (wedgePow φ m) φ

variable {k : ℕ}

/-- The empty wedge power is the constant `0`-form `1`. -/
@[simp]
theorem wedgePow_zero_apply (φ : E [⋀^Fin k]→L[ℝ] ℝ) (v : Fin 0 → E) :
    DFunLike.coe (F := E [⋀^Fin 0]→L[ℝ] ℝ) (wedgePow φ 0) v = 1 := (rfl)

/-- The successor wedge power is the previous power wedged with the form. -/
theorem wedgePow_succ (φ : E [⋀^Fin k]→L[ℝ] ℝ) (m : ℕ) :
    wedgePow φ (m + 1) = pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
      (ContinuousLinearMap.mul ℝ ℝ).continuous₂ (wedgePow φ m) φ := (rfl)

/-- The first wedge power of a form `φ` of degree `k` evaluates as `φ` itself, once the input
family is reindexed along `k * 1 = k`. -/
@[simp]
theorem wedgePow_one_apply (φ : E [⋀^Fin k]→L[ℝ] ℝ) (v : Fin (k * 1) → E) :
    wedgePow φ 1 v = φ (v ∘ Fin.cast (Nat.mul_one k).symm) := by
  rw [wedgePow_succ, pairedWedge_apply_zero_left, wedgePow_zero_apply,
    ContinuousLinearMap.mul_apply', one_mul]

/-- Wedge powers commute with pullback along continuous linear maps. -/
@[simp]
theorem wedgePow_compContinuousLinearMap {E' : Type*} [AddCommGroup E'] [Module ℝ E']
    [TopologicalSpace E'] (φ : E [⋀^Fin k]→L[ℝ] ℝ) (f : E' →L[ℝ] E) (m : ℕ) :
    (wedgePow φ m).compContinuousLinearMap f = wedgePow (φ.compContinuousLinearMap f) m := by
  induction m with
  | zero => ext v; rfl
  | succ m ih => rw [wedgePow_succ, wedgePow_succ, pairedWedge_compContinuousLinearMap, ih]

/-- Scalars come out of a wedge power raised to the number of factors: `(c φ) ^ m = c ^ m φ ^ m`. -/
@[simp]
theorem wedgePow_smul (c : ℝ) (φ : E [⋀^Fin k]→L[ℝ] ℝ) (m : ℕ) :
    wedgePow (c • φ) m = (c ^ m) • wedgePow φ m := by
  induction m with
  | zero => rw [pow_zero, one_smul]; rfl
  | succ m ih =>
    rw [wedgePow_succ, wedgePow_succ, ih, pairedWedge_smul_left, pairedWedge_smul_right, smul_smul,
      pow_succ]

/-! ### The power rule for two-forms -/

/-- **The power rule for interior products.** Inserting a vector `v` into the `(m + 1)`-th wedge
power of a two-form `ω` gives `(m + 1) • (ι_v ω ∧ ω ^ m)`:
`ω ^ (m + 1) (v, w) = (m + 1) * (ι_v ω ∧ ω ^ m) (w)`. -/
theorem wedgePow_succ_apply_vecCons (ω : E [⋀^Fin 2]→L[ℝ] ℝ) (m : ℕ) (v : E)
    (w : Fin (2 * m + 1) → E) :
    wedgePow ω (m + 1) (Matrix.vecCons v w) =
      (m + 1) * pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousLinearMap.mul ℝ ℝ).continuous₂ (curryLeftTopological (n := 1) ω v)
        (wedgePow ω m) (w ∘ Fin.cast (Nat.add_comm 1 (2 * m))) := by
  induction m with
  | zero =>
    rw [wedgePow_succ, pairedWedge_apply_zero_left, pairedWedge_apply_zero_right]
    simp only [ContinuousLinearMap.mul_apply', curryLeftTopological_apply_apply,
      wedgePow_zero_apply, Nat.cast_zero, zero_add, one_mul, mul_one]
    -- The two tuples differ only by value-preserving `Fin.cast`s.
    congr 1
  | succ m ih =>
    rw [wedgePow_succ, ← curryLeftTopological_apply_apply (n := 2 * m + 1 + 1 + 1),
      curryLeftTopological_pairedWedge (k := 2 * m + 1) (l := 1),
      pairedWedge_apply_of_left_eq_smul_cast _ _ (Nat.add_comm 1 (2 * m)) ((m : ℝ) + 1)
        (fun w ↦ by rw [curryLeftTopological_apply_apply, ih, smul_eq_mul]),
      pairedWedge_mul_assoc,
      pairedWedge_comm _ (fun a b ↦ mul_comm a b) (wedgePow ω (m + 1))]
    have h₁ : (-1 : ℝ) ^ (2 * m + 1 + 1) = 1 := Even.neg_one_pow ⟨m + 1, by ring⟩
    have h₂ : (-1 : ℝ) ^ (2 * (m + 1) * 1) = 1 := Even.neg_one_pow ⟨m + 1, by ring⟩
    simp only [h₁, h₂, ← wedgePow_succ, Function.comp_def, Fin.cast_cast, one_smul]
    -- The remaining summands agree up to the definitional equality `2 * m + 2 = 2 * (m + 1)` of
    -- the degree of `ω ^ (m + 1)`, which `ring` does not see through.
    have key (a b : ℝ) (hab : a = b) : ((m : ℝ) + 1) * a + b = ((m + 1 : ℕ) + 1 : ℝ) * b := by
      subst hab
      push_cast
      ring
    exact key _ _ rfl

/-- **Splitting off a pair.** If `ω(x, qᵢ) = 0` for every `i`, then the `(m + 1)`-th wedge power
of a two-form `ω` takes the value `(m + 1) ω(x, y) ω ^ m (q)` on `(x, y, q₀, q₁, …)`. -/
theorem wedgePow_succ_apply_vecCons_vecCons (ω : E [⋀^Fin 2]→L[ℝ] ℝ) (m : ℕ) {x : E} (y : E)
    {q : Fin (2 * m) → E} (hq : ∀ i, ω ![x, q i] = 0) :
    wedgePow ω (m + 1) (Matrix.vecCons x (Matrix.vecCons y q)) =
      (m + 1) * (ω ![x, y] * wedgePow ω m q) := by
  rw [wedgePow_succ_apply_vecCons, pairedWedge_apply_vecCons_of_forall _ _ _ _ _ _ fun i ↦ by
      rw [curryLeftTopological_apply_apply, hq], curryLeftTopological_apply_apply,
    ContinuousLinearMap.mul_apply']

/-- **Inserting a vector into a power and wedging.** For a two-form `φ`, a form `ψ` of degree `d`
and vectors `q`, `p`, `R` such that `φ(q, Rᵢ) = 0` for every `i`, the interior product of `q` with
`φ ^ (k + 1)`, wedged with `ψ`, takes the value `(k + 1) φ(q, p) (φ ^ k ∧ ψ)(R)` on `(p, R)`.
The tuple `R` may be indexed by any `Fin n` with `n = 2 k + d`. -/
theorem pairedWedge_curryLeftTopological_wedgePow_succ_apply (φ : E [⋀^Fin 2]→L[ℝ] ℝ) (k : ℕ)
    {d n : ℕ} (ψ : E [⋀^Fin d]→L[ℝ] ℝ) (q p : E) (R : Fin n → E) (h : 2 * k + 1 + d = n + 1)
    (hqR : ∀ i, φ ![q, R i] = 0) :
    pairedWedge (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂
        (curryLeftTopological (n := 2 * k + 1) (wedgePow φ (k + 1)) q) ψ
        (Matrix.vecCons p R ∘ Fin.cast h) =
      (k + 1) * (φ ![q, p] * pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousLinearMap.mul ℝ ℝ).continuous₂ (wedgePow φ k) ψ (R ∘ Fin.cast (by omega))) := by
  obtain rfl : n = 2 * k + d := by omega
  rw [pairedWedge_apply_of_left_eq_smul_cast _ _ (Nat.add_comm 1 (2 * k)) ((k : ℝ) + 1)
    (fun w ↦ by rw [curryLeftTopological_apply_apply, wedgePow_succ_apply_vecCons, smul_eq_mul]),
    smul_eq_mul, pairedWedge_mul_assoc, Fin.cast_refl, Function.comp_id]
  congr 1
  rw [Fin.comp_cast_comp_cast, Fin.comp_cast_comp_cast,
    pairedWedge_apply_vecCons_of_forall _ _ _ _ _ _ fun i ↦ by
      rw [curryLeftTopological_apply_apply]
      simpa using hqR i,
    curryLeftTopological_apply_apply, ContinuousLinearMap.mul_apply']

/-- If `ω(v, w) = 0` for every `w`, then the interior product of `v` with every positive power of
`ω` vanishes. -/
theorem curryLeftTopological_wedgePow_succ_eq_zero (ω : E [⋀^Fin 2]→L[ℝ] ℝ) (m : ℕ) {v : E}
    (hv : ∀ w, ω ![v, w] = 0) :
    curryLeftTopological (n := 2 * m + 1) (ω.wedgePow (m + 1)) v = 0 := by
  have h₀ : curryLeftTopological (n := 1) ω v = 0 := by
    ext u
    rw [curryLeftTopological_apply_apply, FunLike.coe_zero, Pi.zero_apply, ← hv (u 0)]
    congr 1
    ext i
    fin_cases i <;> rfl
  ext w
  rw [curryLeftTopological_apply_apply, FunLike.coe_zero, Pi.zero_apply]
  refine (wedgePow_succ_apply_vecCons ω m v w).trans ?_
  rw [h₀, pairedWedge_zero_left, FunLike.coe_zero, Pi.zero_apply, mul_zero]

/-- **Inserting a kernel vector into `a ∧ ωᵐ`.** If `ω(v, w) = 0` for every `w`, then for every
covector `a` the interior product of `v` with `a ∧ ωᵐ` is `a(v) ωᵐ`:
`(a ∧ ωᵐ)(v, w) = a(v) ωᵐ(w)`. For a contact form `α` and its Reeb field `v`, this says that
`ι_v (α ∧ (dα)ᵐ) = (dα)ᵐ`. -/
theorem pairedWedge_wedgePow_apply_vecCons_of_forall (a : E [⋀^Fin 1]→L[ℝ] ℝ)
    (ω : E [⋀^Fin 2]→L[ℝ] ℝ) (m : ℕ) {v : E} (hv : ∀ w, ω ![v, w] = 0) (w : Fin (2 * m) → E) :
    pairedWedge (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂ a
        (ω.wedgePow m) (Matrix.vecCons v w ∘ Fin.cast (Nat.add_comm 1 (2 * m))) =
      a ![v] * ω.wedgePow m w := by
  cases m with
  | zero =>
    rw [pairedWedge_apply_zero_right, wedgePow_zero_apply, ContinuousLinearMap.mul_apply',
      mul_one, wedgePow_zero_apply, mul_one]
    congr 1
    ext i
    fin_cases i
    rfl
  | succ m =>
    -- The antiderivation rule: `ι_v (a ∧ ψ) = a(v) ψ - a ∧ ι_v ψ` with `ψ = ωᵐ⁺¹`, whose
    -- interior product with `v` vanishes.
    have h := curryLeftTopological_pairedWedge (k := 0) (l := 2 * m + 1)
      (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂ a
      (ω.wedgePow (m + 1)) v (w ∘ Fin.cast (show 0 + 1 + (2 * m + 1) = 2 * (m + 1) by omega))
    rw [curryLeftTopological_apply_apply, curryLeftTopological_wedgePow_succ_eq_zero ω m hv,
      pairedWedge_zero_right, FunLike.coe_zero, Pi.zero_apply, smul_zero, add_zero,
      pairedWedge_apply_zero_left, ContinuousLinearMap.mul_apply',
      curryLeftTopological_apply_apply] at h
    -- The remaining tuples agree up to value-preserving `Fin.cast`s.
    have hw : Matrix.vecCons v w ∘ Fin.cast (Nat.add_comm 1 (2 * (m + 1))) =
        Matrix.vecCons v (w ∘ Fin.cast (show 0 + 1 + (2 * m + 1) = 2 * (m + 1) by omega)) := by
      funext i
      exact Fin.cases rfl (fun j ↦ rfl) i
    have h₀ : (Matrix.vecCons v 0 : Fin (0 + 1) → E) = ![v] := by
      funext i
      exact Fin.cases rfl (fun j ↦ j.elim0) i
    rw [hw, h, h₀]
    -- `((w ∘ Fin.cast _) ∘ Fin.cast _) ∘ Fin.cast _` is `w` up to value-preserving casts.
    rfl

/-! ### Contraction of `ω ^ (m + 1) ∧ κ` -/

section Contraction

variable {m q : ℕ}

local notation:70 φ " ⋏ " ψ:71 =>
  pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
    (ContinuousLinearMap.continuous₂ (ContinuousLinearMap.mul ℝ ℝ)) φ ψ

/-- **Contracting `ω ^ (m + 1) ∧ κ` with a vector killed by `κ`.** If `κ` vanishes as soon as one
of its arguments is `X`, then `ι_X (ω ^ (m + 1) ∧ κ) = (m + 1) ι_X ω ∧ (ω ^ m ∧ κ)`. -/
theorem wedgePow_succ_pairedWedge_apply_vecCons (ω : E [⋀^Fin 2]→L[ℝ] ℝ)
    (κ : E [⋀^Fin q]→L[ℝ] ℝ) {X : E} (hκ : ∀ v i, v i = X → κ v = 0)
    (w : Fin (2 * m + 1 + q) → E) :
    (ω.wedgePow (m + 1) ⋏ κ) (Matrix.vecCons X w ∘ Fin.cast (by omega)) =
      (m + 1) * (curryLeftTopological (n := 1) ω X ⋏ (ω.wedgePow m ⋏ κ))
        (w ∘ Fin.cast (by omega)) := by
  have h : (ω.wedgePow (m + 1) ⋏ κ) (Matrix.vecCons X w ∘ Fin.cast (by omega)) =
      (curryLeftTopological (n := 2 * m + 1) (ω.wedgePow (m + 1)) X ⋏ κ) w := by
    cases q with
    | zero =>
      rw [pairedWedge_apply_zero_right, pairedWedge_apply_zero_right,
        curryLeftTopological_apply_apply]
      -- Both sides evaluate at `vecCons X w` up to value-preserving casts.
      rfl
    | succ q =>
      have hz : curryLeftTopological κ X = 0 := by
        ext u
        rw [curryLeftTopological_apply_apply]
        exact hκ (Matrix.vecCons X u) 0 rfl
      have := curryLeftTopological_pairedWedge (k := 2 * m + 1) (l := q)
        (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂
        (ω.wedgePow (m + 1)) κ X (w ∘ Fin.cast (by omega))
      rw [hz, pairedWedge_zero_right, FunLike.coe_zero, Pi.zero_apply, smul_zero, add_zero,
        curryLeftTopological_apply_apply] at this
      refine Eq.trans ?_ (this.trans ?_)
      · congr 1
        funext i
        exact Fin.cases rfl (fun j ↦ rfl) i
      · -- `(w ∘ Fin.cast _) ∘ Fin.cast _` is `w`, since casts preserve values.
        rfl
  rw [h, pairedWedge_apply_of_left_eq_smul_cast _ _ (Nat.add_comm 1 (2 * m)) ((m : ℝ) + 1)
    (fun w ↦ by rw [curryLeftTopological_apply_apply, wedgePow_succ_apply_vecCons, smul_eq_mul]),
    smul_eq_mul, pairedWedge_mul_assoc]
  -- Both sides evaluate at `w` up to a composite of value-preserving casts.
  rfl

/-- **Moving a two-form past a wedge power.** Two-forms commute with every form, so
`β ∧ (ω ^ m ∧ κ) = ω ^ m ∧ (β ∧ κ)`, up to the canonical identification of the degrees. -/
theorem pairedWedge_wedgePow_pairedWedge_left_comm (β ω : E [⋀^Fin 2]→L[ℝ] ℝ)
    (κ : E [⋀^Fin q]→L[ℝ] ℝ) (w : Fin (2 + (2 * m + q)) → E) :
    (β ⋏ (ω.wedgePow m ⋏ κ)) w =
      (ω.wedgePow m ⋏ (β ⋏ κ)) (w ∘ Fin.cast (by omega)) := by
  have h₁ := pairedWedge_mul_assoc β (ω.wedgePow m) κ (w ∘ Fin.cast (Nat.add_assoc ..))
  have h₂ := pairedWedge_mul_assoc (ω.wedgePow m) β κ (w ∘ Fin.cast (by omega))
  have hcomm : ∀ v, (β ⋏ ω.wedgePow m) v =
      (1 : ℝ) • (ω.wedgePow m ⋏ β) (v ∘ Fin.cast (Nat.add_comm (2 * m) 2)) := fun v ↦ by
    rw [one_smul]
    exact pairedWedge_comm_of_even _ (fun a b ↦ mul_comm a b) ⟨2 * m, by ring⟩ β (ω.wedgePow m) v
  rw [pairedWedge_apply_of_left_eq_smul_cast _ _ _ 1 hcomm, one_smul] at h₁
  exact h₁.symm.trans h₂

end Contraction

/-! ### The value on standard pairs -/

/-- **The first one-form kills the later pairs.** If the vectors `qᵢ = b (i, 0)` and
`pᵢ = b (i, 1)` satisfy `φ(qᵢ, qⱼ) = 0` and `φ(qᵢ, pⱼ) = cᵢ δᵢⱼ`, then `φ(q₀, ·)` vanishes on the
pairs with index `i ≥ 1`. -/
theorem apply_zero_comp_succ_eq_zero (φ : E [⋀^Fin 2]→L[ℝ] ℝ) {m : ℕ}
    (b : Fin (m + 1) × Fin 2 → E) (c : Fin (m + 1) → ℝ) (h₀₀ : ∀ i j, φ ![b (i, 0), b (j, 0)] = 0)
    (h₀₁ : ∀ i j, φ ![b (i, 0), b (j, 1)] = if i = j then c i else 0) (ij : Fin m × Fin 2) :
    φ ![b (0, 0), (b ∘ Prod.map Fin.succ id) ij] = 0 := by
  obtain ⟨j, k⟩ := ij
  fin_cases k
  · exact h₀₀ 0 j.succ
  · simpa [(Fin.succ_ne_zero j).symm] using h₀₁ 0 j.succ

/-- **Splitting diagonal pairs off a wedge power.** Let `b` be a family of `n + m` pairs of vectors
`qᵢ = b (i, 0)`, `pᵢ = b (i, 1)` whose first `m` pairs are diagonal against all pairs:
`ω(qᵢ, qⱼ) = 0` and `ω(qᵢ, pⱼ) = cᵢ δᵢⱼ` for `i < m`. Then the `(n + m)`-th power of `ω` takes on
`(q₀, p₀, q₁, p₁, …)` the value `((n + m)! / n!) ∏ᵢ cᵢ` times the value of `ω ^ n` on the last `n`
pairs. The case `n = 0` is `ContinuousAlternatingMap.wedgePow_apply_finProdFinEquiv_eq_mul_prod`. -/
theorem wedgePow_add_apply_finProdFinEquiv_eq_mul_prod (ω : E [⋀^Fin 2]→L[ℝ] ℝ) {n m : ℕ}
    (b : Fin (n + m) × Fin 2 → E) (c : Fin m → ℝ)
    (h₀₀ : ∀ i j : Fin (n + m), (i : ℕ) < m → ω ![b (i, 0), b (j, 0)] = 0)
    (h₀₁ : ∀ i j : Fin (n + m), (hi : (i : ℕ) < m) →
      ω ![b (i, 0), b (j, 1)] = if i = j then c ⟨i, hi⟩ else 0) :
    wedgePow ω (n + m) (fun r ↦ b (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 (n + m)) r))) =
      (n + m).descFactorial m * (∏ i, c i) * wedgePow ω n (fun r ↦ b (Prod.map
        (fun j : Fin n ↦ (⟨m + j, by omega⟩ : Fin (n + m))) id
        (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 n) r)))) := by
  induction m with
  | zero =>
    -- With no diagonal pairs the two families agree: `⟨0 + j, _⟩ = j`.
    simp only [Nat.descFactorial_zero, Nat.cast_one, Finset.univ_eq_empty, Finset.prod_empty,
      one_mul]
    congr 1
    funext r
    congr 1
    exact Prod.ext (Fin.ext (by simp)) rfl
  | succ m ih =>
    -- Split off the first pair `(q₀, p₀)`: `ω(q₀, ·)` kills every other vector.
    have hq (ij : Fin (n + m) × Fin 2) :
        ω ![b (0, 0), (b ∘ Prod.map Fin.succ id) ij] = 0 := by
      obtain ⟨j, k⟩ := ij
      fin_cases k
      · exact h₀₀ 0 j.succ (by simp)
      · simpa [(Fin.succ_ne_zero j).symm] using h₀₁ 0 j.succ (by simp)
    -- `n + (m + 1)` is definitionally `n + m + 1`, the index of the pair-splitting lemma.
    have hsplit := comp_finProdFinEquiv_symm_succ (m := n + m) b
    refine (congrArg (wedgePow ω (n + m + 1)) hsplit).trans ?_
    rw [wedgePow_succ_apply_vecCons_vecCons ω (n + m) _ fun r ↦ hq _,
      ih (b ∘ Prod.map Fin.succ id) (c ∘ Fin.succ)
        (fun i j hi ↦ h₀₀ i.succ j.succ (by simpa using hi))
        (fun i j hi ↦ by simpa using h₀₁ i.succ j.succ (by simpa using hi)),
      show ω ![b (0, 0), b (0, 1)] = c 0 by simpa using h₀₁ 0 0 (by simp)]
    have htail : (fun r : Fin (2 * n) ↦ (b ∘ Prod.map Fin.succ id) (Prod.map
        (fun j : Fin n ↦ (⟨m + j, by omega⟩ : Fin (n + m))) id
        (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 n) r)))) =
        fun r ↦ b (Prod.map (fun j : Fin n ↦ (⟨m + 1 + j, by omega⟩ : Fin (n + (m + 1)))) id
          (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 n) r))) := by
      funext r
      exact congrArg b (Prod.ext (Fin.ext (by simp; omega)) rfl)
    have hd : ((n + (m + 1)).descFactorial (m + 1) : ℝ) =
        ((n + m : ℕ) + 1) * (n + m).descFactorial m := by
      exact_mod_cast Nat.succ_descFactorial_succ (n + m) m
    rw [htail, hd, Fin.prod_univ_succ]
    simp only [Function.comp_apply]
    ring

/-- **Splitting standard pairs off a wedge power.** Let `b` be a family of `n + m` pairs of vectors
`qᵢ = b (i, 0)`, `pᵢ = b (i, 1)` whose first `m` pairs are standard against all pairs:
`ω(qᵢ, qⱼ) = 0` and `ω(qᵢ, pⱼ) = δᵢⱼ` for `i < m`. Then the `(n + m)`-th power of `ω` takes on
`(q₀, p₀, q₁, p₁, …)` the value `(n + m)! / n!` times the value of `ω ^ n` on the last `n` pairs. -/
theorem wedgePow_add_apply_finProdFinEquiv (ω : E [⋀^Fin 2]→L[ℝ] ℝ) {n m : ℕ}
    (b : Fin (n + m) × Fin 2 → E)
    (h₀₀ : ∀ i j : Fin (n + m), (i : ℕ) < m → ω ![b (i, 0), b (j, 0)] = 0)
    (h₀₁ : ∀ i j : Fin (n + m), (i : ℕ) < m →
      ω ![b (i, 0), b (j, 1)] = if i = j then 1 else 0) :
    wedgePow ω (n + m) (fun r ↦ b (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 (n + m)) r))) =
      (n + m).descFactorial m * wedgePow ω n (fun r ↦ b (Prod.map
        (fun j : Fin n ↦ (⟨m + j, by omega⟩ : Fin (n + m))) id
        (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 n) r)))) := by
  simpa using wedgePow_add_apply_finProdFinEquiv_eq_mul_prod ω b 1 h₀₀ (by simpa using h₀₁)

/-- **The normalized power on standard pairs followed by further pairs.** Under the hypotheses of
`ContinuousAlternatingMap.wedgePow_add_apply_finProdFinEquiv`, the volume form
`ω ^ (n + m) / (n + m)!` takes on all the pairs the value of `ω ^ n / n!` on the last `n` pairs. -/
theorem inv_factorial_mul_wedgePow_add_apply_finProdFinEquiv (ω : E [⋀^Fin 2]→L[ℝ] ℝ) {n m : ℕ}
    (b : Fin (n + m) × Fin 2 → E)
    (h₀₀ : ∀ i j : Fin (n + m), (i : ℕ) < m → ω ![b (i, 0), b (j, 0)] = 0)
    (h₀₁ : ∀ i j : Fin (n + m), (i : ℕ) < m →
      ω ![b (i, 0), b (j, 1)] = if i = j then 1 else 0) :
    ((n + m).factorial : ℝ)⁻¹ * wedgePow ω (n + m)
        (fun r ↦ b (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 (n + m)) r))) =
      (n.factorial : ℝ)⁻¹ * wedgePow ω n (fun r ↦ b (Prod.map
        (fun j : Fin n ↦ (⟨m + j, by omega⟩ : Fin (n + m))) id
        (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 n) r)))) := by
  rw [wedgePow_add_apply_finProdFinEquiv ω b h₀₀ h₀₁, ← mul_assoc]
  congr 1
  -- `(n + m)! = (n + m)! / n! * n!`, read as `descFactorial`.
  have h := Nat.factorial_mul_descFactorial (Nat.le_add_left m n)
  rw [Nat.add_sub_cancel] at h
  have hn : (n.factorial : ℝ) ≠ 0 := by positivity
  rw [← h]
  push_cast
  field_simp

/-- **The power of a two-form on diagonal pairs followed by a block.** If vectors
`qᵢ = b (i, 0)` and `pᵢ = b (i, 1)` satisfy `ω(qᵢ, qⱼ) = 0` and `ω(qᵢ, pⱼ) = cᵢ δᵢⱼ`, and
`ω(qᵢ, kₗ) = 0` for vectors `k₁, …, k_{2r}`, then the `(r + m)`-th wedge power of `ω` takes the
value `((r + m)! / r!) (∏ᵢ cᵢ) ω ^ r (k)` on `(q₀, p₀, …, q_{m-1}, p_{m-1}, k₁, …, k_{2r})`. -/
theorem wedgePow_add_apply_append_eq_mul_prod (ω : E [⋀^Fin 2]→L[ℝ] ℝ) {m r : ℕ}
    (b : Fin m × Fin 2 → E) (c : Fin m → ℝ) (k : Fin (2 * r) → E)
    (h₀₀ : ∀ i j, ω ![b (i, 0), b (j, 0)] = 0)
    (h₀₁ : ∀ i j, ω ![b (i, 0), b (j, 1)] = if i = j then c i else 0)
    (hk : ∀ i l, ω ![b (i, 0), k l] = 0) :
    wedgePow ω (r + m) (fun t ↦ Fin.append
      (fun t' ↦ b (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 m) t'))) k
      (Fin.cast (by omega) t)) = (r + m).descFactorial m * (∏ i, c i) * wedgePow ω r k := by
  induction m with
  | zero =>
    -- With no pairs, the family is the block itself.
    rw [show (fun t : Fin (2 * (r + 0)) ↦ Fin.append
        (fun t' ↦ b (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 0) t'))) k
        (Fin.cast (by omega) t)) = k from funext fun t ↦ by
      rw [show Fin.cast _ t = Fin.natAdd (2 * 0) t from Fin.ext (by simp), Fin.append_right]]
    simp
  | succ m ih =>
    have hm : 2 * (r + m) = 2 * m + 2 * r := by omega
    -- Appending the block commutes with prepending the first pair.
    have happ (x y : E) (P : Fin (2 * m) → E) :
        (fun t ↦ Fin.append (Matrix.vecCons x (Matrix.vecCons y P) : Fin (2 * (m + 1)) → E) k
          (Fin.cast (by omega : 2 * (r + (m + 1)) = 2 * (m + 1) + 2 * r) t)) =
          Matrix.vecCons x (Matrix.vecCons y
            (fun t ↦ Fin.append P k (Fin.cast (by omega : 2 * (r + m) = 2 * m + 2 * r) t))) := by
      funext t
      refine Fin.cases rfl (fun t ↦ Fin.cases rfl (fun t ↦ ?_) t) t
      simp only [Matrix.cons_val_succ]
      obtain ⟨u, rfl⟩ : ∃ u, Fin.cast hm.symm u = t := ⟨Fin.cast hm t, by simp⟩
      rw [Fin.cast_cast, Fin.cast_eq_self]
      refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) u
      · rw [show Fin.cast _ (Fin.cast hm.symm (Fin.castAdd (2 * r) i)).succ.succ =
          Fin.castAdd (2 * r) (i.succ.succ : Fin (2 * (m + 1))) from Fin.ext (by simp),
          Fin.append_left, Fin.append_left]
        -- Both sides are `P i`, read through `Matrix.vecCons` at the index `i + 2`.
        rfl
      · rw [show Fin.cast _ (Fin.cast hm.symm (Fin.natAdd (2 * m) i)).succ.succ =
          Fin.natAdd (2 * (m + 1)) i from Fin.ext (by simp; omega), Fin.append_right]
        exact Fin.append_right (m := 2 * (m + 1)) _ _ i
    rw [comp_finProdFinEquiv_symm_succ, happ]
    refine (wedgePow_succ_apply_vecCons_vecCons ω (r + m) _ fun t ↦ ?_).trans ?_
    · -- The vector `q₀` pairs to zero with the later pairs and with the block.
      generalize Fin.cast _ t = u
      refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) u
      · rw [Fin.append_left]
        exact apply_zero_comp_succ_eq_zero ω b c h₀₀ h₀₁ _
      · rw [Fin.append_right]
        exact hk 0 i
    · rw [ih (b ∘ Prod.map Fin.succ id) (c ∘ Fin.succ) (fun i j ↦ h₀₀ _ _)
        (fun i j ↦ by simpa using h₀₁ i.succ j.succ) (fun i l ↦ hk _ _), h₀₁,
        show (r + (m + 1)).descFactorial (m + 1) = (r + m + 1) * (r + m).descFactorial m from
          Nat.succ_descFactorial_succ _ _, Fin.prod_univ_succ]
      simp only [↓reduceIte, Function.comp_apply]
      push_cast
      ring

/-- **The power of a two-form on standard pairs followed by a block.** If vectors
`qᵢ = b (i, 0)` and `pᵢ = b (i, 1)` satisfy `ω(qᵢ, qⱼ) = 0` and `ω(qᵢ, pⱼ) = δᵢⱼ`, and
`ω(qᵢ, kₗ) = 0` for vectors `k₁, …, k_{2r}`, then the `(r + m)`-th wedge power of `ω` takes the
value `((r + m)! / r!) ω ^ r (k)` on `(q₀, p₀, …, q_{m-1}, p_{m-1}, k₁, …, k_{2r})`. -/
theorem wedgePow_add_apply_append (ω : E [⋀^Fin 2]→L[ℝ] ℝ) {m r : ℕ}
    (b : Fin m × Fin 2 → E) (k : Fin (2 * r) → E) (h₀₀ : ∀ i j, ω ![b (i, 0), b (j, 0)] = 0)
    (h₀₁ : ∀ i j, ω ![b (i, 0), b (j, 1)] = if i = j then 1 else 0)
    (hk : ∀ i l, ω ![b (i, 0), k l] = 0) :
    wedgePow ω (r + m) (fun t ↦ Fin.append
      (fun t' ↦ b (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 m) t'))) k
      (Fin.cast (by omega) t)) = (r + m).descFactorial m * wedgePow ω r k := by
  simpa using wedgePow_add_apply_append_eq_mul_prod ω b 1 k h₀₀ (by simpa using h₀₁) hk

/-- **The normalized power of a two-form on standard pairs followed by a block.** Under the
hypotheses of `ContinuousAlternatingMap.wedgePow_add_apply_append`, the normalized power
`ω ^ (r + m) / (r + m)!` takes the value `ω ^ r (k) / r!` on
`(q₀, p₀, …, q_{m-1}, p_{m-1}, k₁, …, k_{2r})`. -/
theorem inv_factorial_mul_wedgePow_add_apply_append (ω : E [⋀^Fin 2]→L[ℝ] ℝ) {m r : ℕ}
    (b : Fin m × Fin 2 → E) (k : Fin (2 * r) → E) (h₀₀ : ∀ i j, ω ![b (i, 0), b (j, 0)] = 0)
    (h₀₁ : ∀ i j, ω ![b (i, 0), b (j, 1)] = if i = j then 1 else 0)
    (hk : ∀ i l, ω ![b (i, 0), k l] = 0) :
    ((r + m).factorial : ℝ)⁻¹ * wedgePow ω (r + m) (fun t ↦ Fin.append
      (fun t' ↦ b (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 m) t'))) k
      (Fin.cast (by omega) t)) = (r.factorial : ℝ)⁻¹ * wedgePow ω r k := by
  rw [wedgePow_add_apply_append ω b k h₀₀ h₀₁ hk, ← mul_assoc]
  congr 1
  -- `(r + m)! = r! · (r + m)! / r!`, the descending factorial of `r + m` with `m` factors.
  have hfac : ((r + m).factorial : ℝ) = r.factorial * (r + m).descFactorial m := by
    have h := Nat.factorial_mul_descFactorial (Nat.le_add_left m r)
    rw [Nat.add_sub_cancel] at h
    exact_mod_cast h.symm
  have hD : ((r + m).descFactorial m : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 fun h ↦ by simp [Nat.descFactorial_eq_zero_iff_lt] at h
  rw [hfac, mul_inv, mul_assoc, inv_mul_cancel₀ hD, mul_one]

/-- **The value of the top power on diagonal pairs.** If vectors `qᵢ = b (i, 0)` and
`pᵢ = b (i, 1)` satisfy `ω(qᵢ, qⱼ) = 0` and `ω(qᵢ, pⱼ) = cᵢ δᵢⱼ`, then the `m`-th wedge power of
`ω` takes the value `m! ∏ᵢ cᵢ` on `(q₀, p₀, q₁, p₁, …)`. -/
theorem wedgePow_apply_finProdFinEquiv_eq_mul_prod (ω : E [⋀^Fin 2]→L[ℝ] ℝ) {m : ℕ}
    (b : Fin m × Fin 2 → E) (c : Fin m → ℝ) (h₀₀ : ∀ i j, ω ![b (i, 0), b (j, 0)] = 0)
    (h₀₁ : ∀ i j, ω ![b (i, 0), b (j, 1)] = if i = j then c i else 0) :
    wedgePow ω m (fun r ↦ b (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 m) r))) =
      m.factorial * ∏ i, c i := by
  -- Read `m` as `0 + m`: this is the case of no further pairs.
  obtain ⟨k, rfl⟩ : ∃ k, m = 0 + k := ⟨m, (zero_add m).symm⟩
  rw [wedgePow_add_apply_finProdFinEquiv_eq_mul_prod ω b (fun i ↦ c (Fin.cast (zero_add k).symm i))
    (fun i j _ ↦ h₀₀ i j) (fun i j _ ↦ h₀₁ i j), wedgePow_zero_apply, mul_one]
  have hd : (0 + k).descFactorial k = (0 + k).factorial := by
    rw [zero_add, Nat.descFactorial_self]
  rw [hd]
  exact congrArg _ (Fintype.prod_equiv (finCongr (zero_add k).symm) _ _ fun _ ↦ rfl)

/-- **The value of the top power on standard pairs.** If vectors `qᵢ = b (i, 0)` and
`pᵢ = b (i, 1)` satisfy `ω(qᵢ, qⱼ) = 0` and `ω(qᵢ, pⱼ) = δᵢⱼ`, then the `m`-th wedge
power of `ω` takes the value `m!` on `(q₀, p₀, q₁, p₁, …)`. -/
theorem wedgePow_apply_finProdFinEquiv (ω : E [⋀^Fin 2]→L[ℝ] ℝ) {m : ℕ}
    (b : Fin m × Fin 2 → E) (h₀₀ : ∀ i j, ω ![b (i, 0), b (j, 0)] = 0)
    (h₀₁ : ∀ i j, ω ![b (i, 0), b (j, 1)] = if i = j then 1 else 0) :
    wedgePow ω m (fun r ↦ b (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 m) r))) =
      m.factorial := by
  simpa using wedgePow_apply_finProdFinEquiv_eq_mul_prod ω b 1 h₀₀ (by simpa using h₀₁)

end ContinuousAlternatingMap
