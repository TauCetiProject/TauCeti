/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.Valuation.Discrete.Basic
public import TauCeti.Algebra.Group.Hom.TwistedNorm.Basic
public import TauCeti.Algebra.Module.LinearMap.Iterate
public import TauCeti.LinearAlgebra.Matrix.SemilinearMap
public import TauCeti.RingTheory.Isocrystal.NewtonVector
public import TauCeti.RingTheory.Isocrystal.StandardBlock
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Data.Matrix.Mul
import TauCeti.Data.Rat.NumDenDvd
import TauCeti.GroupTheory.GroupAction.Hom
import TauCeti.LinearAlgebra.Basis.Semilinear
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Basis
import TauCeti.RingTheory.Valuation.Basic

/-!
# Newton slopes of a decent basis

Let `L` be a field with a ring endomorphism `σ`, let `π ∈ L`, and let
`Φ : V → V` be a `σ`-semilinear map of `L`-vector spaces. A tuple `s : ι → ℚ` is a tuple of
*Newton slopes* of `Φ` (`LinearMap.HasNewtonSlopes Φ π s`) if there are a basis `e` of `V` and a
positive integer `r` such that `Φ ^ r (e i) = π ^ (r * s i) • e i` for every `i`; in particular
every `r * s i` is an integer. For an isocrystal, a basis of this kind is a *decent* basis: in it
the `r`-fold Frobenius norm of the matrix of `Φ` is the diagonal matrix of the `π ^ (r * s i)`.

In the motivating case `L` is the completion of the maximal unramified extension of a
nonarchimedean local field, `π` is a uniformizer and `σ` is the arithmetic Frobenius. Over an
algebraically closed residue field every finite-dimensional isocrystal has such a basis, by the
Dieudonné–Manin classification (`LinearMap.exists_hasNewtonSlopes`, in
`TauCeti.RingTheory.Isocrystal.DecentBasis.Existence`), and its slopes are the Newton slopes of the
isocrystal. They are determined by `Φ`, whichever decent basis computes them, as soon as `σ`
preserves a valuation `v` with `v π` neither `0` nor `1`: their multiplicities are the dimensions of
the slope spaces of `Φ` (`LinearMap.HasNewtonSlopes.card_filter_eq` and
`LinearMap.HasNewtonSlopes.eq_of_antitone`, in `TauCeti.RingTheory.Isocrystal.SlopeSpace.Basic`).
This file proves that they form a Newton vector when `π` is a uniformizer of a discrete valuation,
whether or not `σ` fixes it:

* `LinearMap.HasNewtonSlopes.exists_int_card_mul_eq`: a slope `λ` of multiplicity `m` has
  `m λ ∈ ℤ`. The matrix `A` of `Φ` on the basis vectors of slope `λ` has `r`-fold Frobenius norm
  `π ^ (r λ)` times the identity, so `det A` has `r`-fold norm `π ^ (r λ m)`, and comparing
  valuations gives `r ∣ r λ m`.
* `LinearMap.HasNewtonSlopes.den_dvd_card_filter`: the denominator of a rational `q` divides the
  multiplicity of `q` as a Newton slope.
* `LinearMap.HasNewtonSlopes.exists_natCast_eq_sum_max_neg`: the sum of the negative parts of the
  Newton slopes is an integer.
* `LinearMap.HasNewtonSlopes.isNewtonVector`: a decreasing tuple of Newton slopes is a
  `TauCeti.IsNewtonVector`.
* `LinearMap.HasNewtonSlopes.of_linearEquiv`: Newton slopes are invariant under isomorphisms of
  semilinear maps, such as `σ`-conjugation of the matrix of `Φ`. More generally they are transported
  by isomorphisms of the base fields (`LinearMap.HasNewtonSlopes.of_semilinearEquiv`).
* `LinearMap.hasNewtonSlopes_mulVecSemilinear_toMatrix_iff`: a semilinear map and the map
  `x ↦ A σ(x)` given by its matrix `A` have the same Newton slopes.
* `LinearMap.hasNewtonSlopes_mulVecSemilinear_diagonal_zpow`: the map `x ↦ diag(π ^ w) σ(x)` has the
  integral Newton slopes `w i`.
* `Matrix.hasNewtonSlopes_mulVecSemilinear_of_inv_mul_mul_map_eq_diagonal`: if
  `g⁻¹ M σ(g) = diag(π ^ d i)`, then the `d i` are Newton slopes of `x ↦ M σ(x)`.
* `LinearMap.HasNewtonSlopes.comp_equiv`: Newton slopes can be reindexed, for instance sorted.
* `LinearMap.HasNewtonSlopes.exists_basis_iterate_mul`: if `σ` fixes `π`, the period of a decent
  basis may be replaced by any multiple.
* `LinearMap.HasNewtonSlopes.semilinearIterate`: if `σ` fixes `π`, the iterate `Φ ^ f` has the
  Newton slopes `f * s i`.
* `LinearMap.hasNewtonSlopes_of_twistedNorm_toMatrix_eq_diagonal`: for `r ≠ 0`, if the `r`-fold
  twisted norm of the matrix of `Φ` in a basis is the diagonal matrix of the `π ^ a i`, then `Φ` has
  the Newton slopes `a i / r`.
* `LinearMap.hasNewtonSlopes_of_forall_iterate_eq`: if `σ` fixes `π`, the vectors of a decent basis
  may have different periods: `Φ ^ n i (e i) = π ^ c i • e i` gives the Newton slopes `c i / n i`.
* `LinearMap.repr_iterate`: if `Φ ^ r` multiplies the members `e i` of a basis that occur in `x` by
  scalars `d i`, it acts on the coordinates of `x` by `σ ^ r` followed by multiplication by `d i`.
* `LinearMap.repr_eq_zero_of_iterate_eq_smul`: if `Φ ^ r` multiplies every member `e i` of a basis
  by a scalar `d i` and `σ` preserves a valuation `v`, a vector with `Φ ^ r x = c • x` has no
  coordinate at the `e i` with `v (d i) ≠ v c`. If `π ≠ 0`, `v π ≠ 1` and `d i = π ^ a i`, a vector
  with `Φ ^ r x = π ^ c • x` has no coordinate at the `e i` with `a i ≠ c`
  (`LinearMap.repr_eq_zero_of_iterate_eq`).
* `LinearMap.HasNewtonSlopes.exists_eq_neg_log_of_eq_smul`: if `σ` preserves a valuation `v` with
  values in `ℤᵐ⁰`, if `π` has additive valuation `1`, and if `Φ x = c • x` for some `x ≠ 0`, then
  the additive valuation of `c` is a Newton slope.
* `LinearMap.basis_toMatrix_comp_eq_zero_of_iterate_eq`: for scalars `π ^ a i`, under the same
  hypotheses on `π` and `σ`, `Φ (e k)` has no coordinate at the `e j` with `a j ≠ a k`.

The denominator bound works with the matrix `e.toMatrix (Φ ∘ e)` of `Φ`, whose `r`-fold Frobenius
norm is diagonal in a decent basis (`LinearMap.twistedNorm_toMatrix_eq_diagonal`, in
`TauCeti.LinearAlgebra.Matrix.SemilinearMap`).

For instance the standard block `D(s, r)` has the constant Newton slopes `s / r`
(`TauCeti.hasNewtonSlopes_standardBlockFrobenius`). The rank-one isocrystals over the fraction
field of the Witt vectors are treated in `TauCeti.RingTheory.Isocrystal.DecentBasis.WittVector`.

## References

* R. E. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), §4.3.
* J. Lurie, *Lecture 26: Isocrystals*, Math 205 notes, Theorem 6.
-/

public section

open Finset Function Module

namespace LinearMap

variable {L V W : Type*} [Field L] [AddCommGroup V] [Module L V] [AddCommGroup W] [Module L W]
  {σ : L →+* L} {ι κ : Type*}

/-- A tuple `s` of rationals is a tuple of **Newton slopes** of the `σ`-semilinear map `Φ` with
respect to `π` if, for some basis `e` and some positive integer `r`, the iterate `Φ ^ r` acts
diagonally on `e` by integral powers of `π`: `Φ ^ r (e i) = π ^ a i • e i` with
`a i = r * s i`. For an isocrystal this says that `e` is a decent basis with Newton slopes `s`. -/
def HasNewtonSlopes (Φ : V →ₛₗ[σ] V) (π : L) (s : ι → ℚ) : Prop :=
  ∃ (e : Basis ι L V) (r : ℕ) (a : ι → ℤ), 0 < r ∧ (∀ i, (a i : ℚ) = r * s i) ∧
    ∀ i, Φ^[r] (e i) = π ^ a i • e i

/-- The defining property of Newton slopes: a positive iterate of `Φ` is diagonal on some basis
with entries `π ^ (r * s i)`. -/
theorem hasNewtonSlopes_iff {Φ : V →ₛₗ[σ] V} {π : L} {s : ι → ℚ} :
    Φ.HasNewtonSlopes π s ↔ ∃ (e : Basis ι L V) (r : ℕ) (a : ι → ℤ), 0 < r ∧
      (∀ i, (a i : ℚ) = r * s i) ∧ ∀ i, Φ^[r] (e i) = π ^ a i • e i :=
  Iff.rfl

/-- Newton slopes are transported by an isomorphism of the base fields: if `f` is semilinear over
`τ : L → L'` and intertwines `Φ` and `Ψ`, the Newton slopes of `Φ` with respect to `π` are Newton
slopes of `Ψ` with respect to `τ π`. -/
theorem HasNewtonSlopes.of_semilinearEquiv {L' W : Type*} [Field L'] [AddCommGroup W] [Module L' W]
    {σ' : L' →+* L'} {τ : L →+* L'} {τ' : L' →+* L} [RingHomInvPair τ τ'] [RingHomInvPair τ' τ]
    {Φ : V →ₛₗ[σ] V} {Ψ : W →ₛₗ[σ'] W} {π : L} {s : ι → ℚ}
    (h : Φ.HasNewtonSlopes π s) (f : V ≃ₛₗ[τ] W) (hf : ∀ x, f (Φ x) = Ψ (f x)) :
    Ψ.HasNewtonSlopes (τ π) s := by
  obtain ⟨e, r, a, hr, ha, he⟩ := h
  refine ⟨e.mapₛₗ f, r, a, hr, ha, fun i => ?_⟩
  rw [Basis.mapₛₗ_apply, ← (Semiconj.iterate_right hf r) (e i), he, map_smulₛₗ, map_zpow₀]

/-- Newton slopes are invariant under isomorphisms of semilinear maps: if `f` intertwines `Φ`
and `Ψ`, they have the same Newton slopes. -/
theorem HasNewtonSlopes.of_linearEquiv {Φ : V →ₛₗ[σ] V} {Ψ : W →ₛₗ[σ] W} {π : L} {s : ι → ℚ}
    (h : Φ.HasNewtonSlopes π s) (f : V ≃ₗ[L] W) (hf : ∀ x, f (Φ x) = Ψ (f x)) :
    Ψ.HasNewtonSlopes π s :=
  h.of_semilinearEquiv f hf

/-- Newton slopes can be reindexed: if `s` is a tuple of Newton slopes of `Φ`, then so is
`s ∘ ε` for any equivalence `ε` of index types, for instance one sorting the slopes. -/
theorem HasNewtonSlopes.comp_equiv {Φ : V →ₛₗ[σ] V} {π : L} {s : ι → ℚ}
    (h : Φ.HasNewtonSlopes π s) (ε : κ ≃ ι) : Φ.HasNewtonSlopes π (s ∘ ε) := by
  obtain ⟨e, r, a, hr, ha, he⟩ := h
  exact ⟨e.reindex ε.symm, r, a ∘ ε, hr, fun i => ha (ε i), fun i => by simp [he]⟩

/-- Reindexing a tuple along an equivalence of index types does not change whether it is a tuple
of Newton slopes. -/
theorem hasNewtonSlopes_comp_equiv_iff {Φ : V →ₛₗ[σ] V} {π : L} {s : ι → ℚ} (ε : κ ≃ ι) :
    Φ.HasNewtonSlopes π (s ∘ ε) ↔ Φ.HasNewtonSlopes π s :=
  ⟨fun h => by
    simpa only [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] using
      h.comp_equiv ε.symm,
    fun h => h.comp_equiv ε⟩

/-- A semilinear map `Φ` and the map `x ↦ A σ(x)` given by the matrix `A` of `Φ` in a basis have the
same Newton slopes. -/
theorem hasNewtonSlopes_mulVecSemilinear_toMatrix_iff [Fintype ι] (Φ : V →ₛₗ[σ] V)
    (e : Basis ι L V) {π : L} {s : κ → ℚ} :
    ((e.toMatrix (Φ ∘ e)).mulVecSemilinear σ).HasNewtonSlopes π s ↔ Φ.HasNewtonSlopes π s := by
  have h (x : V) : e.equivFun (Φ x) = (e.toMatrix (Φ ∘ e)).mulVecSemilinear σ (e.equivFun x) := by
    ext i
    rw [Matrix.mulVecSemilinear_apply, e.equivFun_apply, e.equivFun_apply,
      Φ.repr_apply_eq_sum_toMatrix]
    simp [Matrix.mulVec, dotProduct]
  refine ⟨fun hs ↦ hs.of_linearEquiv e.equivFun.symm fun x ↦ ?_, fun hs ↦
    hs.of_linearEquiv e.equivFun h⟩
  rw [LinearEquiv.symm_apply_eq, h, LinearEquiv.apply_symm_apply]

/-- For integers `w i`, the map `x ↦ diag(π ^ w) σ(x)` has the Newton slopes `w i`. -/
theorem hasNewtonSlopes_mulVecSemilinear_diagonal_zpow [Fintype ι] [DecidableEq ι] (σ : L →+* L)
    (π : L) (w : ι → ℤ) :
    ((Matrix.diagonal fun i ↦ π ^ w i).mulVecSemilinear σ).HasNewtonSlopes π
      fun i ↦ (w i : ℚ) := by
  refine hasNewtonSlopes_iff.2 ⟨Pi.basisFun L ι, 1, w, one_pos, fun i ↦ by simp, fun i ↦ ?_⟩
  rw [iterate_one, Pi.basisFun_apply, Matrix.mulVecSemilinear_single_one, Matrix.col_diagonal,
    ← Pi.single_smul, smul_eq_mul, mul_one]

/-- Let `r ≠ 0`, and let `A` be the matrix of `Φ` in a basis `e`. If the `r`-fold twisted norm
`A σ(A) ⋯ σ ^ (r - 1)(A)` is the diagonal matrix of the `π ^ a i`, then `e` is a decent basis and
`Φ` has the Newton slopes `a i / r`. Conversely, the twisted norm of the matrix in a decent basis is
computed by `LinearMap.twistedNorm_toMatrix_eq_diagonal`. -/
theorem hasNewtonSlopes_of_twistedNorm_toMatrix_eq_diagonal [Fintype ι] [DecidableEq ι]
    {Φ : V →ₛₗ[σ] V} (e : Basis ι L V) {π : L} {r : ℕ} (hr : r ≠ 0) {a : ι → ℤ}
    (h : (σ.mapMatrix : Matrix ι ι L →+* Matrix ι ι L).toMonoidHom.twistedNorm r
      (e.toMatrix (Φ ∘ e)) = Matrix.diagonal fun i ↦ π ^ a i) :
    Φ.HasNewtonSlopes π fun i ↦ (a i / r : ℚ) := by
  refine ⟨e, r, a, Nat.pos_of_ne_zero hr, fun i ↦ by field_simp, fun i ↦ e.ext_elem fun j ↦ ?_⟩
  rw [repr_iterate_eq_twistedNorm, h]
  obtain rfl | hij := eq_or_ne j i <;> simp [*]

/-- **Newton slopes of a diagonalized semilinear map.** If a change of basis `g` brings the matrix
`M` of the semilinear map `x ↦ M σ(x)` to the diagonal matrix with entries `π ^ d i`, that is, if
`g⁻¹ M σ(g) = diag(π ^ d i)`, then the exponents `d i` are Newton slopes of the map. The basis of
columns of `g` is a decent basis of period one, so no condition on `σ` and `π` is needed. -/
theorem _root_.Matrix.hasNewtonSlopes_mulVecSemilinear_of_inv_mul_mul_map_eq_diagonal [Fintype ι]
    [DecidableEq ι] {π : L} {M : Matrix ι ι L} {g : Matrix.GeneralLinearGroup ι L} {d : ι → ℤ}
    (h : g⁻¹.val * M * g.val.map σ = Matrix.diagonal fun i ↦ π ^ d i) :
    (M.mulVecSemilinear σ).HasNewtonSlopes π fun i ↦ (d i : ℚ) := by
  rw [Matrix.mul_assoc, Units.inv_mul_eq_iff_eq_mul] at h
  refine hasNewtonSlopes_iff.2
    ⟨g • Pi.basisFun L ι, 1, d, one_pos, fun i ↦ by simp, fun i ↦ ?_⟩
  rw [iterate_one, Matrix.GeneralLinearGroup.coe_smul_basisFun, Matrix.mulVecSemilinear_apply,
    ← Matrix.col_map, ← Matrix.col_mul_eq_mulVec_col, h]
  ext j
  simp [mul_comm]

section Coordinates

/-! ### Coordinates in a basis on which an iterate of `Φ` is diagonal -/

variable {Φ : V →ₛₗ[σ] V} {π : L} {e : Basis ι L V} {r : ℕ} {a : ι → ℤ} {d : ι → L}

/-- If `Φ ^ r` multiplies each member `e i` of a basis that occurs in `x` by `d i`, then it acts on
the coordinates of `x` by `σ ^ r` followed by multiplication by `d i`. -/
theorem repr_iterate (x : V) (he : ∀ i ∈ (e.repr x).support, Φ^[r] (e i) = d i • e i) (i : ι) :
    e.repr (Φ^[r] x) i = σ^[r] (e.repr x i) * d i := by
  conv_lhs => rw [← e.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum]
  rw [TauCeti.iterate_map_sum, map_sum, sum_apply, sum_eq_single i]
  · by_cases hi : e.repr x i = 0
    · simp [hi]
    · simp [TauCeti.iterate_map_smulₛₗ, he i (Finsupp.mem_support_iff.2 hi), smul_smul]
  · intro j hj hji
    simp [TauCeti.iterate_map_smulₛₗ, he j hj, smul_smul, hji]
  · intro hi
    simp [Finsupp.notMem_support_iff.1 hi]

variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation L Γ₀}

/-- Let `σ` preserve a valuation `v`, and suppose that `Φ ^ r` multiplies every member `e i` of a
basis by a scalar `d i`. A vector with `Φ ^ r x = c • x` has no coordinate at the `e i` with
`v (d i) ≠ v c`. -/
theorem repr_eq_zero_of_iterate_eq_smul (hv : ∀ x, v (σ x) = v x)
    (he : ∀ i, Φ^[r] (e i) = d i • e i) {c : L} {x : V} (hx : Φ^[r] x = c • x) {i : ι}
    (hi : v (d i) ≠ v c) : e.repr x i = 0 := by
  -- In coordinates, `σ ^ r (xᵢ) d i = c xᵢ`. The valuations of the two sides differ unless
  -- `xᵢ = 0`.
  have h := repr_iterate x (fun i _ ↦ he i) i
  rw [hx, map_smul, smul_apply, smul_eq_mul] at h
  by_contra hxi
  have hvσ : v (σ^[r] (e.repr x i)) = v (e.repr x i) := v.map_iterate_eq_of_forall_map_eq hv _ _
  have hv' := congrArg v h
  rw [map_mul, map_mul, hvσ, mul_comm (v c)] at hv'
  exact hi (mul_left_cancel₀ ((map_ne_zero v).2 hxi) hv'.symm)

/-- Let `π ≠ 0`, let `σ` preserve a valuation `v` with `v π ≠ 1`, and suppose that `Φ ^ r`
multiplies every member `e i` of a basis by `π ^ a i`. A vector with `Φ ^ r x = π ^ c • x` has no
coordinate at the `e i` with `a i ≠ c`. -/
theorem repr_eq_zero_of_iterate_eq (hv : ∀ x, v (σ x) = v x) (hπ : π ≠ 0)
    (hvπ : v π ≠ 1) (he : ∀ i, Φ^[r] (e i) = π ^ a i • e i) {c : ℤ} {x : V}
    (hx : Φ^[r] x = π ^ c • x) {i : ι} (hi : a i ≠ c) : e.repr x i = 0 :=
  repr_eq_zero_of_iterate_eq_smul hv he hx <| by
    simpa only [map_zpow₀] using (zpow_right_injective₀ (v.pos_iff.2 hπ) hvπ).ne hi

open scoped WithZero in
/-- **The slope of an eigenvector.** Let `σ` preserve the valuation `v` and let `Φ` have Newton
slopes `s` with respect to an element `π` of additive valuation `1`. If `Φ x = c • x` for a nonzero
vector `x`, then the additive valuation of `c` is one of the slopes. -/
theorem HasNewtonSlopes.exists_eq_neg_log_of_eq_smul {v : Valuation L ℤᵐ⁰} {s : ι → ℚ}
    (h : Φ.HasNewtonSlopes π s) (hv : ∀ x, v (σ x) = v x) (hvπ : v π = WithZero.exp (-1))
    {x : V} (hx : x ≠ 0) {c : L} (hc : Φ x = c • x) : ∃ i, s i = -WithZero.log (v c) := by
  obtain ⟨f, n, b, hn, hb, hf⟩ := hasNewtonSlopes_iff.1 h
  have hd := MonoidHom.iterate_apply_eq_twistedNorm_smul (σ : L →* L)
    (fun a y ↦ map_smulₛₗ Φ a y) hc n
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 ((map_ne_zero_iff f.repr f.repr.injective).2 hx)
  have h := not_imp_comm.1 (repr_eq_zero_of_iterate_eq_smul hv hf hd) hi
  have hlog := congrArg WithZero.log (h.trans (MonoidHom.map_twistedNorm_eq_pow v hv n c))
  simp only [map_zpow₀, hvπ, WithZero.log_zpow, WithZero.log_pow, WithZero.log_exp, smul_eq_mul,
    nsmul_eq_mul] at hlog
  refine ⟨i, mul_left_cancel₀ (Nat.cast_ne_zero.2 hn.ne') ((hb i).symm.trans ?_)⟩
  exact_mod_cast show b i = n * -WithZero.log (v c) by linarith

/-- **Multiples of a decent period.** If `σ` fixes `π`, Newton slopes `s` of `Φ` are computed
by a basis `f` and a period `n` that may be replaced by any multiple: with `b i = n * s i`, the
iterate `Φ ^ (n * m)` acts on `f` by `π ^ (b i * m)` for every `m`. -/
theorem HasNewtonSlopes.exists_basis_iterate_mul (hσπ : σ π = π) {s : ι → ℚ}
    (h : Φ.HasNewtonSlopes π s) :
    ∃ (f : Basis ι L V) (n : ℕ) (b : ι → ℤ), 0 < n ∧ (∀ i, (b i : ℚ) = n * s i) ∧
      ∀ m i, Φ^[n * m] (f i) = π ^ (b i * m) • f i := by
  obtain ⟨f, n, b, hn, hb, hf⟩ := h
  exact ⟨f, n, b, hn, hb, fun m i ↦ iterate_mul_apply_eq_zpow_smul hσπ (hf i) m⟩

/-- **Newton slopes from individual periods.** Let `σ` fix `π`. If each vector `e i` of a finite
basis satisfies `Φ ^ n i (e i) = π ^ c i • e i` for a period `n i > 0` of its own, then `Φ` has the
Newton slopes `c i / n i`. -/
theorem hasNewtonSlopes_of_forall_iterate_eq [Finite ι] (hσπ : σ π = π) (e : Basis ι L V)
    {n : ι → ℕ} {c : ι → ℤ} (hn : ∀ i, 0 < n i) (he : ∀ i, Φ^[n i] (e i) = π ^ c i • e i) :
    Φ.HasNewtonSlopes π fun i => (c i : ℚ) / n i := by
  classical
  have := Fintype.ofFinite ι
  -- the product of the periods is a common period
  choose m hm using fun i => dvd_prod_of_mem n (mem_univ i)
  refine ⟨e, ∏ i, n i, fun i => c i * m i, prod_pos fun i _ => hn i, fun i => ?_, fun i => ?_⟩
  · have := (hn i).ne'
    rw [hm i]
    push_cast
    field_simp
  · rw [hm i, iterate_mul_apply_eq_zpow_smul hσπ (he i)]

/-- **Newton slopes of an iterate.** If `σ` fixes `π` and `Φ` has Newton slopes `s`, then the
iterate `Φ ^ f`, as a semilinear map for `τ = σ ^ f`, has Newton slopes `f * s i`. -/
theorem HasNewtonSlopes.semilinearIterate {τ : L →+* L} {f : ℕ} (hσπ : σ π = π)
    (hf : (σ : L → L)^[f] = τ) {s : ι → ℚ} (h : Φ.HasNewtonSlopes π s) :
    (Φ.semilinearIterate hf).HasNewtonSlopes π fun i => f * s i := by
  obtain ⟨e, n, a, hn, ha, he⟩ := h.exists_basis_iterate_mul hσπ
  refine hasNewtonSlopes_iff.2 ⟨e, n, fun i => a i * f, hn, fun i => ?_, fun i => ?_⟩
  · rw [Int.cast_mul, ha, Int.cast_natCast]
    ring
  · rw [coe_semilinearIterate, ← Function.iterate_mul, Nat.mul_comm f n, he]

end Coordinates

/-! ### Denominators of Newton slopes -/

variable [Fintype ι] [Fintype κ] {Φ : V →ₛₗ[σ] V} {π : L} {Γ₀ : Type*}
  [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation L Γ₀}

section Denominators

variable {e : Basis ι L V} {r : ℕ} {a : ι → ℤ}

omit [Fintype ι] in
/-- Let `σ` preserve a valuation `v` with `v π ≠ 1`, and let `π ≠ 0`. If `Φ ^ r` is diagonal on
`e` with entries `π ^ a i`, then the matrix of `Φ` has no entry linking basis vectors with
different exponents. -/
theorem basis_toMatrix_comp_eq_zero_of_iterate_eq (hv : ∀ x, v (σ x) = v x)
    (hπ : π ≠ 0) (hvπ : v π ≠ 1) (he : ∀ i, Φ^[r] (e i) = π ^ a i • e i) {j k : ι}
    (hjk : a j ≠ a k) : e.toMatrix (Φ ∘ e) j k = 0 := by
  have hx : Φ^[r] (Φ (e k)) = σ (π ^ a k) • Φ (e k) := by
    rw [← iterate_succ_apply, iterate_succ_apply', he, map_smulₛₗ]
  rw [Basis.toMatrix_apply, Function.comp_apply]
  refine repr_eq_zero_of_iterate_eq_smul hv he hx ?_
  simpa only [hv, map_zpow₀] using (zpow_right_injective₀ (v.pos_iff.2 hπ) hvπ).ne hjk

/-- The determinant of the block of the matrix of `Φ` on the basis vectors with exponent `c`
has `r`-fold Frobenius norm `π ^ (c m)`, where `m` is the number of these basis vectors. -/
private theorem twistedNorm_det_submatrix [DecidableEq ι] (hv : ∀ x, v (σ x) = v x) (hπ : π ≠ 0)
    (hvπ : v π ≠ 1) (he : ∀ i, Φ^[r] (e i) = π ^ a i • e i) (c : ℤ) :
    MonoidHom.twistedNorm (σ : L →* L) r
      ((e.toMatrix (Φ ∘ e)).submatrix (Subtype.val : {j // a j = c} → ι) Subtype.val).det =
      π ^ (c * #{i | a i = c}) := by
  set A := e.toMatrix (Φ ∘ e)
  have hA : ∀ j k, a j ≠ a k → A j k = 0 := fun j k hjk =>
    basis_toMatrix_comp_eq_zero_of_iterate_eq hv hπ hvπ he hjk
  -- Taking the block of the level set `{j | a j = c}` commutes with the norm.
  have hblock (n : ℕ) :
      (MonoidHom.twistedNorm (σ.mapMatrix : Matrix ι ι L →+* Matrix ι ι L).toMonoidHom n
          A).submatrix (Subtype.val : {j // a j = c} → ι) Subtype.val =
        MonoidHom.twistedNorm
          (σ.mapMatrix : Matrix {j // a j = c} {j // a j = c} L →+* _).toMonoidHom n
          (A.submatrix Subtype.val Subtype.val) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [MonoidHom.twistedNorm_succ, MonoidHom.twistedNorm_succ,
        Matrix.submatrix_val_mul_of_forall _ _ _ fun j k hj hk =>
          hA j k (by rw [hj]; exact Ne.symm hk), ← ih]
      simp [Matrix.submatrix_map]
  -- The determinant commutes with the norms, since `det (σ B) = σ (det B)`.
  have hdet := MonoidHom.map_twistedNorm Matrix.detMonoidHom
    (τ := (σ.mapMatrix : Matrix {j // a j = c} {j // a j = c} L →+* _).toMonoidHom)
    (τ' := (σ : L →* L)) (fun B => by simp [RingHom.map_det]) r
    (A.submatrix Subtype.val Subtype.val)
  rw [Matrix.coe_detMonoidHom] at hdet
  rw [← hdet, ← hblock, twistedNorm_toMatrix_eq_diagonal he,
    Matrix.submatrix_diagonal _ _ Subtype.val_injective, Matrix.det_diagonal]
  rw [Fintype.prod_congr _ (fun _ => π ^ c) fun j => by rw [Function.comp_apply, j.property],
    prod_const, card_univ, Fintype.card_subtype, ← zpow_natCast, ← zpow_mul]

end Denominators

/-- **Denominators of Newton slopes.** Let `π` be a uniformizer of a rank-one discrete
valuation `v` which `σ` preserves. Then a Newton slope `λ` of `Φ` occurring with multiplicity `m`
satisfies `m λ ∈ ℤ`. Thus the slope `1 / 2` cannot occur only once. -/
theorem HasNewtonSlopes.exists_int_card_mul_eq [v.IsRankOneDiscrete] (hv : ∀ x, v (σ x) = v x)
    (hπ : v.IsUniformizer π) {s : ι → ℚ} (hs : Φ.HasNewtonSlopes π s) (i : ι) :
    ∃ z : ℤ, (#{j | s j = s i} : ℚ) * s i = z := by
  classical
  obtain ⟨e, r, a, hr, ha, he⟩ := hs
  have hπ0 := hπ.ne_zero
  have hvπ := hπ.val_lt_one.ne
  set m := #{j | a j = a i}
  -- The slope `s i` occurs exactly at the basis vectors with exponent `a i`.
  have hcard : #{j | s j = s i} = m := by
    refine congrArg card (filter_congr fun j _ => ?_)
    rw [← Int.cast_inj (α := ℚ), ha, ha, mul_right_inj' (by positivity)]
  set d := ((e.toMatrix (Φ ∘ e)).submatrix
    (Subtype.val : {j // a j = a i} → ι) Subtype.val).det
  have hd := twistedNorm_det_submatrix hv hπ0 hvπ he (a i)
  -- Valuations: `v d ^ r = v π ^ (a i * m)`.
  have hvd : v d ^ r = v π ^ (a i * m) := by
    rw [← MonoidHom.map_twistedNorm_eq_pow v (τ := (σ : L →* L)) hv, hd, map_zpow₀]
  have hd0 : v d ≠ 0 := by
    intro h0
    rw [h0, zero_pow hr.ne'] at hvd
    exact zpow_ne_zero _ ((map_ne_zero v).2 hπ0) hvd.symm
  -- Since `π` is a uniformizer, `v d = v π ^ t` for an integer `t`, and then `r t = a i m`.
  obtain ⟨t, ht⟩ : ∃ t : ℤ, v π ^ t = v d := by
    have hmem : Units.mk0 (v d) hd0 ∈ v.valueGroup :=
      MonoidWithZeroHom.mem_valueGroup _ ⟨d, rfl⟩
    rw [hπ.zpowers_eq_valueGroup, Subgroup.mem_zpowers_iff] at hmem
    obtain ⟨t, ht⟩ := hmem
    exact ⟨t, by simpa using congrArg Units.val ht⟩
  have hrt : t * r = a i * m := by
    apply zpow_right_injective₀ hπ.val_pos hvπ
    simp only [zpow_mul, ht, zpow_natCast, hvd]
  refine ⟨t, ?_⟩
  rw [hcard]
  have hr0 : (r : ℚ) ≠ 0 := by positivity
  have h : (t : ℚ) * r = r * s i * m := by rw [← ha]; exact_mod_cast hrt
  apply mul_left_cancel₀ hr0
  linear_combination -h

/-- **Denominators of Newton slopes.** Let `π` be a uniformizer of a rank-one discrete
valuation `v` which `σ` preserves. Then the denominator of every rational `q` divides the
multiplicity of `q` among the Newton slopes of `Φ`. -/
theorem HasNewtonSlopes.den_dvd_card_filter [v.IsRankOneDiscrete] (hv : ∀ x, v (σ x) = v x)
    (hπ : v.IsUniformizer π) {s : ι → ℚ} (hs : Φ.HasNewtonSlopes π s) (q : ℚ) :
    q.den ∣ #{i | s i = q} :=
  Finset.univ.forall_exists_int_card_mul_eq_iff_forall_den_dvd.1
    (fun i _ ↦ hs.exists_int_card_mul_eq hv hπ i) q

/-- **The sum of the negative parts of the Newton slopes is an integer.** Let `π` be a uniformizer
of a rank-one discrete valuation which `σ` preserves. Then `∑ i, max (-s i) 0` is a natural number
for Newton slopes `s i`, since each slope has a multiplicity divisible by its denominator. -/
theorem HasNewtonSlopes.exists_natCast_eq_sum_max_neg [v.IsRankOneDiscrete]
    (hv : ∀ x, v (σ x) = v x) (hπ : v.IsUniformizer π) {s : ι → ℚ} (hs : Φ.HasNewtonSlopes π s) :
    ∃ d : ℕ, (d : ℚ) = ∑ i, max (-s i) 0 :=
  TauCeti.exists_natCast_eq_sum_max_neg (hs.exists_int_card_mul_eq hv hπ)

/-- **Newton slopes form a Newton vector.** Let `π` be a uniformizer of a rank-one discrete
valuation which `σ` preserves. Then a decreasing tuple of Newton slopes of `Φ` is a Newton
vector: a slope `λ` of multiplicity `m` has `m λ ∈ ℤ`. -/
theorem HasNewtonSlopes.isNewtonVector [v.IsRankOneDiscrete] (hv : ∀ x, v (σ x) = v x)
    (hπ : v.IsUniformizer π) {n : ℕ} {s : Fin n → ℚ} (hs : Φ.HasNewtonSlopes π s)
    (hs' : Antitone s) : TauCeti.IsNewtonVector s :=
  ⟨hs', hs.exists_int_card_mul_eq hv hπ⟩

end LinearMap

/-! ### Examples -/

namespace TauCeti

variable {L : Type*} [Field L]

/-- **The standard block `D(s, r)` has the constant Newton slopes `s / r`.** If `σ` fixes `π`,
then `Φ ^ r` multiplies each standard basis vector of `D(s, r)` by `π ^ s`. -/
theorem hasNewtonSlopes_standardBlockFrobenius {σ : L ≃+* L} {π : L} (hσπ : σ π = π) (s : ℤ)
    (r : ℕ) : (standardBlockFrobenius σ π s r).HasNewtonSlopes π fun _ : Fin r => (s : ℚ) / r := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · -- The zero block has the empty tuple of slopes, with any positive period.
    exact ⟨Pi.basisFun L (Fin 0), 1, fun _ => 0, one_pos, fun i => i.elim0, fun i => i.elim0⟩
  refine ⟨Pi.basisFun L (Fin r), r, fun _ => s, hr, fun _ => by field_simp, fun j => ?_⟩
  ext l
  rw [standardBlockFrobenius_iterate_rank_apply hσπ, Pi.smul_apply, smul_eq_mul,
    Pi.basisFun_apply, Pi.single_apply]
  split_ifs <;> simp

end TauCeti
