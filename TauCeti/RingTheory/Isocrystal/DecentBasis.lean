/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.RingTheory.Valuation.Discrete.Basic
public import TauCeti.Algebra.Group.Hom.TwistedNorm.Basic
public import TauCeti.LinearAlgebra.Matrix.SemilinearMap
public import TauCeti.RingTheory.Isocrystal.NewtonVector
public import TauCeti.RingTheory.Isocrystal.StandardBlock
import Mathlib.Data.List.Sort
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Algebra.Module.LinearMap.Iterate
import TauCeti.Data.Matrix.Mul
import TauCeti.Data.Rat.NumDenDvd
import TauCeti.GroupTheory.GroupAction.Hom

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
isocrystal. This file proves that they are determined by `Φ`, whichever decent basis computes them,
as soon as `σ` preserves a valuation `v` with `v π ≠ 1` and fixes `π`, and that they form a Newton
vector when `π` is a uniformizer of a discrete valuation, whether or not `σ` fixes it:

* `LinearMap.HasNewtonSlopes.card_filter_eq`: two tuples of Newton slopes of `Φ` have the same
  multiplicities. The reason is that the span of the vectors `x` with `Φ ^ r x = π ^ c • x` is
  spanned by the basis vectors `e i` with `r * s i = c`: in coordinates the equation reads
  `σ ^ r (xᵢ) π ^ (r * s i) = π ^ c xᵢ`, and taking valuations forces `xᵢ = 0` unless
  `r * s i = c`.
* `LinearMap.HasNewtonSlopes.eq_of_antitone`: two decreasing tuples of Newton slopes are equal.
* `LinearMap.HasNewtonSlopes.exists_int_card_mul_eq`: a slope `λ` of multiplicity `m` has
  `m λ ∈ ℤ`. The matrix `A` of `Φ` on the basis vectors of slope `λ` has `r`-fold Frobenius norm
  `π ^ (r λ)` times the identity, so `det A` has `r`-fold norm `π ^ (r λ m)`, and comparing
  valuations gives `r ∣ r λ m`.
* `LinearMap.HasNewtonSlopes.den_dvd_card_filter`: the denominator of a rational `q` divides the
  multiplicity of `q` as a Newton slope.
* `LinearMap.HasNewtonSlopes.isNewtonVector`: a decreasing tuple of Newton slopes is a
  `TauCeti.IsNewtonVector`.
* `LinearMap.HasNewtonSlopes.of_linearEquiv`: Newton slopes are invariant under isomorphisms of
  semilinear maps, such as `σ`-conjugation of the matrix of `Φ`.
* `LinearMap.hasNewtonSlopes_mulVecSemilinear_toMatrix_iff`: a semilinear map and the map
  `x ↦ A σ(x)` given by its matrix `A` have the same Newton slopes.
* `LinearMap.HasNewtonSlopes.comp_equiv`: Newton slopes can be reindexed, for instance sorted.
* `LinearMap.HasNewtonSlopes.exists_basis_iterate_mul`: if `σ` fixes `π`, the period of a decent
  basis may be replaced by any multiple.
* `LinearMap.hasNewtonSlopes_mulVecSemilinear_of_twistedNorm_eq_diagonal`: for `r ≠ 0`, a matrix
  whose `r`-fold twisted norm is the diagonal matrix of the `π ^ a i` has the Newton slopes
  `a i / r`.
* `LinearMap.hasNewtonSlopes_of_forall_iterate_eq`: if `σ` fixes `π`, the vectors of a decent basis
  may have different periods: `Φ ^ n i (e i) = π ^ c i • e i` gives the Newton slopes `c i / n i`.
* `LinearMap.repr_iterate`: if `Φ ^ r` is diagonal on a basis `e` with entries `π ^ a i`, it acts
  on the coordinates by `σ ^ r` followed by multiplication by `π ^ a i`.
* `LinearMap.repr_eq_zero_of_iterate_eq`, `LinearMap.repr_eq_zero_of_iterate_eq_smul`: if moreover
  `π ≠ 0` and `σ` preserves a valuation `v` with `v π ≠ 1`, a vector with `Φ ^ r x = π ^ c • x` has
  no coordinate at the `e i` with `a i ≠ c`; it suffices that `Φ ^ r x = d • x` with
  `v d = v π ^ c`.
* `LinearMap.basis_toMatrix_comp_eq_zero_of_iterate_eq`: under the same hypotheses on `π` and `σ`,
  `Φ (e k)` has no coordinate at the `e j` with `a j ≠ a k`.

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

/-- Newton slopes are invariant under isomorphisms of semilinear maps: if `f` intertwines `Φ`
and `Ψ`, they have the same Newton slopes. -/
theorem HasNewtonSlopes.of_linearEquiv {Φ : V →ₛₗ[σ] V} {Ψ : W →ₛₗ[σ] W} {π : L} {s : ι → ℚ}
    (h : Φ.HasNewtonSlopes π s) (f : V ≃ₗ[L] W) (hf : ∀ x, f (Φ x) = Ψ (f x)) :
    Ψ.HasNewtonSlopes π s := by
  obtain ⟨e, r, a, hr, ha, he⟩ := h
  refine ⟨e.map f, r, a, hr, ha, fun i => ?_⟩
  rw [Basis.map_apply, ← (Semiconj.iterate_right hf r) (e i), he, map_smul]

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

/-- Let `r ≠ 0`. If the `r`-fold twisted norm `A σ(A) ⋯ σ ^ (r - 1)(A)` of a square matrix `A` is
the diagonal matrix of the `π ^ a i`, then `x ↦ A σ(x)` has the Newton slopes `a i / r`: the
standard basis is decent. The twisted norm of a matrix in a decent basis is computed by
`LinearMap.twistedNorm_toMatrix_eq_diagonal`. -/
theorem hasNewtonSlopes_mulVecSemilinear_of_twistedNorm_eq_diagonal [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι L} {π : L} {r : ℕ} (hr : r ≠ 0) {a : ι → ℤ}
    (h : (σ.mapMatrix : Matrix ι ι L →+* Matrix ι ι L).toMonoidHom.twistedNorm r A =
      Matrix.diagonal fun i ↦ π ^ a i) :
    (A.mulVecSemilinear σ).HasNewtonSlopes π fun i ↦ (a i / r : ℚ) := by
  refine ⟨Pi.basisFun L ι, r, a, Nat.pos_of_ne_zero hr, fun i ↦ by field_simp,
    fun i ↦ (Pi.basisFun L ι).ext_elem fun j ↦ ?_⟩
  rw [repr_iterate_eq_twistedNorm, Matrix.toMatrix_basisFun_mulVecSemilinear, h]
  obtain rfl | hij := eq_or_ne j i <;> simp [*]

section Coordinates

/-! ### Coordinates in a basis on which an iterate of `Φ` is diagonal -/

variable {Φ : V →ₛₗ[σ] V} {π : L} {e : Basis ι L V} {r : ℕ} {a : ι → ℤ}

/-- If `Φ ^ r` is diagonal on `e` with entries `π ^ a i`, then it acts on coordinates by `σ ^ r`
followed by multiplication by `π ^ a i`. -/
theorem repr_iterate [Finite ι] (he : ∀ i, Φ^[r] (e i) = π ^ a i • e i) (x : V) (i : ι) :
    e.repr (Φ^[r] x) i = σ^[r] (e.repr x i) * π ^ a i := by
  have := Fintype.ofFinite ι
  conv_lhs => rw [← e.sum_repr x]
  rw [TauCeti.iterate_map_sum, map_sum, sum_apply, sum_eq_single i]
  · simp [TauCeti.iterate_map_smulₛₗ, he, smul_smul]
  · intro j _ hj
    simp [TauCeti.iterate_map_smulₛₗ, he, smul_smul, hj]
  · simp

variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation L Γ₀}

/-- Let `π ≠ 0` and let `σ` preserve a valuation `v` with `v π ≠ 1`. A vector with
`Φ ^ r x = d • x`, where `v d = v π ^ c`, has no coordinate at a basis vector `e i` on which
`Φ ^ r` acts by a power `π ^ a i` with `a i ≠ c`. -/
theorem repr_eq_zero_of_iterate_eq_smul [Finite ι] (hv : ∀ x, v (σ x) = v x) (hπ : π ≠ 0)
    (hvπ : v π ≠ 1) (he : ∀ i, Φ^[r] (e i) = π ^ a i • e i) {c : ℤ} {d : L}
    (hd : v d = v π ^ c) {x : V} (hx : Φ^[r] x = d • x) {i : ι} (hi : a i ≠ c) :
    e.repr x i = 0 := by
  -- In coordinates, `σ ^ r (xᵢ) π ^ a i = d xᵢ`. The valuations of the two sides differ unless
  -- `xᵢ = 0`.
  have h := repr_iterate he x i
  rw [hx, map_smul, smul_apply, smul_eq_mul] at h
  by_contra hxi
  apply hi
  have hv' := congrArg v h
  have hvσ : v (σ^[r] (e.repr x i)) = v (e.repr x i) := congrFun (iterate_invariant (funext hv) _) _
  rw [map_mul, map_mul, hvσ, hd, map_zpow₀, mul_comm] at hv'
  exact zpow_right_injective₀ (pos_iff_ne_zero.2 ((map_ne_zero v).2 hπ)) hvπ
    (mul_left_cancel₀ ((map_ne_zero v).2 hxi) hv'.symm)

/-- Let `π ≠ 0` and let `σ` preserve a valuation `v` with `v π ≠ 1`. A vector with
`Φ ^ r x = π ^ c • x` has no coordinate at a basis vector `e i` on which `Φ ^ r` acts by a power
`π ^ a i` with `a i ≠ c`. -/
theorem repr_eq_zero_of_iterate_eq [Finite ι] (hv : ∀ x, v (σ x) = v x) (hπ : π ≠ 0)
    (hvπ : v π ≠ 1) (he : ∀ i, Φ^[r] (e i) = π ^ a i • e i) {c : ℤ} {x : V}
    (hx : Φ^[r] x = π ^ c • x) {i : ι} (hi : a i ≠ c) : e.repr x i = 0 :=
  repr_eq_zero_of_iterate_eq_smul hv hπ hvπ he (map_zpow₀ v π c) hx hi

/-- The vectors with `Φ ^ r x = π ^ c • x` span the span of the basis vectors `e i` with
`a i = c`. -/
private theorem span_setOf_iterate_eq [Finite ι] (hv : ∀ x, v (σ x) = v x) (hπ : π ≠ 0)
    (hvπ : v π ≠ 1) (he : ∀ i, Φ^[r] (e i) = π ^ a i • e i) (c : ℤ) :
    Submodule.span L {x | Φ^[r] x = π ^ c • x} = Submodule.span L (e '' {i | a i = c}) := by
  refine le_antisymm (Submodule.span_le.2 fun x hx => ?_) (Submodule.span_mono ?_)
  · rw [SetLike.mem_coe, e.mem_span_image]
    intro i hi
    by_contra hic
    exact Finsupp.mem_support_iff.1 hi (repr_eq_zero_of_iterate_eq hv hπ hvπ he hx hic)
  · rintro _ ⟨i, hi, rfl⟩
    rw [Set.mem_ofPred_eq, he, hi.out]

/-- The dimension of the span of the vectors with `Φ ^ r x = π ^ c • x` is the number of basis
vectors on which `Φ ^ r` acts by `π ^ c`. -/
private theorem finrank_span_setOf_iterate_eq [Fintype ι] (hv : ∀ x, v (σ x) = v x) (hπ : π ≠ 0)
    (hvπ : v π ≠ 1) (he : ∀ i, Φ^[r] (e i) = π ^ a i • e i) (c : ℤ) :
    finrank L (Submodule.span L {x | Φ^[r] x = π ^ c • x}) = #{i | a i = c} := by
  rw [span_setOf_iterate_eq hv hπ hvπ he, Set.image_eq_range,
    finrank_span_eq_card (b := fun i : {i | a i = c} => e i)
      (e.linearIndependent.comp _ Subtype.val_injective), Fintype.card_subtype]
  simp

/-- If `σ` fixes `π`, a basis on which `Φ ^ r` is diagonal with entries `π ^ a i` is one on which
`Φ ^ (r * m)` is diagonal with entries `π ^ (a i * m)`. -/
private theorem iterate_mul_basis (hσπ : σ π = π)
    (he : ∀ i, Φ^[r] (e i) = π ^ a i • e i) (m : ℕ) (i : ι) :
    Φ^[r * m] (e i) = π ^ (a i * m) • e i := by
  rw [TauCeti.iterate_mul_apply_eq_pow_smul Φ (by rw [map_zpow₀, hσπ]) (he i) m, ← zpow_natCast,
    ← zpow_mul]

/-- **Multiples of a decent period.** If `σ` fixes `π`, Newton slopes `s` of `Φ` are computed
by a basis `f` and a period `n` that may be replaced by any multiple: with `b i = n * s i`, the
iterate `Φ ^ (n * m)` acts on `f` by `π ^ (b i * m)` for every `m`. -/
theorem HasNewtonSlopes.exists_basis_iterate_mul (hσπ : σ π = π) {s : ι → ℚ}
    (h : Φ.HasNewtonSlopes π s) :
    ∃ (f : Basis ι L V) (n : ℕ) (b : ι → ℤ), 0 < n ∧ (∀ i, (b i : ℚ) = n * s i) ∧
      ∀ m i, Φ^[n * m] (f i) = π ^ (b i * m) • f i := by
  obtain ⟨f, n, b, hn, hb, hf⟩ := h
  exact ⟨f, n, b, hn, hb, iterate_mul_basis hσπ hf⟩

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
  · rw [hm i, TauCeti.iterate_mul_apply_eq_pow_smul Φ (by rw [map_zpow₀, hσπ]) (he i),
      ← zpow_natCast, ← zpow_mul]

end Coordinates

/-! ### Uniqueness of Newton slopes -/

/-- A slope `x` with `r x = a` equals `q` exactly when `a r' = r r' q`, for `r, r' ≠ 0`. -/
private theorem slope_eq_iff_intCast_mul_eq {a : ℤ} {r r' : ℕ} {x : ℚ} (ha : (a : ℚ) = r * x)
    (hr : r ≠ 0) (hr' : r' ≠ 0) (q : ℚ) :
    x = q ↔ ((a * r' : ℤ) : ℚ) = (r * r' : ℕ) * q := by
  have hrr : ((r * r' : ℕ) : ℚ) ≠ 0 := by positivity
  rw [Int.cast_mul, ha, Int.cast_natCast]
  constructor
  · rintro rfl
    push_cast
    ring
  · intro h
    apply mul_left_cancel₀ hrr
    push_cast at h ⊢
    linear_combination h

variable [Fintype ι] [Fintype κ] {Φ : V →ₛₗ[σ] V} {π : L} {Γ₀ : Type*}
  [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation L Γ₀}

/-- **Uniqueness of Newton slopes.** If `σ` fixes `π ≠ 0` and preserves a valuation `v` with
`v π ≠ 1`, any two tuples of Newton slopes of `Φ` take every value with the same multiplicity. -/
theorem HasNewtonSlopes.card_filter_eq (hv : ∀ x, v (σ x) = v x) (hπ : π ≠ 0) (hvπ : v π ≠ 1)
    (hσπ : σ π = π) {s : ι → ℚ} {t : κ → ℚ} (hs : Φ.HasNewtonSlopes π s)
    (ht : Φ.HasNewtonSlopes π t) (q : ℚ) : #{i | s i = q} = #{j | t j = q} := by
  obtain ⟨e, r, a, hr, ha, he⟩ := hs
  obtain ⟨f, r', a', hr', ha', hf⟩ := ht
  -- Pass to the common period `r * r'`, where both bases diagonalize the same iterate of `Φ`.
  have he' := iterate_mul_basis hσπ he r'
  have hf' := iterate_mul_basis hσπ hf r
  rw [mul_comm r' r] at hf'
  have key (c : ℤ) : #{i | a i * r' = c} = #{j | a' j * r = c} := by
    rw [← finrank_span_setOf_iterate_eq hv hπ hvπ he' c,
      ← finrank_span_setOf_iterate_eq hv hπ hvπ hf' c]
  -- The slope `q` occurs exactly for the exponents `c` with `c = r * r' * q`.
  have hsq (i : ι) := slope_eq_iff_intCast_mul_eq (ha i) hr.ne' hr'.ne' q
  have htq (j : κ) := slope_eq_iff_intCast_mul_eq (ha' j) hr'.ne' hr.ne' q
  rw [Nat.mul_comm r' r] at htq
  by_cases hq : ∃ c : ℤ, (c : ℚ) = (r * r' : ℕ) * q
  · obtain ⟨c, hc⟩ := hq
    have h1 : #{i | s i = q} = #{i | a i * r' = c} :=
      congrArg card (filter_congr fun i _ => by rw [hsq, ← hc, Int.cast_inj])
    have h2 : #{j | t j = q} = #{j | a' j * r = c} :=
      congrArg card (filter_congr fun j _ => by rw [htq, ← hc, Int.cast_inj])
    rw [h1, h2, key]
  · push Not at hq
    rw [card_eq_zero.2 (filter_false_of_mem fun i _ hi => hq _ ((hsq i).1 hi)),
      card_eq_zero.2 (filter_false_of_mem fun j _ hj => hq _ ((htq j).1 hj))]

/-- **Uniqueness of decreasing Newton slopes.** If `σ` fixes `π ≠ 0` and preserves a valuation
`v` with `v π ≠ 1`, then `Φ` has at most one decreasing tuple of Newton slopes. -/
theorem HasNewtonSlopes.eq_of_antitone (hv : ∀ x, v (σ x) = v x) (hπ : π ≠ 0) (hvπ : v π ≠ 1)
    (hσπ : σ π = π) {n : ℕ} {s t : Fin n → ℚ} (hs : Φ.HasNewtonSlopes π s)
    (ht : Φ.HasNewtonSlopes π t) (hs' : Antitone s) (ht' : Antitone t) : s = t := by
  have hm : Multiset.map s univ.val = Multiset.map t univ.val := by
    ext q
    simp_rw [Multiset.count_map, eq_comm (a := q)]
    exact hs.card_filter_eq hv hπ hvπ hσπ ht q
  rw [Fin.univ_val_map, Fin.univ_val_map, Multiset.coe_eq_coe] at hm
  exact List.ofFn_injective (hm.eq_of_sortedGE hs'.sortedGE_ofFn ht'.sortedGE_ofFn)

/-! ### Denominators of Newton slopes -/

section Denominators

variable {e : Basis ι L V} {r : ℕ} {a : ι → ℤ}

omit [Fintype ι] in
/-- Let `σ` preserve a valuation `v` with `v π ≠ 1`, and let `π ≠ 0`. If `Φ ^ r` is diagonal on
`e` with entries `π ^ a i`, then the matrix of `Φ` has no entry linking basis vectors with
different exponents. -/
theorem basis_toMatrix_comp_eq_zero_of_iterate_eq [Finite ι] (hv : ∀ x, v (σ x) = v x)
    (hπ : π ≠ 0) (hvπ : v π ≠ 1) (he : ∀ i, Φ^[r] (e i) = π ^ a i • e i) {j k : ι}
    (hjk : a j ≠ a k) : e.toMatrix (Φ ∘ e) j k = 0 := by
  have hx : Φ^[r] (Φ (e k)) = σ (π ^ a k) • Φ (e k) := by
    rw [← iterate_succ_apply, iterate_succ_apply', he, map_smulₛₗ]
  rw [Basis.toMatrix_apply, Function.comp_apply]
  exact repr_eq_zero_of_iterate_eq_smul hv hπ hvπ he (by rw [hv, map_zpow₀]) hx hjk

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
  TauCeti.forall_exists_int_card_mul_eq_iff_forall_den_dvd.1 (hs.exists_int_card_mul_eq hv hπ) q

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
