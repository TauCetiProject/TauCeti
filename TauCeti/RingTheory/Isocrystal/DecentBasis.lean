/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.RingTheory.Valuation.Discrete.Basic
public import TauCeti.Algebra.Group.Hom.TwistedNorm
public import TauCeti.RingTheory.Isocrystal.NewtonVector
public import TauCeti.RingTheory.Isocrystal.StandardBlock
import Mathlib.Data.List.Sort
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Algebra.Module.LinearMap.Iterate
import TauCeti.Data.Matrix.Mul
import TauCeti.Data.Rat.NumDenDvd
import TauCeti.GroupTheory.GroupAction.Hom
import TauCeti.RingTheory.WittVector.FractionRing

/-!
# Newton slopes of a decent basis

Let `L` be a field with a ring endomorphism `σ`, let `π ∈ L` be fixed by `σ`, and let
`Φ : V → V` be a `σ`-semilinear map of `L`-vector spaces. A tuple `s : ι → ℚ` is a tuple of
*Newton slopes* of `Φ` (`LinearMap.HasNewtonSlopes Φ π s`) if there are a basis `e` of `V` and a
positive integer `r` such that `Φ ^ r (e i) = π ^ (r * s i) • e i` for every `i`; in particular
every `r * s i` is an integer. For an isocrystal, a basis of this kind is a *decent* basis: in it
the `r`-fold Frobenius norm of the matrix of `Φ` is the diagonal matrix of the `π ^ (r * s i)`.

In the motivating case `L` is the completion of the maximal unramified extension of a
nonarchimedean local field, `π` is a uniformizer and `σ` is the arithmetic Frobenius. Over an
algebraically closed residue field every isocrystal has such a basis, by the Dieudonné–Manin
classification, and its slopes are the Newton slopes of the isocrystal. This file proves that
they are determined by `Φ`, whichever decent basis computes them, as soon as `σ` preserves a
valuation `v` with `v π ≠ 1`, and that they form a Newton vector when `π` is a uniformizer of a
discrete valuation:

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
* `LinearMap.twistedNorm_toMatrix_eq_diagonal`: in a basis `e` on which `Φ ^ r` is diagonal,
  the `r`-fold Frobenius norm of the matrix `e.toMatrix (Φ ∘ e)` of `Φ` is diagonal.
* `LinearMap.HasNewtonSlopes.isNewtonVector`: a decreasing tuple of Newton slopes is a
  `TauCeti.IsNewtonVector`.
* `LinearMap.HasNewtonSlopes.of_linearEquiv`: Newton slopes are invariant under isomorphisms of
  semilinear maps, such as `σ`-conjugation of the matrix of `Φ`.
* `LinearMap.HasNewtonSlopes.comp_equiv`: Newton slopes can be reindexed, for instance sorted.

For instance the standard block `D(s, r)` has the constant Newton slopes `s / r`
(`TauCeti.hasNewtonSlopes_standardBlockFrobenius`), and over the fraction field of the Witt
vectors of a perfect field `k`, the rank-one isocrystal `WittVector.StandardOneDimIsocrystal p k m`
has the single Newton slope `m` and no other
(`WittVector.hasNewtonSlopes_standardOneDimIsocrystal_iff`).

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

section Coordinates

/-! ### Coordinates in a basis on which an iterate of `Φ` is diagonal -/

variable {Φ : V →ₛₗ[σ] V} {π : L} {e : Basis ι L V} {r : ℕ} {a : ι → ℤ}

/-- If `Φ ^ r` is diagonal on `e` with entries `π ^ a i`, then it acts on coordinates by `σ ^ r`
followed by multiplication by `π ^ a i`. -/
private theorem repr_iterate [Finite ι] (he : ∀ i, Φ^[r] (e i) = π ^ a i • e i) (x : V) (i : ι) :
    e.repr (Φ^[r] x) i = σ^[r] (e.repr x i) * π ^ a i := by
  have := Fintype.ofFinite ι
  conv_lhs => rw [← e.sum_repr x]
  rw [TauCeti.iterate_map_sum, map_sum, Finsupp.finsetSum_apply, sum_eq_single i]
  · simp [TauCeti.iterate_map_smulₛₗ, he, smul_smul]
  · intro j _ hj
    simp [TauCeti.iterate_map_smulₛₗ, he, smul_smul, hj]
  · simp

variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation L Γ₀}

/-- A vector with `Φ ^ r x = π ^ c • x` has no coordinate at a basis vector `e i` on which
`Φ ^ r` acts by a different power `π ^ a i`: in coordinates, `σ ^ r (xᵢ) π ^ a i = π ^ c xᵢ`,
and the valuations of the two sides differ unless `xᵢ = 0`. -/
private theorem repr_eq_zero_of_iterate_eq [Finite ι] (hv : ∀ x, v (σ x) = v x) (hπ : π ≠ 0)
    (hvπ : v π ≠ 1) (he : ∀ i, Φ^[r] (e i) = π ^ a i • e i) {c : ℤ} {x : V}
    (hx : Φ^[r] x = π ^ c • x) {i : ι} (hi : a i ≠ c) : e.repr x i = 0 := by
  have h := repr_iterate he x i
  rw [hx, map_smul, Finsupp.smul_apply, smul_eq_mul] at h
  by_contra hxi
  apply hi
  have hv' := congrArg v h
  have hvσ : v (σ^[r] (e.repr x i)) = v (e.repr x i) := congrFun (iterate_invariant (funext hv) _) _
  rw [map_mul, map_mul, hvσ, map_zpow₀, map_zpow₀, mul_comm] at hv'
  exact zpow_right_injective₀ (pos_iff_ne_zero.2 ((map_ne_zero v).2 hπ)) hvπ
    (mul_left_cancel₀ ((map_ne_zero v).2 hxi) hv'.symm)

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
private theorem iterate_mul_basis (hπ : π ≠ 0) (hσπ : σ π = π)
    (he : ∀ i, Φ^[r] (e i) = π ^ a i • e i) (m : ℕ) (i : ι) :
    Φ^[r * m] (e i) = π ^ (a i * m) • e i := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hσa : σ (π ^ a i) = π ^ a i := by rw [map_zpow₀, hσπ]
    rw [Nat.mul_succ, iterate_add_apply, he, TauCeti.iterate_map_smulₛₗ, iterate_fixed hσa, ih,
      smul_smul, ← zpow_add₀ hπ]
    congr 2
    push_cast
    ring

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
  have he' := iterate_mul_basis hπ hσπ he r'
  have hf' := iterate_mul_basis hπ hσπ hf r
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

/-- The coordinates of `Φ y` in the basis `e` are the matrix `e.toMatrix (Φ ∘ e)` of `Φ` applied
to `σ` of the coordinates of `y`. -/
theorem repr_apply_eq_sum_toMatrix (y : V) (j : ι) :
    e.repr (Φ y) j = ∑ k, e.toMatrix (Φ ∘ e) j k * σ (e.repr y k) := by
  conv_lhs => rw [← e.sum_repr y]
  simp only [map_sum, map_smulₛₗ, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul,
    RingHom.id_apply, Basis.toMatrix_apply, Function.comp_apply, mul_comm]

/-- The columns of the `n`-fold Frobenius norm `A σ(A) ⋯ σⁿ⁻¹(A)` of the matrix
`A = e.toMatrix (Φ ∘ e)` of `Φ` are the coordinates of `Φ ^ n (e i)`. -/
theorem repr_iterate_eq_twistedNorm [DecidableEq ι] (n : ℕ) (i j : ι) :
    e.repr (Φ^[n] (e i)) j =
      MonoidHom.twistedNorm (σ.mapMatrix : Matrix ι ι L →+* Matrix ι ι L).toMonoidHom n
        (e.toMatrix (Φ ∘ e)) j i := by
  induction n generalizing j with
  | zero => simp [Finsupp.single_apply, Matrix.one_apply, eq_comm]
  | succ n ih =>
    rw [iterate_succ_apply', repr_apply_eq_sum_toMatrix, MonoidHom.twistedNorm_succ,
      Matrix.mul_apply]
    simp [ih]

/-- If `Φ ^ r` is diagonal on the basis `e` with entries `d i`, then the `r`-fold Frobenius norm
`A σ(A) ⋯ σʳ⁻¹(A)` of the matrix `A = e.toMatrix (Φ ∘ e)` of `Φ` is the diagonal matrix of the
`d i`. -/
theorem twistedNorm_toMatrix_eq_diagonal [DecidableEq ι] {d : ι → L}
    (he : ∀ i, Φ^[r] (e i) = d i • e i) :
    MonoidHom.twistedNorm (σ.mapMatrix : Matrix ι ι L →+* Matrix ι ι L).toMonoidHom r
      (e.toMatrix (Φ ∘ e)) = Matrix.diagonal d := by
  ext j i
  rw [← repr_iterate_eq_twistedNorm, he, map_smul, Finsupp.smul_apply, e.repr_self,
    Matrix.diagonal_apply, Finsupp.single_apply, smul_eq_mul]
  split_ifs with h₁ h₂ h₂ <;> simp_all

omit [Fintype ι] in
/-- If `Φ ^ r` is diagonal on `e` with distinct entries for distinct exponents, the matrix of
`Φ` has no entry linking basis vectors with different exponents. -/
private theorem toMatrix_comp_eq_zero [Finite ι] (hv : ∀ x, v (σ x) = v x) (hπ : π ≠ 0)
    (hvπ : v π ≠ 1) (hσπ : σ π = π) (he : ∀ i, Φ^[r] (e i) = π ^ a i • e i) {j k : ι}
    (hjk : a j ≠ a k) : e.toMatrix (Φ ∘ e) j k = 0 := by
  have hx : Φ^[r] (Φ (e k)) = π ^ a k • Φ (e k) := by
    rw [← iterate_succ_apply, iterate_succ_apply', he, map_smulₛₗ, map_zpow₀, hσπ]
  rw [Basis.toMatrix_apply, Function.comp_apply]
  exact repr_eq_zero_of_iterate_eq hv hπ hvπ he hx hjk

/-- The determinant of the block of the matrix of `Φ` on the basis vectors with exponent `c`
has `r`-fold Frobenius norm `π ^ (c m)`, where `m` is the number of these basis vectors. -/
private theorem twistedNorm_det_submatrix [DecidableEq ι] (hv : ∀ x, v (σ x) = v x) (hπ : π ≠ 0)
    (hvπ : v π ≠ 1) (hσπ : σ π = π) (he : ∀ i, Φ^[r] (e i) = π ^ a i • e i) (c : ℤ) :
    MonoidHom.twistedNorm (σ : L →* L) r
      ((e.toMatrix (Φ ∘ e)).submatrix (Subtype.val : {j // a j = c} → ι) Subtype.val).det =
      π ^ (c * #{i | a i = c}) := by
  set A := e.toMatrix (Φ ∘ e)
  have hA : ∀ j k, a j ≠ a k → A j k = 0 := fun j k hjk =>
    toMatrix_comp_eq_zero hv hπ hvπ hσπ he hjk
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

/-- **Denominators of Newton slopes.** If `σ` fixes a uniformizer `π` of a rank-one discrete
valuation `v` which it preserves, then a Newton slope `λ` of `Φ` occurring with multiplicity `m`
satisfies `m λ ∈ ℤ`. Thus the slope `1 / 2` cannot occur only once. -/
theorem HasNewtonSlopes.exists_int_card_mul_eq [v.IsRankOneDiscrete] (hv : ∀ x, v (σ x) = v x)
    (hπ : v.IsUniformizer π) (hσπ : σ π = π) {s : ι → ℚ} (hs : Φ.HasNewtonSlopes π s) (i : ι) :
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
  have hd := twistedNorm_det_submatrix hv hπ0 hvπ hσπ he (a i)
  rw [MonoidHom.twistedNorm_eq_prod_iterate, MonoidHom.coe_ofClass] at hd
  -- Valuations: `v d ^ r = v π ^ (a i * m)`.
  have hvd : v d ^ r = v π ^ (a i * m) := by
    have := congrArg v hd
    rw [map_prod, map_zpow₀] at this
    rw [← this]
    calc v d ^ r = ∏ _n ∈ Finset.range r, v d := by rw [prod_const, card_range]
      _ = _ := prod_congr rfl fun n _ => (congrFun (iterate_invariant (funext hv) n) d).symm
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

/-- **Denominators of Newton slopes.** If `σ` fixes a uniformizer `π` of a rank-one discrete
valuation `v` which it preserves, then the denominator of every rational `q` divides the
multiplicity of `q` among the Newton slopes of `Φ`. -/
theorem HasNewtonSlopes.den_dvd_card_filter [v.IsRankOneDiscrete] (hv : ∀ x, v (σ x) = v x)
    (hπ : v.IsUniformizer π) (hσπ : σ π = π) {s : ι → ℚ} (hs : Φ.HasNewtonSlopes π s) (q : ℚ) :
    q.den ∣ #{i | s i = q} := by
  by_cases h : ∃ i, s i = q
  · obtain ⟨i, rfl⟩ := h
    obtain ⟨z, hz⟩ := hs.exists_int_card_mul_eq hv hπ hσπ i
    refine Int.natCast_dvd_natCast.1 ((Rat.den_dvd_iff_exists_mul_intCast_eq _ _).2 ⟨z, ?_⟩)
    rw [Int.cast_natCast, mul_comm, hz]
  · push Not at h
    rw [filter_false_of_mem fun i _ => h i, card_empty]
    exact dvd_zero _

/-- **Newton slopes form a Newton vector.** If `σ` fixes a uniformizer `π` of a rank-one discrete
valuation which it preserves, then a decreasing tuple of Newton slopes of `Φ` is a Newton
vector: a slope `λ` of multiplicity `m` has `m λ ∈ ℤ`. -/
theorem HasNewtonSlopes.isNewtonVector [v.IsRankOneDiscrete] (hv : ∀ x, v (σ x) = v x)
    (hπ : v.IsUniformizer π) (hσπ : σ π = π) {n : ℕ} {s : Fin n → ℚ}
    (hs : Φ.HasNewtonSlopes π s) (hs' : Antitone s) : TauCeti.IsNewtonVector s :=
  ⟨hs', hs.exists_int_card_mul_eq hv hπ hσπ⟩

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

open scoped Isocrystal

namespace WittVector

variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]

/-- Over the fraction field of the Witt vectors of a perfect field, the rank-one isocrystal
`StandardOneDimIsocrystal p k m`, with Frobenius `p ^ m • φ`, has the single Newton slope `m`, and
no other Newton slope. In particular `StandardOneDimIsocrystal p k m` does not have the slope
`1 / 2`. -/
theorem hasNewtonSlopes_standardOneDimIsocrystal_iff (m : ℤ) (s : ℚ) :
    (Isocrystal.frobenius p k (V := StandardOneDimIsocrystal p k m)).toLinearMap.HasNewtonSlopes
      (p : K(p, k)) (fun _ : Fin 1 => s) ↔ s = m := by
  -- Transport the slope `m / 1` of the standard block `D(m, 1)`, which is identified with
  -- `StandardOneDimIsocrystal p k m` by its only coordinate.
  have hm : (Isocrystal.frobenius p k
      (V := StandardOneDimIsocrystal p k m)).toLinearMap.HasNewtonSlopes (p : K(p, k))
        (fun _ : Fin 1 => (m : ℚ)) := by
    have h := TauCeti.hasNewtonSlopes_standardBlockFrobenius
      (σ := FractionRing.frobenius p k) (map_natCast _ p) m 1
    simp only [Nat.cast_one, div_one] at h
    exact h.of_linearEquiv (LinearEquiv.funUnique (Fin 1) K(p, k) K(p, k))
      fun x => TauCeti.standardBlockFrobenius_one_apply_zero_eq_frobenius p k m x
  refine ⟨fun h => ?_, fun h => h ▸ hm⟩
  have hπ := FractionRing.isUniformizer_natCast p k
  have := h.card_filter_eq (FractionRing.valuation_frobenius p k) hπ.ne_zero hπ.val_lt_one.ne
    (map_natCast _ p) hm s
  by_contra hs
  simp [Ne.symm hs] at this

end WittVector
