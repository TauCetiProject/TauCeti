/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.RingTheory.Valuation.Basic
public import TauCeti.RingTheory.Isocrystal.DecentBasis
import TauCeti.Algebra.Module.LinearMap.Iterate
import TauCeti.Algebra.Order.ToIntervalMod
import TauCeti.GroupTheory.GroupAction.Hom
import TauCeti.LinearAlgebra.Basis.Span.Extend
import TauCeti.LinearAlgebra.Finsupp.SupportMinimal
import TauCeti.LinearAlgebra.LinearIndependent.SpanEq
import TauCeti.LinearAlgebra.LinearMap.FixedPoints
import TauCeti.LinearAlgebra.TensorProduct.Map
import TauCeti.Order.Monotone.FiberCard
import TauCeti.Order.SupIndep
import TauCeti.RingTheory.Valuation.Basic
import TauCeti.RingTheory.Valuation.ZPow

/-!
# Slope spaces of a semilinear endomorphism

Let `L` be a field with a ring endomorphism `σ`, let `π ∈ L`, and let `Φ : V → V` be a
`σ`-semilinear map of `L`-vector spaces, not necessarily finite-dimensional. For `q ∈ ℚ` the *slope
space* `Φ.slopeSpace π q` is the span of the vectors `x` with `Φ ^ r x = π ^ (r q) • x` for some
`r > 0` with `r q ∈ ℤ`. For an isocrystal over a complete discretely valued field with algebraically
closed residue field it is the largest subobject which is isoclinic of slope `q`, in the
normalization in which `Φ = π σ` on `L` has slope `1`.

Slope spaces are functorial. If `σ` fixes `π ≠ 0`, slopes add under bilinear maps compatible with
the semilinear endomorphisms. In particular, the slope spaces of a multiplicative semilinear
endomorphism of an algebra which preserves `1` are then the pieces of a grading by `ℚ` as soon as
they are independent and span.

If `σ` preserves a valuation `v`, and `v π` is neither `0` nor `1`, then the slope spaces are
independent. For simplicity let `σ` fix `π`. Suppose that `Φ ^ N` multiplies a vector `y` by
`π ^ (N q)` and each member `x i` of a linearly independent family by `π ^ (N s i)`, and that
`y = ∑ c i • x i`. Comparing coefficients gives `σ ^ N (c i) π ^ (N s i) = π ^ (N q) c i`, and
taking valuations gives `s i = q` or `c i = 0`. No basis on which a single iterate of `Φ` is
diagonal is needed, so this also applies to infinite-dimensional spaces, such as the coordinate ring
of an affine group.

## Main definitions

* `LinearMap.slopeSpace Φ π q`: the slope space of slope `q`.

## Main results

* `LinearMap.slopeSpace_zero`: the slope space of slope `0` is spanned by the periodic vectors of
  `Φ`, and does not depend on `π`.
* `LinearMap.exists_basis_iterate_eq_of_iSup_slopeSpace_eq_top`: if the slope spaces of `Φ` span,
  there is a basis of vectors `x` with `Φ ^ r x = π ^ c • x`, for `r > 0` and `c` depending on `x`.
* `LinearMap.slopeSpace_zero_eq_span_fixedPoints`: if `σ` has elements of every period, then the
  slope space of slope `0` is spanned by the fixed vectors.
* `LinearMap.map_mem_slopeSpaceₛₗ`, `LinearMap.map_mem_slopeSpace`: maps that intertwine two
  semilinear endomorphisms preserve slopes.
* `LinearMap.eq_mul_of_iterate_eq_zpow_smul`: if `Φ` shifts a filtration by `q`, then `q` is the
  slope of every eigenvector of an iterate of `Φ` that lies in some but not all steps.
* `LinearMap.apply_apply_mem_slopeSpace_add`: if `σ` fixes `π ≠ 0`, slopes add under bilinear maps.
* `LinearMap.slopeSpace_tensorProductMap`: if `σ` fixes `π ≠ 0` and the slope spaces of `Ψ` span,
  the slope spaces of `Φ ⊗ Ψ` are the sums of the tensor products of those of `Φ` and `Ψ`.
* `LinearMap.gradedMonoid_slopeSpace`: if `σ` fixes `π ≠ 0`, the slope spaces of a multiplicative
  semilinear endomorphism of an algebra multiply like the pieces of a grading by `ℚ`.
* `LinearMap.iSup_slopeSpace_eq_top_of_injective`: if `σ` fixes `π` and the slope spaces of `Φ`
  span, then so do those of every subobject.
* `LinearMap.exists_hasNewtonSlopes_of_iSup_slopeSpace_eq_top`: if `σ` fixes `π` and the slope
  spaces of `Φ` span a finite-dimensional space, then `Φ` has Newton slopes.
* `LinearEquiv.map_slopeSpaceₛₗ_of_semiconj`, `LinearEquiv.map_slopeSpace_of_semiconj`: isomorphisms
  map slope spaces onto slope spaces.
* `LinearMap.not_isOfFinOrder_of_iSupIndep_slopeSpace`: if the slope spaces with respect to a unit
  `π` are independent, and `Φ` fixes a nonzero vector, then `π` has infinite order.

The following assume that `σ` preserves a valuation `v` with `v π` neither `0` nor `1`.

* `LinearMap.iSupIndep_slopeSpace`: the slope spaces are independent.
* `LinearMap.isInternal_slopeSpace`: if the slope spaces span, `V` is their internal direct sum.
* `LinearMap.slopeSpace_eq_span_image`: the slope spaces in terms of a decent basis.
* `LinearMap.HasNewtonSlopes.finrank_slopeSpace`: the dimension of a slope space is the
  multiplicity of the slope.
* `LinearMap.HasNewtonSlopes.slopeSpace_eq_top_iff`: one slope space is everything exactly when all
  Newton slopes are equal to that slope.
* `LinearMap.HasNewtonSlopes.card_filter_eq`: two tuples of Newton slopes of `Φ` have the same
  multiplicities.
* `LinearMap.HasNewtonSlopes.of_forall_mem_slopeSpace`: if `Φ` has Newton slopes, then the slopes of
  any basis of vectors with a slope are Newton slopes.
* `LinearMap.HasNewtonSlopes.eq_of_antitone`: two decreasing tuples of Newton slopes are equal.

## References

* R. E. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), §3.
* M. Demazure, *Lectures on p-divisible groups*, Lecture Notes in Math. 302, Springer, 1972,
  Chapter IV.
-/

public section

open Function Module

namespace LinearMap

section AddCommMonoid

variable {L V W : Type*} [Field L] [AddCommMonoid V] [Module L V] [AddCommMonoid W] [Module L W]
  {σ : L →+* L} {Φ : V →ₛₗ[σ] V} {π : L} {q q' : ℚ}

/-- The **slope space** of slope `q` of a `σ`-semilinear endomorphism `Φ` with respect to `π`: the
span of the vectors `x` with `Φ ^ r x = π ^ (r q) • x` for some `r > 0` such that `r q` is an
integer. -/
def slopeSpace (Φ : V →ₛₗ[σ] V) (π : L) (q : ℚ) : Submodule L V :=
  Submodule.span L {x | ∃ (r : ℕ) (a : ℤ), 0 < r ∧ (a : ℚ) = r * q ∧ Φ^[r] x = π ^ a • x}

/-- The slope space of slope `q` is the span of the vectors `x` with `Φ ^ r x = π ^ (r q) • x` for
some `r > 0`. -/
theorem slopeSpace_def (Φ : V →ₛₗ[σ] V) (π : L) (q : ℚ) : slopeSpace Φ π q =
    Submodule.span L {x | ∃ (r : ℕ) (a : ℤ), 0 < r ∧ (a : ℚ) = r * q ∧ Φ^[r] x = π ^ a • x} :=
  (rfl)

/-- A vector with `Φ ^ r x = π ^ a • x`, where `r > 0` and `a = r q`, has slope `q`. -/
theorem mem_slopeSpace_of_iterate_eq {r : ℕ} {a : ℤ} {x : V} (hr : 0 < r) (ha : (a : ℚ) = r * q)
    (hx : Φ^[r] x = π ^ a • x) : x ∈ Φ.slopeSpace π q :=
  Submodule.subset_span ⟨r, a, hr, ha, hx⟩

/-- The slope space of slope `0` is the span of the vectors `x` with `Φ ^ r x = x` for some `r > 0`.
In particular it does not depend on `π`. -/
theorem slopeSpace_zero (Φ : V →ₛₗ[σ] V) (π : L) :
    Φ.slopeSpace π 0 = Submodule.span L (periodicPts Φ) := by
  rw [slopeSpace_def]
  congr 1
  ext x
  simp [mem_periodicPts, IsPeriodicPt, IsFixedPt]

/-- A vector with `Φ x = π ^ m • x` has slope `m`. -/
theorem mem_slopeSpace_intCast_of_apply_eq {m : ℤ} {x : V} (hx : Φ x = π ^ m • x) :
    x ∈ Φ.slopeSpace π m :=
  mem_slopeSpace_of_iterate_eq (r := 1) (a := m) one_pos (by simp) (by simpa using hx)

/-- A vector fixed by `Φ` has slope `0`. -/
theorem mem_slopeSpace_zero_of_apply_eq {x : V} (hx : Φ x = x) : x ∈ Φ.slopeSpace π 0 := by
  simpa using mem_slopeSpace_intCast_of_apply_eq (π := π) (m := 0) (by simpa using hx)

/-- The slope space of slope `q` lies in a subspace `U` as soon as `U` contains its generators. -/
theorem slopeSpace_le_iff {U : Submodule L V} : Φ.slopeSpace π q ≤ U ↔
    ∀ (r : ℕ) (a : ℤ) (x : V), 0 < r → (a : ℚ) = r * q → Φ^[r] x = π ^ a • x → x ∈ U :=
  Submodule.span_le.trans
    ⟨fun h r a _ hr ha hx ↦ h ⟨r, a, hr, ha, hx⟩, fun h x ⟨r, a, hr, ha, hx⟩ ↦ h r a x hr ha hx⟩

/-- **Slopes from a filtration.** Let `F` be a decreasing family of subsets of `V` indexed by `ℚ`,
such that `π • x ∈ F (t + 1)` if and only if `x ∈ F t`, and `Φ x ∈ F (t + q)` if and only if
`x ∈ F t`. If a vector `x` lies in some but not all members of `F` and satisfies
`Φ ^ r x = π ^ a • x`, then `a = r * q`. So if every nonzero vector lies in some but not all
members, `q` is the only possible slope of `Φ`. The members need not be stable under addition. -/
theorem eq_mul_of_iterate_eq_zpow_smul {F : ℚ → Set V} (hF : Antitone F)
    (hπF : ∀ t x, π • x ∈ F (t + 1) ↔ x ∈ F t) (hΦF : ∀ t x, Φ x ∈ F (t + q) ↔ x ∈ F t) {x : V}
    (hx : ∃ t, x ∈ F t) (hx' : ∃ t, x ∉ F t) {r : ℕ} {a : ℤ} (h : Φ^[r] x = π ^ a • x) :
    (a : ℚ) = r * q := by
  -- The property `x ∈ F t` of `t` is antitone and not constant, so it has no nonzero period.
  have hper {d : ℚ} (hd : ∀ t, x ∈ F (t + d) ↔ x ∈ F t) : d = 0 := by
    obtain ⟨t, ht⟩ := hx
    obtain ⟨t', ht'⟩ := hx'
    by_contra hd₀
    have hP : Periodic (x ∈ F ·) d := fun t ↦ propext (hd t)
    exact ht' ((hP.apply_eq_of_antitone (fun _ _ h h' ↦ hF h h') hd₀ t t').mp ht)
  have hπ : π ≠ 0 := by
    rintro rfl
    -- otherwise `x ∈ F (t + 1)` and `x ∈ F t` are both equivalent to `0 ∈ F (t + 1)`
    refine one_ne_zero (hper fun t ↦ ?_)
    rw [← hπF t x, ← hπF (t + 1) x, zero_smul, ← hπF (t + 1) 0, smul_zero]
  have hstep (t : ℚ) (m : ℤ) : π ^ (m + 1) • x ∈ F (t + (m + 1 : ℤ)) ↔ π ^ m • x ∈ F (t + m) := by
    have ht : t + (m + 1 : ℤ) = t + m + 1 := by push_cast; ring
    rw [zpow_add_one₀ hπ, mul_comm (π ^ m) π, mul_smul, ht, hπF]
  have hπF' (t : ℚ) (a : ℤ) : π ^ a • x ∈ F (t + a) ↔ x ∈ F t := by
    induction a with
    | zero => simp
    | succ n ih => exact (hstep t n).trans ih
    | pred n ih => exact (hstep t (-n - 1)).symm.trans (by rwa [sub_add_cancel])
  have hΦF' (t : ℚ) (r : ℕ) : Φ^[r] x ∈ F (t + r * q) ↔ x ∈ F t := by
    induction r with
    | zero => simp
    | succ r ih =>
      have ht : t + (r + 1 : ℕ) * q = t + r * q + q := by push_cast; ring
      rw [iterate_succ_apply', ht, hΦF, ih]
  refine (sub_eq_zero.1 (hper fun t ↦ ?_)).symm
  have ht : t + (r * q - a) + a = t + r * q := by ring
  rw [← hπF' _ a, ← h, ht, hΦF']

/-- The slope spaces of `Φ` together span the span of the vectors `x` with `Φ ^ r x = π ^ c • x`
for some `r > 0` and `c ∈ ℤ`. -/
theorem iSup_slopeSpace (Φ : V →ₛₗ[σ] V) (π : L) : ⨆ q, Φ.slopeSpace π q =
    Submodule.span L {x | ∃ (r : ℕ) (c : ℤ), 0 < r ∧ Φ^[r] x = π ^ c • x} := by
  refine le_antisymm (iSup_le fun q ↦ Submodule.span_mono fun x ⟨r, a, hr, _, hx⟩ ↦
    ⟨r, a, hr, hx⟩) (Submodule.span_le.2 fun x ⟨r, c, hr, hx⟩ ↦ ?_)
  exact Submodule.mem_iSup_of_mem (c / r : ℚ)
    (mem_slopeSpace_of_iterate_eq hr (by field_simp) hx)

/-- If the slope spaces of `Φ` span `V`, then `V` has a basis of vectors `x` with
`Φ ^ r x = π ^ c • x`, for some `r > 0` and `c ∈ ℤ` which depend on `x`. Its index type may be that
of any given basis `e`. -/
theorem exists_basis_iterate_eq_of_iSup_slopeSpace_eq_top {ι : Type*} (e : Basis ι L V)
    (h : ⨆ q, Φ.slopeSpace π q = ⊤) :
    ∃ e' : Basis ι L V, ∀ i, ∃ (r : ℕ) (c : ℤ), 0 < r ∧ Φ^[r] (e' i) = π ^ c • e' i :=
  e.exists_forall_mem_of_span_eq_top ((iSup_slopeSpace Φ π).symm.trans h)

/-! ### Functoriality -/

section Map

variable {L' W' : Type*} [Field L'] [AddCommMonoid W'] [Module L' W'] {σ' : L' →+* L'}
  {τ : L →+* L'} {Ψ : W' →ₛₗ[σ'] W'}

/-- **Slope spaces are functorial.** A semilinear map `f` along `τ : L → L'` that intertwines `Φ`
and `Ψ` maps vectors of slope `q` with respect to `π` to vectors of slope `q` with respect to
`τ π`. -/
theorem map_mem_slopeSpaceₛₗ (f : V →ₛₗ[τ] W') (hf : Semiconj f Φ Ψ) {x : V}
    (hx : x ∈ Φ.slopeSpace π q) : f x ∈ Ψ.slopeSpace (τ π) q := by
  suffices h : Φ.slopeSpace π q ≤ (Ψ.slopeSpace (τ π) q).comap f from h hx
  refine slopeSpace_le_iff.2 fun r a y hr ha hy ↦ mem_slopeSpace_of_iterate_eq hr ha ?_
  rw [← hf.iterate_right r y, hy, map_smulₛₗ, map_zpow₀]

/-- A linear map that intertwines `Φ` and `Ψ` maps the slope spaces of `Φ` to those of `Ψ`. -/
theorem map_mem_slopeSpace {Ψ : W →ₛₗ[σ] W} (f : V →ₗ[L] W) (hf : Semiconj f Φ Ψ) {x : V}
    (hx : x ∈ Φ.slopeSpace π q) : f x ∈ Ψ.slopeSpace π q :=
  map_mem_slopeSpaceₛₗ f hf hx

/-- A semilinear equivalence `e` along `τ : L → L'` that intertwines `Φ` and `Ψ` maps the slope
spaces of `Φ` with respect to `π` onto those of `Ψ` with respect to `τ π`. -/
theorem _root_.LinearEquiv.map_slopeSpaceₛₗ_of_semiconj {τ' : L' →+* L} [RingHomInvPair τ τ']
    [RingHomInvPair τ' τ] (e : V ≃ₛₗ[τ] W') (he : Semiconj e Φ Ψ) (q : ℚ) :
    (Φ.slopeSpace π q).map (e : V →ₛₗ[τ] W') = Ψ.slopeSpace (τ π) q := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun _ hx ↦
    map_mem_slopeSpaceₛₗ (e : V →ₛₗ[τ] W') he hx) fun y hy ↦ ⟨e.symm y, ?_, e.apply_symm_apply y⟩
  have h := map_mem_slopeSpaceₛₗ (e.symm : W' →ₛₗ[τ'] V)
    (he.inverse_left e.left_inv e.right_inv) hy
  rwa [RingHomInvPair.comp_apply_eq] at h

/-- A linear equivalence that intertwines `Φ` and `Ψ` maps the slope spaces of `Φ` onto those of
`Ψ`. -/
theorem _root_.LinearEquiv.map_slopeSpace_of_semiconj {Ψ : W →ₛₗ[σ] W} (e : V ≃ₗ[L] W)
    (he : Semiconj e Φ Ψ) (q : ℚ) :
    (Φ.slopeSpace π q).map (e : V →ₗ[L] W) = Ψ.slopeSpace π q :=
  e.map_slopeSpaceₛₗ_of_semiconj he q

/-- If `σ` fixes `π`, then `Φ` preserves its slope spaces. -/
theorem apply_mem_slopeSpace (hσπ : σ π = π) {x : V} (hx : x ∈ Φ.slopeSpace π q) :
    Φ x ∈ Φ.slopeSpace π q := by
  simpa only [hσπ] using map_mem_slopeSpaceₛₗ Φ (fun _ ↦ rfl) hx

/-- If the images of maps `f i : M i → V` that intertwine `Θ i` and `Φ` span `V`, and the slope
spaces of each `Θ i` span `M i`, then the slope spaces of `Φ` span `V`. -/
theorem iSup_slopeSpace_eq_top_of_iSup_range {ι : Type*} {M : ι → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module L (M i)] {Θ : ∀ i, M i →ₛₗ[σ] M i}
    (f : ∀ i, M i →ₗ[L] V) (hf : ∀ i, Semiconj (f i) (Θ i) Φ) (hrange : ⨆ i, range (f i) = ⊤)
    (hΘ : ∀ i, ⨆ q, (Θ i).slopeSpace π q = ⊤) : ⨆ q, Φ.slopeSpace π q = ⊤ := by
  refine eq_top_iff.2 (hrange ▸ iSup_le fun i ↦ ?_)
  rw [range_eq_map, ← hΘ i, Submodule.map_iSup]
  exact iSup_mono fun q ↦ Submodule.map_le_iff_le_comap.2 fun x hx ↦ map_mem_slopeSpace _ (hf i) hx

end Map

/-! ### Products -/

section Bilinear

/-- If `σ` fixes `π`, an equation `Φ ^ r x = π ^ (r q) • x` persists for every multiple of `r`. -/
private theorem exists_iterate_eq_zpow_smul_of_dvd (hσπ : σ π = π) {r n : ℕ} {a : ℤ}
    {x : V} (hrn : r ∣ n) (ha : (a : ℚ) = r * q) (hx : Φ^[r] x = π ^ a • x) :
    ∃ c : ℤ, (c : ℚ) = n * q ∧ Φ^[n] x = π ^ c • x := by
  obtain ⟨m, rfl⟩ := hrn
  exact ⟨a * m, by push_cast; rw [ha]; ring, iterate_mul_apply_eq_zpow_smul hσπ hx m⟩

variable {U : Type*} [AddCommMonoid U] [Module L U] {Ψ : W →ₛₗ[σ] W} {Θ : U →ₛₗ[σ] U}

/-- **Slopes add under bilinear maps.** If `σ` fixes `π ≠ 0` and a bilinear map `B` satisfies
`B (Φ x) (Ψ y) = Θ (B x y)`, then it maps a vector of slope `q` and a vector of slope `q'` to a
vector of slope `q + q'`. -/
theorem apply_apply_mem_slopeSpace_add (hσπ : σ π = π) (hπ : π ≠ 0) (B : V →ₗ[L] W →ₗ[L] U)
    (hB : ∀ x y, B (Φ x) (Ψ y) = Θ (B x y)) {x : V} {y : W} (hx : x ∈ Φ.slopeSpace π q)
    (hy : y ∈ Ψ.slopeSpace π q') : B x y ∈ Θ.slopeSpace π (q + q') := by
  suffices h : Submodule.map₂ B (Φ.slopeSpace π q) (Ψ.slopeSpace π q') ≤
      Θ.slopeSpace π (q + q') from h (Submodule.apply_mem_map₂ B hx hy)
  rw [slopeSpace_def Φ, slopeSpace_def Ψ, Submodule.map₂_span_span, Submodule.span_le]
  rintro _ ⟨x, ⟨r, a, hr, ha, hx⟩, y, ⟨s, b, hs, hb, hy⟩, rfl⟩
  -- Pass to the common period `r * s`.
  obtain ⟨c, hc, hx⟩ := exists_iterate_eq_zpow_smul_of_dvd hσπ (dvd_mul_right r s) ha hx
  obtain ⟨d, hd, hy⟩ := exists_iterate_eq_zpow_smul_of_dvd hσπ (dvd_mul_left s r) hb hy
  have hsemi : Semiconj (fun p : V × W ↦ B p.1 p.2) (Prod.map Φ Ψ) Θ := fun p ↦ hB p.1 p.2
  have hiter (n : ℕ) : Θ^[n] (B x y) = B (Φ^[n] x) (Ψ^[n] y) := by
    simpa only [Prod.map_iterate, Prod.map_apply] using (hsemi.iterate_right n (x, y)).symm
  refine mem_slopeSpace_of_iterate_eq (a := c + d) (Nat.mul_pos hr hs)
    (by rw [Int.cast_add, hc, hd, mul_add]) ?_
  rw [hiter, hx, hy, B.map_smul₂, map_smul, smul_smul, zpow_add₀ hπ]

/-- **Slopes of a tensor product.** Let `σ` fix `π ≠ 0`, and let the slope spaces of `Ψ` span `W`.
Then the slope space of slope `q` of `Φ ⊗ Ψ` is spanned by the tensors `x ⊗ y` such that the slopes
of `x` and `y` have the sum `q`. -/
theorem slopeSpace_tensorProductMap (hσπ : σ π = π) (hπ : π ≠ 0)
    (hΨ : ⨆ r, Ψ.slopeSpace π r = ⊤) (q : ℚ) :
    (TensorProduct.map Φ Ψ).slopeSpace π q = ⨆ r, Submodule.map₂ (TensorProduct.mk L V W)
      (Φ.slopeSpace π r) (Ψ.slopeSpace π (q - r)) := by
  classical
  refine le_antisymm (slopeSpace_le_iff.2 fun n a z hn ha hz ↦ ?_) (iSup_le fun r ↦
    Submodule.map₂_le.2 fun x hx y hy ↦ ?_)
  · -- Expand `z` in a basis `e` of `W` with `Ψ ^ (r i) (e i) = π ^ (c i) • e i`.
    let := Module.addCommMonoidToAddCommGroup L (M := W)
    obtain ⟨e, he⟩ := exists_basis_iterate_eq_of_iSup_slopeSpace_eq_top
      (Module.Free.chooseBasis L W) hΨ
    choose r c hr hrc using he
    obtain ⟨s, rfl⟩ := (TensorProduct.equivFinsuppOfBasisRight (M := V) e).symm.surjective z
    rw [TensorProduct.equivFinsuppOfBasisRight_symm_apply] at hz ⊢
    -- `N = n * m` is a common period of `z` and of the `e i` that occur in it.
    let m := ∏ i ∈ s.support, r i
    have hN : 0 < n * m := Nat.mul_pos hn (Finset.prod_pos fun i _ ↦ hr i)
    have he (i) (hi : i ∈ s.support) : ∃ b : ℤ, Ψ^[n * m] (e i) = π ^ b • e i := by
      obtain ⟨l, hl⟩ := (Finset.dvd_prod_of_mem r hi).mul_left n
      exact ⟨c i * l, hl ▸ iterate_mul_apply_eq_zpow_smul hσπ (hrc i) l⟩
    choose! b he using he
    -- Comparing coefficients, each coefficient of `z` has a slope.
    have hs (i) : Φ^[n * m] (s i) = π ^ (a * m - b i) • s i := by
      rw [zpow_sub₀ hπ, div_eq_inv_mul, mul_smul,
        ← TensorProduct.smul_iterate_apply_of_iterate_map_sum he
          (iterate_mul_apply_eq_zpow_smul hσπ hz m) i, inv_smul_smul₀ (zpow_ne_zero _ hπ)]
    have hN' : ((n * m : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
    refine Submodule.sum_mem _ fun i hi ↦ Submodule.mem_iSup_of_mem
      (((a * m - b i : ℤ) : ℚ) / (n * m : ℕ)) (Submodule.apply_mem_map₂ _
        (mem_slopeSpace_of_iterate_eq hN (mul_div_cancel₀ _ hN').symm (hs i))
        (mem_slopeSpace_of_iterate_eq hN ?_ (he i hi)))
    rw [mul_sub, mul_div_cancel₀ _ hN']
    push_cast
    rw [ha]
    ring
  · simpa only [TensorProduct.mk_apply, add_sub_cancel] using
      apply_apply_mem_slopeSpace_add hσπ hπ (TensorProduct.mk L V W)
        (fun x y ↦ (TensorProduct.map_tmul ..).symm) hx hy

end Bilinear

/-! ### Semilinear ring endomorphisms -/

/-- Let `σ` fix `π ≠ 0`, and let `Φ` be a multiplicative `σ`-semilinear endomorphism of an
`L`-algebra with `Φ 1 = 1`. Then `1` has slope `0`, and slopes add under multiplication. So the
slope spaces are the pieces of a grading by `ℚ` if they are also independent and span. -/
theorem gradedMonoid_slopeSpace {A : Type*} [Semiring A] [Algebra L A] {Φ : A →ₛₗ[σ] A}
    (hσπ : σ π = π) (hπ : π ≠ 0) (hone : Φ 1 = 1) (hmul : ∀ x y, Φ (x * y) = Φ x * Φ y) :
    SetLike.GradedMonoid (Φ.slopeSpace π) where
  one_mem := mem_slopeSpace_zero_of_apply_eq hone
  mul_mem _ _ _ _ hx hy :=
    apply_apply_mem_slopeSpace_add hσπ hπ (LinearMap.mul L A) (fun x y ↦ (hmul x y).symm) hx hy

end AddCommMonoid

section AddCommGroup

variable {L V : Type*} [Field L] [AddCommGroup V] [Module L V] {σ : L →+* L} {Φ : V →ₛₗ[σ] V}
  {π : L} {q : ℚ}

/-- **The slope space of slope `0` is spanned by the fixed vectors**, if `σ` has an element of every
minimal period `n > 0`. This assumption cannot be dropped. If `σ = id` and `Φ = -1` on `V = L`, with
`2 ≠ 0` in `L`, then the slope space is `V` and `0` is the only fixed vector. -/
theorem slopeSpace_zero_eq_span_fixedPoints (hper : ∀ n ≠ 0, ∃ x, minimalPeriod σ x = n) :
    Φ.slopeSpace π 0 = Submodule.span L (fixedPoints Φ) := by
  rw [slopeSpace_zero]
  refine le_antisymm (Submodule.span_le.2 fun v hv ↦ ?_) (Submodule.span_mono fun v hv ↦
    mk_mem_periodicPts one_pos ((mem_fixedPoints.1 hv).isPeriodicPt 1))
  obtain ⟨n, hn, hv⟩ := mem_periodicPts.1 hv
  obtain ⟨c, rfl⟩ := hper n hn.ne'
  exact mem_span_fixedPoints_of_isPeriodicPt (minimalPeriod_pos_iff_mem_periodicPts.1 hn) hv

/-! ### Subobjects -/

/-- **Slope spaces of a subobject.** Let `σ` fix `π`, and let `f : W → V` be an injective linear map
that intertwines `Ψ` and `Φ`. If the slope spaces of `Φ` span `V`, then those of `Ψ` span `W`. -/
theorem iSup_slopeSpace_eq_top_of_injective {V W : Type*} [AddCommMonoid V] [Module L V]
    [AddCommMonoid W] [Module L W] {Φ : V →ₛₗ[σ] V} {Ψ : W →ₛₗ[σ] W} (hσπ : σ π = π)
    (f : W →ₗ[L] V) (hf : Semiconj f Ψ Φ) (hinj : Injective f)
    (h : ⨆ q, Φ.slopeSpace π q = ⊤) : ⨆ q, Ψ.slopeSpace π q = ⊤ := by
  classical
  let := Module.addCommMonoidToAddCommGroup L (M := V)
  let := Module.addCommMonoidToAddCommGroup L (M := W)
  -- Choose a basis `e` of `V` with `Φ ^ (r i) (e i) = π ^ (c i) • e i`.
  obtain ⟨e, he⟩ := exists_basis_iterate_eq_of_iSup_slopeSpace_eq_top
    (Module.Free.chooseBasis L V) h
  choose r c hr hrc using he
  -- In coordinates, `W` is spanned by its vectors of minimal support. So it suffices to show that
  -- these are multiples of eigenvectors of iterates of `Ψ`.
  let g : W →ₗ[L] Module.Free.ChooseBasisIndex L V →₀ L := e.repr.toLinearMap ∘ₗ f
  have hg : Injective g := e.repr.injective.comp hinj
  rw [iSup_slopeSpace, ← (Submodule.map_injective_of_injective hg).eq_iff, Submodule.map_top]
  refine le_antisymm map_le_range ?_
  rw [← Submodule.span_setOf_isSupportMinimal (range g), Submodule.span_le]
  intro v hv
  obtain ⟨i, hi⟩ := hv.support_nonempty
  obtain ⟨w, rfl⟩ := hv.mem
  have hwi := Finsupp.mem_support_iff.1 hi
  -- `N` is a common period of the `e j` that occur in `w`.
  let N := ∏ j ∈ (g w).support, r j
  let b (j) : ℤ := c j * (N / r j : ℕ)
  have he (j) (hj : j ∈ (g w).support) : Φ^[N] (e j) = π ^ b j • e j := by
    have h := iterate_mul_apply_eq_zpow_smul hσπ (hrc j) (N / r j)
    rw [Nat.mul_div_cancel' (Finset.dvd_prod_of_mem r hj)] at h
    exact h
  have hcoord (j) : g (Ψ^[N] w) j = σ^[N] (g w j) * π ^ b j := by
    simpa only [g, comp_apply, LinearEquiv.coe_toLinearMap, hf.iterate_right N w] using
      repr_iterate (e := e) (d := fun j ↦ π ^ b j) (f w) he j
  -- By minimality of the support, `Ψ ^ N w` is a multiple of `w`.
  have hw : Ψ^[N] w = (σ^[N] (g w i) * π ^ b i * (g w i)⁻¹) • w := by
    refine hg ((hv.eq_smul_of_support_subset (mem_range_self g _) (fun j hj ↦ ?_) hi).trans ?_)
    · rw [Finsupp.mem_support_iff, hcoord] at hj
      exact Finsupp.mem_support_iff.2 fun h0 ↦ hj (by simp [h0, iterate_map_zero])
    · rw [hcoord, map_smul]
  refine ⟨w, (Submodule.smul_mem_iff _ (inv_ne_zero hwi)).1 (Submodule.subset_span
    ⟨N, b i, Finset.prod_pos fun j _ ↦ hr j, ?_⟩), rfl⟩
  have hσi : (σ ^ N) (g w i) ≠ 0 := (map_ne_zero _).2 hwi
  rw [TauCeti.iterate_map_smulₛₗ, hw, ← RingHom.coe_pow, map_inv₀, smul_smul, smul_smul]
  congr 1
  field_simp

/-! ### Independence -/

section Independence

variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation L Γ₀} {ι : Type*}

/-- If `Φ ^ r x = π ^ (r q) • x`, then for every multiple `n` of `r`, the iterate `Φ ^ n` multiplies
`x` by a scalar with the valuation of `π ^ (n q)`. If `σ` fixes `π`, this scalar is `π ^ (n q)`; see
`exists_iterate_eq_zpow_smul_of_dvd`. -/
private theorem exists_iterate_eq_smul_of_dvd (hv : ∀ x, v (σ x) = v x) (hπ : π ≠ 0) {r n : ℕ}
    {a : ℤ} {x : V} (hrn : r ∣ n) (ha : (a : ℚ) = r * q) (hx : Φ^[r] x = π ^ a • x) :
    ∃ (c : ℤ) (d : L), (c : ℚ) = n * q ∧ v d = v π ^ c ∧ Φ^[n] x = d • x := by
  obtain ⟨m, rfl⟩ := hrn
  induction m with
  | zero => exact ⟨0, 1, by simp, by simp, by simp⟩
  | succ m ih =>
    obtain ⟨c, d, hc, hd, h⟩ := ih
    refine ⟨a + c, σ^[r * m] (π ^ a) * d, by push_cast at hc ⊢; rw [hc, ha]; ring, ?_, ?_⟩
    · have hvσ : v (σ^[r * m] (π ^ a)) = v (π ^ a) := v.map_iterate_eq_of_forall_map_eq hv _ _
      rw [map_mul, hvσ, hd, map_zpow₀, zpow_add₀ ((map_ne_zero v).2 hπ)]
    · rw [Nat.mul_succ, iterate_add_apply, hx, TauCeti.iterate_map_smulₛₗ, h, smul_smul]

/-- Let `x i` be linearly independent vectors with `Φ ^ (r i) (x i) = π ^ (r i * s i) • x i`. If a
vector `y` in their span satisfies `Φ ^ r y = π ^ (r q) • y`, then it lies in the span of the `x i`
with `s i = q`. -/
private theorem mem_span_image_of_iterate_eq (hv : ∀ x, v (σ x) = v x) (hπ : π ≠ 0) (hvπ : v π ≠ 1)
    {x : ι → V} (hli : LinearIndependent L x) {s : ι → ℚ}
    (hx : ∀ i, ∃ (r : ℕ) (a : ℤ), 0 < r ∧ (a : ℚ) = r * s i ∧ Φ^[r] (x i) = π ^ a • x i)
    {y : V} (hy : y ∈ Submodule.span L (Set.range x)) {r : ℕ} {a : ℤ} (hr : 0 < r)
    (ha : (a : ℚ) = r * q) (hya : Φ^[r] y = π ^ a • y) :
    y ∈ Submodule.span L (x '' {i | s i = q}) := by
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hy
  choose n b hn hb hx using hx
  -- `N` is a common period of `y` and of the `x i` that occur in it.
  set y := c.sum fun i a ↦ a • x i
  let N := r * ∏ i ∈ c.support, n i
  have hN : (N : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.mul_pos hr (Finset.prod_pos fun i _ ↦ hn i)).ne'
  obtain ⟨A, D, hA, hD, hyA⟩ :=
    exists_iterate_eq_smul_of_dvd hv hπ (dvd_mul_right r _ : r ∣ N) ha hya
  have hd (i) (hi : i ∈ c.support) :
      ∃ (e : ℤ) (d : L), (e : ℚ) = N * s i ∧ v d = v π ^ e ∧ Φ^[N] (x i) = d • x i :=
    exists_iterate_eq_smul_of_dvd hv hπ ((Finset.dvd_prod_of_mem n hi).mul_left r) (hb i) (hx i)
  choose! e d he hd hxd using hd
  -- Compare the coefficients of the `x i` in `Φ ^ N y = D • y`.
  have hsum : ∑ i ∈ c.support, (σ^[N] (c i) * d i - D * c i) • x i = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum]
    rw [sub_eq_zero]
    refine Eq.trans ?_ hyA
    simp only [y, Finsupp.sum, TauCeti.iterate_map_sum]
    exact Finset.sum_congr rfl fun i hi ↦ by rw [TauCeti.iterate_map_smulₛₗ, hxd i hi]
  refine Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _
    (Submodule.subset_span ⟨i, ?_, rfl⟩)
  have h := sub_eq_zero.1 (linearIndependent_iff'.1 hli _ _ hsum i hi)
  have hvσ : v (σ^[N] (c i)) = v (c i) := v.map_iterate_eq_of_forall_map_eq hv _ _
  have heA : e i = A := v.eq_of_mul_eq_mul_of_map_eq_zpow ((map_ne_zero v).2 hπ) hvπ
    (Finsupp.mem_support_iff.1 hi) hvσ (hd i hi) hD h
  exact mul_left_cancel₀ hN (by rw [← he i hi, heA, hA])

/-- Let `x i` be linearly independent vectors with `Φ ^ (r i) (x i) = π ^ (r i * s i) • x i`. If
their span contains the slope space of slope `q`, then this slope space is the span of the `x i`
with `s i = q`. -/
private theorem slopeSpace_eq_span_image_of_le (hv : ∀ x, v (σ x) = v x) (hπ : π ≠ 0)
    (hvπ : v π ≠ 1) {x : ι → V} (hli : LinearIndependent L x) {s : ι → ℚ}
    (hx : ∀ i, ∃ (r : ℕ) (a : ℤ), 0 < r ∧ (a : ℚ) = r * s i ∧ Φ^[r] (x i) = π ^ a • x i)
    (hspan : Φ.slopeSpace π q ≤ Submodule.span L (Set.range x)) :
    Φ.slopeSpace π q = Submodule.span L (x '' {i | s i = q}) := by
  refine le_antisymm (Submodule.span_le.2 fun y hy ↦ ?_) (Submodule.span_le.2 ?_)
  · obtain ⟨r, a, hr, ha, hya⟩ := hy
    exact mem_span_image_of_iterate_eq hv hπ hvπ hli hx
      (hspan (mem_slopeSpace_of_iterate_eq hr ha hya)) hr ha hya
  · rintro _ ⟨i, rfl, rfl⟩
    exact Submodule.subset_span (hx i)

/-- **Slope spaces are independent.** If `σ` preserves a valuation `v`, and `v π` is neither
`0` nor `1`, then the slope spaces of `Φ` are linearly independent. -/
theorem iSupIndep_slopeSpace {V : Type*} [AddCommMonoid V] [Module L V]
    (hv : ∀ x, v (σ x) = v x) (hπ : π ≠ 0) (hvπ : v π ≠ 1) (Φ : V →ₛₗ[σ] V) :
    iSupIndep (Φ.slopeSpace π) := by
  let := Module.addCommMonoidToAddCommGroup L (M := V)
  -- Choose a basis of the span of all the slope spaces consisting of vectors with a slope.
  obtain ⟨t, hts, hspan, hli⟩ :=
    exists_linearIndependent L {x | ∃ (r : ℕ) (c : ℤ), 0 < r ∧ Φ^[r] x = π ^ c • x}
  have hx (i : t) : ∃ s : ℚ, ∃ (r : ℕ) (a : ℤ), 0 < r ∧ (a : ℚ) = r * s ∧
      Φ^[r] (i : V) = π ^ a • (i : V) := by
    obtain ⟨r, c, hr, h⟩ := hts i.property
    exact ⟨c / r, r, c, hr, by field_simp, h⟩
  choose s hs using hx
  have h (q : ℚ) := slopeSpace_eq_span_image_of_le (q := q) hv hπ hvπ hli hs <| by
    rw [Subtype.range_coe, hspan, ← iSup_slopeSpace]
    exact le_iSup _ q
  refine iSupIndep_def.2 fun q ↦ ?_
  simp only [h, ← Submodule.span_iUnion, ← Set.image_iUnion]
  refine hli.disjoint_span_image (Set.disjoint_left.2 fun i hi hi' ↦ ?_)
  simp only [Set.mem_iUnion] at hi'
  obtain ⟨q', hq', hi'⟩ := hi'
  exact hq' (hi'.symm.trans hi)

/-- **The slope decomposition.** Suppose that `σ` preserves a valuation `v`, and that `v π` is
neither `0` nor `1`. If the slope spaces of `Φ` span `V`, then `V` is their internal direct sum. -/
theorem isInternal_slopeSpace {V : Type*} [AddCommMonoid V] [Module L V] {Φ : V →ₛₗ[σ] V}
    (hv : ∀ x, v (σ x) = v x) (hπ : π ≠ 0) (hvπ : v π ≠ 1)
    (h : ⨆ q, Φ.slopeSpace π q = ⊤) : DirectSum.IsInternal (Φ.slopeSpace π) :=
  let := Module.addCommMonoidToAddCommGroup L (M := V)
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (iSupIndep_slopeSpace hv hπ hvπ Φ) h

/-- The slope spaces in terms of a decent basis. Suppose that `σ` preserves a valuation `v`, and
that `v π` is neither `0` nor `1`. If each member `e i` of a basis satisfies
`Φ ^ r (e i) = π ^ (r * s i) • e i` for some `r > 0`, which may depend on `i`, then the slope space
of slope `q` is spanned by the `e i` with `s i = q`. -/
theorem slopeSpace_eq_span_image (hv : ∀ x, v (σ x) = v x) (hπ : π ≠ 0) (hvπ : v π ≠ 1)
    (e : Basis ι L V) {s : ι → ℚ}
    (he : ∀ i, ∃ (r : ℕ) (a : ℤ), 0 < r ∧ (a : ℚ) = r * s i ∧ Φ^[r] (e i) = π ^ a • e i) (q : ℚ) :
    Φ.slopeSpace π q = Submodule.span L (e '' {i | s i = q}) :=
  slopeSpace_eq_span_image_of_le hv hπ hvπ e.linearIndependent he (by simp [e.span_eq])

/-- If `σ` preserves a valuation `v`, and `v π` is neither `0` nor `1`, then the dimension of the
slope space of slope `q` is the multiplicity of `q` as a Newton slope. -/
theorem HasNewtonSlopes.finrank_slopeSpace [Fintype ι] (hv : ∀ x, v (σ x) = v x) (hπ : π ≠ 0)
    (hvπ : v π ≠ 1) {s : ι → ℚ} (h : Φ.HasNewtonSlopes π s) (q : ℚ) :
    finrank L (Φ.slopeSpace π q) = Finset.card {i | s i = q} := by
  obtain ⟨e, r, a, hr, ha, he⟩ := hasNewtonSlopes_iff.1 h
  rw [slopeSpace_eq_span_image hv hπ hvπ e fun i ↦ ⟨r, a i, hr, ha i, he i⟩,
    e.linearIndependent.finrank_span_image, ← Set.ncard_coe_finset, Finset.coe_filter_univ]

/-- If `σ` preserves a valuation `v`, and `v π` is neither `0` nor `1`, then the slope space of
slope `q` is the whole space if and only if all Newton slopes are `q`. -/
theorem HasNewtonSlopes.slopeSpace_eq_top_iff (hv : ∀ x, v (σ x) = v x) (hπ : π ≠ 0)
    (hvπ : v π ≠ 1) {s : ι → ℚ} (h : Φ.HasNewtonSlopes π s) {q : ℚ} :
    Φ.slopeSpace π q = ⊤ ↔ ∀ i, s i = q := by
  obtain ⟨e, r, a, hr, ha, he⟩ := hasNewtonSlopes_iff.1 h
  rw [slopeSpace_eq_span_image hv hπ hvπ e fun i ↦ ⟨r, a i, hr, ha i, he i⟩]
  refine ⟨fun htop i ↦ ?_, fun hs ↦ by simp [hs, e.span_eq]⟩
  by_contra hi
  exact e.linearIndependent.notMem_span_image (s := {i | s i = q}) hi (htop ▸ Submodule.mem_top)

/-- **Uniqueness of Newton slopes.** If `σ` preserves a valuation `v`, and `v π` is neither `0` nor
`1`, any two tuples of Newton slopes of `Φ` take every value with the same multiplicity. -/
theorem HasNewtonSlopes.card_filter_eq [Fintype ι] {κ : Type*} [Fintype κ]
    (hv : ∀ x, v (σ x) = v x) (hπ : π ≠ 0) (hvπ : v π ≠ 1) {s : ι → ℚ} {t : κ → ℚ}
    (hs : Φ.HasNewtonSlopes π s) (ht : Φ.HasNewtonSlopes π t) (q : ℚ) :
    Finset.card {i | s i = q} = Finset.card {j | t j = q} :=
  (hs.finrank_slopeSpace hv hπ hvπ q).symm.trans (ht.finrank_slopeSpace hv hπ hvπ q)

/-- **The slopes of a homogeneous basis are the Newton slopes.** Suppose that `σ` preserves a
valuation `v`, that `v π` is neither `0` nor `1`, and that `Φ` has Newton slopes. If `e` is a basis
such that every `e i` lies in the slope space of slope `s i`, then `s` is a tuple of Newton slopes.
No iterate of `Φ` need be diagonal on `e`. -/
theorem HasNewtonSlopes.of_forall_mem_slopeSpace {κ : Type*} (hv : ∀ x, v (σ x) = v x)
    (hπ : π ≠ 0) (hvπ : v π ≠ 1) {t : κ → ℚ} (h : Φ.HasNewtonSlopes π t) (e : Basis ι L V)
    {s : ι → ℚ} (he : ∀ i, e i ∈ Φ.slopeSpace π (s i)) : Φ.HasNewtonSlopes π s := by
  -- The slope spaces are independent, and the `e i` span, so they span each slope space.
  have hs (q : ℚ) : Submodule.span L (Set.range fun i : {i // s i = q} ↦ e i) =
      Φ.slopeSpace π q := by
    have hle (q : ℚ) : Submodule.span L (Set.range fun i : {i // s i = q} ↦ e i) ≤
        Φ.slopeSpace π q :=
      Submodule.span_le.2 (by rintro _ ⟨⟨i, rfl⟩, rfl⟩; exact he i)
    have htop : ⨆ q, Submodule.span L (Set.range fun i : {i // s i = q} ↦ e i) = ⊤ := by
      rw [← Submodule.span_iUnion, eq_top_iff, ← e.span_eq]
      exact Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact Set.mem_iUnion.2 ⟨s i, ⟨i, rfl⟩, rfl⟩)
    simpa [htop] using ((iSupIndep_slopeSpace hv hπ hvπ Φ).iSup_inf_eq_of_le hle q).symm
  obtain ⟨e', r, a, hr, ha, he'⟩ := hasNewtonSlopes_iff.1 h
  have ht (q : ℚ) : Submodule.span L (Set.range fun j : {j // t j = q} ↦ e' j) =
      Φ.slopeSpace π q := by
    rw [slopeSpace_eq_span_image hv hπ hvπ e' fun i ↦ ⟨r, a i, hr, ha i, he' i⟩,
      Set.image_eq_range]
    -- The index types `{j // t j = q}` and `↥{j | t j = q}` agree by definition.
    rfl
  -- So each slope has the same multiplicity in `s` and in `t`.
  let ε : ι ≃ κ := Equiv.ofFiberEquiv fun q ↦
    ((Basis.span (e.linearIndependent.comp _ Subtype.val_injective)).map
      (LinearEquiv.ofEq _ _ ((hs q).trans (ht q).symm))).indexEquiv
        (Basis.span (e'.linearIndependent.comp _ Subtype.val_injective))
  have hε : t ∘ ε = s := funext fun i ↦ Equiv.ofFiberEquiv_map _ i
  exact hε ▸ h.comp_equiv ε

/-- **Uniqueness of decreasing Newton slopes.** If `σ` preserves a valuation `v`, and `v π` is
neither `0` nor `1`, then `Φ` has at most one decreasing tuple of Newton slopes. -/
theorem HasNewtonSlopes.eq_of_antitone [Finite ι] [LinearOrder ι] (hv : ∀ x, v (σ x) = v x)
    (hπ : π ≠ 0) (hvπ : v π ≠ 1) {s t : ι → ℚ} (hs : Φ.HasNewtonSlopes π s)
    (ht : Φ.HasNewtonSlopes π t) (hs' : Antitone s) (ht' : Antitone t) : s = t :=
  have := Fintype.ofFinite ι
  hs'.eq_of_card_filter_eq ht' (hs.card_filter_eq hv hπ hvπ ht)

end Independence

/-- If the slope spaces of `Φ` with respect to a unit `π` are independent, and `Φ` fixes a nonzero
vector, then `π` has infinite order. -/
theorem not_isOfFinOrder_of_iSupIndep_slopeSpace {V : Type*} [AddCommMonoid V] [Module L V]
    {Φ : V →ₛₗ[σ] V} {π : Lˣ} (h : iSupIndep (Φ.slopeSpace (π : L))) {x : V} (hx : Φ x = x)
    (hx0 : x ≠ 0) : ¬IsOfFinOrder π := fun hπ ↦ by
  obtain ⟨n, hn, hπn⟩ := isOfFinOrder_iff_pow_eq_one.1 hπ
  -- If `π ^ n = 1`, then `x` has slope `0` and slope `1`.
  refine hx0 (Submodule.disjoint_def.1 (h.pairwiseDisjoint (zero_ne_one (α := ℚ))) x
    (mem_slopeSpace_zero_of_apply_eq hx)
    (mem_slopeSpace_of_iterate_eq (r := n) (a := n) hn (by simp) ?_))
  rw [iterate_fixed hx, zpow_natCast, ← Units.val_pow_eq_pow_val, hπn, Units.val_one, one_smul]

/-- If `Φ` has Newton slopes, then its slope spaces span. -/
theorem HasNewtonSlopes.iSup_slopeSpace_eq_top {ι : Type*} {s : ι → ℚ}
    (h : Φ.HasNewtonSlopes π s) : ⨆ q, Φ.slopeSpace π q = ⊤ := by
  obtain ⟨e, r, a, hr, ha, he⟩ := hasNewtonSlopes_iff.1 h
  rw [eq_top_iff, ← e.span_eq, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  exact Submodule.mem_iSup_of_mem (s i) (mem_slopeSpace_of_iterate_eq hr (ha i) (he i))

/-- **Newton slopes from slope spaces.** If `σ` fixes `π` and the slope spaces of `Φ` span a
finite-dimensional `V`, then `Φ` has Newton slopes. -/
theorem exists_hasNewtonSlopes_of_iSup_slopeSpace_eq_top [FiniteDimensional L V] (hσπ : σ π = π)
    (h : ⨆ q, Φ.slopeSpace π q = ⊤) :
    ∃ s : Fin (finrank L V) → ℚ, Φ.HasNewtonSlopes π s := by
  -- Choose a basis of `V` consisting of eigenvectors of iterates of `Φ`.
  obtain ⟨e, he⟩ := exists_basis_iterate_eq_of_iSup_slopeSpace_eq_top (finBasis L V) h
  choose r c hr he using he
  exact ⟨_, hasNewtonSlopes_of_forall_iterate_eq hσπ e hr he⟩

end AddCommGroup

end LinearMap
