/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.KottwitzInvariant
public import TauCeti.RingTheory.Isocrystal.DecentBasis
import TauCeti.Algebra.BigOperators.Expect
import TauCeti.Data.Fintype.Fiber.Basic
import TauCeti.Data.Matrix.ExtendByZero
import TauCeti.LinearAlgebra.ExtendByZero
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Semilinear
import TauCeti.Logic.Function.Extend
import TauCeti.RingTheory.Isocrystal.DecentBasis.BaseChange
import TauCeti.RingTheory.Isocrystal.DecentBasis.Classification
import TauCeti.RingTheory.Isocrystal.DecentBasis.Realization
import TauCeti.RingTheory.Isocrystal.SlopeSpace.Basic
import TauCeti.RingTheory.Isocrystal.WeaklyAdmissible.Basic
import TauCeti.RingTheory.Valuation.Discrete.AddVal
import TauCeti.RingTheory.Valuation.Discrete.Basic

/-!
# Newton slopes of twisted conjugacy classes in `GL_n`

Let `σ` be an endomorphism of a field `L` and let `π ∈ L`. An invertible matrix `b` defines the
`σ`-semilinear map `x ↦ b σ(x)`, and replacing `b` by `g b σ(g)⁻¹` gives an isomorphic map. So the
relation "`s` is a tuple of Newton slopes of `x ↦ b σ(x)`" depends only on the `σ`-conjugacy class
of `b`. This file records it as a relation between classes and tuples of rationals, which are not
required to be sorted, and combines it with the Kottwitz invariant.

A class is *basic* if it has a constant tuple of Newton slopes. When `σ` fixes a uniformizer `π`,
preserves the valuation and has elements of every minimal period, a class is determined by its
slopes, and in positive rank the Kottwitz invariant is a bijection from the basic classes to `ℤ`.
These hypotheses hold for the Frobenius of the completed maximal unramified extension of a
nonarchimedean local field and for the Frobenius of `W(k)[1/p]` with `k` algebraically closed.

## Main definitions

* `MonoidHom.TwistedConjClasses.HasNewtonSlopes π c s`: `s` is a tuple of Newton slopes of `c`.
* `MonoidHom.TwistedConjClasses.IsBasic π c`: the class `c` has a constant tuple of Newton slopes.

## Main results

* `MonoidHom.TwistedConjClasses.HasNewtonSlopes.sum_eq_kottwitzInvariant`: the Newton slopes add up
  to the Kottwitz invariant.
* `MonoidHom.TwistedConjClasses.HasNewtonSlopes.ord_det_toBlock_le_prefixSum`: if the
  span of the standard basis vectors at `r` selected indices is stable under `b`, the order of the
  determinant of the block of `b` at these indices is at most the sum of the `r` largest Newton
  slopes.
* `MonoidHom.TwistedConjClasses.HasNewtonSlopes.eq_of_hasNewtonSlopes`: classes with the same Newton
  slopes are equal.
* `MonoidHom.TwistedConjClasses.hasNewtonSlopes_inv_iff`: the Newton slopes with respect to `π⁻¹`
  are the negatives of those with respect to `π`.
* `MonoidHom.TwistedConjClasses.hasNewtonSlopes_mk_diagonal_zpow`: the class of the diagonal matrix
  with entries `π ^ μ i` has the Newton slopes `μ i`.
* `MonoidHom.TwistedConjClasses.hasNewtonSlopes_mk_of_twistedNorm_eq_diagonal`: if the `r`-fold
  twisted norm of `b` is the diagonal matrix with entries `π ^ a i`, the class of `b` has the Newton
  slopes `a i / r`.
* `MonoidHom.TwistedConjClasses.bijOn_kottwitzInvariant_isBasic`: in positive rank the Kottwitz
  invariant is a bijection from the basic classes to `ℤ`.

## References

* R. E. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), 201–220.
-/

public section

open Function Matrix Module
open scoped Finset WithZero

namespace MonoidHom.TwistedConjClasses

variable {ι κ κ' L : Type*} [Fintype ι] [DecidableEq ι] [Field L] {σ : L →+* L} {π : L}

/-- The semilinear maps defined by `b` and by `g b σ(g)⁻¹` have the same Newton slopes. -/
private theorem hasNewtonSlopes_mul_mul_inv_iff (g b : GeneralLinearGroup ι L) {s : κ → ℚ} :
    (((g * b * (GeneralLinearGroup.map σ g)⁻¹ : GeneralLinearGroup ι L) :
      Matrix ι ι L).mulVecSemilinear σ).HasNewtonSlopes π s ↔
        ((b : Matrix ι ι L).mulVecSemilinear σ).HasNewtonSlopes π s := by
  let f := GeneralLinearGroup.mulVecSemilinearEquiv (RingHom.id L) g
  have hf (x : ι → L) : f ((b : Matrix ι ι L).mulVecSemilinear σ x) =
      ((g * b * (GeneralLinearGroup.map σ g)⁻¹ : GeneralLinearGroup ι L) :
        Matrix ι ι L).mulVecSemilinear σ (f x) := by
    have hσ : σ ∘ ((g : Matrix ι ι L) *ᵥ x) =
        (GeneralLinearGroup.map σ g : Matrix ι ι L) *ᵥ (σ ∘ x) :=
      funext fun i ↦ σ.map_mulVec _ _ i
    simp only [f, GeneralLinearGroup.mulVecSemilinearEquiv_apply, mulVecSemilinear_apply,
      RingHom.coe_id, Function.id_comp, hσ, mulVec_mulVec, ← Units.val_mul, inv_mul_cancel_right]
  refine ⟨fun h ↦ h.of_linearEquiv f.symm fun x ↦ ?_, fun h ↦ h.of_linearEquiv f hf⟩
  rw [LinearEquiv.symm_apply_eq, hf, LinearEquiv.apply_symm_apply]

/-- A tuple `s` of rationals is a tuple of **Newton slopes** of a `σ`-conjugacy class in `GL_n(L)`
with respect to `π` if it is a tuple of Newton slopes of `x ↦ b σ(x)` for `b` in the class. The
tuple need not be sorted. -/
def HasNewtonSlopes (π : L) (c : (GeneralLinearGroup.map (n := ι) σ).TwistedConjClasses)
    (s : κ → ℚ) : Prop :=
  lift (fun b : GeneralLinearGroup ι L ↦
      ((b : Matrix ι ι L).mulVecSemilinear σ).HasNewtonSlopes π s)
    (fun g b ↦ propext (hasNewtonSlopes_mul_mul_inv_iff g b)) c

/-- The Newton slopes of the class of `b` are those of `x ↦ b σ(x)`. -/
@[simp]
theorem hasNewtonSlopes_mk {b : GeneralLinearGroup ι L} {s : κ → ℚ} :
    (mk (GeneralLinearGroup.map σ) b).HasNewtonSlopes π s ↔
      ((b : Matrix ι ι L).mulVecSemilinear σ).HasNewtonSlopes π s :=
  (lift_mk _ _ b).to_iff

variable {c c' : (GeneralLinearGroup.map (n := ι) σ).TwistedConjClasses}

/-- Reindexing a tuple does not change whether it is a tuple of Newton slopes of a class. -/
theorem hasNewtonSlopes_comp_equiv_iff {s : κ → ℚ} (ε : κ' ≃ κ) :
    c.HasNewtonSlopes π (s ∘ ε) ↔ c.HasNewtonSlopes π s := by
  obtain ⟨b, rfl⟩ := mk_surjective _ c
  rw [hasNewtonSlopes_mk, hasNewtonSlopes_mk, LinearMap.hasNewtonSlopes_comp_equiv_iff]

/-- The Newton slopes of a class with respect to `π⁻¹` are the negatives of those with respect to
`π`. -/
@[simp]
theorem hasNewtonSlopes_inv_iff {s : κ → ℚ} :
    c.HasNewtonSlopes π⁻¹ s ↔ c.HasNewtonSlopes π fun i ↦ -s i := by
  obtain ⟨b, rfl⟩ := mk_surjective _ c
  rw [hasNewtonSlopes_mk, hasNewtonSlopes_mk, LinearMap.hasNewtonSlopes_inv_iff]

/-- With respect to `π = 0` all Newton slopes of a class vanish, and they are also Newton slopes
with respect to `1`. -/
private theorem HasNewtonSlopes.of_zero {s : κ → ℚ} (h : c.HasNewtonSlopes 0 s) :
    c.HasNewtonSlopes 1 s ∧ s = 0 := by
  obtain ⟨b, rfl⟩ := mk_surjective _ c
  obtain ⟨e, r, a, hr, ha, he⟩ := LinearMap.hasNewtonSlopes_iff.1 (hasNewtonSlopes_mk.1 h)
  have hinj : Injective ((b : Matrix ι ι L).mulVecSemilinear σ) :=
    mulVecSemilinear_injective σ.injective (mulVec_injective_of_isUnit b.isUnit)
  have ha0 (i : κ) : a i = 0 := by
    by_contra hi
    have h0 := he i
    rw [zero_zpow _ hi, zero_smul, ← iterate_map_zero ((b : Matrix ι ι L).mulVecSemilinear σ) r]
      at h0
    exact e.ne_zero i (hinj.iterate r h0)
  refine ⟨hasNewtonSlopes_mk.2 (LinearMap.hasNewtonSlopes_iff.2
    ⟨e, r, a, hr, ha, fun i ↦ by simpa [ha0 i] using he i⟩), funext fun i ↦ ?_⟩
  simpa [ha0 i, hr.ne'] using ha i

/-- A tuple of Newton slopes of a class in `GL_n(L)` has `n` entries. -/
theorem HasNewtonSlopes.nonempty_equiv {s : κ → ℚ} (h : c.HasNewtonSlopes π s) :
    Nonempty (κ ≃ ι) := by
  obtain ⟨b, rfl⟩ := mk_surjective _ c
  obtain ⟨e, -⟩ := LinearMap.hasNewtonSlopes_iff.1 (hasNewtonSlopes_mk.1 h)
  exact ⟨e.indexEquiv (Pi.basisFun L ι)⟩

/-- **The Newton slopes determine the class.** Let `σ` fix `π` and have elements of every
minimal period `n ≥ 1`. Then two classes with a common tuple of Newton slopes are equal. -/
theorem HasNewtonSlopes.eq_of_hasNewtonSlopes (hσπ : σ π = π)
    (hper : ∀ n ≠ 0, ∃ x, minimalPeriod σ x = n) {s : κ → ℚ} (h : c.HasNewtonSlopes π s)
    (h' : c'.HasNewtonSlopes π s) : c = c' := by
  have := Finite.of_equiv ι h.nonempty_equiv.some.symm
  obtain ⟨π, hπ, hσπ, h, h'⟩ : ∃ π ≠ 0, σ π = π ∧ c.HasNewtonSlopes π s ∧
      c'.HasNewtonSlopes π s := by
    rcases eq_or_ne π 0 with rfl | hπ
    · exact ⟨1, one_ne_zero, map_one σ, h.of_zero.1, h'.of_zero.1⟩
    · exact ⟨π, hπ, hσπ, h, h'⟩
  obtain ⟨b, rfl⟩ := mk_surjective _ c
  obtain ⟨b', rfl⟩ := mk_surjective _ c'
  obtain ⟨g, hg⟩ :=
    (hasNewtonSlopes_mk.1 h).exists_linearEquiv hπ hσπ hper (hasNewtonSlopes_mk.1 h')
  have hG := (LinearMap.forall_map_apply_eq_iff_toMatrix_mul_eq (e := Pi.basisFun L ι)
    (f := Pi.basisFun L ι) g.toLinearMap).1 hg
  refine ((mk_eq_mk_iff ..).2 ⟨g.toMatrixGL (Pi.basisFun L ι) (Pi.basisFun L ι), ?_⟩).symm
  rw [mul_inv_eq_iff_eq_mul, Units.ext_iff]
  simpa only [Units.val_mul, LinearEquiv.coe_toMatrixGL, GeneralLinearGroup.val_map_apply,
    toMatrix_basisFun_mulVecSemilinear] using hG

/-- If `σ` fixes `π ≠ 0`, then every tuple of rationals in which each slope `λ`, occurring with
multiplicity `m`, has `m λ ∈ ℤ`, is a tuple of Newton slopes of a class. -/
theorem exists_hasNewtonSlopes (hπ : π ≠ 0) (hσπ : σ π = π) {s : ι → ℚ}
    (hs : ∀ i, ∃ z : ℤ, (#{j | s j = s i} : ℚ) * s i = z) :
    ∃ c : (GeneralLinearGroup.map (n := ι) σ).TwistedConjClasses, c.HasNewtonSlopes π s :=
  (TauCeti.exists_hasNewtonSlopes_mulVecSemilinear hπ hσπ hs).imp' (mk _) fun _ ↦
    hasNewtonSlopes_mk.2

/-- The class of the diagonal matrix with entries `π ^ μ i` has the Newton slopes `μ i`. -/
theorem hasNewtonSlopes_mk_diagonal_zpow (σ : L →+* L) (ϖ : Lˣ) (μ : ι → ℤ) :
    (mk (GeneralLinearGroup.map σ)
      (GeneralLinearGroup.diagonal fun i ↦ ϖ ^ μ i)).HasNewtonSlopes (ϖ : L)
        fun i ↦ (μ i : ℚ) := by
  refine hasNewtonSlopes_mk.2 (LinearMap.hasNewtonSlopes_iff.2
    ⟨Pi.basisFun L ι, 1, μ, one_pos, fun i ↦ by simp, fun i ↦ ?_⟩)
  ext j
  rw [iterate_one, mulVecSemilinear_apply, GeneralLinearGroup.coe_diagonal_apply, mulVec_diagonal]
  rcases eq_or_ne j i with rfl | hj
  · simp
  · simp [hj]

/-- Let `r ≠ 0`. If the `r`-fold twisted norm `b σ(b) ⋯ σ ^ (r - 1)(b)` is the diagonal matrix with
entries `π ^ a i`, then the class of `b` has the Newton slopes `a i / r`. -/
theorem hasNewtonSlopes_mk_of_twistedNorm_eq_diagonal {b : GeneralLinearGroup ι L} {r : ℕ}
    (hr : r ≠ 0) {a : ι → ℤ}
    (h : ((GeneralLinearGroup.map σ).twistedNorm r b : Matrix ι ι L) =
      diagonal fun i ↦ π ^ a i) :
    (mk (GeneralLinearGroup.map σ) b).HasNewtonSlopes π fun i ↦ (a i / r : ℚ) := by
  refine hasNewtonSlopes_mk.2
    (LinearMap.hasNewtonSlopes_of_twistedNorm_toMatrix_eq_diagonal (Pi.basisFun L ι) hr ?_)
  rw [toMatrix_basisFun_mulVecSemilinear, ← h]
  exact (map_twistedNorm (Units.coeHom (Matrix ι ι L)) (τ := GeneralLinearGroup.map σ)
    (τ' := (σ.mapMatrix : Matrix ι ι L →+* Matrix ι ι L).toMonoidHom)
    (fun x ↦ Matrix.ext fun i j ↦ GeneralLinearGroup.map_apply σ i j x) r b).symm

/-- **Uniqueness of the Newton slopes of a class.** If `σ` preserves a valuation `v` with
`v π ≠ 1`, any two tuples of Newton slopes of a class agree after a reindexing. -/
theorem HasNewtonSlopes.exists_equiv {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    {v : Valuation L Γ₀} (hv : ∀ x, v (σ x) = v x) (hvπ : v π ≠ 1) {s : κ → ℚ} {t : κ' → ℚ}
    (hs : c.HasNewtonSlopes π s) (ht : c.HasNewtonSlopes π t) :
    ∃ ε : κ ≃ κ', t ∘ ε = s := by
  obtain ⟨ε⟩ := hs.nonempty_equiv
  obtain ⟨ε'⟩ := ht.nonempty_equiv
  rcases eq_or_ne π 0 with rfl | hπ
  · exact ⟨ε.trans ε'.symm, by rw [hs.of_zero.2, ht.of_zero.2]; rfl⟩
  have := Fintype.ofEquiv ι ε.symm
  have := Fintype.ofEquiv ι ε'.symm
  obtain ⟨b, rfl⟩ := mk_surjective _ c
  refine exists_equiv_of_occCount_eq fun q ↦ ?_
  rw [occCount_eq_card_filter, occCount_eq_card_filter]
  exact (hasNewtonSlopes_mk.1 hs).card_filter_eq hv hπ hvπ (hasNewtonSlopes_mk.1 ht) q

variable {v : Valuation L ℤᵐ⁰} (hv : ∀ x, v (σ x) = v x)

/-- **The Newton slopes of a class add up to its Kottwitz invariant.** -/
theorem HasNewtonSlopes.sum_eq_kottwitzInvariant [Fintype κ] (hvπ : v π = WithZero.exp (-1))
    {s : κ → ℚ} (h : c.HasNewtonSlopes π s) : ∑ i, s i = kottwitzInvariant hv c := by
  obtain ⟨b, rfl⟩ := mk_surjective _ c
  rw [← (hasNewtonSlopes_mk.1 h).newtonNumber_eq_sum hv hvπ,
    LinearMap.newtonNumber_eq_neg_log hv _ (Pi.basisFun L ι), toMatrix_basisFun_mulVecSemilinear,
    kottwitzInvariant_mk, Valuation.ord_def]

/-- **Newton slopes and diagonal blocks.** Let `P` select `r` of the indices so that the span of the
corresponding standard basis vectors is stable under `b`: the entry `(i, j)` of `b` vanishes when
`P j` holds and `P i` does not. Then the order of the determinant of the block of `b` at the
selected indices is at most the sum of the `r` largest Newton slopes of `b`. -/
theorem HasNewtonSlopes.ord_det_toBlock_le_prefixSum (hv : ∀ x, v (σ x) = v x)
    (hvπ : v π = WithZero.exp (-1)) {n : ℕ} {s : Fin n → ℚ} {b : GeneralLinearGroup ι L}
    (h : (mk (GeneralLinearGroup.map σ) b).HasNewtonSlopes π s) (hs : Antitone s) {P : ι → Prop}
    [DecidablePred P] (hP : ∀ i j, P j → ¬ P i → b.val i j = 0) :
    (v.ord (b.val.toBlock P P).det : ℚ) ≤
      TauCeti.prefixSum (Fintype.card {i // P i}) s := by
  let f := ExtendByZero.linearMap L L (Subtype.val : {i // P i} → ι)
  let e : ({i // P i} → L) ≃ₗ[L] LinearMap.range f :=
    ExtendByZero.linearEquivRange L Subtype.val_injective
  have hf (x : {i // P i} → L) : f x = extend Subtype.val x 0 :=
    funext (ExtendByZero.linearMap_apply L L _ x)
  -- the inclusion of the coordinate subspace commutes with the semilinear maps
  have hcomm (x : {i // P i} → L) : f ((b.val.toBlock P P).mulVecSemilinear σ x) =
      b.val.mulVecSemilinear σ (f x) := by
    rw [mulVecSemilinear_apply, mulVecSemilinear_apply, hf, hf, comp_extend_zero σ (map_zero σ),
      mulVec_extend_val_zero_of_apply_eq_zero fun i j hi hj ↦ hP i j hj hi]
  have hW : ∀ y ∈ LinearMap.range f, b.val.mulVecSemilinear σ y ∈ LinearMap.range f := by
    rintro _ ⟨x, rfl⟩
    exact ⟨_, hcomm x⟩
  have hle := (hasNewtonSlopes_mk.1 h).newtonNumber_restrict_le_prefixSum hv hvπ hs hW
  have heq := LinearMap.newtonNumber_congr hv e
    (Φ := (b.val.toBlock P P).mulVecSemilinear σ) (Ψ := (b.val.mulVecSemilinear σ).restrict hW)
    fun x ↦ Subtype.ext <| by
      rw [ExtendByZero.linearEquivRange_apply, hcomm, LinearMap.coe_restrict_apply,
        ExtendByZero.linearEquivRange_apply]
  have hord : ((b.val.toBlock P P).mulVecSemilinear σ).newtonNumber v =
      v.ord (b.val.toBlock P P).det := by
    rw [LinearMap.newtonNumber_eq_neg_log hv _ (Pi.basisFun L _),
      toMatrix_basisFun_mulVecSemilinear, Valuation.ord_def]
  rwa [← heq, hord, ← e.finrank_eq, finrank_fintype_fun_eq_card] at hle

/-- A decreasing tuple of Newton slopes of a class is a Newton vector. -/
theorem HasNewtonSlopes.isNewtonVector {v : Valuation L ℤᵐ⁰} (hv : ∀ x, v (σ x) = v x)
    (hvπ : v π = WithZero.exp (-1)) {n : ℕ} {s : Fin n → ℚ} (h : c.HasNewtonSlopes π s)
    (hs : Antitone s) : TauCeti.IsNewtonVector s := by
  have hsurj := v.surjective_of_map_eq_exp_neg_one hvπ
  have := Valuation.IsRankOneDiscrete.of_surjective hsurj
  have hπ : v.IsUniformizer π := by
    rwa [Valuation.isUniformizer_iff_discreteNormalization_eq_exp_neg_one,
      Valuation.discreteNormalization_eq_self_of_surjective hsurj]
  obtain ⟨b, rfl⟩ := mk_surjective _ c
  exact (hasNewtonSlopes_mk.1 h).isNewtonVector hv hπ hs

/-! ### Basic classes -/

/-- A `σ`-conjugacy class in `GL_n(L)` is **basic** with respect to `π` if it has a constant tuple
of Newton slopes. -/
def IsBasic (π : L) (c : (GeneralLinearGroup.map (n := ι) σ).TwistedConjClasses) : Prop :=
  ∃ q : ℚ, c.HasNewtonSlopes π fun _ : ι ↦ q

/-- Unfolding `MonoidHom.TwistedConjClasses.IsBasic`. -/
theorem isBasic_iff : c.IsBasic π ↔ ∃ q : ℚ, c.HasNewtonSlopes π fun _ : ι ↦ q :=
  Iff.rfl

/-- A class is basic exactly when all its Newton slopes are equal. -/
theorem HasNewtonSlopes.isBasic_iff {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    {v : Valuation L Γ₀} (hv : ∀ x, v (σ x) = v x) (hvπ : v π ≠ 1) {s : ι → ℚ}
    (h : c.HasNewtonSlopes π s) : c.IsBasic π ↔ ∀ i j, s i = s j := by
  refine ⟨fun ⟨q, hq⟩ i j ↦ ?_, fun hs ↦ ?_⟩
  · obtain ⟨ε, rfl⟩ := h.exists_equiv hv hvπ hq
    rfl
  · rcases isEmpty_or_nonempty ι with hι | ⟨⟨i⟩⟩
    · exact ⟨0, (funext isEmptyElim : s = fun _ ↦ 0) ▸ h⟩
    · exact ⟨s i, (funext fun j ↦ hs j i : s = fun _ ↦ s i) ▸ h⟩

/-- The slope of a basic class is its Kottwitz invariant divided by `n`. In rank zero both sides are
the empty tuple. -/
theorem IsBasic.hasNewtonSlopes (hvπ : v π = WithZero.exp (-1)) (h : c.IsBasic π) :
    c.HasNewtonSlopes π fun _ : ι ↦ (kottwitzInvariant hv c : ℚ) / Fintype.card ι := by
  obtain ⟨q, hq⟩ := h
  rwa [← hq.sum_eq_kottwitzInvariant hv hvπ, TauCeti.sum_const_div_card]

/-- A basic class is determined by its Kottwitz invariant. -/
theorem IsBasic.eq_of_kottwitzInvariant_eq (hvπ : v π = WithZero.exp (-1)) (hσπ : σ π = π)
    (hper : ∀ n ≠ 0, ∃ x, minimalPeriod σ x = n) (h : c.IsBasic π) (h' : c'.IsBasic π)
    (hκ : kottwitzInvariant hv c = kottwitzInvariant hv c') : c = c' :=
  (h.hasNewtonSlopes hv hvπ).eq_of_hasNewtonSlopes hσπ hper (hκ ▸ h'.hasNewtonSlopes hv hvπ)

/-- If `σ` fixes `π ≠ 0`, then for every integer `m` there is a basic class with the constant slope
`m / n`. -/
theorem exists_hasNewtonSlopes_div_card (hπ : π ≠ 0) (hσπ : σ π = π) (m : ℤ) :
    ∃ c : (GeneralLinearGroup.map (n := ι) σ).TwistedConjClasses,
      c.HasNewtonSlopes π fun _ : ι ↦ (m : ℚ) / Fintype.card ι :=
  exists_hasNewtonSlopes hπ hσπ fun i ↦ ⟨m, by
    have : Nonempty ι := ⟨i⟩
    simp [mul_div_cancel₀]⟩

/-- **Basic classes in `GL_n` correspond to integers.** In positive rank the Kottwitz invariant is a
bijection from the basic classes to `ℤ`. -/
theorem bijOn_kottwitzInvariant_isBasic [Nonempty ι] (hvπ : v π = WithZero.exp (-1))
    (hσπ : σ π = π) (hper : ∀ n ≠ 0, ∃ x, minimalPeriod σ x = n) :
    Set.BijOn (kottwitzInvariant (ι := ι) hv) {c | c.IsBasic π} Set.univ := by
  refine ⟨Set.mapsTo_univ _ _, fun c h c' h' ↦ h.eq_of_kottwitzInvariant_eq hv hvπ hσπ hper h',
    fun m _ ↦ ?_⟩
  obtain ⟨c, hc⟩ := exists_hasNewtonSlopes_div_card (ι := ι)
    (v.ne_zero_iff.1 (hvπ ▸ WithZero.exp_ne_zero)) hσπ m
  refine ⟨c, ⟨_, hc⟩, ?_⟩
  have h : (kottwitzInvariant hv c : ℚ) = m := by
    rw [← hc.sum_eq_kottwitzInvariant hv hvπ]
    simp [mul_div_cancel₀]
  exact_mod_cast h

end MonoidHom.TwistedConjClasses
