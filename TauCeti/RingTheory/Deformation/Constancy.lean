/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Deformation.FirstOrder
public import TauCeti.RingTheory.PowerSeries.Jet
import TauCeti.RingTheory.Polynomial.Truncated.Derivative
import TauCeti.RingTheory.PowerSeries.Matrix.Basic

/-!
# The constancy criterion for power-series deformations

Let `K` be a commutative `ℚ`-algebra, `G` a group with a normal subgroup `N`, and
`ρ_∞ : G →* GL_r(K⟦t⟧)` a representation with constant determinant reducing to `ρ₀ : G →* GL_r(K)`
modulo `t`. Write `B_k = K[t]/(t^{k+1})` (`AdjoinRoot (X ^ (k + 1))`). The *constancy criterion*
of Landesman and Litt says: if for every `k ≥ 0` and every deformation `γ : G →* GL_r(B_k)` of `ρ₀`
whose restriction to `N` is constant, the group `H¹(N, ad⁰ γ)` has no nonzero `G ⧸ N`-invariants,
then the restriction of `ρ_∞` to `N` is conjugate over `K⟦t⟧` to the constant representation `ρ₀`,
by a matrix congruent to the identity modulo `t`
(`TauCeti.exists_conj_eq_map_C_of_forall_invariants_eq_bot`).

The conjugating matrix is an infinite product `⋯ (1 + t³ Z₂) (1 + t² Z₁) (1 + t Z₀)` of corrections
with constant `Zₖ`, which converges `t`-adically. Suppose `ρ_∞(m) ≡ ρ₀(m)` modulo `t^{k+1}` for
`m ∈ N`, and write `ρ_∞(m) ≡ ρ₀(m) + t^{k+1} W(m)` modulo `t^{k+2}`. Reducing `ρ_∞` modulo
`t^{k+1}` gives a deformation `γ` of `ρ₀` over `B_k` that is constant on `N`. Applying the
truncated derivative `d_{k+1} : B_{k+1} → B_k[ε]`, `f ↦ f + ε f′`
(`TauCeti.truncatedDerivative`), to `ρ_∞` modulo `t^{k+2}` gives a first-order deformation of `γ`
with constant determinant, whose restriction to `N` is `γ + ε (k + 1) t^k W`. By Lemma 3.1.2 of
Landesman–Litt (`TauCeti.DualNumberLift.exists_trace_eq_zero_restrict_eq_smul_const`) it is the
conjugate of the constant lift by some `1 + εY`, so `(k + 1) t^k W(m) = Y ρ₀(m) - ρ₀(m) Y` over
`B_k`. Comparing coefficients of `t^k` gives a constant matrix `Z` with
`W(m) = ρ₀(m) Z - Z ρ₀(m)`, and conjugating by `1 + t^{k+1} Z` makes `ρ_∞(m) ≡ ρ₀(m)` modulo
`t^{k+2}`. Each correction is congruent to the identity modulo `t^{k+1}`, so the partial products
converge.

The hypothesis is stated with the trace-zero adjoint representation `ad⁰ γ`, as in
`TauCeti.DualNumberLift.exists_trace_eq_zero_restrict_eq_smul_const`. Since the rank is a unit in
the `ℚ`-algebra `B_k`, `ad γ` is the direct sum of `ad⁰ γ` and the scalars, so this hypothesis is
implied by the same one for `ad γ`. It cannot be dropped: `TauCeti.Examples.PowerSeriesDeformation`
gives a constant-determinant deformation of the trivial representation of `ℤ` that is not conjugate
to a constant one.

## Main results

* `TauCeti.exists_conj_eq_map_C_of_forall_invariants_eq_bot`: the constancy criterion.

## References

* A. Landesman and D. Litt, *Canonical representations of surface groups*, Annals of Mathematics
  199 (2024), arXiv:2205.15352v4, Proposition 3.2.1, pp. 21–23.
-/

public section

open Matrix PowerSeries TrivSqZeroExt groupCohomology TauCeti.groupCohomology
open scoped Polynomial

namespace TauCeti

universe u

variable {K G n : Type u} [CommRing K] [Group G] [Fintype n] [DecidableEq n]

/-- The invertible matrix of power series with the given matrix of constant coefficients `1`. -/
private noncomputable def glOfMapConstantCoeff (M : Matrix n n K⟦X⟧)
    (hM : M.map constantCoeff = 1) : GL n K⟦X⟧ :=
  (isUnit_matrix_iff_isUnit_map_constantCoeff.2 (hM ▸ isUnit_one)).unit

private theorem coe_glOfMapConstantCoeff (M : Matrix n n K⟦X⟧) (hM : M.map constantCoeff = 1) :
    (glOfMapConstantCoeff M hM : Matrix n n K⟦X⟧) = M :=
  IsUnit.unit_spec _

/-- An invertible matrix of power series that is the identity modulo `t^{k+1}` is the identity
modulo `t`. -/
private theorem map_constantCoeff_eq_one_of_map_jet_eq_one {k : ℕ} {U : GL n K⟦X⟧}
    (hU : GeneralLinearGroup.map (jet K (k + 1)).toRingHom U = 1) :
    GeneralLinearGroup.map (constantCoeff (R := K)) U = 1 := by
  ext i j
  have := congrArg (jetConstantCoeff K k) ((GeneralLinearGroup.ext_iff _ _).1 hU i j)
  simpa [Matrix.one_apply, apply_ite] using this

/-- **The first-order analysis.** Let `ρ` agree with `ρ₀` on `N` modulo `t^{k+1}`. The
truncated derivative of `ρ` modulo `t^{k+2}` is a first-order deformation of `γ = ρ mod t^{k+1}`
with constant determinant, so by Landesman–Litt's Lemma 3.1.2 its restriction to `N` is the
conjugate of the constant lift by some `1 + εY`: the `(k + 1)`-jet of `ρ′` is the commutator of
`Y` with `ρ₀` on `N`. -/
private theorem exists_jet_derivative_eq (N : Subgroup G) [N.Normal] (ρ₀ : G →* GL n K)
    (hN : ∀ (k : ℕ) (γ : G →* GL n (AdjoinRoot (Polynomial.X ^ (k + 1) : K[X]))),
      (GeneralLinearGroup.map (jetConstantCoeff K k)).comp γ = ρ₀ →
      (∀ g ∈ N, γ g = GeneralLinearGroup.map (algebraMap K _) (ρ₀ g)) →
      (quotientConjNormalRepresentation N (Rep.of (adZeroRepresentation γ)) 1).invariants = ⊥)
    (ρ : G →* GL n K⟦X⟧) (h₀ : (GeneralLinearGroup.map (constantCoeff (R := K))).comp ρ = ρ₀)
    (hdet : ∀ g, (ρ g : Matrix n n K⟦X⟧).det = C (ρ₀ g : Matrix n n K).det) (k : ℕ)
    (hk : ∀ g ∈ N, GeneralLinearGroup.map (jet K (k + 1)).toRingHom (ρ g) =
      GeneralLinearGroup.map (algebraMap K _) (ρ₀ g)) :
    ∃ Y : Matrix n n (AdjoinRoot (Polynomial.X ^ (k + 1) : K[X])), ∀ g ∈ N, ∀ i j,
      jet K (k + 1) (d⁄dX ((ρ g : Matrix n n K⟦X⟧) i j)) =
        (Y * (ρ₀ g : Matrix n n K).map (algebraMap K _) -
            (ρ₀ g : Matrix n n K).map (algebraMap K _) * Y :
          Matrix n n (AdjoinRoot (Polynomial.X ^ (k + 1) : K[X]))) i j := by
  -- `γ` is `ρ` modulo `t^{k+1}`, a deformation of `ρ₀` over `B_k` that is constant on `N`.
  set γ : G →* GL n (AdjoinRoot (Polynomial.X ^ (k + 1) : K[X])) :=
    (GeneralLinearGroup.map (jet K (k + 1)).toRingHom).comp ρ
  have hγ₀ : (GeneralLinearGroup.map (jetConstantCoeff K k)).comp γ = ρ₀ := by
    rw [← h₀]
    ext g i j
    simp [γ]
  -- `σ = d_{k+1} ∘ ρ` is a first-order deformation of `γ` with constant determinant.
  let Φ : K⟦X⟧ →+* DualNumber (AdjoinRoot (Polynomial.X ^ (k + 1) : K[X])) :=
    ((truncatedDerivative K k).comp (jet K (k + 1 + 1))).toRingHom
  have hΦ (f : K⟦X⟧) : Φ f = inl (jet K (k + 1) f) + inr (jet K (k + 1) (d⁄dX f)) :=
    truncatedDerivative_jet k f
  let σ : DualNumberLift γ := ⟨(GeneralLinearGroup.map Φ).comp ρ, by
    ext g i j
    simp [γ, hΦ]⟩
  have hσ : σ.HasConstDet := (DualNumberLift.hasConstDet_iff σ).2 fun g ↦ by
    simp only [σ, γ, MonoidHom.comp_apply, GeneralLinearGroup.val_map_apply]
    rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← RingHom.map_det, ← RingHom.map_det,
      hdet, hΦ, derivative_C, map_zero, inr_zero, add_zero]
    rfl
  obtain ⟨Y, -, hY⟩ :=
    DualNumberLift.exists_trace_eq_zero_restrict_eq_smul_const N (hN k γ hγ₀ hk) hσ
  refine ⟨Y, fun g hg i j ↦ ?_⟩
  -- Compare the `ε`-parts of `σ(g)` and of `(1 + εY) γ(g) (1 + εY)⁻¹`.
  have hc := congrFun (congrArg DualNumberLift.cocycleFun hY) ⟨g, hg⟩
  rw [DualNumberLift.cocycleFun_firstOrderMatrix_smul, DualNumberLift.cocycleFun_const,
    zero_sub, Pi.neg_apply, d₀₁_hom_apply, Rep.of_ρ, adRepresentation_apply,
    DualNumberLift.cocycleFun_restrict] at hc
  have h := congrArg (fun M : GL n (DualNumber (AdjoinRoot (Polynomial.X ^ (k + 1) : K[X]))) ↦
      ((M : Matrix n n (DualNumber (AdjoinRoot (Polynomial.X ^ (k + 1) : K[X])))) i j).snd)
    (DualNumberLift.toHom_eq_firstOrderMatrix σ g)
  simp only [Function.comp_apply, Subgroup.coe_subtype, MonoidHom.comp_apply] at hc
  simp only [coe_firstOrderMatrix, snd_dualNumberMatrix_apply, hc, neg_sub, sub_mul, mul_assoc,
    Units.inv_mul, mul_one] at h
  have hγg : (γ g : Matrix n n (AdjoinRoot (Polynomial.X ^ (k + 1) : K[X]))) =
      (ρ₀ g : Matrix n n K).map (algebraMap K _) := by
    rw [← GeneralLinearGroup.val_map_apply, ← hk g hg]
    rfl
  rw [← hγg, ← h]
  simp [σ, hΦ]

/-- **Comparing coefficients of `t^k`.** If the `(k + 1)`-jet of `ρ′` is the commutator of a
matrix `Y` over `B_k` with `ρ₀`, then `(k + 1)` times the coefficient matrix `W` of `t^{k+1}` in
`ρ` is the commutator of a constant matrix with `ρ₀`. -/
private theorem exists_smul_map_coeff_eq (N : Subgroup G) (ρ₀ : G →* GL n K)
    (ρ : G →* GL n K⟦X⟧) (k : ℕ) (Y : Matrix n n (AdjoinRoot (Polynomial.X ^ (k + 1) : K[X])))
    (hY : ∀ g ∈ N, ∀ i j, jet K (k + 1) (d⁄dX ((ρ g : Matrix n n K⟦X⟧) i j)) =
      (Y * (ρ₀ g : Matrix n n K).map (algebraMap K _) -
          (ρ₀ g : Matrix n n K).map (algebraMap K _) * Y :
        Matrix n n (AdjoinRoot (Polynomial.X ^ (k + 1) : K[X]))) i j) :
    ∃ Yk : Matrix n n K, ∀ g ∈ N, ((k + 1 : ℕ) : K) • (ρ g : Matrix n n K⟦X⟧).map (coeff (k + 1)) =
      Yk * (ρ₀ g : Matrix n n K) - (ρ₀ g : Matrix n n K) * Yk := by
  -- Lift `Y` to a matrix `Y'` of power series; `Yk` is its coefficient matrix of `t^k`.
  choose Y' hY' using fun i j ↦ jet_surjective (R := K) (N := k + 1) (Y i j)
  refine ⟨(Matrix.of Y').map (coeff k), fun g hg ↦ ?_⟩
  ext i j
  have h := hY g hg i j
  have hR : (Y * (ρ₀ g : Matrix n n K).map (algebraMap K _) -
        (ρ₀ g : Matrix n n K).map (algebraMap K _) * Y :
      Matrix n n (AdjoinRoot (Polynomial.X ^ (k + 1) : K[X]))) i j =
      jet K (k + 1) ((Matrix.of Y' * (ρ₀ g : Matrix n n K).map C -
        (ρ₀ g : Matrix n n K).map C * Matrix.of Y') i j) := by
    simp [Matrix.mul_apply, map_sum, ← hY', jet_C]
  rw [hR, jet_eq_jet_iff] at h
  have := h k k.lt_succ_self
  simp only [coeff_derivative, Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply,
    Matrix.map_apply, map_sub, map_sum, coeff_mul_C, coeff_C_mul] at this
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.map_apply,
    Matrix.of_apply, smul_eq_mul]
  rw [← this]
  push_cast
  ring

/-- **The correction.** If `ρ` agrees with `ρ₀` on `N` modulo `t^{k+1}`, and the coefficient
matrix `W` of `t^{k+1}` in `ρ` satisfies `W + Z ρ₀ - ρ₀ Z = 0` on `N`, then conjugating by
`1 + t^{k+1} Z` makes `ρ` agree with `ρ₀` on `N` modulo `t^{k+2}`. -/
private theorem exists_conj_map_jet_eq (N : Subgroup G) (ρ₀ : G →* GL n K)
    (ρ : G →* GL n K⟦X⟧) (k : ℕ)
    (hk : ∀ g ∈ N, GeneralLinearGroup.map (jet K (k + 1)).toRingHom (ρ g) =
      GeneralLinearGroup.map (algebraMap K _) (ρ₀ g)) (Z : Matrix n n K)
    (hZ : ∀ g ∈ N, (ρ g : Matrix n n K⟦X⟧).map (coeff (k + 1)) + Z * (ρ₀ g : Matrix n n K) -
      (ρ₀ g : Matrix n n K) * Z = 0) :
    ∃ U : GL n K⟦X⟧, GeneralLinearGroup.map (jet K (k + 1)).toRingHom U = 1 ∧
      ∀ g ∈ N, GeneralLinearGroup.map (jet K (k + 1 + 1)).toRingHom (U * ρ g * U⁻¹) =
        GeneralLinearGroup.map (algebraMap K _) (ρ₀ g) := by
  have hU : ((1 : Matrix n n K⟦X⟧) + (X ^ (k + 1) : K⟦X⟧) • Z.map C).map constantCoeff = 1 := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  refine ⟨glOfMapConstantCoeff _ hU, ?_, fun g hg ↦ ?_⟩
  · ext i j
    by_cases h : i = j <;> simp [coe_glOfMapConstantCoeff, h, jet_X_pow_eq_zero_of_le le_rfl]
  -- Modulo `t^{k+2}`, with `a = t^{k+1}`: `U = 1 + a Z`, `ρ = ρ₀ + a W` and `a² = 0`.
  set a := jet K (k + 1 + 1) (X ^ (k + 1)) with ha
  have ha2 : a * a = 0 := by
    rw [ha, ← map_mul, ← pow_add]
    exact jet_X_pow_eq_zero_of_le (by omega)
  have hUa : (glOfMapConstantCoeff _ hU : Matrix n n K⟦X⟧).map (jet K (k + 1 + 1)) =
      1 + a • Z.map (algebraMap K _) := by
    ext i j
    by_cases h : i = j <;> simp [coe_glOfMapConstantCoeff, h, jet_C, a]
  have hρa : (ρ g : Matrix n n K⟦X⟧).map (jet K (k + 1 + 1)) =
      (ρ₀ g : Matrix n n K).map (algebraMap K _) +
        a • ((ρ g : Matrix n n K⟦X⟧).map (coeff (k + 1))).map (algebraMap K _) := by
    ext i j
    have hij : jet K (k + 1 + 1) ((ρ g : Matrix n n K⟦X⟧) i j) = jet K (k + 1 + 1)
        (C ((ρ₀ g : Matrix n n K) i j) +
          X ^ (k + 1) * C (coeff (k + 1) ((ρ g : Matrix n n K⟦X⟧) i j))) := by
      rw [jet_eq_jet_iff]
      intro d hd
      rcases (Nat.lt_succ_iff.1 hd).lt_or_eq with hd | rfl
      · have hk' := (GeneralLinearGroup.ext_iff _ _).1 (hk g hg) i j
        simp only [GeneralLinearGroup.map_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          AdjoinRoot.algebraMap_eq, ← jet_C] at hk'
        rw [jet_eq_jet_iff.1 hk' d hd]
        simp [show d ≠ k + 1 by omega]
      · simp
    simp [hij, jet_C, a]
  rw [map_mul, map_mul, map_inv, mul_inv_eq_iff_eq_mul]
  ext1
  simp only [Units.val_mul, GeneralLinearGroup.val_map_apply, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, hUa, hρa]
  have hZa := congrArg (fun M : Matrix n n K ↦
    a • (algebraMap K (AdjoinRoot (Polynomial.X ^ (k + 1 + 1) : K[X]))).mapMatrix M) (hZ g hg)
  simp only [map_sub, map_add, map_mul, map_zero, smul_zero, smul_sub, smul_add,
    RingHom.mapMatrix_apply] at hZa
  simp only [add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ha2,
    zero_smul, add_zero]
  rw [← sub_eq_zero, ← hZa]
  abel

/-- **The inductive step of the constancy criterion.** If `ρ` agrees with the constant
representation `ρ₀` on `N` modulo `t^{k+1}`, then conjugating by a matrix congruent to the
identity modulo `t^{k+1}` makes it agree with `ρ₀` on `N` modulo `t^{k+2}`. -/
private theorem exists_step [Algebra ℚ K] (N : Subgroup G) [N.Normal] (ρ₀ : G →* GL n K)
    (hN : ∀ (k : ℕ) (γ : G →* GL n (AdjoinRoot (Polynomial.X ^ (k + 1) : K[X]))),
      (GeneralLinearGroup.map (jetConstantCoeff K k)).comp γ = ρ₀ →
      (∀ g ∈ N, γ g = GeneralLinearGroup.map (algebraMap K _) (ρ₀ g)) →
      (quotientConjNormalRepresentation N (Rep.of (adZeroRepresentation γ)) 1).invariants = ⊥)
    (ρ : G →* GL n K⟦X⟧) (h₀ : (GeneralLinearGroup.map (constantCoeff (R := K))).comp ρ = ρ₀)
    (hdet : ∀ g, (ρ g : Matrix n n K⟦X⟧).det = C (ρ₀ g : Matrix n n K).det) (k : ℕ)
    (hk : ∀ g ∈ N, GeneralLinearGroup.map (jet K (k + 1)).toRingHom (ρ g) =
      GeneralLinearGroup.map (algebraMap K _) (ρ₀ g)) :
    ∃ U : GL n K⟦X⟧, GeneralLinearGroup.map (jet K (k + 1)).toRingHom U = 1 ∧
      ∀ g ∈ N, GeneralLinearGroup.map (jet K (k + 1 + 1)).toRingHom (U * ρ g * U⁻¹) =
        GeneralLinearGroup.map (algebraMap K _) (ρ₀ g) := by
  obtain ⟨Y, hY⟩ := exists_jet_derivative_eq N ρ₀ hN ρ h₀ hdet k hk
  obtain ⟨Yk, hYk⟩ := exists_smul_map_coeff_eq N ρ₀ ρ k Y hY
  -- Divide by `k + 1`: `Z = -(k + 1)⁻¹ Yk` satisfies `W + Z ρ₀ - ρ₀ Z = 0` on `N`.
  set c : K := algebraMap ℚ K (k + 1 : ℚ)⁻¹ with hc_def
  have hc : c * ((k + 1 : ℕ) : K) = 1 := by
    rw [hc_def, ← map_natCast (algebraMap ℚ K), ← map_mul, Nat.cast_succ,
      inv_mul_cancel₀ (by positivity), map_one]
  refine exists_conj_map_jet_eq N ρ₀ ρ k hk (-(c • Yk)) fun g hg ↦ ?_
  have := congrArg (c • ·) (hYk g hg)
  simp only [smul_smul, hc, one_smul, smul_sub] at this
  rw [this, neg_mul, mul_neg, Matrix.smul_mul, Matrix.mul_smul]
  abel

/-- **The `t`-adic limit of the partial products.** A sequence of invertible matrices of power
series, the first congruent to the identity modulo `t` and each congruent to the next modulo
`t^{k+1}`, converges: some invertible matrix congruent to the identity modulo `t` is congruent to
the `k`-th term modulo `t^{k+1}` for every `k`. -/
private theorem exists_forall_map_jet_eq (P : ℕ → GL n K⟦X⟧)
    (hP0 : GeneralLinearGroup.map (constantCoeff (R := K)) (P 0) = 1)
    (hP : ∀ k, GeneralLinearGroup.map (jet K (k + 1)).toRingHom (P (k + 1)) =
      GeneralLinearGroup.map (jet K (k + 1)).toRingHom (P k)) :
    ∃ L : GL n K⟦X⟧, GeneralLinearGroup.map (constantCoeff (R := K)) L = 1 ∧
      ∀ k, GeneralLinearGroup.map (jet K (k + 1)).toRingHom L =
        GeneralLinearGroup.map (jet K (k + 1)).toRingHom (P k) := by
  have hcompat (i j : n) (k : ℕ) : AdjoinRoot.algHomOfDvd K (Polynomial.X ^ (k + 1) : K[X])
      (Polynomial.X ^ k) (pow_dvd_pow Polynomial.X k.le_succ)
        (jet K (k + 1) ((P (k + 1) : Matrix n n K⟦X⟧) i j)) =
      jet K k ((P k : Matrix n n K⟦X⟧) i j) := by
    have h := (GeneralLinearGroup.ext_iff _ _).1 (hP k) i j
    simp only [GeneralLinearGroup.map_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      jet_eq_jet_iff] at h
    rw [algHomOfDvd_jet k.le_succ, jet_eq_jet_iff]
    exact fun d hd ↦ h d (by omega)
  choose L hL using fun i j ↦ exists_forall_jet_eq (R := K)
    (fun k ↦ jet K k ((P k : Matrix n n K⟦X⟧) i j)) (hcompat i j)
  have hLP (k : ℕ) (i j : n) :
      jet K (k + 1) (L i j) = jet K (k + 1) ((P k : Matrix n n K⟦X⟧) i j) := by
    rw [hL]
    simpa using (GeneralLinearGroup.ext_iff _ _).1 (hP k) i j
  have hL1 : (Matrix.of L).map constantCoeff = 1 := by
    ext i j
    have h := congrArg (jetConstantCoeff K 0) (hLP 0 i j)
    have h1 := (GeneralLinearGroup.ext_iff _ _).1 hP0 i j
    simp only [jetConstantCoeff_jet, GeneralLinearGroup.map_apply] at h h1
    simpa [h] using h1
  refine ⟨glOfMapConstantCoeff _ hL1, ?_, fun k ↦ ?_⟩
  · ext i j
    simpa [coe_glOfMapConstantCoeff] using congrFun (congrFun hL1 i) j
  · ext i j
    simpa [coe_glOfMapConstantCoeff] using hLP k i j

/-- **The constancy criterion** (Landesman–Litt, Proposition 3.2.1). Let `K` be a commutative
`ℚ`-algebra, `N` a normal subgroup of `G`, and `ρ : G →* GL_r(K⟦t⟧)` a representation with
constant determinant reducing to `ρ₀` modulo `t`. Suppose that for every `k` and every deformation
`γ : G →* GL_r(K[t]/(t^{k+1}))` of `ρ₀` whose restriction to `N` is constant, `H¹(N, ad⁰ γ)` has
no nonzero `G ⧸ N`-invariants. Then some `P ∈ GL_r(K⟦t⟧)` congruent to the identity modulo `t`
conjugates the restriction of `ρ` to `N` to the constant representation `ρ₀`. -/
theorem exists_conj_eq_map_C_of_forall_invariants_eq_bot [Algebra ℚ K] (N : Subgroup G)
    [N.Normal] (ρ₀ : G →* GL n K) (ρ : G →* GL n K⟦X⟧)
    (h₀ : (GeneralLinearGroup.map (constantCoeff (R := K))).comp ρ = ρ₀)
    (hdet : ∀ g, (ρ g : Matrix n n K⟦X⟧).det = C (ρ₀ g : Matrix n n K).det)
    (hN : ∀ (k : ℕ) (γ : G →* GL n (AdjoinRoot (Polynomial.X ^ (k + 1) : K[X]))),
      (GeneralLinearGroup.map (jetConstantCoeff K k)).comp γ = ρ₀ →
      (∀ g ∈ N, γ g = GeneralLinearGroup.map (algebraMap K _) (ρ₀ g)) →
      (quotientConjNormalRepresentation N (Rep.of (adZeroRepresentation γ)) 1).invariants = ⊥) :
    ∃ P : GL n K⟦X⟧, GeneralLinearGroup.map (constantCoeff (R := K)) P = 1 ∧
      ∀ g ∈ N, P * ρ g * P⁻¹ = GeneralLinearGroup.map C (ρ₀ g) := by
  -- `Good k Q`: `Q ≡ 1` modulo `t`, and `Q ρ Q⁻¹ ≡ ρ₀` on `N` modulo `t^{k+1}`.
  let Good (k : ℕ) (Q : GL n K⟦X⟧) : Prop :=
    GeneralLinearGroup.map (constantCoeff (R := K)) Q = 1 ∧
      ∀ g ∈ N, GeneralLinearGroup.map (jet K (k + 1)).toRingHom (Q * ρ g * Q⁻¹) =
        GeneralLinearGroup.map (algebraMap K _) (ρ₀ g)
  -- One step of the recursion: a correction `U ≡ 1` modulo `t^{k+1}` with `Good (k + 1) (U Q)`.
  have step (k : ℕ) (Q : GL n K⟦X⟧) : ∃ U : GL n K⟦X⟧, Good k Q →
      GeneralLinearGroup.map (jet K (k + 1)).toRingHom U = 1 ∧ Good (k + 1) (U * Q) := by
    by_cases hQ : Good k Q
    · let ρQ : G →* GL n K⟦X⟧ := (MulAut.conj Q).toMonoidHom.comp ρ
      have hρQ₀ : (GeneralLinearGroup.map (constantCoeff (R := K))).comp ρQ = ρ₀ := by
        rw [← h₀]
        ext1 g
        simp [ρQ, hQ.1]
      have hρQdet (g : G) : (ρQ g : Matrix n n K⟦X⟧).det = C (ρ₀ g : Matrix n n K).det := by
        simp only [ρQ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
          Units.val_mul, det_units_conj, hdet]
      obtain ⟨U, hU1, hU⟩ := exists_step N ρ₀ hN ρQ hρQ₀ hρQdet k hQ.2
      refine ⟨U, fun _ ↦ ⟨hU1, ?_, fun g hg ↦ ?_⟩⟩
      · rw [map_mul, map_constantCoeff_eq_one_of_map_jet_eq_one hU1, hQ.1, one_mul]
      · simpa [ρQ, mul_assoc] using hU g hg
    · exact ⟨1, fun h ↦ absurd h hQ⟩
  choose U hU using step
  -- The partial products `P k = U_{k-1} ⋯ U_0` satisfy `Good k (P k)`.
  let P : ℕ → GL n K⟦X⟧ := fun k ↦ Nat.rec (motive := fun _ ↦ GL n K⟦X⟧) 1 (fun k Q ↦ U k Q * Q) k
  have hP0 : P 0 = 1 := rfl
  have hPsucc (k : ℕ) : P (k + 1) = U k (P k) * P k := rfl
  have hP (k : ℕ) : Good k (P k) := by
    induction k with
    | zero =>
      refine ⟨by rw [hP0, map_one], fun g _ ↦ ?_⟩
      rw [hP0, inv_one, mul_one, one_mul, ← h₀]
      ext i j
      simp only [GeneralLinearGroup.map_apply, MonoidHom.comp_apply, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, AdjoinRoot.algebraMap_eq, ← jet_C, jet_eq_jet_iff]
      intro d hd
      obtain rfl : d = 0 := by omega
      simp [coeff_zero_eq_constantCoeff]
    | succ k ih => exact hPsucc k ▸ (hU k (P k) ih).2
  obtain ⟨L, hL1, hL⟩ := exists_forall_map_jet_eq P (hP 0).1 fun k ↦ by
    rw [hPsucc, map_mul, (hU k (P k) (hP k)).1, one_mul]
  refine ⟨L, hL1, fun g hg ↦ ?_⟩
  -- Both sides have the same `(k + 1)`-jet for every `k`.
  refine GeneralLinearGroup.ext fun i j ↦ PowerSeries.ext fun k ↦ jet_eq_jet_iff.1 ?_ k
    k.lt_succ_self
  have h := (GeneralLinearGroup.ext_iff _ _).1 ((hP k).2 g hg) i j
  rw [map_mul, map_mul, map_inv, ← hL] at h
  simpa [← map_mul, ← map_inv, jet_C] using h

end TauCeti
