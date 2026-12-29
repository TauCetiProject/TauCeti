/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Semilinear
public import TauCeti.RingTheory.Isocrystal.DecentBasis
import TauCeti.RingTheory.DiscreteValuationRing.Valuation
import TauCeti.RingTheory.Isocrystal.DecentBasis.Existence
import TauCeti.RingTheory.Isocrystal.TwistedConjClasses.Newton.Slopes
import TauCeti.RingTheory.LocalRing.Frobenius.Lift

/-!
# Twisted conjugacy classes of `GL_n` and Newton vectors

Let `σ` be an endomorphism of a field `L`. An invertible matrix `b` over `L` defines the
`σ`-semilinear map `x ↦ b σ(x)` on `L ^ n`, and the Newton slopes of this map depend only
on the `σ`-conjugacy class of `b`, the set of all `g b σ(g)⁻¹`.

Let `L` be the fraction field of a complete discrete valuation ring `O` with algebraically closed
residue field of characteristic `p`, let `σ` extend an endomorphism of `O` which lifts a nontrivial
power of the Frobenius, and let `σ` fix the uniformizer `π`. Then the Newton slopes classify the
`σ`-conjugacy classes: each class has exactly one Newton vector, and this gives a bijection between
the `σ`-conjugacy classes in `GL_n(L)` and the Newton vectors of length `n`
(`TauCeti.IsDiscreteValuationRing.newtonVectorEquiv`). This is Kottwitz's description of the set
`B(GL_n)`. For `b` with Newton slopes `s i`, a decent basis provides a matrix `g` and an integer
`r > 0` for which the twisted norm `c σ(c) ⋯ σ ^ (r - 1)(c)` of `c = g b σ(g)⁻¹` is the diagonal
matrix of the `π ^ (r * s i)`.

## Main definitions

* `TauCeti.IsDiscreteValuationRing.newtonVectorEquiv`: the bijection between the `σ`-conjugacy
  classes in `GL_n(L)` and the Newton vectors of length `n`.

## Main results

* `TauCeti.IsDiscreteValuationRing.newtonVectorEquiv_mk_eq_iff`: the class of `b` corresponds to `ν`
  exactly when `ν` is a tuple of Newton slopes of `x ↦ b σ(x)`.
* `TauCeti.IsDiscreteValuationRing.newtonVectorEquiv_mk_diagonal_zpow`: for a decreasing integral
  vector `w`, the class of `diag(π ^ w)` has the Newton vector `w`.
* `TauCeti.IsDiscreteValuationRing.newtonVectorEquiv_eq_of_irreducible`: the bijection does not
  depend on the uniformizer.
* `twistedConjClassesMk_generalLinearGroup_eq_mk_one_of_twistedNorm_eq_one`, in the namespace
  `TauCeti.IsDiscreteValuationRing`: an invertible matrix `b` with
  `b * σ b * ⋯ * σ ^ (r - 1) b = 1` for some `r ≠ 0` is `σ`-conjugate to `1`.

## References

* R. E. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), 201–220,
  §§3–4.
-/

public section

open Function IsLocalRing Matrix Module MonoidHom
open scoped MatrixGroups

namespace TauCeti.IsDiscreteValuationRing

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {p f : ℕ}
  [Fact p.Prime] [CharP (ResidueField O) p] [IsAlgClosed (ResidueField O)]
  [IsAdicComplete (maximalIdeal O) O] {φ : O →+* O} {π : O}
  {L : Type*} [Field L] [Algebra O L] [IsFractionRing O L] {σ : L →+* L}

/-- Each `σ`-conjugacy class has exactly one Newton vector, and each Newton vector occurs for
exactly one class. -/
private theorem exists_equiv_forall_mk_eq_iff
    (hσ : ∀ x, σ (algebraMap O L x) = algebraMap O L (φ x)) (hf : f ≠ 0)
    (hφ : ∀ x, residue O (φ x) = residue O x ^ p ^ f) (hπ : Irreducible π) (hφπ : φ π = π)
    (n : ℕ) :
    ∃ e : (GeneralLinearGroup.map (n := Fin n) σ).TwistedConjClasses ≃
        {ν : Fin n → ℚ // IsNewtonVector ν},
      ∀ b ν, e (.mk _ b) = ν ↔ ((b : Matrix (Fin n) (Fin n) L).mulVecSemilinear
        σ).HasNewtonSlopes (algebraMap O L π) (ν : Fin n → ℚ) := by
  have hπ0 : algebraMap O L π ≠ 0 := (isUniformizer_algebraMap_of_irreducible L hπ).ne_zero
  have hσπ : σ (algebraMap O L π) = algebraMap O L π := by rw [hσ, hφπ]
  have hper (m : ℕ) (hm : m ≠ 0) : ∃ c, minimalPeriod σ c = m :=
    IsLocalRing.exists_minimalPeriod_eq_of_injective (IsFractionRing.injective O L) hσ hf hφ hm
  have hex (c : (GeneralLinearGroup.map (n := Fin n) σ).TwistedConjClasses) :
      ∃ ν : {ν : Fin n → ℚ // IsNewtonVector ν}, ∀ ν' : {ν : Fin n → ℚ // IsNewtonVector ν},
        ν = ν' ↔ c.HasNewtonSlopes (algebraMap O L π) (ν' : Fin n → ℚ) := by
    obtain ⟨b, rfl⟩ := TwistedConjClasses.mk_surjective _ c
    simp only [TwistedConjClasses.hasNewtonSlopes_mk]
    obtain ⟨ν, ⟨hν, hs⟩, huniq⟩ := LinearMap.existsUnique_isNewtonVector_hasNewtonSlopes hσ hf hφ
      hπ hφπ (mulVecSemilinear_injective σ.injective (mulVec_injective_of_isUnit b.isUnit))
      (finrank_fin_fun L)
    exact ⟨⟨ν, hν⟩, fun ν' ↦ ⟨fun h ↦ h ▸ hs,
      fun h ↦ Subtype.ext (huniq ν' ⟨ν'.property, h⟩).symm⟩⟩
  choose F hF using hex
  have hinj : Injective F := fun c c' h ↦
    ((hF c _).1 h).eq_of_hasNewtonSlopes hσπ hper ((hF c' _).1 rfl)
  have hsurj : Surjective F := fun ν ↦ (TwistedConjClasses.exists_hasNewtonSlopes hπ0 hσπ
    ν.property.exists_int_card_mul_eq).imp fun c ↦ (hF c ν).2
  have hbij : Bijective F := ⟨hinj, hsurj⟩
  exact ⟨.ofBijective F hbij, fun b ν ↦ by
    rw [Equiv.ofBijective_apply, hF, TwistedConjClasses.hasNewtonSlopes_mk]⟩

/-- **Classification of `σ`-conjugacy classes by Newton vectors.** Let `O` be a complete discrete
valuation ring with algebraically closed residue field of characteristic `p`, let `φ` be an
endomorphism of `O` which fixes a uniformizer `π` and lifts the `p ^ f`-power Frobenius, with
`f ≠ 0`, and let `σ` be its extension to the fraction field `L`. The `σ`-conjugacy classes in
`GL_n(L)` correspond to the Newton vectors of length `n`: the class of `b` corresponds to the
decreasing tuple of Newton slopes of `x ↦ b σ(x)` with respect to `π`
(`newtonVectorEquiv_mk_eq_iff`). -/
noncomputable def newtonVectorEquiv
    (hσ : ∀ x, σ (algebraMap O L x) = algebraMap O L (φ x)) (hf : f ≠ 0)
    (hφ : ∀ x, residue O (φ x) = residue O x ^ p ^ f) (hπ : Irreducible π) (hφπ : φ π = π)
    (n : ℕ) :
    (GeneralLinearGroup.map (n := Fin n) σ).TwistedConjClasses ≃
      {ν : Fin n → ℚ // IsNewtonVector ν} :=
  (exists_equiv_forall_mk_eq_iff hσ hf hφ hπ hφπ n).choose

variable (hσ : ∀ x, σ (algebraMap O L x) = algebraMap O L (φ x)) (hf : f ≠ 0)
  (hφ : ∀ x, residue O (φ x) = residue O x ^ p ^ f) (hπ : Irreducible π) (hφπ : φ π = π)

/-- The class of `b` corresponds to the Newton vector `ν` exactly when `ν` is a tuple of Newton
slopes of `x ↦ b σ(x)`. -/
theorem newtonVectorEquiv_mk_eq_iff {n : ℕ} {b : GL (Fin n) L}
    {ν : {ν : Fin n → ℚ // IsNewtonVector ν}} :
    newtonVectorEquiv hσ hf hφ hπ hφπ n (.mk _ b) = ν ↔
      ((b : Matrix (Fin n) (Fin n) L).mulVecSemilinear σ).HasNewtonSlopes
        (algebraMap O L π) (ν : Fin n → ℚ) :=
  (exists_equiv_forall_mk_eq_iff hσ hf hφ hπ hφπ n).choose_spec b ν

/-- For a decreasing integral vector `w`, the class of `diag(π ^ w)` has the Newton vector `w`. -/
theorem newtonVectorEquiv_mk_diagonal_zpow {n : ℕ} {u : Lˣ} (hu : (u : L) = algebraMap O L π)
    {w : Fin n → ℤ} (hw : Antitone w) :
    newtonVectorEquiv hσ hf hφ hπ hφπ n (.mk _ (GeneralLinearGroup.diagonal fun i ↦ u ^ w i)) =
      ⟨fun i ↦ (w i : ℚ), isNewtonVector_intCast hw⟩ := by
  rw [newtonVectorEquiv_mk_eq_iff, GeneralLinearGroup.coe_diagonal_apply]
  simp only [Units.val_zpow_eq_zpow_val, hu]
  exact LinearMap.hasNewtonSlopes_mulVecSemilinear_diagonal_zpow σ _ w

/-- The bijection between `σ`-conjugacy classes and Newton vectors is the same for all uniformizers
fixed by `φ`. -/
theorem newtonVectorEquiv_eq_of_irreducible {ϖ : O} (hϖ : Irreducible ϖ) (hφϖ : φ ϖ = ϖ) (n : ℕ) :
    newtonVectorEquiv hσ hf hφ hπ hφπ n = newtonVectorEquiv hσ hf hφ hϖ hφϖ n := by
  ext1 x
  obtain ⟨b, rfl⟩ := TwistedConjClasses.mk_surjective _ x
  rw [newtonVectorEquiv_mk_eq_iff, LinearMap.hasNewtonSlopes_iff_of_irreducible hσ hf hφ hπ hϖ,
    ← newtonVectorEquiv_mk_eq_iff hσ hf hφ hϖ hφϖ]

include hσ hf hφ hπ hφπ in
/-- **Invertible matrices of twisted norm `1` are `σ`-conjugate to `1`.** If
`b * σ b * ⋯ * σ ^ (r - 1) b = 1` for some `r ≠ 0`, then all Newton slopes of `x ↦ b σ(x)` are `0`,
so `b = g * σ(g)⁻¹` for some `g`. -/
theorem twistedConjClassesMk_generalLinearGroup_eq_mk_one_of_twistedNorm_eq_one {n : ℕ}
    {b : GL (Fin n) L} {r : ℕ} (hr : r ≠ 0)
    (hb : (GeneralLinearGroup.map (n := Fin n) σ).twistedNorm r b = 1) :
    TwistedConjClasses.mk (GeneralLinearGroup.map σ) b = .mk _ 1 := by
  have key {c : GL (Fin n) L} (hc : (GeneralLinearGroup.map (n := Fin n) σ).twistedNorm r c = 1) :
      newtonVectorEquiv hσ hf hφ hπ hφπ n (.mk _ c) =
        ⟨_, isNewtonVector_intCast (antitone_const (c := 0))⟩ := by
    refine (newtonVectorEquiv_mk_eq_iff hσ hf hφ hπ hφπ).mpr ?_
    -- The twisted norm of the matrix `c` is the diagonal matrix with entries `π ^ 0`.
    have hnorm : (σ.mapMatrix : Matrix (Fin n) (Fin n) L →+* _).toMonoidHom.twistedNorm r c =
        diagonal fun _ ↦ algebraMap O L π ^ (0 : ℤ) := by
      have h := map_twistedNorm (Units.coeHom (Matrix (Fin n) (Fin n) L))
        (τ := GeneralLinearGroup.map σ)
        (τ' := (σ.mapMatrix : Matrix (Fin n) (Fin n) L →+* _).toMonoidHom)
        (fun _ ↦ by ext; simp) r c
      rw [hc, map_one, Units.coeHom_apply] at h
      rw [← h, zpow_zero, diagonal_one]
    -- So the Newton slopes are `0 / r = 0`.
    rw [← toMatrix_basisFun_mulVecSemilinear σ (c : Matrix (Fin n) (Fin n) L)] at hnorm
    have hslopes := LinearMap.hasNewtonSlopes_of_twistedNorm_toMatrix_eq_diagonal _ hr hnorm
    simpa only [Int.cast_zero, zero_div] using hslopes
  exact (newtonVectorEquiv hσ hf hφ hπ hφπ n).injective
    ((key hb).trans (key (twistedNorm_one _ r)).symm)

/-- Let `Φ` be a `σ`-semilinear automorphism of an `n`-dimensional space. The class of its matrix in
any basis corresponds to the Newton vector `ν` exactly when `ν` is a tuple of Newton slopes of `Φ`.
-/
theorem newtonVectorEquiv_mk_toMatrixGLₛₗ_eq_iff {σ' : L →+* L} [RingHomInvPair σ σ']
    [RingHomInvPair σ' σ] {n : ℕ} {V : Type*} [AddCommGroup V] [Module L V]
    {Φ : V ≃ₛₗ[σ] V} (e : Basis (Fin n) L V)
    {ν : {ν : Fin n → ℚ // IsNewtonVector ν}} :
    newtonVectorEquiv hσ hf hφ hπ hφπ n (.mk _ (Φ.toMatrixGLₛₗ e)) = ν ↔
      Φ.toLinearMap.HasNewtonSlopes (algebraMap O L π) (ν : Fin n → ℚ) := by
  rw [newtonVectorEquiv_mk_eq_iff, LinearEquiv.coe_toMatrixGLₛₗ, ← LinearEquiv.coe_toLinearMap,
    LinearMap.hasNewtonSlopes_mulVecSemilinear_toMatrix_iff]

end TauCeti.IsDiscreteValuationRing
