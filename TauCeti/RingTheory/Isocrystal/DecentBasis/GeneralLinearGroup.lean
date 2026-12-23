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
import TauCeti.GroupTheory.Perm.Semiconj
import TauCeti.RingTheory.DiscreteValuationRing.DifferenceEquation
import TauCeti.RingTheory.DiscreteValuationRing.Valuation
import TauCeti.RingTheory.Isocrystal.DecentBasis.Classification
import TauCeti.RingTheory.Isocrystal.DecentBasis.Existence
import TauCeti.RingTheory.Isocrystal.DecentBasis.Realization
import TauCeti.RingTheory.Teichmuller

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

* `LinearMap.hasNewtonSlopes_mulVecSemilinear_toMatrix_iff`: a semilinear map and the map
  `x ↦ A σ(x)` given by its matrix `A` have the same Newton slopes.
* `TauCeti.IsNewtonVector.exists_hasNewtonSlopes_mulVecSemilinear`: every Newton vector is the tuple
  of Newton slopes of an invertible matrix.
* `TauCeti.IsDiscreteValuationRing.newtonVectorEquiv_mk_eq_iff`: the class of `b` corresponds to `ν`
  exactly when `ν` is a tuple of Newton slopes of `x ↦ b σ(x)`.

## References

* R. E. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), 201–220,
  §§3–4.
-/

public section

open Function IsLocalRing Matrix Module MonoidHom
open scoped MatrixGroups

section Field

variable {L : Type*} [Field L] {π : L} {n : ℕ}

/-- A semilinear map `Φ` and the map `x ↦ A σ(x)` given by the matrix `A` of `Φ` in a basis have the
same Newton slopes. -/
theorem LinearMap.hasNewtonSlopes_mulVecSemilinear_toMatrix_iff {σ : L →+* L} {ι κ V : Type*}
    [Fintype ι] [AddCommGroup V] [Module L V] (Φ : V →ₛₗ[σ] V) (e : Basis ι L V) {s : κ → ℚ} :
    ((e.toMatrix (Φ ∘ e)).mulVecSemilinear σ).HasNewtonSlopes π s ↔ Φ.HasNewtonSlopes π s := by
  have h (x : V) : e.equivFun (Φ x) = (e.toMatrix (Φ ∘ e)).mulVecSemilinear σ (e.equivFun x) := by
    ext i
    rw [mulVecSemilinear_apply, e.equivFun_apply, e.equivFun_apply, Φ.repr_apply_eq_sum_toMatrix]
    simp [mulVec, dotProduct]
  refine ⟨fun hs ↦ hs.of_linearEquiv e.equivFun.symm fun x ↦ ?_, fun hs ↦
    hs.of_linearEquiv e.equivFun h⟩
  rw [LinearEquiv.symm_apply_eq, h, LinearEquiv.apply_symm_apply]

/-- **Every Newton vector is the Newton vector of a matrix.** If the automorphism `σ` fixes `π ≠ 0`,
then for every Newton vector `ν` there is an invertible matrix `b` such that `ν` is a tuple of
Newton slopes of `x ↦ b σ(x)`. -/
theorem TauCeti.IsNewtonVector.exists_hasNewtonSlopes_mulVecSemilinear {σ : L ≃+* L}
    {ν : Fin n → ℚ} (hν : IsNewtonVector ν) (hπ : π ≠ 0) (hσπ : σ π = π) :
    ∃ b : GL (Fin n) L, ((b : Matrix (Fin n) (Fin n) L).mulVecSemilinear
      (σ : L →+* L)).HasNewtonSlopes π ν := by
  have := RingHomInvPair.of_ringEquiv σ
  have := RingHomInvPair.of_ringEquiv_symm σ
  obtain ⟨Φ, hΦ, h⟩ := exists_bijective_hasNewtonSlopes hπ hσπ hν.exists_int_card_mul_eq
  refine ⟨(LinearEquiv.ofBijective Φ hΦ).toMatrixGLₛₗ (Pi.basisFun L (Fin n)), ?_⟩
  have hΦ' : ⇑(LinearEquiv.ofBijective Φ hΦ) = Φ := funext (LinearEquiv.ofBijective_apply Φ)
  rw [LinearEquiv.coe_toMatrixGLₛₗ, hΦ']
  exact (Φ.hasNewtonSlopes_mulVecSemilinear_toMatrix_iff _).2 h

end Field

namespace TauCeti.IsDiscreteValuationRing

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {p f : ℕ}
  [Fact p.Prime] [CharP (ResidueField O) p] [IsAlgClosed (ResidueField O)]
  [IsAdicComplete (maximalIdeal O) O] {φ : O →+* O} {π : O}
  {L : Type*} [Field L] [Algebra O L] [IsFractionRing O L] {σ : L →+* L}

/-- `σ` is an automorphism of `L`, since the difference polynomial `x ↦ σ x` is surjective. -/
private theorem exists_ringEquiv_coe_eq
    (hσ : ∀ x, σ (algebraMap O L x) = algebraMap O L (φ x)) (hf : f ≠ 0)
    (hφ : ∀ x, residue O (φ x) = residue O x ^ p ^ f) (hπ : Irreducible π) (hφπ : φ π = π) :
    ∃ τ : L ≃+* L, (τ : L →+* L) = σ :=
  ⟨.ofBijective σ ⟨σ.injective, by
    simpa using surjective_sum_mul_iterate hσ hf hφ hπ hφπ {1} 1 ⟨1, by simp⟩⟩,
    RingHom.ext fun x ↦ RingEquiv.ofBijective_apply σ _ x⟩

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
  have hv := valuation_map_eq_of_irreducible hσ (hφπ.symm ▸ hπ : Irreducible (φ π))
  have hπv := isUniformizer_algebraMap_of_irreducible L hπ
  have hσπ : σ (algebraMap O L π) = algebraMap O L π := by rw [hσ, hφπ]
  obtain ⟨τ, rfl⟩ := exists_ringEquiv_coe_eq hσ hf hφ hπ hφπ
  have := RingHomInvPair.of_ringEquiv τ
  have := RingHomInvPair.of_ringEquiv_symm τ
  have hper (m : ℕ) (hm : m ≠ 0) : ∃ c, minimalPeriod (τ : L →+* L) c = m := by
    obtain ⟨x, hx⟩ := IsLocalRing.exists_minimalPeriod_eq hf hφ hm
    have hsemi : Semiconj (algebraMap O L) φ (τ : L →+* L) := fun x ↦ (hσ x).symm
    exact ⟨_, (hsemi.minimalPeriod_eq_of_injective (IsFractionRing.injective O L) x).trans hx⟩
  have hex (b : GL (Fin n) L) : ∃ ν : {ν : Fin n → ℚ // IsNewtonVector ν},
      ((b : Matrix (Fin n) (Fin n) L).mulVecSemilinear (τ : L →+* L)).HasNewtonSlopes
        (algebraMap O L π) (ν : Fin n → ℚ) := by
    have hb : Injective ((b : Matrix (Fin n) (Fin n) L).mulVecSemilinear (τ : L →+* L)) := by
      rw [← GeneralLinearGroup.toLinearMap_mulVecSemilinearEquiv (τ : L →+* L) b]
      exact (GeneralLinearGroup.mulVecSemilinearEquiv (τ : L →+* L) b).injective
    obtain ⟨ν, ⟨hν, h⟩, -⟩ := LinearMap.existsUnique_isNewtonVector_hasNewtonSlopes
      hσ hf hφ hπ hφπ hb (finrank_fin_fun L)
    exact ⟨⟨ν, hν⟩, h⟩
  choose N hN using hex
  have key (b c : GL (Fin n) L) : TwistedConjClasses.mk (GeneralLinearGroup.map (τ : L →+* L)) b =
      .mk _ c ↔ N b = N c := by
    have h := LinearEquiv.exists_forall_apply_eq_iff_mk_toMatrixGLₛₗ_eq
      (Φ := GeneralLinearGroup.mulVecSemilinearEquiv (τ : L →+* L) b)
      (Ψ := GeneralLinearGroup.mulVecSemilinearEquiv (τ : L →+* L) c)
      (Pi.basisFun L _) (Pi.basisFun L _)
    rw [GeneralLinearGroup.toMatrixGLₛₗ_mulVecSemilinearEquiv,
      GeneralLinearGroup.toMatrixGLₛₗ_mulVecSemilinearEquiv] at h
    rw [← h, Subtype.ext_iff]
    simpa only [GeneralLinearGroup.mulVecSemilinearEquiv_apply, mulVecSemilinear_apply] using
      (hN b).exists_linearEquiv_iff_eq_of_antitone hv hπv.ne_zero hπv.val_lt_one.ne hσπ hper
        (N b).property.antitone (N c).property.antitone (hN c)
  have hN' (b : GL (Fin n) L) (ν : {ν : Fin n → ℚ // IsNewtonVector ν}) : N b = ν ↔
      ((b : Matrix (Fin n) (Fin n) L).mulVecSemilinear (τ : L →+* L)).HasNewtonSlopes
        (algebraMap O L π) (ν : Fin n → ℚ) :=
    ⟨fun h ↦ h ▸ hN b, fun h ↦ Subtype.ext <| (hN b).eq_of_antitone hv hπv.ne_zero
      hπv.val_lt_one.ne hσπ h (N b).property.antitone ν.property.antitone⟩
  let F := TwistedConjClasses.lift N fun g b ↦ (key _ _).1 (TwistedConjClasses.mk_mul_mul_inv g b)
  have hF (b : GL (Fin n) L) : F (.mk _ b) = N b := TwistedConjClasses.lift_mk N _ b
  have hinj : Injective F := fun x y hxy ↦ by
    obtain ⟨b, rfl⟩ := TwistedConjClasses.mk_surjective _ x
    obtain ⟨c, rfl⟩ := TwistedConjClasses.mk_surjective _ y
    rw [key, ← hF, ← hF, hxy]
  have hsurj : Surjective F := fun ν ↦ by
    obtain ⟨b, hb⟩ := ν.property.exists_hasNewtonSlopes_mulVecSemilinear (σ := τ) hπv.ne_zero hσπ
    exact ⟨.mk _ b, (hF b).trans ((hN' b ν).2 hb)⟩
  have hbij : Bijective F := ⟨hinj, hsurj⟩
  exact ⟨.ofBijective F hbij, fun b ν ↦ by rw [Equiv.ofBijective_apply, hF, hN']⟩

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
