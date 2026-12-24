/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Semilinear
public import TauCeti.NumberTheory.LocalField.Unramified.Frobenius
public import TauCeti.RingTheory.Isocrystal.DecentBasis
import TauCeti.NumberTheory.LocalField.Unramified.DiscreteValuation
import TauCeti.NumberTheory.LocalField.Unramified.ResidueField
import TauCeti.RingTheory.Isocrystal.DecentBasis.Existence
import TauCeti.RingTheory.Isocrystal.DecentBasis.GeneralLinearGroup

/-!
# Newton slopes over the completed maximal unramified extension

Let `E` be a nonarchimedean local field, `Breve E` the completion of its maximal unramified
extension, and `σ` the arithmetic Frobenius of `Breve E`. The ring of integers of `Breve E` is a
complete discrete valuation ring with algebraically closed residue field, every uniformizer `π` of
`E` is a uniformizer of it, and `σ` fixes `π` and lifts the `q`-power map, where `q` is the
cardinality of the residue field of `E`. So the
general results of `TauCeti.RingTheory.Isocrystal.DecentBasis.Existence` and
`TauCeti.RingTheory.Isocrystal.DecentBasis.GeneralLinearGroup` apply: every finite-dimensional
isocrystal over `Breve E` has exactly one Newton vector, and the `σ`-conjugacy classes in
`GL_n(Breve E)` correspond to the Newton vectors of length `n`. This holds in both characteristics.

## Main definitions

* `TauCeti.MaxUnramifiedCompletion.newtonVectorEquiv`: the bijection between the `σ`-conjugacy
  classes in `GL_n(Breve E)` and the Newton vectors of length `n`.

## Main results

* `TauCeti.MaxUnramifiedCompletion.existsUnique_isNewtonVector_hasNewtonSlopes`: for an injective
  `σ`-semilinear endomorphism of a finite-dimensional `Breve E`-vector space, exactly one Newton
  vector is a tuple of Newton slopes with respect to `π`.
* `TauCeti.MaxUnramifiedCompletion.newtonVectorEquiv_mk_eq_iff`: the class of `b` corresponds to `ν`
  exactly when `ν` is a tuple of Newton slopes of `x ↦ b σ(x)`.
* `TauCeti.MaxUnramifiedCompletion.hasNewtonSlopes_iff_of_irreducible` and
  `TauCeti.MaxUnramifiedCompletion.newtonVectorEquiv_eq_of_irreducible`: the Newton slopes and the
  bijection do not depend on the uniformizer of `E`.
* `TauCeti.MaxUnramifiedCompletion.newtonVectorEquiv_mk_toMatrixGLₛₗ_eq_iff`: the class of the
  matrix of a semilinear automorphism `Φ` in a basis corresponds to `ν` exactly when `ν` is a tuple
  of Newton slopes of `Φ`.
* `twistedConjClassesMk_generalLinearGroup_eq_mk_one_of_twistedNorm_eq_one`, in the namespace
  `TauCeti.MaxUnramifiedCompletion`: an invertible matrix `b` with
  `b * σ b * ⋯ * σ ^ (r - 1) b = 1` for some `r ≠ 0` is `σ`-conjugate to `1`.

## References

* R. E. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), §§3–4.
-/

public section

open Matrix Module MonoidHom ValuativeRel
open scoped MatrixGroups

namespace TauCeti.MaxUnramifiedCompletion

variable {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E]

/-- **The Newton vector of an isocrystal over `Breve E`.** Let `π` be a uniformizer of the
nonarchimedean local field `E`. For every injective endomorphism `Φ` of a finite-dimensional
`Breve E`-vector space which is semilinear for the arithmetic Frobenius, exactly one Newton vector
is a tuple of Newton slopes of `Φ` with respect to `π`. -/
theorem existsUnique_isNewtonVector_hasNewtonSlopes {π : 𝒪[E]} (hπ : Irreducible π)
    {V : Type*} [AddCommGroup V] [Module (Breve E) V] [FiniteDimensional (Breve E) V]
    {Φ : V →ₛₗ[(frobenius E : Breve E →+* Breve E)] V} (hΦ : Function.Injective Φ) {n : ℕ}
    (hn : finrank (Breve E) V = n) :
    ∃! s : Fin n → ℚ, IsNewtonVector s ∧ Φ.HasNewtonSlopes (algebraMap E (Breve E) π) s := by
  have := breveIsDiscreteValuationRing E
  have := breveIsAdicComplete E
  obtain ⟨p, f, hp, _, hf, hφ⟩ := exists_residue_integerFrobenius_eq_pow E
  have : Fact p.Prime := ⟨hp⟩
  rw [← Valuation.HasExtension.val_algebraMap (vA := valuation (Breve E)) π,
    ← Algebra.algebraMap_ofSubsemiring_apply]
  exact LinearMap.existsUnique_isNewtonVector_hasNewtonSlopes (O := 𝒪[Breve E])
    (φ := (integerFrobenius E : 𝒪[Breve E] →+* 𝒪[Breve E]))
    (σ := (frobenius E : Breve E →+* Breve E))
    (by simp [Algebra.algebraMap_ofSubsemiring_apply]) hf hφ
    hπ.algebraMap_integer_breve (by simp) hΦ hn

/-- **Newton slopes over `Breve E` do not depend on the uniformizer.** An endomorphism of a
`Breve E`-vector space which is semilinear for the arithmetic Frobenius has the same Newton slopes
with respect to all uniformizers of `E`. -/
theorem hasNewtonSlopes_iff_of_irreducible {π ϖ : 𝒪[E]} (hπ : Irreducible π) (hϖ : Irreducible ϖ)
    {V : Type*} [AddCommGroup V] [Module (Breve E) V]
    {Φ : V →ₛₗ[(frobenius E : Breve E →+* Breve E)] V} {ι : Type*} {s : ι → ℚ} :
    Φ.HasNewtonSlopes (algebraMap E (Breve E) π) s ↔
      Φ.HasNewtonSlopes (algebraMap E (Breve E) ϖ) s := by
  have := breveIsDiscreteValuationRing E
  have := breveIsAdicComplete E
  obtain ⟨p, f, hp, _, hf, hφ⟩ := exists_residue_integerFrobenius_eq_pow E
  have : Fact p.Prime := ⟨hp⟩
  rw [← Valuation.HasExtension.val_algebraMap (vA := valuation (Breve E)) π,
    ← Valuation.HasExtension.val_algebraMap (vA := valuation (Breve E)) ϖ,
    ← Algebra.algebraMap_ofSubsemiring_apply, ← Algebra.algebraMap_ofSubsemiring_apply]
  exact LinearMap.hasNewtonSlopes_iff_of_irreducible (O := 𝒪[Breve E])
    (φ := (integerFrobenius E : 𝒪[Breve E] →+* 𝒪[Breve E]))
    (σ := (frobenius E : Breve E →+* Breve E))
    (by simp [Algebra.algebraMap_ofSubsemiring_apply]) hf hφ
    hπ.algebraMap_integer_breve hϖ.algebraMap_integer_breve

/-- Each `σ`-conjugacy class has exactly one Newton vector, and each Newton vector occurs for
exactly one class. -/
private theorem exists_equiv_forall_mk_eq_iff {π : 𝒪[E]} (hπ : Irreducible π) (n : ℕ) :
    ∃ e : (GeneralLinearGroup.map (n := Fin n)
        (frobenius E : Breve E →+* Breve E)).TwistedConjClasses ≃
          {ν : Fin n → ℚ // IsNewtonVector ν},
      ∀ b ν, e (.mk _ b) = ν ↔
        ((b : Matrix (Fin n) (Fin n) (Breve E)).mulVecSemilinear
          (frobenius E : Breve E →+* Breve E)).HasNewtonSlopes (algebraMap E (Breve E) π)
            (ν : Fin n → ℚ) := by
  have := breveIsDiscreteValuationRing E
  have := breveIsAdicComplete E
  obtain ⟨p, f, hp, _, hf, hφ⟩ := exists_residue_integerFrobenius_eq_pow E
  have : Fact p.Prime := ⟨hp⟩
  rw [← Valuation.HasExtension.val_algebraMap (vA := valuation (Breve E)) π,
    ← Algebra.algebraMap_ofSubsemiring_apply]
  exact ⟨_, fun b ν ↦ IsDiscreteValuationRing.newtonVectorEquiv_mk_eq_iff (O := 𝒪[Breve E])
    (φ := (integerFrobenius E : 𝒪[Breve E] →+* 𝒪[Breve E]))
    (σ := (frobenius E : Breve E →+* Breve E))
    (by simp [Algebra.algebraMap_ofSubsemiring_apply]) hf hφ
    hπ.algebraMap_integer_breve (by simp)⟩

/-- **Classification of the `σ`-conjugacy classes in `GL_n(Breve E)` by Newton vectors.** Let `π` be
a uniformizer of the nonarchimedean local field `E`, and let `σ` be the arithmetic Frobenius of
`Breve E`. The `σ`-conjugacy classes in `GL_n(Breve E)`, which form Kottwitz's set `B(GL_n)`,
correspond to the Newton vectors of length `n`: the class of `b` corresponds to the decreasing tuple
of Newton slopes of `x ↦ b σ(x)` with respect to `π`
(`TauCeti.MaxUnramifiedCompletion.newtonVectorEquiv_mk_eq_iff`). -/
noncomputable def newtonVectorEquiv {π : 𝒪[E]} (hπ : Irreducible π) (n : ℕ) :
    (GeneralLinearGroup.map (n := Fin n)
      (frobenius E : Breve E →+* Breve E)).TwistedConjClasses ≃
        {ν : Fin n → ℚ // IsNewtonVector ν} :=
  (exists_equiv_forall_mk_eq_iff hπ n).choose

/-- The class of `b` corresponds to the Newton vector `ν` exactly when `ν` is a tuple of Newton
slopes of `x ↦ b σ(x)`. -/
theorem newtonVectorEquiv_mk_eq_iff {π : 𝒪[E]} (hπ : Irreducible π) {n : ℕ}
    {b : GL (Fin n) (Breve E)} {ν : {ν : Fin n → ℚ // IsNewtonVector ν}} :
    newtonVectorEquiv hπ n (.mk _ b) = ν ↔
      ((b : Matrix (Fin n) (Fin n) (Breve E)).mulVecSemilinear
        (frobenius E : Breve E →+* Breve E)).HasNewtonSlopes (algebraMap E (Breve E) π)
          (ν : Fin n → ℚ) :=
  (exists_equiv_forall_mk_eq_iff hπ n).choose_spec b ν

/-- The bijection between `σ`-conjugacy classes and Newton vectors is the same for all uniformizers
of `E`. -/
theorem newtonVectorEquiv_eq_of_irreducible {π ϖ : 𝒪[E]} (hπ : Irreducible π) (hϖ : Irreducible ϖ)
    (n : ℕ) : newtonVectorEquiv hπ n = newtonVectorEquiv hϖ n := by
  ext1 x
  obtain ⟨b, rfl⟩ := TwistedConjClasses.mk_surjective _ x
  rw [newtonVectorEquiv_mk_eq_iff, hasNewtonSlopes_iff_of_irreducible hπ hϖ,
    ← newtonVectorEquiv_mk_eq_iff hϖ]

/-- **Invertible matrices of twisted norm `1` are `σ`-conjugate to `1`.** If
`b * σ b * ⋯ * σ ^ (r - 1) b = 1` for some `r ≠ 0`, then all Newton slopes of `x ↦ b σ(x)` are `0`,
so `b = g * σ(g)⁻¹` for some `g`. -/
theorem twistedConjClassesMk_generalLinearGroup_eq_mk_one_of_twistedNorm_eq_one {n : ℕ}
    {b : GL (Fin n) (Breve E)} {r : ℕ} (hr : r ≠ 0) (hb : (GeneralLinearGroup.map (n := Fin n)
      (frobenius E : Breve E →+* Breve E)).twistedNorm r b = 1) :
    TwistedConjClasses.mk (GeneralLinearGroup.map (frobenius E : Breve E →+* Breve E)) b =
      .mk _ 1 := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[E]
  have key {c : GL (Fin n) (Breve E)} (hc : (GeneralLinearGroup.map (n := Fin n)
      (frobenius E : Breve E →+* Breve E)).twistedNorm r c = 1) :
      newtonVectorEquiv hπ n (.mk _ c) = ⟨_, isNewtonVector_intCast (antitone_const (c := 0))⟩ := by
    refine (newtonVectorEquiv_mk_eq_iff hπ).mpr ?_
    -- The twisted norm of the matrix `c` is the diagonal matrix with entries `π ^ 0`.
    have hnorm : ((frobenius E : Breve E →+* Breve E).mapMatrix :
        Matrix (Fin n) (Fin n) (Breve E) →+* _).toMonoidHom.twistedNorm r c =
          diagonal fun _ ↦ algebraMap E (Breve E) π ^ (0 : ℤ) := by
      have h := map_twistedNorm (Units.coeHom (Matrix (Fin n) (Fin n) (Breve E)))
        (τ := GeneralLinearGroup.map (frobenius E : Breve E →+* Breve E))
        (τ' := ((frobenius E : Breve E →+* Breve E).mapMatrix :
          Matrix (Fin n) (Fin n) (Breve E) →+* _).toMonoidHom) (fun _ ↦ by ext; simp) r c
      rw [hc, map_one, Units.coeHom_apply] at h
      rw [← h, zpow_zero, diagonal_one]
    -- So the Newton slopes are `0 / r = 0`.
    have hslopes := LinearMap.hasNewtonSlopes_mulVecSemilinear_of_twistedNorm_eq_diagonal hr hnorm
    simpa only [Int.cast_zero, zero_div] using hslopes
  exact (newtonVectorEquiv hπ n).injective ((key hb).trans (key (twistedNorm_one _ r)).symm)

/-- Let `Φ` be an automorphism of an `n`-dimensional `Breve E`-vector space which is semilinear for
the arithmetic Frobenius. The class of its matrix in any basis corresponds to the Newton vector `ν`
exactly when `ν` is a tuple of Newton slopes of `Φ`. -/
theorem newtonVectorEquiv_mk_toMatrixGLₛₗ_eq_iff {π : 𝒪[E]} (hπ : Irreducible π)
    {σ' : Breve E →+* Breve E} [RingHomInvPair (frobenius E : Breve E →+* Breve E) σ']
    [RingHomInvPair σ' (frobenius E : Breve E →+* Breve E)] {n : ℕ} {V : Type*} [AddCommGroup V]
    [Module (Breve E) V] {Φ : V ≃ₛₗ[(frobenius E : Breve E →+* Breve E)] V}
    (e : Basis (Fin n) (Breve E) V) {ν : {ν : Fin n → ℚ // IsNewtonVector ν}} :
    newtonVectorEquiv hπ n (.mk _ (Φ.toMatrixGLₛₗ e)) = ν ↔
      Φ.toLinearMap.HasNewtonSlopes (algebraMap E (Breve E) π) (ν : Fin n → ℚ) := by
  rw [newtonVectorEquiv_mk_eq_iff, LinearEquiv.coe_toMatrixGLₛₗ, ← LinearEquiv.coe_toLinearMap,
    LinearMap.hasNewtonSlopes_mulVecSemilinear_toMatrix_iff]

end TauCeti.MaxUnramifiedCompletion
