/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.RingTheory.RingHom.FaithfullyFlat

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.MvPolynomial.Basic
import TauCeti.RingTheory.RingHom.FaithfullyFlat

/-!
# Faithful flatness of renaming and monic substitutions in polynomial rings

For any injective map `f : τ → σ` between variable index types over a commutative ring `R`,
splitting `σ` into `Set.range f` and its complement identifies `MvPolynomial σ R` with a
multivariate polynomial algebra over `MvPolynomial τ R`. Since every polynomial algebra is free as
a module over its base ring, renaming variables along `f` defines a faithfully flat ring
homomorphism.

Substituting `X i ^ n + w` for one variable `X i`, where `0 < n` and `w` does not involve `X i`, is
also faithfully flat. Through this substitution, `MvPolynomial σ R` is the algebra
`R'[T] ⧸ (T ^ n + w - X i)` over `R' = MvPolynomial σ R`, with `T` sent to `X i`; it is free of
rank `n` over `R'`, the relation being monic in `T`. Iterated, such substitutions describe
Frobenius lifts of the shape `X i ↦ X i ^ p + p * X j`, as on free `δ`-rings.

## Main results

* `MvPolynomial.faithfullyFlat_rename`, `MvPolynomial.flat_rename`: for any injective map
  `f : τ → σ`, renaming variables gives a faithfully flat ring homomorphism
  `MvPolynomial τ R →+* MvPolynomial σ R`.
* `MvPolynomial.faithfullyFlat_aeval_update_X_pow_add`: substituting `X i ^ n + w` for `X i`, with
  `0 < n` and `i ∉ w.vars`, is a faithfully flat endomorphism of `MvPolynomial σ R`.
-/

public section

namespace MvPolynomial

/-- Renaming variables along an injective map `f : τ → σ` defines a faithfully flat ring
homomorphism `MvPolynomial τ R →+* MvPolynomial σ R`. -/
theorem faithfullyFlat_rename {R σ τ : Type*} [CommRing R] {f : τ → σ}
    (hf : Function.Injective f) :
    (MvPolynomial.rename f : MvPolynomial τ R →ₐ[R] MvPolynomial σ R).toRingHom.FaithfullyFlat := by
  -- Split `σ` into `Set.range f` and its complement to realize `MvPolynomial σ R` as a polynomial
  -- algebra over `MvPolynomial τ R`, which is free and hence faithfully flat.
  classical
  cases subsingleton_or_nontrivial R
  · exact .of_bijective ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  let S₁ := ↥(Set.range f)ᶜ
  let e : S₁ ⊕ τ ≃ σ :=
    (Equiv.sumComm S₁ τ).trans
      (((Equiv.ofInjective f hf).sumCongr (Equiv.refl S₁)).trans
        (Equiv.Set.sumCompl (Set.range f)))
  let ψ : MvPolynomial S₁ (MvPolynomial τ R) ≃ₐ[R] MvPolynomial σ R :=
    (MvPolynomial.sumAlgEquiv R S₁ τ).symm.trans (MvPolynomial.renameEquiv R e)
  let φ₀ : MvPolynomial τ R →ₐ[R] MvPolynomial S₁ (MvPolynomial τ R) :=
    IsScalarTower.toAlgHom R (MvPolynomial τ R) (MvPolynomial S₁ (MvPolynomial τ R))
  have hφ₀ : φ₀.toRingHom.FaithfullyFlat :=
    RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance
  have heq : MvPolynomial.rename f = ψ.toAlgHom.comp φ₀ :=
    MvPolynomial.algHom_ext fun t ↦ by simp [ψ, φ₀, e, S₁]
  rw [heq]
  exact hφ₀.comp (.of_bijective ψ.bijective)

/-- Renaming variables along an injective map `f : τ → σ` defines a flat ring homomorphism
`MvPolynomial τ R →+* MvPolynomial σ R`. -/
theorem flat_rename {R σ τ : Type*} [CommRing R] {f : τ → σ} (hf : Function.Injective f) :
    (MvPolynomial.rename f : MvPolynomial τ R →ₐ[R] MvPolynomial σ R).toRingHom.Flat :=
  (faithfullyFlat_rename hf).flat

/-- If `w` does not involve the variable `X i`, then substituting `X i ^ n + w` for `X i` is,
up to a ring isomorphism, the structure map of `R'[T] ⧸ (T ^ n + w - X i)` over
`R' = MvPolynomial σ R`; the isomorphism sends `T` to `X i`. -/
private theorem exists_ringEquiv_adjoinRoot {R σ : Type*} [CommRing R] [DecidableEq σ] {i : σ}
    {w : MvPolynomial σ R} (hw : i ∉ w.vars) (n : ℕ) :
    ∃ e : AdjoinRoot (Polynomial.X ^ n + Polynomial.C (w - X i)) ≃+* MvPolynomial σ R,
      e.toRingHom.comp (algebraMap _ _) =
        (aeval (Function.update X i (X i ^ n + w)) :
          MvPolynomial σ R →ₐ[R] MvPolynomial σ R).toRingHom := by
  set φ := (aeval (Function.update X i (X i ^ n + w)) :
    MvPolynomial σ R →ₐ[R] MvPolynomial σ R).toRingHom
  have hφX (j : σ) (hj : j ≠ i) : φ (X j) = X j := by
    simp [φ, Function.update_of_ne hj]
  have hφi : φ (X i) = X i ^ n + w := by simp [φ]
  have hφw : φ w = w := by
    simpa using hom_congr_vars (f₁ := φ) (f₂ := RingHom.id _) (by ext; simp [φ])
      (fun j hj _ ↦ hφX j fun h ↦ hw (h ▸ hj)) rfl
  set g : Polynomial (MvPolynomial σ R) := Polynomial.X ^ n + Polynomial.C (w - X i)
  have hgφ : g.eval₂ φ (X i) = 0 := by simp [g, hφw, hφi]
  let ofP : MvPolynomial σ R →+* AdjoinRoot g :=
    eval₂Hom ((AdjoinRoot.of g).comp C)
      (Function.update (fun j ↦ AdjoinRoot.of g (X j)) i (AdjoinRoot.root g))
  have hofX (j : σ) (hj : j ≠ i) : ofP (X j) = AdjoinRoot.of g (X j) := by
    simp [ofP, Function.update_of_ne hj]
  have hofw : ofP w = AdjoinRoot.of g w :=
    hom_congr_vars (by ext; simp [ofP]) (fun j hj _ ↦ hofX j fun h ↦ hw (h ▸ hj)) rfl
  have hofi : ofP (X i) = AdjoinRoot.root g := by simp [ofP]
  have hroot : AdjoinRoot.root g ^ n + AdjoinRoot.of g w = AdjoinRoot.of g (X i) := by
    -- `g` is a local definition, so `AdjoinRoot.eval₂_root g` is this evaluation by definition.
    have h : (Polynomial.X ^ n + Polynomial.C (w - X i)).eval₂ (AdjoinRoot.of g)
        (AdjoinRoot.root g) = 0 := AdjoinRoot.eval₂_root g
    rw [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, map_sub] at h
    linear_combination h
  have h₁ : (AdjoinRoot.lift φ (X i) hgφ).comp ofP = RingHom.id _ := by
    refine ringHom_ext (fun r ↦ by simp [ofP, φ]) fun j ↦ ?_
    by_cases hj : j = i
    · subst hj
      simp [hofi]
    · simp [hofX j hj, hφX j hj]
  have h₂ : ofP.comp (AdjoinRoot.lift φ (X i) hgφ) = RingHom.id _ := by
    refine AdjoinRoot.ringHom_ext ?_ (by simp [ofP])
    rw [RingHom.comp_assoc, AdjoinRoot.lift_comp_of, RingHom.id_comp]
    refine ringHom_ext (fun r ↦ by simp [ofP, φ]) fun j ↦ ?_
    by_cases hj : j = i
    · subst hj
      rw [RingHom.comp_apply, hφi, map_add, map_pow, hofw, hofi, hroot]
    · rw [RingHom.comp_apply, hφX j hj, hofX j hj]
  refine ⟨RingEquiv.ofRingHom _ ofP h₁ h₂, ?_⟩
  rw [AdjoinRoot.algebraMap_eq]
  exact AdjoinRoot.lift_comp_of hgφ

/-- Let `w` be a polynomial not involving the variable `X i`, and let `0 < n`. Substituting
`X i ^ n + w` for `X i` is a faithfully flat endomorphism of `MvPolynomial σ R`. -/
theorem faithfullyFlat_aeval_update_X_pow_add {R σ : Type*} [CommRing R] [DecidableEq σ]
    {i : σ} {w : MvPolynomial σ R} (hw : i ∉ w.vars) {n : ℕ} (hn : n ≠ 0) :
    (aeval (Function.update X i (X i ^ n + w)) :
      MvPolynomial σ R →ₐ[R] MvPolynomial σ R).toRingHom.FaithfullyFlat := by
  cases subsingleton_or_nontrivial R
  · exact .of_bijective ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  -- The relation `T ^ n + w - X i` is monic in `T`, so `R'[T] ⧸ (T ^ n + w - X i)` is free.
  obtain ⟨e, he⟩ := exists_ringEquiv_adjoinRoot hw n
  have := (Polynomial.monic_X_pow_add_C (w - X i) hn).free_adjoinRoot
  have : Nontrivial (AdjoinRoot (Polynomial.X ^ n + Polynomial.C (w - X i))) :=
    e.toEquiv.nontrivial
  rw [← he]
  exact (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance).comp (.of_bijective e.bijective)

end MvPolynomial
