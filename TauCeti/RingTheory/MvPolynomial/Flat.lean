/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Algebra.MvPolynomial.Variables
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.RingHom.FaithfullyFlat

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import TauCeti.Algebra.MvPolynomial.Variables
import TauCeti.RingTheory.Flat.FaithfullyFlat.Algebra
import TauCeti.Data.Finsupp.DivMod
import TauCeti.Logic.Equiv.Sum
import TauCeti.RingTheory.RingHom.FaithfullyFlat

/-!
# Faithful flatness of coefficient maps, renaming and monic substitutions in polynomial rings

For any injective map `f : τ → σ` between variable index types over a commutative ring `R`,
splitting `σ` into `Set.range f` and its complement identifies `MvPolynomial σ R` with a
multivariate polynomial algebra over `MvPolynomial τ R`. Since every polynomial algebra is free as
a module over its base ring, renaming variables along `f` defines a faithfully flat ring
homomorphism.

If `S` is a faithfully flat `R`-algebra, then `MvPolynomial σ S` is a faithfully flat algebra over
`MvPolynomial σ R`, being its base change along `R → S`. So divisibility of polynomials over `R`
can be checked over `S`; for instance over a field `R` and any nontrivial `R`-algebra `S`.

Substituting `X i ^ n + w` for one variable `X i`, where `0 < n` and `w` does not involve `X i`, is
also faithfully flat. Through this substitution, `MvPolynomial σ R` is the algebra
`R'[T] ⧸ (T ^ n + w - X i)` over `R' = MvPolynomial σ R`, with `T` sent to `X i`; it is free of
rank `n` over `R'`, the relation being monic in `T`. Iterated, such substitutions describe
Frobenius lifts of the shape `X i ↦ X i ^ p + p * X j`, as on free `δ`-rings.

Substituting `X i ^ n * Y i` for every `X i`, where the `Y i` are further variables, is faithfully
flat as well, since the target has a basis of monomials over the source. Such substitutions occur in
Frobenius lifts of the shape `X i ↦ X i ^ p * u i`, as on free `δ_log`-rings.

## Main results

* `MvPolynomial.faithfullyFlat_C`: the inclusion of the constants is faithfully flat.
* `MvPolynomial.faithfullyFlat_map`: applying a faithfully flat ring homomorphism to the
  coefficients is faithfully flat.
* `MvPolynomial.map_dvd_map_iff`: divisibility of polynomials descends along a faithfully flat
  algebra.
* `MvPolynomial.faithfullyFlat_rename`, `MvPolynomial.flat_rename`: for any injective map
  `f : τ → σ`, renaming variables gives a faithfully flat ring homomorphism
  `MvPolynomial τ R →+* MvPolynomial σ R`.
* `MvPolynomial.adjoinRootEquivOfNotMemVars`: for `i ∉ w.vars`, the ring isomorphism
  `R'[T] ⧸ (T ^ n + w - X i) ≃+* MvPolynomial σ R` over `R' = MvPolynomial σ R` sending `T` to
  `X i`, under which the structure map is the substitution of `X i ^ n + w` for `X i`; its
  inverse sends `X i` to `T` and fixes every other variable.
* `MvPolynomial.faithfullyFlat_aeval_update_X_pow_add`: substituting `X i ^ n + w` for `X i`, with
  `0 < n` and `i ∉ w.vars`, is a faithfully flat endomorphism of `MvPolynomial σ R`.
* `MvPolynomial.faithfullyFlat_aeval_X_inl_pow_mul_X_inr`: substituting
  `X (inl i) ^ n * X (inr i)` for every `X i` is a faithfully flat ring homomorphism
  `MvPolynomial ι R →+* MvPolynomial (ι ⊕ ι) R`.
* `MvPolynomial.faithfullyFlat_aeval_sumElim_X_pow_mul_X_shift`: for variables `X i` and `Y i k`
  with `k : ℕ`, the substitution `X i ↦ X i ^ n * Y i 0`, `Y i k ↦ Y i (k + 1)` is a faithfully flat
  endomorphism.
-/

public section

namespace MvPolynomial

/-- The inclusion of the constants into a polynomial ring is faithfully flat. -/
theorem faithfullyFlat_C (σ R : Type*) [CommRing R] :
    (C : R →+* MvPolynomial σ R).FaithfullyFlat :=
  RingHom.faithfullyFlat_algebraMap_iff.2 (.of_linearEquiv _ _ (basisMonomials σ R).repr)

attribute [local instance] algebraMvPolynomial in
/-- Applying a faithfully flat ring homomorphism to the coefficients of polynomials is faithfully
flat. -/
theorem faithfullyFlat_map {R S : Type*} (σ : Type*) [CommRing R] [CommRing S] {f : R →+* S}
    (hf : f.FaithfullyFlat) : (map f : MvPolynomial σ R →+* MvPolynomial σ S).FaithfullyFlat := by
  algebraize [f]
  -- `MvPolynomial σ S` is the base change of the `R`-module `S` to `MvPolynomial σ R`. Mathlib's
  -- `RingHom.FaithfullyFlat.isStableUnderBaseChange` needs `R`, `S` and `σ` in a common universe.
  have : Module.FaithfullyFlat (MvPolynomial σ R) (MvPolynomial σ S) :=
    .of_linearEquiv _ _ (Algebra.IsPushout.equiv R (MvPolynomial σ R) S
      (MvPolynomial σ S)).symm.toLinearEquiv
  exact RingHom.faithfullyFlat_algebraMap_iff.2 this

attribute [local instance] algebraMvPolynomial in
/-- **Divisibility descends along a faithfully flat extension of scalars.** For polynomials `f, g`
over `R` and a faithfully flat `R`-algebra `S`, for instance a nontrivial algebra over a field `R`,
`f` divides `g` over `S` exactly when it does over `R`. -/
@[simp]
theorem map_dvd_map_iff {R S σ : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Module.FaithfullyFlat R S] {f g : MvPolynomial σ R} :
    map (algebraMap R S) f ∣ map (algebraMap R S) g ↔ f ∣ g := by
  have : Module.FaithfullyFlat (MvPolynomial σ R) (MvPolynomial σ S) :=
    RingHom.faithfullyFlat_algebraMap_iff.1
      (faithfullyFlat_map σ (RingHom.faithfullyFlat_algebraMap_iff.2 inferInstance))
  exact TauCeti.algebraMap_dvd_algebraMap_iff_of_faithfullyFlat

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

section AdjoinRoot

variable {R σ : Type*} [CommRing R] [DecidableEq σ] {i : σ} {w : MvPolynomial σ R}

/-- `X i` is a root of `T ^ n + (w - X i)` after substituting `X i ^ n + w` for `X i`. -/
private theorem eval₂_aeval_update_X_pow_add (hw : i ∉ w.vars) (n : ℕ) :
    (Polynomial.X ^ n + Polynomial.C (w - X i)).eval₂
      (aeval (Function.update X i (X i ^ n + w))).toRingHom (X i) = 0 := by
  simp [aeval_eq_self_of_forall_mem_vars (f := Function.update X i (X i ^ n + w)) fun j hj ↦
    Function.update_of_ne (show j ≠ i from fun h ↦ hw (h ▸ hj)) _ _]

/-- The ring homomorphism `MvPolynomial σ R →+* R'[T] ⧸ (T ^ n + w - X i)` over
`R' = MvPolynomial σ R` sending `X i` to `T` and every other variable `X j` to `X j`. -/
private noncomputable def toAdjoinRoot (i : σ) (w : MvPolynomial σ R) (n : ℕ) :
    MvPolynomial σ R →+* AdjoinRoot (Polynomial.X ^ n + Polynomial.C (w - X i)) :=
  eval₂Hom ((AdjoinRoot.of _).comp C) (Function.update (fun j ↦ AdjoinRoot.of _ (X j)) i
    (AdjoinRoot.root _))

private theorem toAdjoinRoot_X_of_ne (n : ℕ) {j : σ} (hj : j ≠ i) :
    toAdjoinRoot i w n (X j) = AdjoinRoot.of _ (X j) := by
  simp [toAdjoinRoot, Function.update_of_ne hj]

private theorem toAdjoinRoot_X_self (n : ℕ) :
    toAdjoinRoot i w n (X i) = AdjoinRoot.root _ := by
  simp [toAdjoinRoot]

private theorem lift_comp_toAdjoinRoot (hw : i ∉ w.vars) (n : ℕ) :
    (AdjoinRoot.lift _ (X i) (eval₂_aeval_update_X_pow_add hw n)).comp (toAdjoinRoot i w n) =
      RingHom.id _ := by
  refine ringHom_ext (fun r ↦ by simp [toAdjoinRoot]) fun j ↦ ?_
  by_cases hj : j = i
  · subst hj
    simp [toAdjoinRoot_X_self]
  · simp [toAdjoinRoot_X_of_ne n hj, Function.update_of_ne hj]

/-- In `S[T] ⧸ (T ^ n + (a - b))`, the class of `T` satisfies `T ^ n + a = b`. -/
private theorem root_pow_add_of {S : Type*} [CommRing S] (a b : S) (n : ℕ) :
    AdjoinRoot.root (Polynomial.X ^ n + Polynomial.C (a - b)) ^ n + AdjoinRoot.of _ a =
      AdjoinRoot.of _ b := by
  set g : Polynomial S := Polynomial.X ^ n + Polynomial.C (a - b)
  -- `g` is a local definition, so `AdjoinRoot.eval₂_root g` is this evaluation by definition.
  have h : (Polynomial.X ^ n + Polynomial.C (a - b)).eval₂ (AdjoinRoot.of g)
      (AdjoinRoot.root g) = 0 := AdjoinRoot.eval₂_root g
  rw [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, map_sub] at h
  linear_combination h

private theorem toAdjoinRoot_comp_lift (hw : i ∉ w.vars) (n : ℕ) :
    (toAdjoinRoot i w n).comp (AdjoinRoot.lift _ (X i) (eval₂_aeval_update_X_pow_add hw n)) =
      RingHom.id _ := by
  have hofw : toAdjoinRoot i w n w =
      AdjoinRoot.of (Polynomial.X ^ n + Polynomial.C (w - X i)) w :=
    hom_congr_vars (by ext; simp [toAdjoinRoot])
      (fun j hj _ ↦ toAdjoinRoot_X_of_ne n fun h ↦ hw (h ▸ hj)) rfl
  refine AdjoinRoot.ringHom_ext ?_ (by simp [toAdjoinRoot_X_self])
  rw [RingHom.comp_assoc, AdjoinRoot.lift_comp_of, RingHom.id_comp]
  refine ringHom_ext (fun r ↦ by simp [toAdjoinRoot]) fun j ↦ ?_
  by_cases hj : j = i
  · subst hj
    simp [hofw, toAdjoinRoot_X_self, root_pow_add_of]
  · simp [Function.update_of_ne hj, toAdjoinRoot_X_of_ne n hj]

/-- If `w` does not involve the variable `X i`, then `MvPolynomial σ R` is isomorphic to
`R'[T] ⧸ (T ^ n + w - X i)` over `R' = MvPolynomial σ R`, with `T` sent to `X i`, where
`MvPolynomial σ R` is an `R'`-algebra by substituting `X i ^ n + w` for `X i`
(`MvPolynomial.adjoinRootEquivOfNotMemVars_of`). -/
noncomputable def adjoinRootEquivOfNotMemVars (hw : i ∉ w.vars) (n : ℕ) :
    AdjoinRoot (Polynomial.X ^ n + Polynomial.C (w - X i)) ≃+* MvPolynomial σ R :=
  RingEquiv.ofRingHom _ _ (lift_comp_toAdjoinRoot hw n) (toAdjoinRoot_comp_lift hw n)

/-- `MvPolynomial.adjoinRootEquivOfNotMemVars` sends the adjoined root `T` to `X i`. -/
@[simp]
theorem adjoinRootEquivOfNotMemVars_root (hw : i ∉ w.vars) (n : ℕ) :
    adjoinRootEquivOfNotMemVars hw n (AdjoinRoot.root _) = X i :=
  AdjoinRoot.lift_root (eval₂_aeval_update_X_pow_add hw n)

/-- `MvPolynomial.adjoinRootEquivOfNotMemVars` sends the class of a constant `q` to the result of
substituting `X i ^ n + w` for `X i` in `q`. -/
@[simp]
theorem adjoinRootEquivOfNotMemVars_of (hw : i ∉ w.vars) (n : ℕ) (q : MvPolynomial σ R) :
    adjoinRootEquivOfNotMemVars hw n (AdjoinRoot.of _ q) =
      aeval (Function.update X i (X i ^ n + w)) q :=
  AdjoinRoot.lift_of (eval₂_aeval_update_X_pow_add hw n)

/-- Through `MvPolynomial.adjoinRootEquivOfNotMemVars`, the structure map of
`R'[T] ⧸ (T ^ n + w - X i)` over `R' = MvPolynomial σ R` is the substitution of `X i ^ n + w` for
`X i`. -/
theorem adjoinRootEquivOfNotMemVars_comp_algebraMap (hw : i ∉ w.vars) (n : ℕ) :
    (adjoinRootEquivOfNotMemVars hw n).toRingHom.comp (algebraMap _ _) =
      (aeval (Function.update X i (X i ^ n + w)) :
        MvPolynomial σ R →ₐ[R] MvPolynomial σ R).toRingHom :=
  RingHom.ext (adjoinRootEquivOfNotMemVars_of hw n)

/-- The inverse of `MvPolynomial.adjoinRootEquivOfNotMemVars` sends `X i` to the adjoined root
`T`. -/
@[simp]
theorem adjoinRootEquivOfNotMemVars_symm_X_self (hw : i ∉ w.vars) (n : ℕ) :
    (adjoinRootEquivOfNotMemVars hw n).symm (X i) = AdjoinRoot.root _ :=
  toAdjoinRoot_X_self n

/-- The inverse of `MvPolynomial.adjoinRootEquivOfNotMemVars` sends a variable `X j` with `j ≠ i`
to the class of the constant `X j`. -/
@[simp]
theorem adjoinRootEquivOfNotMemVars_symm_X_of_ne (hw : i ∉ w.vars) (n : ℕ) {j : σ} (hj : j ≠ i) :
    (adjoinRootEquivOfNotMemVars hw n).symm (X j) = AdjoinRoot.of _ (X j) :=
  toAdjoinRoot_X_of_ne n hj

end AdjoinRoot

/-- Let `w` be a polynomial not involving the variable `X i`, and let `0 < n`. Substituting
`X i ^ n + w` for `X i` is a faithfully flat endomorphism of `MvPolynomial σ R`. -/
theorem faithfullyFlat_aeval_update_X_pow_add {R σ : Type*} [CommRing R] [DecidableEq σ]
    {i : σ} {w : MvPolynomial σ R} (hw : i ∉ w.vars) {n : ℕ} (hn : n ≠ 0) :
    (aeval (Function.update X i (X i ^ n + w)) :
      MvPolynomial σ R →ₐ[R] MvPolynomial σ R).toRingHom.FaithfullyFlat := by
  cases subsingleton_or_nontrivial R
  · exact .of_bijective ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  -- The relation `T ^ n + w - X i` is monic in `T`, so `R'[T] ⧸ (T ^ n + w - X i)` is free.
  let e := adjoinRootEquivOfNotMemVars hw n
  have := (Polynomial.monic_X_pow_add_C (w - X i) hn).free_adjoinRoot
  have : Nontrivial (AdjoinRoot (Polynomial.X ^ n + Polynomial.C (w - X i))) :=
    e.toEquiv.nontrivial
  rw [← adjoinRootEquivOfNotMemVars_comp_algebraMap hw n]
  exact (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance).comp (.of_bijective e.bijective)

section XPowMulX

variable {ι : Type*}

/-- Substituting `X (inl i) ^ n * X (inr i)` for `X i` is a faithfully flat ring homomorphism
`MvPolynomial ι R → MvPolynomial (ι ⊕ ι) R`. The target is free over the source, on the monomials in
which, for each `i`, the exponent of `X (inl i)` is below `n` or that of `X (inr i)` is zero. -/
theorem faithfullyFlat_aeval_X_inl_pow_mul_X_inr (R ι : Type*) [CommRing R] (n : ℕ) :
    (aeval fun i ↦ X (.inl i) ^ n * X (.inr i) :
      MvPolynomial ι R →ₐ[R] MvPolynomial (ι ⊕ ι) R).toRingHom.FaithfullyFlat := by
  let e := Equiv.ofBijective _ (Finsupp.bijective_add_sumElim_nsmul (σ := ι) n)
  have : Nonempty {k : ι ⊕ ι →₀ ℕ // ∀ i, k (.inl i) < n ∨ k (.inr i) = 0} := ⟨⟨0, by simp⟩⟩
  refine .of_basis_mul _ (basisMonomials ι R) (fun k ↦ monomial k.val 1)
    ((basisMonomials (ι ⊕ ι) R).reindex e.symm) fun u k ↦ ?_
  have hmon : (aeval fun i ↦ X (.inl i) ^ n * X (.inr i) :
      MvPolynomial ι R →ₐ[R] MvPolynomial (ι ⊕ ι) R) (monomial u 1) =
        monomial (Finsupp.sumElim (n • u) u) 1 := by
    induction u using Finsupp.induction_linear with
    | zero => simp
    | add u v hu hv =>
      have hmul : (monomial (u + v) 1 : MvPolynomial ι R) = monomial u 1 * monomial v 1 := by
        simp [monomial_mul_monomial]
      rw [hmul, map_mul, hu, hv]
      simp [monomial_mul_monomial, smul_add, Finsupp.sumElim_add]
    | single i m =>
      simp [aeval_monomial, mul_pow, X_pow_eq_monomial, monomial_pow, mul_comm m n,
        -Finsupp.single_mul]
  simp [e, hmon, monomial_mul_monomial]

/-- The substitution `X (inl i) ↦ X (inl i) ^ n * X (inr (i, 0))`,
`X (inr (i, k)) ↦ X (inr (i, k + 1))` is a faithfully flat endomorphism of
`MvPolynomial (ι ⊕ ι × ℕ) R`. -/
theorem faithfullyFlat_aeval_sumElim_X_pow_mul_X_shift (R ι : Type*) [CommRing R] (n : ℕ) :
    (aeval (Sum.elim (fun i ↦ X (.inl i) ^ n * X (.inr (i, 0))) fun u ↦ X (.inr (u.1, u.2 + 1))) :
      MvPolynomial (ι ⊕ ι × ℕ) R →ₐ[R] MvPolynomial (ι ⊕ ι × ℕ) R).toRingHom.FaithfullyFlat := by
  -- With the `X (inr (i, k))` as coefficients, it is the substitution of `X i ^ n * Y i` for `X i`,
  -- up to renumbering the variables.
  let e := sumAlgEquiv R ι (ι × ℕ)
  let σ : (ι ⊕ ι) ⊕ ι × ℕ ≃ ι ⊕ ι × ℕ :=
    (Equiv.sumAssoc ι ι (ι × ℕ)).trans ((Equiv.refl ι).sumCongr (Equiv.sumProdNat ι))
  let ψ := (sumAlgEquiv R (ι ⊕ ι) (ι × ℕ)).symm.trans (renameEquiv R σ)
  let θ : MvPolynomial ι (MvPolynomial (ι × ℕ) R) →ₐ[MvPolynomial (ι × ℕ) R]
      MvPolynomial (ι ⊕ ι) (MvPolynomial (ι × ℕ) R) := aeval fun i ↦ X (.inl i) ^ n * X (.inr i)
  have h : aeval (Sum.elim (fun i ↦ X (.inl i) ^ n * X (.inr (i, 0)))
      fun u ↦ X (.inr (u.1, u.2 + 1))) =
        ψ.toAlgHom.comp ((θ.restrictScalars R).comp e.toAlgHom) :=
    MvPolynomial.algHom_ext <| by rintro (i | u) <;> simp [ψ, e, θ, σ]
  rw [h]
  exact (RingHom.FaithfullyFlat.comp (.of_bijective e.bijective)
    (faithfullyFlat_aeval_X_inl_pow_mul_X_inr _ ι n)).comp (.of_bijective ψ.bijective)

end XPowMulX

end MvPolynomial
