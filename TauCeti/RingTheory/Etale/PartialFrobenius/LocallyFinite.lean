/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.IsTensorProduct
public import TauCeti.LinearAlgebra.LinearMap.LocallyFinite
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Smooth.Flat
import TauCeti.Algebra.MvPolynomial.Degrees
import TauCeti.RingTheory.Etale.NoetherianDescent
import TauCeti.RingTheory.Flat.Models
import TauCeti.RingTheory.Flat.TorsionFree
import TauCeti.RingTheory.IsTensorProduct.Pushout
import TauCeti.RingTheory.MvPolynomial.IntegralTotalDegree
import TauCeti.RingTheory.Smooth.GeometricallyReduced
import TauCeti.RingTheory.TensorProduct.IsBaseChange
import TauCeti.RingTheory.TensorProduct.Reduced

/-!
# Partial Frobenius endomorphisms are locally finite

Let `K` and `Ω` be perfect fields with `K ⊆ Ω`, let `A` be a `K`-algebra and `R = Ω ⊗[K] A`. Let `B`
be a finite étale `R`-algebra with an `A`-algebra endomorphism `φ` that is semilinear over an
endomorphism `σ` of `Ω`. When `σ` is a Frobenius of `Ω`, such a `φ` is the partial Frobenius that
occurs in Drinfeld's lemma. This file proves that `φ` is locally finite: `B` is the union of its
finite-dimensional `φ`-stable `Ω`-subspaces. Then statements on semilinear endomorphisms of
finite-dimensional spaces, such as Lang's lemma, apply to `B`.

Finite étale cannot be weakened to finite: on `B = R[ε]` with `R = Ω[t]` and `ε ^ 2 = 0` the
endomorphism with `ε ↦ t ε` that fixes `t` is not locally finite.

## Outline of the proof

* If `A` is a domain of finite type, Noether normalization makes `B` finite and torsion-free over a
  polynomial ring `Ω[x]` whose variables are fixed by `φ`. If `b ∈ B` is a root of a monic
  polynomial over `Ω[x]`, then `φ b` is a root of the polynomial with coefficients transformed by
  `σ`, which has coefficients of the same total degree. As `B` is reduced, all `φ ^ n b` lie in a
  finite-dimensional subspace, by `MvPolynomial.fg_span_of_forall_exists_monic`. This step uses that
  `K` and `Ω` are perfect: then `R` and `B` are reduced, and finite extensions of `Ω(x)` reduce to
  separable ones.
* If `A` is of finite type, consider `φ ⊗ N` on `B ⊗[A] N` for finitely generated `A`-modules `N`.
  Local finiteness passes to extensions, so the case `N = A` reduces to `N = A ⧸ p` for primes `p`,
  which is the first case for `A ⧸ p`.
* In general `B` is a union of finite étale algebras over `Ω ⊗[K] A₁` for finitely generated
  subalgebras `A₁` of `A`, and `φ` preserves arbitrarily large ones.

## Main results

* `TauCeti.PartialFrobenius.isLocallyFinite`: the endomorphism `φ` is locally finite over `Ω`.

## References

* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), 719–891, §8, for finite-dimensional subspaces stable under the
  partial Frobenius. The argument there uses coherent sheaves on a projective compactification; here
  the pole at infinity is measured by the total degree instead.
-/

public section

open MvPolynomial TensorProduct

namespace TauCeti.PartialFrobenius

variable {K Ω A R B : Type*} [Field K] [Field Ω] [Algebra K Ω]
  [CommRing A] [Algebra K A] [CommRing R] [Algebra K R] [Algebra Ω R] [Algebra A R]
  [IsScalarTower K Ω R] [IsScalarTower K A R]
  [CommRing B] [Algebra R B] [Module.Finite R B]
  [Algebra Ω B] [IsScalarTower Ω R B] [Algebra A B] [IsScalarTower A R B]

omit [Algebra A B] [IsScalarTower A R B] [Module.Finite R B] [IsScalarTower Ω R B] [Algebra R B] in
/-- A ring endomorphism of `B` that is `σ`-semilinear acts on the constants from `Ω` by `σ`. -/
private theorem map_algebraMap_of_semilinear {σ : Ω →+* Ω} (F : B →ₛₗ[σ] B) {φ : B →+* B}
    (hF : ∀ b, F b = φ b) (c : Ω) : φ (algebraMap Ω B c) = algebraMap Ω B (σ c) := by
  rw [Algebra.algebraMap_eq_smul_one, ← hF, map_smulₛₗ, hF, map_one,
    Algebra.algebraMap_eq_smul_one]

attribute [local instance] MvPolynomial.algebraMvPolynomial in
/-- Noether normalization of `R`: if `A` is a domain of finite type over `K`, then `R` is finite and
torsion-free over a polynomial ring over `Ω` whose variables map into the image of `A`. -/
private theorem exists_mvPolynomial [Algebra.IsPushout K Ω A R] [IsDomain A]
    [Algebra.FiniteType K A] :
    ∃ (n : ℕ) (f : MvPolynomial (Fin n) Ω →ₐ[Ω] R), f.Finite ∧
      (∀ i, ∃ a : A, f (X i) = algebraMap A R a) ∧
      letI := f.toAlgebra; Module.IsTorsionFree (MvPolynomial (Fin n) Ω) R := by
  obtain ⟨n, g, hg, hgf⟩ := exists_finite_inj_algHom_of_fg K A
  let P := MvPolynomial (Fin n) K
  let P' := MvPolynomial (Fin n) Ω
  let : Algebra P A := g.toAlgebra
  have : IsScalarTower K P A := .of_algebraMap_eq fun c ↦ (g.commutes c).symm
  let f : P' →ₐ[Ω] R := aeval fun i ↦ algebraMap A R (g (X i))
  let : Algebra P' R := f.toAlgebra
  have : IsScalarTower Ω P' R := .of_algebraMap_eq fun c ↦ (f.commutes c).symm
  let : Algebra P R := ((algebraMap A R).comp (algebraMap P A)).toAlgebra
  have : IsScalarTower P A R := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower K P R := .to₁₂₄ K P A R
  have hP : (IsScalarTower.toAlgHom K P R) =
      (f.restrictScalars K).comp (IsScalarTower.toAlgHom K P P') :=
    MvPolynomial.algHom_ext fun i ↦ by
      simp [f, P, P', RingHom.algebraMap_toAlgebra]
  have : IsScalarTower P P' R := .of_algebraMap_eq fun p ↦ congr($hP p)
  have : IsScalarTower K P' R := .to₁₃₄ K Ω P' R
  have : Algebra.IsPushout K A Ω R := .symm inferInstance
  have : Algebra.IsPushout P A P' R := (Algebra.IsPushout.comp_iff K P Ω P').1 this
  have : Module.Finite P A := RingHom.finite_algebraMap.1 hgf
  have : FaithfulSMul P A := (faithfulSMul_iff_algebraMap_injective P A).2 hg
  have : Module.Flat P P' :=
    .isBaseChange K P Ω P' (Algebra.IsPushout.out (R := K) (S := P) (R' := Ω) (S' := P'))
  have := Module.IsTorsionFree.tensorProduct_of_flat P P' A
  have : Algebra.IsPushout P P' A R := .symm inferInstance
  let e := Algebra.IsPushout.equiv P P' A R
  exact ⟨n, f, RingHom.finite_algebraMap.2 (.of_isPushout P A P' R), fun i ↦
    ⟨g (X i), by simp [f]⟩, e.symm.injective.moduleIsTorsionFree _ (map_smul e.symm)⟩

/-- The iterates of `φ` on `b` are roots of monic polynomials with coefficients of bounded total
degree: `φ` transforms an equation of `b` by applying `σ` to the coefficients in `Ω`. -/
private theorem exists_monic_iterate {n : ℕ} {f : MvPolynomial (Fin n) Ω →ₐ[Ω] R} (hf : f.Finite)
    (hfA : ∀ i, ∃ a : A, f (X i) = algebraMap A R a) {σ : Ω →+* Ω} {φ : B →+* B}
    (hφA : ∀ a : A, φ (algebraMap A B a) = algebraMap A B a)
    (hφΩ : ∀ c : Ω, φ (algebraMap Ω B c) = algebraMap Ω B (σ c)) (b : B) :
    ∃ m, ∀ j, ∃ Q : Polynomial (MvPolynomial (Fin n) Ω), Q.Monic ∧
      (∀ i, (Q.coeff i).totalDegree ≤ m) ∧
      Q.eval₂ ((algebraMap R B).comp f.toRingHom) (φ^[j] b) = 0 := by
  let g : MvPolynomial (Fin n) Ω →+* B := (algebraMap R B).comp f.toRingHom
  have hg : g.Finite := .comp (RingHom.finite_algebraMap.2 inferInstance) hf
  -- `φ` acts on polynomials by applying `σ` to the coefficients
  have hφg : φ.comp g = g.comp (map σ) := by
    refine ringHom_ext (fun c ↦ ?_) fun i ↦ ?_
    · simp [g, ← algebraMap_eq, ← IsScalarTower.algebraMap_apply Ω R B, hφΩ]
    · obtain ⟨a, ha⟩ := hfA i
      simp [g, ha, ← IsScalarTower.algebraMap_apply A R B, hφA]
  obtain ⟨Q₀, hQ₀, hb⟩ := hg.to_isIntegral b
  obtain ⟨m, hm⟩ := exists_forall_totalDegree_coeff_le Q₀
  refine ⟨m, fun j ↦ ?_⟩
  induction j with
  | zero => exact ⟨Q₀, hQ₀, hm, hb⟩
  | succ j ih =>
    obtain ⟨Q, hQ, hQm, hQb⟩ := ih
    refine ⟨Q.map (map σ), hQ.map _, fun i ↦ ?_, ?_⟩
    · rw [Polynomial.coeff_map]
      exact (totalDegree_map_of_injective (Q.coeff i) σ.injective).trans_le (hQm i)
    · rw [Polynomial.eval₂_map, Function.iterate_succ_apply', ← hφg, ← Polynomial.hom_eval₂, hQb,
        map_zero]

variable (K A R) in
/-- Local finiteness when `A` is a domain of finite type. -/
private theorem isLocallyFinite_of_isDomain [Algebra.IsPushout K Ω A R] [Algebra.Etale R B]
    [PerfectField K] [PerfectField Ω] [IsDomain A] [Algebra.FiniteType K A]
    {σ : Ω →+* Ω} (F : B →ₛₗ[σ] B) {φ : B →+* B} (hF : ∀ b, F b = φ b)
    (hφA : ∀ a : A, φ (algebraMap A B a) = algebraMap A B a) :
    F.IsLocallyFinite := by
  obtain ⟨n, f, hf, hfA, hfR⟩ := exists_mvPolynomial (K := K) (Ω := Ω) (A := A) (R := R)
  let P := MvPolynomial (Fin n) Ω
  let : Algebra P R := f.toAlgebra
  let : Algebra P B := ((algebraMap R B).comp f.toRingHom).toAlgebra
  have : IsScalarTower P R B := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower Ω P R := .of_algebraMap_eq fun c ↦ (f.commutes c).symm
  have : IsScalarTower Ω P B := .to₁₂₄ Ω P R B
  have : Module.Finite P R := RingHom.finite_algebraMap.1 hf
  have : Module.Finite P B := .trans R B
  -- `B` is torsion-free over `P`, being flat over the torsion-free algebra `R`
  have : Module.IsTorsionFree P B := ⟨fun c hc ↦ by
    have hcR : IsRegular (algebraMap P R c) := (isLeftRegular_iff_isRegular).1 fun x y hxy ↦
      hc.isSMulRegular (M := R) (by simpa [Algebra.smul_def] using hxy)
    exact (isSMulRegular_algebraMap_iff R).1 (Module.Flat.isSMulRegular_of_isRegular hcR)⟩
  have : IsReduced R := isReduced_of_injective (Algebra.IsPushout.equiv K Ω A R).symm
    (Algebra.IsPushout.equiv K Ω A R).symm.injective
  have : IsReduced B := isReduced_of_smooth R B
  refine LinearMap.isLocallyFinite_of_forall_fg_span_iterate fun b ↦ ?_
  obtain ⟨m, hm⟩ := exists_monic_iterate hf hfA hφA (map_algebraMap_of_semilinear F hF) b
  refine fg_span_of_forall_exists_monic (ι := Fin n) m ?_
  rintro _ ⟨j, rfl⟩
  rw [show ⇑F = φ from funext hF]
  simpa only [Polynomial.aeval_def, RingHom.algebraMap_toAlgebra] using hm j

/-- The endomorphism `φ ⊗ N` of `B ⊗[A] N`, as a `σ`-semilinear map. -/
private def twist {σ : Ω →+* Ω} (F : B →ₛₗ[σ] B) (φ : B →ₐ[A] B)
    (hF : ∀ b, F b = φ b) (N : Type*) [AddCommGroup N] [Module A N] :
    B ⊗[A] N →ₛₗ[σ] B ⊗[A] N where
  toFun := φ.toLinearMap.rTensor N
  map_add' := map_add _
  map_smul' c x := by
    induction x with
    | add x y hx hy => simp only [smul_add, map_add, hx, hy]
    | tmul b n => simp [smul_tmul', ← hF]

@[simp]
private theorem twist_tmul {σ : Ω →+* Ω} (F : B →ₛₗ[σ] B) (φ : B →ₐ[A] B)
    (hF : ∀ b, F b = φ b) {N : Type*} [AddCommGroup N] [Module A N] (b : B) (n : N) :
    twist F φ hF N (b ⊗ₜ n) = φ b ⊗ₜ n := rfl

/-- `φ ⊗ N` is natural in the `A`-module `N`. -/
private theorem baseChange_twist {σ : Ω →+* Ω} (F : B →ₛₗ[σ] B) (φ : B →ₐ[A] B)
    (hF : ∀ b, F b = φ b) {N N' : Type*} [AddCommGroup N] [Module A N] [AddCommGroup N']
    [Module A N'] (g : N →ₗ[A] N') (x : B ⊗[A] N) :
    g.baseChange B (twist F φ hF N x) = twist F φ hF N' (g.baseChange B x) := by
  induction x with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b n => simp

variable (K A R) in
attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- Local finiteness of `φ ⊗ A ⧸ p` for a prime `p`, by base change to the domain `A ⧸ p`. -/
private theorem isLocallyFinite_quotient [Algebra.IsPushout K Ω A R] [Algebra.Etale R B]
    [PerfectField K] [PerfectField Ω] [Algebra.FiniteType K A] {σ : Ω →+* Ω}
    (F : B →ₛₗ[σ] B) (φ : B →ₐ[A] B) (hF : ∀ b, F b = φ b) (p : Ideal A) [p.IsPrime] :
    (twist F φ hF (A ⧸ p)).IsLocallyFinite := by
  let A' := A ⧸ p
  let R' := R ⊗[A] A'
  let B' := B ⊗[A] A'
  let ι : R' →ₐ[A] B' := Algebra.TensorProduct.map (IsScalarTower.toAlgHom A R B) (AlgHom.id A A')
  let : Algebra R' B' := ι.toRingHom.toAlgebra
  have hι (r : R) (a : A') : algebraMap R' B' (r ⊗ₜ a) = algebraMap R B r ⊗ₜ a := by
    simp [ι, R', B', A', RingHom.algebraMap_toAlgebra]
  have : IsScalarTower R R' B' :=
    IsScalarTower.of_algebraMap_eq (R := R) (S := R') (A := B') fun r ↦ (hι r 1).symm
  have : Algebra.IsPushout R B R' B' := Algebra.IsPushout.tensorProduct_tensorProduct A A' R B
    (RingHom.ext fun a ↦ (hι 1 a).trans (by simp))
  have : Algebra.IsPushout R R' B B' := .symm inferInstance
  have : Algebra.Etale R' B' := .of_equiv (A := R' ⊗[R] B) (Algebra.IsPushout.equiv R R' B B')
  have : Module.Finite R' B' := .of_isPushout R B R' B'
  have : IsScalarTower A' R' B' := .of_algebraMap_eq fun a ↦
    ((hι 1 a).trans (congrArg (· ⊗ₜ[A] a) (map_one _))).symm
  have : IsScalarTower Ω R' B' := .to₁₃₄ Ω R R' B'
  have : IsScalarTower K A' R' := .to₁₃₄ K A A' R'
  have : Algebra.IsPushout K Ω A' R' := by
    have : Algebra.IsPushout A A' R R' := .symm inferInstance
    have : Algebra.IsPushout K A Ω R := .symm inferInstance
    exact .symm ((Algebra.IsPushout.comp_iff K A Ω R).2 ‹Algebra.IsPushout A A' R R'›)
  -- `twist F φ hF A'` and the ring homomorphism `φ ⊗ A'` have the same underlying function
  refine isLocallyFinite_of_isDomain (B := B') K A' R'
    (φ := (Algebra.TensorProduct.map φ (AlgHom.id A A')).toRingHom) _ (fun _ ↦ rfl) fun a ↦ ?_
  simp [B', Algebra.TensorProduct.right_algebraMap_apply]

variable (K A R) in
/-- Local finiteness when `A` is of finite type, by dévissage of the `A`-module `A` into the
quotients `A ⧸ p`. -/
private theorem isLocallyFinite_of_finiteType [Algebra.IsPushout K Ω A R] [Algebra.Etale R B]
    [PerfectField K] [PerfectField Ω] [Algebra.FiniteType K A] {σ : Ω →+* Ω}
    (F : B →ₛₗ[σ] B) (φ : B →ₐ[A] B) (hF : ∀ b, F b = φ b) : F.IsLocallyFinite := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  suffices (twist F φ hF A).IsLocallyFinite from
    this.of_surjective (g := (AlgebraTensorModule.rid A B B).toLinearMap.restrictScalars Ω)
      (AlgebraTensorModule.rid A B B).surjective fun x ↦ by
        induction x with
        | add x y hx hy => simp only [map_add, hx, hy]
        | tmul b a => simp [hF]
  refine IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime (M := A) A
    (motive := fun N _ _ _ ↦ (twist F φ hF N).IsLocallyFinite) inferInstance ?_ ?_ ?_
  · intro N _ _ _ _
    exact LinearMap.isLocallyFinite_of_finite
  · intro N _ _ _ p e
    exact (isLocallyFinite_quotient K A R F φ hF p.asIdeal).of_injective
      (g := (e.toLinearMap.baseChange B).restrictScalars Ω) (e.lTensor B).injective
      (baseChange_twist F φ hF e.toLinearMap)
  · intro N₁ _ _ _ N₂ _ _ _ N₃ _ _ _ f g _ hg hfg h₁ h₃
    exact h₁.of_exact (g := (f.baseChange B).restrictScalars Ω)
      (g' := (g.baseChange B).restrictScalars Ω) h₃ (lTensor_exact B hfg hg)
      (baseChange_twist F φ hF f) (baseChange_twist F φ hF g)

variable (Ω R) in
/-- The homomorphism `Ω ⊗[K] A₁ → Ω ⊗[K] A ≃ R` for a subalgebra `A₁` of `A`. -/
private noncomputable def tensorHom [Algebra.IsPushout K Ω A R] (A₁ : Subalgebra K A) :
    Ω ⊗[K] A₁ →ₐ[Ω] R :=
  (Algebra.IsPushout.equiv K Ω A R).toAlgHom.comp (Algebra.TensorProduct.map (.id Ω Ω) A₁.val)

@[simp]
private theorem tensorHom_tmul [Algebra.IsPushout K Ω A R] (A₁ : Subalgebra K A) (c : Ω)
    (a : A₁) : tensorHom Ω R A₁ (c ⊗ₜ a) = algebraMap Ω R c * algebraMap A R a := by
  simp [tensorHom, Algebra.IsPushout.equiv_tmul]

/-- `tensorHom` is injective, since `Ω` is flat over `K`. -/
private theorem tensorHom_injective [Algebra.IsPushout K Ω A R] (A₁ : Subalgebra K A) :
    Function.Injective (tensorHom Ω R A₁) :=
  -- `tensorHom Ω R A₁` is by definition `lTensor Ω` of the inclusion `A₁ → A`, followed by the
  -- isomorphism `Ω ⊗[K] A ≃ R`
  (Algebra.IsPushout.equiv K Ω A R).injective.comp
    (Module.Flat.lTensor_preserves_injective_linearMap (M := Ω) A₁.val.toLinearMap
      Subtype.val_injective)

/-- Every finite subset of `R` comes from `Ω ⊗[K] A₁` for a finitely generated `A₁`. -/
private theorem exists_fg_subset_range [Algebra.IsPushout K Ω A R] (T : Finset R) :
    ∃ A₁ : Subalgebra K A, A₁.FG ∧ (T : Set R) ⊆ (tensorHom Ω R A₁).range := by
  classical
  have h : (T : Set R) ⊆ Submodule.span Ω (algebraMap A R '' Set.univ) := by
    rw [Set.image_univ]
    have h := (Algebra.IsPushout.out (R := K) (S := Ω) (R' := A) (S' := R)).span_range_eq_top
    exact fun x _ ↦ h.ge trivial
  obtain ⟨S, hS, hTS⟩ := Submodule.subset_span_finite_of_subset_span h
  obtain ⟨S₀, -, rfl⟩ := Finset.subset_set_image_iff.1 hS
  refine ⟨Algebra.adjoin K S₀, ⟨S₀, rfl⟩, hTS.trans ?_⟩
  refine Submodule.span_le (p := (tensorHom Ω R _).range.toSubmodule).2 ?_
  rw [Finset.coe_image]
  rintro _ ⟨a, ha, rfl⟩
  exact ⟨1 ⊗ₜ ⟨a, Algebra.subset_adjoin ha⟩, by simp⟩

omit [Algebra Ω B] [IsScalarTower Ω R B] [Algebra A B] [IsScalarTower A R B] in
/-- `B` is the union of finite étale algebras `B₁` over the subrings `Ω ⊗[K] A₁` of `R`, for
finitely generated `A₁`, that are all spanned by one finite set `S`. -/
private theorem exists_finset_forall_subset_subalgebra [Algebra.IsPushout K Ω A R]
    [Algebra.Etale R B] :
    ∃ S : Finset B, ∀ T : Finset B, ∃ (A₁ : Subalgebra K A)
      (B₁ : Subalgebra (tensorHom Ω R A₁).range B), A₁.FG ∧
        Algebra.Etale (tensorHom Ω R A₁).range B₁ ∧ Module.Finite (tensorHom Ω R A₁).range B₁ ∧
        B₁.toSubmodule = Submodule.span (tensorHom Ω R A₁).range (S : Set B) ∧
        (T : Set B) ⊆ B₁ := by
  classical
  obtain ⟨R₀, B₀, _, _, ⟨t, ht⟩, _, _, ⟨e⟩⟩ := Algebra.Etale.exists_subalgebra_fg_of_finite Ω R B
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R₀) (M := B₀)
  set S : Finset B := s.image fun i ↦ e.symm (1 ⊗ₜ i) with hS
  have hspan (x : B) : x ∈ Submodule.span R (S : Set B) := by
    have h : Submodule.span R (TensorProduct.mk R₀ R B₀ 1 '' (s : Set B₀)) = ⊤ := by
      rw [← Submodule.baseChange_span, hs, Submodule.baseChange_top]
    have hx := Submodule.mem_map_of_mem (f := e.symm.toLinearMap) (h.ge (x := e x) trivial)
    rw [Submodule.map_span, Set.image_image] at hx
    simpa [hS] using hx
  -- `A₁` generates `R₀` and the coefficients of the elements of `T` with respect to `S`
  choose c _ hc using fun x ↦ Submodule.mem_span_finset.1 (hspan x)
  refine ⟨S, fun T ↦ ?_⟩
  obtain ⟨A₁, hA₁, hle⟩ := exists_fg_subset_range (K := K) (Ω := Ω) (A := A)
    (t ∪ T.biUnion fun x ↦ S.image (c x))
  have hR₀ : R₀ ≤ (tensorHom Ω R A₁).range := by
    rw [← ht, Algebra.adjoin_le_iff]
    exact fun x hx ↦ hle (Finset.mem_coe.2 (Finset.mem_union_left _ hx))
  let : Algebra R₀ (tensorHom Ω R A₁).range := (Subalgebra.inclusion hR₀).toAlgebra
  have : IsScalarTower R₀ (tensorHom Ω R A₁).range R := .of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨B₁, ⟨e₁⟩, hB₁⟩ :=
    Module.Flat.exists_subalgebra_toSubmodule_eq_span (A₁ := (tensorHom Ω R A₁).range) e hs
  rw [← Finset.coe_image, ← hS] at hB₁
  refine ⟨A₁, B₁, hA₁, .of_equiv e₁, .equiv e₁.toLinearEquiv, hB₁, fun x hx ↦ ?_⟩
  rw [← hc x, SetLike.mem_coe, ← Subalgebra.mem_toSubmodule, hB₁]
  refine sum_mem fun i hi ↦ Submodule.smul_mem _
    (⟨c x i, hle (Finset.mem_coe.2 (Finset.mem_union_right _ ?_))⟩ : (tensorHom Ω R A₁).range)
    (Submodule.subset_span hi)
  exact Finset.mem_biUnion.2 ⟨x, hx, Finset.mem_image_of_mem _ hi⟩

omit [Module.Finite R B] in
attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- If `φ` preserves a finite étale algebra `B₁` over `Ω ⊗[K] A₁` with `A₁` finitely generated,
every element of `B₁` lies in a finitely generated stable `Ω`-subspace. -/
private theorem exists_fg_of_mem [Algebra.IsPushout K Ω A R] [PerfectField K] [PerfectField Ω]
    {σ : Ω →+* Ω}
    (F : B →ₛₗ[σ] B) (φ : B →ₐ[A] B) (hF : ∀ b, F b = φ b) {A₁ : Subalgebra K A} (hA₁ : A₁.FG)
    (B₁ : Subalgebra (tensorHom Ω R A₁).range B) [Algebra.Etale (tensorHom Ω R A₁).range B₁]
    [Module.Finite (tensorHom Ω R A₁).range B₁] (hφ : ∀ b ∈ B₁, φ b ∈ B₁) {b : B} (hb : b ∈ B₁) :
    ∃ W : Submodule Ω B, W.FG ∧ W ≤ W.comap F ∧ b ∈ W := by
  let R₁ := (tensorHom Ω R A₁).range
  let e : Ω ⊗[K] A₁ ≃ₐ[Ω] R₁ := AlgEquiv.ofInjective _ (tensorHom_injective A₁)
  let : Algebra A₁ R₁ := (e.toRingEquiv.toRingHom.comp (algebraMap A₁ (Ω ⊗[K] A₁))).toAlgebra
  -- `algebraMap A₁ R₁ a` is by definition `e (1 ⊗ₜ a)`, whose value in `R` is
  -- `tensorHom Ω R A₁ (1 ⊗ₜ a)`
  have he (a : A₁) : (algebraMap A₁ R₁ a : R) = algebraMap A R a :=
    (tensorHom_tmul A₁ 1 a).trans (by simp)
  have : IsScalarTower A₁ R₁ B := .of_algebraMap_eq fun a ↦
    (IsScalarTower.algebraMap_apply A R B a).trans (congrArg (algebraMap R B) (he a).symm)
  have : IsScalarTower K A₁ R₁ := .of_algebraMap_eq fun c ↦ Subtype.ext <|
    (IsScalarTower.algebraMap_apply K A R c).trans (he (algebraMap K A₁ c)).symm
  -- `e` commutes with the maps from `A₁` by definition of the `A₁`-algebra structure on `R₁`
  have : Algebra.IsPushout K Ω A₁ R₁ := .of_equiv (S' := Ω ⊗[K] A₁) e rfl
  have : Algebra.FiniteType K A₁ := ⟨(Subalgebra.fg_top _).2 hA₁⟩
  let φ₁ : B₁ →ₐ[A₁] B₁ := ((φ.restrictScalars A₁).comp (B₁.val.restrictScalars A₁)).codRestrict
    (B₁.restrictScalars A₁) fun x ↦ hφ x x.property
  -- `W₁` is `B₁` as an `Ω`-subspace; both have the same underlying type
  let W₁ : Submodule Ω B := (Subalgebra.toSubmodule B₁).restrictScalars Ω
  have hW₁ (x : B) : x ∈ W₁ ↔ x ∈ B₁ := by simp [W₁]
  have hFW₁ : ∀ x ∈ W₁, F x ∈ W₁ := fun x hx ↦ by
    rw [hW₁, hF]
    exact hφ x ((hW₁ x).1 hx)
  let F₁ : B₁ →ₛₗ[σ] B₁ := F.restrict hFW₁
  have hφ₁ (x : B₁) : (φ₁ x : B) = φ x := AlgHom.coe_codRestrict _ _ _ x
  have hF₁ (x : B₁) : (F₁ x : B) = F x := LinearMap.coe_restrict_apply hFW₁ x
  obtain ⟨W, hW, hWF, hbW⟩ := LinearMap.isLocallyFinite_iff.1
    (isLocallyFinite_of_finiteType K A₁ R₁ F₁ φ₁ fun x ↦ Subtype.ext <| by
      rw [hF₁, hφ₁, hF]) ⟨b, hb⟩
  refine ⟨W.map (B₁.val.toLinearMap.restrictScalars Ω), hW.map _, ?_, ⟨_, hbW, rfl⟩⟩
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨F₁ x, hWF hx, hF₁ x⟩

variable (K A R) in
/-- **Partial Frobenius endomorphisms are locally finite.** Let `K` and `Ω` be perfect fields, `A` a
`K`-algebra, `R = Ω ⊗[K] A` and `B` a finite étale `R`-algebra. An `A`-algebra endomorphism `φ` of
`B` that is semilinear over an endomorphism `σ` of `Ω` is locally finite over `Ω`: every element of
`B` lies in a finite-dimensional `φ`-stable `Ω`-subspace. -/
theorem isLocallyFinite [Algebra.IsPushout K Ω A R] [Algebra.Etale R B] [PerfectField K]
    [PerfectField Ω] {σ : Ω →+* Ω} (F : B →ₛₗ[σ] B) (φ : B →ₐ[A] B) (hF : ∀ b, F b = φ b) :
    F.IsLocallyFinite := by
  classical
  refine LinearMap.isLocallyFinite_iff.2 fun b ↦ ?_
  obtain ⟨S, hS⟩ :=
    exists_finset_forall_subset_subalgebra (K := K) (Ω := Ω) (A := A) (R := R) (B := B)
  obtain ⟨A₁, B₁, hA₁, _, _, hB₁, hT⟩ := hS (insert b (S.image φ))
  refine exists_fg_of_mem F φ hF hA₁ B₁ (fun x hx ↦ ?_) (hT (by simp))
  -- `φ` preserves the image of `Ω ⊗ A₁`
  have hφR (y : Ω ⊗[K] A₁) : φ (algebraMap R B (tensorHom Ω R A₁ y)) ∈ B₁ := by
    induction y with
    | add x y hx hy => simp only [map_add]; exact add_mem hx hy
    | tmul c a =>
      have hc : φ (algebraMap Ω B c) = algebraMap Ω B (σ c) :=
        map_algebraMap_of_semilinear F (φ := φ) hF c
      convert B₁.algebraMap_mem ⟨_, σ c ⊗ₜ a, rfl⟩ using 1
      rw [tensorHom_tmul, map_mul, map_mul, ← IsScalarTower.algebraMap_apply Ω R B, hc,
        ← IsScalarTower.algebraMap_apply A R B, φ.commutes]
      simp [IsScalarTower.algebraMap_apply Ω R B, IsScalarTower.algebraMap_apply A R B]
  rw [← Subalgebra.mem_toSubmodule, hB₁] at hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact hT (by simpa using .inr ⟨x, hx, rfl⟩)
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x _ hx =>
    rw [Algebra.smul_def, map_mul]
    obtain ⟨_, y, rfl⟩ := r
    exact mul_mem (hφR y) hx

end TauCeti.PartialFrobenius
