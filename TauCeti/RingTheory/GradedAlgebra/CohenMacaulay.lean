/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.RingTheory.MvPolynomial.Ideal
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import Mathlib.RingTheory.Regular.RegularSequence
public import TauCeti.RingTheory.CohenMacaulay.Basic
public import TauCeti.RingTheory.CohenMacaulay.Ring
public import TauCeti.RingTheory.MvPolynomial.Ideal
import Mathlib.Algebra.Module.LocalizedModule.IsLocalization
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Localization.Finiteness
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Regular.Flat
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import TauCeti.Algebra.Module.GradedModule.FreeLocalization
import TauCeti.RingTheory.CohenMacaulay.Flat
import TauCeti.RingTheory.Depth.Finite
import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Ideal
import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient
import TauCeti.RingTheory.LocalRing.Module
import TauCeti.RingTheory.Localization.AtPrime.Extension
import TauCeti.RingTheory.MvPolynomial.RegularSequence
import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous
import TauCeti.RingTheory.RegularLocalRing.CohenMacaulay
import TauCeti.RingTheory.RegularLocalRing.Free

/-!
# Macaulay's theorem and graded Cohen–Macaulay algebras

Let `k` be a field and `S` a nontrivial connected `ℕ`-graded `k`-algebra equipped with
positive-degree homogeneous elements `θ : σ → S` making `S` module-finite over `k[X_σ]`. Combining
graded local-to-global freeness over `k[X_σ]` (`TauCeti.GradedModule`) with the Auslander–Buchsbaum
criterion yields two classical consequences:

1. **Macaulay's theorem.** If the localization `S_{S₊}` at the irrelevant ideal is Cohen–Macaulay
   of dimension at least `|σ|`, then `S` is a finite free graded module over `k[X_σ]`, the elements
   `θ` are algebraically independent over `k` and form a regular sequence on `S`, and `S` is a
   Cohen–Macaulay ring.
2. **Graded retracts.** Any nontrivial connected `ℕ`-graded `k`-algebra `A` finite over `k[X_σ]`
   that is a `k[X_σ]`-linear retract of a module whose localization at `P₊` is free is likewise a
   finite free graded `k[X_σ]`-module, with `θ` algebraically independent and a regular sequence on
   `A`, and `A` is a Cohen–Macaulay ring.

## Main results

In `TauCeti.GradedAlgebra`:
* `free_localization_of_finite_of_isCohenMacaulay_localization_irrelevant`,
  `exists_homogeneous_basis_of_finite_of_isCohenMacaulay_localization_irrelevant`,
  `free_of_finite_of_isCohenMacaulay_localization_irrelevant`,
  `algebraicIndependent_of_finite_of_isCohenMacaulay_localization_irrelevant`,
  `exists_homogeneous_basis_adjoin_of_finite_of_isCohenMacaulay_localization_irrelevant`,
  `free_adjoin_of_finite_of_isCohenMacaulay_localization_irrelevant`,
  `isRegular_map_of_finite_of_isCohenMacaulay_localization_irrelevant`,
  `isRegular_ofFn_of_finite_of_isCohenMacaulay_localization_irrelevant`, and
  `isCohenMacaulay_of_finite_of_isCohenMacaulay_localization_irrelevant`:
  Macaulay's theorem.
* `exists_homogeneous_basis_of_retract`,
  `free_of_retract`,
  `algebraicIndependent_of_retract`,
  `exists_homogeneous_basis_adjoin_of_retract`,
  `free_adjoin_of_retract`,
  `isRegular_map_of_retract`,
  `isRegular_ofFn_of_retract`, and
  `isCohenMacaulay_of_retract`: the retract principle behind the
  Hochster–Eagon theorem.

## References

* F. S. Macaulay, *The Algebraic Theory of Modular Systems*, Cambridge University Press (1916).
* W. Bruns, J. Herzog, *Cohen–Macaulay Rings*, Cambridge University Press (1993), §2.1.
* L. Smith, *Polynomial invariants of finite groups. A survey of recent developments*,
  Bull. Amer. Math. Soc. **34** (1997), 211–250, Theorem 1.6 and pp. 219–220.
* M. Hochster, J. A. Eagon, *Cohen–Macaulay rings, invariant theory, and the generic perfection
  of determinantal loci*, Amer. J. Math. **93** (1971), 1020–1058.
* R. P. Stanley, *Invariants of finite groups and their applications to combinatorics*,
  Bull. Amer. Math. Soc. (N.S.) **1** (1979), 475–511, Theorem 3.2 and Lemma 3.3.
-/

public section

open DirectSum IsLocalRing MvPolynomial RingTheory.Sequence TauCeti

namespace TauCeti.GradedAlgebra

section FreeConsequences

variable {k σ A : Type*} [Field k] [Finite σ] [CommRing A] [Algebra k A]

omit [Finite σ] in
/-- Transport a finite basis over `MvPolynomial σ k` (from `aeval θ`) to a finite basis over
`Algebra.adjoin k (Set.range θ)` when `θ` is algebraically independent. -/
private noncomputable def basisAdjoinOfBasis {θ : σ → A} (hind : AlgebraicIndependent k θ) {n : ℕ}
    (b : letI := (MvPolynomial.aeval (R := k) θ).toRingHom.toAlgebra
      Module.Basis (Fin n) (MvPolynomial σ k) A) :
    Module.Basis (Fin n) (Algebra.adjoin k (Set.range θ)) A :=
  let := (MvPolynomial.aeval (R := k) θ).toRingHom.toAlgebra
  b.mapCoeffs hind.aevalEquiv.toRingEquiv fun c x ↦ by
    dsimp
    rw [Algebra.smul_def, Algebra.smul_def, RingHom.algebraMap_toAlgebra,
      hind.algebraMap_aevalEquiv]
    rfl

end FreeConsequences

universe u_S

section Macaulay

variable {k σ : Type*} {S : Type u_S} [Field k] [Finite σ] [CommRing S] [Algebra k S]
  {d : σ → ℕ} (𝒜 : ℕ → Submodule k S) [GradedAlgebra 𝒜]

omit [Finite σ] in
/-- Quotienting a finite `MvPolynomial σ k`-module `S` by `Ideal.span (Set.range θ)` gives a
finite-dimensional `k`-vector space. -/
private theorem finite_quotient_span_range {θ : σ → S}
    (hfin : (MvPolynomial.aeval (R := k) θ).Finite) :
    Module.Finite k (S ⧸ Ideal.span (Set.range θ)) := by
  classical
  let := (MvPolynomial.aeval (R := k) θ).toRingHom.toAlgebra
  set I := Ideal.span (Set.range θ)
  obtain ⟨s, hs⟩ := Module.finite_def.1 hfin
  refine Module.finite_def.2 ⟨s.image (Ideal.Quotient.mk I), eq_top_iff.2 fun y hy ↦ ?_⟩
  clear hy
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  have hx : x ∈ Submodule.span (MvPolynomial σ k) (s : Set S) := hs ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem a ha => exact Submodule.subset_span (Finset.mem_image_of_mem _ ha)
  | zero => exact zero_mem _
  | add _ _ _ _ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
  | smul p a _ ha =>
    have hp : p - C (p.coeff 0) ∈ idealOfVars σ k := by simp [MvPolynomial.mem_idealOfVars_iff]
    have hpa : Ideal.Quotient.mk I (p • a) = p.coeff 0 • Ideal.Quotient.mk I a := by
      rw [← Ideal.Quotient.mkₐ_eq_mk k I, ← _root_.map_smul, Ideal.Quotient.mkₐ_eq_mk,
        ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem,
        Algebra.smul_def (R := MvPolynomial σ k), Algebra.smul_def (R := k),
        RingHom.algebraMap_toAlgebra, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        ← aeval_C (R := k) θ (p.coeff 0), ← sub_mul, ← map_sub]
      refine Ideal.mul_mem_right a I ?_
      dsimp only [I]
      rw [← MvPolynomial.map_aeval_idealOfVars (R := k) θ]
      exact Ideal.mem_map_of_mem _ hp
    rw [hpa]
    exact Submodule.smul_mem _ _ ha

omit [Finite σ] in
/-- Powers of a positive-degree homogeneous element whose powers stay nonzero in a graded
quotient are `k`-linearly independent. -/
private theorem linearIndependent_quotient_mk_pow_of_ne_zero {I : Ideal S}
    (hI_hom : I.IsHomogeneous 𝒜) {n : ℕ} (hn : 0 < n) {x : S} (hx : x ∈ 𝒜 n)
    (hne : ∀ m : ℕ, Ideal.Quotient.mk I (x ^ (m + 1)) ≠ 0) :
    LinearIndependent k fun m : ℕ ↦ Ideal.Quotient.mk I (x ^ (m + 1)) := by
  let := gradedAlgebraQuotientPiece 𝒜 I hI_hom
  rw [linearIndependent_iff']
  intro t c hc m hm
  have hm0 : c m • Ideal.Quotient.mk I (x ^ (m + 1)) = 0 := by
    have hd := congrArg (fun z ↦ (decompose (quotientPiece 𝒜 I) z ((m + 1) * n) : S ⧸ I)) hc
    rw [DirectSum.decompose_zero, DirectSum.zero_apply, ZeroMemClass.coe_zero,
      DirectSum.decompose_sum, DFinsupp.finsetSum_apply,
      AddSubmonoidClass.coe_finsetSum, Finset.sum_eq_single m] at hd
    · have hmem : Ideal.Quotient.mk I (x ^ (m + 1)) ∈ quotientPiece 𝒜 I ((m + 1) * n) :=
        mk_mem_quotientPiece 𝒜 I (by simpa [smul_eq_mul] using SetLike.pow_mem_graded (m + 1) hx)
      have hsm : (decompose (quotientPiece 𝒜 I) (c m • Ideal.Quotient.mk I (x ^ (m + 1)))
          ((m + 1) * n) : S ⧸ I) = c m • Ideal.Quotient.mk I (x ^ (m + 1)) := by
        rw [DirectSum.decompose_smul, DirectSum.smul_apply, Submodule.coe_smul,
          DirectSum.decompose_of_mem_same _ hmem]
      exact hsm.symm.trans hd
    · intro j _ hjm
      have hmem : Ideal.Quotient.mk I (x ^ (j + 1)) ∈ quotientPiece 𝒜 I ((j + 1) * n) :=
        mk_mem_quotientPiece 𝒜 I (by simpa [smul_eq_mul] using SetLike.pow_mem_graded (j + 1) hx)
      have hne_deg : (j + 1) * n ≠ (m + 1) * n := fun heq ↦
        hjm (by have := mul_right_cancel₀ hn.ne' heq; omega)
      rw [DirectSum.decompose_smul, DirectSum.smul_apply, Submodule.coe_smul,
        DirectSum.decompose_of_mem_ne _ hmem hne_deg]
      simp
    · exact fun hnm ↦ (hnm hm).elim
  exact (smul_eq_zero.1 hm0).resolve_right (hne m)

omit [Finite σ] in
/-- Every prime of `S` lying over `idealOfVars σ k` along a finite map `k[X_σ] → S` sending `X_i`
to positive-degree homogeneous elements must equal the irrelevant ideal `S₊`. -/
private theorem eq_irrelevant_of_liesOver_idealOfVars
    [Nontrivial S] (h𝒜 : ∀ x ∈ 𝒜 0, x ∈ (⊥ : Subalgebra k S))
    {θ : σ → S} (hθ : ∀ i, θ i ∈ 𝒜 (d i)) (hfin : (MvPolynomial.aeval (R := k) θ).Finite)
    {Q : Ideal S} [Q.IsPrime]
    (hQ : Q.comap (MvPolynomial.aeval (R := k) θ).toRingHom = idealOfVars σ k) :
    Q = (HomogeneousIdeal.irrelevant 𝒜).toIdeal := by
  classical
  have hS : (HomogeneousIdeal.irrelevant 𝒜).toIdeal.IsMaximal :=
    isMaximal_toIdeal_irrelevant 𝒜 h𝒜
  have hspan_le : Ideal.span (Set.range θ) ≤ Q := by
    rw [← MvPolynomial.map_aeval_idealOfVars (R := k) θ]
    exact Ideal.map_le_iff_le_comap.mpr hQ.ge
  set I := Ideal.span (Set.range θ)
  have hI_hom : I.IsHomogeneous 𝒜 :=
    Ideal.homogeneous_span 𝒜 _ (by rintro _ ⟨i, rfl⟩; exact ⟨d i, hθ i⟩)
  have : Module.Finite k (S ⧸ I) := finite_quotient_span_range hfin
  have hle : (HomogeneousIdeal.irrelevant 𝒜).toIdeal ≤ Q := by
    intro s hs
    rw [← sum_support_decompose 𝒜 s]
    refine Q.sum_mem fun n _ ↦ ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have : (decompose 𝒜 s 0 : S) = 0 := by
        simpa [HomogeneousIdeal.toIdeal_irrelevant] using hs
      simp [this]
    · set x : S := (decompose 𝒜 s n : S)
      by_contra hxQ
      have hne (m : ℕ) : Ideal.Quotient.mk I (x ^ (m + 1)) ≠ 0 := fun h0 ↦ by
        rw [Ideal.Quotient.eq_zero_iff_mem] at h0
        exact hxQ (Ideal.IsPrime.mem_of_pow_mem inferInstance (m + 1) (hspan_le h0))
      exact @not_finite ℕ _ (linearIndependent_quotient_mk_pow_of_ne_zero 𝒜 hI_hom hn
        (SetLike.coe_mem _) hne).finite
  exact (hS.eq_of_le (Ideal.IsPrime.ne_top inferInstance) hle).symm

omit [Finite σ] in
private theorem isGreatest_irrelevant_comap_le
    [Nontrivial S] (h𝒜 : ∀ x ∈ 𝒜 0, x ∈ (⊥ : Subalgebra k S))
    (hd : ∀ i, 0 < d i) {θ : σ → S} (hθ : ∀ i, θ i ∈ 𝒜 (d i))
    (hfin : (MvPolynomial.aeval (R := k) θ).Finite) :
    letI := (MvPolynomial.aeval (R := k) θ).toRingHom.toAlgebra
    IsGreatest
      {J : Ideal S | J.comap (algebraMap (MvPolynomial σ k) S) ≤ idealOfVars σ k}
      (HomogeneousIdeal.irrelevant 𝒜).toIdeal := by
  let := (MvPolynomial.aeval (R := k) θ).toRingHom.toAlgebra
  set P₀ := idealOfVars σ k
  set S₀ := (HomogeneousIdeal.irrelevant 𝒜).toIdeal
  have hS_max : S₀.IsMaximal := isMaximal_toIdeal_irrelevant 𝒜 h𝒜
  have hS_under : S₀.comap (algebraMap (MvPolynomial σ k) S) = P₀ := by
    have hmap : P₀.map (MvPolynomial.aeval (R := k) θ) ≤ S₀ := by
      dsimp only [P₀]
      rw [MvPolynomial.map_aeval_idealOfVars (R := k) θ, Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, HomogeneousIdeal.mem_iff, HomogeneousIdeal.mem_irrelevant_iff]
      exact DirectSum.decompose_of_mem_ne 𝒜 (hθ i) (hd i).ne.symm
    exact (MvPolynomial.isMaximal_idealOfVars σ k).eq_of_le
      (Ideal.comap_ne_top _ hS_max.ne_top) (Ideal.map_le_iff_le_comap.mp hmap) |>.symm
  refine ⟨hS_under.le, fun J hJ ↦ ?_⟩
  have : Module.Finite (MvPolynomial σ k) S :=
    RingHom.finite_algebraMap.mp (by rw [RingHom.algebraMap_toAlgebra]; exact hfin)
  have : Algebra.IsIntegral (MvPolynomial σ k) S := inferInstance
  obtain ⟨Q, hJQ, hQ, hQP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral P₀ J hJ
  exact hJQ.trans_eq (eq_irrelevant_of_liesOver_idealOfVars 𝒜 h𝒜 hθ hfin hQP)

/-- **Macaulay's theorem (local freeness at `P₊`).** Let `S` be a nontrivial connected `ℕ`-graded
`k`-algebra finite over `k[X_σ]` via positive-degree homogeneous elements `θ : σ → S`. If `S_{S₊}`
is Cohen–Macaulay of dimension at least `|σ|`, then `S_{P₊}` is a free `k[X_σ]_{P₊}`-module. -/
theorem free_localization_of_finite_of_isCohenMacaulay_localization_irrelevant
    [Nontrivial S] (h𝒜 : ∀ x ∈ 𝒜 0, x ∈ (⊥ : Subalgebra k S))
    (hd : ∀ i, 0 < d i) {θ : σ → S} (hθ : ∀ i, θ i ∈ 𝒜 (d i))
    (hfin : (MvPolynomial.aeval (R := k) θ).Finite)
    [(HomogeneousIdeal.irrelevant 𝒜).toIdeal.IsPrime]
    (hcm : Module.IsCohenMacaulay
      (Localization.AtPrime (HomogeneousIdeal.irrelevant 𝒜).toIdeal)
      (Localization.AtPrime (HomogeneousIdeal.irrelevant 𝒜).toIdeal))
    (hdim : (Nat.card σ : WithBot ℕ∞) ≤
      ringKrullDim (Localization.AtPrime (HomogeneousIdeal.irrelevant 𝒜).toIdeal)) :
    letI := (MvPolynomial.aeval (R := k) θ).toRingHom.toAlgebra
    Module.Free (Localization.AtPrime (idealOfVars σ k))
      (LocalizedModule (idealOfVars σ k).primeCompl S) := by
  classical
  let := (MvPolynomial.aeval (R := k) θ).toRingHom.toAlgebra
  set P := MvPolynomial σ k
  set P₀ := idealOfVars σ k
  set R₀ := Localization.AtPrime P₀
  set S₀ := (HomogeneousIdeal.irrelevant 𝒜).toIdeal
  set L_ring := Localization (Algebra.algebraMapSubmonoid S P₀.primeCompl)
  have : IsLocalization.AtPrime L_ring S₀ :=
    IsLocalization.isLocalization_atPrime_of_isGreatest_comap_le
      (isGreatest_irrelevant_comap_le 𝒜 h𝒜 hd hθ hfin) L_ring
  have : IsLocalRing L_ring := IsLocalization.AtPrime.isLocalRing L_ring S₀
  let eMod : LocalizedModule P₀.primeCompl S ≃ₗ[R₀] L_ring :=
    (IsLocalizedModule.iso P₀.primeCompl
      (IsScalarTower.toAlgHom P S L_ring).toLinearMap).extendScalarsOfIsLocalization
        P₀.primeCompl R₀
  have : Module.Finite P S :=
    RingHom.finite_algebraMap.mp (by rw [RingHom.algebraMap_toAlgebra]; exact hfin)
  have : Module.Finite R₀ L_ring := Module.Finite.equiv eMod
  have : Small.{u_S} k := small_of_injective (algebraMap k S).injective
  have : Small.{u_S} σ := small_map (Finite.exists_equiv_fin σ).choose_spec.some
  have : Small.{u_S} R₀ := small_of_surjective Localization.mkHom_surjective
  have : Small.{u_S} L_ring := small_self L_ring
  have hL_cm : Module.IsCohenMacaulay L_ring L_ring :=
    (IsLocalization.AtPrime.isCohenMacaulay_self_iff S₀ L_ring).2 hcm
  have hL_dim : ringKrullDim L_ring = ringKrullDim (Localization.AtPrime S₀) :=
    ringKrullDim_eq_of_ringEquiv
      (IsLocalization.algEquiv S₀.primeCompl L_ring (Localization.AtPrime S₀)).toRingEquiv
  have hR₀_dim : ringKrullDim R₀ ≤ Nat.card σ := by
    have hP_dim : ringKrullDim P = (Nat.card σ : WithBot ℕ∞) := by
      rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
        ringKrullDim_eq_zero_of_field, zero_add]
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height P₀ R₀, ← hP_dim]
    exact Ideal.height_le_ringKrullDim_of_isPrime
  have hdepth : ringKrullDim R₀ ≤ (depth (ModuleCat.of R₀ L_ring) : WithBot ℕ∞) := by
    rw [TauCeti.depth_eq_depth_of_restrictScalars_finite (R := R₀) (S := L_ring) (M := L_ring),
      hL_cm.depth_eq, Module.supportDim_self_eq_ringKrullDim, hL_dim]
    exact hR₀_dim.trans hdim
  have : IsRegularLocalRing R₀ := inferInstance
  have : Module.Free R₀ L_ring :=
    TauCeti.IsRegularLocalRing.free_of_ringKrullDim_le_depth L_ring hdepth
  exact Module.Free.of_equiv eMod.symm

/-- **Macaulay's theorem (graded homogeneous basis).** A nontrivial connected `ℕ`-graded `k`-algebra
`S` finite over `k[X_σ]` via positive-degree homogeneous elements whose localization `S_{S₊}` is
Cohen–Macaulay of dimension at least `|σ|` admits a finite `k[X_σ]`-basis of homogeneous
elements. -/
theorem exists_homogeneous_basis_of_finite_of_isCohenMacaulay_localization_irrelevant
    [Nontrivial S] (h𝒜 : ∀ x ∈ 𝒜 0, x ∈ (⊥ : Subalgebra k S))
    (hd : ∀ i, 0 < d i) {θ : σ → S} (hθ : ∀ i, θ i ∈ 𝒜 (d i))
    (hfin : (MvPolynomial.aeval (R := k) θ).Finite)
    [(HomogeneousIdeal.irrelevant 𝒜).toIdeal.IsPrime]
    (hcm : Module.IsCohenMacaulay
      (Localization.AtPrime (HomogeneousIdeal.irrelevant 𝒜).toIdeal)
      (Localization.AtPrime (HomogeneousIdeal.irrelevant 𝒜).toIdeal))
    (hdim : (Nat.card σ : WithBot ℕ∞) ≤
      ringKrullDim (Localization.AtPrime (HomogeneousIdeal.irrelevant 𝒜).toIdeal)) :
    letI := (MvPolynomial.aeval (R := k) θ).toRingHom.toAlgebra
    ∃ (n : ℕ) (b : Module.Basis (Fin n) (MvPolynomial σ k) S), ∀ i, ∃ e, b i ∈ 𝒜 e := by
  let := (MvPolynomial.aeval (R := k) θ).toRingHom.toAlgebra
  have : IsScalarTower k (MvPolynomial σ k) S :=
    IsScalarTower.of_algebraMap_eq' (MvPolynomial.aeval (R := k) θ).comp_algebraMap.symm
  have : Module.Finite (MvPolynomial σ k) S :=
    RingHom.finite_algebraMap.mp (by rw [RingHom.algebraMap_toAlgebra]; exact hfin)
  have : Module.Free (Localization.AtPrime (idealOfVars σ k))
      (LocalizedModule (idealOfVars σ k).primeCompl S) :=
    free_localization_of_finite_of_isCohenMacaulay_localization_irrelevant 𝒜 h𝒜 hd hθ hfin hcm hdim
  refine TauCeti.GradedModule.exists_homogeneous_basis_of_free_localization hd 𝒜 ?_
  intro j n p hp s hs
  rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra]
  exact SetLike.mul_mem_graded (((mem_weightedHomogeneousSubmodule ..).1 hp).aeval_mem hθ) hs

/-- **Macaulay's theorem (freeness over `k[X_σ]`).** Under the hypotheses of Macaulay's theorem,
`S` is a free `k[X_σ]`-module. -/
theorem free_of_finite_of_isCohenMacaulay_localization_irrelevant
    [Nontrivial S] (h𝒜 : ∀ x ∈ 𝒜 0, x ∈ (⊥ : Subalgebra k S))
    (hd : ∀ i, 0 < d i) {θ : σ → S} (hθ : ∀ i, θ i ∈ 𝒜 (d i))
    (hfin : (MvPolynomial.aeval (R := k) θ).Finite)
    [(HomogeneousIdeal.irrelevant 𝒜).toIdeal.IsPrime]
    (hcm : Module.IsCohenMacaulay
      (Localization.AtPrime (HomogeneousIdeal.irrelevant 𝒜).toIdeal)
      (Localization.AtPrime (HomogeneousIdeal.irrelevant 𝒜).toIdeal))
    (hdim : (Nat.card σ : WithBot ℕ∞) ≤
      ringKrullDim (Localization.AtPrime (HomogeneousIdeal.irrelevant 𝒜).toIdeal)) :
    letI := (MvPolynomial.aeval (R := k) θ).toRingHom.toAlgebra
    Module.Free (MvPolynomial σ k) S := by
  let := (MvPolynomial.aeval (R := k) θ).toRingHom.toAlgebra
  obtain ⟨_, b, -⟩ :=
    exists_homogeneous_basis_of_finite_of_isCohenMacaulay_localization_irrelevant
      𝒜 h𝒜 hd hθ hfin hcm hdim
  exact Module.Free.of_basis b

/-- **Macaulay's theorem (algebraic independence).** Any system of positive-degree homogeneous
parameters on a nontrivial connected `ℕ`-graded Cohen–Macaulay algebra is algebraically
independent. -/
theorem algebraicIndependent_of_finite_of_isCohenMacaulay_localization_irrelevant
    [Nontrivial S] (h𝒜 : ∀ x ∈ 𝒜 0, x ∈ (⊥ : Subalgebra k S))
    (hd : ∀ i, 0 < d i) {θ : σ → S} (hθ : ∀ i, θ i ∈ 𝒜 (d i))
    (hfin : (MvPolynomial.aeval (R := k) θ).Finite)
    [(HomogeneousIdeal.irrelevant 𝒜).toIdeal.IsPrime]
    (hcm : Module.IsCohenMacaulay
      (Localization.AtPrime (HomogeneousIdeal.irrelevant 𝒜).toIdeal)
      (Localization.AtPrime (HomogeneousIdeal.irrelevant 𝒜).toIdeal))
    (hdim : (Nat.card σ : WithBot ℕ∞) ≤
      ringKrullDim (Localization.AtPrime (HomogeneousIdeal.irrelevant 𝒜).toIdeal)) :
    AlgebraicIndependent k θ := by
  let := (MvPolynomial.aeval (R := k) θ).toRingHom.toAlgebra
  have : Module.Free (MvPolynomial σ k) S :=
    free_of_finite_of_isCohenMacaulay_localization_irrelevant 𝒜 h𝒜 hd hθ hfin hcm hdim
  rw [algebraicIndependent_iff_injective_aeval]
  simpa [RingHom.algebraMap_toAlgebra] using
    FaithfulSMul.algebraMap_injective (MvPolynomial σ k) S

/-- **Macaulay's theorem (basis over `k[θ]`).** Under the hypotheses of Macaulay's theorem, `S`
admits a finite basis of homogeneous elements over `Algebra.adjoin k (Set.range θ)`. -/
theorem exists_homogeneous_basis_adjoin_of_finite_of_isCohenMacaulay_localization_irrelevant
    [Nontrivial S] (h𝒜 : ∀ x ∈ 𝒜 0, x ∈ (⊥ : Subalgebra k S))
    (hd : ∀ i, 0 < d i) {θ : σ → S} (hθ : ∀ i, θ i ∈ 𝒜 (d i))
    (hfin : (MvPolynomial.aeval (R := k) θ).Finite)
    [(HomogeneousIdeal.irrelevant 𝒜).toIdeal.IsPrime]
    (hcm : Module.IsCohenMacaulay
      (Localization.AtPrime (HomogeneousIdeal.irrelevant 𝒜).toIdeal)
      (Localization.AtPrime (HomogeneousIdeal.irrelevant 𝒜).toIdeal))
    (hdim : (Nat.card σ : WithBot ℕ∞) ≤
      ringKrullDim (Localization.AtPrime (HomogeneousIdeal.irrelevant 𝒜).toIdeal)) :
    ∃ (n : ℕ) (b : Module.Basis (Fin n) (Algebra.adjoin k (Set.range θ)) S),
      ∀ i, ∃ e, b i ∈ 𝒜 e := by
  let := (MvPolynomial.aeval (R := k) θ).toRingHom.toAlgebra
  obtain ⟨n, b, hb⟩ :=
    exists_homogeneous_basis_of_finite_of_isCohenMacaulay_localization_irrelevant
      𝒜 h𝒜 hd hθ hfin hcm hdim
  have hind : AlgebraicIndependent k θ :=
    algebraicIndependent_of_finite_of_isCohenMacaulay_localization_irrelevant
      𝒜 h𝒜 hd hθ hfin hcm hdim
  refine ⟨n, basisAdjoinOfBasis hind b, fun i ↦ ?_⟩
  simpa [basisAdjoinOfBasis] using hb i

/-- **Macaulay's theorem (freeness over `k[θ]`).** Under the hypotheses of Macaulay's theorem, `S`
is a free module over `Algebra.adjoin k (Set.range θ)`. -/
theorem free_adjoin_of_finite_of_isCohenMacaulay_localization_irrelevant
    [Nontrivial S] (h𝒜 : ∀ x ∈ 𝒜 0, x ∈ (⊥ : Subalgebra k S))
    (hd : ∀ i, 0 < d i) {θ : σ → S} (hθ : ∀ i, θ i ∈ 𝒜 (d i))
    (hfin : (MvPolynomial.aeval (R := k) θ).Finite)
    [(HomogeneousIdeal.irrelevant 𝒜).toIdeal.IsPrime]
    (hcm : Module.IsCohenMacaulay
      (Localization.AtPrime (HomogeneousIdeal.irrelevant 𝒜).toIdeal)
      (Localization.AtPrime (HomogeneousIdeal.irrelevant 𝒜).toIdeal))
    (hdim : (Nat.card σ : WithBot ℕ∞) ≤
      ringKrullDim (Localization.AtPrime (HomogeneousIdeal.irrelevant 𝒜).toIdeal)) :
    Module.Free (Algebra.adjoin k (Set.range θ)) S := by
  obtain ⟨_, b, -⟩ :=
    exists_homogeneous_basis_adjoin_of_finite_of_isCohenMacaulay_localization_irrelevant
      𝒜 h𝒜 hd hθ hfin hcm hdim
  exact Module.Free.of_basis b

/-- **Macaulay's theorem (regular sequence).** Any duplicate-free list from a system of
positive-degree homogeneous parameters on a nontrivial connected `ℕ`-graded Cohen–Macaulay algebra
is an `S`-regular sequence. -/
theorem isRegular_map_of_finite_of_isCohenMacaulay_localization_irrelevant
    [Nontrivial S] (h𝒜 : ∀ x ∈ 𝒜 0, x ∈ (⊥ : Subalgebra k S))
    (hd : ∀ i, 0 < d i) {θ : σ → S} (hθ : ∀ i, θ i ∈ 𝒜 (d i))
    (hfin : (MvPolynomial.aeval (R := k) θ).Finite)
    [(HomogeneousIdeal.irrelevant 𝒜).toIdeal.IsPrime]
    (hcm : Module.IsCohenMacaulay
      (Localization.AtPrime (HomogeneousIdeal.irrelevant 𝒜).toIdeal)
      (Localization.AtPrime (HomogeneousIdeal.irrelevant 𝒜).toIdeal))
    (hdim : (Nat.card σ : WithBot ℕ∞) ≤
      ringKrullDim (Localization.AtPrime (HomogeneousIdeal.irrelevant 𝒜).toIdeal))
    {l : List σ} (hl : l.Nodup) :
    IsRegular S (l.map θ) := by
  let := (MvPolynomial.aeval (R := k) θ).toRingHom.toAlgebra
  have : Module.Free (MvPolynomial σ k) S :=
    free_of_finite_of_isCohenMacaulay_localization_irrelevant 𝒜 h𝒜 hd hθ hfin hcm hdim
  simpa [List.map_map, Function.comp_def, RingHom.algebraMap_toAlgebra] using
    (MvPolynomial.isRegular_map_X (R := k) l hl).of_faithfullyFlat (S := S)

/-- A finite `Fin n`-indexed system of positive-degree homogeneous parameters on a nontrivial
connected `ℕ`-graded Cohen–Macaulay algebra forms an `S`-regular sequence `List.ofFn θ`. -/
theorem isRegular_ofFn_of_finite_of_isCohenMacaulay_localization_irrelevant {n : ℕ} {d : Fin n → ℕ}
    [Nontrivial S] (h𝒜 : ∀ x ∈ 𝒜 0, x ∈ (⊥ : Subalgebra k S))
    (hd : ∀ i, 0 < d i) {θ : Fin n → S} (hθ : ∀ i, θ i ∈ 𝒜 (d i))
    (hfin : (MvPolynomial.aeval (R := k) θ).Finite)
    [(HomogeneousIdeal.irrelevant 𝒜).toIdeal.IsPrime]
    (hcm : Module.IsCohenMacaulay
      (Localization.AtPrime (HomogeneousIdeal.irrelevant 𝒜).toIdeal)
      (Localization.AtPrime (HomogeneousIdeal.irrelevant 𝒜).toIdeal))
    (hdim : (n : WithBot ℕ∞) ≤
      ringKrullDim (Localization.AtPrime (HomogeneousIdeal.irrelevant 𝒜).toIdeal)) :
    IsRegular S (List.ofFn θ) := by
  rw [List.ofFn_eq_map]
  exact isRegular_map_of_finite_of_isCohenMacaulay_localization_irrelevant 𝒜 h𝒜 hd hθ hfin hcm
    (by simpa using hdim) (List.nodup_finRange n)

/-- **Macaulay's theorem (global Cohen–Macaulay ring).** A nontrivial connected `ℕ`-graded
`k`-algebra finite over `k[X_σ]` via positive-degree homogeneous elements whose localization at
the irrelevant ideal is Cohen–Macaulay of dimension at least `|σ|` is globally a Cohen–Macaulay
ring. -/
theorem isCohenMacaulay_of_finite_of_isCohenMacaulay_localization_irrelevant
    [Nontrivial S] (h𝒜 : ∀ x ∈ 𝒜 0, x ∈ (⊥ : Subalgebra k S))
    (hd : ∀ i, 0 < d i) {θ : σ → S} (hθ : ∀ i, θ i ∈ 𝒜 (d i))
    (hfin : (MvPolynomial.aeval (R := k) θ).Finite)
    [(HomogeneousIdeal.irrelevant 𝒜).toIdeal.IsPrime]
    (hcm : Module.IsCohenMacaulay
      (Localization.AtPrime (HomogeneousIdeal.irrelevant 𝒜).toIdeal)
      (Localization.AtPrime (HomogeneousIdeal.irrelevant 𝒜).toIdeal))
    (hdim : (Nat.card σ : WithBot ℕ∞) ≤
      ringKrullDim (Localization.AtPrime (HomogeneousIdeal.irrelevant 𝒜).toIdeal)) :
    TauCeti.Ring.IsCohenMacaulay S := by
  let := (MvPolynomial.aeval (R := k) θ).toRingHom.toAlgebra
  have : Module.Free (MvPolynomial σ k) S :=
    free_of_finite_of_isCohenMacaulay_localization_irrelevant 𝒜 h𝒜 hd hθ hfin hcm hdim
  have : Module.Finite (MvPolynomial σ k) S :=
    RingHom.finite_algebraMap.mp (by rw [RingHom.algebraMap_toAlgebra]; exact hfin)
  have : Module.Flat (MvPolynomial σ k) S := Module.Flat.of_free
  refine @TauCeti.Ring.IsCohenMacaulay.of_finite_of_flat_of_small (MvPolynomial σ k) S _ _ _ ?_ _
    inferInstance inferInstance
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin σ
  have := small_of_injective (algebraMap k S).injective
  have := small_map e
  infer_instance

end Macaulay

section Retract

variable {k σ A M : Type*} [Field k] [Finite σ] [CommRing A] [Algebra k A]
  {d : σ → ℕ} (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜]
  [AddCommGroup M]

/-- **Hochster–Eagon retract principle (graded homogeneous basis).** A connected `ℕ`-graded
`k`-algebra `A` finite over `k[X_σ]` via positive-degree homogeneous elements that is a
`k[X_σ]`-linear retract of a module whose localization at `P₊` is free admits a finite
`k[X_σ]`-basis of homogeneous elements. -/
theorem exists_homogeneous_basis_of_retract
    (hd : ∀ i, 0 < d i) {θ : σ → A} (hθ : ∀ i, θ i ∈ 𝒜 (d i))
    (hfin : (MvPolynomial.aeval (R := k) θ).Finite)
    [Module (MvPolynomial σ k) M]
    (i : letI := (MvPolynomial.aeval (R := k) θ).toRingHom.toAlgebra;
      A →ₗ[MvPolynomial σ k] M)
    (r : letI := (MvPolynomial.aeval (R := k) θ).toRingHom.toAlgebra;
      M →ₗ[MvPolynomial σ k] A)
    (hr : ∀ a, r (i a) = a)
    (hfree : Module.Free (Localization.AtPrime (idealOfVars σ k))
      (LocalizedModule (idealOfVars σ k).primeCompl M)) :
    letI := (MvPolynomial.aeval (R := k) θ).toRingHom.toAlgebra
    ∃ (n : ℕ) (b : Module.Basis (Fin n) (MvPolynomial σ k) A), ∀ j, ∃ e, b j ∈ 𝒜 e := by
  let := (MvPolynomial.aeval (R := k) θ).toRingHom.toAlgebra
  have : IsScalarTower k (MvPolynomial σ k) A :=
    IsScalarTower.of_algebraMap_eq' (MvPolynomial.aeval (R := k) θ).comp_algebraMap.symm
  have : Module.Finite (MvPolynomial σ k) A :=
    RingHom.finite_algebraMap.mp (by rw [RingHom.algebraMap_toAlgebra]; exact hfin)
  have : Module.Free (Localization.AtPrime (idealOfVars σ k))
      (LocalizedModule (idealOfVars σ k).primeCompl A) :=
    Module.free_localizedModule_of_retract (idealOfVars σ k) i r hr
  refine TauCeti.GradedModule.exists_homogeneous_basis_of_free_localization hd 𝒜 ?_
  intro j n p hp a ha
  rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra]
  exact SetLike.mul_mem_graded (((mem_weightedHomogeneousSubmodule ..).1 hp).aeval_mem hθ) ha

/-- **Hochster–Eagon retract principle (freeness over `k[X_σ]`).** Under the hypotheses of the
graded retract principle, `A` is a free `k[X_σ]`-module. -/
theorem free_of_retract
    (hd : ∀ i, 0 < d i) {θ : σ → A} (hθ : ∀ i, θ i ∈ 𝒜 (d i))
    (hfin : (MvPolynomial.aeval (R := k) θ).Finite)
    [Module (MvPolynomial σ k) M]
    (i : letI := (MvPolynomial.aeval (R := k) θ).toRingHom.toAlgebra;
      A →ₗ[MvPolynomial σ k] M)
    (r : letI := (MvPolynomial.aeval (R := k) θ).toRingHom.toAlgebra;
      M →ₗ[MvPolynomial σ k] A)
    (hr : ∀ a, r (i a) = a)
    (hfree : Module.Free (Localization.AtPrime (idealOfVars σ k))
      (LocalizedModule (idealOfVars σ k).primeCompl M)) :
    letI := (MvPolynomial.aeval (R := k) θ).toRingHom.toAlgebra
    Module.Free (MvPolynomial σ k) A := by
  let := (MvPolynomial.aeval (R := k) θ).toRingHom.toAlgebra
  obtain ⟨_, b, -⟩ := exists_homogeneous_basis_of_retract 𝒜 hd hθ hfin i r hr hfree
  exact Module.Free.of_basis b

/-- **Hochster–Eagon retract principle (algebraic independence).** Under the hypotheses of the
graded retract principle with `A` nontrivial, `θ` is algebraically independent over `k`. -/
theorem algebraicIndependent_of_retract
    [Nontrivial A] (hd : ∀ i, 0 < d i) {θ : σ → A} (hθ : ∀ i, θ i ∈ 𝒜 (d i))
    (hfin : (MvPolynomial.aeval (R := k) θ).Finite)
    [Module (MvPolynomial σ k) M]
    (i : letI := (MvPolynomial.aeval (R := k) θ).toRingHom.toAlgebra;
      A →ₗ[MvPolynomial σ k] M)
    (r : letI := (MvPolynomial.aeval (R := k) θ).toRingHom.toAlgebra;
      M →ₗ[MvPolynomial σ k] A)
    (hr : ∀ a, r (i a) = a)
    (hfree : Module.Free (Localization.AtPrime (idealOfVars σ k))
      (LocalizedModule (idealOfVars σ k).primeCompl M)) :
    AlgebraicIndependent k θ := by
  let := (MvPolynomial.aeval (R := k) θ).toRingHom.toAlgebra
  have : Module.Free (MvPolynomial σ k) A := free_of_retract 𝒜 hd hθ hfin i r hr hfree
  rw [algebraicIndependent_iff_injective_aeval]
  simpa [RingHom.algebraMap_toAlgebra] using
    FaithfulSMul.algebraMap_injective (MvPolynomial σ k) A

/-- **Hochster–Eagon retract principle (basis over `k[θ]`).** Under the hypotheses of the graded
retract principle with `A` nontrivial, `A` admits a finite basis of homogeneous elements over
`Algebra.adjoin k (Set.range θ)`. -/
theorem exists_homogeneous_basis_adjoin_of_retract
    [Nontrivial A] (hd : ∀ i, 0 < d i) {θ : σ → A} (hθ : ∀ i, θ i ∈ 𝒜 (d i))
    (hfin : (MvPolynomial.aeval (R := k) θ).Finite)
    [Module (MvPolynomial σ k) M]
    (i : letI := (MvPolynomial.aeval (R := k) θ).toRingHom.toAlgebra;
      A →ₗ[MvPolynomial σ k] M)
    (r : letI := (MvPolynomial.aeval (R := k) θ).toRingHom.toAlgebra;
      M →ₗ[MvPolynomial σ k] A)
    (hr : ∀ a, r (i a) = a)
    (hfree : Module.Free (Localization.AtPrime (idealOfVars σ k))
      (LocalizedModule (idealOfVars σ k).primeCompl M)) :
    ∃ (n : ℕ) (b : Module.Basis (Fin n) (Algebra.adjoin k (Set.range θ)) A),
      ∀ j, ∃ e, b j ∈ 𝒜 e := by
  let := (MvPolynomial.aeval (R := k) θ).toRingHom.toAlgebra
  obtain ⟨n, b, hb⟩ := exists_homogeneous_basis_of_retract 𝒜 hd hθ hfin i r hr hfree
  have hind : AlgebraicIndependent k θ := algebraicIndependent_of_retract 𝒜 hd hθ hfin i r hr hfree
  refine ⟨n, basisAdjoinOfBasis hind b, fun j ↦ ?_⟩
  simpa [basisAdjoinOfBasis] using hb j

/-- **Hochster–Eagon retract principle (freeness over `k[θ]`).** Under the hypotheses of the
graded retract principle with `A` nontrivial, `A` is a free module over
`Algebra.adjoin k (Set.range θ)`. -/
theorem free_adjoin_of_retract
    [Nontrivial A] (hd : ∀ i, 0 < d i) {θ : σ → A} (hθ : ∀ i, θ i ∈ 𝒜 (d i))
    (hfin : (MvPolynomial.aeval (R := k) θ).Finite)
    [Module (MvPolynomial σ k) M]
    (i : letI := (MvPolynomial.aeval (R := k) θ).toRingHom.toAlgebra;
      A →ₗ[MvPolynomial σ k] M)
    (r : letI := (MvPolynomial.aeval (R := k) θ).toRingHom.toAlgebra;
      M →ₗ[MvPolynomial σ k] A)
    (hr : ∀ a, r (i a) = a)
    (hfree : Module.Free (Localization.AtPrime (idealOfVars σ k))
      (LocalizedModule (idealOfVars σ k).primeCompl M)) :
    Module.Free (Algebra.adjoin k (Set.range θ)) A := by
  obtain ⟨_, b, -⟩ := exists_homogeneous_basis_adjoin_of_retract 𝒜 hd hθ hfin i r hr hfree
  exact Module.Free.of_basis b

/-- **Hochster–Eagon retract principle (regular sequence).** Under the hypotheses of the graded
retract principle with `A` nontrivial, any duplicate-free list from `σ` maps under `θ` to an
`A`-regular sequence. -/
theorem isRegular_map_of_retract
    [Nontrivial A] (hd : ∀ i, 0 < d i) {θ : σ → A} (hθ : ∀ i, θ i ∈ 𝒜 (d i))
    (hfin : (MvPolynomial.aeval (R := k) θ).Finite)
    [Module (MvPolynomial σ k) M]
    (i : letI := (MvPolynomial.aeval (R := k) θ).toRingHom.toAlgebra;
      A →ₗ[MvPolynomial σ k] M)
    (r : letI := (MvPolynomial.aeval (R := k) θ).toRingHom.toAlgebra;
      M →ₗ[MvPolynomial σ k] A)
    (hr : ∀ a, r (i a) = a)
    (hfree : Module.Free (Localization.AtPrime (idealOfVars σ k))
      (LocalizedModule (idealOfVars σ k).primeCompl M))
    {l : List σ} (hl : l.Nodup) :
    IsRegular A (l.map θ) := by
  let := (MvPolynomial.aeval (R := k) θ).toRingHom.toAlgebra
  have : Module.Free (MvPolynomial σ k) A := free_of_retract 𝒜 hd hθ hfin i r hr hfree
  simpa [List.map_map, Function.comp_def, RingHom.algebraMap_toAlgebra] using
    (MvPolynomial.isRegular_map_X (R := k) l hl).of_faithfullyFlat (S := A)

/-- Under the hypotheses of the graded retract principle for a `Fin n`-indexed family on a
nontrivial algebra `A`, `List.ofFn θ` is an `A`-regular sequence. -/
theorem isRegular_ofFn_of_retract {n : ℕ} {d : Fin n → ℕ}
    [Nontrivial A] (hd : ∀ i, 0 < d i) {θ : Fin n → A} (hθ : ∀ i, θ i ∈ 𝒜 (d i))
    (hfin : (MvPolynomial.aeval (R := k) θ).Finite)
    [Module (MvPolynomial (Fin n) k) M]
    (i : letI := (MvPolynomial.aeval (R := k) θ).toRingHom.toAlgebra;
      A →ₗ[MvPolynomial (Fin n) k] M)
    (r : letI := (MvPolynomial.aeval (R := k) θ).toRingHom.toAlgebra;
      M →ₗ[MvPolynomial (Fin n) k] A)
    (hr : ∀ a, r (i a) = a)
    (hfree : Module.Free (Localization.AtPrime (idealOfVars (Fin n) k))
      (LocalizedModule (idealOfVars (Fin n) k).primeCompl M)) :
    IsRegular A (List.ofFn θ) := by
  rw [List.ofFn_eq_map]
  exact isRegular_map_of_retract 𝒜 hd hθ hfin i r hr hfree (List.nodup_finRange n)

/-- **Hochster–Eagon retract principle (Cohen–Macaulay ring).** Under the hypotheses of the
graded retract principle with `A` nontrivial, `A` is a Cohen–Macaulay ring. -/
theorem isCohenMacaulay_of_retract
    [Nontrivial A] (hd : ∀ i, 0 < d i) {θ : σ → A} (hθ : ∀ i, θ i ∈ 𝒜 (d i))
    (hfin : (MvPolynomial.aeval (R := k) θ).Finite)
    [Module (MvPolynomial σ k) M]
    (i : letI := (MvPolynomial.aeval (R := k) θ).toRingHom.toAlgebra;
      A →ₗ[MvPolynomial σ k] M)
    (r : letI := (MvPolynomial.aeval (R := k) θ).toRingHom.toAlgebra;
      M →ₗ[MvPolynomial σ k] A)
    (hr : ∀ a, r (i a) = a)
    (hfree : Module.Free (Localization.AtPrime (idealOfVars σ k))
      (LocalizedModule (idealOfVars σ k).primeCompl M)) :
    TauCeti.Ring.IsCohenMacaulay A := by
  let := (MvPolynomial.aeval (R := k) θ).toRingHom.toAlgebra
  have : Module.Free (MvPolynomial σ k) A := free_of_retract 𝒜 hd hθ hfin i r hr hfree
  have : Module.Finite (MvPolynomial σ k) A :=
    RingHom.finite_algebraMap.mp (by rw [RingHom.algebraMap_toAlgebra]; exact hfin)
  have : Module.Flat (MvPolynomial σ k) A := Module.Flat.of_free
  refine @TauCeti.Ring.IsCohenMacaulay.of_finite_of_flat_of_small (MvPolynomial σ k) A _ _ _ ?_ _
    inferInstance inferInstance
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin σ
  have := small_of_injective (algebraMap k A).injective
  have := small_map e
  infer_instance

end Retract

end TauCeti.GradedAlgebra
