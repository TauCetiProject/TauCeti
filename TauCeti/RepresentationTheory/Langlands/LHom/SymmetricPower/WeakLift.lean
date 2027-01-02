/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Langlands.DeterminantSatake
public import TauCeti.RepresentationTheory.Langlands.LHom.SymmetricPower.Basic
public import TauCeti.RepresentationTheory.Langlands.LHom.WeakLift.Basic
import TauCeti.RingTheory.DiscreteValuationRing.FractionRing

/-!
# Weak symmetric power lifts

Let `F` be the fraction field of a Dedekind domain with finite residue fields, for example a number
field. A representation `P` of `GL_{k + 1}(𝔸ᶠ)` is a *weak symmetric power lift* of degree `k` of a
representation `π` of `GL₂(𝔸ᶠ)` if it is a weak lift along the L-homomorphism `Sym^k`
(`TauCeti.Langlands.LHom.symmetricPowerFinTwo`). We express this through the eigenvalues of the
Satake parameters: at almost all places `v`, if `a` and `b` are the eigenvalues of the Satake
parameter of `π`, then those of the Satake parameter of `P` are
`a ^ k, a ^ (k - 1) b, …, b ^ k`.

The existence of an automorphic weak lift `P` of every automorphic `π` is a case of functoriality
and is not proved here. We prove what a weak lift must satisfy, and treat two cases where it can be
written down: the degree `0`, and the one-dimensional representations `μ ∘ det` of `GL₂` for a Hecke
character `μ`, which lift to `μ ^ k ∘ det` on `GL_{k + 1}`.

The results that are not particular to `GL₂` are stated for a representation `π` of `GL_n(𝔸ᶠ)` and
its weak lifts to `GL_m(𝔸ᶠ)` along `Sym^k` (`TauCeti.Langlands.LHom.symmetricPower`), where `m` is
the number of monomials of degree `k` in `n` variables.

As in `TauCeti.Langlands.LHom.IsWeakLift`, there is a set `Φ v` of Frobenius elements for every
place `v`. The L-homomorphism `Sym^k` does not depend on them, so they only matter through the
condition that `Φ v` be nonempty.

## Main results

* `TauCeti.Langlands.LHom.isWeakLift_symmetricPower_iff`,
  `TauCeti.Langlands.LHom.isWeakLift_symmetricPowerFinTwo_iff`: weak symmetric power lifts in terms
  of the eigenvalues of the Satake parameters.
* `TauCeti.Langlands.LHom.IsWeakLift.eventually_apply_eq_pow_of_symmetricPower`: if the
  representation `π` of `GL_n(𝔸ᶠ)` has the central character `ω` and there are
  Frobenius elements at almost all places, then the central character of a weak symmetric power lift
  of degree `k`, if it has one, is `ω ^ (n + k - 1).choose n` on the uniformizers at almost all
  places.
* `TauCeti.Langlands.LHom.isWeakLift_symmetricPower_zero_iff`: the trivial character of `GL₁` is a
  weak lift of `π` of degree `0` exactly if `π` has Satake parameters at almost all places.
* `TauCeti.Langlands.LHom.isWeakLift_symmetricPowerFinTwo_detRepresentation`: `μ ^ k ∘ det` is a
  weak symmetric power lift of `μ ∘ det`.

## References

* A. Borel, *Automorphic L-functions*, §15.1.
* R. P. Langlands, *Problems in the theory of automorphic forms*.
* S. Gelbart, H. Jacquet, *A relation between automorphic representations of GL(2) and GL(3)*, for
  the existence of the lift of degree `2`.
-/

public section

open CategoryTheory Filter HeckeRing.GLn IsDedekindDomain Matrix NumberField Polynomial
open TauCeti.GeneralLinear (coordinateHopfAlgebra)
open TauCeti.GlobalNumberFields (HeckeCharacter)

namespace TauCeti.Langlands.LHom

variable {W : Type*} [Group W] [TopologicalSpace W] {k m n : ℕ}

section General

variable {O F : Type*} [CommRing O] [IsDedekindDomain O] [Ring.HasFiniteQuotients O] [Field F]
  [Algebra O F] [IsFractionRing O F] {V V' : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup V'] [Module ℂ V'] {Φ : HeightOneSpectrum O → Set W}
  {π : Representation ℂ (GL (Fin n) (FiniteAdeleRing O F)) V}
  {P : Representation ℂ (GL (Fin m) (FiniteAdeleRing O F)) V'}

/-- **Weak symmetric power lifts and eigenvalues.** The representation `P` of `GL_m(𝔸ᶠ)` is a weak
lift of the representation `π` of `GL_n(𝔸ᶠ)` along `Sym^k` exactly if, at almost all places `v`, `π`
has a Satake parameter with some eigenvalues `α i` and, if there are Frobenius elements at `v`, `P`
has a Satake parameter whose eigenvalues are the products of the `α i` over the monomials of
degree `k`. -/
theorem isWeakLift_symmetricPower_iff (e : Sym (Fin n) k ≃ Fin m) :
    (symmetricPower ℂ W e).IsWeakLift Φ π P ↔ ∀ᶠ v in cofinite, ∃ t α,
      π.HasSatakeParameterAt v t ∧ t.val.IsEigenvalueEnumeration α ∧ ((Φ v).Nonempty →
        ∃ s, P.HasSatakeParameterAt v s ∧ s.val.IsEigenvalueEnumeration
          fun j ↦ ((e.symm j : Multiset (Fin n)).map α).prod) := by
  rw [isWeakLift_iff_charpoly_eq (isAdmissible_symmetricPower e)]
  refine eventually_congr <| .of_forall fun v ↦ exists_congr fun t ↦ ⟨fun ⟨ht, h⟩ ↦ ?_,
    fun ⟨α, ht, hα, h⟩ ↦ ⟨ht, fun w hw ↦ ?_⟩⟩
  · obtain ⟨α, hα⟩ := exists_isEigenvalueEnumeration t.val
    refine ⟨α, ht, hα, fun ⟨w, hw⟩ ↦ ?_⟩
    obtain ⟨s, hs, hst⟩ := h w hw
    refine ⟨s, hs, ?_⟩
    rw [isEigenvalueEnumeration_iff_isRootEnumeration, hst,
      ← isEigenvalueEnumeration_iff_isRootEnumeration]
    exact isEigenvalueEnumeration_symmetricPower e hα w
  · obtain ⟨s, hs, hsα⟩ := h ⟨w, hw⟩
    exact ⟨s, hs, (isEigenvalueEnumeration_iff_charpoly_eq_prod.1 hsα).trans
      (isEigenvalueEnumeration_iff_charpoly_eq_prod.1
        (isEigenvalueEnumeration_symmetricPower e hα w)).symm⟩

/-- **Weak symmetric power lifts from `GL₂`.** The representation `P` of `GL_{k + 1}(𝔸ᶠ)` is a weak
symmetric power lift of `π` exactly if, at almost all places `v`, `π` has a Satake parameter with
some eigenvalues `a` and `b` and, if there are Frobenius elements at `v`, `P` has a Satake parameter
with the eigenvalues `a ^ (k - j) * b ^ j` for `0 ≤ j ≤ k`. -/
theorem isWeakLift_symmetricPowerFinTwo_iff
    {π : Representation ℂ (GL (Fin 2) (FiniteAdeleRing O F)) V}
    {P : Representation ℂ (GL (Fin (k + 1)) (FiniteAdeleRing O F)) V'} :
    (symmetricPowerFinTwo ℂ W k).IsWeakLift Φ π P ↔ ∀ᶠ v in cofinite, ∃ t, ∃ α : Fin 2 → ℂ,
      π.HasSatakeParameterAt v t ∧ t.val.IsEigenvalueEnumeration α ∧ ((Φ v).Nonempty →
        ∃ s, P.HasSatakeParameterAt v s ∧ s.val.IsEigenvalueEnumeration
          fun j ↦ α 0 ^ (k - j : ℕ) * α 1 ^ (j : ℕ)) := by
  simp only [isWeakLift_symmetricPower_iff, prod_map_symFinTwoEquiv_trans_revPerm_symm]

/-- **The central character of a weak symmetric power lift.** Let scalar matrices act on `π` through
`ω` and on a weak symmetric power lift `P` of degree `k` through `ω'`. If there are Frobenius
elements at almost all places, then at almost all places `ω' = ω ^ (n + k - 1).choose n` on the
uniformizers. For `n = 2` the exponent is `k (k + 1) / 2`. -/
theorem IsWeakLift.eventually_apply_eq_pow_of_symmetricPower
    {e : Sym (Fin n) k ≃ Fin m} (h : (symmetricPower ℂ W e).IsWeakLift Φ π P)
    (hΦ : ∀ᶠ v in cofinite, (Φ v).Nonempty)
    {ω ω' : (FiniteAdeleRing O F)ˣ →* ℂˣ}
    (hω : ∀ z x, π (GeneralLinearGroup.scalar (Fin n) z) x = (ω z : ℂ) • x)
    (hω' : ∀ z x, P (GeneralLinearGroup.scalar (Fin m) z) x = (ω' z : ℂ) • x) :
    ∀ᶠ v in cofinite, ∀ (ϖ : v.adicCompletionIntegers F) (ϖ' : (v.adicCompletion F)ˣ),
      Irreducible ϖ →
        algebraMap (v.adicCompletionIntegers F) (v.adicCompletion F) ϖ = (ϖ' : v.adicCompletion F) →
        ω' (FiniteAdeleRing.unitsOfAdicCompletion F v ϖ') =
          ω (FiniteAdeleRing.unitsOfAdicCompletion F v ϖ') ^ (n + k - 1).choose n := by
  filter_upwards [isWeakLift_iff.1 h, hΦ] with v ⟨t, ht, h⟩ ⟨w, hw⟩ ϖ ϖ' hϖ hϖ'
  rw [← (ht.apply_unitsMap_eq_one_and_det_eq hω hϖ hϖ').2,
    ← ((h w hw).apply_unitsMap_eq_one_and_det_eq hω' hϖ hϖ').2,
    det_generalLinearHom_symmetricPower_apply]

/-- **Symmetric power lifts of degree `0`.** The trivial character of `GL₁(𝔸ᶠ)` is a weak lift of
`π` along `Sym^0` exactly if `π` has Satake parameters at almost all places. -/
theorem isWeakLift_symmetricPower_zero_iff (e : Sym (Fin n) 0 ≃ Fin 1) :
    (symmetricPower ℂ W e).IsWeakLift Φ π (Representation.ofLinearCharacter
        ((1 : (FiniteAdeleRing O F)ˣ →* ℂˣ).comp (GeneralLinearGroup.det (n := Fin 1)))) ↔
      ∀ᶠ v in cofinite, ∃ t, π.HasSatakeParameterAt v t := by
  rw [symmetricPower_zero, isWeakLift_ofContinuousMonoidHom_iff, and_iff_left]
  refine .of_forall fun v w _ ↦ ?_
  obtain ⟨ϖ, ϖ', hϖ, hϖ'⟩ :=
    IsDiscreteValuationRing.exists_irreducible_algebraMap_eq_unit (v.adicCompletionIntegers F)
      (v.adicCompletion F)
  exact (Representation.hasSatakeParameterAt_ofLinearCharacter_det_iff hϖ hϖ').2 (by simp)

end General

section NumberField

variable {F : Type*} [Field F] [NumberField F] {Φ : HeightOneSpectrum (𝓞 F) → Set W}

/-- **Symmetric power lifts of one-dimensional representations.** For a Hecke character `μ` of a
number field, the representation `μ ^ k ∘ det` of `GL_{k + 1}` is a weak symmetric power lift of the
representation `μ ∘ det` of `GL₂`. At a place where `μ` is unramified, with `q` elements in the
residue field and with a uniformizer `ϖ`, the Satake parameter of `μ ∘ det` has the eigenvalues
`μ(ϖ) q ^ (± 1 / 2)`, and that of `μ ^ k ∘ det` has the eigenvalues `μ(ϖ) ^ k q ^ (k / 2 - j)` for
`0 ≤ j ≤ k`. -/
theorem isWeakLift_symmetricPowerFinTwo_detRepresentation (μ : HeckeCharacter F) (k : ℕ) :
    (symmetricPowerFinTwo ℂ W k).IsWeakLift Φ (μ.detRepresentation (Fin 2))
      ((μ ^ k).detRepresentation (Fin (k + 1))) := by
  rw [isWeakLift_iff]
  filter_upwards [μ.eventually_conductorExponent_eq_zero,
    (μ ^ k).eventually_conductorExponent_eq_zero] with v hv hvk
  obtain ⟨t, ht⟩ := Representation.exists_hasSatakeParameterAt_iff.2 <|
    (μ.exists_hasSphericalCharacter_detRepresentation_iff (ι := Fin 2) v).2 hv
  obtain ⟨θ', hθ'⟩ :=
    ((μ ^ k).exists_hasSphericalCharacter_detRepresentation_iff (ι := Fin (k + 1)) v).2 hvk
  refine ⟨t, ht, fun w _ ↦ ?_⟩
  obtain ⟨ϖ, ϖ', hϖ, hϖ'⟩ :=
    IsDiscreteValuationRing.exists_irreducible_algebraMap_eq_unit (v.adicCompletionIntegers F)
      (v.adicCompletion F)
  obtain ⟨hs, θ, hθ, hP⟩ := (Representation.hasSatakeParameter_iff hϖ hϖ').1
    (Representation.hasSatakeParameterAt_iff.1 ht)
  refine Representation.hasSatakeParameterAt_iff.2 <|
    (Representation.hasSatakeParameter_iff hϖ hϖ').2
      ⟨(isAdmissible_symmetricPower _).isSemisimple_generalLinearHom hs, θ', hθ', ?_⟩
  rw [HeckeCharacter.detRepresentation_comp_ofAdicCompletionGL] at hθ hθ'
  rw [hθ.glnHeckePolynomial_det ((μ.integralGL_le_ker_finiteComponent_comp_det_iff v).2 hv) hϖ hϖ',
    Finset.prod_range] at hP
  rw [hθ'.glnHeckePolynomial_det (((μ ^ k).integralGL_le_ker_finiteComponent_comp_det_iff v).2 hvk)
    hϖ hϖ', Finset.prod_range]
  -- The eigenvalues of `√q • t` are `μ(ϖ)` and `μ(ϖ) q`, and `√q ^ k • Sym^k t = Sym^k (√q • t)`.
  have h :=
    (isEigenvalueEnumeration_iff_charpoly_eq_prod.2 hP.symm).reindex_symmetricPower_fin_two k
  simp only [symmetricPower_smul, reindex_apply, submatrix_smul, Pi.smul_apply, Nat.reduceSub,
    pow_one, isEigenvalueEnumeration_iff_charpoly_eq_prod] at h
  rw [coe_generalLinearHom_symmetricPower_apply, reindex_apply, Nat.add_sub_cancel, h]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hj : k - (j : ℕ) + j = k := Nat.sub_add_cancel (Nat.lt_succ_iff.1 j.isLt)
  simp [mul_pow, ← mul_assoc, ← pow_add, hj]

end NumberField

end TauCeti.Langlands.LHom
