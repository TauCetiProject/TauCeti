/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.InducedHeckePolynomial.Quadratic
public import TauCeti.RepresentationTheory.Langlands.LHom.SymmetricPower.WeakLift
import TauCeti.LinearAlgebra.Matrix.Charpoly.Basic
import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.FiniteComponent
import TauCeti.RingTheory.DedekindDomain.PrimesAbove

/-!
# Weak symmetric power lifts of dihedral representations

Let `E/K` be a quadratic extension of number fields with nontrivial automorphism `σ`, and let `θ` be
a Hecke character of `E`. Let `π` be a representation of `GL₂(𝔸ᶠ)` whose Satake parameters are, at
almost all places `v` of `K`, those of the automorphic induction of `θ`: their characteristic
polynomial is the Hecke polynomial `∏_{u ∣ v} (X ^ f(u ∣ v) - θ(ϖ_u))`
(`TauCeti.ClassFieldTheory.inducedHeckePolynomial`). For `K = ℚ` and an imaginary quadratic field
`E` these include the representations of modular forms with complex multiplication by `E`.

We determine the weak symmetric power lifts of `π`. Under this hypothesis on `π`, a representation
`P` of `GL_{k + 1}(𝔸ᶠ)` is one exactly if, at almost all places `v` with Frobenius elements, it has
a Satake parameter with the characteristic polynomial of the isobaric sum of

* the automorphic inductions of the characters `θ ^ (k - j) (θ ∘ σ) ^ j` for `2 j < k`, and
* for even `k`, the restriction of `θ ^ (k / 2)` to the ideles of `K`.

For `k = 2` these are the automorphic induction of `θ ^ 2` and the restriction of `θ`, so the
parameters of a symmetric square lift are those of a sum of a representation of `GL₂` and a
character. We only prove the statements about the Satake parameters: we neither construct `P`, nor
the automorphic inductions or their isobaric sum.

## Main results

* `TauCeti.Langlands.LHom.isWeakLift_symmetricPowerFinTwo_iff_of_inducedHeckePolynomial`: the weak
  symmetric power lifts of `π`.
* `TauCeti.Langlands.LHom.isWeakLift_symmetricPowerFinTwo_two_iff_of_inducedHeckePolynomial`: the
  weak symmetric square lifts of `π`.

## References

* S. Gelbart, H. Jacquet, *A relation between automorphic representations of GL(2) and GL(3)*,
  Ann. Sci. École Norm. Sup. 11 (1978), for the symmetric square.
* J. Newton, J. A. Thorne, *Symmetric power functoriality for holomorphic modular forms, II*,
  Publ. Math. IHÉS 134 (2021), for the symmetric powers of modular forms with complex
  multiplication.
-/

public section

open Filter Finset IsDedekindDomain Matrix NumberField Polynomial TauCeti.ClassFieldTheory
  TauCeti.GlobalNumberFields
open scoped AdeleGaloisAction

namespace TauCeti.Langlands.LHom

variable {W : Type*} [Group W] [TopologicalSpace W] {K E : Type*} [Field K] [NumberField K]
  [Field E] [NumberField E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
  {Φ : HeightOneSpectrum (𝓞 K) → Set W} {V V' : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup V'] [Module ℂ V'] {π : Representation ℂ (GL (Fin 2) (FiniteAdeleRing (𝓞 K) K)) V}

/-- **The weak symmetric power lifts of a dihedral representation.** Let `E/K` be a quadratic
extension with nontrivial automorphism `σ`, let `θ` be a Hecke character of `E`, let `θ' = θ ∘ σ`
be its conjugate, written `DomMulAct.mk σ • θ`, and suppose that, at almost all places, `π` has a
Satake parameter with the Hecke polynomial of `θ` as characteristic polynomial. Then the
representation `P` of `GL_{k + 1}(𝔸ᶠ)` is a weak lift of `π` along `Sym^k` exactly if, at almost all
places `v` with Frobenius elements, it has a Satake parameter whose characteristic polynomial is the
product of the Hecke polynomials of the characters `θ ^ (k - j) * θ' ^ j` for `2 * j < k` and, if
`k` is even, of the factor `X - θ(ϖ_v) ^ (k / 2)`. -/
theorem isWeakLift_symmetricPowerFinTwo_iff_of_inducedHeckePolynomial {σ : Gal(E/K)} (hσ : σ ≠ 1)
    {θ : HeckeCharacter E}
    (hπ : ∀ᶠ v in cofinite, ∃ t, π.HasSatakeParameterAt v t ∧
      t.val.charpoly = inducedHeckePolynomial K (θ : IdeleClassGroup (𝓞 E) E →* ℂˣ) v) {k : ℕ}
    {P : Representation ℂ (GL (Fin (k + 1)) (FiniteAdeleRing (𝓞 K) K)) V'} :
    (symmetricPowerFinTwo ℂ W k).IsWeakLift Φ π P ↔ ∀ᶠ v in cofinite, (Φ v).Nonempty →
      ∃ s, P.HasSatakeParameterAt v s ∧ s.val.charpoly =
        (∏ j ∈ range ((k + 1) / 2),
          inducedHeckePolynomial K
            ((θ : IdeleClassGroup (𝓞 E) E →* ℂˣ) ^ (k - j) *
              (DomMulAct.mk σ • (θ : IdeleClassGroup (𝓞 E) E →* ℂˣ)) ^ j) v) *
          if Even k then
            X - C ((θ (ideleClassExtension K E (primeIdeleClass K v)) : ℂ) ^ (k / 2))
          else 1 := by
  rw [isWeakLift_symmetricPowerFinTwo_iff]
  refine eventually_congr ?_
  filter_upwards [hπ,
    HeightOneSpectrum.eventually_forall_liesOver θ.eventually_conductorExponent_eq_zero]
    with v ⟨t, ht, htθ⟩ hθ
  have hθ' (u : HeightOneSpectrum (𝓞 E)) (hu : u.asIdeal.LiesOver v.asIdeal) :
      ∀ x ∈ unitFiltration (u.adicCompletion E) 0,
        (θ : IdeleClassGroup (𝓞 E) E →* ℂˣ) (IdeleClassGroup.ofAdicCompletion (𝓞 E) E u x) = 1 := by
    simpa only [HeckeCharacter.finiteComponent_apply, MonoidHom.coe_ofClass] using
      (θ.conductorExponent_eq_zero_iff u).1 (hθ u hu)
  -- The eigenvalues of a Satake parameter of `π` are the roots of the Hecke polynomial of `θ`.
  have hα' {t' : GL (Fin 2) ℂ} {α : Fin 2 → ℂ} (ht' : π.HasSatakeParameterAt v t')
      (hα : t'.val.IsEigenvalueEnumeration α) :
      inducedHeckePolynomial K (θ : IdeleClassGroup (𝓞 E) E →* ℂˣ) v =
        (X - C (α 0)) * (X - C (α 1)) := by
    rw [← htθ, ← Fin.prod_univ_two fun i ↦ X - C (α i),
      ← isEigenvalueEnumeration_iff_charpoly_eq_prod.1 hα]
    exact (charpoly_eq_of_isConj ((Units.coeHom _).map_isConj (ht.isConj ht'))).symm
  have h {t' : GL (Fin 2) ℂ} {α : Fin 2 → ℂ} (ht' : π.HasSatakeParameterAt v t')
      (hα : t'.val.IsEigenvalueEnumeration α) :=
    (Finset.prod_range fun j ↦ X - C (α 0 ^ (k - j) * α 1 ^ j)).symm.trans <|
      prod_X_sub_C_pow_mul_pow_eq_prod_inducedHeckePolynomial_mul_ite hσ hθ' (hα' ht' hα) k
  simp only [isEigenvalueEnumeration_iff_charpoly_eq_prod (A := (_ : GL (Fin (k + 1)) ℂ).val)]
  constructor
  · rintro ⟨t', α, ht', hα, hP⟩ hne
    obtain ⟨s, hs, hsα⟩ := hP hne
    exact ⟨s, hs, hsα.trans (h ht' hα)⟩
  · intro hP
    obtain ⟨α, hα⟩ := exists_isEigenvalueEnumeration t.val
    refine ⟨t, α, ht, hα, fun hne ↦ ?_⟩
    obtain ⟨s, hs, hsθ⟩ := hP hne
    exact ⟨s, hs, hsθ.trans (h ht hα).symm⟩

/-- **The weak symmetric square lifts of a dihedral representation.** Let `E/K` be a quadratic
extension and `θ` a Hecke character of `E`, and suppose that, at almost all places, `π` has a Satake
parameter with the Hecke polynomial of `θ` as characteristic polynomial. Then the representation `P`
of `GL₃(𝔸ᶠ)` is a weak symmetric square lift of `π` exactly if, at almost all places `v` with
Frobenius elements, it has a Satake parameter whose characteristic polynomial is the product of the
Hecke polynomial of `θ ^ 2` and of `X - θ(ϖ_v)`: these are the parameters of the isobaric sum of the
automorphic induction of `θ ^ 2` and of the restriction of `θ` to the ideles of `K`. -/
theorem isWeakLift_symmetricPowerFinTwo_two_iff_of_inducedHeckePolynomial {θ : HeckeCharacter E}
    (hπ : ∀ᶠ v in cofinite, ∃ t, π.HasSatakeParameterAt v t ∧
      t.val.charpoly = inducedHeckePolynomial K (θ : IdeleClassGroup (𝓞 E) E →* ℂˣ) v)
    {P : Representation ℂ (GL (Fin 3) (FiniteAdeleRing (𝓞 K) K)) V'} :
    (symmetricPowerFinTwo ℂ W 2).IsWeakLift Φ π P ↔ ∀ᶠ v in cofinite, (Φ v).Nonempty →
      ∃ s, P.HasSatakeParameterAt v s ∧ s.val.charpoly =
        inducedHeckePolynomial K ((θ : IdeleClassGroup (𝓞 E) E →* ℂˣ) ^ 2) v *
        (X - C (θ (ideleClassExtension K E (primeIdeleClass K v)) : ℂ)) := by
  obtain ⟨σ, hσ⟩ := Algebra.IsQuadraticExtension.exists_algEquiv_ne_one K E
  have h₀ : (θ : IdeleClassGroup (𝓞 E) E →* ℂˣ) ^ 2 *
      (DomMulAct.mk σ • (θ : IdeleClassGroup (𝓞 E) E →* ℂˣ)) ^ 0 = θ ^ 2 :=
    MonoidHom.ext fun _ ↦ by simp
  simpa [h₀] using
    isWeakLift_symmetricPowerFinTwo_iff_of_inducedHeckePolynomial hσ hπ (Φ := Φ) (k := 2) (P := P)

end TauCeti.Langlands.LHom
