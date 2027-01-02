/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Langlands.LHom.ExteriorPower.Basic
public import TauCeti.RepresentationTheory.Langlands.LHom.WeakLift.Basic

/-!
# Weak exterior power lifts

Let `F` be the fraction field of a Dedekind domain with finite residue fields, for example a number
field. A representation `P` of `GL_m(𝔸ᶠ)`, with `m = n.choose k`, is a *weak exterior power lift* of
degree `k` of a representation `π` of `GL_n(𝔸ᶠ)` if it is a weak lift along the L-homomorphism `Λ^k`
(`TauCeti.Langlands.LHom.exteriorPower`). We express this through the eigenvalues of the Satake
parameters: at almost all places where there are Frobenius elements, those of `P` are the products
of `k` eigenvalues of `π` with distinct indices. For `n = 4` and `k = 2` the automorphic weak lifts
are those of the exterior square transfer from `GL₄` to `GL₆`. Their existence is a theorem of Kim,
which is not proved here.

## Main results

* `TauCeti.Langlands.LHom.isWeakLift_exteriorPower_iff`: weak exterior power lifts in terms of the
  eigenvalues of the Satake parameters.
* `TauCeti.Langlands.LHom.IsWeakLift.eventually_apply_eq_pow_of_exteriorPower`: if `π` has the
  central character `ω` and there are Frobenius elements at almost all places, then the central
  character of a weak exterior power lift of degree `k ≠ 0`, if it has one, is
  `ω ^ (n - 1).choose (k - 1)` on the uniformizers at almost all places.

## References

* A. Borel, *Automorphic L-functions*, §15.1.
* H. H. Kim, *Functoriality for the exterior square of GL₄ and the symmetric fourth of GL₂*,
  J. Amer. Math. Soc. 16 (2003), for the existence of the lift from `GL₄` to `GL₆`.
-/

public section

open Filter IsDedekindDomain Matrix

namespace TauCeti.Langlands.LHom

variable {W : Type*} [Group W] [TopologicalSpace W] {k m n : ℕ}
  {O F : Type*} [CommRing O] [IsDedekindDomain O] [Ring.HasFiniteQuotients O] [Field F]
  [Algebra O F] [IsFractionRing O F] {V V' : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup V'] [Module ℂ V'] {Φ : HeightOneSpectrum O → Set W}
  {π : Representation ℂ (GL (Fin n) (FiniteAdeleRing O F)) V}
  {P : Representation ℂ (GL (Fin m) (FiniteAdeleRing O F)) V'}

/-- **Weak exterior power lifts and eigenvalues.** The representation `P` of `GL_m(𝔸ᶠ)` is a weak
lift of the representation `π` of `GL_n(𝔸ᶠ)` along `Λ^k` exactly if, at almost all places `v`, `π`
has a Satake parameter with some eigenvalues `α i` and, if there are Frobenius elements at `v`, `P`
has a Satake parameter whose eigenvalues are the products of the `α i` over the `k`-element sets of
indices. -/
theorem isWeakLift_exteriorPower_iff (e : Set.powersetCard (Fin n) k ≃ Fin m) :
    (exteriorPower ℂ W e).IsWeakLift Φ π P ↔ ∀ᶠ v in cofinite, ∃ t α,
      π.HasSatakeParameterAt v t ∧ t.val.IsEigenvalueEnumeration α ∧ ((Φ v).Nonempty →
        ∃ s, P.HasSatakeParameterAt v s ∧ s.val.IsEigenvalueEnumeration
          fun j ↦ ∏ i ∈ (e.symm j : Finset (Fin n)), α i) :=
  isWeakLift_iff_isEigenvalueEnumeration (isAdmissible_exteriorPower e)
    fun h w ↦ isEigenvalueEnumeration_exteriorPower e h w

/-- **The central character of a weak exterior power lift.** Let scalar matrices act on `π` through
`ω` and on a weak exterior power lift `P` of degree `k ≠ 0` through `ω'`. If there are Frobenius
elements at almost all places, then at almost all places `ω' = ω ^ (n - 1).choose (k - 1)` on the
uniformizers. For the exterior square of `GL₄` the exponent is `3`. -/
theorem IsWeakLift.eventually_apply_eq_pow_of_exteriorPower
    {e : Set.powersetCard (Fin n) k ≃ Fin m} (h : (exteriorPower ℂ W e).IsWeakLift Φ π P)
    (hk : k ≠ 0) (hΦ : ∀ᶠ v in cofinite, (Φ v).Nonempty)
    {ω ω' : (FiniteAdeleRing O F)ˣ →* ℂˣ}
    (hω : ∀ z x, π (GeneralLinearGroup.scalar (Fin n) z) x = (ω z : ℂ) • x)
    (hω' : ∀ z x, P (GeneralLinearGroup.scalar (Fin m) z) x = (ω' z : ℂ) • x) :
    ∀ᶠ v in cofinite, ∀ (ϖ : v.adicCompletionIntegers F) (ϖ' : (v.adicCompletion F)ˣ),
      Irreducible ϖ →
        algebraMap (v.adicCompletionIntegers F) (v.adicCompletion F) ϖ = (ϖ' : v.adicCompletion F) →
        ω' (FiniteAdeleRing.unitsOfAdicCompletion F v ϖ') =
          ω (FiniteAdeleRing.unitsOfAdicCompletion F v ϖ') ^ (n - 1).choose (k - 1) := by
  simpa only [zpow_natCast] using h.eventually_apply_eq_zpow (N := ((n - 1).choose (k - 1) : ℕ))
    (fun x ↦ by rw [det_generalLinearHom_exteriorPower_apply e hk x, zpow_natCast]) hΦ hω hω'

end TauCeti.Langlands.LHom
