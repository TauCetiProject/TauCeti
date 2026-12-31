/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Langlands.DeterminantSatake
public import TauCeti.RepresentationTheory.Langlands.LHom.Twist
public import TauCeti.RepresentationTheory.Langlands.LHom.WeakLift.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unique
import TauCeti.RepresentationTheory.Langlands.SatakeParameter.Twist

/-!
# Weak lifts and twists

Let `φ` be an L-homomorphism from the L-group of `GL_n` to that of `GL_m`, and let `π` and `P` be
representations of `GL_n(𝔸ᶠ)` and `GL_m(𝔸ᶠ)`. This file describes how weak lifts along `φ` behave
when `π` or `P` is twisted by a character `μ` of the finite ideles, that is, replaced by
`π ⊗ (μ ∘ det)`.

* If `φ` has central weight `k`, so that `φ(z, 1) = z ^ k` for scalar matrices `z`, then twisting
  `π` by `μ` corresponds to twisting `P` by `μ ^ k`. In particular, for `k = 1` a twist of `P` by
  `μ` is a weak lift of `π` exactly if `P` is a weak lift of the twist of `π` by `μ⁻¹`. With
  `μ = |·|^s`, questions about the weak lifts of `π` of the form `P ⊗ |det|^s` become questions
  about the weak lifts `P` of the twists of `π`.
* If `μ` corresponds to a character `χ` of `W`, then twisting `P` or `π` by `μ` corresponds to
  composing `φ` with the L-homomorphism `(t, w) ↦ (χ(w) t, w)` on the corresponding side.

That `μ` is unramified at `v` is expressed by the existence of a Satake parameter at `v` of `μ`, as
a representation of `GL₁(𝔸ᶠ)`. That `μ` corresponds to `χ` means that this parameter is `χ(w)` for
the Frobenius elements `w` at `v`, for almost all `v`. This is the condition that `μ` is a weak lift
along `χ` (`TauCeti.Langlands.LHom.isWeakLift_ofContinuousMonoidHom_fin_zero_iff`).

## Main results

* `TauCeti.Langlands.LHom.HasCentralWeight.isWeakLift_charTwist_iff`: twisting both sides.
* `TauCeti.Langlands.LHom.HasCentralWeight.isWeakLift_charTwist_right_iff`: moving a twist from `P`
  to `π`.
* `TauCeti.Langlands.LHom.isWeakLift_scalarTwist_comp_iff`,
  `TauCeti.Langlands.LHom.isWeakLift_comp_scalarTwist_iff`: twisting `φ`.
* `TauCeti.Langlands.LHom.isWeakLift_scalarTwist_iff`: `π ⊗ (μ ∘ det)` is a weak lift of `π` along
  `(t, w) ↦ (χ(w) t, w)`.
* `TauCeti.Langlands.LHom.HasCentralWeight.isWeakLift_charTwist_heckeCharacter_iff`,
  `TauCeti.Langlands.LHom.HasCentralWeight.isWeakLift_detRepresentation_charTwist_iff`: twists by
  Hecke characters of a number field, which are unramified at almost all places.

## References

* A. Borel, *Automorphic L-functions*, Proc. Sympos. Pure Math. 33, Part 2 (1979), §§8.5 and 15.1.
-/

public section

open CategoryTheory Filter IsDedekindDomain Matrix NumberField Representation
open TauCeti.GeneralLinear (coordinateHopfAlgebra)

namespace TauCeti.Langlands.LHom

variable {O F : Type*} [CommRing O] [IsDedekindDomain O] [Ring.HasFiniteQuotients O] [Field F]
  [Algebra O F] [IsFractionRing O F]
  {V V' : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] {m n : ℕ}
  {W : Type*} [Group W] [TopologicalSpace W]
  {φ : LHom (1 : W →* Aut (coordinateHopfAlgebra ℂ n)) (1 : W →* Aut (coordinateHopfAlgebra ℂ m))}
  {Φ : HeightOneSpectrum O → Set W}
  {π : Representation ℂ (GL (Fin n) (FiniteAdeleRing O F)) V}
  {P : Representation ℂ (GL (Fin m) (FiniteAdeleRing O F)) V'}
  {μ : (FiniteAdeleRing O F)ˣ →* ℂˣ} {k : ℤ}

/-! ### Twists of the two representations -/

/-- **Weak lifts and twists.** If `φ` has central weight `k` and `μ` is unramified at almost all
places, then `P ⊗ (μ ^ k ∘ det)` is a weak lift of `π ⊗ (μ ∘ det)` along `φ` exactly if `P` is a
weak lift of `π`. -/
theorem HasCentralWeight.isWeakLift_charTwist_iff (hφ : φ.HasCentralWeight k)
    (hμ : ∀ᶠ v in cofinite, ∃ s, (ofLinearCharacter
      (μ.comp (GeneralLinearGroup.det (n := Fin 1)))).HasSatakeParameterAt v s) :
    φ.IsWeakLift Φ (charTwist (μ.comp GeneralLinearGroup.det) π)
        (charTwist ((μ ^ k).comp GeneralLinearGroup.det) P) ↔
      φ.IsWeakLift Φ π P := by
  rw [isWeakLift_iff, isWeakLift_iff]
  refine eventually_congr <| hμ.mono fun v ⟨s, hs⟩ ↦ .symm <|
    (Equiv.mulLeft (GeneralLinearGroup.scalar (Fin n) (GeneralLinearGroup.det s))).exists_congr
      fun t ↦ ?_
  have hP (w : W) := hasSatakeParameterAt_charTwist_iff (π := P) (t := φ.generalLinearHom (t, w))
    (hs.ofLinearCharacter_zpow k)
  simp only [Equiv.coe_mulLeft, hasSatakeParameterAt_charTwist_iff hs,
    hφ.generalLinearHom_scalar_mul, ← hP, map_zpow]

/-- **Moving a twist to the other side.** If `φ` has central weight `k` and `μ` is unramified at
almost all places, then `P ⊗ (μ ^ k ∘ det)` is a weak lift of `π` along `φ` exactly if `P` is a weak
lift of `π ⊗ (μ⁻¹ ∘ det)`. -/
theorem HasCentralWeight.isWeakLift_charTwist_right_iff (hφ : φ.HasCentralWeight k)
    (hμ : ∀ᶠ v in cofinite, ∃ s, (ofLinearCharacter
      (μ.comp (GeneralLinearGroup.det (n := Fin 1)))).HasSatakeParameterAt v s) :
    φ.IsWeakLift Φ π (charTwist ((μ ^ k).comp GeneralLinearGroup.det) P) ↔
      φ.IsWeakLift Φ (charTwist (μ⁻¹.comp GeneralLinearGroup.det) π) P := by
  rw [← hφ.isWeakLift_charTwist_iff (π := charTwist (μ⁻¹.comp GeneralLinearGroup.det) π) hμ,
    MonoidHom.inv_comp, charTwist_charTwist_inv]

/-! ### Twists of the L-homomorphism -/

section ScalarTwist

variable {χ : W →ₜ* ℂˣ}

/-- **Twisting the target.** If `μ` corresponds to the character `χ` of `W`, then `P ⊗ (μ ∘ det)` is
a weak lift of `π` along the twist `(t, w) ↦ χ(w) φ(t, w)` exactly if `P` is a weak lift of `π`
along `φ`. -/
theorem isWeakLift_scalarTwist_comp_iff
    (hχ : ∀ᶠ v in cofinite, ∀ w ∈ Φ v, (ofLinearCharacter (μ.comp GeneralLinearGroup.det))
      |>.HasSatakeParameterAt v (GeneralLinearGroup.scalar (Fin 1) (χ w))) :
    ((scalarTwist m χ).comp φ).IsWeakLift Φ π (charTwist (μ.comp GeneralLinearGroup.det) P) ↔
      φ.IsWeakLift Φ π P := by
  rw [isWeakLift_iff, isWeakLift_iff]
  refine eventually_congr <| hχ.mono fun v hv ↦ exists_congr fun t ↦ and_congr_right fun _ ↦
    forall₂_congr fun w hw ↦ ?_
  simpa using hasSatakeParameterAt_charTwist_iff (hv w hw)

/-- **The twist of `π` as a weak lift.** If `μ` corresponds to the character `χ` of `W`, then
`π ⊗ (μ ∘ det)` is a weak lift of `π` along `(t, w) ↦ (χ(w) t, w)` exactly if `π` has Satake
parameters at almost all places. -/
theorem isWeakLift_scalarTwist_iff
    (hχ : ∀ᶠ v in cofinite, ∀ w ∈ Φ v, (ofLinearCharacter (μ.comp GeneralLinearGroup.det))
      |>.HasSatakeParameterAt v (GeneralLinearGroup.scalar (Fin 1) (χ w))) :
    (scalarTwist n χ).IsWeakLift Φ π (charTwist (μ.comp GeneralLinearGroup.det) π) ↔
      ∀ᶠ v in cofinite, ∃ t, π.HasSatakeParameterAt v t := by
  simpa using isWeakLift_scalarTwist_comp_iff (φ := LHom.id _) (π := π) (P := π) hχ

/-- **Twisting the source.** If `μ` corresponds to the character `χ` of `W` and there are Frobenius
elements at almost all places, then `P` is a weak lift of `π` along `(t, w) ↦ φ(χ(w) t, w)` exactly
if it is a weak lift of `π ⊗ (μ ∘ det)` along `φ`. -/
theorem isWeakLift_comp_scalarTwist_iff
    (hχ : ∀ᶠ v in cofinite, ∀ w ∈ Φ v, (ofLinearCharacter (μ.comp GeneralLinearGroup.det))
      |>.HasSatakeParameterAt v (GeneralLinearGroup.scalar (Fin 1) (χ w)))
    (hΦ : ∀ᶠ v in cofinite, (Φ v).Nonempty) :
    (φ.comp (scalarTwist n χ)).IsWeakLift Φ π P ↔
      φ.IsWeakLift Φ (charTwist (μ.comp GeneralLinearGroup.det) π) P := by
  rw [isWeakLift_iff, isWeakLift_iff]
  refine eventually_congr <| (hχ.and hΦ).mono fun v ⟨hv, w₀, hw₀⟩ ↦
    (Equiv.mulLeft (GeneralLinearGroup.scalar (Fin n) (χ w₀))).exists_congr fun t ↦
      and_congr (by simpa using (hasSatakeParameterAt_charTwist_iff (hv w₀ hw₀)).symm) <|
        forall₂_congr fun w hw ↦ ?_
  -- `χ` is constant on `Φ v`, because its values are Satake parameters of one character.
  have h : χ w = χ w₀ := by
    simpa using isConj_iff_eq.1 <| GeneralLinearGroup.det.map_isConj <|
      (hv w hw).isConj (hv w₀ hw₀)
  simp [h]

end ScalarTwist

/-! ### Twists by Hecke characters -/

section HeckeCharacter

open TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K] {Φ : HeightOneSpectrum (𝓞 K) → Set W}
  {π : Representation ℂ (GL (Fin n) (FiniteAdeleRing (𝓞 K) K)) V}
  {P : Representation ℂ (GL (Fin m) (FiniteAdeleRing (𝓞 K) K)) V'}

/-- **Weak lifts and twists by Hecke characters.** If `φ` has central weight `k`, then for every
Hecke character `μ` of a number field, `P ⊗ (μ ^ k ∘ det)` is a weak lift of `π ⊗ (μ ∘ det)` along
`φ` exactly if `P` is a weak lift of `π`. -/
theorem HasCentralWeight.isWeakLift_charTwist_heckeCharacter_iff (hφ : φ.HasCentralWeight k)
    (μ : HeckeCharacter K) :
    φ.IsWeakLift Φ
        (charTwist ((μ.finitePart : (FiniteAdeleRing (𝓞 K) K)ˣ →* ℂˣ).comp
          GeneralLinearGroup.det) π)
        (charTwist (((μ ^ k).finitePart : (FiniteAdeleRing (𝓞 K) K)ˣ →* ℂˣ).comp
          GeneralLinearGroup.det) P) ↔
      φ.IsWeakLift Φ π P := by
  have hμ : ∀ᶠ v in cofinite, ∃ s, (μ.detRepresentation (Fin 1)).HasSatakeParameterAt v s :=
    μ.eventually_conductorExponent_eq_zero.mono fun v ↦
      (μ.exists_hasSatakeParameterAt_detRepresentation_iff v).2
  have hk : ((μ ^ k).finitePart : (FiniteAdeleRing (𝓞 K) K)ˣ →* ℂˣ) = μ.finitePart ^ k := by
    ext; simp
  simp only [HeckeCharacter.detRepresentation_def] at hμ
  rw [hk, hφ.isWeakLift_charTwist_iff hμ]

/-- **Lifts of one-dimensional representations up to twist.** Let `φ` have central weight `k`, and
let `χ` and `μ` be Hecke characters of a number field. Then `P ⊗ (μ ^ k ∘ det)` is a weak lift of
`χ ∘ det` along `φ` exactly if `P` is a weak lift of `(χ μ⁻¹) ∘ det`. So if `P` is a weak lift of no
`χ ∘ det`, then neither is any of its twists by `μ ^ k`. -/
theorem HasCentralWeight.isWeakLift_detRepresentation_charTwist_iff (hφ : φ.HasCentralWeight k)
    (χ μ : HeckeCharacter K) :
    φ.IsWeakLift Φ (χ.detRepresentation (Fin n))
        (charTwist (((μ ^ k).finitePart : (FiniteAdeleRing (𝓞 K) K)ˣ →* ℂˣ).comp
          GeneralLinearGroup.det) P) ↔
      φ.IsWeakLift Φ ((χ * μ⁻¹).detRepresentation (Fin n)) P := by
  rw [← hφ.isWeakLift_charTwist_heckeCharacter_iff (π := (χ * μ⁻¹).detRepresentation (Fin n)) μ,
    HeckeCharacter.charTwist_detRepresentation, inv_mul_cancel_right]

end HeckeCharacter

end TauCeti.Langlands.LHom
