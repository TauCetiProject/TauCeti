/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.WeilGroup.Induction.Frobenius
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Basic
public import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Framed
public import TauCeti.RepresentationTheory.Langlands.LHom.WeakLift.Basic
import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Induced.LinearCharacter

/-!
# Weak lifts along induced representations of the Weil group

Let `K ⊆ E ⊆ L` be number fields with `L/K` Galois, and let `θ` be a Hecke character of `E`. The
representation `Ind θ` of the relative Weil group `W_{L/K}` that is induced from `θ` defines, in a
basis, a homomorphism `W_{L/K} → GL_m(ℂ)` with `m = [E : K]`, and so an L-homomorphism from `GL_n`
to `GL_m`. We determine its weak lifts, with Frobenius elements given at almost all places. Let `π`
be a representation of `GL_n(𝔸ᶠ)` that has Satake parameters at almost all places. Then a
representation `P` of `GL_m(𝔸ᶠ)` is a weak lift of `π` along `Ind θ` exactly if at almost all places
`v` of `K` it has a Satake parameter with the characteristic polynomial

`∏_{u ∣ v} (X ^ f(u ∣ v) - θ(ϖ_u))`,

where `u` runs over the places of `E` above `v`, `f(u ∣ v)` is the residue degree and `ϖ_u` is a
uniformizer at `u`. This is the condition by which the automorphic induction of `θ` to `GL_m` is
characterized. We do not prove that an automorphic representation with this property exists.

## Main results

* `TauCeti.Langlands.LHom.isAdmissible_ofContinuousMonoidHom_frame_relativeGlobalWeilInd`: the
  L-homomorphism of `Ind θ` is admissible.
* `TauCeti.Langlands.LHom.isWeakLift_frame_relativeGlobalWeilInd_iff`: the weak lifts along `Ind θ`.

## References

* A. Borel, *Automorphic L-functions*, §15.1.
* J. Arthur, L. Clozel, *Simple algebras, base change, and the advanced theory of the trace
  formula*, Annals of Mathematics Studies 120, Chapter 3, §6.
-/

public section

open Filter IsDedekindDomain Matrix NumberField Polynomial TauCeti.ClassFieldTheory
  TauCeti.GlobalNumberFields

namespace TauCeti.Langlands.LHom

variable {K E L : Type} [Field K] [Field E] [Field L] [NumberField K] [NumberField E]
  [NumberField L] [Algebra K E] [Algebra K L] [Algebra E L] [IsScalarTower K E L] [IsGalois K L]
  [IsGalois E L] {θ : HeckeCharacter E}

variable {m n : ℕ} (b : Module.Basis (Fin m) ℂ (relativeGlobalWeilIndV K L θ))

/-- **The L-homomorphism of an induced representation is admissible**: the elements of `W_{L/K}` act
on the representation induced from a Hecke character of `E` by semisimple operators. -/
theorem isAdmissible_ofContinuousMonoidHom_frame_relativeGlobalWeilInd :
    (ofContinuousMonoidHom n (ContinuousRep.frame (M := relativeGlobalWeilIndV K L θ) b
      (relativeGlobalWeilInd K L θ))).IsAdmissible := by
  refine isAdmissible_ofContinuousMonoidHom_iff.2 fun w ↦
    (ContinuousRep.isSemisimple_mulVecLin_frame_apply_iff _ _ w).2 ?_
  exact ContinuousRep.isSemisimple_ind_ofCharacter_apply
    (Nat.cast_ne_zero.2 Subgroup.index_ne_zero_of_finite) _ w

variable {V V' : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
  {Φ : HeightOneSpectrum (𝓞 K) → Set (RelativeGlobalWeilGroup K L)}
  {π : Representation ℂ (GL (Fin n) (FiniteAdeleRing (𝓞 K) K)) V}
  {P : Representation ℂ (GL (Fin m) (FiniteAdeleRing (𝓞 K) K)) V'}

/-- **Weak lifts along an induced representation.** Let `θ` be a Hecke character of `E`, and let the
sets `Φ v` consist of Frobenius elements at `v` in `W_{L/K}` and be nonempty, for almost all places
`v` of `K`. Then `P` is a weak lift of `π` along the representation of `W_{L/K}` induced from `θ`
exactly if `π` has Satake parameters at almost all places and, at almost all places `v`, `P` has a
Satake parameter with characteristic polynomial `∏_{u ∣ v} (X ^ f(u ∣ v) - θ(ϖ_u))`. In particular
the condition on `P` does not depend on `L`. -/
theorem isWeakLift_frame_relativeGlobalWeilInd_iff
    (hΦ : ∀ᶠ v in cofinite, Φ v ⊆ relativeGlobalWeilFrobeniusSet K L v)
    (hne : ∀ᶠ v in cofinite, (Φ v).Nonempty) :
    (ofContinuousMonoidHom n (ContinuousRep.frame (M := relativeGlobalWeilIndV K L θ) b
        (relativeGlobalWeilInd K L θ))).IsWeakLift Φ π P ↔
      (∀ᶠ v in cofinite, ∃ t, π.HasSatakeParameterAt v t) ∧ ∀ᶠ v in cofinite,
        ∃ s, P.HasSatakeParameterAt v s ∧ s.val.charpoly =
          ∏ᶠ u : {u : HeightOneSpectrum (𝓞 E) // u.asIdeal.LiesOver v.asIdeal},
            (X ^ u.val.asIdeal.inertiaDeg (𝓞 K) - C (θ (primeIdeleClass E u.val) : ℂ)) := by
  rw [isWeakLift_iff_charpoly_eq
    (isAdmissible_ofContinuousMonoidHom_frame_relativeGlobalWeilInd b), ← eventually_and]
  refine eventually_congr ?_
  filter_upwards [hΦ, hne, eventually_charpoly_relativeGlobalWeilInd (K := K) (L := L) θ]
    with v hΦ ⟨w, hw⟩ hθ
  have h (t : GL (Fin n) ℂ) {w} (hw : w ∈ Φ v) :
      ((ofContinuousMonoidHom n (ContinuousRep.frame (M := relativeGlobalWeilIndV K L θ) b
        (relativeGlobalWeilInd K L θ))).generalLinearHom (t, w)).val.charpoly =
          ∏ᶠ u : {u : HeightOneSpectrum (𝓞 E) // u.asIdeal.LiesOver v.asIdeal},
            (X ^ u.val.asIdeal.inertiaDeg (𝓞 K) - C (θ (primeIdeleClass E u.val) : ℂ)) := by
    rw [generalLinearHom_ofContinuousMonoidHom_apply]
    exact (ContinuousRep.charpoly_frame_apply _ _ w).trans (hθ w (hΦ hw))
  constructor
  · rintro ⟨t, ht, hP⟩
    obtain ⟨s, hs, hst⟩ := hP w hw
    exact ⟨⟨t, ht⟩, s, hs, hst.trans (h t hw)⟩
  · rintro ⟨⟨t, ht⟩, s, hs, hst⟩
    exact ⟨t, ht, fun w hw ↦ ⟨s, hs, hst.trans (h t hw).symm⟩⟩

end TauCeti.Langlands.LHom
