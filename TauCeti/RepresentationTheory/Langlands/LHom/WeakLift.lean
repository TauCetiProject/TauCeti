/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Frobenius.Basic
public import TauCeti.RepresentationTheory.Langlands.LHom.GeneralLinear
public import TauCeti.RepresentationTheory.Langlands.SatakeParameter
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ResidueField.Basic
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.GeneralLinearGroup
import TauCeti.RingTheory.DiscreteValuationRing.FractionRing

/-!
# Weak lifts along L-homomorphisms between general linear groups

Let `F` be the fraction field of a Dedekind domain `O` with finite residue fields, for example a
number field with its ring of integers, and let `𝔸ᶠ` be its ring of finite adeles. Let `φ` be an
L-homomorphism from the L-group of `GL_n` to the L-group of `GL_m` over `ℂ`, with matrix part
`(t, w) ↦ φ(t, w)` (`TauCeti.Langlands.LHom.generalLinearHom`). A representation `P` of `GL_m(𝔸ᶠ)`
is a *weak lift* of a representation `π` of `GL_n(𝔸ᶠ)` along `φ` if, at almost all places `v`,

* the component of `π` at `v` has a Satake parameter `t_v`, and
* the component of `P` at `v` has the Satake parameter `φ(t_v, w)` for every Frobenius element `w`
  at `v`.

The functoriality conjecture predicts that every automorphic representation has an automorphic weak
lift along every admissible L-homomorphism. Here `π` and `P` are arbitrary representations, and
nothing is claimed about the existence of `P`.

The set `Φ v` of Frobenius elements at `v` is a parameter. For the Galois form of the L-group, `W`
is the absolute Galois group of a number field and `Φ v` is the set `GaloisRep.frobeniusSet {v}` of
arithmetic Frobenius elements at the primes above `v`. For the Weil form, `Φ v` consists of the
images of the arithmetic Frobenius elements of the local Weil group at `v`. The homomorphism `φ` is
not assumed to be unramified at `v`: the condition at `v` forces the class of `φ(t_v, w)` not to
depend on `w`. Only the conjugacy classes of the elements of `Φ v` matter
(`TauCeti.Langlands.LHom.IsWeakLift.of_isConj`).

## Main definitions

* `Representation.HasSatakeParameterAt`: Satake parameters at a place of a representation of
  `GL_n(𝔸ᶠ)`.
* `TauCeti.Langlands.LHom.IsWeakLift`: weak lifts.

## Main results

* `TauCeti.Langlands.LHom.isWeakLift_id_iff`: `π` is a weak lift of itself along the identity.
* `TauCeti.Langlands.LHom.IsWeakLift.comp`: weak lifts compose.
* `TauCeti.Langlands.LHom.isWeakLift_smul_iff`, `TauCeti.Langlands.LHom.isWeakLift_congr`: weak
  lifts depend only on the class of `φ` up to conjugation, and on `π` and `P` up to isomorphism.
* `TauCeti.Langlands.LHom.IsWeakLift.eventually_isConj`: two weak lifts have the same Satake
  parameters at almost all places.
* `TauCeti.Langlands.LHom.isWeakLift_ofGeneralLinearHom_fin_zero_iff`: weak lifts from the trivial
  group along `r : W → GL_m(ℂ)` are the representations whose Satake parameter at almost all `v` is
  the class of `r(Fr_v)`.
* `TauCeti.Langlands.LHom.isWeakLift_determinantZPow_iff`: if `π` has central character `ω` and
  Satake parameters at almost all places, then `ω ^ k` is a weak lift of `π` along `det ^ k`.
* `TauCeti.Langlands.LHom.isWeakLift_determinantZPow_ofLinearCharacter_iff`: along the power map
  `x ↦ x ^ k` of `GL₁`, a character `χ` lifts to `χ ^ k` if it is unramified at almost all places.

## References

* A. Borel, *Automorphic L-functions*, §15.1.
* R. P. Langlands, *Problems in the theory of automorphic forms*.
* J. Arthur, *The principle of functoriality*, §4.
-/

public section

open CategoryTheory Filter IsDedekindDomain Matrix NumberField SemidirectProduct WithConv
open TauCeti.GeneralLinear (coordinateHopfAlgebra)

variable {O F : Type*} [CommRing O] [IsDedekindDomain O] [Ring.HasFiniteQuotients O] [Field F]
  [Algebra O F] [IsFractionRing O F]
  {V V' V'' : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
  [AddCommGroup V''] [Module ℂ V''] {l m n : ℕ}

/-- **Satake parameters at a place.** The element `t` of `GL_n(ℂ)` is a Satake parameter at `v` of
the representation `π` of `GL_n(𝔸ᶠ)` if it is a Satake parameter of the restriction of `π` to
`GL_n(F_v)`. -/
abbrev Representation.HasSatakeParameterAt
    (π : Representation ℂ (GL (Fin n) (FiniteAdeleRing O F)) V) (v : HeightOneSpectrum O)
    (t : GL (Fin n) ℂ) : Prop :=
  Representation.HasSatakeParameter (v.adicCompletionIntegers F)
    (π.comp (FiniteAdeleRing.ofAdicCompletionGL F v)) t

/-- **Satake parameters of a character at a place.** A character `χ` of the finite ideles, as a
representation of `GL₁(𝔸ᶠ)`, has the Satake parameter `t` at `v` exactly if it is trivial on the
units at `v` and `t = χ(ϖ)`, for any uniformizer `ϖ` at `v`. -/
theorem Representation.hasSatakeParameterAt_ofLinearCharacter_det_iff
    {χ : (FiniteAdeleRing O F)ˣ →* ℂˣ} {v : HeightOneSpectrum O} {t : GL (Fin 1) ℂ}
    {ϖ : v.adicCompletionIntegers F} {π : (v.adicCompletion F)ˣ} (hϖ : Irreducible ϖ)
    (hπ : algebraMap (v.adicCompletionIntegers F) (v.adicCompletion F) ϖ = π) :
    (ofLinearCharacter (χ.comp (GeneralLinearGroup.det (n := Fin 1)))).HasSatakeParameterAt v t ↔
      (∀ u : (v.adicCompletionIntegers F)ˣ, χ (FiniteAdeleRing.unitsOfAdicCompletion F v
        (Units.map (algebraMap (v.adicCompletionIntegers F) (v.adicCompletion F) :
          v.adicCompletionIntegers F →* v.adicCompletion F) u)) = 1) ∧
        GeneralLinearGroup.det t = χ (FiniteAdeleRing.unitsOfAdicCompletion F v π) := by
  have h : (χ.comp (GeneralLinearGroup.det (n := Fin 1))).comp
      (FiniteAdeleRing.ofAdicCompletionGL F v) =
        (χ.comp (FiniteAdeleRing.unitsOfAdicCompletion F v)).comp GeneralLinearGroup.det := by
    ext; simp
  rw [HasSatakeParameterAt, ofLinearCharacter_comp, h,
    hasSatakeParameter_ofLinearCharacter_det_iff hϖ hπ]
  simp only [MonoidHom.comp_apply]

namespace TauCeti.Langlands.LHom

variable {W : Type*} [Group W] [TopologicalSpace W]

/-- **Weak lifts along an L-homomorphism.** The representation `P` of `GL_m(𝔸ᶠ)` is a weak lift of
the representation `π` of `GL_n(𝔸ᶠ)` along `φ`, for the sets `Φ v` of Frobenius elements, if at
almost all places `v` there is a Satake parameter `t` of `π` such that `φ(t, w)` is a Satake
parameter of `P` for all `w ∈ Φ v`. -/
def IsWeakLift
    (φ : LHom (1 : W →* Aut (coordinateHopfAlgebra ℂ n)) (1 : W →* Aut (coordinateHopfAlgebra ℂ m)))
    (Φ : HeightOneSpectrum O → Set W)
    (π : Representation ℂ (GL (Fin n) (FiniteAdeleRing O F)) V)
    (P : Representation ℂ (GL (Fin m) (FiniteAdeleRing O F)) V') : Prop :=
  ∀ᶠ v in cofinite, ∃ t, π.HasSatakeParameterAt v t ∧
    ∀ w ∈ Φ v, P.HasSatakeParameterAt v (φ.generalLinearHom (t, w))

variable
  {φ : LHom (1 : W →* Aut (coordinateHopfAlgebra ℂ n)) (1 : W →* Aut (coordinateHopfAlgebra ℂ m))}
  {ψ : LHom (1 : W →* Aut (coordinateHopfAlgebra ℂ m)) (1 : W →* Aut (coordinateHopfAlgebra ℂ l))}
  {Φ Φ' : HeightOneSpectrum O → Set W}
  {π : Representation ℂ (GL (Fin n) (FiniteAdeleRing O F)) V}
  {P : Representation ℂ (GL (Fin m) (FiniteAdeleRing O F)) V'}

/-- The definition of a weak lift. -/
theorem isWeakLift_iff :
    φ.IsWeakLift Φ π P ↔ ∀ᶠ v in cofinite, ∃ t, π.HasSatakeParameterAt v t ∧
      ∀ w ∈ Φ v, P.HasSatakeParameterAt v (φ.generalLinearHom (t, w)) :=
  .rfl

/-- **The choice of the Satake parameters of `π` does not matter**: `P` is a weak lift of `π`
exactly if `π` has Satake parameters at almost all places and, at almost all places, every Satake
parameter `t` of `π` gives the Satake parameters `φ(t, w)` of `P`. -/
theorem isWeakLift_iff_forall :
    φ.IsWeakLift Φ π P ↔ (∀ᶠ v in cofinite, ∃ t, π.HasSatakeParameterAt v t) ∧
      ∀ᶠ v in cofinite, ∀ t, π.HasSatakeParameterAt v t →
        ∀ w ∈ Φ v, P.HasSatakeParameterAt v (φ.generalLinearHom (t, w)) := by
  rw [isWeakLift_iff, ← eventually_and]
  refine eventually_congr (.of_forall fun v ↦ ⟨fun ⟨t, ht, h⟩ ↦ ⟨⟨t, ht⟩, fun t' ht' w hw ↦ ?_⟩,
    fun ⟨⟨t, ht⟩, h⟩ ↦ ⟨t, ht, h t ht⟩⟩)
  obtain ⟨g, hg⟩ := isConj_iff.1 (ht.isConj ht')
  exact (h w hw).congr_isConj <| isConj_iff.2 ⟨φ.generalLinearHom (g, 1), by
    rw [← map_inv, ← map_mul, ← map_mul, ← hg]; simp⟩

/-- **Weak lifts depend only on the conjugacy classes of the Frobenius elements**: if at almost all
places every element of `Φ' v` is conjugate to an element of `Φ v`, then a weak lift for `Φ` is a
weak lift for `Φ'`. -/
theorem IsWeakLift.of_isConj (h : φ.IsWeakLift Φ π P)
    (hΦ : ∀ᶠ v in cofinite, ∀ w' ∈ Φ' v, ∃ w ∈ Φ v, IsConj w w') : φ.IsWeakLift Φ' π P := by
  filter_upwards [h, hΦ] with v ⟨t, ht, h⟩ hΦ
  refine ⟨t, ht, fun w' hw' ↦ ?_⟩
  obtain ⟨w, hw, hww⟩ := hΦ w' hw'
  obtain ⟨u, rfl⟩ := isConj_iff.1 hww
  exact (h w hw).congr_isConj <| isConj_iff.2 ⟨φ.generalLinearHom (1, u), by
    rw [← map_inv, ← map_mul, ← map_mul]; simp⟩

/-- A weak lift has Satake parameters at almost all places, if there are Frobenius elements. -/
theorem IsWeakLift.eventually_exists_hasSatakeParameterAt (h : φ.IsWeakLift Φ π P)
    (hΦ : ∀ᶠ v in cofinite, (Φ v).Nonempty) :
    ∀ᶠ v in cofinite, ∃ s, P.HasSatakeParameterAt v s := by
  filter_upwards [h, hΦ] with v ⟨t, _, h⟩ ⟨w, hw⟩
  exact ⟨_, h w hw⟩

/-- **Weak lifts are unique at almost all places**: the Satake parameters of two weak lifts of `π`
along `φ` are conjugate at almost all places. -/
theorem IsWeakLift.eventually_isConj {P' : Representation ℂ (GL (Fin m) (FiniteAdeleRing O F)) V''}
    (h : φ.IsWeakLift Φ π P) (h' : φ.IsWeakLift Φ π P')
    (hΦ : ∀ᶠ v in cofinite, (Φ v).Nonempty) :
    ∀ᶠ v in cofinite, ∀ s s', P.HasSatakeParameterAt v s → P'.HasSatakeParameterAt v s' →
      IsConj s s' := by
  filter_upwards [h, (isWeakLift_iff_forall.1 h').2, hΦ] with v ⟨t, ht, h⟩ h' ⟨w, hw⟩ s s' hs hs'
  exact (hs.isConj (h w hw)).trans ((h' t ht w hw).isConj hs')

/-- **Weak lifts are invariant under isomorphism** of the two representations. -/
theorem isWeakLift_congr {U U' : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup U']
    [Module ℂ U']
    {π' : Representation ℂ (GL (Fin n) (FiniteAdeleRing O F)) U}
    {P' : Representation ℂ (GL (Fin m) (FiniteAdeleRing O F)) U'}
    (e : π.Equiv π') (e' : P.Equiv P') : φ.IsWeakLift Φ π P ↔ φ.IsWeakLift Φ π' P' := by
  simp only [isWeakLift_iff, Representation.HasSatakeParameterAt,
    (e.res (FiniteAdeleRing.ofAdicCompletionGL F _)).hasSatakeParameter_iff,
    (e'.res (FiniteAdeleRing.ofAdicCompletionGL F _)).hasSatakeParameter_iff]

/-- **Weak lifts depend only on the class of the L-homomorphism** up to conjugation by a point of
`GL_m`. -/
@[simp]
theorem isWeakLift_smul_iff
    [SeparatelyContinuousMul (LGroup (1 : W →* Aut (coordinateHopfAlgebra ℂ m)) ℂ)]
    (g : WithConv (coordinateHopfAlgebra ℂ m →ₐ[ℂ] ℂ)) :
    (g • φ).IsWeakLift Φ π P ↔ φ.IsWeakLift Φ π P := by
  have hg (x) : IsConj (φ.generalLinearHom x) ((g • φ).generalLinearHom x) :=
    isConj_iff.2 ⟨_, (φ.generalLinearHom_smul g x).symm⟩
  exact eventually_congr <| .of_forall fun v ↦ exists_congr fun t ↦ and_congr_right fun _ ↦
    forall₂_congr fun w _ ↦ ⟨fun h ↦ h.congr_isConj (hg _).symm, fun h ↦ h.congr_isConj (hg _)⟩

/-- **The identity**: `π` is a weak lift of itself exactly if it has Satake parameters at almost all
places. -/
theorem isWeakLift_id_iff :
    (LHom.id (1 : W →* Aut (coordinateHopfAlgebra ℂ n))).IsWeakLift Φ π π ↔
      ∀ᶠ v in cofinite, ∃ t, π.HasSatakeParameterAt v t := by
  simp only [isWeakLift_iff, generalLinearHom_id]
  exact eventually_congr <| .of_forall fun v ↦ exists_congr fun t ↦
    and_iff_left_of_imp fun h _ _ ↦ h

/-- **Weak lifts compose**: if `P` is a weak lift of `π` along `φ` and `Q` is a weak lift of `P`
along `ψ`, then `Q` is a weak lift of `π` along `ψ ∘ φ`. -/
theorem IsWeakLift.comp {Q : Representation ℂ (GL (Fin l) (FiniteAdeleRing O F)) V''}
    (hψ : ψ.IsWeakLift Φ P Q) (hφ : φ.IsWeakLift Φ π P) : (ψ.comp φ).IsWeakLift Φ π Q := by
  filter_upwards [(isWeakLift_iff_forall.1 hψ).2, hφ] with v hψ ⟨t, ht, hP⟩
  exact ⟨t, ht, fun w hw ↦ by simpa using hψ _ (hP w hw) w hw⟩

/-! ### Homomorphisms from `W` -/

/-- **Weak lifts along a homomorphism `r : W → GL_m(ℂ)`** do not depend on `π`, except that `π` must
have Satake parameters at almost all places. -/
theorem isWeakLift_ofGeneralLinearHom_iff {r : W →ₜ* GL (Fin m) ℂ} :
    (ofGeneralLinearHom n r).IsWeakLift Φ π P ↔
      (∀ᶠ v in cofinite, ∃ t, π.HasSatakeParameterAt v t) ∧
        ∀ᶠ v in cofinite, ∀ w ∈ Φ v, P.HasSatakeParameterAt v (r w) := by
  simp only [isWeakLift_iff, generalLinearHom_ofGeneralLinearHom, exists_and_right, eventually_and]

/-- **Weak lifts from the trivial group are given by Artin matching**: `P` is a weak lift of a
nonzero representation of the trivial group `GL₀(𝔸ᶠ)` along `r : W → GL_m(ℂ)` exactly if, at almost
all places `v`, the Satake parameter of `P` is the class of `r(w)` for the Frobenius elements `w`
at `v`. -/
theorem isWeakLift_ofGeneralLinearHom_fin_zero_iff [Nontrivial V] {r : W →ₜ* GL (Fin m) ℂ}
    {π : Representation ℂ (GL (Fin 0) (FiniteAdeleRing O F)) V} :
    (ofGeneralLinearHom 0 r).IsWeakLift Φ π P ↔
      ∀ᶠ v in cofinite, ∀ w ∈ Φ v, P.HasSatakeParameterAt v (r w) := by
  rw [isWeakLift_ofGeneralLinearHom_iff, and_iff_right]
  exact .of_forall fun v ↦ ⟨1, Representation.hasSatakeParameter_fin_zero_iff.2 ‹_›⟩

/-! ### Powers of the determinant -/

/-- **The determinant lifts `π` to its central character.** If the scalar matrices act on `π`
through the character `ω` of the finite ideles, then `ω ^ k`, as a representation of `GL₁(𝔸ᶠ)`, is a
weak lift of `π` along `det ^ k` exactly if `π` has Satake parameters at almost all places. -/
theorem isWeakLift_determinantZPow_iff {ω : (FiniteAdeleRing O F)ˣ →* ℂˣ}
    (hω : ∀ z x, π (GeneralLinearGroup.scalar (Fin n) z) x = (ω z : ℂ) • x) (k : ℤ) :
    (determinantZPow ℂ W n k).IsWeakLift Φ π
        (Representation.ofLinearCharacter
          ((ω ^ k).comp (GeneralLinearGroup.det (n := Fin 1)))) ↔
      ∀ᶠ v in cofinite, ∃ t, π.HasSatakeParameterAt v t := by
  refine ⟨fun h ↦ (isWeakLift_iff_forall.1 h).1, fun h ↦ ?_⟩
  filter_upwards [h] with v ⟨t, ht⟩
  refine ⟨t, ht, fun w _ ↦ ?_⟩
  obtain ⟨ϖ, π', hϖ, hπ'⟩ :=
    IsDiscreteValuationRing.exists_irreducible_algebraMap_eq_unit (v.adicCompletionIntegers F)
      (v.adicCompletion F)
  obtain ⟨hu, hdet⟩ := ht.eq_one_and_det_eq
    (ω := ω.comp (FiniteAdeleRing.unitsOfAdicCompletion F v))
    (fun z x ↦ by simp [FiniteAdeleRing.ofAdicCompletionGL_scalar, hω]) hϖ hπ'
  refine (Representation.hasSatakeParameterAt_ofLinearCharacter_det_iff hϖ hπ').2
    ⟨fun u ↦ ?_, by simp [hdet]⟩
  simpa using congrArg (· ^ k) (hu u)

/-- **Power maps on `GL₁`**: along `x ↦ x ^ k`, a character `χ` of the finite ideles lifts to
`χ ^ k` exactly if it is unramified at almost all places. -/
theorem isWeakLift_determinantZPow_ofLinearCharacter_iff {χ : (FiniteAdeleRing O F)ˣ →* ℂˣ}
    (k : ℤ) :
    (determinantZPow ℂ W 1 k).IsWeakLift Φ
        (Representation.ofLinearCharacter (χ.comp (GeneralLinearGroup.det (n := Fin 1))))
        (Representation.ofLinearCharacter
          ((χ ^ k).comp (GeneralLinearGroup.det (n := Fin 1)))) ↔
      ∀ᶠ v in cofinite, ∀ u : (v.adicCompletionIntegers F)ˣ,
        χ (FiniteAdeleRing.unitsOfAdicCompletion F v
          (Units.map (algebraMap (v.adicCompletionIntegers F) (v.adicCompletion F) :
            v.adicCompletionIntegers F →* v.adicCompletion F) u)) = 1 := by
  rw [isWeakLift_determinantZPow_iff
    fun z x ↦ by simp [Representation.ofLinearCharacter_apply]]
  refine eventually_congr <| .of_forall fun v ↦ ?_
  obtain ⟨ϖ, π, hϖ, hπ⟩ :=
    IsDiscreteValuationRing.exists_irreducible_algebraMap_eq_unit (v.adicCompletionIntegers F)
      (v.adicCompletion F)
  simp only [Representation.hasSatakeParameterAt_ofLinearCharacter_det_iff hϖ hπ,
    exists_and_left, and_iff_left_iff_imp]
  exact fun _ ↦ ⟨GeneralLinearGroup.scalar (Fin 1)
    (χ (FiniteAdeleRing.unitsOfAdicCompletion F v π)), by simp⟩

/-! ### The Galois form -/

/-- **Weak lifts for the Galois form of the L-group are unique at almost all places.** Over a number
field there are arithmetic Frobenius elements at every place. -/
theorem IsWeakLift.eventually_isConj_of_frobeniusSet {F : Type*} [Field F] [NumberField F]
    {φ : LHom (1 : Field.absoluteGaloisGroup F →* Aut (coordinateHopfAlgebra ℂ n))
      (1 : Field.absoluteGaloisGroup F →* Aut (coordinateHopfAlgebra ℂ m))}
    {π : Representation ℂ (GL (Fin n) (FiniteAdeleRing (𝓞 F) F)) V}
    {P : Representation ℂ (GL (Fin m) (FiniteAdeleRing (𝓞 F) F)) V'}
    {P' : Representation ℂ (GL (Fin m) (FiniteAdeleRing (𝓞 F) F)) V''}
    (h : φ.IsWeakLift (fun v ↦ GaloisRep.frobeniusSet {v}) π P)
    (h' : φ.IsWeakLift (fun v ↦ GaloisRep.frobeniusSet {v}) π P') :
    ∀ᶠ v in cofinite, ∀ s s', P.HasSatakeParameterAt v s → P'.HasSatakeParameterAt v s' →
      IsConj s s' :=
  h.eventually_isConj h' (.of_forall fun v ↦ GaloisRep.exists_mem_frobeniusSet_singleton v)

end TauCeti.Langlands.LHom
