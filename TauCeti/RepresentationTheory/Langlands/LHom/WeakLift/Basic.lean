/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Charpoly.Enumeration
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Frobenius.Basic
public import TauCeti.RepresentationTheory.Langlands.LHom.GeneralLinear
public import TauCeti.RepresentationTheory.Langlands.SatakeParameter.FiniteAdeleRing
import TauCeti.Algebra.Group.Conj.Prod
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unique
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
(`TauCeti.Langlands.LHom.IsWeakLift.of_isConj`). Where `Φ v` is empty there is no condition on `P`,
so the definition is meant for sets `Φ v` that are nonempty at almost all places, as they are in the
two forms above.

The arguments that do not use the source group are stated for `TauCeti.Langlands.IsWeakLiftOf`,
where a homomorphism `f : H × W → GL_m(ℂ)` and a set of source parameters in `H` at each place
replace `φ` and `π`. They apply to weak lifts by
`TauCeti.Langlands.LHom.isWeakLift_iff_isWeakLiftOf`, and also to families of representations, see
`TauCeti.Langlands.LHom.IsPiWeakLift`.

## Main definitions

* `TauCeti.Langlands.IsWeakLiftOf`: weak lifts for arbitrary source parameters.
* `TauCeti.Langlands.LHom.IsWeakLift`: weak lifts.

## Main results

* `TauCeti.Langlands.LHom.isWeakLift_iff_charpoly_eq`: along an admissible L-homomorphism, weak
  lifts are characterized by the characteristic polynomials of the Satake parameters.
* `TauCeti.Langlands.LHom.isWeakLift_iff_isEigenvalueEnumeration`: the same in terms of the
  eigenvalues, if `φ` acts on them by a formula.
* `TauCeti.Langlands.LHom.isWeakLift_id_iff`: `π` is a weak lift of itself along the
  identity exactly if it has Satake parameters at almost all places.
* `TauCeti.Langlands.LHom.IsWeakLift.comp`: weak lifts compose.
* `TauCeti.Langlands.LHom.isWeakLift_smul_iff`, `TauCeti.Langlands.LHom.isWeakLift_congr`: weak
  lifts depend only on the class of `φ` up to conjugation, and on `π` and `P` up to isomorphism.
* `TauCeti.Langlands.LHom.isWeakLift_comap_iff`: weak lifts along the pull-back of `φ` along
  `ι : W' → W`, for example from the Galois form to the Weil form.
* `TauCeti.Langlands.LHom.IsWeakLift.eventually_isConj`: if there are Frobenius elements at almost
  all places, then two weak lifts have the same Satake parameters up to conjugation at almost all
  places.
* `TauCeti.Langlands.LHom.IsWeakLift.eventually_isSemisimple`: a weak lift can exist only if the
  matrices `φ(t_v, w)` are semisimple at almost all places.
* `TauCeti.Langlands.LHom.IsWeakLift.eventually_apply_eq_zpow`: if `det φ(t, w) = det(t) ^ N`,
  `π` has the central character `ω` and there are Frobenius elements at almost all places, then the
  central character of a weak lift of `π`, if it has one, is `ω ^ N` on the uniformizers at almost
  all places.
* `TauCeti.Langlands.LHom.isWeakLift_ofContinuousMonoidHom_fin_zero_iff`: weak lifts of a
  nonzero representation of the trivial group along `r : W → GL_m(ℂ)` are the representations whose
  Satake parameter at almost all `v` is the class of `r(Fr_v)`.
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

namespace TauCeti.Langlands

/-! ### Arbitrary source parameters -/

section IsWeakLiftOf

variable {H W : Type*}

/-- **Weak lifts for arbitrary source parameters.** Let `S v` be the set of source parameters at
`v` and `f` a map that sends a source parameter and a Frobenius element to a matrix. The
representation `P` of `GL_m(𝔸ᶠ)` is a weak lift if at almost all places `v` there is a source
parameter `t` such that `f (t, w)` is a Satake parameter of `P` for all `w ∈ Φ v`. -/
def IsWeakLiftOf (f : H × W → GL (Fin m) ℂ) (Φ : HeightOneSpectrum O → Set W)
    (S : HeightOneSpectrum O → H → Prop)
    (P : Representation ℂ (GL (Fin m) (FiniteAdeleRing O F)) V) : Prop :=
  ∀ᶠ v in cofinite, ∃ t, S v t ∧ ∀ w ∈ Φ v, P.HasSatakeParameterAt v (f (t, w))

variable {f f' : H × W → GL (Fin m) ℂ} {Φ Φ' : HeightOneSpectrum O → Set W}
  {S : HeightOneSpectrum O → H → Prop}
  {P : Representation ℂ (GL (Fin m) (FiniteAdeleRing O F)) V}
  {P' : Representation ℂ (GL (Fin m) (FiniteAdeleRing O F)) V'}

/-- The definition of a weak lift for arbitrary source parameters. -/
theorem isWeakLiftOf_iff : IsWeakLiftOf f Φ S P ↔
    ∀ᶠ v in cofinite, ∃ t, S v t ∧ ∀ w ∈ Φ v, P.HasSatakeParameterAt v (f (t, w)) :=
  .rfl

/-- If there are Frobenius elements at almost all places, then a weak lift has Satake parameters at
almost all places. -/
theorem IsWeakLiftOf.eventually_exists_hasSatakeParameterAt (h : IsWeakLiftOf f Φ S P)
    (hΦ : ∀ᶠ v in cofinite, (Φ v).Nonempty) :
    ∀ᶠ v in cofinite, ∃ s, P.HasSatakeParameterAt v s := by
  filter_upwards [h, hΦ] with v ⟨t, _, h⟩ ⟨w, hw⟩
  exact ⟨_, h w hw⟩

/-- Weak lifts depend only on the conjugacy classes of the matrices `f (t, w)`. -/
theorem isWeakLiftOf_congr_isConj (h : ∀ x, IsConj (f x) (f' x)) :
    IsWeakLiftOf f Φ S P ↔ IsWeakLiftOf f' Φ S P :=
  eventually_congr <| .of_forall fun _ ↦ exists_congr fun _ ↦ and_congr_right fun _ ↦
    forall₂_congr fun _ _ ↦ ⟨fun hP ↦ hP.congr_isConj (h _), fun hP ↦ hP.congr_isConj (h _).symm⟩

/-- **Weak lifts and characteristic polynomials.** If the matrices `f (t, w)` are semisimple for all
source parameters `t`, then the Satake parameters of a weak lift can be tested on their
characteristic polynomials. -/
theorem isWeakLiftOf_iff_charpoly_eq
    (hf : ∀ v t, S v t → ∀ w, Module.End.IsSemisimple (f (t, w)).val.mulVecLin) :
    IsWeakLiftOf f Φ S P ↔ ∀ᶠ v in cofinite, ∃ t, S v t ∧
      ∀ w ∈ Φ v, ∃ s, P.HasSatakeParameterAt v s ∧ s.val.charpoly = (f (t, w)).val.charpoly :=
  isWeakLiftOf_iff.trans <| eventually_congr <| .of_forall fun _ ↦ exists_congr fun _ ↦
    and_congr_right fun ht ↦ forall₂_congr fun _ _ ↦ ⟨fun h ↦ ⟨_, h, rfl⟩, fun ⟨_, hs, h⟩ ↦
      hs.congr_charpoly (hf _ _ ht _) h⟩

variable [Monoid H] [Monoid W] {𝓕 : Type*} [FunLike 𝓕 (H × W) (GL (Fin m) ℂ)]
  [MonoidHomClass 𝓕 (H × W) (GL (Fin m) ℂ)] {f : 𝓕}

/-- If at almost all places the source parameters are conjugate, then their choice does not
matter. -/
theorem isWeakLiftOf_iff_forall
    (hS : ∀ᶠ v in cofinite, ∀ t t', S v t → S v t' → IsConj t t') :
    IsWeakLiftOf f Φ S P ↔ (∀ᶠ v in cofinite, ∃ t, S v t) ∧
      ∀ᶠ v in cofinite, ∀ t, S v t → ∀ w ∈ Φ v, P.HasSatakeParameterAt v (f (t, w)) := by
  rw [isWeakLiftOf_iff, ← eventually_and]
  refine eventually_congr (hS.mono fun v hS ↦
    ⟨fun ⟨t, ht, h⟩ ↦ ⟨⟨t, ht⟩, fun t' ht' w hw ↦ (h w hw).congr_isConj ?_⟩,
    fun ⟨⟨t, ht⟩, h⟩ ↦ ⟨t, ht, h t ht⟩⟩)
  simpa using (f : H × W →* GL (Fin m) ℂ).map_isConj ((hS t t' ht ht').prodMk (.refl w))

/-- If `t v` is a source parameter at almost all places `v`, and the source parameters at almost all
places are conjugate, then a weak lift can be tested on the matrices `f (t v, w)`. -/
theorem isWeakLiftOf_iff_of_eventually
    (hS : ∀ᶠ v in cofinite, ∀ t t', S v t → S v t' → IsConj t t')
    {t : HeightOneSpectrum O → H} (ht : ∀ᶠ v in cofinite, S v (t v)) :
    IsWeakLiftOf f Φ S P ↔
      ∀ᶠ v in cofinite, ∀ w ∈ Φ v, P.HasSatakeParameterAt v (f (t v, w)) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · filter_upwards [((isWeakLiftOf_iff_forall hS).1 h).2, ht] with v h ht using h _ ht
  · filter_upwards [h, ht] with v h ht using ⟨_, ht, h⟩

/-- Weak lifts depend only on the conjugacy classes of the Frobenius elements. -/
theorem IsWeakLiftOf.of_isConj (h : IsWeakLiftOf f Φ S P)
    (hΦ : ∀ᶠ v in cofinite, ∀ w' ∈ Φ' v, ∃ w ∈ Φ v, IsConj w w') : IsWeakLiftOf f Φ' S P := by
  filter_upwards [h, hΦ] with v ⟨t, ht, h⟩ hΦ
  refine ⟨t, ht, fun w' hw' ↦ ?_⟩
  obtain ⟨w, hw, hww⟩ := hΦ w' hw'
  refine (h w hw).congr_isConj ?_
  simpa using (f : H × W →* GL (Fin m) ℂ).map_isConj ((IsConj.refl t).prodMk hww)

/-- If at almost all places the source parameters are conjugate and there are Frobenius elements,
then two weak lifts have conjugate Satake parameters at almost all places. -/
theorem IsWeakLiftOf.eventually_isConj
    (hS : ∀ᶠ v in cofinite, ∀ t t', S v t → S v t' → IsConj t t')
    (h : IsWeakLiftOf f Φ S P) (h' : IsWeakLiftOf f Φ S P')
    (hΦ : ∀ᶠ v in cofinite, (Φ v).Nonempty) :
    ∀ᶠ v in cofinite, ∀ s s', P.HasSatakeParameterAt v s → P'.HasSatakeParameterAt v s' →
      IsConj s s' := by
  filter_upwards [h, ((isWeakLiftOf_iff_forall hS).1 h').2, hΦ]
    with v ⟨t, ht, h⟩ h' ⟨w, hw⟩ s s' hs hs'
  exact (hs.isConj (h w hw)).trans ((h' t ht w hw).isConj hs')

end IsWeakLiftOf

namespace LHom

variable {W : Type*} [Group W] [TopologicalSpace W]

/-- **Weak lifts along an L-homomorphism.** The representation `P` of `GL_m(𝔸ᶠ)` is a weak lift of
the representation `π` of `GL_n(𝔸ᶠ)` along `φ`, for the sets `Φ v` of Frobenius elements, if at
almost all places `v` there is a Satake parameter `t` of `π` such that `φ(t, w)` is a Satake
parameter of `P` for all `w ∈ Φ v`. Where `Φ v` is empty this says nothing about `P`, so `Φ v`
should be nonempty at almost all `v`. -/
def IsWeakLift
    (φ : LHom (1 : W →* Aut (coordinateHopfAlgebra ℂ n)) (1 : W →* Aut (coordinateHopfAlgebra ℂ m)))
    (Φ : HeightOneSpectrum O → Set W)
    (π : Representation ℂ (GL (Fin n) (FiniteAdeleRing O F)) V)
    (P : Representation ℂ (GL (Fin m) (FiniteAdeleRing O F)) V') : Prop :=
  IsWeakLiftOf φ.generalLinearHom Φ (fun v t ↦ π.HasSatakeParameterAt v t) P

variable
  {φ : LHom (1 : W →* Aut (coordinateHopfAlgebra ℂ n)) (1 : W →* Aut (coordinateHopfAlgebra ℂ m))}
  {ψ : LHom (1 : W →* Aut (coordinateHopfAlgebra ℂ m)) (1 : W →* Aut (coordinateHopfAlgebra ℂ l))}
  {Φ Φ' : HeightOneSpectrum O → Set W}
  {π : Representation ℂ (GL (Fin n) (FiniteAdeleRing O F)) V}
  {P : Representation ℂ (GL (Fin m) (FiniteAdeleRing O F)) V'}

/-- A weak lift along `φ` is a weak lift, in the sense of `IsWeakLiftOf`, along the matrix part of
`φ` for the Satake parameters of `π`. -/
theorem isWeakLift_iff_isWeakLiftOf :
    φ.IsWeakLift Φ π P ↔
      IsWeakLiftOf φ.generalLinearHom Φ (fun v t ↦ π.HasSatakeParameterAt v t) P :=
  .rfl

/-- The definition of a weak lift. -/
theorem isWeakLift_iff :
    φ.IsWeakLift Φ π P ↔ ∀ᶠ v in cofinite, ∃ t, π.HasSatakeParameterAt v t ∧
      ∀ w ∈ Φ v, P.HasSatakeParameterAt v (φ.generalLinearHom (t, w)) :=
  isWeakLift_iff_isWeakLiftOf.trans isWeakLiftOf_iff

/-- **The choice of the Satake parameters of `π` does not matter**: `P` is a weak lift of `π`
exactly if `π` has Satake parameters at almost all places and, at almost all places, every Satake
parameter `t` of `π` gives the Satake parameters `φ(t, w)` of `P`. -/
theorem isWeakLift_iff_forall :
    φ.IsWeakLift Φ π P ↔ (∀ᶠ v in cofinite, ∃ t, π.HasSatakeParameterAt v t) ∧
      ∀ᶠ v in cofinite, ∀ t, π.HasSatakeParameterAt v t →
        ∀ w ∈ Φ v, P.HasSatakeParameterAt v (φ.generalLinearHom (t, w)) :=
  isWeakLift_iff_isWeakLiftOf.trans <|
    isWeakLiftOf_iff_forall <| .of_forall fun _ _ _ ht ht' ↦ ht.isConj ht'

/-- **Weak lifts along admissible L-homomorphisms and characteristic polynomials**: `P` is a weak
lift of `π` exactly if, at almost all places `v`, there is a Satake parameter `t` of `π` such that
for all `w ∈ Φ v` some Satake parameter of `P` has the characteristic polynomial of `φ(t, w)`. -/
theorem isWeakLift_iff_charpoly_eq (hφ : φ.IsAdmissible) :
    φ.IsWeakLift Φ π P ↔ ∀ᶠ v in cofinite, ∃ t, π.HasSatakeParameterAt v t ∧
      ∀ w ∈ Φ v, ∃ s, P.HasSatakeParameterAt v s ∧
        s.val.charpoly = (φ.generalLinearHom (t, w)).val.charpoly :=
  isWeakLift_iff_isWeakLiftOf.trans <| isWeakLiftOf_iff_charpoly_eq fun _ _ ht _ ↦
    hφ.isSemisimple_generalLinearHom ht.isSemisimple

/-- **Weak lifts along admissible L-homomorphisms and eigenvalues.** Suppose that the eigenvalues of
`φ(t, w)` are `f α`, for every enumeration `α` of the eigenvalues of `t`. Then `P` is a weak lift of
`π` exactly if, at almost all places `v`, `π` has a Satake parameter with some eigenvalues `α` and,
if there are Frobenius elements at `v`, `P` has a Satake parameter with the eigenvalues `f α`. -/
theorem isWeakLift_iff_isEigenvalueEnumeration (hφ : φ.IsAdmissible)
    {f : (Fin n → ℂ) → Fin m → ℂ} (hf : ∀ {t : GL (Fin n) ℂ} {α : Fin n → ℂ},
      t.val.IsEigenvalueEnumeration α → ∀ w,
        (φ.generalLinearHom (t, w)).val.IsEigenvalueEnumeration (f α)) :
    φ.IsWeakLift Φ π P ↔ ∀ᶠ v in cofinite, ∃ t α,
      π.HasSatakeParameterAt v t ∧ t.val.IsEigenvalueEnumeration α ∧ ((Φ v).Nonempty →
        ∃ s, P.HasSatakeParameterAt v s ∧ s.val.IsEigenvalueEnumeration (f α)) := by
  rw [isWeakLift_iff_charpoly_eq hφ]
  refine eventually_congr <| .of_forall fun v ↦ exists_congr fun t ↦ ⟨fun ⟨ht, h⟩ ↦ ?_,
    fun ⟨α, ht, hα, h⟩ ↦ ⟨ht, fun w hw ↦ ?_⟩⟩
  · obtain ⟨α, hα⟩ := exists_isEigenvalueEnumeration t.val
    refine ⟨α, ht, hα, fun ⟨w, hw⟩ ↦ ?_⟩
    obtain ⟨s, hs, hst⟩ := h w hw
    refine ⟨s, hs, ?_⟩
    rw [isEigenvalueEnumeration_iff_isRootEnumeration, hst,
      ← isEigenvalueEnumeration_iff_isRootEnumeration]
    exact hf hα w
  · obtain ⟨s, hs, hsα⟩ := h ⟨w, hw⟩
    exact ⟨s, hs, (isEigenvalueEnumeration_iff_charpoly_eq_prod.1 hsα).trans
      (isEigenvalueEnumeration_iff_charpoly_eq_prod.1 (hf hα w)).symm⟩

/-- **Weak lifts depend only on the conjugacy classes of the Frobenius elements**: if at almost all
places every element of `Φ' v` is conjugate to an element of `Φ v`, then a weak lift for `Φ` is a
weak lift for `Φ'`. -/
theorem IsWeakLift.of_isConj (h : φ.IsWeakLift Φ π P)
    (hΦ : ∀ᶠ v in cofinite, ∀ w' ∈ Φ' v, ∃ w ∈ Φ v, IsConj w w') : φ.IsWeakLift Φ' π P :=
  isWeakLift_iff_isWeakLiftOf.2 <| (isWeakLift_iff_isWeakLiftOf.1 h).of_isConj hΦ

/-- A weak lift has Satake parameters at almost all places, if there are Frobenius elements at
almost all places. -/
theorem IsWeakLift.eventually_exists_hasSatakeParameterAt (h : φ.IsWeakLift Φ π P)
    (hΦ : ∀ᶠ v in cofinite, (Φ v).Nonempty) :
    ∀ᶠ v in cofinite, ∃ s, P.HasSatakeParameterAt v s :=
  (isWeakLift_iff_isWeakLiftOf.1 h).eventually_exists_hasSatakeParameterAt hΦ

/-- **The parameters of a weak lift are semisimple**: if `π` has a weak lift along `φ`, then at
almost all places the matrices `φ(t, w)`, for the Satake parameters `t` of `π` and the Frobenius
elements `w`, are semisimple. For an L-homomorphism `φ` that is not admissible this can fail for
every `π`. -/
theorem IsWeakLift.eventually_isSemisimple (h : φ.IsWeakLift Φ π P) :
    ∀ᶠ v in cofinite, ∀ t, π.HasSatakeParameterAt v t →
      ∀ w ∈ Φ v, Module.End.IsSemisimple (φ.generalLinearHom (t, w)).val.mulVecLin :=
  (isWeakLift_iff_forall.1 h).2.mono fun _ h t ht w hw ↦ (h t ht w hw).isSemisimple

/-- **Weak lifts are unique at almost all places**: if there are Frobenius elements at almost all
places, then the Satake parameters of two weak lifts of `π` along `φ` are conjugate at almost all
places. -/
theorem IsWeakLift.eventually_isConj {P' : Representation ℂ (GL (Fin m) (FiniteAdeleRing O F)) V''}
    (h : φ.IsWeakLift Φ π P) (h' : φ.IsWeakLift Φ π P')
    (hΦ : ∀ᶠ v in cofinite, (Φ v).Nonempty) :
    ∀ᶠ v in cofinite, ∀ s s', P.HasSatakeParameterAt v s → P'.HasSatakeParameterAt v s' →
      IsConj s s' :=
  IsWeakLiftOf.eventually_isConj (.of_forall fun _ _ _ ht ht' ↦ ht.isConj ht')
    (isWeakLift_iff_isWeakLiftOf.1 h) (isWeakLift_iff_isWeakLiftOf.1 h') hΦ

/-- **Weak lifts are invariant under isomorphism** of the two representations. -/
theorem isWeakLift_congr {U U' : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup U']
    [Module ℂ U']
    {π' : Representation ℂ (GL (Fin n) (FiniteAdeleRing O F)) U}
    {P' : Representation ℂ (GL (Fin m) (FiniteAdeleRing O F)) U'}
    (e : π.Equiv π') (e' : P.Equiv P') : φ.IsWeakLift Φ π P ↔ φ.IsWeakLift Φ π' P' := by
  simp only [isWeakLift_iff, e.hasSatakeParameterAt_iff, e'.hasSatakeParameterAt_iff]

/-- **Weak lifts depend only on the class of the L-homomorphism** up to conjugation by a point of
`GL_m`. -/
@[simp]
theorem isWeakLift_smul_iff
    [SeparatelyContinuousMul (LGroup (1 : W →* Aut (coordinateHopfAlgebra ℂ m)) ℂ)]
    (g : WithConv (coordinateHopfAlgebra ℂ m →ₐ[ℂ] ℂ)) :
    (g • φ).IsWeakLift Φ π P ↔ φ.IsWeakLift Φ π P := by
  simp only [isWeakLift_iff_isWeakLiftOf]
  exact (isWeakLiftOf_congr_isConj fun x ↦
    isConj_iff.2 ⟨_, (φ.generalLinearHom_smul_apply g x).symm⟩).symm

/-- **The identity**: `π` is a weak lift of itself exactly if it has Satake parameters at almost all
places. -/
@[simp]
theorem isWeakLift_id_iff :
    (LHom.id (1 : W →* Aut (coordinateHopfAlgebra ℂ n))).IsWeakLift Φ π π ↔
      ∀ᶠ v in cofinite, ∃ t, π.HasSatakeParameterAt v t := by
  simp only [isWeakLift_iff, generalLinearHom_id_apply]
  exact eventually_congr <| .of_forall fun v ↦ exists_congr fun t ↦
    and_iff_left_of_imp fun h _ _ ↦ h

/-- If `P` is a weak lift for arbitrary source parameters along `f`, and `Q` is a weak lift of `P`
along `ψ`, then `Q` is a weak lift along `(t, w) ↦ ψ(f (t, w), w)`. -/
theorem IsWeakLift.comp_isWeakLiftOf {H : Type*} {f : H × W → GL (Fin m) ℂ}
    {S : HeightOneSpectrum O → H → Prop}
    {Q : Representation ℂ (GL (Fin l) (FiniteAdeleRing O F)) V''}
    (hψ : ψ.IsWeakLift Φ P Q) (hf : IsWeakLiftOf f Φ S P) :
    IsWeakLiftOf (fun x ↦ ψ.generalLinearHom (f x, x.2)) Φ S Q := by
  filter_upwards [(isWeakLift_iff_forall.1 hψ).2, hf] with v hψ ⟨t, ht, hP⟩
  exact ⟨t, ht, fun w hw ↦ hψ _ (hP w hw) w hw⟩

/-- **Weak lifts compose**: if `P` is a weak lift of `π` along `φ` and `Q` is a weak lift of `P`
along `ψ`, then `Q` is a weak lift of `π` along `ψ ∘ φ`. -/
theorem IsWeakLift.comp {Q : Representation ℂ (GL (Fin l) (FiniteAdeleRing O F)) V''}
    (hψ : ψ.IsWeakLift Φ P Q) (hφ : φ.IsWeakLift Φ π P) : (ψ.comp φ).IsWeakLift Φ π Q := by
  simpa [isWeakLift_iff_isWeakLiftOf, isWeakLiftOf_iff] using
    hψ.comp_isWeakLiftOf (isWeakLift_iff_isWeakLiftOf.1 hφ)

/-- **Weak lifts and pull-back**: a weak lift along the pull-back of `φ` along `ι : W' → W`, for
sets `Ψ v ⊆ W'`, is a weak lift along `φ` for the images `ι(Ψ v)`. For the homomorphism from the
Weil group to the Galois group this compares the two forms of the L-group. -/
@[simp]
theorem isWeakLift_comap_iff {W' : Type*} [Group W'] [TopologicalSpace W'] {ι : W' →ₜ* W}
    {Ψ : HeightOneSpectrum O → Set W'} :
    -- The trivial action of `W` pulls back to the trivial action of `W'` by definition.
    IsWeakLift (φ.comap ι) Ψ π P ↔ φ.IsWeakLift (fun v ↦ ι '' Ψ v) π P := by
  simp only [isWeakLift_iff, generalLinearHom_comap_apply, Set.forall_mem_image]

/-! ### Homomorphisms from `W` -/

/-- **Weak lifts along a homomorphism `r : W → GL_m(ℂ)`** do not depend on `π`, except that `π` must
have Satake parameters at almost all places. -/
@[simp]
theorem isWeakLift_ofContinuousMonoidHom_iff {r : W →ₜ* GL (Fin m) ℂ} :
    (ofContinuousMonoidHom n r).IsWeakLift Φ π P ↔
      (∀ᶠ v in cofinite, ∃ t, π.HasSatakeParameterAt v t) ∧
        ∀ᶠ v in cofinite, ∀ w ∈ Φ v, P.HasSatakeParameterAt v (r w) := by
  simp only [isWeakLift_iff, generalLinearHom_ofContinuousMonoidHom_apply, exists_and_right,
    eventually_and]

/-- **Weak lifts from the trivial group**: `P` is a weak lift of a nonzero representation of the
trivial group `GL₀(𝔸ᶠ)` along `r : W → GL_m(ℂ)` exactly if, at almost all places `v`, the Satake
parameter of `P` is the class of `r(w)` for the Frobenius elements `w` at `v`. -/
theorem isWeakLift_ofContinuousMonoidHom_fin_zero_iff [Nontrivial V] {r : W →ₜ* GL (Fin m) ℂ}
    {π : Representation ℂ (GL (Fin 0) (FiniteAdeleRing O F)) V} :
    (ofContinuousMonoidHom 0 r).IsWeakLift Φ π P ↔
      ∀ᶠ v in cofinite, ∀ w ∈ Φ v, P.HasSatakeParameterAt v (r w) := by
  rw [isWeakLift_ofContinuousMonoidHom_iff, and_iff_right]
  exact .of_forall fun v ↦ ⟨1, Representation.hasSatakeParameterAt_fin_zero_iff.2 ‹_›⟩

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
  convert (ht.ofLinearCharacter_centralCharacter hω).ofLinearCharacter_zpow k
  exact GeneralLinearGroup.det_injective_of_subsingleton (by simp)

/-- **The central character of a weak lift.** Suppose that `det φ(t, w) = det(t) ^ N`. Let scalar
matrices act on `π` through `ω` and on a weak lift `P` of `π` along `φ` through `ω'`. If there are
Frobenius elements at almost all places, then at almost all places `ω' = ω ^ N` on the
uniformizers. -/
theorem IsWeakLift.eventually_apply_eq_zpow (h : φ.IsWeakLift Φ π P) {N : ℤ}
    (hdet : ∀ x, GeneralLinearGroup.det (φ.generalLinearHom x) = GeneralLinearGroup.det x.1 ^ N)
    (hΦ : ∀ᶠ v in cofinite, (Φ v).Nonempty) {ω ω' : (FiniteAdeleRing O F)ˣ →* ℂˣ}
    (hω : ∀ z x, π (GeneralLinearGroup.scalar (Fin n) z) x = (ω z : ℂ) • x)
    (hω' : ∀ z x, P (GeneralLinearGroup.scalar (Fin m) z) x = (ω' z : ℂ) • x) :
    ∀ᶠ v in cofinite, ∀ (ϖ : v.adicCompletionIntegers F) (ϖ' : (v.adicCompletion F)ˣ),
      Irreducible ϖ →
        algebraMap (v.adicCompletionIntegers F) (v.adicCompletion F) ϖ = (ϖ' : v.adicCompletion F) →
        ω' (FiniteAdeleRing.unitsOfAdicCompletion F v ϖ') =
          ω (FiniteAdeleRing.unitsOfAdicCompletion F v ϖ') ^ N := by
  filter_upwards [isWeakLift_iff.1 h, hΦ] with v ⟨t, ht, h⟩ ⟨w, hw⟩ ϖ ϖ' hϖ hϖ'
  rw [← (ht.apply_unitsMap_eq_one_and_det_eq hω hϖ hϖ').2,
    ← ((h w hw).apply_unitsMap_eq_one_and_det_eq hω' hϖ hϖ').2, hdet]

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

end LHom

end TauCeti.Langlands
