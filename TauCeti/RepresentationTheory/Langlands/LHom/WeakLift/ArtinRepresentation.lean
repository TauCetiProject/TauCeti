/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ArtinRepresentation.LocalPolynomial.Basic
public import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.Character.Basic
public import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Framed
public import TauCeti.RepresentationTheory.Langlands.LHom.WeakLift.Basic
public import TauCeti.RepresentationTheory.Langlands.NormalizedBorelInduction
public import TauCeti.RepresentationTheory.OfGL

import TauCeti.LinearAlgebra.Matrix.Charpoly.Basic
import TauCeti.LinearAlgebra.Matrix.Charpoly.Reverse
import TauCeti.NumberTheory.ArtinRepresentation.LocalPolynomial.Unramified
import TauCeti.NumberTheory.ArtinRepresentation.Semisimple
import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.GaloisCharacter.FiniteOrder
import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.PrimeDensity
import TauCeti.RepresentationTheory.Irreducible.Absolute.OfGL
import TauCeti.RepresentationTheory.Langlands.LHom.HeckeCharacterLift
import TauCeti.RepresentationTheory.Langlands.LHom.Profinite
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Diagonal

/-!
# Weak lifts along Artin representations

Let `F` be a number field with absolute Galois group `G_F`, and let `r : G_F → GL_m(ℂ)` be a
continuous homomorphism, for example the frame `TauCeti.ContinuousRep.frame` of an Artin
representation `ρ` in a basis, which consists of the matrices of `ρ`. It defines an L-homomorphism
from the L-group of `GL_n` to that of `GL_m` (`TauCeti.Langlands.LHom.ofContinuousMonoidHom`), and
for `n = 0` this is the L-homomorphism of `r` from the L-group of the trivial group. A weak lift
along it is a representation `P` of `GL_m(𝔸ᶠ)` whose Satake parameter is the class of `r(Fr_v)` at
almost all places `v`, where `Fr_v` is an arithmetic Frobenius element. Functoriality for the
trivial group and `GL_m` predicts that there is an automorphic such `P`. This file describes the
representations `P` and `r` that are related in this way.

* **Euler factors.** `P` is a weak lift exactly if, at almost all `v`, it has a Satake parameter `t`
  such that `det(1 - T t)` is the local polynomial of `ρ` at `v`. Equivalently, the characteristic
  polynomial of `t` is that of an arithmetic Frobenius element in `ρ`, or that of a geometric
  Frobenius element in the contragredient of `ρ`.
* **Uniqueness.** A weak lift `P` determines `r` up to conjugation, by the Chebotarev density
  theorem.
* **The reducible case.** For `m = 2` and Hecke characters `χ₀`, `χ₁` the normalized induction of
  `χ₀ ⊗ χ₁` from the Borel subgroup is a weak lift along `r` exactly if `χ₀` and `χ₁` correspond to
  characters `η₀`, `η₁` of `G_F` under the Artin map and `r` is conjugate to `diag(η₀, η₁)`. So `r`
  has a weak lift of this form if and only if it is reducible.

Nothing is claimed about the existence of a weak lift when `r` is irreducible, about automorphy, or
about the finitely many remaining places and the archimedean ones.

The results are stated for a weak lift of any representation `π` of `GL_n(𝔸ᶠ)` with Satake
parameters at almost all places. For `n = 0` every nonzero `π` has them, by
`Representation.hasSatakeParameterAt_fin_zero_iff`.

## Main results

* `TauCeti.Langlands.LHom.isWeakLift_artinRep_iff_charpoly_eq`,
  `TauCeti.Langlands.LHom.isWeakLift_artinRep_iff_charpoly_eq_dual`,
  `TauCeti.Langlands.LHom.isWeakLift_artinRep_iff_charpolyRev_eq_localPolynomial`: weak lifts in
  terms of arithmetic Frobenius elements, geometric Frobenius elements and Euler factors.
* `TauCeti.Langlands.LHom.IsWeakLift.isWeakLift_iff_nonempty_equiv`,
  `TauCeti.Langlands.LHom.IsWeakLift.isWeakLift_iff_exists_conj`: a weak lift determines the Galois
  representation.
* `TauCeti.Langlands.LHom.isWeakLift_normalizedBorelInduction_iff`: when a normalized induction is a
  weak lift.
* `TauCeti.Langlands.LHom.exists_isWeakLift_normalizedBorelInduction_iff`: there is such a weak lift
  exactly if `r` is reducible.

## References

* A. Borel, *Automorphic L-functions*, §15.1.
* J. Arthur, *The principle of functoriality*, §4.
* P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. ENS 7 (1974), §§3 and 4.
-/

public section

open Filter IsDedekindDomain Matrix NumberField TauCeti.GlobalNumberFields

namespace TauCeti.Langlands.LHom

section Artin

variable {F : Type*} [Field F] [NumberField F] {V V' : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup V'] [Module ℂ V'] {n m : ℕ}
  {π : Representation ℂ (GL (Fin n) (FiniteAdeleRing (𝓞 F) F)) V}
  {P : Representation ℂ (GL (Fin m) (FiniteAdeleRing (𝓞 F) F)) V'}
  {r r' : Field.absoluteGaloisGroup F →ₜ* GL (Fin m) ℂ}
  {U U' : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U] [FiniteDimensional ℂ U]
  [NormedAddCommGroup U'] [NormedSpace ℂ U'] [FiniteDimensional ℂ U']
  {ρ : ArtinRep F U} {τ : ArtinRep F U'} {b : Module.Basis (Fin m) ℂ U}
  {b' : Module.Basis (Fin m) ℂ U'}

-- A frame is defined for the module topology, and the norm topology of `U` is the module topology.
attribute [local instance] isModuleTopologyOfFiniteDimensional

/-- **Weak lifts along an Artin representation and arithmetic Frobenius elements.** If `π` has
Satake parameters at almost all places, then `P` is a weak lift of `π` along the frame of the Artin
representation `ρ` in a basis exactly if, at almost all places `v`, it has a Satake parameter whose
characteristic polynomial is that of the arithmetic Frobenius elements above `v` in `ρ`. -/
theorem isWeakLift_artinRep_iff_charpoly_eq :
    (ofContinuousMonoidHom n (ContinuousRep.frame b ρ.toContinuousRep)).IsWeakLift
        (fun v ↦ GaloisRep.frobeniusSet {v}) π P ↔
      (∀ᶠ v in cofinite, ∃ t, π.HasSatakeParameterAt v t) ∧
        ∀ᶠ v in cofinite, ∃ t, P.HasSatakeParameterAt v t ∧
          ∀ σ ∈ GaloisRep.frobeniusSet {v},
            t.val.charpoly = (ρ.toRepresentation σ).charpoly := by
  have hr (σ) : (ContinuousRep.frame b ρ.toContinuousRep σ).val =
      LinearMap.toMatrix b b (ρ.toRepresentation σ) := by
    rw [ContinuousRep.coe_frame_apply, ← ContinuousRep.coe_toRepresentation,
      ArtinRep.toRepresentation_toContinuousRep]
  have hss := isAdmissible_ofContinuousMonoidHom_iff.1 <|
    isAdmissible_of_compactSpace
      (ofContinuousMonoidHom n (ContinuousRep.frame b ρ.toContinuousRep))
  rw [isWeakLift_ofContinuousMonoidHom_iff]
  refine and_congr_right fun _ ↦ eventually_congr <| .of_forall fun v ↦ ?_
  simp only [← LinearMap.charpoly_toMatrix _ b, ← hr]
  obtain ⟨σ₀, hσ₀⟩ := GaloisRep.exists_mem_frobeniusSet_singleton v
  exact ⟨fun h ↦ ⟨_, h σ₀ hσ₀, fun σ hσ ↦
    charpoly_eq_of_isConj <| IsConj.units_val_iff.2 <| (h σ hσ).isConj (h σ₀ hσ₀)⟩,
    fun ⟨t, ht, h⟩ σ hσ ↦ ht.congr_charpoly (hss σ) (h σ hσ)⟩

/-- **Weak lifts along an Artin representation and geometric Frobenius elements.** In
`isWeakLift_artinRep_iff_charpoly_eq` one can replace the arithmetic Frobenius elements `σ` in `ρ`
by the geometric Frobenius elements `σ⁻¹` in the contragredient of `ρ`. -/
theorem isWeakLift_artinRep_iff_charpoly_eq_dual :
    (ofContinuousMonoidHom n (ContinuousRep.frame b ρ.toContinuousRep)).IsWeakLift
        (fun v ↦ GaloisRep.frobeniusSet {v}) π P ↔
      (∀ᶠ v in cofinite, ∃ t, π.HasSatakeParameterAt v t) ∧
        ∀ᶠ v in cofinite, ∃ t, P.HasSatakeParameterAt v t ∧
          ∀ σ ∈ GaloisRep.frobeniusSet {v},
            t.val.charpoly = (ρ.toRepresentation.dual σ⁻¹).charpoly := by
  simp only [isWeakLift_artinRep_iff_charpoly_eq, Representation.charpoly_dual_apply, inv_inv]

/-- **Weak lifts along an Artin representation and Euler factors.** If `π` has Satake parameters
at almost all places, then `P` is a weak lift of `π` along the frame of the Artin representation `ρ`
in a basis exactly if, at almost all places `v`, it has a Satake parameter `t` such that
`det(1 - T t)` is the local polynomial of `ρ` at `v`. -/
theorem isWeakLift_artinRep_iff_charpolyRev_eq_localPolynomial :
    (ofContinuousMonoidHom n (ContinuousRep.frame b ρ.toContinuousRep)).IsWeakLift
        (fun v ↦ GaloisRep.frobeniusSet {v}) π P ↔
      (∀ᶠ v in cofinite, ∃ t, π.HasSatakeParameterAt v t) ∧
        ∀ᶠ v in cofinite, ∃ t, P.HasSatakeParameterAt v t ∧
          t.val.charpolyRev = ρ.localPolynomial v := by
  rw [isWeakLift_artinRep_iff_charpoly_eq]
  refine and_congr_right fun _ ↦ eventually_congr ?_
  filter_upwards [ρ.eventually_isUnramifiedAt] with v hv
  refine exists_congr fun t ↦ and_congr_right fun _ ↦ ?_
  have key (σ) (hσ : σ ∈ GaloisRep.frobeniusSet {v}) :
      t.val.charpoly = (ρ.toRepresentation σ).charpoly ↔
        t.val.charpolyRev = ρ.localPolynomial v := by
    rw [ArtinRep.localPolynomial_eq_reverse_charpoly_toRepresentation hv hσ,
      ← LinearMap.charpoly_toMatrix _ b, reverse_charpoly, charpolyRev_eq_charpolyRev_iff rfl]
  obtain ⟨σ, hσ⟩ := GaloisRep.exists_mem_frobeniusSet_singleton v
  exact ⟨fun h ↦ (key σ hσ).1 (h σ hσ), fun h σ hσ ↦ (key σ hσ).2 h⟩

/-- **A weak lift determines the Artin representation.** If `P` is a weak lift of `π` along the
frame of the Artin representation `ρ` in a basis, then it is a weak lift of `π` along the frame of
the Artin representation `τ` in a basis exactly if `ρ` and `τ` are equivalent. -/
theorem IsWeakLift.isWeakLift_iff_nonempty_equiv
    (h : (ofContinuousMonoidHom n (ContinuousRep.frame b ρ.toContinuousRep)).IsWeakLift
      (fun v ↦ GaloisRep.frobeniusSet {v}) π P) :
    (ofContinuousMonoidHom n (ContinuousRep.frame b' τ.toContinuousRep)).IsWeakLift
        (fun v ↦ GaloisRep.frobeniusSet {v}) π P ↔
      Nonempty (ρ.toRepresentation.Equiv τ.toRepresentation) := by
  obtain ⟨hπ, h⟩ := isWeakLift_artinRep_iff_charpolyRev_eq_localPolynomial.1 h
  rw [isWeakLift_artinRep_iff_charpolyRev_eq_localPolynomial, and_iff_right hπ,
    ArtinRep.nonempty_equiv_iff_eventually_localPolynomial_eq]
  refine eventually_congr ?_
  filter_upwards [h] with v ⟨t, ht, hρ⟩
  refine ⟨fun ⟨t', ht', hτ⟩ ↦ ?_, fun h ↦ ⟨t, ht, hρ.trans h⟩⟩
  rw [← hρ, ← hτ, charpolyRev_eq_charpolyRev_iff rfl]
  exact charpoly_eq_of_isConj <| IsConj.units_val_iff.2 <| ht'.isConj ht

/-- **A weak lift along `r : G_F → GL_m(ℂ)` determines `r` up to conjugation**: if `P` is a weak
lift of `π` along `r`, then it is a weak lift of `π` along `r'` exactly if `r` and `r'` are
conjugate. -/
theorem IsWeakLift.isWeakLift_iff_exists_conj
    (h : (ofContinuousMonoidHom n r).IsWeakLift (fun v ↦ GaloisRep.frobeniusSet {v}) π P) :
    (ofContinuousMonoidHom n r').IsWeakLift (fun v ↦ GaloisRep.frobeniusSet {v}) π P ↔
      ∃ g : GL (Fin m) ℂ, ∀ σ, r' σ = g * r σ * g⁻¹ := by
  have hframe (s : Field.absoluteGaloisGroup F →ₜ* GL (Fin m) ℂ) :
      ContinuousRep.frame (Pi.basisFun ℂ (Fin m))
        (ArtinRep.ofContinuousRep (ContinuousRep.ofFramed s)).toContinuousRep = s := by
    rw [ArtinRep.toContinuousRep_ofContinuousRep, ContinuousRep.frame_pi_basisFun_ofFramed]
  rw [← hframe r] at h
  rw [← ContinuousRep.nonempty_iso_ofFramed_iff, ← hframe r', h.isWeakLift_iff_nonempty_equiv,
    hframe r']
  simp only [ArtinRep.toRepresentation_ofContinuousRep]
  exact ⟨fun ⟨e⟩ ↦ ⟨.ofEquiv e⟩, fun ⟨e⟩ ↦ ⟨e.toRepresentationEquiv⟩⟩

end Artin

section PrincipalSeries

open HeckeCharacter

variable {K : Type} [Field K] [NumberField K] {V : Type*} [AddCommGroup V] [Module ℂ V] {n : ℕ}
  {π : Representation ℂ (GL (Fin n) (FiniteAdeleRing (𝓞 K) K)) V}
  {r : Field.absoluteGaloisGroup K →ₜ* GL (Fin 2) ℂ} {χ : Fin 2 → HeckeCharacter K}
  {η : Fin 2 → (Field.absoluteGaloisGroup K →ₜ* ℂˣ)}

/-- **The principal series of two Galois characters is a weak lift of their sum.** Let `r` be
pointwise conjugate to `diag(η₀, η₁)`, for characters `η₀` and `η₁` of the absolute Galois group.
Then the normalized induction of the Hecke characters that correspond to `η₀` and `η₁` is a weak
lift along `r` of every `π` with Satake parameters at almost all places. -/
theorem isWeakLift_normalizedBorelInduction_ideleClassCharacter
    (hπ : ∀ᶠ v in cofinite, ∃ t, π.HasSatakeParameterAt v t)
    (hr : ∀ σ, IsConj (GeneralLinearGroup.diagonal fun i ↦ η i σ) (r σ)) :
    (ofContinuousMonoidHom n r).IsWeakLift (fun v ↦ GaloisRep.frobeniusSet {v}) π
      (V' := normalizedBorelInductionSpace fun i ↦ (η i).ideleClassCharacter)
      (normalizedBorelInduction fun i ↦ (η i).ideleClassCharacter) := by
  refine isWeakLift_ofContinuousMonoidHom_normalizedBorelInduction_iff.2 ⟨hπ, ?_⟩
  filter_upwards [eventually_all.2 fun i ↦
    HeckeCharacter.eventually_conductorExponent_eq_zero (η i).ideleClassCharacter] with v hv σ hσ
  convert hr σ using 3 with i
  obtain ⟨ϖ, hϖ, h⟩ :=
    (η i).exists_ideleClassCharacter_ofAdicCompletion_eq_of_mem_frobeniusSet hσ
  rw [← h, ← HeckeCharacter.finiteComponent_apply,
    HeckeCharacter.finiteComponent_eq_apply_primeIdeleClass (hv i) hϖ]

/-- **When a principal series is a weak lift of a Galois representation.** If `π` has Satake
parameters at almost all places, then the normalized induction of the Hecke characters `χ₀` and `χ₁`
is a weak lift of `π` along `r : G_K → GL₂(ℂ)` exactly if `χ₀` and `χ₁` correspond to characters
`η₀` and `η₁` of `G_K` and `r` is conjugate to `diag(η₀, η₁)`. -/
theorem isWeakLift_normalizedBorelInduction_iff :
    (ofContinuousMonoidHom n r).IsWeakLift (fun v ↦ GaloisRep.frobeniusSet {v}) π
        (V' := normalizedBorelInductionSpace χ) (normalizedBorelInduction χ) ↔
      (∀ᶠ v in cofinite, ∃ t, π.HasSatakeParameterAt v t) ∧
        ∃ η : Fin 2 → (Field.absoluteGaloisGroup K →ₜ* ℂˣ),
          (∀ i, χ i = (η i).ideleClassCharacter) ∧
          ∃ g : GL (Fin 2) ℂ, ∀ σ,
            r σ = g * GeneralLinearGroup.diagonal (fun i ↦ η i σ) * g⁻¹ := by
  constructor
  · intro h
    have hπ := (isWeakLift_iff_forall.1 h).1
    refine ⟨hπ, ?_⟩
    obtain ⟨N, hN, hpow⟩ := h.exists_forall_pow_eq_one
      (.of_forall fun v ↦ GaloisRep.exists_mem_frobeniusSet_singleton v)
    have hfin (i) : (χ i).IsFiniteOrder := by
      refine isOfFinOrder_iff_pow_eq_one.2 ⟨N, hN.bot_lt,
        HeckeCharacter.eq_one_of_eventually_apply_primeIdeleClass_eq_one ?_⟩
      filter_upwards [hpow, eventually_all.2 fun i ↦ (χ i).eventually_conductorExponent_eq_zero]
        with v hpow hv
      have h1 := hpow _ (hasSatakeParameterAt_normalizedBorelInduction_primeIdeleClass hv)
      rw [← map_pow, ← map_one GeneralLinearGroup.diagonal] at h1
      rw [pow_apply]
      exact congrFun (GeneralLinearGroup.diagonal_injective h1) i
    choose η hη using fun i ↦
      HeckeCharacter.isFiniteOrder_iff_mem_range_ideleClassCharacter.1 (hfin i)
    obtain rfl : (fun i ↦ (η i).ideleClassCharacter) = χ := funext hη
    refine ⟨η, fun _ ↦ rfl, ?_⟩
    let d : Field.absoluteGaloisGroup K →ₜ* GL (Fin 2) ℂ :=
      ⟨GeneralLinearGroup.diagonal.comp (MonoidHom.pi fun i ↦ (η i).toMonoidHom),
        continuous_diagGL.comp (continuous_pi fun i ↦ map_continuous (η i))⟩
    exact (IsWeakLift.isWeakLift_iff_exists_conj (r := d)
      (isWeakLift_normalizedBorelInduction_ideleClassCharacter hπ fun σ ↦ .refl _)).1 h
  · rintro ⟨hπ, η, hη, g, hg⟩
    obtain rfl : χ = fun i ↦ (η i).ideleClassCharacter := funext hη
    exact isWeakLift_normalizedBorelInduction_ideleClassCharacter hπ fun σ ↦
      isConj_iff.2 ⟨g, (hg σ).symm⟩

/-- **Weak lifts in the principal series exist exactly for reducible representations.** If `π` has
Satake parameters at almost all places, then some normalized induction of two Hecke characters is a
weak lift of `π` along `r : G_K → GL₂(ℂ)` exactly if `r` is not irreducible. -/
theorem exists_isWeakLift_normalizedBorelInduction_iff
    (hπ : ∀ᶠ v in cofinite, ∃ t, π.HasSatakeParameterAt v t) :
    (∃ χ : Fin 2 → HeckeCharacter K,
      (ofContinuousMonoidHom n r).IsWeakLift (fun v ↦ GaloisRep.frobeniusSet {v}) π
        (V' := normalizedBorelInductionSpace χ) (normalizedBorelInduction χ)) ↔
      ¬ (Representation.ofGL (r : Field.absoluteGaloisGroup K →* GL (Fin 2) ℂ)).IsIrreducible := by
  rw [← MonoidHom.hasInvariantLine_iff_not_isIrreducible_ofGL (Fintype.card_fin 2)]
  constructor
  · rintro ⟨χ, h⟩
    obtain ⟨-, η, -, g, hg⟩ := isWeakLift_normalizedBorelInduction_iff.1 h
    have hd : (GeneralLinearGroup.diagonal.comp
        (MonoidHom.pi fun i ↦ (η i).toMonoidHom)).HasInvariantLine :=
      MonoidHom.hasInvariantLine_of_forall_isDiag fun σ ↦ by simp [isDiag_diagonal]
    convert hd.conj g using 1
    ext1 σ
    simp [hg, funext_iff, MonoidHom.pi_apply]
  · intro h
    have hss := (ArtinRep.ofContinuousRep (ContinuousRep.ofFramed r)).isSemisimpleRepresentation
    rw [ArtinRep.toRepresentation_ofContinuousRep, ContinuousRep.toRepresentation_ofFramed] at hss
    obtain ⟨g, hg⟩ := h.exists_isDiag_conj (Fintype.card_fin 2)
    -- The values of `g⁻¹ r g` are diagonal, so it is given by two continuous characters.
    let D : Field.absoluteGaloisGroup K →ₜ* GL (Fin 2) ℂ :=
      (ContinuousMonoidHom.ofClass (ContinuousAut.conj g⁻¹)).comp r
    have hD (σ) : (D σ).val.IsDiag := by simpa [D, ContinuousAut.conj_apply] using hg σ
    obtain ⟨η, hη⟩ := D.exists_forall_eq_diagonal_of_forall_isDiag hD
    refine ⟨fun i ↦ (η i).ideleClassCharacter,
      isWeakLift_normalizedBorelInduction_ideleClassCharacter hπ fun σ ↦
        isConj_iff.2 ⟨g, ?_⟩⟩
    rw [← hη]
    simp [D, mul_assoc]

end PrincipalSeries

end TauCeti.Langlands.LHom
