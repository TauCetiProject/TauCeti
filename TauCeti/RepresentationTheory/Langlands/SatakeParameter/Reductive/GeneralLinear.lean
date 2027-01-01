/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.GeneralLinear
public import TauCeti.RepresentationTheory.Langlands.SatakeParameter.LocalClasses
public import TauCeti.RepresentationTheory.Langlands.SatakeParameter.Reductive.System
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Conjugation.Semisimple
import TauCeti.NumberTheory.HeckeRing.GLn.ValuationSubring
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.ReductiveModel
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

/-!
# The spherical classes of a representation of `GL_n`

Let `F` be a number field and `v` a finite place. This file constructs the parameters of
`TauCeti.Langlands.SphericalParametrization` for the algebraic group `GL_n` over `F`. The subgroup
of `GL_n(F_v)` is `GL_n(𝒪_v)`, which is hyperspecial. The dual group is `GL_n` over `ℂ` with the
trivial action. The parameter of a character of the Hecke algebra is the class of `(t, Fr)`, where
`t ∈ GL_n(ℂ)` is the semisimple element given by the Hecke eigenvalues, in the unitary normalization
(`HeckeRing.GLn.IsSatakeParameter`).

For these data the spherical classes of a representation of the points of the algebraic group over
the finite adeles are the classes `TauCeti.Langlands.satakeClasses` of the corresponding
representation of the matrix group `GL_n(𝔸_f)`.

## Main definitions

* `TauCeti.Langlands.SphericalParametrization.generalLinear`: the parameters for `GL_n`.

## Main results

* `TauCeti.Langlands.SphericalParametrization.isHyperspecial_generalLinearLevel`: the subgroup
  `GL_n(𝒪_v)` is hyperspecial.
* `TauCeti.Langlands.SphericalParametrization.classes_generalLinear`: the spherical classes are the
  Satake classes.
* `TauCeti.Langlands.SphericalParametrization.eventually_classes_generalLinear_nonempty`: almost all
  places are spherical for an irreducible admissible joint module.

## References

* A. Borel, *Automorphic L-functions*, Proc. Sympos. Pure Math. 33, Part 2 (1979), §§6, 7 and 10.
-/

public section

noncomputable section

open CategoryTheory Filter HeckeRing.GLn IsDedekindDomain Matrix Representation SemidirectProduct
  TauCeti.AdelicPoints
open TauCeti.IntegralModel (SIntegerModel)
open TauCeti.CommHopfAlgCat (pointsAction_one)
open TauCeti.GeneralLinear (coordinateHopfAlgebra pointsMulEquiv pointsMulEquiv_apply)
open Subgroup.HeckeFunctionAlgebra (comapEquiv)

namespace TauCeti.Langlands.SphericalParametrization

open LGroup (unramifiedAction)

universe u

variable {R : Type*} [CommRing R] [IsDedekindDomain R] [Ring.HasFiniteQuotients R]
  {F : Type u} [Field F] [Algebra R F] [IsFractionRing R F] {n : ℕ} {W W' : Type*} [Group W]
  [Group W']

variable (F n) in
/-- The subgroup `GL_n(𝒪_v)` of the points over `F_v` of the algebraic group `GL_n`. -/
abbrev generalLinearLevel (v : HeightOneSpectrum R) :
    Subgroup (LocalPoints R F (coordinateHopfAlgebra F n) v) :=
  (integralGL (v.adicCompletionIntegers F) (v.adicCompletion F) (Fin n)).comap
    (pointsMulEquiv (R := F) (A := v.adicCompletion F) n :
      LocalPoints R F (coordinateHopfAlgebra F n) v →* GL (Fin n) (v.adicCompletion F))

/-- A character of the Hecke algebra of the group of points over `F_v` of the algebraic group `GL_n`
as a character of the Hecke algebra of the matrix group `GL_n(F_v)`. -/
abbrev matrixCharacter {v : HeightOneSpectrum R}
    (χ : (generalLinearLevel F n v).HeckeFunctionAlgebra ℂ →ₐ[ℂ] ℂ) :
    (integralGL (v.adicCompletionIntegers F) (v.adicCompletion F)
      (Fin n)).HeckeFunctionAlgebra ℂ →ₐ[ℂ] ℂ :=
  χ.comp (comapEquiv (pointsMulEquiv (R := F) (A := v.adicCompletion F) n)).toAlgHom

variable (F n) in
/-- **The Satake parameters of `GL_n`.** The subgroup is `GL_n(𝒪_v)`. The parameter of a character
`χ` of its Hecke algebra is the class of `(t, Fr)`, where `t` is a Satake parameter of `χ`. -/
@[expose, simps level]
def generalLinear (v : HeightOneSpectrum R) (ι : W' →* W) (I : Subgroup W') [I.Normal]
    (Fr : W' ⧸ I) : SphericalParametrization F (coordinateHopfAlgebra F n) v
      (1 : W →* Aut (coordinateHopfAlgebra ℂ n)) ι I Fr where
  level := generalLinearLevel F n v
  param _ _ χ :=
    .mk ⟨(pointsMulEquiv n).symm (exists_isSatakeParameter (matrixCharacter χ)).choose, Fr⟩
  right_param _ _ _ := InlConjClasses.right_mk ..
  isSemisimple_param _ _ χ := by
    rw [LGroup.ConjClass.isSemisimple_mk, LGroup.isSemisimple_iff_of_map_right_eq_one (by simp),
      GeneralLinear.isSemisimplePoint_iff_isSemisimple_toLin', ← pointsMulEquiv_apply,
      MulEquiv.apply_symm_apply, toLin'_apply']
    exact (exists_isSatakeParameter (matrixCharacter χ)).choose_spec.isSemisimple

variable {v : HeightOneSpectrum R} {ι : W' →* W} {I : Subgroup W'} [I.Normal] {Fr : W' ⧸ I}

/-- The parameter of a character `χ` is the class of `(t, Fr)` for every Satake parameter `t` of
`χ`. -/
theorem generalLinear_param_eq (hK h χ) {t : GL (Fin n) ℂ}
    (ht : IsSatakeParameter (v.adicCompletionIntegers F) (matrixCharacter χ) t) :
    (generalLinear F n v ι I Fr).param hK h χ = .mk ⟨(pointsMulEquiv n).symm t, Fr⟩ := by
  refine (InlConjClasses.mk_eq_mk_iff_isConj (by simp [pointsAction_one])).2 ?_
  exact (pointsMulEquiv n).symm.toMonoidHom.map_isConj
    ((exists_isSatakeParameter _).choose_spec.isConj ht)

variable (F n v) in
omit [Ring.HasFiniteQuotients R] in
/-- The subgroup `GL_n(𝒪_v)` is the group of integral points of the standard model of `GL_n`. -/
theorem generalLinearLevel_eq :
    generalLinearLevel F n v = (SIntegerModel.generalLinear F n ∅).level v := by
  ext g
  rw [SIntegerModel.level_of_notMem _ (Set.notMem_empty v),
    SIntegerModel.mem_localPoints_generalLinear_iff, Subgroup.mem_comap]
  -- `integralGL` is the image of `GL_n(𝒪_v)` under `algebraMap 𝒪_v F_v`, which is the inclusion of
  -- the valuation subring `𝒪_v` by the definition of the algebra structure.
  rfl

omit [Ring.HasFiniteQuotients R] in
/-- The subgroup `GL_n(𝒪_v)` is hyperspecial. -/
theorem isHyperspecial_generalLinearLevel : IsHyperspecial (generalLinearLevel F n v) := by
  rw [generalLinearLevel_eq, SIntegerModel.level_of_notMem _ (Set.notMem_empty v)]
  exact (SIntegerModel.isReductive_generalLinear F n ∅).isHyperspecial_localPoints _

omit [Ring.HasFiniteQuotients R] in
/-- The Hecke algebra of `GL_n(𝒪_v)` is commutative. -/
theorem isMulCommutative_heckeFunctionAlgebra_generalLinearLevel {k : Type*} [CommSemiring k] :
    IsMulCommutative ((generalLinearLevel F n v).HeckeFunctionAlgebra k) :=
  let e := comapEquiv (A := k) (K := integralGL (v.adicCompletionIntegers F) _ (Fin n))
    (pointsMulEquiv (R := F) (A := v.adicCompletion F) n)
  ⟨⟨fun f g ↦ e.symm.injective <| by rw [map_mul, map_mul, mul_comm]⟩⟩

/-- **The spherical classes of `GL_n` are the Satake classes.** -/
@[simp]
theorem classes_generalLinear {V : Type*} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GL (Fin n) (FiniteAdeleRing R F)) V) :
    (generalLinear F n v ι I Fr).classes
      (π.comp (pointsMulEquiv (R := F) (A := FiniteAdeleRing R F) n :
        FiniteAdelicPoints R F (coordinateHopfAlgebra F n) →* GL (Fin n) (FiniteAdeleRing R F))) =
      satakeClasses ι I Fr π v := by
  let e := pointsMulEquiv (R := F) (A := v.adicCompletion F) n
  have hcomp : (π.comp (pointsMulEquiv (R := F) (A := FiniteAdeleRing R F) n :
      FiniteAdelicPoints R F (coordinateHopfAlgebra F n) →* GL (Fin n) (FiniteAdeleRing R F))).comp
        (finiteLocalEmbed R F _ v) = (π.comp (FiniteAdeleRing.ofAdicCompletionGL F v)).comp
          (e : LocalPoints R F (coordinateHopfAlgebra F n) v →* GL (Fin n) (v.adicCompletion F)) :=
    MonoidHom.ext fun g ↦ congrArg π (pointsMulEquiv_finiteLocalEmbed v g)
  ext h c
  rw [mem_classes_iff, mem_satakeClasses_iff, hcomp]
  constructor
  · rintro ⟨hK, χ, hχ, rfl⟩
    obtain ⟨t, ht⟩ := exists_isSatakeParameter (matrixCharacter χ)
    exact ⟨t, hasSatakeParameterAt_iff.2 <|
      ((hasSphericalCharacter_comp_mulEquiv_iff e).1 hχ).hasSatakeParameter_iff.2 ht,
      generalLinear_param_eq hK h χ ht⟩
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨θ, hθ, ht⟩ := hasSatakeParameter_iff_exists_isSatakeParameter.1
      (hasSatakeParameterAt_iff.1 ht)
    obtain ⟨χ, rfl⟩ : ∃ χ : (generalLinearLevel F n v).HeckeFunctionAlgebra ℂ →ₐ[ℂ] ℂ,
        matrixCharacter χ = θ := by
      refine ⟨θ.comp (comapEquiv e).symm.toAlgHom, AlgHom.ext fun f ↦ ?_⟩
      exact congrArg θ ((comapEquiv e).symm_apply_apply f)
    exact ⟨isHyperspecial_generalLinearLevel, χ,
      (hasSphericalCharacter_comp_mulEquiv_iff e).2 hθ, generalLinear_param_eq _ h χ ht⟩

/-- The spherical classes of a representation of the points of the algebraic group `GL_n` are the
Satake classes of the corresponding representation of the matrix group. -/
theorem classes_generalLinear_eq_satakeClasses {V : Type*} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (FiniteAdelicPoints R F (coordinateHopfAlgebra F n)) V) :
    (generalLinear F n v ι I Fr).classes π = satakeClasses ι I Fr
      (π.comp ((pointsMulEquiv (R := F) (A := FiniteAdeleRing R F) n).symm :
        GL (Fin n) (FiniteAdeleRing R F) →* FiniteAdelicPoints R F (coordinateHopfAlgebra F n)))
      v := by
  rw [← classes_generalLinear]
  congr 1
  ext g : 1
  simp

/-- **Almost all places are spherical** for an irreducible admissible joint module of `GL_n`. -/
theorem eventually_classes_generalLinear_nonempty
    {Wl : HeightOneSpectrum R → Type*} [∀ v, Group (Wl v)] {ι : ∀ v, Wl v →* W}
    {I : ∀ v, Subgroup (Wl v)} [∀ v, (I v).Normal] {Fr : ∀ v, Wl v ⧸ I v}
    {𝔤 K : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [Monoid K] {Ad : Representation ℂ K 𝔤}
    [IsLieAction Ad] {V : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule 𝔤 V]
    [LieModule ℂ 𝔤 V] {N : GKModule Ad V}
    {B : N.CommutingAction (FiniteAdelicPoints R F (coordinateHopfAlgebra F n))}
    (hB : B.IsIrreducible) (hadm : B.IsAdmissible) :
    ∀ᶠ v in cofinite, ∃ h,
      ((generalLinear F n v (ι v) (I v) (Fr v)).classes B.ρ h).Nonempty :=
  hB.eventually_classes_nonempty hadm (SIntegerModel.generalLinear F n ∅) Set.finite_empty
    (.of_forall (generalLinearLevel_eq F n))
    (.of_forall fun v ↦ generalLinearLevel_eq F n v ▸ isHyperspecial_generalLinearLevel)
    (.of_forall fun v ↦ generalLinearLevel_eq F n v ▸
      isMulCommutative_heckeFunctionAlgebra_generalLinearLevel)
    (.of_forall fun _ _ _ ↦ by simp)

end TauCeti.Langlands.SphericalParametrization
