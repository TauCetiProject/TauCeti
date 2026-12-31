/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.InvariantWord.Condensed
public import TauCeti.RepresentationTheory.Langlands.LParameter.Inflation

/-!
# Semisimple L-parameters for the general linear group

Let `R` be a topological ring, for instance `ℤ_ℓ`, and let `Γ` be a topological group with a
continuous homomorphism `η` to a group `Q` that acts trivially on `GL_d`. An L-parameter with values
in `GL_d(A)` is a homomorphism `Γ →* GL_d(A)` whose matrix coefficients are FG-continuous on compact
subsets. If `Q` is discrete, gauge equivalence of L-parameters is conjugation of homomorphisms.

Let `L` be an algebraically closed field of characteristic zero over `R`, without a topology, and
let `Q` be discrete. We call an L-parameter with values in `GL_d(L)` semisimple if the
representation of `Γ` on `L^d` is semisimple. Semisimple L-parameters up to gauge equivalence are in
bijection with the condensed excursion families of `Γ` with values in `L`.

Suppose also that `R` is noetherian and profinite, that `Γ` is weakly locally compact, and that `D`
is a finitely generated group that is a discretization of `Γ`
(`TauCeti.CrossedCocycle.IsDiscretization`). Then both sets are in bijection with the `L`-points of
the coarse quotient of the scheme of homomorphisms `D → GL_d` by conjugation. The point of an
L-parameter `φ` is the evaluation of invariant functions at the restriction of `φ` to `D`.

## Main definitions

* `TauCeti.LParameter.toGL`, `TauCeti.LParameter.equivGL`: L-parameters as homomorphisms to
  `GL_d(A)`.
* `TauCeti.LParameter.semisimpleQuotientEquiv`: the semisimple L-parameters of a quotient `Γ / N` as
  L-parameters of `Γ`.
* `TauCeti.LParameter.semisimpleClassEquiv`: the bijection between classes of semisimple
  L-parameters and condensed excursion families.
* `TauCeti.LParameter.semisimpleClassEquivCocycleInvariants`: the bijection with the points of the
  coarse quotient for a discretization.

## Main results

* `TauCeti.LParameter.orbitRel_iff_monoidHomConjSetoid`: gauge equivalence is conjugation.
* `TauCeti.LParameter.semisimpleClassEquiv_mk` and
  `TauCeti.LParameter.semisimpleClassEquivCocycleInvariants_mk_apply`: the values of the bijections.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459, Section VIII.1 and Proposition VIII.3.8.
-/

public section

noncomputable section

open CategoryTheory TauCeti.HopfAlgebra TauCeti.InvariantWordAlgebra WithConv
open TauCeti.CommHopfAlgCat (pointsAction pointsAction_one)
open TauCeti.GeneralLinear
open scoped MatrixGroups

universe u v w x a b

namespace TauCeti.LParameter

variable {R : Type u} [CommRing R] [TopologicalSpace R] {Γ : Type w} [Group Γ] [TopologicalSpace Γ]
  {Q : Type v} [Group Q] [TopologicalSpace Q] {η : Γ →ₜ* Q} {d : ℕ}

section ToGL

variable {A : Type a} {B : Type b} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]

/-- For the trivial action on `GL_d`, crossed cocycles are homomorphisms to `GL_d(A)`. -/
private def crossedCocycleEquivGL :
    CrossedCocycle ((pointsAction (1 : Q →* Aut (coordinateHopfAlgebra R d)) A).comp
      (η : Γ →* Q)) ≃ (Γ →* GL (Fin d) A) :=
  (CrossedCocycle.mapEquiv (α' := 1) (pointsMulEquiv d) fun γ x ↦ by simp).trans
    CrossedCocycle.equivMonoidHom

omit [TopologicalSpace R] in
private theorem crossedCocycleEquivGL_apply (c : CrossedCocycle
    ((pointsAction (1 : Q →* Aut (coordinateHopfAlgebra R d)) A).comp (η : Γ →* Q))) (γ : Γ) :
    crossedCocycleEquivGL c γ = pointsMulEquiv d (c γ) :=
  (CrossedCocycle.equivMonoidHom_apply _ γ).trans (CrossedCocycle.mapEquiv_apply _ _ c γ)

/-- The homomorphism `Γ →* GL_d(A)` of an L-parameter for the trivial action on `GL_d`. -/
def toGL (φ : LParameter (1 : Q →* Aut (coordinateHopfAlgebra R d)) η A) : Γ →* GL (Fin d) A :=
  crossedCocycleEquivGL φ.toCrossedCocycle

@[simp]
theorem toGL_apply (φ : LParameter (1 : Q →* Aut (coordinateHopfAlgebra R d)) η A) (γ : Γ) :
    φ.toGL γ = pointsMulEquiv d (φ γ) :=
  crossedCocycleEquivGL_apply φ.toCrossedCocycle γ

/-- The homomorphism of the trivial L-parameter is trivial. -/
@[simp]
theorem toGL_one : (1 : LParameter (1 : Q →* Aut (coordinateHopfAlgebra R d)) η A).toGL = 1 :=
  MonoidHom.ext fun γ ↦ by simp

/-- The family of points of `GL_d` of the homomorphism `φ.toGL` is `φ`. -/
@[simp]
theorem toPoints_toGL (φ : LParameter (1 : Q →* Aut (coordinateHopfAlgebra R d)) η A) :
    ⇑(toPoints R φ.toGL) = φ :=
  funext fun γ ↦ by rw [toPoints_apply, toGL_apply, MulEquiv.symm_apply_apply]

/-- **L-parameters for `GL_d` with trivial action are condensed homomorphisms to `GL_d(A)`.** -/
def equivGL : LParameter (1 : Q →* Aut (coordinateHopfAlgebra R d)) η A ≃
    {ρ : Γ →* GL (Fin d) A //
      IsCondensedFamily (R := R) (H := coordinateHopfAlgebra R d) (A := A) (toPoints R ρ)} :=
  equivCrossedCocycle.trans <| crossedCocycleEquivGL.subtypeEquiv fun c ↦ by
    rw [show ⇑(toPoints R (crossedCocycleEquivGL c)) = c from funext fun γ ↦
      (toPoints_apply _ γ).trans <| by
        rw [crossedCocycleEquivGL_apply, MulEquiv.symm_apply_apply]]

@[simp]
theorem coe_equivGL_apply (φ : LParameter (1 : Q →* Aut (coordinateHopfAlgebra R d)) η A) :
    (equivGL φ).val = φ.toGL := by
  simp only [equivGL, Equiv.trans_apply, Equiv.subtypeEquiv_apply, coe_equivCrossedCocycle_apply,
    toGL]

@[simp]
theorem toGL_equivGL_symm (ρ : {ρ : Γ →* GL (Fin d) A //
      IsCondensedFamily (R := R) (H := coordinateHopfAlgebra R d) (A := A) (toPoints R ρ)}) :
    (equivGL (η := η) |>.symm ρ).toGL = ρ.val := by
  rw [← coe_equivGL_apply, Equiv.apply_symm_apply]

/-- The L-parameter of a condensed homomorphism `ρ` is the family of points of `ρ`. -/
@[simp]
theorem equivGL_symm_apply (ρ : {ρ : Γ →* GL (Fin d) A //
      IsCondensedFamily (R := R) (H := coordinateHopfAlgebra R d) (A := A) (toPoints R ρ)})
    (γ : Γ) : (equivGL (η := η)).symm ρ γ = toPoints R ρ.val γ := by
  rw [← toPoints_toGL, toGL_equivGL_symm]

/-- An L-parameter for `GL_d` with trivial action is determined by its homomorphism. -/
theorem toGL_injective : Function.Injective
    (toGL : LParameter (1 : Q →* Aut (coordinateHopfAlgebra R d)) η A → Γ →* GL (Fin d) A) :=
  fun φ ψ h ↦ equivGL.injective <| Subtype.ext <| by rw [coe_equivGL_apply, coe_equivGL_apply, h]

/-- Change of coefficients applies the homomorphism `f` to the entries of the matrices. -/
@[simp]
theorem toGL_map (f : A →ₐ[R] B)
    (φ : LParameter (1 : Q →* Aut (coordinateHopfAlgebra R d)) η A) :
    (φ.map f).toGL = (Matrix.GeneralLinearGroup.map (f : A →+* B)).comp φ.toGL :=
  MonoidHom.ext fun γ ↦ by
    rw [toGL_apply, map_apply, MonoidHom.comp_apply, toGL_apply, pointsMulEquiv_mapValue]

/-- Restriction of L-parameters is restriction of homomorphisms. -/
@[simp]
theorem toGL_comap {Δ : Type*} [Group Δ] [TopologicalSpace Δ] (f : Δ →ₜ* Γ)
    (φ : LParameter (1 : Q →* Aut (coordinateHopfAlgebra R d)) η A) :
    (φ.comap f).toGL = φ.toGL.comp (f : Δ →* Γ) :=
  MonoidHom.ext fun δ ↦ by simp

variable [IsTopologicalRing R] [DiscreteTopology Q]

/-- The gauge action is conjugation of homomorphisms. -/
@[simp]
theorem toGL_smul (g : WithConv (coordinateHopfAlgebra R d →ₐ[R] A))
    (φ : LParameter (1 : Q →* Aut (coordinateHopfAlgebra R d)) η A) :
    (g • φ).toGL = (MulAut.conj (pointsMulEquiv d g) : GL (Fin d) A →* GL (Fin d) A).comp φ.toGL :=
  MonoidHom.ext fun γ ↦ by
    rw [toGL_apply, smul_apply, pointsAction_one, _root_.one_apply, MulAut.one_apply,
      _root_.map_mul, _root_.map_mul, map_inv, MonoidHom.comp_apply, MonoidHom.coe_ofClass,
      MulAut.conj_apply, toGL_apply]

/-- Two L-parameters for `GL_d` with trivial action are gauge equivalent if and only if their
homomorphisms are conjugate. -/
theorem orbitRel_iff_monoidHomConjSetoid
    {φ ψ : LParameter (1 : Q →* Aut (coordinateHopfAlgebra R d)) η A} :
    MulAction.orbitRel (WithConv (coordinateHopfAlgebra R d →ₐ[R] A)) _ φ ψ ↔
      monoidHomConjSetoid Γ (GL (Fin d) A) φ.toGL ψ.toGL := by
  rw [Setoid.comm', MulAction.orbitRel_apply, MulAction.mem_orbit_iff, monoidHomConjSetoid_iff,
    (pointsMulEquiv (R := R) (A := A) d).surjective.exists]
  exact exists_congr fun g ↦ by
    rw [← toGL_injective.eq_iff, toGL_smul, MonoidHom.ext_iff]
    simp only [MonoidHom.comp_apply, MonoidHom.coe_ofClass, MulAut.conj_apply]

end ToGL

section Quotient

variable {Γ : Type w} [Group Γ] [TopologicalSpace Γ] [SeparatelyContinuousMul Γ]
  [WeaklyLocallyCompactSpace Γ] {N : Subgroup Γ} [N.Normal] {η : Γ ⧸ N →ₜ* Q} {A : Type*}
  [Field A] [Algebra R A]

/-- Restriction to a weakly locally compact group `Γ` is a bijection from the semisimple
L-parameters of `Γ / N` to the semisimple L-parameters of `Γ` that are trivial on `N`. -/
def semisimpleQuotientEquiv :
    {ψ : LParameter (1 : Q →* Aut (coordinateHopfAlgebra R d)) η A //
      (Representation.ofGL ψ.toGL).IsSemisimpleRepresentation} ≃
    {ψ : LParameter (1 : Q →* Aut (coordinateHopfAlgebra R d))
        (η.comp (QuotientTopGroup.mk N)) A // (∀ γ ∈ N, ψ γ = 1) ∧
      (Representation.ofGL ψ.toGL).IsSemisimpleRepresentation} :=
  (quotientEquiv.subtypeEquiv fun ψ ↦ by
    rw [coe_quotientEquiv, toGL_comap, Representation.ofGL_comp]
    exact (MonoidHom.isSemisimpleRepresentation_comp_surjective_iff _
      QuotientGroup.mk_surjective _).symm).trans (Equiv.subtypeSubtypeEquivSubtypeInter _ _)

@[simp]
theorem coe_semisimpleQuotientEquiv_apply
    (ψ : {ψ : LParameter (1 : Q →* Aut (coordinateHopfAlgebra R d)) η A //
      (Representation.ofGL ψ.toGL).IsSemisimpleRepresentation}) :
    (semisimpleQuotientEquiv ψ).val = ψ.val.comap (QuotientTopGroup.mk N) := by
  rw [semisimpleQuotientEquiv, Equiv.trans_apply, Equiv.subtypeSubtypeEquivSubtypeInter_apply_coe,
    Equiv.subtypeEquiv_apply, coe_quotientEquiv]

@[simp]
theorem coe_semisimpleQuotientEquiv_symm_apply
    (ψ : {ψ : LParameter (1 : Q →* Aut (coordinateHopfAlgebra R d))
        (η.comp (QuotientTopGroup.mk N)) A // (∀ γ ∈ N, ψ γ = 1) ∧
      (Representation.ofGL ψ.toGL).IsSemisimpleRepresentation}) :
    (semisimpleQuotientEquiv.symm ψ).val = quotientEquiv.symm ⟨ψ.val, ψ.property.1⟩ := by
  refine ((Equiv.symm_apply_eq _).2 <| Subtype.ext ?_).symm
  rw [coe_quotientEquiv, ← coe_semisimpleQuotientEquiv_apply, Equiv.apply_symm_apply]

end Quotient

section Semisimple

variable [IsTopologicalRing R] [DiscreteTopology Q] [ContinuousInv Γ]
  [ContinuousConstSMul Γᵐᵒᵖ Γ]

section CondensedFamily

variable {L : Type a} [Field L] [IsAlgClosed L] [CharZero L] [Algebra R L] [Small.{a} R]

/-- **Semisimple L-parameters up to gauge equivalence are condensed excursion families.** Here `L`
is an algebraically closed field of characteristic zero over the topological ring `R`, and the
discrete group `Q` acts trivially on `GL_d`. -/
def semisimpleClassEquiv :
    Quotient ((MulAction.orbitRel (WithConv (coordinateHopfAlgebra R d →ₐ[R] L))
        (LParameter (1 : Q →* Aut (coordinateHopfAlgebra R d)) η L)).comap
      (Subtype.val : {φ : LParameter (1 : Q →* Aut (coordinateHopfAlgebra R d)) η L //
        (Representation.ofGL φ.toGL).IsSemisimpleRepresentation} → _)) ≃
      {Θ : ExcursionFamily (pointsFunctor (R := R) (H := coordinateHopfAlgebra R d) :
          CommAlgCat.{a} R ⥤ _)
        (fun _ ↦ (1 : Q →* MulAut _)) (map_one_apply _) (η : Γ →* Q) L // Θ.IsCondensed} :=
  (Quotient.congr (((equivGL (R := R) (A := L) (η := η)).subtypeEquiv
    (p := fun φ : LParameter (1 : Q →* Aut (coordinateHopfAlgebra R d)) η L ↦
      (Representation.ofGL φ.toGL).IsSemisimpleRepresentation)
    (q := fun ρ ↦ (Representation.ofGL ρ.val).IsSemisimpleRepresentation) fun φ ↦ by
      rw [coe_equivGL_apply]).trans
    ((Equiv.subtypeSubtypeEquivSubtypeInter
      (fun ρ : Γ →* GL (Fin d) L ↦ IsCondensedFamily (R := R) (H := coordinateHopfAlgebra R d)
        (A := L) (toPoints R ρ))
      fun ρ ↦ (Representation.ofGL ρ).IsSemisimpleRepresentation).trans
      (Equiv.subtypeEquivRight fun _ ↦ and_comm))) fun φ ψ ↦
        orbitRel_iff_monoidHomConjSetoid.trans <| by
          simp only [Setoid.comap_rel, Equiv.trans_apply, Equiv.subtypeEquiv_apply,
            Equiv.subtypeSubtypeEquivSubtypeInter_apply_coe, Equiv.subtypeEquivRight_apply_coe,
            coe_equivGL_apply]).trans
    (condensedSemisimpleClassEquiv ((IsLocallyConstant.iff_continuous _).2 η.continuous))

/-- The excursion family of the class of `φ` is the family of the evaluation at `φ`. -/
@[simp]
theorem semisimpleClassEquiv_mk
    (φ : {φ : LParameter (1 : Q →* Aut (coordinateHopfAlgebra R d)) η L //
      (Representation.ofGL φ.toGL).IsSemisimpleRepresentation}) :
    (semisimpleClassEquiv (Quotient.mk _ φ)).val =
      ExcursionFamily.homEquiv (evalInvariantWord R (η : Γ →* Q) φ.val.toGL) := by
  rw [semisimpleClassEquiv, Equiv.trans_apply, Quotient.congr_mk, condensedSemisimpleClassEquiv_mk]
  simp only [Equiv.trans_apply, Equiv.subtypeEquiv_apply,
    Equiv.subtypeSubtypeEquivSubtypeInter_apply_coe, Equiv.subtypeEquivRight_apply_coe,
    coe_equivGL_apply]

end CondensedFamily

variable {L : Type u} [Field L] [IsAlgClosed L] [CharZero L] [Algebra R L]
  [CompactSpace R] [T2Space R] [IsNoetherianRing R] [WeaklyLocallyCompactSpace Γ]
  {D : Type x} [Group D] [Group.FG D] {i : D →* Γ}

/-- **Semisimple L-parameters up to gauge equivalence are points of the coarse quotient.** Let `R`
be a noetherian profinite ring, let `L` be an algebraically closed field of characteristic zero over
`R`, and let `D` be a finitely generated group that is a discretization of the weakly locally
compact group `Γ`. Classes of semisimple L-parameters with values in `GL_d(L)` correspond to the
homomorphisms to `L` from the ring of invariant functions on the homomorphisms from `D` to `GL_d`.
-/
def semisimpleClassEquivCocycleInvariants
    (h : CrossedCocycle.IsDiscretization (H := coordinateHopfAlgebra R d) (k := R)
      (fun _ ↦ (1 : Q →* MulAut _)) (η : Γ →* Q) i) :
    Quotient ((MulAction.orbitRel (WithConv (coordinateHopfAlgebra R d →ₐ[R] L))
        (LParameter (1 : Q →* Aut (coordinateHopfAlgebra R d)) η L)).comap
      (Subtype.val : {φ : LParameter (1 : Q →* Aut (coordinateHopfAlgebra R d)) η L //
        (Representation.ofGL φ.toGL).IsSemisimpleRepresentation} → _)) ≃
      (cocycleInvariants (pointsFunctor (R := R) (H := coordinateHopfAlgebra R d))
        (fun _ ↦ (1 : Q →* MulAut _)) (map_one_apply _) ((η : Γ →* Q).comp i) →ₐ[R] L) :=
  semisimpleClassEquiv.trans <|
    condensedEquivCocycleInvariants h ((IsLocallyConstant.iff_continuous _).2 η.continuous)

/-- The point of the coarse quotient of the class of `φ` is the evaluation of invariant functions at
the restriction of the homomorphism of `φ` to `D`, as a crossed cocycle for the trivial action. -/
@[simp]
theorem semisimpleClassEquivCocycleInvariants_mk_apply
    (h : CrossedCocycle.IsDiscretization (H := coordinateHopfAlgebra R d) (k := R)
      (fun _ ↦ (1 : Q →* MulAut _)) (η : Γ →* Q) i)
    (φ : {φ : LParameter (1 : Q →* Aut (coordinateHopfAlgebra R d)) η L //
      (Representation.ofGL φ.toGL).IsSemisimpleRepresentation})
    (F : cocycleInvariants (pointsFunctor (R := R) (H := coordinateHopfAlgebra R d))
      (fun _ ↦ (1 : Q →* MulAut _)) (map_one_apply _) ((η : Γ →* Q).comp i)) :
    semisimpleClassEquivCocycleInvariants h (Quotient.mk _ φ) F =
      F.val (.of R L) (.ofMonoidHom (toPoints R (φ.val.toGL.comp i)) fun _ _ ↦ rfl) := by
  rw [semisimpleClassEquivCocycleInvariants, Equiv.trans_apply]
  refine (condensedEquivCocycleInvariants_apply_of_eq_ofCocycle h _
    ((semisimpleClassEquiv_mk φ).trans φ.val.toGL.homEquiv_evalInvariantWord) F).trans
      (congrArg _ (CrossedCocycle.ext fun x ↦ ?_))
  simp only [CrossedCocycle.comapOfEq_apply, CrossedCocycle.ofMonoidHom_apply, toPoints_comp,
    MonoidHom.comp_apply]
  -- `exact`, because the action of `Γ` through `η` is trivial only after unfolding.
  exact CrossedCocycle.ofMonoidHom_apply ..

end Semisimple

end TauCeti.LParameter
