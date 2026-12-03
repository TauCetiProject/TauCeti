/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.End
public import Mathlib.GroupTheory.Solvable
public import TauCeti.RingTheory.Deformation.FramedLift
public import TauCeti.RingTheory.Deformation.Restriction
public import TauCeti.RingTheory.Deformation.Twist
public import TauCeti.RingTheory.Ideal.PrincipalUnitGroup
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.NonzeroTrace

/-!
# Twisting actions on framed deformations

A character of a locally constant quotient of the source group with values in the principal units
of an Artinian coefficient algebra twists a framed lift by twisting its representation and
leaving its frames in place. The twist commutes with simultaneous strict conjugation, so it
defines a permutation of framed deformation classes. It preserves the framed restrictions along
local group maps killed by the quotient. The determinant changes by the rank-th power of the
character, so characters killed by that power preserve the fixed-determinant locus.

In rank two, a nonsolvable residual image forces this action to be free for a surjective quotient
map. The matrix-level input is `MonoidHom.eq_one_of_forall_smul_eq_conj`.

## Main definitions and results

* `FramedLift.twist` and `FramedStrictClass.twist` twist framed lifts and their strict classes.
* `FramedStrictClass.twistAction` is the action of principal-unit-valued characters of a quotient.
* `StrictClass.twist_eq_self_iff` and `FramedStrictClass.twistAction_apply_eq_self_iff` give
  trivial stabilizers for rank-two deformations with nonsolvable residual image.

## References

* C. Khare and J.-P. Wintenberger, *Serre's modularity conjecture (II)*, Invent. Math. 178 (2009),
  §§5.1–5.2 and Lemma 5.1.
-/

public section

open CategoryTheory IsLocalRing Matrix

universe t

namespace TauCeti.Deformation

variable {Λ k : Type*} [CommRing Λ] [Field k] [Algebra Λ k]
  {n : Type*} [Fintype n] [DecidableEq n] {G : Type*} [Monoid G] [TopologicalSpace G]
  {T T' : Type t} {A B : ArtinLocalAlg Λ k}
  {ρbar ρbar' ρbar'' : G →* GL n k}

namespace ArtinLocalAlg

/-- The principal units of an Artinian coefficient algebra are the units reducing to one. -/
theorem mem_principalUnitGroup_maximalIdeal_iff {u : A.obj.leftˣ} :
    u ∈ (maximalIdeal A.obj.left).principalUnitGroup ↔
      Units.map (A.augmentation : A.obj.left →* k) u = 1 := by
  rw [← A.ker_augmentation]
  exact (SetLike.ext_iff.mp
    (Ideal.principalUnitGroup_ker (A.augmentation : A.obj.left →+* k)) u).trans MonoidHom.mem_ker

/-- A morphism of coefficient algebras sends principal units to principal units. -/
def principalUnitMap (f : A ⟶ B) :
    (maximalIdeal A.obj.left).principalUnitGroup →* (maximalIdeal B.obj.left).principalUnitGroup :=
  ((Units.map f.hom.left.hom).comp (maximalIdeal A.obj.left).principalUnitGroup.subtype).codRestrict
    _ fun u ↦ by
      rw [mem_principalUnitGroup_maximalIdeal_iff]
      apply Units.ext
      simpa using congrArg Units.val (mem_principalUnitGroup_maximalIdeal_iff.mp u.property)

@[simp]
theorem coe_principalUnitMap_apply (f : A ⟶ B) (u : (maximalIdeal A.obj.left).principalUnitGroup) :
    (principalUnitMap f u : B.obj.leftˣ) =
      Units.map (f.hom.left.hom : A.obj.left →* B.obj.left) (u : A.obj.leftˣ) :=
  (rfl)

end ArtinLocalAlg

variable {μ ν : G →* A.obj.leftˣ} {μ' : G →* B.obj.leftˣ}
  {hμ : IsLocallyConstant μ} {hν : IsLocallyConstant ν} {hνμ : IsLocallyConstant (ν * μ)}
  {hμ' : IsLocallyConstant μ'}
  {h : ((Units.map (A.augmentation : A.obj.left →* k)).comp μ).charTwist ρbar = ρbar'}
  {h' : ((Units.map (A.augmentation : A.obj.left →* k)).comp ν).charTwist ρbar' = ρbar''}
  {h'' : ((Units.map (A.augmentation : A.obj.left →* k)).comp (ν * μ)).charTwist ρbar = ρbar''}
  {hB : ((Units.map (B.augmentation : B.obj.left →* k)).comp μ').charTwist ρbar = ρbar'}

namespace FramedLift

/-- Twist the representation in a framed lift, keeping all frames. -/
def twist (μ : G →* A.obj.leftˣ) (hμ : IsLocallyConstant μ)
    (h : ((Units.map (A.augmentation : A.obj.left →* k)).comp μ).charTwist ρbar = ρbar')
    (x : FramedLift ρbar T A) : FramedLift ρbar' T A :=
  ⟨Lift.twist μ hμ h x.toLift, x.frame⟩

@[simp]
theorem toLift_twist (x : FramedLift ρbar T A) :
    (x.twist μ hμ h).toLift = Lift.twist μ hμ h x.toLift :=
  (rfl)

@[simp]
theorem frame_twist (x : FramedLift ρbar T A) (t : T) :
    (x.twist μ hμ h).frame t = x.frame t :=
  (rfl)

@[simp]
theorem twist_one {h₁ : IsLocallyConstant (1 : G →* A.obj.leftˣ)}
    {hρ : ((Units.map (A.augmentation : A.obj.left →* k)).comp 1).charTwist ρbar = ρbar}
    (x : FramedLift ρbar T A) : x.twist 1 h₁ hρ = x :=
  FramedLift.ext (by simp) (funext fun _ ↦ frame_twist x _)

/-- Two successive twists are the twist by the product character. -/
theorem twist_twist (x : FramedLift ρbar T A) :
    (x.twist μ hμ h).twist ν hν h' = x.twist (ν * μ) hνμ h'' :=
  FramedLift.ext (Lift.twist_twist μ ν hμ hν hνμ h h' h'' _) (funext fun t ↦ by simp)

/-- Twisting commutes with simultaneous strict conjugation of the lift and frames. -/
theorem twist_smul (b : A.strictKernel n) (x : FramedLift ρbar T A) :
    (b • x).twist μ hμ h = b • x.twist μ hμ h :=
  FramedLift.ext (Lift.twist_smul μ hμ h b _) (funext fun t ↦ by simp)

/-- Pushforward commutes with twisting, with the character pushed forward as well. -/
theorem map_twist (f : A ⟶ B) (hf : (Units.map f.hom.left.hom).comp μ = μ')
    (x : FramedLift ρbar T A) :
    map f (x.twist μ hμ h) = (map f x).twist μ' hμ' hB :=
  FramedLift.ext (by simpa using Lift.map_twist f μ hμ h hμ' hB hf x.toLift)
    (funext fun t ↦ by simp)

/-- Reindexing the frames commutes with twisting the representation. -/
theorem comapFrame_twist (e : T' → T) (x : FramedLift ρbar T A) :
    (x.twist μ hμ h).comapFrame e = (x.comapFrame e).twist μ hμ h :=
  FramedLift.ext (by simp) (funext fun t ↦ by simp)

end FramedLift

namespace FramedStrictClass

/-- Twist a framed deformation by twisting the representation in any representative. -/
def twist (μ : G →* A.obj.leftˣ) (hμ : IsLocallyConstant μ)
    (h : ((Units.map (A.augmentation : A.obj.left →* k)).comp μ).charTwist ρbar = ρbar') :
    FramedStrictClass ρbar T A → FramedStrictClass ρbar' T A :=
  lift (fun x ↦ mk (x.twist μ hμ h)) fun b x ↦ by rw [FramedLift.twist_smul, mk_smul]

@[simp]
theorem twist_mk (x : FramedLift ρbar T A) : twist μ hμ h (mk x) = mk (x.twist μ hμ h) :=
  lift_mk _ _ x

@[simp]
theorem twist_one {h₁ : IsLocallyConstant (1 : G →* A.obj.leftˣ)}
    {hρ : ((Units.map (A.augmentation : A.obj.left →* k)).comp 1).charTwist ρbar = ρbar}
    (c : FramedStrictClass ρbar T A) : twist 1 h₁ hρ c = c := by
  obtain ⟨x, rfl⟩ := mk_surjective c
  simp

/-- Successive twists of a framed deformation multiply their twisting characters. -/
theorem twist_twist (c : FramedStrictClass ρbar T A) :
    twist ν hν h' (twist μ hμ h c) = twist (ν * μ) hνμ h'' c := by
  obtain ⟨x, rfl⟩ := mk_surjective c
  simp only [twist_mk]
  exact congrArg mk (FramedLift.twist_twist x)

/-- Pushforward commutes with twisting, with the character pushed forward as well. -/
theorem map_twist (f : A ⟶ B) (hf : (Units.map f.hom.left.hom).comp μ = μ')
    (c : FramedStrictClass ρbar T A) :
    map f (twist μ hμ h c) = twist μ' hμ' hB (map f c) := by
  obtain ⟨x, rfl⟩ := mk_surjective c
  simp only [twist_mk, map_mk]
  exact congrArg mk (FramedLift.map_twist f hf x)

/-- Reindexing the frames commutes with twisting the representation. -/
theorem comapFrame_twist (e : T' → T) (c : FramedStrictClass ρbar T A) :
    (twist μ hμ h c).comapFrame e = twist μ hμ h (c.comapFrame e) := by
  obtain ⟨x, rfl⟩ := mk_surjective c
  simp only [twist_mk, comapFrame_mk, FramedLift.comapFrame_twist]

/-- Forgetting the frames of a twisted deformation gives the twist of the unframed class. -/
theorem forgetFraming_twist (c : FramedStrictClass ρbar T A) :
    (twist μ hμ h c).forgetFraming = StrictClass.twist μ hμ h c.forgetFraming := by
  obtain ⟨x, rfl⟩ := mk_surjective c
  simp

end FramedStrictClass

section Quotient

variable {Q : Type*} [Monoid Q]

private def pullbackCharacter (A : ArtinLocalAlg Λ k) (q : G →* Q) :
    (Q →* (maximalIdeal A.obj.left).principalUnitGroup) →* G →* A.obj.leftˣ :=
  (MonoidHom.compHom (maximalIdeal A.obj.left).principalUnitGroup.subtype).comp (q.compHom')

omit [TopologicalSpace G] in
private theorem pullbackCharacter_apply (q : G →* Q)
    (χ : Q →* (maximalIdeal A.obj.left).principalUnitGroup) (g : G) :
    pullbackCharacter A q χ g = (χ (q g) : A.obj.leftˣ) :=
  rfl

private theorem isLocallyConstant_pullbackCharacter {q : G →* Q} (hq : IsLocallyConstant q)
    (χ : Q →* (maximalIdeal A.obj.left).principalUnitGroup) :
    IsLocallyConstant (pullbackCharacter A q χ) := by
  rw [show (pullbackCharacter A q χ : G → A.obj.leftˣ) =
    (fun z ↦ (χ z : A.obj.leftˣ)) ∘ q from funext (pullbackCharacter_apply q χ)]
  exact hq.comp _

omit [TopologicalSpace G] in
private theorem charTwist_pullback_residual_eq (q : G →* Q)
    (χ : Q →* (maximalIdeal A.obj.left).principalUnitGroup) :
    ((Units.map (A.augmentation : A.obj.left →* k)).comp
      (pullbackCharacter A q χ)).charTwist ρbar = ρbar := by
  have hχ : (Units.map (A.augmentation : A.obj.left →* k)).comp
      (pullbackCharacter A q χ) = 1 :=
    MonoidHom.ext fun g ↦ by
      simpa only [MonoidHom.comp_apply, pullbackCharacter_apply, MonoidHom.one_apply]
        using ArtinLocalAlg.mem_principalUnitGroup_maximalIdeal_iff.mp (χ (q g)).property
  rw [hχ, MonoidHom.charTwist_one]

namespace FramedLift

/-- Twist a framed lift by a principal-unit-valued character pulled back from a locally constant
quotient of the source group. -/
def twistOfQuotient {q : G →* Q} (hq : IsLocallyConstant q)
    (χ : Q →* (maximalIdeal A.obj.left).principalUnitGroup)
    (x : FramedLift ρbar T A) : FramedLift ρbar T A :=
  x.twist _ (isLocallyConstant_pullbackCharacter hq χ) (charTwist_pullback_residual_eq q χ)

@[simp]
theorem toLift_twistOfQuotient_apply {q : G →* Q} (hq : IsLocallyConstant q)
    (χ : Q →* (maximalIdeal A.obj.left).principalUnitGroup) (x : FramedLift ρbar T A) (g : G) :
    (x.twistOfQuotient hq χ).toLift g =
      GeneralLinearGroup.scalar n (χ (q g) : A.obj.leftˣ) * x.toLift g := by
  simp [twistOfQuotient, pullbackCharacter_apply]

@[simp]
theorem frame_twistOfQuotient {q : G →* Q} (hq : IsLocallyConstant q)
    (χ : Q →* (maximalIdeal A.obj.left).principalUnitGroup) (x : FramedLift ρbar T A) (t : T) :
    (x.twistOfQuotient hq χ).frame t = x.frame t :=
  (rfl)

/-- A character pulled back from a quotient that kills the local group leaves its framed
restriction unchanged. -/
theorem framedRestrict_twistOfQuotient {H : Type*} [Monoid H] [TopologicalSpace H]
    {q : G →* Q} (hq : IsLocallyConstant q)
    (χ : Q →* (maximalIdeal A.obj.left).principalUnitGroup) (ι : H →ₜ* G)
    (hι : q.comp (ι : H →* G) = 1) (x : FramedLift ρbar T A) (t : T) :
    (x.twistOfQuotient hq χ).toLift.framedRestrict ι ((x.twistOfQuotient hq χ).frame t) =
      x.toLift.framedRestrict ι (x.frame t) := by
  have h (g : H) : q (ι g) = 1 := DFunLike.congr_fun hι g
  exact Lift.ext fun g ↦ by simp [h g]

/-- Twisting a framed lift multiplies its determinant by the rank-th power of the pulled-back
character. -/
theorem det_toLift_twistOfQuotient_apply {q : G →* Q} (hq : IsLocallyConstant q)
    (χ : Q →* (maximalIdeal A.obj.left).principalUnitGroup)
    (x : FramedLift ρbar T A) (g : G) :
    GeneralLinearGroup.det ((x.twistOfQuotient hq χ).toLift g) =
      (χ (q g) : A.obj.leftˣ) ^ Fintype.card n * GeneralLinearGroup.det (x.toLift g) := by
  simp

/-- Pushforward of a framed lift commutes with twisting if the character is pushed forward too. -/
theorem map_twistOfQuotient (f : A ⟶ B) {q : G →* Q} (hq : IsLocallyConstant q)
    (χ : Q →* (maximalIdeal A.obj.left).principalUnitGroup) (x : FramedLift ρbar T A) :
    (x.twistOfQuotient hq χ).map f =
      (x.map f).twistOfQuotient hq ((ArtinLocalAlg.principalUnitMap f).comp χ) := by
  unfold twistOfQuotient
  apply map_twist
  ext g
  simp [pullbackCharacter_apply]

end FramedLift

namespace FramedStrictClass

private def twistEndHom (q : G →* Q) (hq : IsLocallyConstant q) :
    (Q →* (maximalIdeal A.obj.left).principalUnitGroup) →*
      Function.End (FramedStrictClass ρbar T A) where
  toFun χ := twist _ (isLocallyConstant_pullbackCharacter hq χ) (charTwist_pullback_residual_eq q χ)
  map_one' := funext fun c ↦ by
    have aux (η : G →* A.obj.leftˣ) (hc : IsLocallyConstant η)
        (hr : ((Units.map (A.augmentation : A.obj.left →* k)).comp η).charTwist ρbar = ρbar)
        (he : η = 1) : twist η hc hr c = c := by
      subst η
      exact twist_one c
    exact aux _ _ _ (map_one (pullbackCharacter A q))
  map_mul' χ ψ := funext fun c ↦ by
    have aux (η : G →* A.obj.leftˣ) (hc : IsLocallyConstant η)
        (hr : ((Units.map (A.augmentation : A.obj.left →* k)).comp η).charTwist ρbar = ρbar)
        (he : η = pullbackCharacter A q χ * pullbackCharacter A q ψ) :
        twist η hc hr c =
          twist _ (isLocallyConstant_pullbackCharacter hq χ) (charTwist_pullback_residual_eq q χ)
            (twist _ (isLocallyConstant_pullbackCharacter hq ψ)
              (charTwist_pullback_residual_eq q ψ) c) := by
      subst η
      exact (twist_twist c).symm
    exact aux _ _ _ (map_mul (pullbackCharacter A q) χ ψ)

/-- Characters of a locally constant quotient `q` with values in the principal units act on
framed deformations by twisting the representation with their pullbacks along `q`. -/
def twistAction (q : G →* Q) (hq : IsLocallyConstant q) :
    (Q →* (maximalIdeal A.obj.left).principalUnitGroup) →*
      Equiv.Perm (FramedStrictClass ρbar T A) :=
  (twistEndHom q hq).toHomPerm

/-- The action on a class is represented by the twist of any framed lift in that class. -/
@[simp]
theorem twistAction_mk {q : G →* Q} (hq : IsLocallyConstant q)
    (χ : Q →* (maximalIdeal A.obj.left).principalUnitGroup) (x : FramedLift ρbar T A) :
    twistAction q hq χ (mk x) = mk (x.twistOfQuotient hq χ) :=
  twist_mk x

/-- The quotient-character action commutes with pushforward of coefficients. -/
theorem map_twistAction (f : A ⟶ B) {q : G →* Q} (hq : IsLocallyConstant q)
    (χ : Q →* (maximalIdeal A.obj.left).principalUnitGroup)
    (c : FramedStrictClass ρbar T A) :
    map f (twistAction q hq χ c) =
      twistAction q hq ((ArtinLocalAlg.principalUnitMap f).comp χ) (map f c) := by
  obtain ⟨x, rfl⟩ := mk_surjective c
  simp only [twistAction_mk, map_mk, FramedLift.map_twistOfQuotient]

/-- Twisting commutes with reindexing the frames. -/
theorem comapFrame_twistAction (e : T' → T) {q : G →* Q} (hq : IsLocallyConstant q)
    (χ : Q →* (maximalIdeal A.obj.left).principalUnitGroup) (c : FramedStrictClass ρbar T A) :
    (twistAction q hq χ c).comapFrame e = twistAction q hq χ (c.comapFrame e) :=
  comapFrame_twist e c

/-- Characters whose rank-th power is trivial preserve the global fixed-determinant locus. -/
theorem twistAction_mem_fixedDet_iff {q : G →* Q} (hq : IsLocallyConstant q)
    (χ : Q →* (maximalIdeal A.obj.left).principalUnitGroup) (hχ : χ ^ Fintype.card n = 1)
    (δ : G →* Λˣ) (c : FramedStrictClass ρbar T A) :
    (twistAction q hq χ c).forgetFraming ∈ (fixedDetStrictClassFunctor Λ ρbar δ).obj A ↔
      c.forgetFraming ∈ (fixedDetStrictClassFunctor Λ ρbar δ).obj A := by
  obtain ⟨x, rfl⟩ := mk_surjective c
  simp only [twistAction_mk, forgetFraming_mk,
    StrictClass.mk_mem_fixedDetStrictClassFunctor_obj_iff,
    mem_fixedDetLifts_iff, FramedLift.det_toLift_twistOfQuotient_apply]
  have h (g : G) : (χ (q g) : A.obj.leftˣ) ^ Fintype.card n = 1 := by
    simpa using congrArg (fun η : Q →* (maximalIdeal A.obj.left).principalUnitGroup ↦
      (η (q g) : A.obj.leftˣ)) hχ
  simp [h]

end FramedStrictClass

end Quotient

section RankTwo

variable {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
  {rbar : Γ →* GL (Fin 2) k}

/-- Nonsolvability of the specified reduction implies nonsolvability for the canonical residue
map used by the matrix self-twist theorem. -/
private theorem not_isSolvable_residue_range (ρ : Lift rbar A)
    (hr : ¬ Group.IsSolvable rbar.range) :
    ¬ Group.IsSolvable
      ((GeneralLinearGroup.map (residue A.obj.left)).comp ρ.toMonoidHom).range := by
  intro h
  let f : ResidueField A.obj.left →+* k :=
    Ideal.Quotient.lift (maximalIdeal A.obj.left) A.augmentation.toRingHom
      fun _ hx ↦ ArtinLocalAlg.augmentation_eq_zero_iff.mpr hx
  let r := (GeneralLinearGroup.map (residue A.obj.left)).comp ρ.toMonoidHom
  have hf : f.comp (residue A.obj.left) = A.augmentation.toRingHom :=
    RingHom.ext fun _ ↦ rfl
  have heq : (GeneralLinearGroup.map f).comp r = rbar := by
    dsimp only [r]
    rw [← MonoidHom.comp_assoc, ← GeneralLinearGroup.map_comp, hf]
    exact ρ.map_augmentation_comp'
  apply hr
  rw [← heq, MonoidHom.range_comp]
  exact Group.isSolvable_of_surjective (MonoidHom.subgroupMap_surjective _ r.range)

/-- A twist fixing a rank-two strict deformation with nonsolvable residual image is trivial. -/
theorem StrictClass.twist_eq_self_iff {χ : Γ →* A.obj.leftˣ} (hc : IsLocallyConstant χ)
    (he : ((Units.map (A.augmentation : A.obj.left →* k)).comp χ).charTwist rbar = rbar)
    (hr : ¬ Group.IsSolvable rbar.range) (c : StrictClass rbar A) :
    StrictClass.twist χ hc he c = c ↔ χ = 1 := by
  constructor
  · obtain ⟨ρ, rfl⟩ := StrictClass.mk_surjective c
    rw [StrictClass.twist_mk]
    intro hfix
    obtain ⟨b, hb⟩ := StrictClass.mk_eq_mk_iff.mp hfix.symm
    apply χ.eq_one_of_forall_smul_eq_conj ρ.toMonoidHom (not_isSolvable_residue_range ρ hr) b
    intro g
    have hg := congrArg (fun σ : Lift rbar A ↦ (σ g : Matrix (Fin 2) (Fin 2) A.obj.left)) hb
    rw [← χ.coe_charTwist_apply ρ.toMonoidHom g]
    simpa only [Lift.twist_apply, Lift.smul_apply, MonoidHom.charTwist_apply, Lift.coe_toMonoidHom]
      using hg.symm
  · rintro rfl
    exact StrictClass.twist_one hc he c

/-- For a surjective quotient and nonsolvable residual image in rank two, the action of
quotient characters on framed deformation classes has trivial stabilizers. -/
theorem FramedStrictClass.twistAction_apply_eq_self_iff {Q : Type*} [Monoid Q]
    {q : Γ →* Q} (hq : IsLocallyConstant q) (hs : Function.Surjective q)
    (hr : ¬ Group.IsSolvable rbar.range) (χ : Q →* (maximalIdeal A.obj.left).principalUnitGroup)
    (c : FramedStrictClass rbar T A) :
    FramedStrictClass.twistAction q hq χ c = c ↔ χ = 1 := by
  constructor
  · intro hfix
    have hforget : StrictClass.twist (pullbackCharacter A q χ)
        (isLocallyConstant_pullbackCharacter hq χ) (charTwist_pullback_residual_eq q χ)
        c.forgetFraming = c.forgetFraming := by
      rw [← FramedStrictClass.forgetFraming_twist]
      exact congrArg FramedStrictClass.forgetFraming hfix
    have hχ := (StrictClass.twist_eq_self_iff _ _ hr _).mp hforget
    exact MonoidHom.ext fun z ↦ by
      obtain ⟨g, rfl⟩ := hs z
      apply Subtype.ext
      simpa only [pullbackCharacter_apply, MonoidHom.one_apply, Subgroup.coe_one]
        using DFunLike.congr_fun hχ g
  · rintro rfl
    rw [map_one, Equiv.Perm.one_apply]

end RankTwo

end TauCeti.Deformation
