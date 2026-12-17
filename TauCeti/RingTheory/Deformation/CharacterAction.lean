/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.End
public import TauCeti.RingTheory.Deformation.Framed.Lift
public import TauCeti.RingTheory.Deformation.Restriction
public import TauCeti.RingTheory.Deformation.Twist
public import TauCeti.RingTheory.Ideal.PrincipalUnitGroup
import Mathlib.RingTheory.LocalRing.RingHom.Basic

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
* `pullbackCharacter` pulls principal-unit-valued characters back along the quotient.
* `FramedStrictClass.twistAction` is the action of those characters on framed classes.
  `FramedStrictClass.twistAction_apply` computes the action on a class, and
  `FramedStrictClass.forgetFraming_twistAction` relates it to unframed twisting.
* `FramedStrictClass.twistAction_apply_eq_self_iff` gives trivial stabilizers in rank two
  for nonsolvable residual image.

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
  FramedLift.ext (by
    simpa only [toLift_twist] using Lift.twist_twist μ ν hμ hν hνμ h h' h'' x.toLift)
    (funext fun t ↦ by simp)

/-- Twisting commutes with simultaneous strict conjugation of the lift and frames. -/
theorem twist_smul (b : A.strictKernel n) (x : FramedLift ρbar T A) :
    (b • x).twist μ hμ h = b • x.twist μ hμ h :=
  FramedLift.ext (by
    simpa only [toLift_twist, toLift_smul] using Lift.twist_smul μ hμ h b x.toLift)
    (funext fun t ↦ by simp)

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

/-- Equal characters give equal twists of a framed strict class. -/
theorem twist_congr {η : G →* A.obj.leftˣ} (he : μ = η)
    {hc' : IsLocallyConstant η}
    {hr' : ((Units.map (A.augmentation : A.obj.left →* k)).comp η).charTwist ρbar = ρbar'}
    (c : FramedStrictClass ρbar T A) : twist μ hμ h c = twist η hc' hr' c := by
  subst η
  rfl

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
@[simp]
theorem forgetFraming_twist (c : FramedStrictClass ρbar T A) :
    (twist μ hμ h c).forgetFraming = StrictClass.twist μ hμ h c.forgetFraming := by
  obtain ⟨x, rfl⟩ := mk_surjective c
  simp

end FramedStrictClass

section Quotient

variable {Q : Type*} [Monoid Q]

/-- Pull a principal-unit-valued character back along `q` and view it as a units-valued
character of the source. -/
def pullbackCharacter (A : ArtinLocalAlg Λ k) (q : G →* Q) :
    (Q →* (maximalIdeal A.obj.left).principalUnitGroup) →* G →* A.obj.leftˣ :=
  (MonoidHom.compHom (maximalIdeal A.obj.left).principalUnitGroup.subtype).comp (q.compHom')

omit [TopologicalSpace G] in
@[simp]
theorem pullbackCharacter_apply (q : G →* Q)
    (χ : Q →* (maximalIdeal A.obj.left).principalUnitGroup) (g : G) :
    pullbackCharacter A q χ g = (χ (q g) : A.obj.leftˣ) :=
  (rfl)

/-- Pullback along a locally constant quotient gives a locally constant character. -/
theorem isLocallyConstant_pullbackCharacter {q : G →* Q} (hq : IsLocallyConstant q)
    (χ : Q →* (maximalIdeal A.obj.left).principalUnitGroup) :
    IsLocallyConstant (pullbackCharacter A q χ) := by
  -- The application law expresses the pulled-back character as a function composition.
  have hcomp : ⇑(pullbackCharacter A q χ) = (fun z ↦ (χ z : A.obj.leftˣ)) ∘ q :=
    funext (pullbackCharacter_apply q χ)
  rw [hcomp]
  exact hq.comp _

omit [TopologicalSpace G] in
/-- A pulled-back principal-unit character acts trivially on the residual representation. -/
theorem charTwist_pullbackCharacter_eq (q : G →* Q)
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
  x.twist _ (isLocallyConstant_pullbackCharacter hq χ) (charTwist_pullbackCharacter_eq q χ)

@[simp]
theorem toLift_twistOfQuotient_apply {q : G →* Q} (hq : IsLocallyConstant q)
    (χ : Q →* (maximalIdeal A.obj.left).principalUnitGroup) (x : FramedLift ρbar T A) (g : G) :
    (x.twistOfQuotient hq χ).toLift g =
      GeneralLinearGroup.scalar n (χ (q g) : A.obj.leftˣ) * x.toLift g := by
  simp [twistOfQuotient]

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

/-- Pushforward of a framed lift commutes with twisting if the character is pushed forward too. -/
theorem map_twistOfQuotient (f : A ⟶ B) {q : G →* Q} (hq : IsLocallyConstant q)
    (χ : Q →* (maximalIdeal A.obj.left).principalUnitGroup) (x : FramedLift ρbar T A) :
    (x.twistOfQuotient hq χ).map f =
      (x.map f).twistOfQuotient hq ((Ideal.principalUnitGroupMap f.hom.left.hom
        (maximalIdeal_comap (f.hom.left.hom : A.obj.left →+* B.obj.left)).ge).comp χ) := by
  unfold twistOfQuotient
  apply map_twist
  ext g
  simp

end FramedLift

namespace FramedStrictClass

private def twistEndHom (q : G →* Q) (hq : IsLocallyConstant q) :
    (Q →* (maximalIdeal A.obj.left).principalUnitGroup) →*
      Function.End (FramedStrictClass ρbar T A) where
  toFun χ := twist _ (isLocallyConstant_pullbackCharacter hq χ) (charTwist_pullbackCharacter_eq q χ)
  map_one' := funext fun c ↦
    (twist_congr (map_one (pullbackCharacter A q))
      (hc' := IsLocallyConstant.one) (hr' := by simp) c).trans (twist_one c)
  map_mul' χ ψ := funext fun c ↦ by
    have e := map_mul (pullbackCharacter A q) χ ψ
    exact (twist_congr e (hc' := e ▸ isLocallyConstant_pullbackCharacter hq (χ * ψ))
      (hr' := e ▸ charTwist_pullbackCharacter_eq q (χ * ψ)) c).trans (twist_twist c).symm

/-- Characters of a locally constant quotient `q` with values in the principal units act on
framed deformations by twisting the representation with their pullbacks along `q`. -/
def twistAction (q : G →* Q) (hq : IsLocallyConstant q) :
    (Q →* (maximalIdeal A.obj.left).principalUnitGroup) →*
      Equiv.Perm (FramedStrictClass ρbar T A) :=
  (twistEndHom q hq).toHomPerm

/-- The action on a framed class is twisting by the character pulled back along `q`. -/
theorem twistAction_apply {q : G →* Q} (hq : IsLocallyConstant q)
    (χ : Q →* (maximalIdeal A.obj.left).principalUnitGroup) (c : FramedStrictClass ρbar T A) :
    twistAction q hq χ c = twist (pullbackCharacter A q χ)
      (isLocallyConstant_pullbackCharacter hq χ) (charTwist_pullbackCharacter_eq q χ) c := by
  rw [twistAction, MonoidHom.toHomPerm_apply_apply]
  rfl

/-- The action on a class is represented by the twist of any framed lift in that class. -/
@[simp]
theorem twistAction_mk {q : G →* Q} (hq : IsLocallyConstant q)
    (χ : Q →* (maximalIdeal A.obj.left).principalUnitGroup) (x : FramedLift ρbar T A) :
    twistAction q hq χ (mk x) = mk (x.twistOfQuotient hq χ) := by
  rw [twistAction_apply, FramedLift.twistOfQuotient, twist_mk]

/-- The quotient-character action commutes with pushforward of coefficients. -/
theorem map_twistAction (f : A ⟶ B) {q : G →* Q} (hq : IsLocallyConstant q)
    (χ : Q →* (maximalIdeal A.obj.left).principalUnitGroup)
    (c : FramedStrictClass ρbar T A) :
    map f (twistAction q hq χ c) =
      twistAction q hq
        ((Ideal.principalUnitGroupMap f.hom.left.hom
          (maximalIdeal_comap (f.hom.left.hom : A.obj.left →+* B.obj.left)).ge).comp χ)
        (map f c) := by
  obtain ⟨x, rfl⟩ := mk_surjective c
  simp only [twistAction_mk, map_mk, FramedLift.map_twistOfQuotient]

/-- Twisting commutes with reindexing the frames. -/
theorem comapFrame_twistAction (e : T' → T) {q : G →* Q} (hq : IsLocallyConstant q)
    (χ : Q →* (maximalIdeal A.obj.left).principalUnitGroup) (c : FramedStrictClass ρbar T A) :
    (twistAction q hq χ c).comapFrame e = twistAction q hq χ (c.comapFrame e) := by
  simp only [twistAction_apply, comapFrame_twist]

/-- Forgetting the frames after the quotient-character action gives the unframed twist by the
pulled-back character. -/
@[simp]
theorem forgetFraming_twistAction {q : G →* Q} (hq : IsLocallyConstant q)
    (χ : Q →* (maximalIdeal A.obj.left).principalUnitGroup) (c : FramedStrictClass ρbar T A) :
    (twistAction q hq χ c).forgetFraming = StrictClass.twist (pullbackCharacter A q χ)
      (isLocallyConstant_pullbackCharacter hq χ) (charTwist_pullbackCharacter_eq q χ)
      c.forgetFraming := by
  rw [twistAction_apply, forgetFraming_twist]

/-- Characters whose rank-th power is trivial preserve the global fixed-determinant locus. -/
theorem forgetFraming_twistAction_mem_fixedDetStrictClassFunctor_obj_iff
    {q : G →* Q} (hq : IsLocallyConstant q)
    (χ : Q →* (maximalIdeal A.obj.left).principalUnitGroup) (hχ : χ ^ Fintype.card n = 1)
    (δ : G →* Λˣ) (c : FramedStrictClass ρbar T A) :
    (twistAction q hq χ c).forgetFraming ∈ (fixedDetStrictClassFunctor Λ ρbar δ).obj A ↔
      c.forgetFraming ∈ (fixedDetStrictClassFunctor Λ ρbar δ).obj A := by
  obtain ⟨x, rfl⟩ := mk_surjective c
  rw [forgetFraming_twistAction, forgetFraming_mk, StrictClass.twist_mk]
  have h (g : G) : (χ (q g) : A.obj.leftˣ) ^ Fintype.card n = 1 := by
    simpa using congrArg (fun η : Q →* (maximalIdeal A.obj.left).principalUnitGroup ↦
      (η (q g) : A.obj.leftˣ)) hχ
  exact StrictClass.mk_mem_fixedDetStrictClassFunctor_obj_iff.trans <|
    (Lift.twist_mem_fixedDetLifts_iff _ _ _ (fun g ↦ by simp [h g])).trans
      StrictClass.mk_mem_fixedDetStrictClassFunctor_obj_iff.symm

end FramedStrictClass

end Quotient

section RankTwo

variable {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
  {rbar : Γ →* GL (Fin 2) k}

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
        (isLocallyConstant_pullbackCharacter hq χ) (charTwist_pullbackCharacter_eq q χ)
        c.forgetFraming = c.forgetFraming := by
      simpa only [FramedStrictClass.forgetFraming_twistAction] using
        congrArg FramedStrictClass.forgetFraming hfix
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
