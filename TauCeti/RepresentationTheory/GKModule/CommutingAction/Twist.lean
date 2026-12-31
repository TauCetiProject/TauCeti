/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GKModule.CommutingAction
public import TauCeti.RepresentationTheory.GKModule.Twist.PairCharacter
public import TauCeti.RepresentationTheory.Smooth.Character

/-!
# Twisting a `(𝔤, K)`-module with a commuting action

Let `G` act on a `(𝔤, K)`-module `M` by operators commuting with `𝔤` and `K`. A character `χ` of the
pair `(𝔤, K)` and a character `ω` of `G` twist the three actions simultaneously. For automorphic
representations, `G` is the finite adelic group, and `χ` and `ω` are the archimedean and the finite
part of a character of the adelic group.

Twisting preserves irreducibility, occurrence as a subquotient and, for smooth `ω`, admissibility.
So for smooth `ω`, `B ⊗ (χ, ω)` is an irreducible admissible subquotient of `A ⊗ (χ, ω)` exactly
when `B` is one of `A`. If, moreover, the ambient module `A` is isomorphic to its own twist, as the
space of automorphic forms is by multiplication by an automorphic character, then the irreducible
admissible subquotients of `A` are stable under twisting.

## Main definitions

* `TauCeti.GKModule.CommutingAction.twist A χ ω`: the twist of the joint action.

## Main results

* `TauCeti.GKModule.CommutingAction.isIrreducible_twist_iff`,
  `TauCeti.GKModule.CommutingAction.isAdmissible_twist_iff`,
  `TauCeti.GKModule.CommutingAction.isSubquotientOf_twist_iff`: invariance under twisting.
* `TauCeti.GKModule.CommutingAction.isIrreducibleAdmissibleSubquotientOf_twist_iff_of_bijective`:
  stability of the irreducible admissible subquotients of a module isomorphic to its twist, for
  smooth `ω`.

## References

* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations* (1979),
  §4.6, p. 196, for automorphic representations as subquotients.
-/

public section

namespace TauCeti.GKModule.CommutingAction

open LieCharacterTwist Representation

variable {k 𝔤 K : Type*} [Field k] [LieRing 𝔤] [LieAlgebra k 𝔤] [Monoid K]
  {Ad : Representation k K 𝔤} [IsLieAction Ad]
  {V : Type*} [AddCommGroup V] [Module k V] [LieRingModule 𝔤 V] [LieModule k 𝔤 V]
  {W : Type*} [AddCommGroup W] [Module k W] [LieRingModule 𝔤 W] [LieModule k 𝔤 W]
  {M : GKModule Ad V} {N : GKModule Ad W} {G : Type*}

section Monoid

variable [Monoid G] (A : CommutingAction M G) (B : CommutingAction N G)
  (χ ψ : PairCharacter Ad) (ω η : G →* kˣ)

/-- **The twist of a joint action** by a character `χ` of the pair `(𝔤, K)` and a character `ω` of
`G`: the module `M.twist χ`, on which `g ∈ G` acts by `ω g • g`. -/
def twist : (M.twist χ).CommutingAction G where
  ρ := (Representation.charTwist ω A.ρ).transport
    (LieCharacterTwist.linearEquiv χ.toLieCharacter V).symm
  map_lie g x v := ofTwist_injective <| by
    simp [A.map_lie, smul_comm (ω g : k) (χ.toLieCharacter x)]
  map_ρ g a v := ofTwist_injective <| by
    simp [A.map_ρ, smul_comm (ω g : k) (χ.toMonoidHom a : k)]

@[simp]
theorem ofTwist_twist_ρ (g : G) (v : LieCharacterTwist χ.toLieCharacter V) :
    ofTwist ((A.twist χ ω).ρ g v) = (ω g : k) • A.ρ g (ofTwist v) := by
  simp [twist]

/-- The action of `G` on the twist is the action of its twist by the character of `G`. -/
theorem twist_ρ_toTwist (g : G) (v : V) : (A.twist χ ω).ρ g (toTwist χ.toLieCharacter v) =
    toTwist χ.toLieCharacter (Representation.charTwist ω A.ρ g v) :=
  ofTwist_injective (by simp)

/-- As a representation of `G`, the twist of a joint action is the twist by the character of `G`. -/
def twistρEquivCharTwist : (A.twist χ ω).ρ.Equiv (Representation.charTwist ω A.ρ) :=
  (transportEquiv _ (LieCharacterTwist.linearEquiv χ.toLieCharacter V).symm).symm

@[simp]
theorem twistρEquivCharTwist_apply (v : LieCharacterTwist χ.toLieCharacter V) :
    A.twistρEquivCharTwist χ ω v = ofTwist v :=
  (transportEquiv_symm_apply _ _ v).trans (linearEquiv_apply v)

@[simp]
theorem twistρEquivCharTwist_symm_apply (v : V) :
    (A.twistρEquivCharTwist χ ω).symm v = toTwist χ.toLieCharacter v :=
  (transportEquiv_apply _ _ v).trans (linearEquiv_symm_apply v)

/-- Restricting the twist along a homomorphism is twisting the restriction. -/
theorem twist_comp {H : Type*} [Monoid H] (φ : H →* G) :
    (A.twist χ ω).comp φ = (A.comp φ).twist χ (ω.comp φ) :=
  ext (MonoidHom.ext fun h ↦ LinearMap.ext fun v ↦ ofTwist_injective (by simp))

variable {A} in
/-- Actions that commute still commute after a twist. -/
theorem commute_twist {H : Type*} [Monoid H] {C : CommutingAction M H}
    (hC : ∀ h g, Commute (C.ρ h) (A.ρ g)) {χ : PairCharacter Ad} {ω : G →* kˣ} {η : H →* kˣ}
    (h : H) (g : G) : Commute ((C.twist χ η).ρ h) ((A.twist χ ω).ρ g) :=
  LinearMap.ext fun v ↦ ofTwist_injective <| by
    simpa [smul_comm (η h : k)] using congrArg (fun w ↦ (ω g : k) • (η h : k) • w)
      (LinearMap.congr_fun (hC h g).eq (ofTwist v))

variable {A} in
/-- A submodule of the twist is stable exactly when it is stable for the untwisted action. -/
@[simp]
theorem isStable_twist_iff {S : GKSubmodule (M.twist χ)} :
    (A.twist χ ω).IsStable S ↔ A.IsStable (M.gkSubmoduleTwistOrderIso χ S) := by
  let p := (M.gkSubmoduleTwistOrderIso χ S).toLieSubmodule.toSubmodule
  have hp (v : V) : v ∈ p ↔ toTwist χ.toLieCharacter v ∈ S := mem_gkSubmoduleTwistOrderIso M χ
  rw [isStable_iff, isStable_iff]
  refine ⟨fun h g v hv ↦ apply_mem_of_charTwist_apply_mem (χ := ω) (p := p)
    (fun g v hv ↦ ?_) g hv, fun h g v hv ↦ ?_⟩
  · rw [hp] at hv ⊢
    rw [← twist_ρ_toTwist]
    exact h g hv
  · rw [← toTwist_ofTwist v, twist_ρ_toTwist, ← hp]
    exact charTwist_apply_mem_of_apply_mem (p := p) h g ((hp _).mpr hv)

variable {A} in
/-- **The twist is irreducible exactly when the joint action is.** -/
@[simp]
theorem isIrreducible_twist_iff : (A.twist χ ω).IsIrreducible ↔ A.IsIrreducible := by
  let e := M.gkSubmoduleTwistOrderIso χ
  constructor <;> rintro ⟨hn, h⟩
  · refine ⟨(LieCharacterTwist.equiv χ.toLieCharacter V).symm.nontrivial, fun U hU hne ↦ ?_⟩
    rw [← e.apply_symm_apply U, h (e.symm U) ?_ (by simpa [e] using hne), map_top]
    rwa [isStable_twist_iff, e.apply_symm_apply]
  · refine ⟨inferInstance, fun U hU hne ↦ ?_⟩
    rw [← map_eq_top_iff e]
    exact h (e U) ((isStable_twist_iff χ ω).mp hU) (by simpa using hne)

variable {A B} in
/-- A joint intertwiner is also a joint intertwiner of the twists. -/
theorem _root_.Representation.IsIntertwiningMap.twist_gkModuleHom {f : M.Hom N}
    (hf : A.ρ.IsIntertwiningMap B.ρ f.toLieModuleHom.toLinearMap) :
    (A.twist χ ω).ρ.IsIntertwiningMap (B.twist χ ω).ρ
      (f.twist χ).toLieModuleHom.toLinearMap := by
  refine ⟨fun g v ↦ ofTwist_injective ?_⟩
  have h (w : V) : f (A.ρ g w) = B.ρ g (f w) := hf.isIntertwining g w
  simp only [LieModuleHom.coe_toLinearMap, Hom.coe_toLieModuleHom, Hom.ofTwist_twist_apply,
    ofTwist_twist_ρ, map_smul, h]

/-- The identification of the twist by trivial characters commutes with the joint action. -/
theorem isIntertwiningMap_twistOne {χ : PairCharacter Ad} {ω : G →* kˣ} (hχ : χ = 1) (hω : ω = 1) :
    (A.twist χ ω).ρ.IsIntertwiningMap A.ρ (M.twistOne hχ).toLieModuleHom.toLinearMap :=
  ⟨fun g v ↦ by simp [hω]⟩

/-- The identification of a repeated twist commutes with the joint action. -/
theorem isIntertwiningMap_twistTwist :
    ((A.twist χ ω).twist ψ η).ρ.IsIntertwiningMap (A.twist (ψ * χ) (η * ω)).ρ
      (M.twistTwist χ ψ).toLieModuleHom.toLinearMap :=
  ⟨fun g v ↦ ofTwist_injective (by simp [mul_smul])⟩

/-- The identification of the twist by `(χ, ω)` and then by `(χ⁻¹, ω⁻¹)` with the original module
commutes with the joint action. -/
theorem isIntertwiningMap_untwist :
    ((A.twist χ ω).twist χ⁻¹ ω⁻¹).ρ.IsIntertwiningMap A.ρ
      (M.untwist χ).toLieModuleHom.toLinearMap :=
  ⟨fun g v ↦ by simp [smul_smul]⟩

variable {A B χ ω}

/-- Occurrence as a joint subquotient is preserved by twisting. -/
theorem IsSubquotientOf.twist (h : B.IsSubquotientOf A) :
    (B.twist χ ω).IsSubquotientOf (A.twist χ ω) := by
  obtain ⟨U, hU, f, hf, hs⟩ := (isSubquotientOf_iff _ _).mp h
  refine (isSubquotientOf_of_injective (U.incl.twist χ)
    ((A.isIntertwiningMap_incl U hU).twist_gkModuleHom χ ω)
    (U.incl.twist_injective χ U.incl_injective)).of_surjective (f.twist χ)
      (hf.twist_gkModuleHom χ ω) (f.twist_surjective χ hs)

/-- **A twist occurs in the twisted ambient module exactly when the module occurs in the ambient
module.** -/
@[simp]
theorem isSubquotientOf_twist_iff :
    (B.twist χ ω).IsSubquotientOf (A.twist χ ω) ↔ B.IsSubquotientOf A :=
  ⟨fun h ↦ ((h.twist (χ := χ⁻¹) (ω := ω⁻¹)).of_injective _ (A.isIntertwiningMap_untwist χ ω)
    (M.untwist_bijective χ).1).of_surjective _ (B.isIntertwiningMap_untwist χ ω)
      (N.untwist_bijective χ).2, fun h ↦ h.twist⟩

end Monoid

section Group

variable [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
  {A : CommutingAction M G} {B : CommutingAction N G} {χ : PairCharacter Ad} {ω : G →* kˣ}

/-- **The twist of an admissible module by a smooth character is admissible.** -/
theorem IsAdmissible.twist (hA : A.IsAdmissible) (hω : IsSmoothCharacter ω) :
    (A.twist χ ω).IsAdmissible := by
  have := hA.isSmooth
  refine ⟨(A.twistρEquivCharTwist χ ω).isSmooth_iff.mpr (hω.isSmooth_charTwist A.ρ), fun J hJ ↦ ?_⟩
  -- On the smaller level `J' = J ∩ ker ω` the twisted and the untwisted invariants agree.
  let J' : OpenSubgroup G := J ⊓ ⟨ω.ker, isSmoothCharacter_iff.mp hω⟩
  have hJ' : IsCompact (J' : Set G) := hJ.of_isClosed_subset J'.isClosed fun _ h ↦
    (OpenSubgroup.mem_inf.mp h).1
  let S := A.invariants J'.toSubgroup
  let T := (A.twist χ ω).invariants J.toSubgroup
  have hle (v : T.toLieSubmodule) : ofTwist v.val ∈ S := by
    refine A.mem_invariants.mpr fun g ↦ ?_
    have hg : ω g = 1 := MonoidHom.mem_ker.mp (OpenSubgroup.mem_inf.mp g.property).2
    have hJg : g.val ∈ J := (OpenSubgroup.mem_inf.mp g.property).1
    have h := congrArg ofTwist ((mem_invariants _).mp v.property ⟨g, hJg⟩)
    simpa [hg] using h
  let i : T.toLieSubmodule →ₗ[k] LieCharacterTwist χ.toLieCharacter S.toLieSubmodule :=
    (LieCharacterTwist.linearEquiv χ.toLieCharacter _).symm.toLinearMap ∘ₗ
      ((LieCharacterTwist.linearEquiv χ.toLieCharacter V).toLinearMap ∘ₗ
        T.toLieSubmodule.toSubmodule.subtype).codRestrict S.toLieSubmodule.toSubmodule
          fun v ↦ by simpa using hle v
  have hi (v : T.toLieSubmodule) : ((ofTwist (i v) : S.toLieSubmodule) : V) = ofTwist v.val := by
    simp only [i, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, linearEquiv_symm_apply]
    -- The coercions from the Lie submodule and from its underlying submodule agree by definition.
    exact (LinearMap.codRestrict_apply _ _ _).trans (linearEquiv_apply v.val)
  refine ((hasFiniteMultiplicities_twist_iff _ χ).mpr
    (hA.hasFiniteMultiplicities_invariants J' hJ')).of_injective
      (i.intertwiningMap_of_isIntertwiningMap _ _ fun a v ↦ ?_) fun v w h ↦ ?_
  · refine ofTwist_injective (Subtype.ext ?_)
    simp [hi]
  · refine Subtype.ext (ofTwist_injective ?_)
    rw [← hi, ← hi]
    exact congrArg (fun u ↦ ((ofTwist u : S.toLieSubmodule) : V)) h

/-- **For a smooth character `ω`, the twist is admissible exactly when the module is.** -/
theorem isAdmissible_twist_iff (hω : IsSmoothCharacter ω) :
    (A.twist χ ω).IsAdmissible ↔ A.IsAdmissible :=
  ⟨fun h ↦ (h.twist (χ := χ⁻¹) hω.inv).of_injective _
    (isIntertwiningMap_inverse _ (A.isIntertwiningMap_untwist χ ω) (M.untwist_bijective χ))
    (Hom.inverse_bijective _ (M.untwist_bijective χ)).1, fun h ↦ h.twist hω⟩

/-- **For a smooth character `ω`, the twist of `B` is an irreducible admissible subquotient of the
twist of `A` exactly when `B` is one of `A`.** -/
theorem isIrreducibleAdmissibleSubquotientOf_twist_iff (hω : IsSmoothCharacter ω) :
    (B.twist χ ω).IsIrreducibleAdmissibleSubquotientOf (A.twist χ ω) ↔
      B.IsIrreducibleAdmissibleSubquotientOf A :=
  ⟨fun ⟨h₁, h₂, h₃⟩ ↦ ⟨(isIrreducible_twist_iff χ ω).mp h₁, (isAdmissible_twist_iff hω).mp h₂,
    isSubquotientOf_twist_iff.mp h₃⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨(isIrreducible_twist_iff χ ω).mpr h₁,
      h₂.twist hω, h₃.twist⟩⟩

/-- **Stability of irreducible admissible subquotients under twisting.** Let `ω` be smooth and
suppose that the ambient module `A` is isomorphic to its twist by `(χ, ω)`. Then a twist by `(χ, ω)`
is an irreducible admissible subquotient of `A` exactly when the original module is. -/
theorem isIrreducibleAdmissibleSubquotientOf_twist_iff_of_bijective (hω : IsSmoothCharacter ω)
    (q : (M.twist χ).Hom M)
    (hq : (A.twist χ ω).ρ.IsIntertwiningMap A.ρ q.toLieModuleHom.toLinearMap)
    (hb : Function.Bijective q) :
    (B.twist χ ω).IsIrreducibleAdmissibleSubquotientOf A ↔
      B.IsIrreducibleAdmissibleSubquotientOf A := by
  rw [← isIrreducibleAdmissibleSubquotientOf_twist_iff (A := A) (B := B) (χ := χ) hω]
  exact ⟨fun h ↦ ⟨h.isIrreducible, h.isAdmissible, h.isSubquotientOf.of_injective _
    (isIntertwiningMap_inverse q hq hb) (q.inverse_bijective hb).1⟩,
    fun h ↦ ⟨h.isIrreducible, h.isAdmissible, h.isSubquotientOf.of_injective q hq hb.1⟩⟩

end Group

end TauCeti.GKModule.CommutingAction
