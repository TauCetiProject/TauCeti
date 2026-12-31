/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GKModule.CommutingAction.Equivalence
import TauCeti.RepresentationTheory.GKModule.CommutingAction.CentralCharacter

/-!
# Self-twists of a `(𝔤, K)`-module with a commuting action

Let `A` be a commuting action of a group `G` on a `(𝔤, K)`-module. A pair of characters, one of the
pair `(𝔤, K)` and one of `G`, is a *self-twist* of `A` if twisting by it gives a module equivalent
to `A`. The self-twists form a group: it is the stabilizer of the equivalence class of `A` for the
action of the group of characters by twisting. It depends only on the equivalence class of `A`, and
since characters commute, all twists of `A` have the same self-twists.

A twist multiplies the central character by the restriction of the character to the centre. So a
self-twist of an irreducible admissible module is trivial on the centre of `G`. For `GL_n` this
bounds the order of a self-twist of the form `χ ∘ det`, since the determinant of a scalar matrix is
an `n`-th power. In general a module can have self-twists of any order, but a line has none.

## Main definitions

* `TauCeti.GKModule.CommutingAction.selfTwists A`: the group of self-twists of `A`.

## Main results

* `TauCeti.GKModule.CommutingAction.IsEquivalent.selfTwists_eq`,
  `TauCeti.GKModule.CommutingAction.selfTwists_twist`: invariance under equivalence and twisting.
* `TauCeti.GKModule.CommutingAction.selfTwists_eq_bot_of_finrank_eq_one`: a line has no nontrivial
  self-twist.
* `TauCeti.GKModule.CommutingAction.IsIrreducible.snd_apply_eq_one_of_mem_selfTwists`: a self-twist
  of an irreducible admissible module is trivial on the centre of `G`.
-/

public section

namespace TauCeti.GKModule.CommutingAction

open Representation LieCharacterTwist

variable {k 𝔤 K : Type*} [Field k] [LieRing 𝔤] [LieAlgebra k 𝔤] [Monoid K]
  {Ad : Representation k K 𝔤} [IsLieAction Ad]
  {V : Type*} [AddCommGroup V] [Module k V] [LieRingModule 𝔤 V] [LieModule k 𝔤 V]
  {W : Type*} [AddCommGroup W] [Module k W] [LieRingModule 𝔤 W] [LieModule k 𝔤 W]
  {M : GKModule Ad V} {N : GKModule Ad W} {G : Type*}

section Monoid

variable [Monoid G]

/-- **The group of self-twists** of a joint action `A`: the pairs `(χ, ω)` of a character of
`(𝔤, K)` and a character of `G` such that `A ⊗ (χ, ω)` is equivalent to `A`. -/
def selfTwists (A : CommutingAction M G) : Subgroup (PairCharacter Ad × (G →* kˣ)) where
  carrier := {p | (A.twist p.1 p.2).IsEquivalent A}
  one_mem' := A.isEquivalent_twist_one
  mul_mem' {p p'} h h' :=
    (A.isEquivalent_twist_mul p'.1 p.1 p'.2 p.2).symm.trans ((h'.twist p.1 p.2).trans h)
  inv_mem' {p} h := (h.symm.twist p.1⁻¹ p.2⁻¹).trans (A.isEquivalent_untwist p.1 p.2)

variable {A : CommutingAction M G} {B : CommutingAction N G}

/-- A pair of characters is a self-twist exactly when the twist is equivalent to the module. -/
theorem mem_selfTwists {p : PairCharacter Ad × (G →* kˣ)} :
    p ∈ A.selfTwists ↔ (A.twist p.1 p.2).IsEquivalent A :=
  Iff.rfl

/-- **Equivalent modules have the same self-twists.** -/
theorem IsEquivalent.selfTwists_eq (h : A.IsEquivalent B) : A.selfTwists = B.selfTwists := by
  ext p
  exact ⟨fun hp ↦ (h.symm.twist p.1 p.2).trans (hp.trans h),
    fun hp ↦ (h.twist p.1 p.2).trans (hp.trans h.symm)⟩

/-- **Twisting does not change the self-twists.** -/
@[simp]
theorem selfTwists_twist (χ : PairCharacter Ad) (ω : G →* kˣ) :
    (A.twist χ ω).selfTwists = A.selfTwists := by
  ext p
  rw [mem_selfTwists, mem_selfTwists, ← isEquivalent_twist_twist_iff (A := A.twist p.1 p.2)
    (B := A) (χ := χ) (ω := ω)]
  have h := A.isEquivalent_twist_mul χ p.1 ω p.2
  rw [mul_comm p.1, mul_comm p.2] at h
  have h' := h.trans (A.isEquivalent_twist_mul p.1 χ p.2 ω).symm
  exact ⟨h'.symm.trans, h'.trans⟩

end Monoid

/-- **A line has no nontrivial self-twist**: the actions on a line are given by characters, and
twisting multiplies these characters. -/
theorem selfTwists_eq_bot_of_finrank_eq_one {K G : Type*} [Group K] [Group G]
    {Ad : Representation k K 𝔤} [IsLieAction Ad] {M : GKModule Ad V} {A : CommutingAction M G}
    (hV : Module.finrank k V = 1) : A.selfTwists = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).2 fun p hp ↦ ?_
  obtain ⟨q, hq, hb⟩ := isEquivalent_iff.1 (mem_selfTwists.1 hp)
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := k) (by simp [hV])
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  let w := q (toTwist _ v)
  have hw : w ≠ 0 := fun h ↦ hv <| by
    simpa using congrArg ofTwist (hb.injective (h.trans (map_zero q).symm))
  -- Every operator on the line is a scalar, so it commutes with the linear map underlying `q`.
  have hT (T : Module.End k V) : q (toTwist _ (T v)) = T w := by
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' v hv).1 hV (T v)
    obtain ⟨d, hd⟩ := (finrank_eq_one_iff_of_ne_zero' v hv).1 hV w
    rw [← hc, toTwist_smul, map_smul, ← hd, map_smul, ← hc, smul_comm]
    exact congrArg (c • ·) hd.symm
  have hone {c : kˣ} {T : Module.End k V} (hT0 : T w ≠ 0) (h : (c : k) • T w = T w) : c = 1 :=
    Units.ext (smul_left_injective k hT0 (by simpa using h))
  refine Prod.ext (PairCharacter.ext_of_smul_eq hw (fun x ↦ ?_) fun a ↦ ?_)
    (MonoidHom.ext fun g ↦ ?_)
  · have h := q.map_lie x (toTwist _ v)
    rw [← toTwist_ofTwist ⁅x, toTwist _ v⁆, ofTwist_lie, ofTwist_toTwist, toTwist_add, map_add,
      toTwist_smul, map_smul] at h
    have hx : q (toTwist _ ⁅x, v⁆) = ⁅x, w⁆ := by simpa using hT (LieModule.toEnd k 𝔤 V x)
    simpa using add_eq_left.1 ((congrArg (· + _) hx.symm).trans h)
  · refine congrArg (fun c : kˣ ↦ (c : k) • w)
      (hone (T := M.ρ a) (fun h ↦ hw (by simpa using congrArg (M.ρ a⁻¹) h)) ?_)
    have h := q.map_ρ_apply a (toTwist _ v)
    rwa [← toTwist_ofTwist ((M.twist p.1).ρ a _), GKModule.ofTwist_twist_ρ, ofTwist_toTwist,
      toTwist_smul, map_smul, hT] at h
  · refine hone (T := A.ρ g) (fun h ↦ hw (by simpa using congrArg (A.ρ g⁻¹) h)) ?_
    have h := hq.isIntertwining_gkModuleHom g (toTwist _ v)
    rwa [← toTwist_ofTwist ((A.twist p.1 p.2).ρ g _), ofTwist_twist_ρ, ofTwist_toTwist,
      toTwist_smul, map_smul, hT] at h

section Group

variable [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G] [IsAlgClosed k]
  {A : CommutingAction M G}

/-- **A self-twist of an irreducible admissible module is trivial on the centre of `G`.** Twisting
by `(χ, ω)` multiplies the central character by the restriction of `ω`, while equivalent modules
have the same central character. -/
theorem IsIrreducible.snd_apply_eq_one_of_mem_selfTwists (hA : A.IsIrreducible)
    (hadm : A.IsAdmissible) (hG : ∃ J : OpenSubgroup G, IsCompact (J : Set G))
    {p : PairCharacter Ad × (G →* kˣ)} (hp : p ∈ A.selfTwists) {z : G}
    (hz : z ∈ Subgroup.center G) : p.2 z = 1 := by
  have he := mem_selfTwists.1 hp
  obtain ⟨q, hq, hb⟩ := isEquivalent_iff.1 he
  let φ := (Subgroup.center G).subtype
  have hC (z : Subgroup.center G) := A.commute_comp_of_mem_center (φ := φ) z.property
  have := hA.nontrivial
  obtain ⟨w, hw⟩ := exists_ne (0 : V)
  obtain ⟨v, rfl⟩ := hb.surjective w
  have h := centralCharacter_eq_of_exists_ne_zero (he.isIrreducible_iff.2 hA)
    (he.isAdmissible_iff.2 hadm) hA hadm hG (C := (A.comp φ).twist p.1 (p.2.comp φ))
    (commute_twist hC) hC
    (q.toLieModuleHom.toLinearMap.intertwiningMap_of_isIntertwiningMap _ _ fun z v ↦ by
      simpa [← twist_comp] using hq.isIntertwining_gkModuleHom (φ z) v) ⟨v, by simpa using hw⟩
  rw [centralCharacter_twist hA hadm (hC := hC)] at h
  simpa [φ] using DFunLike.congr_fun h ⟨z, hz⟩

end Group

end TauCeti.GKModule.CommutingAction
