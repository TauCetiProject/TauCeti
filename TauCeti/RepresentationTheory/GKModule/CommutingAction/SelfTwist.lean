/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GKModule.CommutingAction.Equivalence
import TauCeti.RepresentationTheory.GKModule.CommutingAction.Character
import TauCeti.RepresentationTheory.GKModule.CommutingAction.Schur

/-!
# Self-twists of a `(𝔤, K)`-module with a commuting action

Let `A` be a commuting action of a group `G` on a `(𝔤, K)`-module. A pair of characters, one of the
pair `(𝔤, K)` and one of `G`, is a *self-twist* of `A` if twisting by it gives a module equivalent
to `A`. The self-twists form a group: it is the stabilizer of the equivalence class of `A` for the
action of the group of characters by twisting. It depends only on the equivalence class of `A`, and
since characters commute, all twists of `A` have the same self-twists.

If an element of `G` acts on `A` by a scalar, then a twist multiplies this scalar by the value of
the character, so a self-twist is trivial on the element. Suppose that the base field is
algebraically closed, that `G` has a compact open subgroup and that `A` is irreducible and
admissible. Then by Schur's lemma this applies to the centre of `G`. For `GL_n` this bounds the
order of a self-twist of the form `χ ∘ det`, since the determinant of a scalar matrix is an `n`-th
power. In general a module can have self-twists of any order, but a line has none.

## Main definitions

* `TauCeti.GKModule.CommutingAction.selfTwists A`: the group of self-twists of `A`.

## Main results

* `TauCeti.GKModule.CommutingAction.IsEquivalent.selfTwists_eq`,
  `TauCeti.GKModule.CommutingAction.selfTwists_twist`: invariance under equivalence and twisting.
* `TauCeti.GKModule.CommutingAction.selfTwists_eq_bot_of_finrank_eq_one`: a line has no nontrivial
  self-twist.
* `snd_apply_eq_one_of_mem_selfTwists_of_forall_apply_eq_smul`, in the namespace
  `TauCeti.GKModule.CommutingAction`: a self-twist is trivial on the elements of `G` that act by
  scalars.
* `TauCeti.GKModule.CommutingAction.IsIrreducible.snd_apply_eq_one_of_mem_selfTwists`: over an
  algebraically closed field, and if `G` has a compact open subgroup, a self-twist of an irreducible
  admissible module is trivial on the centre of `G`.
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
@[simp]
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

section Group

/-- **A line has no nontrivial self-twist.** -/
theorem selfTwists_eq_bot_of_finrank_eq_one {K G : Type*} [Group K] [Group G]
    {Ad : Representation k K 𝔤} [IsLieAction Ad] {M : GKModule Ad V} {A : CommutingAction M G}
    (hV : Module.finrank k V = 1) : A.selfTwists = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).2 fun p hp ↦ ?_
  have : Nontrivial V := Module.nontrivial_of_finrank_eq_succ hV
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨χ, ω, htop⟩ := A.exists_jointEigenspace_eq_top hV
  -- The line is the module of `(χ, ω)`, so its twist by `p` is the module of the product.
  have he := (((isEquivalent_ofCharacter_iff hV).2 htop).twist p.1 p.2).symm.trans
    (isEquivalent_twist_ofCharacter p.1 p.2)
  have htop' := (isEquivalent_ofCharacter_iff hV).1 (he.symm.trans (mem_selfTwists.1 hp))
  obtain ⟨h₁, h₂⟩ := eq_and_eq_of_mem_jointEigenspace hv (htop ▸ Submodule.mem_top)
    (htop' ▸ Submodule.mem_top)
  exact Prod.ext (right_eq_mul.1 h₁) (right_eq_mul.1 h₂)

variable [Group G] {A : CommutingAction M G} {p : PairCharacter Ad × (G →* kˣ)}

/-- **A self-twist is trivial on every element of `G` that acts by a scalar.** -/
theorem snd_apply_eq_one_of_mem_selfTwists_of_forall_apply_eq_smul [Nontrivial V]
    (hp : p ∈ A.selfTwists) {z : G} {c : k} (hz : ∀ v, A.ρ z v = c • v) : p.2 z = 1 := by
  obtain ⟨q, hq, hb⟩ := isEquivalent_iff.1 (mem_selfTwists.1 hp)
  obtain ⟨w, hw⟩ := exists_ne (0 : V)
  obtain ⟨v, rfl⟩ := hb.surjective w
  have hc : c • q v ≠ 0 := fun h ↦ hw (by simpa using congrArg (A.ρ z⁻¹) ((hz _).trans h))
  -- On the twist `z` acts by `p.2 z * c`, and `q` identifies the twist with the module.
  have hv : (A.twist p.1 p.2).ρ z v = (p.2 z : k) • c • v := ofTwist_injective (by simp [hz])
  have h := hq.isIntertwining_gkModuleHom z v
  rw [hv, map_smul, map_smul, hz] at h
  exact Units.ext (smul_left_injective k hc (by simpa using h))

/-- **Self-twists are trivial on the centre.** Let `k` be algebraically closed and let `G` have a
compact open subgroup. A self-twist of an irreducible admissible module is trivial on the centre of
`G`. -/
theorem IsIrreducible.snd_apply_eq_one_of_mem_selfTwists [TopologicalSpace G]
    [SeparatelyContinuousMul G] [IsAlgClosed k] (hA : A.IsIrreducible)
    (hadm : A.IsAdmissible) (hG : ∃ J : OpenSubgroup G, IsCompact (J : Set G))
    (hp : p ∈ A.selfTwists) {z : G} (hz : z ∈ Subgroup.center G) : p.2 z = 1 := by
  have := hA.nontrivial
  obtain ⟨c, hc⟩ := hA.exists_forall_ρ_apply_eq_smul_of_mem_center hadm hG hz
  exact snd_apply_eq_one_of_mem_selfTwists_of_forall_apply_eq_smul hp hc

end Group

end TauCeti.GKModule.CommutingAction
