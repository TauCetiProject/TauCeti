/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.MinimalAxioms
public import TauCeti.Algebra.Lie.CharacterTwist
public import TauCeti.RepresentationTheory.GKModule.Hom
public import TauCeti.RepresentationTheory.GKModule.Twist

/-!
# Twisting a `(𝔤, K)`-module by a character of the pair

A character of the pair `(𝔤, K)` consists of a character `λ` of the Lie algebra `𝔤` that is
invariant under `K`, and a character of `K`. It twists a `(𝔤, K)`-module `M` on both sides: `x ∈ 𝔤`
acts by `x + λ x` and `a ∈ K` by `χ a • a`. This is how a character of a real reductive group, such
as a power of the absolute value of the determinant, twists its Harish-Chandra modules. The twist
`TauCeti.GKModule.charTwist` by a character of `K` alone is the case `λ = 0`.

As in the definition of a `(𝔤, K)`-module, the relation between `λ` and the differential of the
character of `K` is a separate condition, needed only for the twist to be compatible in the sense
of `TauCeti.GKModule.IsCompatible`.

## Main definitions

* `TauCeti.GKModule.PairCharacter Ad`: characters of the pair, a commutative group.
* `TauCeti.GKModule.twist M χ`: the twist of `M` by `χ`.
* `TauCeti.GKModule.gkSubmoduleTwistOrderIso`: the twist has the same `(𝔤, K)`-submodules.
* `TauCeti.GKModule.Hom.twist`, `TauCeti.GKModule.twistOne`, `TauCeti.GKModule.twistTwist`:
  twisting is functorial and an action of the group of characters.

## Main results

* `TauCeti.GKModule.isIrreducible_twist_iff`, `TauCeti.GKModule.hasFiniteMultiplicities_twist_iff`:
  the twist is irreducible, or admissible, exactly when `M` is.
-/

public section

namespace TauCeti.GKModule

open LieAlgebra LieCharacterTwist Representation

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] isLieAbelian_of_commRing

variable {k 𝔤 K : Type*} [Field k] [LieRing 𝔤] [LieAlgebra k 𝔤] [Monoid K]
  {Ad : Representation k K 𝔤}

/-- **A character of the pair `(𝔤, K)`**: a `K`-invariant character of the Lie algebra `𝔤`
together with a character of `K`. -/
@[ext]
structure PairCharacter (Ad : Representation k K 𝔤) where
  /-- The character of the Lie algebra. -/
  lie : LieCharacter k 𝔤
  /-- The character of `K`. -/
  toMonoidHom : K →* kˣ
  /-- The character of the Lie algebra is invariant under `K`. -/
  lie_ad (a : K) (x : 𝔤) : lie (Ad a x) = lie x

namespace PairCharacter

attribute [simp] lie_ad

instance : One (PairCharacter Ad) where
  one := ⟨0, 1, by simp⟩

instance : Mul (PairCharacter Ad) where
  mul χ ψ := ⟨χ.lie + ψ.lie, χ.toMonoidHom * ψ.toMonoidHom, by simp⟩

instance : Inv (PairCharacter Ad) where
  inv χ := ⟨-χ.lie, χ.toMonoidHom⁻¹, by simp⟩

@[simp] theorem lie_one : (1 : PairCharacter Ad).lie = 0 := (rfl)

@[simp] theorem toMonoidHom_one : (1 : PairCharacter Ad).toMonoidHom = 1 := (rfl)

@[simp] theorem lie_mul (χ ψ : PairCharacter Ad) : (χ * ψ).lie = χ.lie + ψ.lie := (rfl)

@[simp]
theorem toMonoidHom_mul (χ ψ : PairCharacter Ad) :
    (χ * ψ).toMonoidHom = χ.toMonoidHom * ψ.toMonoidHom :=
  (rfl)

@[simp] theorem lie_inv (χ : PairCharacter Ad) : χ⁻¹.lie = -χ.lie := (rfl)

@[simp]
theorem toMonoidHom_inv (χ : PairCharacter Ad) : χ⁻¹.toMonoidHom = χ.toMonoidHom⁻¹ := (rfl)

/-- The characters of the pair form a commutative group. -/
instance : CommGroup (PairCharacter Ad) where
  __ := Group.ofLeftAxioms (G := PairCharacter Ad)
    (fun χ ψ φ ↦ PairCharacter.ext (add_assoc _ _ _)
      (mul_assoc χ.toMonoidHom ψ.toMonoidHom φ.toMonoidHom))
    (fun χ ↦ PairCharacter.ext (zero_add _) (one_mul χ.toMonoidHom))
    (fun χ ↦ PairCharacter.ext (neg_add_cancel _) (inv_mul_cancel χ.toMonoidHom))
  mul_comm χ ψ := PairCharacter.ext (add_comm _ _) (mul_comm χ.toMonoidHom ψ.toMonoidHom)

end PairCharacter

variable [IsLieAction Ad] {V : Type*} [AddCommGroup V] [Module k V] [LieRingModule 𝔤 V]
  [LieModule k 𝔤 V] (M : GKModule Ad V) (χ ψ : PairCharacter Ad)
  {W : Type*} [AddCommGroup W] [Module k W] [LieRingModule 𝔤 W] [LieModule k 𝔤 W]
  {N : GKModule Ad W}

/-- **The twist of a `(𝔤, K)`-module by a character `χ` of the pair**: `x ∈ 𝔤` acts by
`x + χ.lie x` and `a ∈ K` by `χ a • a`. -/
def twist : GKModule Ad (LieCharacterTwist χ.lie V) where
  ρ := (LieCharacterTwist.linearEquiv χ.lie V).symm.conjRingEquiv.toMonoidHom.comp
    (M.charTwist χ.toMonoidHom).ρ
  map_lie a x v := ofTwist_injective <| by
    simp [M.map_lie, smul_comm (χ.toMonoidHom a : k) (χ.lie x)]
  isGFinite v := by
    have := (isGFinite_iff _ _).1 ((M.charTwist χ.toMonoidHom).isGFinite (ofTwist v))
    exact .of_apply_eq (LieCharacterTwist.linearEquiv χ.lie V).symm.toLinearMap
      (u := fun a ↦ (M.charTwist χ.toMonoidHom).ρ a (ofTwist v)) fun a ↦ by simp

/-- The action of `K` on the twist. -/
@[simp]
theorem ofTwist_twist_ρ (a : K) (v : LieCharacterTwist χ.lie V) :
    ofTwist ((M.twist χ).ρ a v) = (χ.toMonoidHom a : k) • M.ρ a (ofTwist v) := by
  simp [twist]

/-- The twist, as a representation of `K`, is the twist of `M` by the character of `K`. -/
def twistρEquivCharTwist : (M.twist χ).ρ.Equiv (Representation.charTwist χ.toMonoidHom M.ρ) :=
  .mk (LieCharacterTwist.linearEquiv χ.lie V) fun a ↦ LinearMap.ext fun v ↦ by simp

@[simp]
theorem twistρEquivCharTwist_apply (v : LieCharacterTwist χ.lie V) :
    M.twistρEquivCharTwist χ v = ofTwist v :=
  linearEquiv_apply v

/-- **The twist is admissible exactly when `M` is.** -/
@[simp]
theorem hasFiniteMultiplicities_twist_iff :
    (M.twist χ).ρ.HasFiniteMultiplicities ↔ M.ρ.HasFiniteMultiplicities := by
  let e := M.twistρEquivCharTwist χ
  rw [← Representation.hasFiniteMultiplicities_charTwist_iff χ.toMonoidHom (ρ := M.ρ)]
  exact ⟨fun h ↦ h.of_injective e.symm.toIntertwiningMap e.symm.injective,
    fun h ↦ h.of_injective e.toIntertwiningMap e.injective⟩

/-- **The twist has the same `(𝔤, K)`-submodules.** -/
def gkSubmoduleTwistOrderIso : GKSubmodule (M.twist χ) ≃o GKSubmodule M where
  toFun S := ⟨lieSubmoduleOrderIso χ.lie V S.toLieSubmodule, fun a v hv ↦ by
    have hv : toTwist χ.lie v ∈ S := mem_lieSubmoduleOrderIso.mp hv
    refine mem_lieSubmoduleOrderIso.mpr ?_
    have h := S.toLieSubmodule.smul_mem ((χ.toMonoidHom a)⁻¹ : kˣ) (S.apply_mem a hv)
    have e : (((χ.toMonoidHom a)⁻¹ : kˣ) : k) • (M.twist χ).ρ a (toTwist χ.lie v) =
        toTwist χ.lie (M.ρ a v) :=
      ofTwist_injective (by simp [smul_smul])
    rwa [e] at h⟩
  invFun S := ⟨(lieSubmoduleOrderIso χ.lie V).symm S.toLieSubmodule, fun a v hv ↦ by
    have hv : ofTwist v ∈ S := mem_lieSubmoduleOrderIso_symm.mp hv
    refine mem_lieSubmoduleOrderIso_symm.mpr ?_
    rw [ofTwist_twist_ρ]
    exact S.toLieSubmodule.smul_mem _ (S.apply_mem a hv)⟩
  left_inv S := GKSubmodule.toLieSubmodule_injective (OrderIso.symm_apply_apply _ _)
  right_inv S := GKSubmodule.toLieSubmodule_injective (OrderIso.apply_symm_apply _ _)
  map_rel_iff' := (lieSubmoduleOrderIso χ.lie V).map_rel_iff

@[simp]
theorem mem_gkSubmoduleTwistOrderIso {S : GKSubmodule (M.twist χ)} {v : V} :
    v ∈ M.gkSubmoduleTwistOrderIso χ S ↔ toTwist χ.lie v ∈ S :=
  mem_lieSubmoduleOrderIso

@[simp]
theorem mem_gkSubmoduleTwistOrderIso_symm {S : GKSubmodule M} {v : LieCharacterTwist χ.lie V} :
    v ∈ (M.gkSubmoduleTwistOrderIso χ).symm S ↔ ofTwist v ∈ S :=
  mem_lieSubmoduleOrderIso_symm

/-- **The twist is irreducible exactly when `M` is.** -/
@[simp]
theorem isIrreducible_twist_iff : (M.twist χ).IsIrreducible ↔ M.IsIrreducible :=
  (M.gkSubmoduleTwistOrderIso χ).isSimpleOrder_iff

variable {M} in
/-- A morphism of `(𝔤, K)`-modules is also a morphism of the twists by `χ`. -/
def Hom.twist (f : M.Hom N) : (M.twist χ).Hom (N.twist χ) where
  toLieModuleHom := LieCharacterTwist.map χ.lie f.toLieModuleHom
  map_ρ a v := ofTwist_injective (by simp)

variable {M} in
@[simp]
theorem Hom.ofTwist_twist_apply (f : M.Hom N) (v : LieCharacterTwist χ.lie V) :
    ofTwist (f.twist χ v) = f (ofTwist v) :=
  ofTwist_map f.toLieModuleHom v

variable {M} in
theorem Hom.twist_injective {f : M.Hom N} (hf : Function.Injective f) :
    Function.Injective (f.twist χ) := fun v w h ↦
  ofTwist_injective (hf (by simpa using congrArg ofTwist h))

variable {M} in
theorem Hom.twist_surjective {f : M.Hom N} (hf : Function.Surjective f) :
    Function.Surjective (f.twist χ) := fun w ↦ by
  obtain ⟨v, hv⟩ := hf (ofTwist w)
  exact ⟨toTwist χ.lie v, ofTwist_injective (by simpa using hv)⟩

@[simp]
theorem Hom.twist_id : (Hom.id M).twist χ = Hom.id (M.twist χ) :=
  Hom.ext fun _ ↦ ofTwist_injective (by simp)

variable {M} in
theorem Hom.twist_comp {X : Type*} [AddCommGroup X] [Module k X] [LieRingModule 𝔤 X]
    [LieModule k 𝔤 X] {P : GKModule Ad X} (g : N.Hom P) (f : M.Hom N) :
    (g.comp f).twist χ = (g.twist χ).comp (f.twist χ) :=
  Hom.ext fun _ ↦ ofTwist_injective (by simp)

variable {χ} in
/-- The twist by the trivial character is `M`. The character is only required to be equal to `1`, so
that this applies to a product of inverse characters. -/
def twistOne (h : χ = 1) : (M.twist χ).Hom M where
  toLieModuleHom := (equivOfEqZero V (h ▸ PairCharacter.lie_one)).toLieModuleHom
  map_ρ a v := (equivOfEqZero_apply _ _).trans <| (M.ofTwist_twist_ρ χ a v).trans <| by
    have ha : χ.toMonoidHom a = 1 := by simp [h]
    rw [ha, Units.val_one, one_smul]
    exact congrArg (M.ρ a) (equivOfEqZero_apply _ v).symm

variable {χ} in
@[simp]
theorem twistOne_apply (h : χ = 1) (v : LieCharacterTwist χ.lie V) : M.twistOne h v = ofTwist v :=
  equivOfEqZero_apply _ v

variable {χ} in
theorem twistOne_bijective (h : χ = 1) : Function.Bijective (M.twistOne h) :=
  (equivOfEqZero V (h ▸ PairCharacter.lie_one)).toLinearEquiv.bijective

/-- Twisting by `χ` and then by `ψ` is twisting by the product. -/
def twistTwist : ((M.twist χ).twist ψ).Hom (M.twist (ψ * χ)) where
  toLieModuleHom := (twistEquiv χ.lie V ψ.lie).toLieModuleHom
  map_ρ a v := ofTwist_injective <| (ofTwist_twistEquiv _ _).trans <| by
    rw [ofTwist_twist_ρ]
    simp [mul_smul]

@[simp]
theorem ofTwist_twistTwist_apply (v : LieCharacterTwist ψ.lie (LieCharacterTwist χ.lie V)) :
    ofTwist (M.twistTwist χ ψ v) = ofTwist (ofTwist v) :=
  ofTwist_twistEquiv ψ.lie v

theorem twistTwist_bijective : Function.Bijective (M.twistTwist χ ψ) :=
  (twistEquiv χ.lie V ψ.lie).toLinearEquiv.bijective

end TauCeti.GKModule
