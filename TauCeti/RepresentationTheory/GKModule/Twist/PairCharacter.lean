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
public import TauCeti.RepresentationTheory.Intertwining.Transport

/-!
# Twisting a `(𝔤, K)`-module by a character of the pair

A character of the pair `(𝔤, K)` consists of a character `λ` of the Lie algebra `𝔤` that is
invariant under `K`, and a character of `K`. It twists a `(𝔤, K)`-module `M` on both sides: `x ∈ 𝔤`
acts by `x + λ x` and `a ∈ K` by `χ a • a`. This is how a character of a real reductive group, such
as a power of the absolute value of the determinant, twists its Harish-Chandra modules. The twist
`TauCeti.GKModule.charTwist` by a character of `K` alone is the case `λ = 0`, up to the isomorphism
`TauCeti.GKModule.twistOfMonoidHom`.

As in the definition of a `(𝔤, K)`-module, the relation between `λ` and the differential of the
character of `K` is a separate condition, needed only for the twist to be compatible in the sense
of `TauCeti.GKModule.IsCompatible`; see `TauCeti.GKModule.IsCompatible.twist`.

## Main definitions

* `TauCeti.GKModule.PairCharacter Ad`: characters of the pair, a commutative group.
* `TauCeti.GKModule.PairCharacter.ofMonoidHom`: a character of `K` as a character of the pair.
* `TauCeti.GKModule.twist M χ`: the twist of `M` by `χ`.
* `TauCeti.GKModule.gkSubmoduleTwistOrderIso`: the twist has the same `(𝔤, K)`-submodules.
* `TauCeti.GKModule.Hom.twist`, `TauCeti.GKModule.twistOne`, `TauCeti.GKModule.twistTwist`,
  `TauCeti.GKModule.untwist`: twisting is functorial and an action of the group of characters.

## Main results

* `TauCeti.GKModule.isIrreducible_twist_iff`, `TauCeti.GKModule.hasFiniteMultiplicities_twist_iff`:
  the twist is irreducible, or admissible, exactly when `M` is.
* `TauCeti.GKModule.isHarishChandraModule_twist_iff`: the twist is a Harish-Chandra module exactly
  when `M` is.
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
  toLieCharacter : LieCharacter k 𝔤
  /-- The character of `K`. -/
  toMonoidHom : K →* kˣ
  /-- The character of the Lie algebra is invariant under `K`. -/
  toLieCharacter_ad (a : K) (x : 𝔤) : toLieCharacter (Ad a x) = toLieCharacter x

namespace PairCharacter

attribute [simp] toLieCharacter_ad

/-- Two characters of the pair that act by the same scalars on a nonzero vector are equal. -/
theorem ext_of_smul_eq {V : Type*} [AddCommGroup V] [Module k V] {χ ψ : PairCharacter Ad} {v : V}
    (hv : v ≠ 0) (h𝔤 : ∀ x, χ.toLieCharacter x • v = ψ.toLieCharacter x • v)
    (hK : ∀ a, (χ.toMonoidHom a : k) • v = (ψ.toMonoidHom a : k) • v) : χ = ψ :=
  PairCharacter.ext (LieHom.ext fun x ↦ smul_left_injective k hv (h𝔤 x))
    (MonoidHom.ext fun a ↦ Units.ext (smul_left_injective k hv (hK a)))

instance : One (PairCharacter Ad) where
  one := ⟨0, 1, by simp⟩

instance : Mul (PairCharacter Ad) where
  mul χ ψ := ⟨χ.toLieCharacter + ψ.toLieCharacter, χ.toMonoidHom * ψ.toMonoidHom, by simp⟩

instance : Inv (PairCharacter Ad) where
  inv χ := ⟨-χ.toLieCharacter, χ.toMonoidHom⁻¹, by simp⟩

@[simp] theorem toLieCharacter_one : (1 : PairCharacter Ad).toLieCharacter = 0 := (rfl)

@[simp] theorem toMonoidHom_one : (1 : PairCharacter Ad).toMonoidHom = 1 := (rfl)

@[simp]
theorem toLieCharacter_mul (χ ψ : PairCharacter Ad) :
    (χ * ψ).toLieCharacter = χ.toLieCharacter + ψ.toLieCharacter :=
  (rfl)

@[simp]
theorem toMonoidHom_mul (χ ψ : PairCharacter Ad) :
    (χ * ψ).toMonoidHom = χ.toMonoidHom * ψ.toMonoidHom :=
  (rfl)

@[simp]
theorem toLieCharacter_inv (χ : PairCharacter Ad) : χ⁻¹.toLieCharacter = -χ.toLieCharacter :=
  (rfl)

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

/-- A character of `K` as a character of the pair, with the zero character of `𝔤`. -/
def ofMonoidHom : (K →* kˣ) →* PairCharacter Ad where
  toFun ω := ⟨0, ω, by simp⟩
  map_one' := (rfl)
  map_mul' _ _ := PairCharacter.ext (add_zero _).symm (rfl)

@[simp]
theorem toLieCharacter_ofMonoidHom (ω : K →* kˣ) :
    (ofMonoidHom ω : PairCharacter Ad).toLieCharacter = 0 :=
  (rfl)

@[simp]
theorem toMonoidHom_ofMonoidHom (ω : K →* kˣ) :
    (ofMonoidHom ω : PairCharacter Ad).toMonoidHom = ω :=
  (rfl)

end PairCharacter

variable [IsLieAction Ad] {V : Type*} [AddCommGroup V] [Module k V] [LieRingModule 𝔤 V]
  [LieModule k 𝔤 V] (M : GKModule Ad V) (χ ψ : PairCharacter Ad)
  {W : Type*} [AddCommGroup W] [Module k W] [LieRingModule 𝔤 W] [LieModule k 𝔤 W]
  {N : GKModule Ad W}

/-- **The twist of a `(𝔤, K)`-module by a character `χ` of the pair**: `x ∈ 𝔤` acts by
`x + χ.toLieCharacter x` and `a ∈ K` by `χ a • a`. -/
def twist : GKModule Ad (LieCharacterTwist χ.toLieCharacter V) where
  ρ := (Representation.charTwist χ.toMonoidHom M.ρ).transport
    (LieCharacterTwist.linearEquiv χ.toLieCharacter V).symm
  map_lie a x v := ofTwist_injective <| by
    simp [M.map_lie, smul_comm (χ.toMonoidHom a : k) (χ.toLieCharacter x)]
  isGFinite v := by
    have h := (isGFinite_charTwist_iff χ.toMonoidHom M.ρ _).2 (M.isGFinite (ofTwist v))
    simpa using h.map
      (transportEquiv _ (LieCharacterTwist.linearEquiv χ.toLieCharacter V).symm).toIntertwiningMap

/-- The action of `K` on the twist. -/
@[simp]
theorem ofTwist_twist_ρ (a : K) (v : LieCharacterTwist χ.toLieCharacter V) :
    ofTwist ((M.twist χ).ρ a v) = (χ.toMonoidHom a : k) • M.ρ a (ofTwist v) := by
  simp [twist]

/-- The action of `K` on the twist is the action of its twist by the character of `K`. -/
theorem twist_ρ_toTwist (a : K) (v : V) : (M.twist χ).ρ a (toTwist χ.toLieCharacter v) =
    toTwist χ.toLieCharacter (Representation.charTwist χ.toMonoidHom M.ρ a v) :=
  ofTwist_injective (by simp)

/-- The twist, as a representation of `K`, is the twist of `M` by the character of `K`. -/
def twistρEquivCharTwist : (M.twist χ).ρ.Equiv (Representation.charTwist χ.toMonoidHom M.ρ) :=
  (transportEquiv _ (LieCharacterTwist.linearEquiv χ.toLieCharacter V).symm).symm

@[simp]
theorem twistρEquivCharTwist_apply (v : LieCharacterTwist χ.toLieCharacter V) :
    M.twistρEquivCharTwist χ v = ofTwist v :=
  (transportEquiv_symm_apply _ _ v).trans (linearEquiv_apply v)

@[simp]
theorem twistρEquivCharTwist_symm_apply (v : V) :
    (M.twistρEquivCharTwist χ).symm v = toTwist χ.toLieCharacter v :=
  (transportEquiv_apply _ _ v).trans (linearEquiv_symm_apply v)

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
  toFun S := ⟨lieSubmoduleOrderIso χ.toLieCharacter V S.toLieSubmodule, fun a _ hv ↦
    apply_mem_of_charTwist_apply_mem (χ := χ.toMonoidHom)
      (p := (lieSubmoduleOrderIso χ.toLieCharacter V S.toLieSubmodule).toSubmodule) (fun a v hv ↦ by
        rw [LieSubmodule.mem_toSubmodule, mem_lieSubmoduleOrderIso] at hv ⊢
        rw [← twist_ρ_toTwist]
        exact S.apply_mem a hv) a hv⟩
  invFun S := ⟨(lieSubmoduleOrderIso χ.toLieCharacter V).symm S.toLieSubmodule, fun a v hv ↦ by
    rw [mem_lieSubmoduleOrderIso_symm] at hv ⊢
    rw [ofTwist_twist_ρ]
    exact S.toLieSubmodule.smul_mem _ (S.apply_mem a hv)⟩
  left_inv S := GKSubmodule.toLieSubmodule_injective (OrderIso.symm_apply_apply _ _)
  right_inv S := GKSubmodule.toLieSubmodule_injective (OrderIso.apply_symm_apply _ _)
  map_rel_iff' := GKSubmodule.toLieSubmodule_le_toLieSubmodule.symm.trans <|
    (lieSubmoduleOrderIso χ.toLieCharacter V).map_rel_iff.trans
      GKSubmodule.toLieSubmodule_le_toLieSubmodule

@[simp]
theorem mem_gkSubmoduleTwistOrderIso {S : GKSubmodule (M.twist χ)} {v : V} :
    v ∈ M.gkSubmoduleTwistOrderIso χ S ↔ toTwist χ.toLieCharacter v ∈ S := by
  rw [← GKSubmodule.mem_toLieSubmodule, ← GKSubmodule.mem_toLieSubmodule]
  exact mem_lieSubmoduleOrderIso

@[simp]
theorem mem_gkSubmoduleTwistOrderIso_symm {S : GKSubmodule M}
    {v : LieCharacterTwist χ.toLieCharacter V} :
    v ∈ (M.gkSubmoduleTwistOrderIso χ).symm S ↔ ofTwist v ∈ S := by
  rw [← GKSubmodule.mem_toLieSubmodule, ← GKSubmodule.mem_toLieSubmodule]
  exact mem_lieSubmoduleOrderIso_symm

/-- **The twist is irreducible exactly when `M` is.** -/
@[simp]
theorem isIrreducible_twist_iff : (M.twist χ).IsIrreducible ↔ M.IsIrreducible :=
  (M.gkSubmoduleTwistOrderIso χ).isSimpleOrder_iff

/-- **The twist is a Harish-Chandra module exactly when `M` is.** -/
@[simp]
theorem isHarishChandraModule_twist_iff :
    (M.twist χ).IsHarishChandraModule ↔ M.IsHarishChandraModule := by
  rw [isHarishChandraModule_iff, isHarishChandraModule_iff, hasFiniteMultiplicities_twist_iff]
  refine and_congr_right fun _ ↦
    (LieCharacterTwist.linearEquiv χ.toLieCharacter V).toEquiv.finsetCongr.exists_congr fun s ↦ ?_
  rw [← map_eq_top_iff (lieSubmoduleOrderIso χ.toLieCharacter V), lieSubmoduleOrderIso_lieSpan,
    Equiv.finsetCongr_apply, Finset.coe_map, Equiv.coe_toEmbedding, LinearEquiv.coe_toEquiv]
  simp only [linearEquiv_apply]

variable {M} in
/-- A morphism of `(𝔤, K)`-modules is also a morphism of the twists by `χ`. -/
def Hom.twist (f : M.Hom N) : (M.twist χ).Hom (N.twist χ) where
  toLieModuleHom := LieCharacterTwist.map χ.toLieCharacter f.toLieModuleHom
  map_ρ a v := ofTwist_injective (by simp)

variable {M} in
@[simp]
theorem Hom.ofTwist_twist_apply (f : M.Hom N) (v : LieCharacterTwist χ.toLieCharacter V) :
    ofTwist (f.twist χ v) = f (ofTwist v) := by
  rw [Hom.twist, Hom.coe_mk, ofTwist_map, Hom.coe_toLieModuleHom]

variable {M} in
theorem Hom.twist_injective {f : M.Hom N} (hf : Function.Injective f) :
    Function.Injective (f.twist χ) := fun v w h ↦
  ofTwist_injective (hf (by simpa using congrArg ofTwist h))

variable {M} in
theorem Hom.twist_surjective {f : M.Hom N} (hf : Function.Surjective f) :
    Function.Surjective (f.twist χ) := fun w ↦ by
  obtain ⟨v, hv⟩ := hf (ofTwist w)
  exact ⟨toTwist χ.toLieCharacter v, ofTwist_injective (by simpa using hv)⟩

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
  toLieModuleHom := (equivOfEqZero V (h ▸ PairCharacter.toLieCharacter_one)).toLieModuleHom
  map_ρ a v := by
    have ha : χ.toMonoidHom a = 1 := by simp [h]
    rw [LieModuleEquiv.coe_toLieModuleHom, equivOfEqZero_apply, equivOfEqZero_apply,
      ofTwist_twist_ρ, ha, Units.val_one, one_smul]

variable {χ} in
@[simp]
theorem twistOne_apply (h : χ = 1) (v : LieCharacterTwist χ.toLieCharacter V) :
    M.twistOne h v = ofTwist v := by
  rw [twistOne, Hom.coe_mk, LieModuleEquiv.coe_toLieModuleHom, equivOfEqZero_apply]

variable {χ} in
theorem twistOne_bijective (h : χ = 1) : Function.Bijective (M.twistOne h) := by
  rw [twistOne, Hom.coe_mk, LieModuleEquiv.coe_toLieModuleHom]
  exact ⟨LieModuleEquiv.injective _, LieModuleEquiv.surjective _⟩

/-- The twist by a character `ω` of `K`, regarded as a character of the pair, is `M.charTwist ω`. -/
def twistOfMonoidHom (ω : K →* kˣ) : (M.twist (.ofMonoidHom ω)).Hom (M.charTwist ω) where
  toLieModuleHom := (equivOfEqZero V (PairCharacter.toLieCharacter_ofMonoidHom ω)).toLieModuleHom
  map_ρ a v := by
    rw [LieModuleEquiv.coe_toLieModuleHom, equivOfEqZero_apply, equivOfEqZero_apply,
      ofTwist_twist_ρ, PairCharacter.toMonoidHom_ofMonoidHom, charTwist_ρ, charTwist_apply_apply]

@[simp]
theorem twistOfMonoidHom_apply (ω : K →* kˣ)
    (v : LieCharacterTwist (PairCharacter.ofMonoidHom ω : PairCharacter Ad).toLieCharacter V) :
    M.twistOfMonoidHom ω v = ofTwist v := by
  rw [twistOfMonoidHom, Hom.coe_mk, LieModuleEquiv.coe_toLieModuleHom, equivOfEqZero_apply]

theorem twistOfMonoidHom_bijective (ω : K →* kˣ) :
    Function.Bijective (M.twistOfMonoidHom ω) := by
  rw [twistOfMonoidHom, Hom.coe_mk, LieModuleEquiv.coe_toLieModuleHom]
  exact ⟨LieModuleEquiv.injective _, LieModuleEquiv.surjective _⟩

/-- Twisting by `χ` and then by `ψ` is twisting by the product. -/
def twistTwist : ((M.twist χ).twist ψ).Hom (M.twist (ψ * χ)) where
  toLieModuleHom := (twistTwistEquiv χ.toLieCharacter V ψ.toLieCharacter).toLieModuleHom
  map_ρ a v := ofTwist_injective <| by
    rw [LieModuleEquiv.coe_toLieModuleHom, ofTwist_twistTwistEquiv, ofTwist_twist_ρ]
    simp [mul_smul]

@[simp]
theorem ofTwist_twistTwist_apply
    (v : LieCharacterTwist ψ.toLieCharacter (LieCharacterTwist χ.toLieCharacter V)) :
    ofTwist (M.twistTwist χ ψ v) = ofTwist (ofTwist v) := by
  rw [twistTwist, Hom.coe_mk, LieModuleEquiv.coe_toLieModuleHom, ofTwist_twistTwistEquiv]

theorem twistTwist_bijective : Function.Bijective (M.twistTwist χ ψ) := by
  rw [twistTwist, Hom.coe_mk, LieModuleEquiv.coe_toLieModuleHom]
  exact ⟨LieModuleEquiv.injective _, LieModuleEquiv.surjective _⟩

/-- Twisting by `χ` and then by `χ⁻¹` gives back `M`. -/
def untwist : ((M.twist χ).twist χ⁻¹).Hom M :=
  (M.twistOne (inv_mul_cancel χ)).comp (M.twistTwist χ χ⁻¹)

@[simp]
theorem untwist_apply
    (v : LieCharacterTwist χ⁻¹.toLieCharacter (LieCharacterTwist χ.toLieCharacter V)) :
    M.untwist χ v = ofTwist (ofTwist v) := by
  simp [untwist]

theorem untwist_bijective : Function.Bijective (M.untwist χ) := by
  rw [untwist, Hom.coe_comp]
  exact (M.twistOne_bijective _).comp (M.twistTwist_bijective χ χ⁻¹)

end TauCeti.GKModule
