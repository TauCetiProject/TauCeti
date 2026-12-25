/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupAction.Involution
public import TauCeti.RepresentationTheory.LinearCharacter.Eigenspace

/-!
# Quadratic twists of a representation by an involution

Let `ρ` be a representation of a monoid `G` on a module `V`, let `w` be an involution of `V`
commuting with every `ρ g`, and let `ε : G →* ℤˣ` be a sign character. The **quadratic twist**
of `ρ` by `w` along `ε` is the representation

`g ↦ w ^ e(g) ρ(g)`, where `ε g = (-1) ^ e(g)`,

here `Representation.quadraticTwist`. For `w = -1` it is the twist of `ρ` by the character `ε`
(`Representation.quadraticTwist_neg_one`), for trivial `ε` it is `ρ`, and on the kernel of `ε` it
agrees with `ρ`. This is the action on cohomology of the twist of a variety `X` by the cocycle
`g ↦ w ^ e(g)`, transported to the cohomology of `X`: for an involutive cocycle the twisted
Galois action on `H¹(X)` is `(w^*) ^ e(g) ∘ ρ(g)`.

Suppose further that a group `A` acts on `V` through `δ` (the rotations), that `w` conjugates
`δ a` to `δ a⁻¹` (a reflection), and that `ρ g` conjugates `δ a` to `δ (a ^ ε(g))`. This is the
situation of a cyclic cover with a reflection defined over a field `L`, whose rotations by the
roots of unity `μ_n` are defined over `M = L(μ_n)`, with `ε` the character of `Gal(M / L)` on
`μ_n`. Then the twisted action commutes with every rotation
(`Representation.commute_quadraticTwist`), although `ρ` itself does not. Consequently, for each
character `θ` of `A`, the `θ`-eigensubmodule of the rotations is stable under the twisted action
(`Representation.quadraticTwistCharEigenspace`). This fails for `ρ` itself: when `ε g = -1`, the
operator `ρ g` conjugates each rotation `δ a` to `δ a⁻¹`. The reflection `w` maps the
`θ`-eigensubmodule onto the `θ⁻¹`-eigensubmodule and commutes with the twisted action, so the two
are equivalent representations (`Representation.quadraticTwistCharEigenspaceEquiv`). For the
integral form of the same construction, the twisted action acts on the `θ`-coinvariants
`Representation.CharCoinvariants δ θ` through `Representation.charCoinvariantsRep`, with
`Representation.commute_quadraticTwist` as its commutation hypothesis.

## Main definitions

* `Representation.quadraticTwist`: the twist `g ↦ w ^ e(g) ρ(g)` of `ρ` by `w` along `ε`.
* `Representation.quadraticTwistCharEigenspace`: the twisted action on the `θ`-eigensubmodule of
  the rotations.
* `Representation.quadraticTwistCharEigenspaceEquiv`: the reflection, as an equivalence between the
  twisted actions on the `θ`- and `θ⁻¹`-eigensubmodules.

## Main results

* `Representation.quadraticTwist_apply`: the twisted action is `ρ g` or `w * ρ g`, according to
  the sign `ε g`.
* `Representation.quadraticTwist_one`, `Representation.quadraticTwist_comp_subtype_mker`: the twist
  along the trivial character is `ρ`, and the twist agrees with `ρ` on the kernel of `ε`.
* `Representation.quadraticTwist_neg_one`: the twist by `-1` is the twist by the character `ε`.
* `Representation.commute_quadraticTwist`: the twisted action commutes with the rotations.
* `Representation.apply_mem_charEigenspace_inv`: the reflection maps the `θ`-eigensubmodule of the
  rotations into the `θ⁻¹`-eigensubmodule.

## References

* B. V. Le Hung, [*A geometric prime switch for elliptic curves over totally real and CM fields*](
  https://hexagonmath.org/pdf/2610.00156v1), §3.2, equation (9) and Lemma 3.2.
-/

public section

namespace Representation

open TauCeti

variable {k G A V : Type*} [Monoid G]

section Twist

variable [CommSemiring k] [AddCommMonoid V] [Module k V] (ρ : Representation k G V)
  (w : Module.End k V) (hw : w * w = 1) (ε : G →* ℤˣ) (hρw : ∀ g, Commute (ρ g) w)

/-- **The quadratic twist of a representation by an involution.** For an involution `w` commuting
with every `ρ g` and a sign character `ε : G →* ℤˣ`, the representation `g ↦ w ^ e(g) ρ(g)`, where
`ε g = (-1) ^ e(g)`: it acts by `ρ g` when `ε g = 1` and by `w * ρ g` when `ε g = -1`. -/
def quadraticTwist : Representation k G V where
  toFun g := intUnitsHomOfMulSelfEqOne w hw (ε g) * ρ g
  map_one' := by simp
  map_mul' g h := by
    simp only [map_mul]
    rw [mul_assoc _ (ρ g), ← mul_assoc (ρ g),
      (commute_intUnitsHomOfMulSelfEqOne hw (hρw g) (ε h)).eq]
    simp only [mul_assoc]

/-- The twisted action is `ρ g` or `w * ρ g`, according to the sign `ε g`. -/
theorem quadraticTwist_apply (g : G) :
    ρ.quadraticTwist w hw ε hρw g = if ε g = 1 then ρ g else w * ρ g := by
  rcases Int.units_eq_one_or (ε g) with h | h <;>
    simp [quadraticTwist, h, (by decide : (-1 : ℤˣ) ≠ 1)]

/-- Where the sign is `1`, the twisted action is the original one. -/
@[simp]
theorem quadraticTwist_apply_of_eq_one {g : G} (h : ε g = 1) :
    ρ.quadraticTwist w hw ε hρw g = ρ g := by
  simp [quadraticTwist_apply, h]

/-- Where the sign is `-1`, the twisted action is the original one followed by `w`. -/
@[simp]
theorem quadraticTwist_apply_of_eq_neg_one {g : G} (h : ε g = -1) :
    ρ.quadraticTwist w hw ε hρw g = w * ρ g := by
  simp [quadraticTwist_apply, h, (by decide : (-1 : ℤˣ) ≠ 1)]

/-- **The twist along the trivial character is the original representation.** -/
@[simp]
theorem quadraticTwist_one : ρ.quadraticTwist w hw 1 hρw = ρ :=
  MonoidHom.ext fun _ ↦ quadraticTwist_apply_of_eq_one ρ w hw 1 hρw rfl

/-- **The twist agrees with the original representation on the kernel of the sign character.** -/
theorem quadraticTwist_comp_subtype_mker :
    (ρ.quadraticTwist w hw ε hρw).comp (MonoidHom.mker ε).subtype =
      ρ.comp (MonoidHom.mker ε).subtype :=
  MonoidHom.ext fun g ↦ quadraticTwist_apply_of_eq_one ρ w hw ε hρw g.property

/-- On a vector fixed by `w`, the twisted action is the original one. -/
theorem quadraticTwist_apply_apply_of_apply_eq_self (g : G) {v : V} (hv : w v = v) :
    ρ.quadraticTwist w hw ε hρw g v = ρ g v := by
  rcases Int.units_eq_one_or (ε g) with h | h
  · simp [h]
  · rw [quadraticTwist_apply_of_eq_neg_one ρ w hw ε hρw h, ← (hρw g).eq, mul_apply_eq_comp, hv]

/-- **The involution commutes with the twisted action.** -/
theorem commute_quadraticTwist_apply_self (g : G) :
    Commute (ρ.quadraticTwist w hw ε hρw g) w :=
  (commute_intUnitsHomOfMulSelfEqOne hw (Commute.refl w) (ε g)).symm.mul_left (hρw g)

end Twist

section Ring

variable [CommRing k] [AddCommGroup V] [Module k V] (ρ : Representation k G V) (w : Module.End k V)
  (hw : w * w = 1) (ε : G →* ℤˣ) (hρw : ∀ g, Commute (ρ g) w)

/-- On a vector negated by `w`, the twisted action is the original one multiplied by the sign. -/
theorem quadraticTwist_apply_apply_of_apply_eq_neg (g : G) {v : V} (hv : w v = -v) :
    ρ.quadraticTwist w hw ε hρw g v = ((ε g : ℤˣ) : ℤ) • ρ g v := by
  rcases Int.units_eq_one_or (ε g) with h | h
  · simp [h]
  · rw [quadraticTwist_apply_of_eq_neg_one ρ w hw ε hρw h, ← (hρw g).eq, mul_apply_eq_comp, hv,
      h, map_neg]
    simp

/-- **The twist by `-1` is the twist by the sign character**, viewed with values in `k`. -/
theorem quadraticTwist_neg_one (hw : (-1 : Module.End k V) * -1 = 1)
    (hρw : ∀ g, Commute (ρ g) (-1)) :
    ρ.quadraticTwist (-1) hw ε hρw =
      charTwist ((Units.map (Int.castRingHom k : ℤ →* k)).comp ε) ρ :=
  MonoidHom.ext fun g ↦ LinearMap.ext fun v ↦ by
    rw [quadraticTwist_apply_apply_of_apply_eq_neg ρ (-1) hw ε hρw g (by simp), charTwist_apply,
      LinearMap.smul_apply]
    simp [Units.coe_map, Int.cast_smul_eq_zsmul]

end Ring

section Rotation

variable [CommSemiring k] [AddCommMonoid V] [Module k V] [Group A]

variable (ρ : Representation k G V) (w : Module.End k V) (hw : w * w = 1) (ε : G →* ℤˣ)
  (hρw : ∀ g, Commute (ρ g) w) (δ : Representation k A V) (hwδ : ∀ a, w * δ a = δ a⁻¹ * w)
  (hρδ : ∀ g a, ρ g * δ a = δ (a ^ ((ε g : ℤˣ) : ℤ)) * ρ g)

include hwδ hρδ in
/-- **The twisted action commutes with the rotations.** If the reflection `w` conjugates `δ a` to
`δ a⁻¹`, and `ρ g` conjugates `δ a` to `δ (a ^ ε(g))`, then every twisted operator
`w ^ e(g) ρ(g)` commutes with every rotation `δ a`. -/
theorem commute_quadraticTwist (g : G) (a : A) : Commute (ρ.quadraticTwist w hw ε hρw g) (δ a) := by
  rcases Int.units_eq_one_or (ε g) with h | h
  · rw [quadraticTwist_apply_of_eq_one ρ w hw ε hρw h]
    exact (commute_iff_eq _ _).2 (by simpa [h] using hρδ g a)
  · rw [quadraticTwist_apply_of_eq_neg_one ρ w hw ε hρw h]
    have h₁ := hρδ g a
    have h₂ := hwδ a⁻¹
    rw [h, Units.val_neg, Units.val_one, zpow_neg_one] at h₁
    rw [inv_inv] at h₂
    rw [Commute, SemiconjBy, mul_assoc, h₁, ← mul_assoc, h₂, mul_assoc]

end Rotation

section Eigenspace

variable [CommRing k] [AddCommGroup V] [Module k V] [Group A]

/-- **The reflection inverts the characters of the rotations.** If `w` conjugates each rotation
`δ a` to `δ a⁻¹`, it maps the `θ`-eigensubmodule of the rotations into the `θ⁻¹`-eigensubmodule. -/
theorem apply_mem_charEigenspace_inv {δ : Representation k A V} {w : Module.End k V}
    (hwδ : ∀ a, w * δ a = δ a⁻¹ * w) {θ : A →* kˣ} {v : V}
    (hv : v ∈ δ.charEigenspace θ) : w v ∈ δ.charEigenspace θ⁻¹ := by
  rw [mem_charEigenspace_iff] at hv ⊢
  intro a
  have h := congr($(hwδ a⁻¹) v)
  simp only [mul_apply_eq_comp, inv_inv, hv, map_smul] at h
  rw [← h, inv_apply, map_inv]

variable (ρ : Representation k G V) (w : Module.End k V) (hw : w * w = 1) (ε : G →* ℤˣ)
  (hρw : ∀ g, Commute (ρ g) w) (δ : Representation k A V) (hwδ : ∀ a, w * δ a = δ a⁻¹ * w)
  (hρδ : ∀ g a, ρ g * δ a = δ (a ^ ((ε g : ℤˣ) : ℤ)) * ρ g)

include hwδ hρδ in
/-- The twisted action preserves every eigensubmodule of the rotations. -/
theorem charEigenspace_le_comap_quadraticTwist (θ : A →* kˣ) (g : G) :
    δ.charEigenspace θ ≤ (δ.charEigenspace θ).comap (ρ.quadraticTwist w hw ε hρw g) :=
  fun _ hv ↦ IntertwiningMap.apply_mem_charEigenspace θ
    ⟨ρ.quadraticTwist w hw ε hρw g, fun a ↦ (commute_quadraticTwist ρ w hw ε hρw δ hwδ hρδ g a).eq⟩
    hv

/-- **The twisted action on a character eigensubmodule of the rotations.** For a character `θ`
of `A`, the twisted action `g ↦ w ^ e(g) ρ(g)` preserves the `θ`-eigensubmodule of the rotations;
this is the representation it defines there. -/
def quadraticTwistCharEigenspace (θ : A →* kˣ) : Representation k G (δ.charEigenspace θ) :=
  (ρ.quadraticTwist w hw ε hρw).subrepresentation _
    (charEigenspace_le_comap_quadraticTwist ρ w hw ε hρw δ hwδ hρδ θ)

@[simp]
theorem coe_quadraticTwistCharEigenspace_apply (θ : A →* kˣ) (g : G) (v : δ.charEigenspace θ) :
    (ρ.quadraticTwistCharEigenspace w hw ε hρw δ hwδ hρδ θ g v : V) =
      ρ.quadraticTwist w hw ε hρw g v :=
  (rfl)

/-- The reflection, as a linear map from the `θ`-eigensubmodule to the `θ⁻¹`-eigensubmodule. -/
private def charEigenspaceReflection (θ : A →* kˣ) :
    δ.charEigenspace θ →ₗ[k] δ.charEigenspace θ⁻¹ :=
  w.restrict fun _ ↦ apply_mem_charEigenspace_inv hwδ

/-- **The reflection identifies the twisted actions on the `θ`- and `θ⁻¹`-eigensubmodules.** The
reflection `w` maps the `θ`-eigensubmodule of the rotations onto the `θ⁻¹`-eigensubmodule, and it
commutes with the twisted action. -/
def quadraticTwistCharEigenspaceEquiv (θ : A →* kˣ) :
    (ρ.quadraticTwistCharEigenspace w hw ε hρw δ hwδ hρδ θ).Equiv
      (ρ.quadraticTwistCharEigenspace w hw ε hρw δ hwδ hρδ θ⁻¹) :=
  .mk (.ofLinearMap (charEigenspaceReflection w δ hwδ θ)
      ((Submodule.inclusion (congrArg δ.charEigenspace (inv_inv θ)).le).comp
        (charEigenspaceReflection w δ hwδ θ⁻¹))
      (by ext v; simpa [charEigenspaceReflection] using congr($hw v))
      (by ext v; simpa [charEigenspaceReflection] using congr($hw v)))
    fun g ↦ LinearMap.ext fun v ↦ Subtype.ext <| by
      simpa [charEigenspaceReflection] using
        congr($((commute_quadraticTwist_apply_self ρ w hw ε hρw g).eq) v).symm

@[simp]
theorem coe_quadraticTwistCharEigenspaceEquiv_apply (θ : A →* kˣ) (v : δ.charEigenspace θ) :
    (ρ.quadraticTwistCharEigenspaceEquiv w hw ε hρw δ hwδ hρδ θ v : V) = w v :=
  (rfl)

@[simp]
theorem coe_quadraticTwistCharEigenspaceEquiv_symm_apply (θ : A →* kˣ)
    (v : δ.charEigenspace θ⁻¹) :
    ((ρ.quadraticTwistCharEigenspaceEquiv w hw ε hρw δ hwδ hρδ θ).symm v : V) = w v :=
  (rfl)

end Eigenspace

end Representation
