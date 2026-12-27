/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.NoncommCoprod
public import TauCeti.GroupTheory.GroupAction.Involution
public import TauCeti.RepresentationTheory.LinearCharacter.Eigenspace

/-!
# Quadratic twists of a representation by an involution

Let `ρ` be a representation of a monoid `G` on a module `V`, let `w` be an involution of `V`
commuting with every `ρ g`, and let `ε : G →* ℤˣ` be a sign character. The **quadratic twist**
of `ρ` by `w` along `ε` is the representation

`g ↦ w ^ e(g) ρ(g)`, where `ε g = (-1) ^ e(g)`,

here `Representation.quadraticTwist`. For `w = -1` it is the twist of `ρ` by the character `ε`
(`Representation.quadraticTwist_neg_one_left`), for trivial `ε` it is `ρ`, and on the kernel of `ε`
it agrees with `ρ`. This is the action on cohomology of the twist of a variety `X` by the cocycle
`g ↦ w ^ e(g)`, transported to the cohomology of `X`: for an involutive cocycle the twisted
Galois action on `H¹(X)` is `(w^*) ^ e(g) ∘ ρ(g)`.

Suppose further that a group `A` acts on `V` through `δ` (the rotations), that `w` conjugates `δ a`
to `δ a⁻¹` (a reflection), and that `ρ g` conjugates `δ a` to `δ (a ^ ε(g))`. This is the situation
of a cyclic cover with a reflection defined over a field `L` that contains `ζ + ζ⁻¹` for a primitive
`n`-th root of unity `ζ`, whose rotations by the roots of unity `μ_n` are defined over `M = L(μ_n)`:
each element of `Gal(M / L)` fixes or inverts `μ_n`, and `ε` is the corresponding sign. Then the
twisted action commutes with every rotation (`Representation.commute_quadraticTwist_of_conj`),
although `ρ` itself does not. Consequently, for each character `θ` of `A`, the `θ`-eigensubmodule of
the rotations is stable under the twisted action (`Representation.quadraticTwistCharEigenspaceRep`).
This fails for `ρ` itself: when `ε g = -1`, the operator `ρ g` conjugates each rotation `δ a` to
`δ a⁻¹`. The reflection `w` maps the `θ`-eigensubmodule onto the `θ⁻¹`-eigensubmodule and commutes
with the twisted action, so the two are equivalent representations
(`Representation.quadraticTwistCharEigenspaceRepEquivInv`). For the integral form of the same
construction, the twisted action acts on the `θ`-coinvariants `Representation.CharCoinvariants δ θ`
through `Representation.charCoinvariantsRep`, with `Representation.commute_quadraticTwist_of_conj`
as its commutation hypothesis.

## Main definitions

* `Representation.quadraticTwist`: the twist `g ↦ w ^ e(g) ρ(g)` of `ρ` by `w` along `ε`.
* `Representation.IntertwiningMap.quadraticTwist`, `Representation.Equiv.quadraticTwist`: an
  intertwining map or an equivalence that carries `w` to `w'`, between the twists by `w` and `w'`.
* `Representation.quadraticTwistCharEigenspaceRep`: the twisted action on the `θ`-eigensubmodule of
  the rotations.
* `Representation.quadraticTwistCharEigenspaceRepEquivInv`: the reflection, as an equivalence
  between the twisted actions on the `θ`- and `θ⁻¹`-eigensubmodules.

## Main results

* `Representation.quadraticTwist_apply`: the twisted action is `ρ g` or `w * ρ g`, according to
  the sign `ε g`.
* `Representation.quadraticTwist_one_right`, `Representation.quadraticTwist_one_left`,
  `Representation.quadraticTwist_comp_subtype_mker`: the twist along the trivial character and the
  twist by the trivial involution are `ρ`, and the twist agrees with `ρ` on the kernel of `ε`.
* `Representation.quadraticTwist_quadraticTwist`: twisting by `w` along `ε` and then `ε'` is
  twisting along `ε' * ε`; in particular twisting twice along `ε` gives back `ρ`.
* `Representation.quadraticTwist_comp`, `Representation.quadraticTwistCharEigenspaceRep_comp`:
  twisting commutes with restriction along a homomorphism.
* `Representation.quadraticTwist_neg_one_left`: the twist by `-1` is the twist by the character `ε`.
* `Representation.commute_quadraticTwist`: the twisted action commutes with `w`.
* `Representation.commute_quadraticTwist_of_conj`: the twisted action commutes with the rotations.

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
def quadraticTwist : Representation k G V :=
  ((intUnitsHomOfMulSelfEqOne w hw).noncommCoprod ρ fun u g ↦
    (commute_intUnitsHomOfMulSelfEqOne hw (hρw g) u).symm).comp (ε.prod (MonoidHom.id G))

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
theorem quadraticTwist_one_right : ρ.quadraticTwist w hw 1 hρw = ρ :=
  MonoidHom.ext fun _ ↦ quadraticTwist_apply_of_eq_one ρ w hw 1 hρw rfl

/-- **The twist by the trivial involution is the original representation.** -/
@[simp]
theorem quadraticTwist_one_left (hw : (1 : Module.End k V) * 1 = 1)
    (hρw : ∀ g, Commute (ρ g) 1) : ρ.quadraticTwist 1 hw ε hρw = ρ :=
  MonoidHom.ext fun _ ↦ by simp [quadraticTwist_apply]

/-- **The twist agrees with the original representation on the kernel of the sign character.** -/
@[simp]
theorem quadraticTwist_comp_subtype_mker :
    (ρ.quadraticTwist w hw ε hρw).comp (MonoidHom.mker ε).subtype =
      ρ.comp (MonoidHom.mker ε).subtype :=
  MonoidHom.ext fun g ↦ quadraticTwist_apply_of_eq_one ρ w hw ε hρw g.property

/-- **Restricting a twist** along a homomorphism `f` twists the restriction, along the restricted
sign character. -/
theorem quadraticTwist_comp {H : Type*} [Monoid H] (f : H →* G) :
    (ρ.quadraticTwist w hw ε hρw).comp f =
      quadraticTwist (ρ.comp f) w hw (ε.comp f) fun h ↦ hρw (f h) :=
  MonoidHom.ext fun h ↦ by simp [quadraticTwist_apply]

/-- On a vector fixed by `w`, the twisted action is the original one. -/
theorem quadraticTwist_apply_apply_of_apply_eq_self (g : G) {v : V} (hv : w v = v) :
    ρ.quadraticTwist w hw ε hρw g v = ρ g v := by
  rcases Int.units_eq_one_or (ε g) with h | h
  · simp [h]
  · rw [quadraticTwist_apply_of_eq_neg_one ρ w hw ε hρw h, ← (hρw g).eq, mul_apply_eq_comp, hv]

/-- **The involution commutes with the twisted action.** -/
theorem commute_quadraticTwist (g : G) : Commute (ρ.quadraticTwist w hw ε hρw g) w := by
  rw [quadraticTwist_apply]
  split_ifs
  exacts [hρw g, (Commute.refl w).mul_left (hρw g)]

/-- **Twisting twice by the same involution** along `ε` and then `ε'` is twisting along `ε' * ε`. -/
theorem quadraticTwist_quadraticTwist (ε' : G →* ℤˣ)
    (h : ∀ g, Commute (ρ.quadraticTwist w hw ε hρw g) w) :
    (ρ.quadraticTwist w hw ε hρw).quadraticTwist w hw ε' h =
      ρ.quadraticTwist w hw (ε' * ε) hρw :=
  MonoidHom.ext fun g ↦ by
    rcases Int.units_eq_one_or (ε g) with h₁ | h₁ <;>
      rcases Int.units_eq_one_or (ε' g) with h₂ | h₂ <;> simp [h₁, h₂, ← mul_assoc, hw]

/-- **Twisting twice along the same sign character** gives back the original representation. -/
@[simp]
theorem quadraticTwist_quadraticTwist_self
    (h : ∀ g, Commute (ρ.quadraticTwist w hw ε hρw g) w) :
    (ρ.quadraticTwist w hw ε hρw).quadraticTwist w hw ε h = ρ := by
  have hε : ε * ε = 1 := MonoidHom.ext fun g ↦ Int.units_mul_self (ε g)
  simp [quadraticTwist_quadraticTwist, hε]

section Functoriality

variable {ρ w} {W : Type*} [AddCommMonoid W] [Module k W] {σ : Representation k G W}
  {w' : Module.End k W} (hw' : w' * w' = 1) (hσw : ∀ g, Commute (σ g) w')

/-- **An intertwining map that carries `w` to `w'` intertwines the twists** of `ρ` by `w` and of
`σ` by `w'` along the same sign character. -/
def IntertwiningMap.quadraticTwist (f : IntertwiningMap ρ σ) (hf : ∀ v, f (w v) = w' (f v)) :
    IntertwiningMap (ρ.quadraticTwist w hw ε hρw) (σ.quadraticTwist w' hw' ε hσw) where
  __ := f.toLinearMap
  isIntertwining' g := LinearMap.ext fun v ↦ by
    rcases Int.units_eq_one_or (ε g) with h | h <;> simp [h, hf, f.isIntertwining]

/-- The map between the twists induced by an intertwining map `f` acts as `f`. -/
@[simp]
theorem IntertwiningMap.quadraticTwist_apply (f : IntertwiningMap ρ σ)
    (hf : ∀ v, f (w v) = w' (f v)) (v : V) :
    f.quadraticTwist hw ε hρw hw' hσw hf v = f v :=
  (rfl)

/-- **An equivalence that carries `w` to `w'` is an equivalence of the twists** of `ρ` by `w` and
of `σ` by `w'` along the same sign character. -/
def Equiv.quadraticTwist (e : ρ.Equiv σ) (he : ∀ v, e (w v) = w' (e v)) :
    (ρ.quadraticTwist w hw ε hρw).Equiv (σ.quadraticTwist w' hw' ε hσw) :=
  .mk e.toLinearEquiv (e.toIntertwiningMap.quadraticTwist hw ε hρw hw' hσw he).isIntertwining'

/-- The equivalence between the twists induced by an equivalence `e` acts as `e`. -/
@[simp]
theorem Equiv.quadraticTwist_apply (e : ρ.Equiv σ) (he : ∀ v, e (w v) = w' (e v)) (v : V) :
    e.quadraticTwist hw ε hρw hw' hσw he v = e v :=
  (rfl)

/-- The inverse of the equivalence between the twists induced by `e` acts as the inverse of `e`. -/
@[simp]
theorem Equiv.quadraticTwist_symm_apply (e : ρ.Equiv σ) (he : ∀ v, e (w v) = w' (e v)) (v : W) :
    (e.quadraticTwist hw ε hρw hw' hσw he).symm v = e.symm v :=
  (rfl)

end Functoriality

end Twist

section Neg

/-- On a vector negated by `w`, the twisted action is the original one multiplied by the sign. -/
theorem quadraticTwist_apply_apply_of_apply_eq_neg [CommSemiring k] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (w : Module.End k V) (hw : w * w = 1) (ε : G →* ℤˣ)
    (hρw : ∀ g, Commute (ρ g) w) (g : G) {v : V} (hv : w v = -v) :
    ρ.quadraticTwist w hw ε hρw g v = ((ε g : ℤˣ) : ℤ) • ρ g v := by
  rcases Int.units_eq_one_or (ε g) with h | h
  · simp [h]
  · rw [quadraticTwist_apply_of_eq_neg_one ρ w hw ε hρw h, ← (hρw g).eq, mul_apply_eq_comp, hv,
      h, map_neg]
    simp

/-- **The twist by `-1` is the twist by the sign character**, viewed with values in `k`. -/
theorem quadraticTwist_neg_one_left [CommRing k] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (ε : G →* ℤˣ) :
    ρ.quadraticTwist (-1) (by simp) ε (fun _ ↦ Commute.neg_one_right _) =
      charTwist ((Units.map (Int.castRingHom k : ℤ →* k)).comp ε) ρ :=
  MonoidHom.ext fun g ↦ LinearMap.ext fun v ↦ by
    rw [quadraticTwist_apply_apply_of_apply_eq_neg ρ (-1) _ ε _ g (by simp), charTwist_apply,
      LinearMap.smul_apply]
    simp [Units.coe_map, Int.cast_smul_eq_zsmul]

end Neg

section Rotation

variable [CommSemiring k] [AddCommMonoid V] [Module k V] [Group A]

variable (ρ : Representation k G V) (w : Module.End k V) (hw : w * w = 1) (ε : G →* ℤˣ)
  (hρw : ∀ g, Commute (ρ g) w) (δ : Representation k A V)

/-- **The twisted action commutes with the rotations.** If the reflection `w` conjugates `δ a` to
`δ a⁻¹`, and `ρ g` conjugates `δ a` to `δ (a ^ ε(g))`, then the twisted operator
`w ^ e(g) ρ(g)` commutes with the rotation `δ a`. -/
theorem commute_quadraticTwist_of_conj {g : G} {a : A} (hwδ : w * δ a = δ a⁻¹ * w)
    (hρδ : ρ g * δ a = δ (a ^ ((ε g : ℤˣ) : ℤ)) * ρ g) :
    Commute (ρ.quadraticTwist w hw ε hρw g) (δ a) := by
  rcases Int.units_eq_one_or (ε g) with h | h
  · rw [quadraticTwist_apply_of_eq_one ρ w hw ε hρw h]
    exact (commute_iff_eq _ _).2 (by simpa [h] using hρδ)
  · rw [quadraticTwist_apply_of_eq_neg_one ρ w hw ε hρw h]
    rw [h, Units.val_neg, Units.val_one, zpow_neg_one] at hρδ
    -- The involution `w` is its own inverse, so it also conjugates `δ a⁻¹` to `δ a`.
    have hwδ' : SemiconjBy w (δ a⁻¹) (δ a) :=
      SemiconjBy.units_inv_symm_left (a := ⟨w, w, hw, hw⟩) hwδ
    exact hwδ'.mul_left hρδ

end Rotation

section Eigenspace

variable [CommRing k] [AddCommGroup V] [Module k V] [Group A]

variable (ρ : Representation k G V) (w : Module.End k V) (hw : w * w = 1) (ε : G →* ℤˣ)
  (hρw : ∀ g, Commute (ρ g) w) (δ : Representation k A V) (hwδ : ∀ a, w * δ a = δ a⁻¹ * w)

include hwδ in
/-- The twisted operator `w ^ e(g) ρ(g)` preserves every eigensubmodule of the rotations. -/
theorem charEigenspace_le_comap_quadraticTwist (θ : A →* kˣ) {g : G}
    (hρδ : ∀ a, ρ g * δ a = δ (a ^ ((ε g : ℤˣ) : ℤ)) * ρ g) :
    δ.charEigenspace θ ≤ (δ.charEigenspace θ).comap (ρ.quadraticTwist w hw ε hρw g) :=
  fun _ hv ↦ IntertwiningMap.apply_mem_charEigenspace θ
    ⟨ρ.quadraticTwist w hw ε hρw g,
      fun a ↦ (commute_quadraticTwist_of_conj ρ w hw ε hρw δ (hwδ a) (hρδ a)).eq⟩ hv

variable (hρδ : ∀ g a, ρ g * δ a = δ (a ^ ((ε g : ℤˣ) : ℤ)) * ρ g)

/-- **The twisted action on a character eigensubmodule of the rotations.** For a character `θ`
of `A`, the twisted action `g ↦ w ^ e(g) ρ(g)` preserves the `θ`-eigensubmodule of the rotations;
this is the representation it defines there. -/
def quadraticTwistCharEigenspaceRep (θ : A →* kˣ) : Representation k G (δ.charEigenspace θ) :=
  (ρ.quadraticTwist w hw ε hρw).subrepresentation _
    fun g ↦ charEigenspace_le_comap_quadraticTwist ρ w hw ε hρw δ hwδ θ (hρδ g)

@[simp]
theorem coe_quadraticTwistCharEigenspaceRep_apply (θ : A →* kˣ) (g : G) (v : δ.charEigenspace θ) :
    (ρ.quadraticTwistCharEigenspaceRep w hw ε hρw δ hwδ hρδ θ g v : V) =
      ρ.quadraticTwist w hw ε hρw g v :=
  (rfl)

/-- Restricting the twisted action on the `θ`-eigensubmodule along a homomorphism `f` gives the
twisted action of the restriction. -/
theorem quadraticTwistCharEigenspaceRep_comp {H : Type*} [Monoid H] (f : H →* G) (θ : A →* kˣ) :
    (ρ.quadraticTwistCharEigenspaceRep w hw ε hρw δ hwδ hρδ θ).comp f =
      quadraticTwistCharEigenspaceRep (ρ.comp f) w hw (ε.comp f) (fun h ↦ hρw (f h)) δ hwδ
        (fun h ↦ hρδ (f h)) θ :=
  MonoidHom.ext fun h ↦ LinearMap.ext fun v ↦ Subtype.ext <| by simp [← quadraticTwist_comp]

/-- **The reflection identifies the twisted actions on the `θ`- and `θ⁻¹`-eigensubmodules.** The
reflection `w` maps the `θ`-eigensubmodule of the rotations onto the `θ⁻¹`-eigensubmodule, and it
commutes with the twisted action. -/
def quadraticTwistCharEigenspaceRepEquivInv (θ : A →* kˣ) :
    (ρ.quadraticTwistCharEigenspaceRep w hw ε hρw δ hwδ hρδ θ).Equiv
      (ρ.quadraticTwistCharEigenspaceRep w hw ε hρw δ hwδ hρδ θ⁻¹) :=
  .mk (δ.charEigenspaceEquivInv θ hw hwδ) fun g ↦ LinearMap.ext fun v ↦ Subtype.ext <| by
    simpa using congr($((commute_quadraticTwist ρ w hw ε hρw g).eq) v).symm

@[simp]
theorem coe_quadraticTwistCharEigenspaceRepEquivInv_apply (θ : A →* kˣ) (v : δ.charEigenspace θ) :
    (ρ.quadraticTwistCharEigenspaceRepEquivInv w hw ε hρw δ hwδ hρδ θ v : V) = w v := by
  simp [quadraticTwistCharEigenspaceRepEquivInv]

@[simp]
theorem coe_quadraticTwistCharEigenspaceRepEquivInv_symm_apply (θ : A →* kˣ)
    (v : δ.charEigenspace θ⁻¹) :
    ((ρ.quadraticTwistCharEigenspaceRepEquivInv w hw ε hρw δ hwδ hρδ θ).symm v : V) = w v := by
  simp [quadraticTwistCharEigenspaceRepEquivInv]

end Eigenspace

end Representation
