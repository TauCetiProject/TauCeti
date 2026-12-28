/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.NoncommCoprod
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import TauCeti.RingTheory.WittVector.Frobenius.Basic
public import TauCeti.RingTheory.WittVector.PadicConstants

import TauCeti.RingTheory.WittVector.MapEquiv

/-!
# Group actions on Witt vectors

Let a monoid `G` act on a commutative ring `R` by ring endomorphisms. Then `G` acts on the
`p`-typical Witt vectors `W(R)` by ring endomorphisms, `g` acting by the map `W(g)` of Witt vectors
induced by `g`, that is coordinatewise. For instance the absolute Galois group of `ℚ_p` acts this
way on `A_inf = W(O_C♭)` and on `W(C♭)`, through its action on the tilt.

Since `W(g)` is natural in `g`, this action commutes with the Witt-vector Frobenius `φ`, and with
its inverse when `R` is perfect of characteristic `p`. Hence the monoid `ℕ × G` (with `ℕ` written
multiplicatively) acts on `W(R)` by ring endomorphisms, `(n, g)` acting by `φ ^ n ∘ g`.

## Main definitions

* `WittVector.mapMonoidHom`: `g ↦ W(g)`, a monoid homomorphism from `G` to the ring
  endomorphisms of `W(R)`.
* `WittVector.mulSemiringAction`: the action of `G` on `W(R)` by ring endomorphisms.
* `WittVector.frobeniusPowSMulHom`: the action of `ℕ × G` on `W(R)`, `(n, g) ↦ φ ^ n ∘ g`, as a
  monoid homomorphism to the ring endomorphisms of `W(R)`.

## Main results

* `WittVector.coeff_smul`: `G` acts on Witt coordinates.
* `WittVector.smul_teichmuller`: `g • [r] = [g • r]`.
* `WittVector.frobenius_smul`, `WittVector.frobeniusEquiv_symm_smul`: the action commutes with
  Frobenius and with its inverse; `WittVector.frobeniusEquiv_pow_smul` and
  `WittVector.frobeniusEquiv_pow_symm_smul` are the versions for `φ ^ a` and its inverse.
* `WittVector.smul_padicConstants`: in characteristic `p`, the action fixes the `p`-adic constants.
* `WittVector.smulCommClass_padicInt`: in characteristic `p`, the action is `ℤ_[p]`-linear.
* `WittVector.map_smul_of_map_smul`: an equivariant ring homomorphism `f` induces an equivariant
  map `W(f)`.
-/

public section

namespace WittVector

variable {p : ℕ} [Fact p.Prime] {G R : Type*} [Monoid G] [CommRing R] [MulSemiringAction G R]

variable (p G R) in
/-- A monoid acting on `R` by ring endomorphisms maps to the ring endomorphisms of `W(R)`: `g` goes
to the map `W(g)` of Witt vectors induced by `g`, which acts on every Witt coordinate. -/
noncomputable def mapMonoidHom : G →* (WittVector p R →+* WittVector p R) where
  toFun g := map (MulSemiringAction.toRingHom G R g)
  map_one' := by
    rw [RingHom.one_def, ← map_id]
    exact congrArg map (RingHom.ext (one_smul G))
  map_mul' g h := by
    rw [RingHom.mul_def, ← map_comp]
    exact congrArg map (RingHom.ext (mul_smul g h))

@[simp]
theorem mapMonoidHom_apply (g : G) :
    mapMonoidHom p G R g = map (MulSemiringAction.toRingHom G R g) :=
  (rfl)

/-- A monoid acting on `R` by ring endomorphisms acts on the Witt vectors `W(R)` by ring
endomorphisms: `g` acts by the map `W(g)` of Witt vectors induced by `g`, that is on every Witt
coordinate. -/
noncomputable instance mulSemiringAction : MulSemiringAction G (WittVector p R) :=
  MulSemiringAction.compHom (WittVector p R) (mapMonoidHom p G R)

theorem smul_def (g : G) (x : WittVector p R) :
    g • x = map (MulSemiringAction.toRingHom G R g) x :=
  (rfl)

/-- `G` acts on the Witt coordinates. -/
@[simp]
theorem coeff_smul (g : G) (x : WittVector p R) (n : ℕ) : (g • x).coeff n = g • x.coeff n :=
  map_coeff _ x n

/-- `g • [r] = [g • r]` on Teichmüller representatives. -/
@[simp]
theorem smul_teichmuller (g : G) (r : R) : g • teichmuller p r = teichmuller p (g • r) :=
  map_teichmuller _ _ r

/-- The action of `G` commutes with the Witt-vector Frobenius. -/
@[simp]
theorem frobenius_smul (g : G) (x : WittVector p R) : frobenius (g • x) = g • frobenius x :=
  (map_frobenius _ x).symm

/-- `W(f)` intertwines the actions of `G` on `W(R)` and `W(S)` when the ring homomorphism `f`
intertwines the actions on `R` and `S`. -/
theorem map_smul_of_map_smul {S : Type*} [CommRing S] [MulSemiringAction G S] {f : R →+* S}
    (hf : ∀ (g : G) (r : R), f (g • r) = g • f r) (g : G) (x : WittVector p R) :
    map f (g • x) = g • map f x := by
  rw [smul_def, smul_def, ← RingHom.comp_apply, ← RingHom.comp_apply, ← map_comp, ← map_comp]
  exact congrArg (fun φ ↦ map φ x) (RingHom.ext (hf g))

/-- The action of `G` on the Witt vectors of a ring of characteristic `p` fixes the `p`-adic
constants. -/
@[simp]
theorem smul_padicConstants [CharP R p] (g : G) (z : ℤ_[p]) :
    g • TauCeti.WittVector.padicConstants p R z = TauCeti.WittVector.padicConstants p R z := by
  rw [smul_def, TauCeti.WittVector.map_padicConstants]

/-- The action of `G` on the Witt vectors of a ring of characteristic `p` is `ℤ_[p]`-linear, for any
`ℤ_[p]`-algebra structure, since the maps `W(g)` fix the image of `ℤ_[p]`. -/
instance smulCommClass_padicInt [CharP R p] [Algebra ℤ_[p] (WittVector p R)] :
    SMulCommClass G ℤ_[p] (WittVector p R) :=
  ⟨fun g z x ↦ by
    rw [Algebra.smul_def, Algebra.smul_def, smul_mul',
      TauCeti.WittVector.algebraMap_eq_padicConstants, smul_padicConstants]⟩

section Perfect

variable [CharP R p] [PerfectRing R p]

/-- The action of `G` commutes with the inverse of the Witt-vector Frobenius of a perfect ring. -/
@[simp]
theorem frobeniusEquiv_symm_smul (g : G) (x : WittVector p R) :
    (frobeniusEquiv p R).symm (g • x) = g • (frobeniusEquiv p R).symm x :=
  (map_frobeniusEquiv_symm _ x).symm

/-- The action of `G` commutes with the powers of the Witt-vector Frobenius of a perfect ring. -/
@[simp]
theorem frobeniusEquiv_pow_smul (a : ℕ) (g : G) (x : WittVector p R) :
    (frobeniusEquiv p R ^ a) (g • x) = g • (frobeniusEquiv p R ^ a) x := by
  rw [RingAut.coe_pow]
  exact Function.Commute.iterate_left (f := frobeniusEquiv p R) (g := (g • ·))
    (frobenius_smul g) a x

/-- The action of `G` commutes with the inverses of the powers of the Witt-vector Frobenius of a
perfect ring. -/
@[simp]
theorem frobeniusEquiv_pow_symm_smul (a : ℕ) (g : G) (x : WittVector p R) :
    (frobeniusEquiv p R ^ a).symm (g • x) = g • (frobeniusEquiv p R ^ a).symm x := by
  rw [RingEquiv.symm_apply_eq, frobeniusEquiv_pow_smul, RingEquiv.apply_symm_apply]

end Perfect

/-- Powers of the Witt-vector Frobenius commute with the action of `G`. -/
private theorem commute_powersHom_frobenius_mapMonoidHom (n : Multiplicative ℕ) (g : G) :
    Commute (powersHom _ frobenius n) (mapMonoidHom p G R g) :=
  RingHom.ext fun x ↦ by
    simpa [RingHom.coe_pow, ← smul_def] using Function.Commute.iterate_left
      (f := frobenius) (g := (g • ·)) (frobenius_smul g) n.toAdd x

variable (p G R) in
/-- **The action of `ℕ × G` on `W(R)`**: the monoid `ℕ × G`, with `ℕ` written multiplicatively,
acts on `W(R)` by ring endomorphisms, `(n, g)` acting by `φ ^ n ∘ g` with `φ` the Witt-vector
Frobenius. This is an action because `φ` commutes with the action of `G`. -/
noncomputable def frobeniusPowSMulHom :
    Multiplicative ℕ × G →* (WittVector p R →+* WittVector p R) :=
  MonoidHom.noncommCoprod (powersHom _ frobenius) (mapMonoidHom p G R)
    commute_powersHom_frobenius_mapMonoidHom

/-- `(n, g) ∈ ℕ × G` acts on `W(R)` by `φ ^ n ∘ g`. -/
@[simp]
theorem frobeniusPowSMulHom_apply (x : Multiplicative ℕ × G) (w : WittVector p R) :
    frobeniusPowSMulHom p G R x w = frobenius^[x.1.toAdd] (x.2 • w) := by
  rw [frobeniusPowSMulHom, MonoidHom.noncommCoprod_apply, RingHom.coe_mul, Function.comp_apply,
    powersHom_apply, RingHom.coe_pow, mapMonoidHom_apply, ← smul_def]

end WittVector
