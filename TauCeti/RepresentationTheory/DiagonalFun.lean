/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.FunLeft
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.ZMod
import TauCeti.LinearAlgebra.End.CharP

/-!
# Functions with the diagonal action

For a group `G` acting on a set `Y` and distributively on an abelian group `W`, the functions
`Y → W` with the diagonal action `(g • f) y = g • f (g⁻¹ • y)` form the type synonym
`TauCeti.DiagonalFun Y W`. The action is that of the representation
`Representation.funLeft` of the action on `W`. The constants embed `W` equivariantly
(`TauCeti.DiagonalFun.const`). If a prime `ℓ` kills `W`, `w ↦ z • w - w` is injective on `W` and a
power `z ^ ℓ ^ j` fixes `Y` pointwise, then `f ↦ z • f - f` is injective on the functions
(`TauCeti.DiagonalFun.smul_sub_injective`). In the Greenberg–Wiles count of Selmer groups, these
modules embed a module into a Higman-projective one of the same kind. The topology of pointwise
convergence is in `TauCeti.Topology.Algebra.GroupAction.DiagonalFun`.

## Main definitions

* `TauCeti.DiagonalFun Y W`, `TauCeti.DiagonalFun.equiv`, `TauCeti.DiagonalFun.const`.

## Main results

* `TauCeti.DiagonalFun.equiv_smul_apply`: the diagonal action.
* `TauCeti.DiagonalFun.ext`, `TauCeti.DiagonalFun.const_injective`.
* `TauCeti.DiagonalFun.smul_eq_self`, `TauCeti.DiagonalFun.smul_sub_injective`.

## Provenance

Adapted from `New.DiscreteModule.diagonalPermModule` and
`New.DiscreteModule.FiniteKilledFixedInj.diagonalPermModule` in
`src/Lib/General/Algebra/CartanMap.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0),
which descends from https://github.com/lsernau/grh-lean (Apache 2.0, Copyright 2026 Anthropic,
PBC). There `Y` is a quotient of `G` by an open normal subgroup.
-/

public section

namespace TauCeti

/-- Functions `Y → W`, to be given the diagonal action of a group acting on `Y` and `W`. -/
@[expose] def DiagonalFun (Y W : Type*) : Type _ := Y → W

namespace DiagonalFun

variable {G Y W : Type*}

instance [AddCommGroup W] : AddCommGroup (DiagonalFun Y W) :=
  inferInstanceAs (AddCommGroup (Y → W))

instance [Finite Y] [Finite W] : Finite (DiagonalFun Y W) :=
  inferInstanceAs (Finite (Y → W))

variable [AddCommGroup W]

/-- The identification of `DiagonalFun Y W` with the functions `Y → W`. -/
def equiv : DiagonalFun Y W ≃+ (Y → W) := AddEquiv.refl _

/-- Functions with the diagonal action agree when their values agree. -/
@[ext]
theorem ext {f f' : DiagonalFun Y W} (h : ∀ y, equiv f y = equiv f' y) : f = f' :=
  equiv.injective (funext h)

variable [Group G] [MulAction G Y] [DistribMulAction G W]

/-- The diagonal action, that of the representation `Representation.funLeft` of the action of
`G` on `W`. -/
instance : DistribMulAction G (DiagonalFun Y W) :=
  DistribMulAction.compHom (Y → W) ((Representation.ofDistribMulAction ℤ G W).funLeft Y)

/-- The diagonal action: `(g • f) y = g • f (g⁻¹ • y)`. -/
@[simp]
theorem equiv_smul_apply (g : G) (f : DiagonalFun Y W) (y : Y) :
    equiv (g • f) y = g • equiv f (g⁻¹ • y) :=
  -- `g • f` is `funLeft g` applied to `f`, by `DistribMulAction.compHom`
  Representation.funLeft_apply _ g (equiv f) y

/-- The constant functions, an equivariant map from `W`. -/
def const : W →+[G] DiagonalFun Y W where
  toFun w := equiv.symm fun _ ↦ w
  map_zero' := map_zero equiv.symm
  map_add' _ _ := map_add equiv.symm _ _
  map_smul' g w := by
    ext y
    simp

/-- A constant function takes its value everywhere. -/
@[simp]
theorem equiv_const_apply (w : W) (y : Y) : equiv (const (G := G) w) y = w :=
  congrFun (equiv.apply_symm_apply fun _ : Y ↦ w) y

/-- On a nonempty set, the constants are injective. -/
theorem const_injective [Nonempty Y] : Function.Injective (const (G := G) (Y := Y) (W := W)) :=
  fun w w' h ↦ by
    obtain ⟨y⟩ := ‹Nonempty Y›
    simpa using congrFun (congrArg equiv h) y

/-- An element fixing `Y` and `W` pointwise fixes the functions. -/
theorem smul_eq_self {g : G} (hY : ∀ y : Y, g • y = y) (hW : ∀ w : W, g • w = w)
    (f : DiagonalFun Y W) : g • f = f := by
  ext y
  rw [equiv_smul_apply, hW, inv_smul_eq_iff.2 (hY y).symm]

/-- If a prime `ℓ` kills `W`, `w ↦ z • w - w` is injective on `W` and `z ^ ℓ ^ j` fixes `Y`
pointwise, then `f ↦ z • f - f` is injective on the functions. -/
theorem smul_sub_injective {ℓ : ℕ} (hℓ : ℓ.Prime) (hkill : ∀ w : W, ℓ • w = 0) {z : G} {j : ℕ}
    (hY : ∀ y : Y, z ^ ℓ ^ j • y = y) (hinj : Function.Injective fun w : W ↦ z • w - w) :
    Function.Injective fun f : DiagonalFun Y W ↦ z • f - f := by
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  have : Fact ℓ.Prime := ⟨hℓ⟩
  -- `have` keeps the instance opaque: unfolding the `match` in `zmodModule` blocks coercions.
  have : Module (ZMod ℓ) W := AddCommGroup.zmodModule hkill
  let T : Module.End (ZMod ℓ) W := (DistribSMul.toAddMonoidHom W z).toZModLinearMap ℓ
  have hTw (w : W) : T w = z • w := by simp [T]
  have hT : Function.Injective ⇑(T - 1) := by
    convert hinj using 1
    exact funext fun w ↦ by rw [LinearMap.sub_apply, one_apply_eq_self, hTw]
  have hTj := Module.End.injective_pow_char_pow_sub_one hT j
  -- the map is additive, so it suffices that its kernel is trivial; `refine` identifies
  -- `f ↦ z • f - f` with the coercion of `DistribSMul.toAddMonoidHom _ z - AddMonoidHom.id _`
  refine (injective_iff_map_eq_zero
    ((DistribSMul.toAddMonoidHom (DiagonalFun Y W) z) - AddMonoidHom.id _)).2 fun f hf ↦ ?_
  rw [_root_.sub_apply, DistribSMul.toAddMonoidHom_apply, AddMonoidHom.id_apply,
    sub_eq_zero] at hf
  have hfixj : z ^ ℓ ^ j • f = f :=
    MulAction.mem_stabilizer_iff.1 (pow_mem (MulAction.mem_stabilizer_iff.2 hf) _)
  ext y
  refine hTj ?_
  have hy := congrFun (congrArg equiv hfixj) y
  rw [equiv_smul_apply, inv_smul_eq_iff.2 (hY y).symm] at hy
  rw [map_zero, Pi.zero_apply, map_zero, LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero,
    FunLike.coe_pow_eq_iterate, show ⇑T = (z • ·) from funext hTw, smul_iterate]
  exact hy

end DiagonalFun

end TauCeti
