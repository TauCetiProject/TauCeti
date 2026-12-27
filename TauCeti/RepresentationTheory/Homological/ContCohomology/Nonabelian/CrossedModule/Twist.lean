/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.CrossedModule.Equivariant
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.Twist

/-!
# Twisting a crossed module by a cocycle

Let a group `G` with a topology act compatibly on a crossed module `∂ : T → H`
(`TauCeti.CrossedModule.IsEquivariant`), and let `c` be a continuous `1`-cocycle of `G` with values
in `H`. The **twist** `₍c₎T` is the group `T` on which `g : G` acts by

`g ⋆ x = c g • (g • x)`,

where `h • x` is the action of `H` on `T`. With the twist `₍c₎H` of `TauCeti.NonabelianH1.Twist` it
forms again a crossed module `∂ : ₍c₎T → ₍c₎H` with a compatible action of `G`.

For the map `G_sc → G` from the simply connected cover of the derived group of a connected
reductive group, `₍c₎G` is the inner form of `G` attached to `c`, and `₍c₎G_sc` is its simply
connected cover. This is the twist in the definition of the quotient `H¹_sc` of `H¹`.

## Main definitions

* `TauCeti.CrossedModule.Twist M c`: the twist `₍c₎T` of the source of the crossed module `M`, a
  group with the action `g ⋆ x = c g • (g • x)`.
* `TauCeti.CrossedModule.Twist.mulEquiv M c`: the underlying identification `₍c₎T ≃* T`.
* `TauCeti.CrossedModule.twist M c`: the crossed module `∂ : ₍c₎T → ₍c₎H`.

## Main results

* `TauCeti.CrossedModule.isEquivariant_twist`: the twisted actions of `G` are compatible with the
  twisted crossed module.

## References

* J.-P. Serre, *Galois Cohomology*, Springer, 1997, I.5.3.
* T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016), §3.4.
* M. Borovoi, *Abelian Galois cohomology of reductive groups*, Mem. Amer. Math. Soc. 626 (1998),
  §3.
-/

public section

namespace TauCeti

namespace CrossedModule

open NonabelianH1 (Cocycle)

variable {G T H : Type*} [Group G] [TopologicalSpace G] [Group T] [Group H] [TopologicalSpace H]
  [MulDistribMulAction G H]

/-- The **twist** `₍c₎T` of the source of a crossed module `M : T → H` by a cocycle `c` with values
in `H`: a copy of the group `T`, on which `g : G` acts by `x ↦ c g • (g • x)`
(`TauCeti.CrossedModule.Twist.toOriginal_smul`). -/
@[ext]
structure Twist (M : CrossedModule T H) (c : Cocycle G H) where
  /-- The element of the twist `₍c₎T` with a given underlying element of `T`. -/
  ofOriginal ::
  /-- The underlying element of `T` of an element of the twist `₍c₎T`. -/
  toOriginal : T

variable (M : CrossedModule T H) (c : Cocycle G H)

namespace Twist

variable {M c}

instance : Group (M.Twist c) :=
  Equiv.group ⟨toOriginal, ofOriginal, fun _ ↦ rfl, fun _ ↦ rfl⟩

variable (M c) in
/-- The underlying identification `₍c₎T ≃* T` of groups. It need not be `G`-equivariant: it carries
the twisted action to `x ↦ c g • (g • x)`. -/
def mulEquiv : M.Twist c ≃* T where
  toFun := toOriginal
  invFun := ofOriginal
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

@[simp]
theorem mulEquiv_apply (x : M.Twist c) : mulEquiv M c x = x.toOriginal :=
  (rfl)

@[simp]
theorem mulEquiv_symm_apply (t : T) : (mulEquiv M c).symm t = ofOriginal t :=
  (rfl)

@[simp]
theorem toOriginal_one : (1 : M.Twist c).toOriginal = 1 :=
  (rfl)

@[simp]
theorem toOriginal_mul (x y : M.Twist c) : (x * y).toOriginal = x.toOriginal * y.toOriginal :=
  (rfl)

@[simp]
theorem toOriginal_inv (x : M.Twist c) : x⁻¹.toOriginal = x.toOriginal⁻¹ :=
  (rfl)

/-- The topology of `₍c₎T` is the one of `T`. -/
instance [TopologicalSpace T] : TopologicalSpace (M.Twist c) :=
  .induced toOriginal inferInstance

@[continuity, fun_prop]
theorem continuous_toOriginal [TopologicalSpace T] :
    Continuous (toOriginal : M.Twist c → T) :=
  continuous_induced_dom

@[continuity, fun_prop]
theorem continuous_ofOriginal [TopologicalSpace T] :
    Continuous (ofOriginal : T → M.Twist c) :=
  continuous_induced_rng.2 continuous_id

instance [TopologicalSpace T] [DiscreteTopology T] : DiscreteTopology (M.Twist c) :=
  .of_continuous_injective continuous_toOriginal (mulEquiv M c).injective

variable [MulDistribMulAction G T]

/-- The twisted action `g ⋆ x = c g • (g • x)` of `G` on `₍c₎T`. -/
instance : SMul G (M.Twist c) :=
  ⟨fun g x ↦ ofOriginal (M.act (c g) (g • x.toOriginal))⟩

/-- The **twisted action**: `g ⋆ x = c g • (g • x)`. -/
@[simp]
theorem toOriginal_smul (g : G) (x : M.Twist c) :
    (g • x).toOriginal = M.act (c g) (g • x.toOriginal) :=
  (rfl)

/-- The twisted action is an action by group automorphisms. -/
instance [M.IsEquivariant G] : MulDistribMulAction G (M.Twist c) where
  smul := (· • ·)
  one_smul x := by ext; simp
  mul_smul g h x := by ext; simp [c.apply_mul, mul_smul]
  smul_mul g x y := by ext; simp [smul_mul']
  smul_one g := by ext; simp

end Twist

/-- The **twisted crossed module** `∂ : ₍c₎T → ₍c₎H`: the boundary and the action of `H` on `T` are
those of `M`, and `G` acts on both groups by the twisted actions. -/
def twist : CrossedModule (M.Twist c) (NonabelianH1.Twist c) where
  boundary := (NonabelianH1.Twist.continuousMulEquiv c).symm.toMulEquiv.toMonoidHom.comp
    (M.boundary.comp (Twist.mulEquiv M c).toMonoidHom)
  act := (MulAut.congr (Twist.mulEquiv M c).symm).toMonoidHom.comp
    (M.act.comp (NonabelianH1.Twist.continuousMulEquiv c).toMulEquiv.toMonoidHom)
  boundary_act h x := by ext; simp
  act_boundary x y := by ext; simp

@[simp]
theorem toOriginal_twist_boundary (x : M.Twist c) :
    ((M.twist c).boundary x).toOriginal = M.boundary x.toOriginal := by
  simp [twist]

@[simp]
theorem toOriginal_twist_act (h : NonabelianH1.Twist c) (x : M.Twist c) :
    ((M.twist c).act h x).toOriginal = M.act h.toOriginal x.toOriginal := by
  simp [twist]

/-- The twisted actions of `G` on `₍c₎T` and `₍c₎H` are compatible with the twisted crossed
module. -/
instance isEquivariant_twist [MulDistribMulAction G T] [M.IsEquivariant G] :
    (M.twist c).IsEquivariant G where
  boundary_smul g x := by ext; simp
  smul_act g h x := by ext; simp

end CrossedModule

end TauCeti
