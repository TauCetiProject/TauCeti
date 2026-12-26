/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.Abelian
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.CrossedModule.Braided
public import Mathlib.Topology.Algebra.Constructions
public import Mathlib.Topology.Instances.ZMod

/-!
# The exact sequence of a two-term complex of commutative groups

Let a topological group `G` act compatibly on a crossed module `M : T → H` of discrete groups.
The exact sequence

`H⁻¹(G, T → H) → Tᴳ → Hᴳ → H⁰(G, T → H) → H¹(G, T) → H¹(G, H) → H¹(G, T → H)`

is a sequence of pointed sets. When `M` is a two-term complex of commutative groups, that is, when
`T` and `H` are commutative and `H` acts trivially on `T`, all its terms are commutative groups:
`H⁰(G, T → H)` and `H¹(G, T → H)` through the trivial braiding
(`TauCeti.CrossedModule.Braiding.trivial`, `TauCeti.CrossedModule.H0.commGroupOfBraiding`,
`TauCeti.CrossedModule.H1.commGroupOfBraiding`), and `H¹(G, T)` and `H¹(G, H)` through the
pointwise product of cocycles (`TauCeti.NonabelianH1.instCommGroup`). This file shows that every
map of the sequence is then a homomorphism. The maps `H⁻¹(G, T → H) → Tᴳ` and
`Hᴳ → H⁰(G, T → H)` are homomorphisms in general (`TauCeti.CrossedModule.hNegOneToFixedPoints`,
`TauCeti.CrossedModule.H0.ofFixedPoints`), and `H¹(G, T) → H¹(G, H)` is the homomorphism
`TauCeti.NonabelianH1.mapHom` induced by the boundary. The two remaining maps are:

* `H⁰(G, T → H) → H¹(G, T)`, which is a homomorphism as soon as `T` is commutative and `H` acts
  trivially on it (`TauCeti.CrossedModule.H0.toH1Hom`);
* `H¹(G, H) → H¹(G, T → H)`, which is a homomorphism for the group structure on `H¹(G, T → H)`
  defined by a symmetric braiding `B` as soon as `B` vanishes identically
  (`TauCeti.CrossedModule.H1.ofH1Hom`). This is the case of the trivial braiding of a two-term
  complex of commutative groups, such as `[Z(G_sc) → Z(G)]` or `[T_sc → T]` for a connected
  reductive group `G`.

Neither hypothesis can be dropped. For the first, take the crossed module `A₃ → S₃` of the
alternating group, with `S₃` acting by conjugation, its symmetric braiding `{x, y} = x y x⁻¹ y⁻¹`,
and `ℤ/3` acting on `S₃` by conjugation by a `3`-cycle `c`; for a transposition `τ`, the class of
the `0`-cocycle `(τ, g ↦ τ⁻¹ * g • τ)` squares to the identity of `H⁰(ℤ/3, A₃ → S₃)`, but its
image in `H¹(ℤ/3, A₃) = Hom(ℤ/3, A₃)` sends the generator to `c`, whose square is not trivial.

The hypothesis on the braiding in the second statement cannot be dropped either, even when `H` is
commutative and acts trivially on `T`: in that case the product of the classes of `(p, 1)` and
`(q, 1)` in `H¹(G, T → H)` is the class of `(p * q, (g, k) ↦ {q g, p k})`, which differs from the
class of `(p * q, 1)` by the cup product of `q` and `p` along the braiding. The example at the end
of the file takes `G = ℤˣ` acting trivially on `T = H = ZMod 2` (written multiplicatively), the
zero boundary, and the symmetric braiding `{x, y} = x * y` given by the product of `ZMod 2`. For
the isomorphism `p : ℤˣ → ZMod 2` the cup square is the nonzero class of `H²(ℤˣ, ZMod 2)`, so the
square of the class of `(p, 1)` is not the base point although the square of `p` is trivial.

## Main definitions

* `TauCeti.CrossedModule.H0.toH1Hom`: the map `H⁰(G, T → H) → H¹(G, T)` as a homomorphism, when
  `T` is commutative and `H` acts trivially on it.
* `TauCeti.CrossedModule.H1.ofH1Hom`: the map `H¹(G, H) → H¹(G, T → H)` as a homomorphism, when
  `H` is commutative and the symmetric braiding defining the group structure on `H¹(G, T → H)`
  vanishes identically.

## Main results

* `TauCeti.CrossedModule.H0.toH1_mul`: `H⁰(G, T → H) → H¹(G, T)` preserves products.
* `TauCeti.CrossedModule.H1.ofH1_mul`: `H¹(G, H) → H¹(G, T → H)` preserves products.

## References

* J.-P. Labesse, *Cohomologie, stabilisation et changement de base*, Astérisque 257 (1999),
  §1.1–1.2.
* M. Borovoi, *Abelian Galois cohomology of reductive groups*, Mem. Amer. Math. Soc. 626 (1998),
  §3.
-/

public section

namespace TauCeti

namespace CrossedModule

open NonabelianH1

namespace H0

variable {G T H : Type*} [Group G] [TopologicalSpace G] [CommGroup T] [TopologicalSpace T]
  [DiscreteTopology T] [Group H] [MulDistribMulAction G T] [MulDistribMulAction G H]
  [ContinuousSMul G T] {M : CrossedModule T H} [M.IsEquivariant G]

/-- When `T` is commutative and `H` acts trivially on it, the map `H⁰(G, T → H) → H¹(G, T)`,
`[(h, u)] ↦ [u]`, preserves products: the cocycle of the product of `(h, u)` and `(h', u')` is
`g ↦ h'⁻¹ • u g * u' g = u g * u' g`. -/
theorem toH1_mul (hact : M.act = 1) (x y : H0 G M) : toH1 (x * y) = toH1 x * toH1 y := by
  induction x using induction_on with | mk z =>
  induction y using induction_on with | mk z' =>
  rw [← map_mul, toH1_mk, toH1_mk, toH1_mk, ← NonabelianH1.mk_mul]
  congr 1
  exact Cocycle.ext fun g ↦ by simp [hact]

/-- The map `H⁰(G, T → H) → H¹(G, T)` of the exact sequence, as a homomorphism, when `T` is
commutative and `H` acts trivially on it. -/
def toH1Hom (hact : M.act = 1) : H0 G M →* NonabelianH1 G T where
  toFun := toH1
  map_one' := toH1_one
  map_mul' := toH1_mul hact

@[simp]
theorem coe_toH1Hom (hact : M.act = 1) : ⇑(toH1Hom hact : H0 G M →* NonabelianH1 G T) = toH1 :=
  (rfl)

end H0

namespace H1

variable {G T H : Type*} [Group G] [TopologicalSpace G] [Group T] [TopologicalSpace T]
  [DiscreteTopology T] [CommGroup H] [TopologicalSpace H] [DiscreteTopology H]
  [MulDistribMulAction G T] [MulDistribMulAction G H] [ContinuousMul G] [ContinuousSMul G H]
  {M : CrossedModule T H} [M.IsEquivariant G] (B : M.Braiding) [B.IsEquivariant G]
  [B.IsSymmetric]

/-- When `H` is commutative and the symmetric braiding `B` vanishes identically, as the trivial
braiding of a two-term complex of commutative groups does, the map `H¹(G, H) → H¹(G, T → H)`,
`[f] ↦ [(f, 1)]`, preserves products for the group structure on `H¹(G, T → H)` defined by `B`:
the product of `(f, 1)` and `(f', 1)` is `(f * f', 1)`. -/
theorem ofH1_mul (hB : ∀ x y, B x y = 1) (c d : NonabelianH1 G H) :
    letI := commGroupOfBraiding (G := G) B
    ofH1 (M := M) (c * d) = ofH1 c * ofH1 d := by
  induction c using NonabelianH1.induction_on with | mk f =>
  induction d using NonabelianH1.induction_on with | mk f' =>
  rw [← NonabelianH1.mk_mul, ofH1_mk, ofH1_mk, ofH1_mk, ← mk_mul]
  congr 1
  ext <;> simp [hB]

/-- The map `H¹(G, H) → H¹(G, T → H)` of the exact sequence, as a homomorphism for the group
structure on `H¹(G, T → H)` defined by a symmetric braiding `B` that vanishes identically. -/
def ofH1Hom (hB : ∀ x y, B x y = 1) :
    letI := commGroupOfBraiding (G := G) B
    NonabelianH1 G H →* H1 G M :=
  letI := commGroupOfBraiding (G := G) B
  { toFun := ofH1
    map_one' := ofH1_one.trans (one_eq_mk_one B).symm
    map_mul' := ofH1_mul B hB }

@[simp]
theorem coe_ofH1Hom (hB : ∀ x y, B x y = 1) :
    letI := commGroupOfBraiding (G := G) B
    ⇑(ofH1Hom (G := G) B hB) = ofH1 (M := M) :=
  (rfl)

end H1

/-! ### The hypothesis on the braiding cannot be dropped

The group `ℤˣ` acts trivially on `C₂ = Multiplicative (ZMod 2)` through the `ℤ`-module structure
of `ZMod 2`, the crossed module `C₂ → C₂` has trivial boundary and trivial action, and its braiding
is `{x, y} = x * y` in `ZMod 2`. For the isomorphism `sign : ℤˣ → C₂`, the class of `sign` squares
to the base point of `H¹(ℤˣ, C₂)`, while the class of `(sign, 1)` does not square to the base point
of `H¹(ℤˣ, C₂ → C₂)`. -/

/-- The crossed module `C₂ → C₂` with trivial boundary and trivial action. -/
private abbrev c2 : CrossedModule (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) :=
  ofCommGroup 1

/-- The action of `ℤˣ` on `Multiplicative (ZMod 2)`, through the `ℤ`-module structure of
`ZMod 2`, is trivial. -/
private theorem smul_c2 (g : ℤˣ) (a : Multiplicative (ZMod 2)) : g • a = a := by
  rcases Int.units_eq_one_or g with rfl | rfl
  · exact one_smul _ _
  · revert a; decide

private instance : ContinuousSMul ℤˣ (Multiplicative (ZMod 2)) :=
  ⟨continuous_of_discreteTopology⟩

private instance : c2.IsEquivariant ℤˣ :=
  ⟨fun _ _ ↦ by simp only [smul_c2], fun _ _ _ ↦ by simp only [smul_c2]⟩

/-- The braiding `{x, y} = x * y` of `c2`, the product of `ZMod 2`. -/
private def c2Braiding : c2.Braiding where
  toFun x y := Multiplicative.ofAdd (x.toAdd * y.toAdd)
  boundary_toFun x y := by simp [mul_comm x y]
  toFun_boundary_left a y := by simp
  toFun_boundary_right x b := by simp
  toFun_mul_right x y z := by simp [mul_add, ofAdd_add]
  toFun_mul_left x y z := by
    simp only [ofCommGroup_act, one_apply, MulAut.one_apply]
    rw [← ofAdd_add, toAdd_mul, add_mul, add_comm]

private instance : c2Braiding.IsSymmetric :=
  ⟨by decide⟩

private instance : c2Braiding.IsEquivariant ℤˣ :=
  ⟨fun _ _ _ ↦ by simp only [smul_c2]⟩

/-- The isomorphism `ℤˣ → Multiplicative (ZMod 2)`, a cocycle for the trivial action. -/
private def sign : Cocycle ℤˣ (Multiplicative (ZMod 2)) where
  toFun g := if g = 1 then 1 else Multiplicative.ofAdd 1
  continuous_toFun := continuous_of_discreteTopology
  map_mul' g k := by
    rcases Int.units_eq_one_or g with rfl | rfl <;>
      rcases Int.units_eq_one_or k with rfl | rfl <;> decide

/-- The square of the class of `sign` in `H¹(ℤˣ, C₂)` is the base point. -/
private theorem mk_sign_mul_self : NonabelianH1.mk sign * NonabelianH1.mk sign = 1 := by
  rw [← NonabelianH1.mk_mul, ← NonabelianH1.mk_one]
  congr 1
  ext g
  rcases Int.units_eq_one_or g with rfl | rfl <;> decide

/-- The square of the class of `(sign, 1)` in `H¹(ℤˣ, C₂ → C₂)` is not the base point: a gauge `v`
making the defect `(g, k) ↦ {sign g, sign k}` trivial would satisfy `v 1 = 1` and
`v (-1) ^ 2 = {sign (-1), sign (-1)}`, which is the nontrivial element of `C₂`. -/
private theorem ofH1_mk_sign_mul_self_ne_one :
    letI := H1.commGroupOfBraiding (G := ℤˣ) c2Braiding
    H1.ofH1 (M := c2) (NonabelianH1.mk sign) * H1.ofH1 (NonabelianH1.mk sign) ≠ 1 := by
  rw [H1.ofH1_mk, ← H1.mk_mul]
  intro h
  obtain ⟨a, v, -, hu⟩ := H1.mk_eq_one_iff.mp h
  have h₁ := hu 1 1
  have h₂ := hu (-1) (-1)
  simp only [OneCocycle.mul_defect, OneCocycle.mul_cochain, OneCocycle.ofCocycle_defect,
    OneCocycle.ofCocycle_cochain, ofCommGroup_act, one_apply, MulAut.one_apply,
    smul_c2, mul_one, Int.units_mul_self] at h₁ h₂
  -- `h₁` and `h₂` only involve the values `v 1` and `v (-1)` in `C₂`: check all four cases.
  revert h₁ h₂
  generalize v 1 = x
  generalize v (-1) = y
  revert x y
  decide

/-- For a symmetric braiding that does not vanish identically, the map `H¹(G, H) → H¹(G, T → H)`
need not preserve products, even when `H` is commutative and acts trivially on `T`. -/
example :
    letI := H1.commGroupOfBraiding (G := ℤˣ) c2Braiding
    H1.ofH1 (M := c2) (NonabelianH1.mk sign * NonabelianH1.mk sign) ≠
      H1.ofH1 (NonabelianH1.mk sign) * H1.ofH1 (NonabelianH1.mk sign) := by
  rw [mk_sign_mul_self, H1.ofH1_one]
  exact ofH1_mk_sign_mul_self_ne_one.symm

end CrossedModule

end TauCeti
