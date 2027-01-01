/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.Abelian
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.CrossedModule.Braided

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
  defined by the trivial braiding as soon as `H` is commutative and acts trivially on `T`
  (`TauCeti.CrossedModule.H1.ofH1Hom`). This is the case of a two-term complex of commutative
  groups, such as `[Z(G_sc) → Z(G)]` or `[T_sc → T]` for a connected reductive group `G`.

The hypothesis on the action cannot be dropped in the first statement. For instance, take the
crossed module `A₃ → S₃` of the alternating group, with `S₃` acting by conjugation, its symmetric
braiding `{x, y} = x y x⁻¹ y⁻¹`, and `ℤ/3` acting on `S₃` by conjugation by a `3`-cycle `c`; for a
transposition `τ`, the class of the `0`-cocycle `(τ, g ↦ τ⁻¹ * g • τ)` squares to the identity of
`H⁰(ℤ/3, A₃ → S₃)`, but its image in `H¹(ℤ/3, A₃) = Hom(ℤ/3, A₃)` sends the generator to `c`, whose
square is not trivial.

In the second statement, the trivial braiding cannot be replaced by an arbitrary symmetric
braiding, even when `H` is commutative and acts trivially on `T`: in that case the product of the
classes of `(p, 1)` and `(q, 1)` in `H¹(G, T → H)` is the class of
`(p * q, (g, k) ↦ {q g, g • p k})`, which differs from the class of `(p * q, 1)` by the cup product
of `q` and `p` along the braiding. The module of the same name under `TauCeti.Examples` takes
`G = ℤˣ` acting trivially on `T = H = ZMod 2` (written multiplicatively), the zero boundary,
and the symmetric braiding `{x, y} = x * y` given by the product of `ZMod 2`. For the isomorphism
`p : ℤˣ → ZMod 2` the cup square is the nonzero class of `H²(ℤˣ, ZMod 2)`, so the square of the
class of `(p, 1)` is not the base point although the square of `p` is trivial.

## Main definitions

* `TauCeti.CrossedModule.H0.toH1Hom`: the map `H⁰(G, T → H) → H¹(G, T)` as a homomorphism, when
  `T` is commutative and `H` acts trivially on it.
* `TauCeti.CrossedModule.H1.ofH1Hom`: the map `H¹(G, H) → H¹(G, T → H)` as a homomorphism for
  the group structure on `H¹(G, T → H)` defined by the trivial braiding, when `H` is commutative
  and acts trivially on `T`.
* `TauCeti.CrossedModule.H1.ofH1MulEquiv`: when `T` is trivial and `H` is commutative, this map is
  an isomorphism for the group structure on `H¹(G, 1 → H)` defined by any braiding.
* `TauCeti.CrossedModule.H1.mulEquivOfIsGroupExtension`: for a short exact sequence
  `1 → T → H → Q → 1` with `Q` commutative such that `H → Q` has a continuous section, for instance
  with `Q` discrete, the bijection `H¹(G, T → H) ≃ H¹(G, Q)` is an isomorphism for the group
  structure on `H¹(G, T → H)` defined by any symmetric braiding compatible with the action of `G`.

## Main results

* `TauCeti.CrossedModule.H0.toH1_mul`: `H⁰(G, T → H) → H¹(G, T)` preserves products.
* `TauCeti.CrossedModule.H1.ofH1_mul`: `H¹(G, H) → H¹(G, T → H)` preserves products.
* `TauCeti.CrossedModule.H1.toNonabelianH1_mul`: `H¹(G, T → H) → H¹(G, Q)` preserves products.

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
  {M : CrossedModule T H} [M.IsEquivariant G]

/-- When `H` is commutative and acts trivially on `T`, the map `H¹(G, H) → H¹(G, T → H)`,
`[f] ↦ [(f, 1)]`, preserves products for the group structure on `H¹(G, T → H)` defined by the
trivial braiding `TauCeti.CrossedModule.Braiding.trivial`: the product of `(f, 1)` and `(f', 1)`
is `(f * f', 1)`. -/
theorem ofH1_mul (hact : M.act = 1) (c d : NonabelianH1 G H) :
    letI := commGroupOfBraiding (G := G) (Braiding.trivial hact)
    ofH1 (M := M) (c * d) = ofH1 c * ofH1 d := by
  induction c using NonabelianH1.induction_on with | mk f =>
  induction d using NonabelianH1.induction_on with | mk f' =>
  rw [← NonabelianH1.mk_mul, ofH1_mk, ofH1_mk, ofH1_mk, ← mk_mul]
  congr 1
  ext <;> simp [Braiding.trivial_apply]

/-- The map `H¹(G, H) → H¹(G, T → H)` of the exact sequence, as a homomorphism for the group
structure on `H¹(G, T → H)` defined by the trivial braiding, when `H` is commutative and acts
trivially on `T`. -/
def ofH1Hom (hact : M.act = 1) :
    letI := commGroupOfBraiding (G := G) (Braiding.trivial hact)
    NonabelianH1 G H →* H1 G M :=
  letI := commGroupOfBraiding (G := G) (Braiding.trivial hact)
  { toFun := ofH1
    map_one' := ofH1_one.trans (one_eq_mk_one (Braiding.trivial hact)).symm
    map_mul' := ofH1_mul hact }

@[simp]
theorem coe_ofH1Hom (hact : M.act = 1) :
    letI := commGroupOfBraiding (G := G) (Braiding.trivial hact)
    ⇑(ofH1Hom (G := G) hact) = ofH1 (M := M) :=
  (rfl)

/-- For a crossed module `1 → H` with trivial source and commutative target, the bijection
`TauCeti.CrossedModule.H1.ofH1Equiv` between `H¹(G, H)` and `H¹(G, 1 → H)` is an isomorphism for the
group structure on `H¹(G, 1 → H)` defined by any braiding. -/
noncomputable def ofH1MulEquiv [Subsingleton T] (B : M.Braiding) :
    letI := commGroupOfBraiding (G := G) B
    NonabelianH1 G H ≃* H1 G M :=
  letI := commGroupOfBraiding (G := G) B
  { toEquiv := ofH1Equiv
    map_mul' c d := by
      have hact : M.act = 1 := MonoidHom.ext fun _ ↦ MulEquiv.ext fun _ ↦ Subsingleton.elim _ _
      obtain rfl : B = Braiding.trivial hact := Braiding.ext fun _ _ ↦ Subsingleton.elim _ _
      simpa only [Equiv.toFun_as_coe, ofH1Equiv_apply] using ofH1_mul hact c d }

@[simp]
theorem ofH1MulEquiv_apply [Subsingleton T] (B : M.Braiding) (c : NonabelianH1 G H) :
    letI := commGroupOfBraiding (G := G) B
    (ofH1MulEquiv B c : H1 G M) = ofH1 c :=
  ofH1Equiv_apply c

section Quotient

variable {G T H Q : Type*} [Group G] [TopologicalSpace G] [Group T] [TopologicalSpace T]
  [DiscreteTopology T] [Group H] [TopologicalSpace H] [DiscreteTopology H]
  [MulDistribMulAction G T] [MulDistribMulAction G H] [ContinuousMul G] [ContinuousSMul G H]
  {M : CrossedModule T H} [M.IsEquivariant G] (B : M.Braiding) [B.IsEquivariant G] [B.IsSymmetric]
  [CommGroup Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [MulDistribMulAction G Q]
  {p : H →ₜ* Q}

/-- For a homomorphism from `H` to a commutative group `Q` that kills the boundary, the map
`H¹(G, T → H) → H¹(G, Q)` preserves products for the group structure on `H¹(G, T → H)` defined by
any symmetric braiding compatible with the action of `G`. -/
theorem toNonabelianH1_mul (hp : ∀ (g : G) (h : H), p (g • h) = g • p h)
    (hpb : ∀ t, p (M.boundary t) = 1) (x y : H1 G M) :
    letI := commGroupOfBraiding (G := G) B
    toNonabelianH1 p hp hpb (x * y) = toNonabelianH1 p hp hpb x * toNonabelianH1 p hp hpb y := by
  induction x using induction_on with | mk z =>
  induction y using induction_on with | mk w =>
  rw [← mk_mul, toNonabelianH1_mk, toNonabelianH1_mk, toNonabelianH1_mk, ← NonabelianH1.mk_mul]
  congr 1
  exact Cocycle.ext fun g ↦ by simp

/-- When `1 → T → H → Q → 1` is a short exact sequence of `G`-groups with `Q` commutative and `p`
has a continuous section, for instance when `Q` is discrete, the bijection
`TauCeti.CrossedModule.H1.equivOfIsGroupExtension` between `H¹(G, T → H)` and `H¹(G, Q)` is an
isomorphism for the group structure on `H¹(G, T → H)` defined by any symmetric braiding compatible
with the action of `G`. -/
noncomputable def mulEquivOfIsGroupExtension (hE : IsGroupExtension G M.continuousBoundary p)
    (hσ : ∃ σ : Q → H, Continuous σ ∧ Function.RightInverse σ p) :
    letI := commGroupOfBraiding (G := G) B
    H1 G M ≃* NonabelianH1 G Q :=
  letI := commGroupOfBraiding (G := G) B
  { toEquiv := equivOfIsGroupExtension hE hσ
    map_mul' x y := by
      simpa only [Equiv.toFun_as_coe, equivOfIsGroupExtension_apply] using
        toNonabelianH1_mul B hE.map_smul_right hE.mulExact.apply_boundary_eq_one x y }

@[simp]
theorem mulEquivOfIsGroupExtension_apply (hE : IsGroupExtension G M.continuousBoundary p)
    (hσ : ∃ σ : Q → H, Continuous σ ∧ Function.RightInverse σ p) (x : H1 G M) :
    letI := commGroupOfBraiding (G := G) B
    mulEquivOfIsGroupExtension B hE hσ x =
      toNonabelianH1 p hE.map_smul_right hE.mulExact.apply_boundary_eq_one x :=
  equivOfIsGroupExtension_apply hE hσ x

end Quotient

end H1

end CrossedModule

end TauCeti
