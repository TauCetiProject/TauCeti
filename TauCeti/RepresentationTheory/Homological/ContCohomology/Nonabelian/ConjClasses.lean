/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Subgroup.Centralizer
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.InvariantCosets

/-!
# Rational conjugacy classes inside a geometric conjugacy class

Let a topological group `G` act on a topological group `B` by automorphisms, and compatibly on a set
`X` on which `B` acts, so that `g • (b • x) = (g • b) • (g • x)`. Let `x ∈ X` be fixed by `G`. The
points of the `B`-orbit of `x` that are fixed by `G` form the set `TauCeti.fixedOrbit G B x`, on
which the fixed points `Bᴳ` act. For a Galois group `G = Gal(F^sep/F)` acting on the points
`B = 𝒢(F^sep)` of an algebraic group over `F` and on the points of a `𝒢`-variety, these are the
rational points of the geometric orbit of `x`, and the orbits of `Bᴳ = 𝒢(F)` are the rational
orbits they contain.

Let `i : A → B` be a `G`-equivariant topological embedding onto the stabilizer of `x`. If
`x' = b • x` is fixed by `G`, then `g ↦ b⁻¹ * g • b` takes values in the stabilizer of `x`, so it is
a continuous cocycle of `A`, and its class `inv(x, x') ∈ H¹(G, A)` does not depend on the choice of
`b` (`TauCeti.NonabelianH1.orbitInvariant`). This file proves:

* `inv(x, x₁) = inv(x, x₂)` exactly when `x₁` and `x₂` are in the same `Bᴳ`-orbit;
* `inv(x, x')` is the base point exactly when `x'` is in the `Bᴳ`-orbit of `x`;
* the classes `inv(x, x')` are exactly the classes of `H¹(G, A)` that become trivial in
  `H¹(G, B)`;

so that `inv(x, -)` is a bijection from the `Bᴳ`-orbits of `fixedOrbit G B x` onto the kernel of
`H¹(G, A) → H¹(G, B)`. For a subgroup `I` of the stabilizer, given by an equivariant topological
embedding `j : C → A`, the class `inv(x, x')` lies in the image of `H¹(G, C)` exactly when
`x' = b • x` for some `b` with `b⁻¹ * g • b ∈ I` for every `g`.

The main case is the action of `B` on itself by conjugation. For `δ ∈ B` fixed by `G`, the set
`TauCeti.fixedConjClass G δ` of elements fixed by `G` and conjugate to `δ` carries the conjugation
action of `Bᴳ`, `A` is the centralizer of `δ`, and the invariant `inv(δ, δ')`
(`TauCeti.NonabelianH1.conjInvariant`) of `δ' = b δ b⁻¹` is the class of `g ↦ b⁻¹ * g • b`. In the
notation `δ' = x⁻¹ δ x` this is the class of `σ ↦ x σ(x)⁻¹`, with `x = b⁻¹`. The results above
specialise to this case. For `I` the stable centralizer of a semisimple element of a connected
reductive group, the condition `b⁻¹ * g • b ∈ I` defines stable conjugacy, so under the bijection
the rational classes inside the stable class of `δ` correspond to the classes of
`ker(H¹(G, A) → H¹(G, B))` that come from `H¹(G, I)`; when `I` is the whole centralizer, as for
strongly regular elements, the stable class is the whole set `fixedConjClass G δ`.

The proof identifies `fixedOrbit G B x` with the `G`-invariant cosets of the stabilizer through
`[b] ↦ b • x`, so that `inv(x, -)` is the connecting map of the exact sequence
`Bᴳ → (B ⧸ i(A))ᴳ → H¹(G, A) → H¹(G, B)` of
`TauCeti/RepresentationTheory/Homological/ContCohomology/Nonabelian/InvariantCosets.lean`.

## Main definitions

* `TauCeti.fixedOrbit`: the points fixed by `G` of the `B`-orbit of `x`, with the action of `Bᴳ`.
* `TauCeti.fixedConjClass`: the elements fixed by `G` of the conjugacy class of `δ`, with the
  action of `Bᴳ` by conjugation.
* `TauCeti.NonabelianH1.orbitInvariant` and `TauCeti.NonabelianH1.conjInvariant`: the invariants
  `inv(x, x') ∈ H¹(G, A)` and `inv(δ, δ') ∈ H¹(G, A)`.
* `TauCeti.NonabelianH1.fixedOrbitQuotientEquivKerMap` and
  `TauCeti.NonabelianH1.fixedConjClassQuotientEquivKerMap`: the bijections from the `Bᴳ`-orbits on
  `fixedOrbit G B x` and on `fixedConjClass G δ` onto the kernel of `H¹(G, A) → H¹(G, B)`.

## Main results

* `TauCeti.NonabelianH1.orbitInvariant_eq_mk_connecting`: `inv(x, b • x)` is the class of
  `g ↦ b⁻¹ * g • b`, for any choice of `b`.
* `TauCeti.NonabelianH1.orbitInvariant_eq_orbitInvariant_iff`: two points have the same invariant
  exactly when they are in the same `Bᴳ`-orbit.
* `TauCeti.NonabelianH1.orbitInvariant_eq_one_iff`: the invariant is the base point exactly when
  the point is in the `Bᴳ`-orbit of `x`.
* `TauCeti.NonabelianH1.map_eq_one_iff_mem_range_orbitInvariant`: the image of the invariant is the
  kernel of `H¹(G, A) → H¹(G, B)`.
* `TauCeti.NonabelianH1.orbitInvariant_mem_range_map_iff`: the invariant comes from a subgroup `I`
  of the stabilizer exactly when `x' = b • x` for an element `b` with `b⁻¹ * g • b ∈ I` for every
  `g`.
* `TauCeti.NonabelianH1.conjInvariant_eq_conjInvariant_iff`,
  `TauCeti.NonabelianH1.conjInvariant_eq_one_iff`,
  `TauCeti.NonabelianH1.map_eq_one_iff_mem_range_conjInvariant` and
  `TauCeti.NonabelianH1.conjInvariant_mem_range_map_iff`: the same statements for conjugacy
  classes.

## References

* J.-P. Serre, *Galois Cohomology*, Springer, 1997, I.5.4, Corollary 1 to Proposition 36.
* R. E. Kottwitz, *Stable trace formula: elliptic singular terms*, Math. Ann. 275 (1986), §4.1.
* J.-P. Labesse, *Cohomologie, stabilisation et changement de base*, Astérisque 257 (1999), §2.3.
-/

public section

open Topology

namespace TauCeti

section FixedOrbit

variable (G B : Type*) {X : Type*} [Monoid G] [Group B] [MulAction B X] [MulAction G X]

/-- The **`G`-fixed points of the `B`-orbit** of `x`: the points of the orbit of `x` under `B` that
are fixed by `G`. For a Galois group acting compatibly on the points `B = 𝒢(F^sep)` of an algebraic
group and on a `𝒢`-variety `X` over `F`, these are the rational points of the geometric orbit of
`x ∈ X(F)`. -/
def fixedOrbit (x : X) : Set X :=
  MulAction.orbit B x ∩ MulAction.fixedPoints G X

variable {G B}

/-- Membership in the `G`-fixed points of the `B`-orbit of `x`. -/
@[simp]
theorem mem_fixedOrbit_iff {x x' : X} :
    x' ∈ fixedOrbit G B x ↔ x' ∈ MulAction.orbit B x ∧ ∀ g : G, g • x' = x' :=
  Iff.rfl

/-- A point fixed by `G` lies in the `G`-fixed points of its `B`-orbit. -/
theorem self_mem_fixedOrbit {x : X} (hx : ∀ g : G, g • x = x) : x ∈ fixedOrbit G B x :=
  ⟨MulAction.mem_orbit_self x, hx⟩

/-- An element of `fixedOrbit G B x` is fixed by `G`. -/
@[simp]
theorem smul_coe_fixedOrbit {x : X} (x' : fixedOrbit G B x) (g : G) : g • (x' : X) = x' :=
  (mem_fixedOrbit_iff.mp x'.property).2 g

/-- An element of `fixedOrbit G B x` lies in the `B`-orbit of `x`. -/
theorem coe_mem_orbit_fixedOrbit {x : X} (x' : fixedOrbit G B x) :
    (x' : X) ∈ MulAction.orbit B x :=
  (mem_fixedOrbit_iff.mp x'.property).1

/-- An element of `fixedOrbit G B x` is `b • x` for some `b`. -/
private theorem exists_smul_eq {x : X} (x' : fixedOrbit G B x) : ∃ b : B, b • x = x' :=
  MulAction.mem_orbit_iff.mp (coe_mem_orbit_fixedOrbit x')

variable [MulDistribMulAction G B] [SMulDistribClass G B X]

/-- The fixed points of `G` in `B` act on the `G`-fixed points of a `B`-orbit. -/
instance (x : X) : SMul (FixedPoints.subgroup G B) (fixedOrbit G B x) where
  smul t x' := ⟨(t : B) • (x' : X), mem_fixedOrbit_iff.mpr
    ⟨by
      obtain ⟨b, hb⟩ := exists_smul_eq x'
      exact MulAction.mem_orbit_iff.mpr ⟨(t : B) * b, by rw [mul_smul, hb]⟩, fun g ↦ by
      rw [smul_distrib_smul, (FixedPoints.mem_subgroup G B _).mp t.property g,
        smul_coe_fixedOrbit]⟩⟩

/-- The action of `Bᴳ` on the `G`-fixed points of a `B`-orbit is the restriction of the action of
`B`. -/
@[simp]
theorem coe_smul_fixedOrbit {x : X} (t : FixedPoints.subgroup G B) (x' : fixedOrbit G B x) :
    ((t • x' : fixedOrbit G B x) : X) = (t : B) • (x' : X) :=
  (rfl)

/-- The action of `Bᴳ` on the `G`-fixed points of a `B`-orbit. Its orbits are the rational orbits
in the Galois case. -/
instance (x : X) : MulAction (FixedPoints.subgroup G B) (fixedOrbit G B x) where
  one_smul x' := Subtype.ext (by simp)
  mul_smul t t' x' := Subtype.ext (by simp [mul_smul])

/-- For `x` fixed by `G`, the element `b⁻¹ * g • b` stabilizes `x` exactly when `g` fixes
`b • x`. -/
theorem inv_mul_smul_mem_stabilizer_iff {x : X} (hx : ∀ g : G, g • x = x) (b : B) (g : G) :
    b⁻¹ * g • b ∈ MulAction.stabilizer B x ↔ g • b • x = b • x := by
  rw [MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff, smul_distrib_smul, hx g]

end FixedOrbit

section FixedConjClass

variable (G : Type*) {B : Type*} [Monoid G] [Group B] [MulDistribMulAction G B]

/-- The **`G`-fixed points of the conjugacy class** of `δ`: the elements of `B` fixed by `G` that
are conjugate to `δ` in `B`. For a Galois group acting on the points of an algebraic group over a
separable closure, these are the rational points of the geometric conjugacy class of `δ`. -/
def fixedConjClass (δ : B) : Set B :=
  conjugatesOf δ ∩ MulAction.fixedPoints G B

variable {G}

/-- Membership in the `G`-fixed points of the conjugacy class of `δ`. -/
@[simp]
theorem mem_fixedConjClass_iff {δ δ' : B} :
    δ' ∈ fixedConjClass G δ ↔ IsConj δ δ' ∧ ∀ g : G, g • δ' = δ' :=
  Iff.rfl

/-- An element fixed by `G` lies in the `G`-fixed points of its conjugacy class. -/
theorem self_mem_fixedConjClass {δ : B} (hδ : ∀ g : G, g • δ = δ) : δ ∈ fixedConjClass G δ :=
  ⟨mem_conjugatesOf_self, hδ⟩

/-- The fixed points of `G` in `B` act on the `G`-fixed points of a conjugacy class by
conjugation, `t • δ' = t * δ' * t⁻¹`. -/
instance (δ : B) : SMul (FixedPoints.subgroup G B) (fixedConjClass G δ) where
  smul t δ' := ⟨(t : B) * δ' * (t : B)⁻¹, mem_fixedConjClass_iff.mpr
    ⟨(mem_fixedConjClass_iff.mp δ'.property).1.trans (isConj_iff.mpr ⟨t, rfl⟩), fun g ↦ by
      rw [smul_mul', smul_mul', smul_inv', (FixedPoints.mem_subgroup G B _).mp t.property g,
        (mem_fixedConjClass_iff.mp δ'.property).2 g]⟩⟩

/-- The action of `Bᴳ` on the `G`-fixed points of a conjugacy class is conjugation. -/
@[simp]
theorem coe_smul_fixedConjClass {δ : B} (t : FixedPoints.subgroup G B) (δ' : fixedConjClass G δ) :
    ((t • δ' : fixedConjClass G δ) : B) = t * δ' * (t : B)⁻¹ :=
  (rfl)

/-- The conjugation action of `Bᴳ` on the `G`-fixed points of a conjugacy class. Its orbits are the
conjugacy classes under `Bᴳ`, the rational conjugacy classes in the Galois case. -/
instance (δ : B) : MulAction (FixedPoints.subgroup G B) (fixedConjClass G δ) where
  one_smul δ' := Subtype.ext (by simp)
  mul_smul t t' δ' := Subtype.ext (by simp [mul_assoc])

/-- An element of `fixedConjClass G δ` is fixed by `G`. -/
@[simp]
theorem smul_coe_fixedConjClass {δ : B} (δ' : fixedConjClass G δ) (g : G) :
    g • (δ' : B) = δ' :=
  (mem_fixedConjClass_iff.mp δ'.property).2 g

/-- An element of `fixedConjClass G δ` is conjugate to `δ`. -/
theorem isConj_coe_fixedConjClass {δ : B} (δ' : fixedConjClass G δ) : IsConj δ (δ' : B) :=
  (mem_fixedConjClass_iff.mp δ'.property).1

variable (B) in
/-- The action of `B` on itself by conjugation, `b • δ = b * δ * b⁻¹`, through which the results on
`TauCeti.fixedOrbit` specialise to `TauCeti.fixedConjClass`. It is not an instance, since it
differs from the action of `B` on itself by left multiplication. -/
private abbrev conjMulAction : MulAction B B :=
  MulAction.compHom B (MulAut.conj (G := B))

/-- The conjugation action computes as `b • δ = b * δ * b⁻¹`. -/
@[simp]
private theorem conjMulAction_smul (b δ : B) :
    @HSMul.hSMul B B B (@instHSMul B B (conjMulAction B).toSMul) b δ = b * δ * b⁻¹ :=
  rfl

/-- `G` acts compatibly with the conjugation action of `B` on itself. -/
private theorem smulDistribClass_conjMulAction :
    @SMulDistribClass G B B _ _ (conjMulAction B).toSMul :=
  @SMulDistribClass.mk G B B _ _ (conjMulAction B).toSMul fun g b δ ↦ by
    rw [conjMulAction_smul, conjMulAction_smul, smul_mul', smul_mul', smul_inv']

/-- Under conjugation, the stabilizer of `δ` is its centralizer. -/
private theorem stabilizer_conjMulAction (δ : B) :
    @MulAction.stabilizer B B _ (conjMulAction B) δ = Subgroup.centralizer {δ} :=
  Subgroup.ext fun _ ↦ by
    rw [@MulAction.mem_stabilizer_iff _ _ _ (conjMulAction B), conjMulAction_smul,
      Subgroup.mem_centralizer_singleton_iff_mul_mul_inv_eq]

/-- For `δ` fixed by `G`, the element `b⁻¹ * g • b` centralizes `δ` exactly when `g` fixes
`b * δ * b⁻¹`. -/
theorem inv_mul_smul_mem_centralizer_singleton_iff {δ : B} (hδ : ∀ g : G, g • δ = δ) (b : B)
    (g : G) : b⁻¹ * g • b ∈ Subgroup.centralizer {δ} ↔ g • (b * δ * b⁻¹) = b * δ * b⁻¹ := by
  let _ := conjMulAction B
  have := smulDistribClass_conjMulAction (G := G) (B := B)
  rw [← stabilizer_conjMulAction]
  simpa only [conjMulAction_smul] using inv_mul_smul_mem_stabilizer_iff hδ b g

/-- Under conjugation, `fixedConjClass G δ` is the `G`-fixed points of the orbit of `δ`. -/
private theorem mem_fixedConjClass_iff_mem_fixedOrbit {δ δ' : B} :
    δ' ∈ fixedConjClass G δ ↔ δ' ∈ @fixedOrbit G B B _ _ (conjMulAction B) _ δ :=
  and_congr_left' <| isConj_iff.trans <| by simp only [MulAction.mem_orbit_iff, conjMulAction_smul]

end FixedConjClass

namespace NonabelianH1

section FixedOrbit

variable {G A B X : Type*} [Group G] [Group A] [TopologicalSpace A] [Group B] [TopologicalSpace B]
  [MulDistribMulAction G B] [MulAction B X] [MulAction G X] [SMulDistribClass G B X]
  {i : A →ₜ* B} {x : X} (hx : ∀ g : G, g • x = x)
  (hrange : (i : A →* B).range = MulAction.stabilizer B x)

include hrange in
/-- An element of `B` is in the range of `i` exactly when it stabilizes `x`. -/
private theorem mem_range_iff_mem_stabilizer {b : B} :
    b ∈ Set.range i ↔ b ∈ MulAction.stabilizer B x := by
  rw [Set.mem_range, ← hrange, MonoidHom.mem_range, MonoidHom.coe_ofClass]

include hx hrange in
/-- If `G` fixes `b • x`, then `g ↦ b⁻¹ * g • b` takes values in the range of `i`. -/
theorem inv_mul_smul_mem_range_of_smul_eq {b : B} (hb : ∀ g : G, g • b • x = b • x) (g : G) :
    b⁻¹ * g • b ∈ Set.range i :=
  (mem_range_iff_mem_stabilizer hrange).mpr ((inv_mul_smul_mem_stabilizer_iff hx b g).mpr (hb g))

include hx hrange in
/-- If `g ↦ b⁻¹ * g • b` takes values in the range of `i`, then `G` fixes `b • x`. -/
theorem smul_eq_of_inv_mul_smul_mem_range {b : B} (hb : ∀ g : G, b⁻¹ * g • b ∈ Set.range i)
    (g : G) : g • b • x = b • x :=
  (inv_mul_smul_mem_stabilizer_iff hx b g).mp ((mem_range_iff_mem_stabilizer hrange).mp (hb g))

include hrange in
/-- Two elements moving `x` to the same point differ by an element of the range of `i`. -/
private theorem exists_eq_mul_of_smul_eq {b b' : B} (hbb' : b • x = b' • x) :
    ∃ a : A, b' = b * i a := by
  obtain ⟨a, ha⟩ := (mem_range_iff_mem_stabilizer hrange (b := b⁻¹ * b')).mpr
    (by rw [MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff, hbb'])
  exact ⟨a, by rw [ha, mul_inv_cancel_left]⟩

include hrange in
/-- Multiplying an element on the right by an element of the range of `i` does not change where it
moves `x`. -/
private theorem mul_smul_eq (b : B) (a : A) : (b * i a) • x = b • x := by
  rw [mul_smul, MulAction.mem_stabilizer_iff.mp ((mem_range_iff_mem_stabilizer hrange).mp ⟨a, rfl⟩)]

variable [TopologicalSpace G] [MulDistribMulAction G A] [ContinuousMul B] [ContinuousSMul G B]
  (h : ∀ (g : G) (a : A), i (ContinuousMonoidHom.id G g • a) = g • i a) (hi : IsEmbedding i)

/-- The **invariant** `inv(x, x') ∈ H¹(G, A)` of a point `x'` fixed by `G` in the `B`-orbit of `x`:
writing `x' = b • x`, the class of the cocycle `g ↦ b⁻¹ * g • b` of the stabilizer `A` of `x`,
which does not depend on `b` (`TauCeti.NonabelianH1.orbitInvariant_eq_mk_connecting`). -/
noncomputable def orbitInvariant (x' : fixedOrbit G B x) : NonabelianH1 G A :=
  mk (Cocycle.connecting h hi (exists_smul_eq x').choose
    (inv_mul_smul_mem_range_of_smul_eq hx hrange fun g ↦ by
      rw [(exists_smul_eq x').choose_spec]
      exact smul_coe_fixedOrbit x' g))

/-- **The invariant on a representative**: if `x' = b • x`, then `inv(x, x')` is the class of the
connecting cocycle `g ↦ b⁻¹ * g • b`. -/
theorem orbitInvariant_eq_mk_connecting {x' : fixedOrbit G B x} {b : B} (hb : b • x = x')
    (hb' : ∀ g : G, b⁻¹ * g • b ∈ Set.range i) :
    orbitInvariant hx hrange h hi x' = mk (Cocycle.connecting h hi b hb') := by
  obtain ⟨a, rfl⟩ := exists_eq_mul_of_smul_eq hrange
    ((exists_smul_eq x').choose_spec.trans hb.symm)
  rw [orbitInvariant]
  exact (mk_connecting_mul h hi _ a hb').symm

/-- **The fibres of the invariant** are the orbits of `Bᴳ`: two points fixed by `G` in the
`B`-orbit of `x` have the same invariant exactly when they are in the same `Bᴳ`-orbit. -/
theorem orbitInvariant_eq_orbitInvariant_iff {x₁ x₂ : fixedOrbit G B x} :
    orbitInvariant hx hrange h hi x₁ = orbitInvariant hx hrange h hi x₂ ↔
      ∃ t : FixedPoints.subgroup G B, t • x₁ = x₂ := by
  obtain ⟨b₁, hb₁⟩ := exists_smul_eq x₁
  obtain ⟨b₂, hb₂⟩ := exists_smul_eq x₂
  have hb₁' := inv_mul_smul_mem_range_of_smul_eq hx hrange (b := b₁)
    (hb₁ ▸ smul_coe_fixedOrbit x₁)
  have hb₂' := inv_mul_smul_mem_range_of_smul_eq hx hrange (b := b₂)
    (hb₂ ▸ smul_coe_fixedOrbit x₂)
  rw [orbitInvariant_eq_mk_connecting hx hrange h hi hb₁ hb₁',
    orbitInvariant_eq_mk_connecting hx hrange h hi hb₂ hb₂', mk_connecting_eq_mk_connecting_iff]
  constructor
  · rintro ⟨t, ht, a, rfl⟩
    refine ⟨⟨t, ht⟩, Subtype.ext ?_⟩
    rw [coe_smul_fixedOrbit, ← hb₁, ← hb₂, mul_smul_eq hrange, mul_smul]
  · rintro ⟨t, rfl⟩
    obtain ⟨a, ha⟩ := exists_eq_mul_of_smul_eq hrange (b := t * b₁) (b' := b₂) <| by
      rw [hb₂, coe_smul_fixedOrbit, ← hb₁, mul_smul]
    exact ⟨t, t.property, a, ha⟩

/-- The invariant of `x` itself is the base point. -/
@[simp]
theorem orbitInvariant_self : orbitInvariant hx hrange h hi ⟨x, self_mem_fixedOrbit hx⟩ = 1 := by
  have h1 : ∀ g : G, (1 : B)⁻¹ * g • (1 : B) ∈ Set.range i := fun g ↦ ⟨1, by simp⟩
  rw [orbitInvariant_eq_mk_connecting hx hrange h hi (b := 1) (one_smul B x) h1,
    Cocycle.connecting_eq_one h hi h1 (one_mem _), mk_one]

/-- **Trivial invariants**: `inv(x, x')` is the base point exactly when `x'` is in the `Bᴳ`-orbit
of `x`. -/
theorem orbitInvariant_eq_one_iff {x' : fixedOrbit G B x} :
    orbitInvariant hx hrange h hi x' = 1 ↔
      ∃ t : FixedPoints.subgroup G B, t • ⟨x, self_mem_fixedOrbit hx⟩ = x' := by
  rw [← orbitInvariant_self hx hrange h hi, eq_comm, orbitInvariant_eq_orbitInvariant_iff]

/-- The invariant becomes trivial in `H¹(G, B)`. -/
@[simp]
theorem map_orbitInvariant (x' : fixedOrbit G B x) :
    map (ContinuousMonoidHom.id G) i h (orbitInvariant hx hrange h hi x') = 1 :=
  map_mk_connecting h hi _

/-- **The image of the invariant**: a class of `H¹(G, A)` is an invariant `inv(x, x')` exactly when
it becomes trivial in `H¹(G, B)`. -/
theorem map_eq_one_iff_mem_range_orbitInvariant {z : NonabelianH1 G A} :
    map (ContinuousMonoidHom.id G) i h z = 1 ↔ z ∈ Set.range (orbitInvariant hx hrange h hi) := by
  refine ⟨fun hz ↦ ?_, fun ⟨x', hx'⟩ ↦ hx' ▸ map_orbitInvariant hx hrange h hi x'⟩
  obtain ⟨b, hb, rfl⟩ := (map_eq_one_iff_exists_connecting h hi).mp hz
  exact ⟨⟨b • x, MulAction.mem_orbit x b, smul_eq_of_inv_mul_smul_mem_range hx hrange hb⟩,
    orbitInvariant_eq_mk_connecting hx hrange h hi rfl hb⟩

/-- **Rational orbits inside a geometric orbit**: the invariant induces a bijection from the
`Bᴳ`-orbits of points fixed by `G` in the `B`-orbit of `x` onto the kernel of
`H¹(G, A) → H¹(G, B)`. -/
noncomputable def fixedOrbitQuotientEquivKerMap :
    MulAction.orbitRel.Quotient (FixedPoints.subgroup G B) (fixedOrbit G B x) ≃
      {z : NonabelianH1 G A // map (ContinuousMonoidHom.id G) i h z = 1} :=
  Equiv.ofBijective
    (Quotient.lift
      (fun x' ↦ ⟨orbitInvariant hx hrange h hi x', map_orbitInvariant hx hrange h hi x'⟩)
      fun _ _ hx' ↦ Subtype.ext
        ((orbitInvariant_eq_orbitInvariant_iff hx hrange h hi).mpr hx').symm)
    ⟨fun y y' hyy' ↦ by
      induction y using Quotient.inductionOn
      induction y' using Quotient.inductionOn
      exact Quotient.sound (MulAction.mem_orbit_symm.mp
        ((orbitInvariant_eq_orbitInvariant_iff hx hrange h hi).mp (congrArg Subtype.val hyy'))),
    fun ⟨z, hz⟩ ↦ by
      obtain ⟨x', rfl⟩ := (map_eq_one_iff_mem_range_orbitInvariant hx hrange h hi).mp hz
      exact ⟨Quotient.mk _ x', rfl⟩⟩

/-- The class of `x'` goes to its invariant `inv(x, x')`. -/
@[simp]
theorem coe_fixedOrbitQuotientEquivKerMap_mk (x' : fixedOrbit G B x) :
    (fixedOrbitQuotientEquivKerMap hx hrange h hi (Quotient.mk _ x') : NonabelianH1 G A) =
      orbitInvariant hx hrange h hi x' :=
  (rfl)

variable {C : Type*} [Group C] [TopologicalSpace C] [MulDistribMulAction G C] {j : C →ₜ* A}
  (hj : ∀ (g : G) (c : C), j (ContinuousMonoidHom.id G g • c) = g • j c)

include hj in
/-- **Invariants coming from a subgroup of the stabilizer**: for a subgroup `I` of the stabilizer
of `x`, given by an equivariant topological embedding `j : C → A`, the invariant `inv(x, x')` lies
in the image of `H¹(G, C) → H¹(G, A)` exactly when `x' = b • x` for an element `b` with
`b⁻¹ * g • b ∈ I` for every `g`. -/
theorem orbitInvariant_mem_range_map_iff (hj' : IsEmbedding j) {x' : fixedOrbit G B x} :
    orbitInvariant hx hrange h hi x' ∈ Set.range (map (ContinuousMonoidHom.id G) j hj) ↔
      ∃ b : B, b • x = x' ∧ ∀ g : G, b⁻¹ * g • b ∈ Set.range (fun c ↦ i (j c)) := by
  constructor
  · rintro ⟨y, hy⟩
    induction y using induction_on with | mk c =>
    obtain ⟨b, hb⟩ := exists_smul_eq x'
    have hb' := inv_mul_smul_mem_range_of_smul_eq hx hrange (b := b)
      (hb ▸ smul_coe_fixedOrbit x')
    rw [orbitInvariant_eq_mk_connecting hx hrange h hi hb hb', map_mk, eq_comm, mk_eq_mk_iff] at hy
    obtain ⟨a, ha⟩ := hy
    refine ⟨b * i a, by rw [mul_smul_eq hrange, hb], fun g ↦ ⟨c g, ?_⟩⟩
    have := congrArg i (ha g)
    simp only [Cocycle.map_apply, ContinuousMonoidHom.id_toFun, map_mul, map_inv,
      Cocycle.apply_connecting, NonabelianH1.map_smul h] at this
    dsimp only
    rw [this, smul_mul', mul_inv_rev]
    group
  · rintro ⟨b, hb, hbI⟩
    have hb' : ∀ g : G, b⁻¹ * g • b ∈ Set.range i := fun g ↦ by
      obtain ⟨c, hc⟩ := hbI g
      exact ⟨j c, hc⟩
    have hij : ∀ (g : G) (c : C),
        (i.comp j) (ContinuousMonoidHom.id G g • c) = g • (i.comp j) c := fun g c ↦ by
      simp only [ContinuousMonoidHom.comp_toFun, ContinuousMonoidHom.id_toFun,
        NonabelianH1.map_smul hj, NonabelianH1.map_smul h]
    refine ⟨mk (Cocycle.connecting hij (hi.comp hj') b hbI), ?_⟩
    rw [orbitInvariant_eq_mk_connecting hx hrange h hi hb hb', map_mk]
    congr 1
    refine (Cocycle.eq_connecting_iff h hi hb').mpr fun g ↦ ?_
    have hg := Cocycle.apply_connecting hij (hi.comp hj') hbI g
    rw [ContinuousMonoidHom.comp_toFun] at hg
    rw [Cocycle.map_apply, ContinuousMonoidHom.id_toFun, hg]

end FixedOrbit

section FixedConjClass

variable {G A B : Type*} [Group G] [Group A] [TopologicalSpace A] [Group B] [TopologicalSpace B]
  [MulDistribMulAction G B] {i : A →ₜ* B} {δ : B} (hδ : ∀ g : G, g • δ = δ)
  (hrange : (i : A →* B).range = Subgroup.centralizer {δ})

include hδ hrange in
/-- If `G` fixes `b * δ * b⁻¹`, then `g ↦ b⁻¹ * g • b` takes values in the range of `i`. -/
theorem inv_mul_smul_mem_range_of_smul_mul_mul_inv_eq {b : B}
    (hb : ∀ g : G, g • (b * δ * b⁻¹) = b * δ * b⁻¹) (g : G) : b⁻¹ * g • b ∈ Set.range i :=
  let _ := conjMulAction B
  have := smulDistribClass_conjMulAction (G := G) (B := B)
  inv_mul_smul_mem_range_of_smul_eq (X := B) hδ (hrange.trans (stabilizer_conjMulAction δ).symm)
    (by simpa only [conjMulAction_smul] using hb) g

include hδ hrange in
/-- If `g ↦ b⁻¹ * g • b` takes values in the range of `i`, then `G` fixes `b * δ * b⁻¹`. -/
theorem smul_mul_mul_inv_eq_of_inv_mul_smul_mem_range {b : B}
    (hb : ∀ g : G, b⁻¹ * g • b ∈ Set.range i) (g : G) : g • (b * δ * b⁻¹) = b * δ * b⁻¹ := by
  let _ := conjMulAction B
  have := smulDistribClass_conjMulAction (G := G) (B := B)
  simpa only [conjMulAction_smul] using smul_eq_of_inv_mul_smul_mem_range (X := B) hδ
    (hrange.trans (stabilizer_conjMulAction δ).symm) hb g

variable [TopologicalSpace G] [MulDistribMulAction G A] [ContinuousMul B] [ContinuousSMul G B]
  (h : ∀ (g : G) (a : A), i (ContinuousMonoidHom.id G g • a) = g • i a) (hi : IsEmbedding i)

/-- The **invariant** `inv(δ, δ') ∈ H¹(G, A)` of an element `δ'` fixed by `G` and conjugate to
`δ`: writing `δ' = b * δ * b⁻¹`, the class of the cocycle `g ↦ b⁻¹ * g • b` of the centralizer
`A` of `δ`, which does not depend on `b` (`TauCeti.NonabelianH1.conjInvariant_eq_mk_connecting`).
In the notation `δ' = x⁻¹ δ x` of Galois cohomology it is the class of `σ ↦ x σ(x)⁻¹`. It is
`TauCeti.NonabelianH1.orbitInvariant` for the action of `B` on itself by conjugation. -/
noncomputable def conjInvariant (δ' : fixedConjClass G δ) : NonabelianH1 G A :=
  letI := conjMulAction B
  haveI := smulDistribClass_conjMulAction (G := G) (B := B)
  orbitInvariant hδ (hrange.trans (stabilizer_conjMulAction δ).symm) h hi
    ⟨δ', mem_fixedConjClass_iff_mem_fixedOrbit.mp δ'.property⟩

/-- **The invariant on a representative**: if `δ' = b * δ * b⁻¹`, then `inv(δ, δ')` is the class
of the connecting cocycle `g ↦ b⁻¹ * g • b`. The hypothesis `hb'` follows from `hb` by
`TauCeti.NonabelianH1.inv_mul_smul_mem_range_of_smul_mul_mul_inv_eq`. -/
theorem conjInvariant_eq_mk_connecting {δ' : fixedConjClass G δ} {b : B} (hb : b * δ * b⁻¹ = δ')
    (hb' : ∀ g : G, b⁻¹ * g • b ∈ Set.range i) :
    conjInvariant hδ hrange h hi δ' = mk (Cocycle.connecting h hi b hb') :=
  let _ := conjMulAction B
  have := smulDistribClass_conjMulAction (G := G) (B := B)
  orbitInvariant_eq_mk_connecting (X := B) hδ _ h hi ((conjMulAction_smul b δ).trans hb) hb'

/-- **The fibres of the invariant** are the orbits of `Bᴳ`: two elements fixed by `G` and conjugate
to `δ` have the same invariant exactly when they are conjugate under `Bᴳ`. -/
theorem conjInvariant_eq_conjInvariant_iff {δ₁ δ₂ : fixedConjClass G δ} :
    conjInvariant hδ hrange h hi δ₁ = conjInvariant hδ hrange h hi δ₂ ↔
      ∃ t : FixedPoints.subgroup G B, t • δ₁ = δ₂ :=
  let _ := conjMulAction B
  have := smulDistribClass_conjMulAction (G := G) (B := B)
  (orbitInvariant_eq_orbitInvariant_iff (X := B) hδ _ h hi).trans
    (exists_congr fun _ ↦ by
      simp only [Subtype.ext_iff, coe_smul_fixedOrbit, coe_smul_fixedConjClass, conjMulAction_smul])

/-- The invariant of `δ` itself is the base point. -/
@[simp]
theorem conjInvariant_self : conjInvariant hδ hrange h hi ⟨δ, self_mem_fixedConjClass hδ⟩ = 1 :=
  let _ := conjMulAction B
  have := smulDistribClass_conjMulAction (G := G) (B := B)
  orbitInvariant_self (X := B) hδ _ h hi

/-- **Trivial invariants**: `inv(δ, δ')` is the base point exactly when `δ'` is conjugate to `δ`
under `Bᴳ`. -/
theorem conjInvariant_eq_one_iff {δ' : fixedConjClass G δ} :
    conjInvariant hδ hrange h hi δ' = 1 ↔
      ∃ t : FixedPoints.subgroup G B, t • ⟨δ, self_mem_fixedConjClass hδ⟩ = δ' := by
  rw [← conjInvariant_self hδ hrange h hi, eq_comm, conjInvariant_eq_conjInvariant_iff]

/-- The invariant becomes trivial in `H¹(G, B)`. -/
@[simp]
theorem map_conjInvariant (δ' : fixedConjClass G δ) :
    map (ContinuousMonoidHom.id G) i h (conjInvariant hδ hrange h hi δ') = 1 :=
  map_mk_connecting h hi _

/-- **The image of the invariant**: a class of `H¹(G, A)` is an invariant `inv(δ, δ')` exactly when
it becomes trivial in `H¹(G, B)`. -/
theorem map_eq_one_iff_mem_range_conjInvariant {z : NonabelianH1 G A} :
    map (ContinuousMonoidHom.id G) i h z = 1 ↔ z ∈ Set.range (conjInvariant hδ hrange h hi) := by
  let _ := conjMulAction B
  have := smulDistribClass_conjMulAction (G := G) (B := B)
  rw [map_eq_one_iff_mem_range_orbitInvariant (X := B) hδ
    (hrange.trans (stabilizer_conjMulAction δ).symm) h hi]
  exact ⟨fun ⟨δ', hδ'⟩ ↦ ⟨⟨δ', mem_fixedConjClass_iff_mem_fixedOrbit.mpr δ'.property⟩, hδ'⟩,
    fun ⟨δ', hδ'⟩ ↦ ⟨⟨δ', mem_fixedConjClass_iff_mem_fixedOrbit.mp δ'.property⟩, hδ'⟩⟩

/-- **Rational classes inside a geometric conjugacy class**: the invariant induces a bijection from
the `Bᴳ`-conjugacy classes of elements fixed by `G` and conjugate to `δ` onto the kernel of
`H¹(G, A) → H¹(G, B)`. -/
noncomputable def fixedConjClassQuotientEquivKerMap :
    MulAction.orbitRel.Quotient (FixedPoints.subgroup G B) (fixedConjClass G δ) ≃
      {x : NonabelianH1 G A // map (ContinuousMonoidHom.id G) i h x = 1} :=
  letI := conjMulAction B
  haveI := smulDistribClass_conjMulAction (G := G) (B := B)
  (Quotient.congr (Equiv.subtypeEquivRight fun _ ↦ mem_fixedConjClass_iff_mem_fixedOrbit)
    fun _ _ ↦ by
      rw [MulAction.orbitRel_apply, MulAction.orbitRel_apply]
      exact exists_congr fun _ ↦ by
        simp only [Subtype.ext_iff, coe_smul_fixedOrbit, coe_smul_fixedConjClass,
          conjMulAction_smul, Equiv.subtypeEquivRight_apply_coe]).trans
    (fixedOrbitQuotientEquivKerMap hδ (hrange.trans (stabilizer_conjMulAction δ).symm) h hi)

/-- The class of `δ'` goes to its invariant `inv(δ, δ')`. -/
@[simp]
theorem coe_fixedConjClassQuotientEquivKerMap_mk (δ' : fixedConjClass G δ) :
    (fixedConjClassQuotientEquivKerMap hδ hrange h hi (Quotient.mk _ δ') : NonabelianH1 G A) =
      conjInvariant hδ hrange h hi δ' :=
  (rfl)

variable {C : Type*} [Group C] [TopologicalSpace C] [MulDistribMulAction G C] {j : C →ₜ* A}
  (hj : ∀ (g : G) (c : C), j (ContinuousMonoidHom.id G g • c) = g • j c)

include hj in
/-- **Invariants coming from a subgroup of the centralizer**: for a subgroup `I` of the
centralizer of `δ`, given by an equivariant topological embedding `j : C → A`, the invariant
`inv(δ, δ')` lies in the image of `H¹(G, C) → H¹(G, A)` exactly when `δ' = b * δ * b⁻¹` for an
element `b` with `b⁻¹ * g • b ∈ I` for every `g`. For `I` the stable centralizer of `δ` the right
side says that `δ'` is stably conjugate to `δ`. -/
theorem conjInvariant_mem_range_map_iff (hj' : IsEmbedding j) {δ' : fixedConjClass G δ} :
    conjInvariant hδ hrange h hi δ' ∈ Set.range (map (ContinuousMonoidHom.id G) j hj) ↔
      ∃ b : B, b * δ * b⁻¹ = δ' ∧ ∀ g : G, b⁻¹ * g • b ∈ Set.range (fun c ↦ i (j c)) :=
  let _ := conjMulAction B
  have := smulDistribClass_conjMulAction (G := G) (B := B)
  (orbitInvariant_mem_range_map_iff (X := B) hδ _ h hi hj hj').trans <|
    exists_congr fun b ↦ by rw [conjMulAction_smul]

end FixedConjClass

end NonabelianH1

end TauCeti
