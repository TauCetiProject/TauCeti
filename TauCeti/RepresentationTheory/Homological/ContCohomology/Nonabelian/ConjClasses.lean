/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Subgroup.Centralizer
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.InvariantCosets

/-!
# Rational conjugacy classes inside a geometric conjugacy class

Let a topological group `G` act on a topological group `B` by automorphisms, and let `δ ∈ B` be
fixed by `G`. The elements of `B` that are fixed by `G` and conjugate to `δ` in `B` form the set
`TauCeti.fixedConjClass G δ`, on which the fixed points `Bᴳ` act by conjugation. For a Galois group
`G = Gal(F^sep/F)` acting on the points `B = 𝒢(F^sep)` of an algebraic group over `F`, these are the
rational points of the geometric conjugacy class of `δ ∈ 𝒢(F)`, and the orbits of `Bᴳ = 𝒢(F)` are
the rational conjugacy classes they contain.

Let `i : A → B` be a `G`-equivariant topological embedding onto the centralizer of `δ`, such as the
inclusion of the points of the centralizer of `δ`. If `δ' = b δ b⁻¹` is fixed by `G`, then
`g ↦ b⁻¹ * g • b` takes values in the centralizer of `δ`, so it is a continuous cocycle of `A`, and
its class `inv(δ, δ') ∈ H¹(G, A)` does not depend on the choice of `b`
(`TauCeti.NonabelianH1.conjInvariant`). In the notation `δ' = x⁻¹ δ x` this is the class of
`σ ↦ x σ(x)⁻¹`, with `x = b⁻¹`. This file proves:

* `inv(δ, δ₁) = inv(δ, δ₂)` exactly when `δ₁` and `δ₂` are conjugate under `Bᴳ`;
* `inv(δ, δ')` is the base point exactly when `δ'` is conjugate to `δ` under `Bᴳ`;
* the classes `inv(δ, δ')` are exactly the classes of `H¹(G, A)` that become trivial in
  `H¹(G, B)`;

so that `inv(δ, -)` is a bijection from the `Bᴳ`-conjugacy classes of `fixedConjClass G δ` onto
the kernel of `H¹(G, A) → H¹(G, B)`. For a subgroup `I` of the centralizer, given by an
equivariant topological embedding `j : C → A`, the class `inv(δ, δ')` lies in the image of
`H¹(G, C)` exactly when `δ' = b δ b⁻¹` for some `b` with `b⁻¹ * g • b ∈ I` for every `g`. For `I`
the stable centralizer of a semisimple element of a connected reductive group this is the
condition defining stable conjugacy, so under the bijection above the rational classes inside the
stable class of `δ` correspond to the classes of `ker(H¹(G, A) → H¹(G, B))` that come from
`H¹(G, I)`; when `I` is the whole centralizer, as for strongly regular elements, the stable class is
the whole set `fixedConjClass G δ`.

The proof identifies `fixedConjClass G δ` with the `G`-invariant cosets of the centralizer through
`[b] ↦ b δ b⁻¹`, so that `inv(δ, -)` is the connecting map of the exact sequence
`Bᴳ → (B ⧸ i(A))ᴳ → H¹(G, A) → H¹(G, B)` of
`TauCeti/RepresentationTheory/Homological/ContCohomology/Nonabelian/InvariantCosets.lean`.

## Main definitions

* `TauCeti.fixedConjClass`: the elements fixed by `G` of the conjugacy class of `δ`, with the
  action of `Bᴳ` by conjugation.
* `TauCeti.NonabelianH1.conjInvariant`: the invariant `inv(δ, δ') ∈ H¹(G, A)`.
* `TauCeti.NonabelianH1.conjClassesEquiv`: the bijection from the `Bᴳ`-orbits on
  `fixedConjClass G δ` onto the kernel of `H¹(G, A) → H¹(G, B)`.

## Main results

* `TauCeti.NonabelianH1.conjInvariant_eq_mk_connecting`: `inv(δ, b δ b⁻¹)` is the class of
  `g ↦ b⁻¹ * g • b`, for any choice of `b`.
* `TauCeti.NonabelianH1.conjInvariant_eq_conjInvariant_iff`: two elements have the same invariant
  exactly when they are conjugate under `Bᴳ`.
* `TauCeti.NonabelianH1.conjInvariant_eq_one_iff`: the invariant is the base point exactly when
  the element is conjugate to `δ` under `Bᴳ`.
* `TauCeti.NonabelianH1.map_eq_one_iff_mem_range_conjInvariant`: the image of the invariant is the
  kernel of `H¹(G, A) → H¹(G, B)`.
* `TauCeti.NonabelianH1.conjInvariant_mem_range_map_iff`: the invariant comes from a subgroup `I`
  of the centralizer exactly when `δ'` is conjugate to `δ` by an element `b` with
  `b⁻¹ * g • b ∈ I` for every `g`.

## References

* J.-P. Serre, *Galois Cohomology*, Springer, 1997, I.5.4, Corollary 1 to Proposition 36.
* R. E. Kottwitz, *Stable trace formula: elliptic singular terms*, Math. Ann. 275 (1986), §4.1.
* J.-P. Labesse, *Cohomologie, stabilisation et changement de base*, Astérisque 257 (1999), §2.3.
-/

public section

open Topology

namespace TauCeti

section FixedConjClass

variable (G : Type*) {B : Type*} [Monoid G] [Group B] [MulDistribMulAction G B]

/-- The **`G`-fixed points of the conjugacy class** of `δ`: the elements of `B` fixed by `G` that
are conjugate to `δ` in `B`. For a Galois group acting on the points of an algebraic group over a
separable closure, these are the rational points of the geometric conjugacy class of `δ`. -/
def fixedConjClass (δ : B) : Set B :=
  {δ' | IsConj δ δ' ∧ ∀ g : G, g • δ' = δ'}

variable {G}

/-- Membership in the `G`-fixed points of the conjugacy class of `δ`. -/
theorem mem_fixedConjClass_iff {δ δ' : B} :
    δ' ∈ fixedConjClass G δ ↔ IsConj δ δ' ∧ ∀ g : G, g • δ' = δ' :=
  Iff.rfl

/-- An element fixed by `G` lies in the `G`-fixed points of its conjugacy class. -/
theorem self_mem_fixedConjClass {δ : B} (hδ : ∀ g : G, g • δ = δ) : δ ∈ fixedConjClass G δ :=
  ⟨IsConj.refl δ, hδ⟩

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

/-- An element of `fixedConjClass G δ` is `b * δ * b⁻¹` for some `b`. -/
private theorem exists_conj_eq {δ : B} (δ' : fixedConjClass G δ) : ∃ b : B, b * δ * b⁻¹ = δ' :=
  isConj_iff.mp (mem_fixedConjClass_iff.mp δ'.property).1

/-- An element of `fixedConjClass G δ` is fixed by `G`. -/
private theorem smul_coe_fixedConjClass {δ : B} (δ' : fixedConjClass G δ) (g : G) :
    g • (δ' : B) = δ' :=
  (mem_fixedConjClass_iff.mp δ'.property).2 g

omit [MulDistribMulAction G B] in
/-- `b⁻¹ * c` commutes with `δ` exactly when `b` and `c` conjugate `δ` to the same element. -/
private theorem commute_inv_mul_iff {δ b c : B} :
    Commute (b⁻¹ * c) δ ↔ c * δ * c⁻¹ = b * δ * b⁻¹ := by
  have e : b⁻¹ * c * δ * (b⁻¹ * c)⁻¹ = b⁻¹ * (c * δ * c⁻¹) * b := by group
  rw [Commute, SemiconjBy, ← mul_inv_eq_iff_eq_mul, e]
  refine ⟨fun H ↦ ?_, fun H ↦ by rw [H]; group⟩
  calc c * δ * c⁻¹ = b * (b⁻¹ * (c * δ * c⁻¹) * b) * b⁻¹ := by group
    _ = b * δ * b⁻¹ := by rw [H]

/-- For `δ` fixed by `G`, the element `b⁻¹ * g • b` commutes with `δ` exactly when `g` fixes
`b * δ * b⁻¹`. -/
private theorem commute_inv_mul_smul_iff {δ : B} (hδ : ∀ g : G, g • δ = δ) (b : B) (g : G) :
    Commute (b⁻¹ * g • b) δ ↔ g • (b * δ * b⁻¹) = b * δ * b⁻¹ := by
  rw [commute_inv_mul_iff, smul_mul', smul_mul', smul_inv', hδ g]

end FixedConjClass

namespace NonabelianH1

variable {G A B : Type*} [Group G] [Group A] [TopologicalSpace A] [Group B] [TopologicalSpace B]
  [MulDistribMulAction G B] {i : A →ₜ* B} {δ : B} (hδ : ∀ g : G, g • δ = δ)
  (hrange : (i : A →* B).range = Subgroup.centralizer {δ})

include hrange in
/-- An element of `B` is in the range of `i` exactly when it commutes with `δ`. -/
private theorem mem_range_iff_commute {b : B} : b ∈ Set.range i ↔ Commute b δ := by
  rw [Set.mem_range, ← Subgroup.mem_centralizer_singleton_iff, ← hrange, MonoidHom.mem_range,
    MonoidHom.coe_ofClass]

include hδ hrange in
/-- If `G` fixes `b * δ * b⁻¹`, then `g ↦ b⁻¹ * g • b` takes values in the range of `i`. -/
theorem inv_mul_smul_mem_range_of_smul_eq {b : B} (hb : ∀ g : G, g • (b * δ * b⁻¹) = b * δ * b⁻¹)
    (g : G) : b⁻¹ * g • b ∈ Set.range i :=
  (mem_range_iff_commute hrange).mpr ((commute_inv_mul_smul_iff hδ b g).mpr (hb g))

include hδ hrange in
/-- If `g ↦ b⁻¹ * g • b` takes values in the range of `i`, then `G` fixes `b * δ * b⁻¹`. -/
theorem smul_eq_of_inv_mul_smul_mem_range {b : B} (hb : ∀ g : G, b⁻¹ * g • b ∈ Set.range i)
    (g : G) : g • (b * δ * b⁻¹) = b * δ * b⁻¹ :=
  (commute_inv_mul_smul_iff hδ b g).mp ((mem_range_iff_commute hrange).mp (hb g))

include hrange in
/-- Two elements conjugating `δ` to the same element differ by an element of the range of `i`. -/
private theorem exists_eq_mul_of_conj_eq {b b' : B} (hbb' : b * δ * b⁻¹ = b' * δ * b'⁻¹) :
    ∃ a : A, b' = b * i a := by
  obtain ⟨a, ha⟩ := (mem_range_iff_commute hrange (b := b⁻¹ * b')).mpr
    (commute_inv_mul_iff.mpr hbb'.symm)
  exact ⟨a, by rw [ha, mul_inv_cancel_left]⟩

include hrange in
/-- Multiplying a conjugating element on the right by an element of the range of `i` does not
change the conjugate of `δ`. -/
private theorem mul_conj_eq (b : B) (a : A) : b * i a * δ * (b * i a)⁻¹ = b * δ * b⁻¹ := by
  have hc := (mem_range_iff_commute hrange).mp ⟨a, rfl⟩
  calc b * i a * δ * (b * i a)⁻¹ = b * (i a * δ) * (i a)⁻¹ * b⁻¹ := by group
    _ = b * δ * b⁻¹ := by rw [hc.eq]; group

variable [TopologicalSpace G] [MulDistribMulAction G A] [ContinuousMul B] [ContinuousSMul G B]
  (h : ∀ (g : G) (a : A), i (ContinuousMonoidHom.id G g • a) = g • i a) (hi : IsEmbedding i)

/-- The **invariant** `inv(δ, δ') ∈ H¹(G, A)` of an element `δ'` fixed by `G` and conjugate to
`δ`: writing `δ' = b * δ * b⁻¹`, the class of the cocycle `g ↦ b⁻¹ * g • b` of the centralizer
`A` of `δ`, which does not depend on `b` (`TauCeti.NonabelianH1.conjInvariant_eq_mk_connecting`).
In the notation `δ' = x⁻¹ δ x` of Galois cohomology it is the class of `σ ↦ x σ(x)⁻¹`. -/
noncomputable def conjInvariant (δ' : fixedConjClass G δ) : NonabelianH1 G A :=
  mk (Cocycle.connecting h hi (exists_conj_eq δ').choose
    (inv_mul_smul_mem_range_of_smul_eq hδ hrange fun g ↦ by
      rw [(exists_conj_eq δ').choose_spec]
      exact smul_coe_fixedConjClass δ' g))

/-- **The invariant on a representative**: if `δ' = b * δ * b⁻¹`, then `inv(δ, δ')` is the class
of the connecting cocycle `g ↦ b⁻¹ * g • b`. -/
theorem conjInvariant_eq_mk_connecting {δ' : fixedConjClass G δ} {b : B} (hb : b * δ * b⁻¹ = δ')
    (hb' : ∀ g : G, b⁻¹ * g • b ∈ Set.range i) :
    conjInvariant hδ hrange h hi δ' = mk (Cocycle.connecting h hi b hb') := by
  obtain ⟨a, rfl⟩ := exists_eq_mul_of_conj_eq hrange
    ((exists_conj_eq δ').choose_spec.trans hb.symm)
  rw [conjInvariant]
  exact (mk_connecting_mul h hi _ a hb').symm

/-- **The fibres of the invariant** are the orbits of `Bᴳ`: two elements fixed by `G` and conjugate
to `δ` have the same invariant exactly when they are conjugate under `Bᴳ`. -/
theorem conjInvariant_eq_conjInvariant_iff {δ₁ δ₂ : fixedConjClass G δ} :
    conjInvariant hδ hrange h hi δ₁ = conjInvariant hδ hrange h hi δ₂ ↔
      ∃ t : FixedPoints.subgroup G B, t • δ₁ = δ₂ := by
  obtain ⟨b₁, hb₁⟩ := exists_conj_eq δ₁
  obtain ⟨b₂, hb₂⟩ := exists_conj_eq δ₂
  have hb₁' := inv_mul_smul_mem_range_of_smul_eq hδ hrange (b := b₁)
    (hb₁ ▸ smul_coe_fixedConjClass δ₁)
  have hb₂' := inv_mul_smul_mem_range_of_smul_eq hδ hrange (b := b₂)
    (hb₂ ▸ smul_coe_fixedConjClass δ₂)
  rw [conjInvariant_eq_mk_connecting hδ hrange h hi hb₁ hb₁',
    conjInvariant_eq_mk_connecting hδ hrange h hi hb₂ hb₂', mk_connecting_eq_mk_connecting_iff]
  constructor
  · rintro ⟨t, ht, a, rfl⟩
    refine ⟨⟨t, ht⟩, Subtype.ext ?_⟩
    rw [coe_smul_fixedConjClass, ← hb₁, ← hb₂, mul_conj_eq hrange]
    group
  · rintro ⟨t, rfl⟩
    obtain ⟨a, ha⟩ := exists_eq_mul_of_conj_eq hrange (b := t * b₁) (b' := b₂) <| by
      rw [hb₂, coe_smul_fixedConjClass, ← hb₁]
      group
    exact ⟨t, t.property, a, ha⟩

/-- The invariant of `δ` itself is the base point. -/
@[simp]
theorem conjInvariant_self : conjInvariant hδ hrange h hi ⟨δ, self_mem_fixedConjClass hδ⟩ = 1 := by
  have h1 : ∀ g : G, (1 : B)⁻¹ * g • (1 : B) ∈ Set.range i := fun g ↦ ⟨1, by simp⟩
  rw [conjInvariant_eq_mk_connecting hδ hrange h hi (b := 1) (by simp) h1,
    Cocycle.connecting_eq_one h hi h1 (one_mem _), mk_one]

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
theorem map_eq_one_iff_mem_range_conjInvariant {x : NonabelianH1 G A} :
    map (ContinuousMonoidHom.id G) i h x = 1 ↔ x ∈ Set.range (conjInvariant hδ hrange h hi) := by
  refine ⟨fun hx ↦ ?_, fun ⟨δ', hδ'⟩ ↦ hδ' ▸ map_conjInvariant hδ hrange h hi δ'⟩
  obtain ⟨b, hb, rfl⟩ := (map_eq_one_iff_exists_connecting h hi).mp hx
  exact ⟨⟨b * δ * b⁻¹, isConj_iff.mpr ⟨b, rfl⟩, smul_eq_of_inv_mul_smul_mem_range hδ hrange hb⟩,
    conjInvariant_eq_mk_connecting hδ hrange h hi rfl hb⟩

/-- **Rational classes inside a geometric conjugacy class**: the invariant induces a bijection from
the `Bᴳ`-conjugacy classes of elements fixed by `G` and conjugate to `δ` onto the kernel of
`H¹(G, A) → H¹(G, B)`. -/
noncomputable def conjClassesEquiv :
    MulAction.orbitRel.Quotient (FixedPoints.subgroup G B) (fixedConjClass G δ) ≃
      {x : NonabelianH1 G A // map (ContinuousMonoidHom.id G) i h x = 1} :=
  Equiv.ofBijective
    (Quotient.lift (fun δ' ↦ ⟨conjInvariant hδ hrange h hi δ', map_conjInvariant hδ hrange h hi δ'⟩)
      fun _ _ hδ' ↦ Subtype.ext
        ((conjInvariant_eq_conjInvariant_iff hδ hrange h hi).mpr hδ').symm)
    ⟨fun x y hxy ↦ by
      induction x using Quotient.inductionOn
      induction y using Quotient.inductionOn
      exact Quotient.sound (MulAction.mem_orbit_symm.mp
        ((conjInvariant_eq_conjInvariant_iff hδ hrange h hi).mp (congrArg Subtype.val hxy))),
    fun ⟨x, hx⟩ ↦ by
      obtain ⟨δ', rfl⟩ := (map_eq_one_iff_mem_range_conjInvariant hδ hrange h hi).mp hx
      exact ⟨Quotient.mk _ δ', rfl⟩⟩

/-- The class of `δ'` goes to its invariant `inv(δ, δ')`. -/
@[simp]
theorem coe_conjClassesEquiv_mk (δ' : fixedConjClass G δ) :
    (conjClassesEquiv hδ hrange h hi (Quotient.mk _ δ') : NonabelianH1 G A) =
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
      ∃ b : B, b * δ * b⁻¹ = δ' ∧ ∀ g : G, b⁻¹ * g • b ∈ Set.range (fun c ↦ i (j c)) := by
  constructor
  · rintro ⟨y, hy⟩
    induction y using induction_on with | mk c =>
    obtain ⟨b, hb⟩ := exists_conj_eq δ'
    have hb' := inv_mul_smul_mem_range_of_smul_eq hδ hrange (b := b)
      (hb ▸ smul_coe_fixedConjClass δ')
    rw [conjInvariant_eq_mk_connecting hδ hrange h hi hb hb', map_mk, eq_comm, mk_eq_mk_iff] at hy
    obtain ⟨a, ha⟩ := hy
    refine ⟨b * i a, by rw [mul_conj_eq hrange, hb], fun g ↦ ⟨c g, ?_⟩⟩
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
    rw [conjInvariant_eq_mk_connecting hδ hrange h hi hb hb', map_mk]
    congr 1
    refine (Cocycle.eq_connecting_iff h hi hb').mpr fun g ↦ ?_
    have hg := Cocycle.apply_connecting hij (hi.comp hj') hbI g
    rw [ContinuousMonoidHom.comp_toFun] at hg
    rw [Cocycle.map_apply, ContinuousMonoidHom.id_toFun, hg]

end NonabelianH1

end TauCeti
