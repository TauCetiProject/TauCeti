/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Baire.MontgomeryNovikov
public import Mathlib.GroupTheory.GroupAction.Blocks
public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.Topology.Algebra.Group.Defs
public import Mathlib.Topology.Algebra.Monoid.Defs

/-!
# Vaught transforms

Let a topological group `G` act on a set `X`. The **Vaught transform** of a set `A ⊆ X` over a
set `U ⊆ G` is the set `A^{ΔU}` of points `x` such that `g • x ∈ A` for non-meagrely many
`g ∈ U` (`Set.vaughtTransform`). Vaught transforms are the category quantifiers of the theory of
Borel actions of Polish groups: for a jointly measurable action of a second countable group with
its Borel σ-algebra, the Vaught transform of a Borel set over an open set is Borel, by the
Montgomery–Novikov theorem (`MeasurableSet.vaughtTransform`). Becker and Kechris build a Polish
topology in which a Borel action of a Polish group becomes continuous from a countable family of
Borel sets closed under Boolean operations and Vaught transforms over basic open sets; this file
proves the identities that make such a family manageable.

* Vaught transforms commute with countable unions in either argument
  (`Set.vaughtTransform_iUnion_left`, `Set.vaughtTransform_iUnion_right`).
* The transform of a complement is a countable union of complements of transforms over basic
  open sets (`Set.vaughtTransform_compl_left`): `g • x ∉ A` for non-meagrely many `g ∈ U` exactly
  when `g • x ∈ A` for only meagrely many `g` in some non-meagre basic open `V ⊆ U`.
* Translating a point on the right translates the open set
  (`Set.smul_mem_vaughtTransform_iff`, `Set.smul_vaughtTransform`), and translating the set on the
  left translates the open set on the left (`Set.vaughtTransform_smul_set_left`). In particular
  the transform over the whole group is invariant (`Set.smul_vaughtTransform_univ`), and in a Baire
  group it fixes every invariant set (`Set.vaughtTransform_univ_eq_self`).

## Main definitions

* `Set.vaughtTransform A U`: the Vaught transform `A^{ΔU}`.

## Main results

* `MeasurableSet.vaughtTransform`: the Vaught transform of a Borel set over an open set is Borel.
* `Set.vaughtTransform_compl_left`: the complement identity.
* `Set.vaughtTransform_iUnion_left`: the countable union identity.
* `Set.smul_vaughtTransform`, `Set.vaughtTransform_smul_set_left`: the translation identities.

## References

* R. Vaught, *Invariant sets in topology and logic*, Fund. Math. 82 (1974), 269–294.
* A. S. Kechris, *Classical Descriptive Set Theory*, Springer, 1995, §16.B.
* H. Becker and A. S. Kechris, *The descriptive set theory of Polish group actions*, London
  Mathematical Society Lecture Note Series 232, Cambridge University Press, 1996.
* H. Becker and A. S. Kechris, *Borel actions of Polish groups*, arXiv:math/9304208; Bull. Amer.
  Math. Soc. 28 (1993).
-/

public section

open Filter Topology TopologicalSpace Pointwise

namespace Set

variable {G X : Type*} [TopologicalSpace G]

section SMul

variable [SMul G X] {A B : Set X} {U V : Set G} {x : X}

/-- The **Vaught transform** `A^{ΔU}` of a set `A ⊆ X` over a set `U ⊆ G`: the points `x` such
that `g • x ∈ A` for non-meagrely many `g ∈ U`. -/
def vaughtTransform (A : Set X) (U : Set G) : Set X :=
  {x | ¬ IsMeagre (U ∩ (· • x) ⁻¹' A)}

@[simp]
theorem mem_vaughtTransform : x ∈ A.vaughtTransform U ↔ ¬ IsMeagre (U ∩ (· • x) ⁻¹' A) :=
  Iff.rfl

/-- The Vaught transform is monotone in both arguments. -/
@[gcongr]
theorem vaughtTransform_subset (hAB : A ⊆ B) (hUV : U ⊆ V) :
    A.vaughtTransform U ⊆ B.vaughtTransform V :=
  fun _ hx hm => hx (hm.mono (inter_subset_inter hUV (preimage_mono hAB)))

@[simp]
theorem vaughtTransform_empty_left (U : Set G) : (∅ : Set X).vaughtTransform U = ∅ := by
  ext x
  simp [IsMeagre.empty]

@[simp]
theorem vaughtTransform_empty_right (A : Set X) : A.vaughtTransform (∅ : Set G) = ∅ := by
  ext x
  simp [IsMeagre.empty]

/-- **The countable union identity**: the Vaught transform of a countable union is the union of
the Vaught transforms. -/
theorem vaughtTransform_iUnion_left {ι : Sort*} [Countable ι] (A : ι → Set X) (U : Set G) :
    (⋃ i, A i).vaughtTransform U = ⋃ i, (A i).vaughtTransform U := by
  ext x
  simp only [mem_vaughtTransform, preimage_iUnion, inter_iUnion, mem_iUnion]
  exact isMeagre_iUnion_iff.not.trans not_forall

/-- The Vaught transform over a countable union of sets of `G` is the union of the Vaught
transforms. -/
theorem vaughtTransform_iUnion_right {ι : Sort*} [Countable ι] (A : Set X) (U : ι → Set G) :
    A.vaughtTransform (⋃ i, U i) = ⋃ i, A.vaughtTransform (U i) := by
  ext x
  simp only [mem_vaughtTransform, iUnion_inter, mem_iUnion]
  exact isMeagre_iUnion_iff.not.trans not_forall

/-- **The complement identity.** If `b` is a countable basis of `G`, `U` is open and every set
`{g | g • x ∈ A}` has the Baire property (for instance, `A` is Borel and the action is measurable),
then `g • x ∉ A` for non-meagrely many `g ∈ U` exactly when, for some non-meagre basic open
`V ⊆ U`, `g • x ∈ A` for only meagrely many `g ∈ V`. -/
theorem vaughtTransform_compl_left (hA : ∀ x : X, BaireMeasurableSet ((· • x : G → X) ⁻¹' A))
    (hU : IsOpen U) {b : Set (Set G)} (hb : IsTopologicalBasis b) (hbc : b.Countable) :
    Aᶜ.vaughtTransform U = ⋃ V ∈ {V ∈ b | V ⊆ U ∧ ¬ IsMeagre V}, (A.vaughtTransform V)ᶜ := by
  ext x
  simp only [mem_vaughtTransform, preimage_compl, mem_iUnion, mem_compl_iff, not_not, exists_prop,
    mem_ofPred_eq, and_assoc]
  exact (hA x).not_isMeagre_inter_compl_iff hU hb hbc

/-- **The Vaught transform of a Borel set over an open set is Borel**, for a jointly measurable
action of a second countable group with its Borel σ-algebra. -/
theorem _root_.MeasurableSet.vaughtTransform [MeasurableSpace G] [BorelSpace G]
    [SecondCountableTopology G] [MeasurableSpace X] [MeasurableSMul₂ G X] (hA : MeasurableSet A)
    (hU : IsOpen U) : MeasurableSet (A.vaughtTransform U) :=
  -- The Montgomery–Novikov theorem for `{(x, g) | g • x ∈ A}`, whose section at `x` is
  -- `(· • x) ⁻¹' A` by definition.
  MeasurableSet.setOf_not_isMeagre_inter_curry_left
    (s := {p : X × G | p.2 • p.1 ∈ A}) ((measurable_snd.smul measurable_fst) hA) hU

end SMul

section Group

variable [Group G] [MulAction G X] [ContinuousMul G] {A : Set X} {U : Set G}

/-- **Translating the point**: `h • x` lies in the Vaught transform of `A` over `U` exactly when
`x` lies in the Vaught transform over the right translate `U * {h}`. -/
theorem smul_mem_vaughtTransform_iff (h : G) (x : X) :
    h • x ∈ A.vaughtTransform U ↔ x ∈ A.vaughtTransform (U * {h}) := by
  -- Right multiplication by `h` carries the first set of group elements onto the second.
  have : U ∩ (· • h • x) ⁻¹' A = Homeomorph.mulRight h ⁻¹' (U * {h} ∩ (· • x) ⁻¹' A) := by
    ext g
    simp [mul_singleton, mul_smul]
  rw [mem_vaughtTransform, mem_vaughtTransform, this, Homeomorph.isMeagre_preimage]

/-- **The translation identity**: translating the Vaught transform by `g` translates the open set
on the right by `g⁻¹`. -/
theorem smul_vaughtTransform (g : G) (A : Set X) (U : Set G) :
    g • A.vaughtTransform U = A.vaughtTransform (U * {g⁻¹}) := by
  ext x
  rw [mem_smul_set_iff_inv_smul_mem, smul_mem_vaughtTransform_iff]

/-- The Vaught transform over the whole group is invariant. -/
theorem smul_vaughtTransform_univ (g : G) (A : Set X) :
    g • A.vaughtTransform (univ : Set G) = A.vaughtTransform (univ : Set G) := by
  rw [smul_vaughtTransform, mul_singleton, image_mul_right, preimage_univ]

/-- **Translating the set**: the Vaught transform of `g • A` over `U` is the Vaught transform of
`A` over the left translate `g⁻¹ • U`. -/
theorem vaughtTransform_smul_set_left (g : G) (A : Set X) (U : Set G) :
    (g • A).vaughtTransform U = A.vaughtTransform (g⁻¹ • U) := by
  ext x
  -- Left multiplication by `g⁻¹` carries the first set of group elements onto the second.
  have : U ∩ (· • x) ⁻¹' (g • A) = Homeomorph.mulLeft g⁻¹ ⁻¹' (g⁻¹ • U ∩ (· • x) ⁻¹' A) := by
    ext h
    simp [mem_smul_set_iff_inv_smul_mem, mul_smul]
  rw [mem_vaughtTransform, mem_vaughtTransform, this, Homeomorph.isMeagre_preimage]

omit [ContinuousMul G] in
/-- In a Baire group the Vaught transform over the whole group fixes every invariant set. -/
theorem vaughtTransform_univ_eq_self [BaireSpace G] (hA : MulAction.IsInvariantBlock G A) :
    A.vaughtTransform (univ : Set G) = A := by
  ext x
  by_cases hx : x ∈ A
  · have : (· • x : G → X) ⁻¹' A = univ := eq_univ_of_forall fun g => hA g (smul_mem_smul_set hx)
    simpa [this, hx] using not_isMeagre_of_isOpen isOpen_univ univ_nonempty
  · have : (· • x : G → X) ⁻¹' A = ∅ := eq_empty_of_forall_notMem fun g hg =>
      hx (by simpa using hA g⁻¹ (smul_mem_smul_set (a := g⁻¹) hg))
    simp [this, hx, IsMeagre.empty]

end Group

end Set
