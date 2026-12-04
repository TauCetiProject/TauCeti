/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.Filtration.Equiv
import Mathlib.Algebra.Group.TransferInstance

/-!
# Outer filtered isomorphisms

Outer filtered isomorphisms are filtered isomorphisms modulo postcomposition with an
inner automorphism of the codomain. Composition and inversion descend to outer classes.
For a filtration compared with itself, the outer classes form a group, with multiplication
given by composition as in `TauCeti.ContinuousAut`. This is the quotient of the subgroup
of filtration-preserving continuous automorphisms by the inner automorphisms.

The quotient is the orbit quotient of the action of the target group by postcomposition with
`TauCeti.ContinuousAut.conj`. A map out of the quotient can be defined on filtered isomorphisms
by showing that it is invariant under this action.

## References

* S.-H. Hyeon, *The m-step solvable anabelian geometry of mixed-characteristic local fields*,
  J. London Math. Soc. (2) **112** (2025), e70402, §2.
-/

public section

namespace TauCeti

variable {G H K L : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  [Group K] [TopologicalSpace K] [Group L] [TopologicalSpace L]
  {F : GroupFiltration G} {F' : GroupFiltration H} {F'' : GroupFiltration K}
  {F₄ : GroupFiltration L} {S : Set ℝ}

section Target

variable [SeparatelyContinuousMul H]

private def postConj (g : H) (e : FilteredEquiv F F' S) : FilteredEquiv F F' S :=
  e.trans (FilteredEquiv.conj F' S g)

private instance : MulAction H (FilteredEquiv F F' S) where
  smul := postConj
  -- Express the action fields through postConj so the coercion lemmas can rewrite them.
  one_smul e := show postConj 1 e = e from
    Subtype.ext (ContinuousMulEquiv.ext fun x ↦ by simp [postConj])
  mul_smul g h e := show postConj (g * h) e = postConj g (postConj h e) from
    Subtype.ext (ContinuousMulEquiv.ext fun x ↦ by simp [postConj, mul_assoc])

private theorem smul_def (g : H) (e : FilteredEquiv F F' S) :
    g • e = e.trans (FilteredEquiv.conj F' S g) := rfl

private theorem orbitRel_iff {e f : FilteredEquiv F F' S} :
    MulAction.orbitRel H (FilteredEquiv F F' S) e f ↔
      ∃ g : H, f.trans (FilteredEquiv.conj F' S g) = e := by
  simp only [MulAction.orbitRel_apply, MulAction.mem_orbit_iff, smul_def]

/-- Filtered isomorphisms modulo postcomposition by inner automorphisms of the target. -/
def FilteredOut (F : GroupFiltration G) (F' : GroupFiltration H) (S : Set ℝ) : Type _ :=
  MulAction.orbitRel.Quotient H (FilteredEquiv F F' S)

namespace FilteredOut

/-- The outer class of a filtered isomorphism. -/
def mk (e : FilteredEquiv F F' S) : FilteredOut F F' S :=
  Quotient.mk (MulAction.orbitRel H (FilteredEquiv F F' S)) e

/-- Every outer filtered isomorphism has a filtered representative. -/
theorem mk_surjective : Function.Surjective (mk : FilteredEquiv F F' S → FilteredOut F F' S) :=
  Quotient.exists_rep

/-- Two representatives have the same outer class exactly when they differ by an inner
automorphism of the target. -/
theorem mk_eq_mk_iff {e f : FilteredEquiv F F' S} :
    mk e = mk f ↔ ∃ g : H, e.trans (FilteredEquiv.conj F' S g) = f :=
  ⟨fun h ↦ orbitRel_iff.mp (Quotient.exact h.symm),
    fun h ↦ (Quotient.sound (orbitRel_iff.mpr h)).symm⟩

/-- Postcomposition by an inner automorphism preserves the outer class. -/
@[simp]
theorem mk_trans_conj (e : FilteredEquiv F F' S) (g : H) :
    mk (e.trans (FilteredEquiv.conj F' S g)) = mk e :=
  (mk_eq_mk_iff.mpr ⟨g, rfl⟩).symm

/-- A map on filtered isomorphisms invariant under postcomposition by inner automorphisms
descends to their outer classes. -/
def lift {X : Sort*} (f : FilteredEquiv F F' S → X)
    (hf : ∀ (e : FilteredEquiv F F' S) (g : H), f (e.trans (FilteredEquiv.conj F' S g)) = f e) :
    FilteredOut F F' S → X :=
  Quotient.lift f fun a b h ↦ by
    obtain ⟨g, rfl⟩ := orbitRel_iff.mp h
    exact hf b g

@[simp]
theorem lift_mk {X : Sort*} (f : FilteredEquiv F F' S → X) (hf) (e : FilteredEquiv F F' S) :
    lift f hf (mk e) = f e :=
  (rfl)

section Composition

variable [SeparatelyContinuousMul K]

/-- Compose two outer filtered isomorphisms by composing their representatives. -/
def trans (a : FilteredOut F F' S) (b : FilteredOut F' F'' S) : FilteredOut F F'' S :=
  Quotient.liftOn₂ a b (fun e f ↦ mk (e.trans f)) (by
    intro e f e' f' he hf
    obtain ⟨g, rfl⟩ := orbitRel_iff.mp he
    obtain ⟨h, rfl⟩ := orbitRel_iff.mp hf
    -- Moving the first inner automorphism through f' conjugates by the image of its element.
    symm
    refine mk_eq_mk_iff.mpr ⟨h * f'.val g, Subtype.ext (ContinuousMulEquiv.ext fun x ↦ ?_)⟩
    simp [mul_assoc])

@[simp]
theorem mk_trans_mk (e : FilteredEquiv F F' S) (f : FilteredEquiv F' F'' S) :
    (mk e).trans (mk f) = mk (e.trans f) :=
  (rfl)

/-- Composition of outer classes is associative. -/
theorem trans_assoc [SeparatelyContinuousMul L] (a : FilteredOut F F' S) (b : FilteredOut F' F'' S)
    (c : FilteredOut F'' F₄ S) : (a.trans b).trans c = a.trans (b.trans c) := by
  obtain ⟨e, rfl⟩ := mk_surjective a
  obtain ⟨f, rfl⟩ := mk_surjective b
  obtain ⟨g, rfl⟩ := mk_surjective c
  simpa only [mk_trans_mk] using congrArg mk (e.trans_assoc f g)

end Composition

variable [SeparatelyContinuousMul G]

/-- The inverse outer class, represented by the inverse of any representative. -/
def symm (a : FilteredOut F F' S) : FilteredOut F' F S :=
  lift (fun e ↦ mk e.symm) (by
    intro e g
    refine (mk_eq_mk_iff.mpr ⟨e.val.symm g⁻¹, ?_⟩).symm
    apply Subtype.ext
    ext x
    simp [mul_assoc]) a

@[simp]
theorem symm_mk (e : FilteredEquiv F F' S) : (mk e).symm = mk e.symm :=
  (rfl)

/-- Inverting an outer class twice gives back the original class. -/
@[simp]
theorem symm_symm (a : FilteredOut F F' S) : a.symm.symm = a := by
  obtain ⟨e, rfl⟩ := mk_surjective a
  simp

private abbrev filteredAut (F : GroupFiltration G) (S : Set ℝ) : Subgroup (ContinuousAut G) where
  carrier := {e | IsFiltered F F S e}
  one_mem' := IsFiltered.refl
  mul_mem' he hf := hf.trans he
  inv_mem' he := he.symm

private def quotientEquiv : FilteredOut F F S ≃
    filteredAut F S ⧸ (ContinuousAut.conj : G →* ContinuousAut G).range.subgroupOf
      (filteredAut F S) := by
  refine Quotient.congrRight fun e f ↦ ?_
  let a : filteredAut F S := e
  let b : filteredAut F S := f
  rw [orbitRel_iff, QuotientGroup.leftRel_apply (x := a) (y := b), ← QuotientGroup.eq,
    QuotientGroup.eq_iff_div_mem, Subgroup.mem_subgroupOf, Subgroup.coe_div, MonoidHom.mem_range]
  refine exists_congr fun g ↦ Subtype.ext_iff.trans ?_
  rw [FilteredEquiv.coe_trans, FilteredEquiv.coe_conj, ← ContinuousAut.mul_def,
    eq_div_iff_mul_eq']

/-- Outer filtered automorphisms form a group under composition. -/
@[no_expose]
instance : Group (FilteredOut F F S) := Equiv.group quotientEquiv

-- The quotient equivalence leaves representatives unchanged in both directions, so the
-- transferred operations reduce on representatives to those of the filtered subgroup.

/-- The group identity is the class of the identity filtered isomorphism. -/
@[simp]
theorem mk_refl : mk (FilteredEquiv.refl F S) = 1 :=
  congrArg mk (Subtype.ext FilteredEquiv.coe_refl)

/-- Multiplication composes representatives in the order of function composition. -/
@[simp]
theorem mk_mul_mk (e f : FilteredEquiv F F S) : mk e * mk f = mk (f.trans e) :=
  congrArg mk (Subtype.ext (FilteredEquiv.coe_trans f e).symm)

/-- Group inversion inverts the representative. -/
@[simp]
theorem inv_mk (e : FilteredEquiv F F S) : (mk e)⁻¹ = mk e.symm :=
  congrArg mk (Subtype.ext (FilteredEquiv.coe_symm e).symm)

omit [SeparatelyContinuousMul G] in
/-- Composing with the identity on the target leaves an outer class unchanged. -/
@[simp]
theorem trans_one (a : FilteredOut F F' S) : a.trans (1 : FilteredOut F' F' S) = a := by
  obtain ⟨e, rfl⟩ := mk_surjective a
  rw [← mk_refl]
  simp only [mk_trans_mk, FilteredEquiv.trans_refl]

/-- Composing with the identity on the source leaves an outer class unchanged. -/
@[simp]
theorem one_trans (a : FilteredOut F F' S) : (1 : FilteredOut F F S).trans a = a := by
  obtain ⟨e, rfl⟩ := mk_surjective a
  rw [← mk_refl]
  simp only [mk_trans_mk, FilteredEquiv.refl_trans]

/-- Composing an outer class with its inverse gives the identity on the source. -/
@[simp]
theorem trans_symm (a : FilteredOut F F' S) : a.trans a.symm = (1 : FilteredOut F F S) := by
  obtain ⟨e, rfl⟩ := mk_surjective a
  simp

/-- Composing the inverse with an outer class gives the identity on the target. -/
@[simp]
theorem symm_trans (a : FilteredOut F F' S) : a.symm.trans a = (1 : FilteredOut F' F' S) := by
  obtain ⟨e, rfl⟩ := mk_surjective a
  simp

end FilteredOut

end Target

end TauCeti
