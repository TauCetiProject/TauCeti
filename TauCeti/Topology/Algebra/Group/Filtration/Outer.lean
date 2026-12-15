/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.Filtration.Equiv
import Mathlib.Algebra.Group.MinimalAxioms

/-!
# Outer filtered isomorphisms

Outer filtered isomorphisms are filtered isomorphisms modulo postcomposition with an
inner automorphism of the codomain. Composition and inversion descend to outer classes.
For a filtration compared with itself, the outer classes form a group, with multiplication
given by composition as in `TauCeti.ContinuousAut`. The equivalence
`TauCeti.FilteredOut.continuousOutMulEquiv` identifies this group with the image of
`TauCeti.filteredAut` in `TauCeti.ContinuousOut`.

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

private def toOuterImage : FilteredOut F F S → (filteredAut F S).map ContinuousOut.mk :=
  lift (fun e ↦ ContinuousOut.mk.subgroupMap (filteredAut F S)
    ⟨e.val, mem_filteredAut.mpr e.property⟩) fun e g ↦ by
      apply Subtype.ext
      -- Rewrite the quotient representatives after dropping the dependent membership proofs.
      change ContinuousOut.mk (e.trans (FilteredEquiv.conj F S g)).val = ContinuousOut.mk e.val
      have hconj : ContinuousOut.mk (ContinuousAut.conj g) = 1 := ContinuousOut.mk_conj g
      rw [FilteredEquiv.coe_trans, FilteredEquiv.coe_conj, ← ContinuousAut.mul_def,
        map_mul, hconj, one_mul]

private theorem coe_toOuterImage_mk (e : FilteredEquiv F F S) :
    (toOuterImage (mk e) : ContinuousOut G) = ContinuousOut.mk e.val := rfl

private theorem toOuterImage_injective :
    Function.Injective (toOuterImage (F := F) (S := S)) := by
  intro a b hab
  obtain ⟨e, rfl⟩ := mk_surjective a
  obtain ⟨f, rfl⟩ := mk_surjective b
  have hclasses : ContinuousOut.mk f.val = ContinuousOut.mk e.val := by
    simpa only [coe_toOuterImage_mk] using (congrArg Subtype.val hab).symm
  obtain ⟨g, hg⟩ := MonoidHom.mem_range.mp (QuotientGroup.eq_iff_div_mem.mp hclasses)
  refine mk_eq_mk_iff.mpr ⟨g, Subtype.ext ?_⟩
  rw [FilteredEquiv.coe_trans, FilteredEquiv.coe_conj, ← ContinuousAut.mul_def]
  exact eq_div_iff_mul_eq'.mp hg

private theorem toOuterImage_trans (a b : FilteredOut F F S) :
    toOuterImage (a.trans b) = toOuterImage b * toOuterImage a := by
  obtain ⟨e, rfl⟩ := mk_surjective a
  obtain ⟨f, rfl⟩ := mk_surjective b
  apply Subtype.ext
  simp only [mk_trans_mk, Subgroup.coe_mul, coe_toOuterImage_mk, FilteredEquiv.coe_trans,
    ← ContinuousAut.mul_def, map_mul]

private theorem toOuterImage_symm (a : FilteredOut F F S) :
    toOuterImage a.symm = (toOuterImage a)⁻¹ := by
  obtain ⟨e, rfl⟩ := mk_surjective a
  apply Subtype.ext
  simp only [symm_mk, Subgroup.coe_inv, coe_toOuterImage_mk, FilteredEquiv.coe_symm,
    ← ContinuousAut.inv_def, map_inv]

private theorem toOuterImage_refl : toOuterImage (mk (FilteredEquiv.refl F S)) = 1 := by
  apply Subtype.ext
  simp only [Subgroup.coe_one, coe_toOuterImage_mk, FilteredEquiv.coe_refl,
    ← ContinuousAut.one_def, map_one]

/-- Outer filtered automorphisms form a group under composition. -/
@[no_expose]
instance : Group (FilteredOut F F S) := by
  letI : One (FilteredOut F F S) := ⟨mk (FilteredEquiv.refl F S)⟩
  letI : Mul (FilteredOut F F S) := ⟨fun a b ↦ b.trans a⟩
  letI : Inv (FilteredOut F F S) := ⟨symm⟩
  -- Unfold the local operations to apply the descent lemmas and use the laws in the image.
  refine Group.ofLeftAxioms (fun a b c ↦ toOuterImage_injective ?_)
    (fun a ↦ toOuterImage_injective ?_) (fun a ↦ toOuterImage_injective ?_)
  · change toOuterImage (c.trans (b.trans a)) = toOuterImage ((c.trans b).trans a)
    simp only [toOuterImage_trans, mul_assoc]
  · change toOuterImage (a.trans (mk (FilteredEquiv.refl F S))) = toOuterImage a
    simp only [toOuterImage_trans, toOuterImage_refl, one_mul]
  · change toOuterImage (a.trans a.symm) = toOuterImage (mk (FilteredEquiv.refl F S))
    simp only [toOuterImage_trans, toOuterImage_symm, toOuterImage_refl, inv_mul_cancel]

/-- The group of outer filtered automorphisms is the image of the filtration-preserving
automorphisms in `ContinuousOut G`. -/
noncomputable def continuousOutMulEquiv :
    FilteredOut F F S ≃* (filteredAut F S).map ContinuousOut.mk := by
  refine MulEquiv.ofBijective (f := (⟨toOuterImage, fun a b ↦ toOuterImage_trans b a⟩ :
    FilteredOut F F S →ₙ* (filteredAut F S).map ContinuousOut.mk))
    ⟨toOuterImage_injective, ?_⟩
  intro x
  obtain ⟨e, he, h⟩ := Subgroup.mem_map.mp x.property
  refine ⟨mk ⟨e, mem_filteredAut.mp he⟩, Subtype.ext ?_⟩
  exact (coe_toOuterImage_mk _).trans h

/-- The image in `ContinuousOut G` is the outer class of the same representative. -/
@[simp]
theorem continuousOutMulEquiv_mk (e : FilteredEquiv F F S) :
    (continuousOutMulEquiv (mk e) : ContinuousOut G) = ContinuousOut.mk e.val :=
  coe_toOuterImage_mk e

/-- The group identity is the class of the identity filtered isomorphism. -/
@[simp]
theorem mk_refl : mk (FilteredEquiv.refl F S) = 1 :=
  (rfl)

/-- Multiplication composes representatives in the order of function composition. -/
@[simp]
theorem mk_mul_mk (e f : FilteredEquiv F F S) : mk e * mk f = mk (f.trans e) :=
  mk_trans_mk f e

/-- Group inversion inverts the representative. -/
@[simp]
theorem inv_mk (e : FilteredEquiv F F S) : (mk e)⁻¹ = mk e.symm :=
  symm_mk e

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
