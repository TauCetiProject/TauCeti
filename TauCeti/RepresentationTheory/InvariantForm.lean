/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.PerfectPairing.Basic
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.RepresentationTheory.Stabilizer
public import TauCeti.GroupTheory.GroupAction.Closure
public import TauCeti.LinearAlgebra.BilinearForm.Basic
public import TauCeti.LinearAlgebra.BilinearForm.Isometry.Basic
public import TauCeti.RepresentationTheory.Dual
public import TauCeti.RepresentationTheory.Intertwining
public import TauCeti.RepresentationTheory.Irreducible
public import TauCeti.RepresentationTheory.Irreducible.Absolute
import TauCeti.RepresentationTheory.Stabilizer

/-!
# Invariant bilinear forms on a representation

A bilinear form `B` on the space of a representation `ρ` of `G` is **invariant** when every `ρ g`
preserves it, `B (ρ g x) (ρ g y) = B x y`.  The invariant forms are a submodule of all bilinear
forms, and read as maps `V → V*` they are exactly the intertwiners from `ρ` to its dual
representation -- the concrete form of the statement that they are the `G`-invariants of a space
of bilinear forms.  Cutting the invariant forms down by symmetry, respectively by alternation,
gives two further submodules, and away from characteristic two they meet only in `0`.

On an **irreducible** representation the invariant forms are tightly constrained, and the three
constraints proved here are the ones the Frobenius-Schur trichotomy is read off from.  First, the
left radical of an invariant form is the kernel of an intertwiner out of an irreducible
representation, so a nonzero invariant form on one is nondegenerate.  Second, on an absolutely
irreducible representation, where every endomorphism commuting with the action is a scalar, a
nonzero invariant form is unique up to a scalar; this covers an irreducible representation of
finite dimension over an algebraically closed field, whose invariant forms are therefore the line
that a nonzero one spans.  Third -- and this is the
point -- the flip of an invariant form is invariant, so a nonzero invariant form is a scalar
multiple of its own flip; flipping twice squares the scalar to `1`, and the form is therefore
either symmetric or the negative of its flip.
Away from characteristic two the second alternative is exactly alternation, which gives the
orthogonal/symplectic dichotomy: an irreducible representation carries at most a line of invariant
forms, and any nonzero one on it is either symmetric or alternating (in characteristic two it is
symmetric).  For an irreducible representation of a finite group over an algebraically closed
field in which `|G|` is invertible, the values `+1` and `-1` of the Frobenius-Schur indicator
`TauCeti.Representation.frobeniusSchurIndicator` are characterized by these invariant symmetric
and alternating forms (for `-1`, also when `2 ≠ 0`); this file supplies the forms, not their
character-theoretic count.

Apart from averaging over `G` and the counts that rest on it, which need `|G|` to be invertible,
nothing here needs a finite group, and few results need finite dimensions: invariance, and the
symmetric and alternating invariant forms with it, are defined for a representation of a monoid on
a module over a commutative semiring.  Finite dimensions are asked for by the results on an
irreducible representation over an algebraically closed field (an absolutely irreducible
representation is finite-dimensional by definition), by
`TauCeti.Representation.IsInvariantForm.equivDual`, and by the two
`finrank_symmetricInvariantForms_add_finrank_alternatingInvariantForms` counts.  The `g⁻¹` in
`TauCeti.Representation.IsInvariantForm.apply_left`, and with it the comparison with the dual
representation, makes `G` a group, as does averaging over `G`
(`Representation.exists_mem_invariantForms_sub_flip_eq`), which reindexes the sum by `g ↦ g * h`.

## Main definitions

* `TauCeti.Representation.IsInvariantForm`: `B (ρ g x) (ρ g y) = B x y` for all `g`, `x`, `y`.
* `TauCeti.Representation.invariantForms`: the invariant forms, as a submodule of `BilinForm k V`.
* `TauCeti.Representation.symmetricInvariantForms` and
  `TauCeti.Representation.alternatingInvariantForms`: the invariant forms that are symmetric,
  respectively alternating.
* `TauCeti.Representation.invariantFormsEquivIntertwiningMapDual`: the invariant forms of `ρ` as
  the intertwiners from `ρ` to its dual.
* `TauCeti.Representation.IsInvariantForm.equivDualOfIsPerfPair`: a perfect invariant pairing
  identifies `ρ` with its dual over a commutative semiring.
* `TauCeti.Representation.IsInvariantForm.equivDual`: in finite dimensions over a field,
  nondegeneracy suffices for this identification.
* `TauCeti.Representation.IsInvariantForm.toDual_symm_dual_apply`: the inverse `V* → V` of a
  nondegenerate invariant form intertwines `ρ.dual` with `ρ`.
* `TauCeti.Representation.IsInvariantForm.kerSubrepresentation`: the left radical of an invariant
  form, as a subrepresentation, and `TauCeti.Representation.IsInvariantForm.kerRepresentation`, the
  restriction of `ρ` to it.

## Main results

* `TauCeti.Representation.IsInvariantForm.comp` and
  `TauCeti.Representation.IsInvariantForm.restrict`: invariance survives restriction along a monoid
  homomorphism and to a subrepresentation.
* `TauCeti.Representation.IsInvariantForm.comp_equiv_symm`: invariant forms transport along an
  equivalence of `ρ` with the restriction of a representation along a surjective homomorphism.
* `TauCeti.Representation.IsInvariantForm.invariantForms_eq_span_of_forall_exists_eq_smul`: an
  invariant form of which every invariant form is a multiple spans the invariant forms.
* `TauCeti.Representation.isInvariantForm_iff_isIntertwiningMap`: a form is invariant exactly when
  it intertwines `ρ` with `ρ.dual`.
* `Representation.forall_apply_apply_eq_iff_of_closure_eq_top`: invariance of any function `Q` of
  two vectors, `Q (ρ g x) (ρ g y) = Q x y`, may be tested on a generating set of the group, and
  `TauCeti.Representation.isInvariantForm_iff_of_closure_eq_top` is the case of a bilinear form.
* `TauCeti.Representation.IsInvariantForm.dual_apply`: the dual representation acts on a covector
  `B v` through `ρ`.
* `TauCeti.Representation.IsInvariantForm.nondegenerate_iff_kerSubrepresentation_eq_bot`:
  a reflexive invariant form is nondegenerate exactly when its radical is zero.
* `TauCeti.Representation.IsInvariantForm.stabilizer_dual_apply_eq_stabilizer`: for an injective
  invariant form, the stabilizer of the covector `B v` is the stabilizer of `v`.
* `TauCeti.Representation.IsInvariantForm.apply_dual_of_apply_eq`: a right inverse `V* → V` of an
  injective invariant form intertwines `ρ.dual` with `ρ`.
* `TauCeti.Representation.invariantForms_eq_invariants_linHom_dual`: the invariant forms are the
  invariants of `linHom ρ ρ.dual`.
* `TauCeti.Representation.symmetricInvariantForms_inf_alternatingInvariantForms`: away from
  characteristic two the symmetric and the alternating invariant forms meet only in `0`.
* `Representation.sub_flip_mem_alternatingInvariantForms`: for an invariant form `B`, the form
  `B - B.flip` is an invariant alternating form.
* `Representation.symmetricInvariantForms_sup_alternatingInvariantForms`: when `2` is invertible,
  every invariant form is the sum of a symmetric and an alternating one.
* `Representation.finrank_symmetricInvariantForms_add_finrank_alternatingInvariantForms`: so
  away from characteristic two, in finite dimensions, the two counts add to the number of invariant
  forms.
* `Representation.exists_mem_invariantForms_sub_flip_eq`: when `|G|` is invertible, an invariant
  form of the shape `B₀ - B₀.flip` is `B - B.flip` for an invariant form `B`, by averaging.
* When `|G|` is invertible in the field `k`, the two counts add to the number of invariant forms in
  finite dimensions, in every characteristic, by
`Representation.finrank_symmetricInvariantForms_add_finrank_alternatingInvariantForms_of_invertible`
  (the map `B ↦ B - B.flip` carries the invariant forms onto the invariant alternating forms, with
  the invariant symmetric forms as kernel).
* `Representation.map_lcurry_eq_invariantForms`: currying maps the invariant functionals on the
  tensor square `V ⊗ V` onto the invariant forms, over any commutative ring.
* `Representation.finrank_invariantForms_eq_finrank_invariants_tprod_self`: over a field in which
  `|G|` is invertible, the invariant forms and the invariants of `V ⊗ V` have the same `finrank`.
* `TauCeti.Representation.IsInvariantForm.nondegenerate` and
  `TauCeti.Representation.IsInvariantForm.nondegenerate_iff_ne_zero`: an invariant form on an
  irreducible representation is nondegenerate exactly when it is nonzero.
* `TauCeti.Representation.IsInvariantForm.exists_eq_smul_of_isAbsolutelyIrreducible`: over any
  field, an invariant form on an absolutely irreducible representation is a scalar multiple of any
  nonzero one.
* `TauCeti.Representation.IsInvariantForm.exists_forall_apply_intertwiningMap_eq_mul`: if an
  absolutely irreducible representation has a nonzero invariant form `B`, then the pullback of an
  invariant form along a map of representations out of it is a scalar multiple of `B`; the scalar
  may be zero.
* `TauCeti.Representation.IsInvariantForm.exists_ne_zero_forall_apply_equiv_eq_mul`: for an
  equivalence and a nonzero invariant form on the target the scalar is not zero, so the
  equivalence is a similitude of the two forms.
* `TauCeti.Representation.IsInvariantForm.exists_eq_smul`: over an algebraically closed field and
  in finite dimensions, an invariant form on an irreducible representation is a scalar multiple of
  any nonzero one.
* `TauCeti.Representation.IsInvariantForm.invariantForms_eq_span`: over an algebraically closed
  field and in finite dimensions, a nonzero invariant form on an irreducible representation spans
  all of them.
* `TauCeti.Representation.IsInvariantForm.flip_eq_or_flip_eq_neg`: in every characteristic, the
  flip of such a form is the form itself or its negative.
* `TauCeti.Representation.IsInvariantForm.isSymm_or_isAlt`: in every characteristic, such a form is
  symmetric or alternating.
* `TauCeti.Representation.exists_isSymm_or_exists_isAlt_or_invariantForms_eq_bot`: the case split
  that dichotomy gives, that an irreducible representation carries a nonzero invariant symmetric
  form, or a nonzero invariant alternating one, or no nonzero invariant form at all.

## Implementation notes

`TauCeti.Representation.IsInvariantForm` is the statement that every `ρ g` is an isometry of the
form, `TauCeti.BilinForm.IsIsometry B (ρ g)`, so that the invariant forms of a representation and
the isometry group of a form are the same notion read two ways.  Its body is not exposed:
`TauCeti.Representation.isInvariantForm_iff_isIsometry` and
`TauCeti.Representation.isInvariantForm_iff` introduce its isometry and pointwise forms, while
`TauCeti.Representation.IsInvariantForm.isIsometry` and
`TauCeti.Representation.IsInvariantForm.apply` eliminate them, so nothing outside this file has to
unfold the definition.  The pointwise `iff` is deliberately not a `simp` lemma: unfolding
invariance into its quantified equation would take
`TauCeti.Representation.isInvariantForm_zero` and
`TauCeti.Representation.mem_invariantForms` out of simp-normal form, which the `simpNF` linter
rejects.  What the file adds around that pair is the two rewritings that are *not*
immediate -- moving a single `ρ g` across the form at the cost of an inverse
(`TauCeti.Representation.IsInvariantForm.apply_left`), and the identification with intertwiners
into the dual.  That identification is recorded twice: once unbundled as
`TauCeti.Representation.isInvariantForm_iff_isIntertwiningMap`, which is the shape the proofs
below use, and once as the linear equivalence
`TauCeti.Representation.invariantFormsEquivIntertwiningMapDual`, which is the shape a dimension
count of the invariant forms needs.  The equivalence is not built by hand: the invariant forms are
literally the invariants of `linHom ρ ρ.dual`
(`TauCeti.Representation.invariantForms_eq_invariants_linHom_dual`), so it is Mathlib's
`Representation.invariantsEquivIntertwiningMap` transported along that equality.  Mathlib's
`Representation.invariants` asks for a commutative ring and an additive group, which is why the two
declarations sit in a narrower section than the rest of the file; the additive group on the space
of maps `V → V*` is supplied explicitly, because a representation records only the additive monoid
and the elaborator does not solve for a group structure inducing a given one.  The equivalence is
not exposed,
so a downstream module uses it opaquely -- a dimension count goes through `LinearEquiv.finrank_eq`
and never looks at a value.  When a value is needed, the two `simp` lemmas
`TauCeti.Representation.invariantFormsEquivIntertwiningMapDual_apply_toLinearMap` and
`TauCeti.Representation.invariantFormsEquivIntertwiningMapDual_symm_apply_coe` are what identify
it: they say the equivalence moves a form and an intertwiner to each other unchanged.

That identification is also what controls the left radical: the form is an intertwiner out of an
irreducible representation, so `TauCeti.Representation.IsInvariantForm.ker_eq_bot` is Mathlib's
`Representation.IsIrreducible.injective_or_eq_zero` rather than a hand-built subrepresentation
argument.  Uniqueness up to a scalar is proved once, for an absolutely irreducible representation
in Burnside's formulation (`Representation.IsAbsolutelyIrreducible`: the operators `ρ g` span all
endomorphisms), where `Representation.exists_smul_eq_of_commute_of_span_range_eq_top` makes the
endomorphism comparing two invariant forms a scalar.  The algebraically closed case follows from
it, because an irreducible representation of finite dimension over an algebraically closed field
is absolutely irreducible (`Representation.IsIrreducible.isAbsolutelyIrreducible`).

## References

* J.-P. Serre, *Linear Representations of Finite Groups*, GTM 42 (1977), §13.2.
* I. M. Isaacs, *Character Theory of Finite Groups* (1976), Chapter 4.
-/

public section

namespace Representation

/-- **Invariance may be tested on a generating set**: if `s` generates the group `G`, a function
`Q` of two vectors satisfies `Q (ρ g x) (ρ g y) = Q x y` for every `g : G` exactly when it does for
every `g ∈ s`. No structure on `Q` is used: it may be a bilinear or a sesquilinear form, and no
positivity or nondegeneracy enters. -/
theorem forall_apply_apply_eq_iff_of_closure_eq_top {k G V : Type*} {α : Sort*} [Semiring k]
    [Group G] [AddCommMonoid V] [Module k V] (ρ : Representation k G V) {s : Set G}
    (hs : Subgroup.closure s = ⊤) (Q : V → V → α) :
    (∀ (g : G) (x y : V), Q (ρ g x) (ρ g y) = Q x y) ↔
      ∀ g ∈ s, ∀ x y, Q (ρ g x) (ρ g y) = Q x y := by
  -- Under this action `g • x` is `ρ g x` by definition, and `G` acts diagonally on `V × V`.
  let : MulAction G V := MulAction.compHom V ρ
  refine ⟨fun h g _ ↦ h g, fun h g x y ↦ ?_⟩
  exact TauCeti.apply_eq_of_mem_closure (f := fun p : V × V ↦ Q p.1 p.2)
    (fun g hg p ↦ h g hg p.1 p.2) (hs.ge (Subgroup.mem_top g)) (x, y)

end Representation

namespace TauCeti

open LinearMap (BilinForm)

namespace Representation

/-! ### The invariant forms of a representation -/

section Monoid

variable {k G V : Type*} [CommSemiring k] [Monoid G] [AddCommMonoid V] [Module k V]

/-- A bilinear form `B` is **invariant** for a representation `ρ` when every `ρ g` preserves it:
`B (ρ g x) (ρ g y) = B x y`; that is, when every `ρ g` is an isometry of `B`. -/
def IsInvariantForm (ρ : Representation k G V) (B : BilinForm k V) : Prop :=
  ∀ g : G, BilinForm.IsIsometry B (ρ g)

variable {ρ : Representation k G V} {B C : BilinForm k V}

/-- A form is invariant for `ρ` exactly when every `ρ g` is an isometry of the form. -/
theorem isInvariantForm_iff_isIsometry :
    IsInvariantForm ρ B ↔ ∀ g : G, BilinForm.IsIsometry B (ρ g) := Iff.rfl

/-- Every element of a representation is an isometry of an invariant form. -/
theorem IsInvariantForm.isIsometry (hB : IsInvariantForm ρ B) (g : G) :
    BilinForm.IsIsometry B (ρ g) :=
  isInvariantForm_iff_isIsometry.mp hB g

/-- A form is invariant for `ρ` exactly when it satisfies the pointwise equation
`B (ρ g x) (ρ g y) = B x y`. -/
theorem isInvariantForm_iff :
    IsInvariantForm ρ B ↔ ∀ (g : G) (x y : V), B (ρ g x) (ρ g y) = B x y :=
  ⟨fun h g => BilinForm.isIsometry_iff.mp (h g),
    fun h g => BilinForm.isIsometry_iff.mpr (h g)⟩

/-- An invariant form takes the same value on `ρ g x` and `ρ g y` as it does on `x` and `y`. -/
@[grind =]
theorem IsInvariantForm.apply (hB : IsInvariantForm ρ B) (g : G) (x y : V) :
    B (ρ g x) (ρ g y) = B x y := (hB g).apply x y

/-- The invariant bilinear forms of `ρ`, as a submodule of all bilinear forms on `V`. -/
def invariantForms (ρ : Representation k G V) : Submodule k (BilinForm k V) where
  carrier := {B | IsInvariantForm ρ B}
  add_mem' hB hC g := BilinForm.isIsometry_iff.mpr fun x y => by
    simp only [LinearMap.add_apply, hB.apply g x y, hC.apply g x y]
  zero_mem' _ := BilinForm.isIsometry_iff.mpr fun _ _ => rfl
  smul_mem' c _ hB g := BilinForm.isIsometry_iff.mpr fun x y => by
    simp only [LinearMap.smul_apply, hB.apply g x y]

/-- Membership in `TauCeti.Representation.invariantForms` is invariance. -/
@[simp]
theorem mem_invariantForms : B ∈ invariantForms ρ ↔ IsInvariantForm ρ B := Iff.rfl

/-- The zero form is invariant. -/
@[simp]
theorem isInvariantForm_zero : IsInvariantForm ρ (0 : BilinForm k V) :=
  fun _ => BilinForm.isIsometry_iff.mpr fun _ _ => rfl

/-- A sum of invariant forms is invariant. -/
theorem IsInvariantForm.add (hB : IsInvariantForm ρ B) (hC : IsInvariantForm ρ C) :
    IsInvariantForm ρ (B + C) :=
  (invariantForms ρ).add_mem hB hC

/-- A scalar multiple of an invariant form is invariant. -/
theorem IsInvariantForm.smul (c : k) (hB : IsInvariantForm ρ B) : IsInvariantForm ρ (c • B) :=
  (invariantForms ρ).smul_mem c hB

/-- Exchanging the two arguments of an invariant form leaves it invariant. -/
theorem IsInvariantForm.flip (hB : IsInvariantForm ρ B) : IsInvariantForm ρ B.flip :=
  fun g => BilinForm.isIsometry_iff.mpr fun x y => hB.apply g y x

/-- Restricting a representation along a monoid homomorphism keeps its invariant forms
invariant. -/
theorem IsInvariantForm.comp {H : Type*} [Monoid H] (hB : IsInvariantForm ρ B) (f : H →* G) :
    IsInvariantForm (ρ.comp f) B :=
  fun h => hB (f h)

/-- The restriction of an invariant form to a subrepresentation is invariant for the action on
that subrepresentation. -/
theorem IsInvariantForm.restrict (hB : IsInvariantForm ρ B) (S : Subrepresentation ρ) :
    IsInvariantForm S.toRepresentation (B.restrict S.toSubmodule) :=
  fun g => BilinForm.isIsometry_iff.mpr fun x y => hB.apply g x y

/-- Every bilinear form is invariant for the trivial representation, which acts by the identity. -/
@[simp]
theorem isInvariantForm_trivial (B : BilinForm k V) :
    IsInvariantForm (Representation.trivial k G V) B :=
  fun _ => BilinForm.isIsometry_iff.mpr fun _ _ => rfl

/-- **Invariant forms transport along an equivalence of representations.** If `E` identifies `ρ`
with the restriction of `σ` along a surjective monoid homomorphism `f`, then the transported form
`(x, y) ↦ B (E⁻¹ x) (E⁻¹ y)` of a `ρ`-invariant form `B` is `σ`-invariant. -/
theorem IsInvariantForm.comp_equiv_symm {H W : Type*} [Monoid H] [AddCommMonoid W] [Module k W]
    {σ : Representation k H W} {f : G →* H} (hB : IsInvariantForm ρ B) (E : ρ.Equiv (σ.comp f))
    (hf : Function.Surjective f) :
    IsInvariantForm σ (B.comp E.toLinearEquiv.symm.toLinearMap E.toLinearEquiv.symm.toLinearMap) :=
  isInvariantForm_iff.mpr fun h x y => by
    obtain ⟨g, rfl⟩ := hf h
    obtain ⟨s, rfl⟩ := E.toLinearEquiv.surjective x
    obtain ⟨t, rfl⟩ := E.toLinearEquiv.surjective y
    have hE (v : V) : σ (f g) (E.toLinearEquiv v) = E.toLinearEquiv (ρ g v) := by
      rw [Representation.Equiv.toLinearEquiv_apply, Representation.Equiv.toLinearEquiv_apply]
      exact (Representation.IntertwiningMap.isIntertwining _ _ E.toIntertwiningMap g v).symm
    simp only [BilinForm.comp_apply, LinearEquiv.coe_toLinearMap, hE, LinearEquiv.symm_apply_apply]
    exact hB.apply g s t

/-- **An invariant form that every invariant form is a multiple of spans them all**: if each
invariant form of `ρ` is a scalar multiple of the invariant form `B`, then the invariant forms are
the span of `B`. -/
theorem IsInvariantForm.invariantForms_eq_span_of_forall_exists_eq_smul
    (hB : IsInvariantForm ρ B) (h : ∀ C, IsInvariantForm ρ C → ∃ c : k, C = c • B) :
    invariantForms ρ = Submodule.span k {B} := by
  refine le_antisymm (fun C hC => ?_) (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hB))
  obtain ⟨c, rfl⟩ := h C hC
  exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self B)

end Monoid

/-! ### The symmetric and the alternating invariant forms -/

section SymmetricAlternating

variable {k G V : Type*} [CommSemiring k] [Monoid G] [AddCommMonoid V] [Module k V]
variable {ρ : Representation k G V} {B : BilinForm k V}

/-- The **invariant symmetric** bilinear forms of `ρ`, as a submodule of all bilinear forms. -/
def symmetricInvariantForms (ρ : Representation k G V) : Submodule k (BilinForm k V) where
  carrier := {B | IsInvariantForm ρ B ∧ B.IsSymm}
  zero_mem' := ⟨isInvariantForm_zero, LinearMap.BilinForm.isSymm_zero⟩
  add_mem' hB hC := ⟨hB.1.add hC.1, hB.2.add hC.2⟩
  smul_mem' c _ hB := ⟨hB.1.smul c, hB.2.smul c⟩

/-- The **invariant alternating** bilinear forms of `ρ`, as a submodule of all bilinear forms. -/
def alternatingInvariantForms (ρ : Representation k G V) : Submodule k (BilinForm k V) where
  carrier := {B | IsInvariantForm ρ B ∧ B.IsAlt}
  zero_mem' := ⟨isInvariantForm_zero, LinearMap.BilinForm.isAlt_zero⟩
  add_mem' hB hC := ⟨hB.1.add hC.1, hB.2.add hC.2⟩
  smul_mem' c _ hB := ⟨hB.1.smul c, hB.2.smul c⟩

/-- Membership in `TauCeti.Representation.symmetricInvariantForms` is invariance together with
symmetry. -/
@[simp]
theorem mem_symmetricInvariantForms :
    B ∈ symmetricInvariantForms ρ ↔ IsInvariantForm ρ B ∧ B.IsSymm := Iff.rfl

/-- Membership in `TauCeti.Representation.alternatingInvariantForms` is invariance together with
alternation. -/
@[simp]
theorem mem_alternatingInvariantForms :
    B ∈ alternatingInvariantForms ρ ↔ IsInvariantForm ρ B ∧ B.IsAlt := Iff.rfl

/-- An invariant symmetric form is in particular invariant. -/
theorem symmetricInvariantForms_le (ρ : Representation k G V) :
    symmetricInvariantForms ρ ≤ invariantForms ρ :=
  fun _ hB => mem_invariantForms.mpr hB.1

/-- An invariant alternating form is in particular invariant. -/
theorem alternatingInvariantForms_le (ρ : Representation k G V) :
    alternatingInvariantForms ρ ≤ invariantForms ρ :=
  fun _ hB => mem_invariantForms.mpr hB.1

end SymmetricAlternating

section SymmetricAlternatingRing

variable {k G V : Type*} [CommRing k] [Monoid G] [AddCommGroup V] [Module k V]

/-- Away from characteristic two, a form cannot be both symmetric and alternating, so the two
invariant subspaces meet only in `0`.  All that is asked of `k` is that `2` be regular, which over
a field is `IsRegular.of_ne_zero`. -/
theorem symmetricInvariantForms_inf_alternatingInvariantForms (h2 : IsLeftRegular (2 : k))
    (ρ : Representation k G V) :
    symmetricInvariantForms ρ ⊓ alternatingInvariantForms ρ = ⊥ :=
  le_antisymm (fun _ hB => Submodule.mem_bot k |>.mpr
    (BilinForm.eq_zero_of_isSymm_of_isAlt h2 hB.1.2 hB.2.2)) bot_le

end SymmetricAlternatingRing

/-! ### Invariance as intertwining with the dual representation -/

section Group

variable {k G V : Type*} [CommSemiring k] [Group G] [AddCommMonoid V] [Module k V]
variable {ρ : Representation k G V} {B : BilinForm k V}

/-- Moving a single `ρ g` across an invariant form replaces it by its inverse on the other side.
This is the shape invariance is used in whenever only one of the two arguments carries the action,
as in the radical of the form or in a comparison with the dual representation. -/
theorem IsInvariantForm.apply_left (hB : IsInvariantForm ρ B) (g : G) (x y : V) :
    B (ρ g x) y = B x (ρ g⁻¹ y) := by
  conv_lhs => rw [← Representation.self_inv_apply ρ g y]
  exact hB.apply g x (ρ g⁻¹ y)

/-- **A bilinear form is invariant exactly when it intertwines `ρ` with its dual.** Read as a
linear map `V → V*`, an invariant form is a map of representations from `ρ` to `ρ.dual`, and
conversely.  This is what makes the invariant forms a `Hom` space rather than just a submodule,
and it is how Schur's lemma reaches them. -/
theorem isInvariantForm_iff_isIntertwiningMap (ρ : Representation k G V) (B : BilinForm k V) :
    IsInvariantForm ρ B ↔ Representation.IsIntertwiningMap ρ ρ.dual B := by
  constructor
  · refine fun hB => ⟨fun g v => ?_⟩
    ext w
    simpa [Module.Dual.transpose_apply] using hB.apply_left g v w
  · intro hB g
    refine BilinForm.isIsometry_iff.mpr fun x y => ?_
    have h := DFunLike.congr_fun (hB.isIntertwining g x) (ρ g y)
    simpa [Module.Dual.transpose_apply] using h

/-- **Invariance of a bilinear form may be tested on a generating set**: if `s` generates `G`, the
form `B` is invariant exactly when every `ρ g` with `g ∈ s` preserves it. -/
theorem isInvariantForm_iff_of_closure_eq_top {s : Set G} (hs : Subgroup.closure s = ⊤) :
    IsInvariantForm ρ B ↔ ∀ g ∈ s, ∀ x y, B (ρ g x) (ρ g y) = B x y :=
  isInvariantForm_iff.trans
    (_root_.Representation.forall_apply_apply_eq_iff_of_closure_eq_top ρ hs fun x y ↦ B x y)

/-- **The dual action on covectors given by an invariant form.** For an invariant form `B`, the
dual representation acts on the covector `B v` through `ρ`: `ρ.dual g (B v) = B (ρ g v)`. This is
`TauCeti.Representation.isInvariantForm_iff_isIntertwiningMap` evaluated at `v`. -/
theorem IsInvariantForm.dual_apply (hB : IsInvariantForm ρ B) (g : G) (v : V) :
    ρ.dual g (B v) = B (ρ g v) :=
  (((isInvariantForm_iff_isIntertwiningMap ρ B).mp hB).isIntertwining g v).symm

/-- **An invariant perfect pairing identifies a representation with its contragredient.**
`TauCeti.Representation.IsInvariantForm.dual_apply` makes `v ↦ B v` an intertwiner, and
`LinearMap.IsPerfPair.bijective_left` supplies the bijection for
`Representation.IntertwiningMap.ofBijective`. -/
noncomputable def IsInvariantForm.equivDualOfIsPerfPair (hB : IsInvariantForm ρ B) [B.IsPerfPair] :
    ρ.Equiv ρ.dual :=
  (B.intertwiningMap_of_isIntertwiningMap ρ ρ.dual fun g v ↦ (hB.dual_apply g v).symm).ofBijective
    (LinearMap.IsPerfPair.bijective_left B)

/-- The equivalence given by a perfect invariant form evaluates to the form itself. -/
@[simp]
theorem IsInvariantForm.equivDualOfIsPerfPair_apply (hB : IsInvariantForm ρ B) [B.IsPerfPair]
    (v w : V) : hB.equivDualOfIsPerfPair v w = B v w := by
  rw [equivDualOfIsPerfPair, _root_.Representation.IntertwiningMap.coe_ofBijective,
    LinearMap.toIntertwiningMap]

/-- The left radical `ker B = {x | B x = 0}` of an invariant form is invariant. -/
theorem IsInvariantForm.apply_mem_ker (hB : IsInvariantForm ρ B) (g : G) {x : V}
    (hx : x ∈ LinearMap.ker B) : ρ g x ∈ LinearMap.ker B := by
  rw [LinearMap.mem_ker] at hx ⊢
  ext y
  rw [hB.apply_left, hx, LinearMap.zero_apply, LinearMap.zero_apply]

/-- **The left radical of an invariant form**, `{x | B x = 0}`, as a subrepresentation: the kernel
of `B`, read as an intertwiner from `ρ` to `ρ.dual`. -/
def IsInvariantForm.kerSubrepresentation (hB : IsInvariantForm ρ B) : Subrepresentation ρ :=
  (B.intertwiningMap_of_isIntertwiningMap ρ ρ.dual
    ((isInvariantForm_iff_isIntertwiningMap ρ B).mp hB).isIntertwining).ker

/-- The left radical of an invariant form `B` carries the submodule `ker B`. -/
@[simp]
theorem IsInvariantForm.toSubmodule_kerSubrepresentation (hB : IsInvariantForm ρ B) :
    hB.kerSubrepresentation.toSubmodule = LinearMap.ker B :=
  (rfl)

/-- A vector `x` lies in the left radical of an invariant form `B` exactly when `B x = 0`. -/
@[simp]
theorem IsInvariantForm.mem_kerSubrepresentation (hB : IsInvariantForm ρ B) {x : V} :
    x ∈ hB.kerSubrepresentation ↔ B x = 0 :=
  LinearMap.mem_ker

/-- The left radical of an invariant form is everything exactly when the form is zero. -/
@[simp]
theorem IsInvariantForm.kerSubrepresentation_eq_top_iff (hB : IsInvariantForm ρ B) :
    hB.kerSubrepresentation = ⊤ ↔ B = 0 := by
  rw [← Subrepresentation.toSubmodule_inj, Subrepresentation.toSubmodule_top,
    toSubmodule_kerSubrepresentation, LinearMap.ker_eq_top]

/-- A reflexive invariant form is nondegenerate exactly when its radical is zero.
Reflexivity makes a vector orthogonal on the right also orthogonal on the left. -/
theorem IsInvariantForm.nondegenerate_iff_kerSubrepresentation_eq_bot
    (hB : IsInvariantForm ρ B) (hr : B.IsRefl) :
    B.Nondegenerate ↔ hB.kerSubrepresentation = ⊥ := by
  rw [← Subrepresentation.toSubmodule_inj, hB.toSubmodule_kerSubrepresentation,
    Subrepresentation.toSubmodule_bot, ← LinearMap.separatingLeft_iff_ker_eq_bot]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun y hy ↦ h y fun x ↦ hr.eq_zero (hy x)⟩⟩

/-- The restriction of `ρ` to the left radical `ker B = {x | B x = 0}` of an invariant form. -/
def IsInvariantForm.kerRepresentation (hB : IsInvariantForm ρ B) :
    Representation k G (LinearMap.ker B) :=
  -- The carrier of `hB.kerSubrepresentation` is `LinearMap.ker B` by definition, as
  -- `IsInvariantForm.toSubmodule_kerSubrepresentation` records.
  hB.kerSubrepresentation.toRepresentation

@[simp]
theorem IsInvariantForm.coe_kerRepresentation_apply (hB : IsInvariantForm ρ B) (g : G)
    (x : LinearMap.ker B) : (hB.kerRepresentation g x : V) = ρ g x :=
  (Subrepresentation.toRepresentation_apply_coe.1 rfl).symm

/-- **Stabilizers of covectors given by an invariant form.** An injective invariant form `B`
identifies `V` with a subrepresentation of the dual, so `g` fixes the covector `B v` under the
dual representation exactly when it fixes `v`. This is
`Representation.IntertwiningMap.stabilizer_apply_of_injective` for the intertwiner `B`. -/
theorem IsInvariantForm.stabilizer_dual_apply_eq_stabilizer (hB : IsInvariantForm ρ B)
    (hB' : Function.Injective B) (v : V) :
    _root_.Representation.stabilizer ρ.dual (B v) = _root_.Representation.stabilizer ρ v :=
  _root_.Representation.IntertwiningMap.stabilizer_apply_of_injective
    (LinearMap.intertwiningMap_of_isIntertwiningMap ρ ρ.dual B
      ((isInvariantForm_iff_isIntertwiningMap ρ B).mp hB).isIntertwining) hB' v

/-- **A right inverse of an injective invariant form intertwines `ρ.dual` with `ρ`.** If `B` is
an injective invariant form and `K : V* → V` satisfies `B (K ν) = ν`, then
`K (ρ.dual g ν) = ρ g (K ν)`. Unlike
`TauCeti.Representation.IsInvariantForm.toDual_symm_dual_apply`, this needs neither finite
dimension nor a field, and `K` is any right inverse of `B`. -/
theorem IsInvariantForm.apply_dual_of_apply_eq (hB : IsInvariantForm ρ B)
    (hB' : Function.Injective B) {K : Module.Dual k V →ₗ[k] V} (hKB : ∀ ν, B (K ν) = ν) (g : G)
    (ν : Module.Dual k V) : K (ρ.dual g ν) = ρ g (K ν) :=
  hB' (by rw [hKB, ← hB.dual_apply, hKB])

end Group

section GroupRing

variable {k G V : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]

/-- **The invariant forms of `ρ` are the invariants of `linHom ρ ρ.dual`.**  Invariance of a form
is intertwining of the map `V → V*` it is, which is Mathlib's membership criterion for the
invariants of a `Hom` representation. -/
theorem invariantForms_eq_invariants_linHom_dual (ρ : Representation k G V) :
    invariantForms ρ =
      @Representation.invariants k G (V →ₗ[k] Module.Dual k V) _ _ LinearMap.addCommGroup _
        (Representation.linHom ρ ρ.dual) := by
  ext B
  rw [mem_invariantForms, isInvariantForm_iff_isIntertwiningMap,
    ← Representation.mem_linHom_invariants_iff_isIntertwining]
  exact Iff.rfl

/-- **The invariant forms of `ρ` are the intertwiners from `ρ` to its dual.**  This is the bundled
form of `TauCeti.Representation.isInvariantForm_iff_isIntertwiningMap`, and it is what puts the
invariant forms in reach of machinery that counts intertwiners: it is Mathlib's
`Representation.invariantsEquivIntertwiningMap`, transported along
`TauCeti.Representation.invariantForms_eq_invariants_linHom_dual`. -/
noncomputable def invariantFormsEquivIntertwiningMapDual (ρ : Representation k G V) :
    invariantForms ρ ≃ₗ[k] Representation.IntertwiningMap ρ ρ.dual :=
  (LinearEquiv.ofEq _ _ (invariantForms_eq_invariants_linHom_dual ρ)).trans
    (Representation.invariantsEquivIntertwiningMap ρ ρ.dual)

/-- The intertwiner attached to an invariant form is that form, read as a map `V → V*`. -/
@[simp]
theorem invariantFormsEquivIntertwiningMapDual_apply_toLinearMap (ρ : Representation k G V)
    (B : invariantForms ρ) :
    (invariantFormsEquivIntertwiningMapDual ρ B).toLinearMap = (B : BilinForm k V) := (rfl)

/-- The invariant form attached to an intertwiner `ρ → ρ.dual` is that intertwiner, read as a
bilinear form. -/
@[simp]
theorem invariantFormsEquivIntertwiningMapDual_symm_apply_coe (ρ : Representation k G V)
    (f : Representation.IntertwiningMap ρ ρ.dual) :
    (((invariantFormsEquivIntertwiningMapDual ρ).symm f : invariantForms ρ) : BilinForm k V) =
      f.toLinearMap := (rfl)

end GroupRing

/-! ### Self-duality from a nondegenerate invariant form -/

section Nondegenerate

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
variable {ρ : Representation k G V} {B : BilinForm k V}

/-- **A nondegenerate invariant form makes a representation self-dual.** In finite dimensions
over a field, `LinearMap.IsPerfPair.of_injective` makes the form a perfect pairing. Its
invariance makes `v ↦ B v` intertwine `ρ` with the contragredient action `φ ↦ φ ∘ ρ g⁻¹`. -/
noncomputable def IsInvariantForm.equivDual (hB : IsInvariantForm ρ B) (hB' : B.Nondegenerate) :
    ρ.Equiv ρ.dual :=
  have : B.IsPerfPair := .of_injective hB'.1.injective hB'.2.flip_injective
  hB.equivDualOfIsPerfPair

/-- The self-duality attached to a nondegenerate invariant form sends `v` to `B v`. -/
@[simp]
theorem IsInvariantForm.equivDual_apply (hB : IsInvariantForm ρ B) (hB' : B.Nondegenerate)
    (v w : V) : hB.equivDual hB' v w = B v w := by
  rw [equivDual, equivDualOfIsPerfPair_apply]

/-- **The inverse of a nondegenerate invariant form intertwines `ρ.dual` with `ρ`.** The inverse
`B⁻¹ : V* → V` of `v ↦ B v` satisfies `B⁻¹ (ρ.dual g ν) = ρ g (B⁻¹ ν)`. -/
theorem IsInvariantForm.toDual_symm_dual_apply (hB : IsInvariantForm ρ B)
    (hB' : B.Nondegenerate) (g : G) (ν : Module.Dual k V) :
    (B.toDual hB').symm (ρ.dual g ν) = ρ g ((B.toDual hB').symm ν) :=
  hB.apply_dual_of_apply_eq (K := (B.toDual hB').symm.toLinearMap) hB'.1.injective
    (fun f ↦ LinearMap.ext (LinearMap.BilinForm.apply_toDual_symm_apply (hB := hB') f)) g ν

end Nondegenerate

/-! ### Invariant forms on an irreducible representation -/

section Irreducible

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
variable {ρ : Representation k G V} {B C : BilinForm k V}

/-- **A nonzero invariant form on an irreducible representation has trivial left radical.** -/
theorem IsInvariantForm.ker_eq_bot [ρ.IsIrreducible] (hB : IsInvariantForm ρ B) (hB0 : B ≠ 0) :
    LinearMap.ker B = ⊥ := by
  -- Read as a map `V → V*`, `B` intertwines `ρ` with `ρ.dual`; an intertwiner out of an
  -- irreducible representation is injective or zero, and `B` is not zero.
  set f : Representation.IntertwiningMap ρ ρ.dual :=
    B.intertwiningMap_of_isIntertwiningMap ρ ρ.dual
      ((isInvariantForm_iff_isIntertwiningMap ρ B).mp hB).isIntertwining
  have hf0 : f ≠ 0 := fun h => hB0 (congrArg Representation.IntertwiningMap.toLinearMap h)
  exact LinearMap.ker_eq_bot.mpr
    ((Representation.IsIrreducible.injective_or_eq_zero f).resolve_right hf0)

/-- **A nonzero invariant form on an irreducible representation is nondegenerate.** -/
theorem IsInvariantForm.nondegenerate [ρ.IsIrreducible] (hB : IsInvariantForm ρ B) (hB0 : B ≠ 0) :
    B.Nondegenerate := by
  -- Both radicals are handled by `ker_eq_bot`, the right one via the flipped form.
  refine ⟨LinearMap.separatingLeft_iff_ker_eq_bot.mpr (hB.ker_eq_bot hB0),
    LinearMap.flip_separatingLeft.mp (LinearMap.separatingLeft_iff_ker_eq_bot.mpr ?_)⟩
  exact hB.flip.ker_eq_bot fun h => hB0 (LinearMap.BilinForm.flipHom.map_eq_zero_iff.mp h)

/-- **On an irreducible representation, an invariant form is nondegenerate exactly when it is
nonzero.** The interesting direction is `TauCeti.Representation.IsInvariantForm.nondegenerate`; the
other is Mathlib's `LinearMap.BilinForm.Nondegenerate.ne_zero`, once the space an irreducible
representation acts on is known to be nonzero. -/
theorem IsInvariantForm.nondegenerate_iff_ne_zero [ρ.IsIrreducible] (hB : IsInvariantForm ρ B) :
    B.Nondegenerate ↔ B ≠ 0 := by
  have : Nontrivial V := Representation.IsIrreducible.nontrivial ‹ρ.IsIrreducible›
  exact ⟨fun h => h.ne_zero, hB.nondegenerate⟩

/-- **An invariant form on an absolutely irreducible representation is unique up to a scalar**,
over any field: every invariant form `C` is a scalar multiple of a nonzero invariant form `B`. -/
theorem IsInvariantForm.exists_eq_smul_of_isAbsolutelyIrreducible
    (hB : IsInvariantForm ρ B) (hB0 : B ≠ 0) (hρ : ρ.IsAbsolutelyIrreducible)
    (hC : IsInvariantForm ρ C) : ∃ c : k, C = c • B := by
  have := hρ.isIrreducible
  have := hρ.finiteDimensional
  have hBnd : B.Nondegenerate := hB.nondegenerate hB0
  -- Comparing `C` with `B` produces an endomorphism `φ` commuting with the action: `φ` reads `C`
  -- through the isomorphism `V ≃ V*` that the nondegenerate `B` provides.
  set φ : V →ₗ[k] V := C.symmCompOfNondegenerate B hBnd
  have hφB : ∀ v w : V, B (φ v) w = C v w := fun v w =>
    C.symmCompOfNondegenerate_left_apply hBnd w v
  have hφ : ∀ g : G, Commute φ (ρ g) := fun g => LinearMap.ext fun v => by
    refine sub_eq_zero.mp (hBnd.1 _ fun w => ?_)
    rw [mul_apply_eq_comp, mul_apply_eq_comp, map_sub, LinearMap.sub_apply, hφB,
      hB.apply_left, hφB, hC.apply_left, sub_self]
  -- `φ` is a scalar because the operators `ρ g` span the endomorphisms.
  obtain ⟨c, hc⟩ :=
    Representation.exists_smul_eq_of_commute_of_span_range_eq_top hρ.span_range_eq_top hφ
  refine ⟨c, LinearMap.ext fun v => LinearMap.ext fun w => ?_⟩
  rw [← hφB, ← hc]
  simp

/-- **The pullback of an invariant form along a map of representations out of an absolutely
irreducible representation is a multiple of a given nonzero invariant form.** Let `ρ` be
absolutely irreducible and assume that it has a nonzero invariant form `B`, and let `B'` be an
invariant form of a representation `σ`. For a map of representations `e` from `ρ` to `σ` there is
a scalar `a` with `B' (e x) (e y) = a * B x y`. The scalar may be zero, as it is for `e = 0`. -/
theorem IsInvariantForm.exists_forall_apply_intertwiningMap_eq_mul {W : Type*} [AddCommMonoid W]
    [Module k W] {σ : Representation k G W} {B' : BilinForm k W}
    (hB : IsInvariantForm ρ B) (hB0 : B ≠ 0) (hρ : ρ.IsAbsolutelyIrreducible)
    (hB' : IsInvariantForm σ B') (e : ρ.IntertwiningMap σ) :
    ∃ a : k, ∀ x y, B' (e x) (e y) = a * B x y := by
  -- The form `B'` pulled back along `e` is invariant for `ρ`.
  have hC : IsInvariantForm ρ (B'.comp e.toLinearMap e.toLinearMap) :=
    isInvariantForm_iff.mpr fun g x y ↦ by
      simpa [e.isIntertwining] using hB'.apply g (e x) (e y)
  obtain ⟨a, ha⟩ := hB.exists_eq_smul_of_isAbsolutelyIrreducible hB0 hρ hC
  exact ⟨a, fun x y ↦ by simpa using congr($ha x y)⟩

/-- **An equivalence out of an absolutely irreducible representation is a similitude of nonzero
invariant forms.** Let `ρ` be absolutely irreducible and assume that it has a nonzero invariant
form `B`, and let `B'` be a nonzero invariant form of a representation `σ`. An equivalence `e` of
`ρ` with `σ` satisfies `B' (e x) (e y) = a * B x y` for a scalar `a ≠ 0`. -/
theorem IsInvariantForm.exists_ne_zero_forall_apply_equiv_eq_mul {W : Type*} [AddCommMonoid W]
    [Module k W] {σ : Representation k G W} {B' : BilinForm k W}
    (hB : IsInvariantForm ρ B) (hB0 : B ≠ 0) (hρ : ρ.IsAbsolutelyIrreducible)
    (hB' : IsInvariantForm σ B') (hB'0 : B' ≠ 0) (e : ρ.Equiv σ) :
    ∃ a : k, a ≠ 0 ∧ ∀ x y, B' (e x) (e y) = a * B x y := by
  obtain ⟨a, ha⟩ := hB.exists_forall_apply_intertwiningMap_eq_mul hB0 hρ hB' e.toIntertwiningMap
  refine ⟨a, fun h0 ↦ hB'0 (LinearMap.ext₂ fun x y ↦ ?_), ha⟩
  -- If the multiplier vanished, `B'` would vanish on the range of `e`, which is everything.
  simpa [h0] using ha (e.symm x) (e.symm y)

variable [FiniteDimensional k V] [IsAlgClosed k] [ρ.IsIrreducible]

/-- **An invariant form on an irreducible representation is unique up to a scalar**: over an
algebraically closed field and in finite dimensions, every invariant form `C` is a scalar multiple
of a nonzero invariant form `B`. Such a representation is absolutely irreducible, so this is
`TauCeti.Representation.IsInvariantForm.exists_eq_smul_of_isAbsolutelyIrreducible`. -/
theorem IsInvariantForm.exists_eq_smul (hB : IsInvariantForm ρ B) (hB0 : B ≠ 0)
    (hC : IsInvariantForm ρ C) : ∃ c : k, C = c • B :=
  hB.exists_eq_smul_of_isAbsolutelyIrreducible hB0 ‹ρ.IsIrreducible›.isAbsolutelyIrreducible hC

/-- **A nonzero invariant form on an irreducible representation spans all of them**: the invariant
forms are a line. -/
theorem IsInvariantForm.invariantForms_eq_span (hB : IsInvariantForm ρ B) (hB0 : B ≠ 0) :
    invariantForms ρ = Submodule.span k {B} :=
  hB.invariantForms_eq_span_of_forall_exists_eq_smul fun _ hC => hB.exists_eq_smul hB0 hC

/-- **A nonzero invariant form on an irreducible representation is its own flip up to sign**: its
flip is either the form itself or its negative.  This holds in every characteristic. -/
theorem IsInvariantForm.flip_eq_or_flip_eq_neg (hB : IsInvariantForm ρ B) (hB0 : B ≠ 0) :
    B.flip = B ∨ B.flip = -B := by
  -- The flip is invariant too, so it is a scalar multiple `c • B` of the form; reading that off
  -- twice multiplies each value of `B` by `c * c`, which is therefore `1`.
  obtain ⟨c, hc⟩ := hB.exists_eq_smul hB0 hB.flip
  have hpt : ∀ x y : V, B y x = c * B x y := by
    intro x y
    simpa using DFunLike.congr_fun (DFunLike.congr_fun hc x) y
  have hsq : c * c = 1 := by
    by_contra hne
    refine hB0 (LinearMap.ext fun x => LinearMap.ext fun y => ?_)
    have h1 : B x y = c * c * B x y := by
      conv_lhs => rw [hpt y x, hpt x y]
      ring
    have h2 : (1 - c * c) * B x y = 0 := by linear_combination h1
    simpa using (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr (Ne.symm hne))
  rcases mul_self_eq_one_iff.mp hsq with rfl | rfl
  · exact Or.inl (by rw [hc, one_smul])
  · exact Or.inr (by rw [hc]; module)

/-- **The orthogonal/symplectic dichotomy.** A nonzero invariant form on a finite-dimensional
irreducible representation over an algebraically closed field is either symmetric or alternating.
In characteristic two the form is always symmetric, since there `-B = B`. -/
theorem IsInvariantForm.isSymm_or_isAlt (hB : IsInvariantForm ρ B) (hB0 : B ≠ 0) :
    B.IsSymm ∨ B.IsAlt := by
  rcases hB.flip_eq_or_flip_eq_neg hB0 with h | h
  · exact Or.inl (LinearMap.BilinForm.isSymm_iff_flip.mpr h)
  · by_cases h2 : (2 : k) = 0
    · refine Or.inl <| LinearMap.BilinForm.isSymm_iff_flip.mpr <| LinearMap.ext₂ fun x y => ?_
      have hxy := DFunLike.congr_fun (DFunLike.congr_fun h x) y
      have h2' : (2 : k) * B x y = 0 := by rw [h2, zero_mul]
      rw [hxy, LinearMap.neg_apply, LinearMap.neg_apply]
      linear_combination -h2'
    · refine Or.inr fun x => ?_
      have hx : B x x = -B x x := by
        have := DFunLike.congr_fun (DFunLike.congr_fun h x) x
        simpa using this
      have : (2 : k) * B x x = 0 := by linear_combination hx
      exact (mul_eq_zero.mp this).resolve_left h2

variable (ρ) in
/-- **An irreducible representation carries a symmetric, an alternating, or no invariant form.**
Over an algebraically closed field it carries a nonzero invariant symmetric form, or a nonzero
invariant alternating form, or no nonzero invariant form at all.  This is the case split the three
values of the Frobenius-Schur indicator are read off from, for a finite group in
`TauCeti/RepresentationTheory/CharacterTable/FrobeniusSchur/Trichotomy.lean` and for a compact group
in `TauCeti/RepresentationTheory/Compact/FrobeniusSchur/InvariantForm.lean`. -/
theorem exists_isSymm_or_exists_isAlt_or_invariantForms_eq_bot :
    (∃ B : BilinForm k V, IsInvariantForm ρ B ∧ B ≠ 0 ∧ B.IsSymm) ∨
      (∃ B : BilinForm k V, IsInvariantForm ρ B ∧ B ≠ 0 ∧ B.IsAlt) ∨ invariantForms ρ = ⊥ := by
  by_cases hbot : invariantForms ρ = ⊥
  · exact Or.inr (Or.inr hbot)
  · obtain ⟨C, hCmem, hC0⟩ := (Submodule.ne_bot_iff _).mp hbot
    have hC : IsInvariantForm ρ C := mem_invariantForms.mp hCmem
    rcases hC.isSymm_or_isAlt hC0 with hsymm | halt
    · exact Or.inl ⟨C, hC, hC0, hsymm⟩
    · exact Or.inr (Or.inl ⟨C, hC, hC0, halt⟩)

end Irreducible

end Representation

end TauCeti

/-! ### Splitting an invariant form into its symmetric and alternating parts -/

namespace Representation

open LinearMap (BilinForm)
open Module (finrank)
open TauCeti.Representation

section SubFlip

variable {k G V : Type*} [CommRing k] [Monoid G] [AddCommMonoid V] [Module k V]

/-- **For an invariant form `B`, the form `B - B.flip` is an invariant alternating form.** -/
theorem sub_flip_mem_alternatingInvariantForms (ρ : Representation k G V) {B : BilinForm k V}
    (hB : B ∈ invariantForms ρ) : B - B.flip ∈ alternatingInvariantForms ρ := by
  refine mem_alternatingInvariantForms.mpr ⟨?_, fun x ↦ by simp⟩
  have e : B - B.flip = B + (-1 : k) • B.flip := by
    ext x y
    simp [sub_eq_add_neg]
  rw [e]
  exact (mem_invariantForms.mp hB).add ((mem_invariantForms.mp hB).flip.smul _)

end SubFlip

section SymmetricAlternatingSup

variable {k G V : Type*} [CommRing k] [Invertible (2 : k)] [Monoid G] [AddCommMonoid V]
  [Module k V]

/-- **Every invariant form is the sum of a symmetric and an alternating invariant form** when `2` is
invertible. -/
theorem symmetricInvariantForms_sup_alternatingInvariantForms (ρ : Representation k G V) :
    symmetricInvariantForms ρ ⊔ alternatingInvariantForms ρ = invariantForms ρ := by
  refine le_antisymm (sup_le (symmetricInvariantForms_le ρ) (alternatingInvariantForms_le ρ))
    fun B hB ↦ Submodule.mem_sup.mpr ⟨⅟(2 : k) • (B + B.flip), ?_, ⅟(2 : k) • (B - B.flip), ?_, ?_⟩
  · exact Submodule.smul_mem _ _ (mem_symmetricInvariantForms.mpr
      ⟨(mem_invariantForms.mp hB).add (mem_invariantForms.mp hB).flip,
        ⟨fun x y ↦ by simp [add_comm]⟩⟩)
  · exact Submodule.smul_mem _ _ (sub_flip_mem_alternatingInvariantForms ρ hB)
  · ext x y
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    linear_combination B x y * invOf_mul_self (2 : k)

end SymmetricAlternatingSup

section SymmetricAlternatingFinrank

variable {k G V : Type*} [Field k] [NeZero (2 : k)] [Monoid G] [AddCommGroup V] [Module k V]
  [FiniteDimensional k V]

/-- **The two invariant form counts add to the number of invariant forms**, away from
characteristic two and in finite dimensions. -/
theorem finrank_symmetricInvariantForms_add_finrank_alternatingInvariantForms
    (ρ : Representation k G V) :
    finrank k (symmetricInvariantForms ρ) + finrank k (alternatingInvariantForms ρ) =
      finrank k (invariantForms ρ) := by
  have : Invertible (2 : k) := invertibleOfNonzero two_ne_zero
  have h := Submodule.finrank_sup_add_finrank_inf_eq (K := k) (V := BilinForm k V)
    (symmetricInvariantForms ρ) (alternatingInvariantForms ρ)
  rwa [symmetricInvariantForms_sup_alternatingInvariantForms,
    symmetricInvariantForms_inf_alternatingInvariantForms
      (IsRegular.of_ne_zero (two_ne_zero (α := k))).left ρ, finrank_bot, add_zero, eq_comm] at h

end SymmetricAlternatingFinrank

section SymmetricAlternatingInvertible

/-- **An invariant form of the shape `B₀ - B₀.flip` is `B - B.flip` for an invariant form `B`**
when `|G|` is invertible in the commutative ring `k`: average `B₀` over `G`. -/
theorem exists_mem_invariantForms_sub_flip_eq {k G V : Type*} [CommRing k] [Group G]
    [AddCommMonoid V] [Module k V] [Invertible (Nat.card G : k)] (ρ : Representation k G V)
    {A B₀ : BilinForm k V} (hA : IsInvariantForm ρ A) (hB₀ : B₀ - B₀.flip = A) :
    ∃ B ∈ invariantForms ρ, B - B.flip = A := by
  rcases subsingleton_or_nontrivial k with hk | hk
  · have := Module.subsingleton k (BilinForm k V)
    exact ⟨A, hA, Subsingleton.elim _ _⟩
  have : Finite G := Nat.finite_of_card_ne_zero fun h => by
    simpa [h] using Invertible.ne_zero (Nat.card G : k)
  have := Fintype.ofFinite G
  have hB₀' (x y : V) : B₀ x y - B₀ y x = A x y := by
    simpa using LinearMap.congr_fun₂ hB₀ x y
  refine ⟨⅟(Nat.card G : k) • ∑ g : G, B₀.compl₁₂ (ρ g) (ρ g),
    mem_invariantForms.mpr (isInvariantForm_iff.mpr fun h x y => ?_), ?_⟩
  · have hmul (g : G) (v : V) : ρ g (ρ h v) = ρ (g * h) v := by rw [map_mul]; rfl
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.compl₁₂_apply, hmul]
    exact congrArg _ (Equiv.sum_comp (Equiv.mulRight h) fun g => B₀ (ρ g x) (ρ g y))
  · ext x y
    simp only [LinearMap.sub_apply, LinearMap.BilinForm.flip_apply, LinearMap.smul_apply,
      LinearMap.sum_apply, LinearMap.compl₁₂_apply, smul_eq_mul, ← mul_sub,
      ← Finset.sum_sub_distrib, hB₀', hA.apply, Finset.sum_const, Finset.card_univ,
      Fintype.card_eq_nat_card, nsmul_eq_mul, invOf_mul_cancel_left]

/-- **The invariant symmetric and alternating forms together are as many as the invariant forms**,
for a finite-dimensional `V` over a field in which `|G|` is invertible, in every characteristic.
In characteristic two the two kinds of form overlap and need not span the invariant forms, but
the map `B ↦ B - B.flip` still carries the invariant forms onto the invariant alternating forms,
by averaging, with the invariant symmetric forms as kernel. -/
theorem finrank_symmetricInvariantForms_add_finrank_alternatingInvariantForms_of_invertible
    {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [Invertible (Nat.card G : k)] (ρ : Representation k G V) :
    finrank k (symmetricInvariantForms ρ) + finrank k (alternatingInvariantForms ρ) =
      finrank k (invariantForms ρ) := by
  -- `LinearMap.id - flipHom.toLinearMap` does not elaborate: instance search finds no
  -- `AddCommGroup` on the endomorphisms of the forms, so the difference is written with `-1 •`.
  let φ : BilinForm k V →ₗ[k] BilinForm k V :=
    LinearMap.id + (-1 : k) • LinearMap.BilinForm.flipHom.toLinearMap
  have hφ (B : BilinForm k V) : φ B = B - B.flip := by
    ext x y
    simp [φ, sub_eq_add_neg]
  have hrange : (invariantForms ρ).map φ = alternatingInvariantForms ρ := by
    refine le_antisymm (Submodule.map_le_iff_le_comap.mpr fun B hB => ?_) fun A hA => ?_
    · simpa only [Submodule.mem_comap, hφ] using sub_flip_mem_alternatingInvariantForms ρ hB
    · obtain ⟨hAinv, hAalt⟩ := mem_alternatingInvariantForms.mp hA
      obtain ⟨B₀, hB₀⟩ := hAalt.exists_sub_flip_eq
      simpa only [Submodule.mem_map, hφ] using exists_mem_invariantForms_sub_flip_eq ρ hAinv hB₀
  have hker : LinearMap.ker (φ.domRestrict (invariantForms ρ)) =
      (symmetricInvariantForms ρ).comap (invariantForms ρ).subtype := by
    ext ⟨B, hB⟩
    simp only [LinearMap.mem_ker, LinearMap.domRestrict_apply, Submodule.mem_comap,
      Submodule.subtype_apply, mem_symmetricInvariantForms, mem_invariantForms.mp hB, true_and,
      LinearMap.BilinForm.isSymm_iff_flip, hφ]
    exact (sub_eq_zero (a := B) (b := B.flip)).trans eq_comm
  have hrange' : finrank k (LinearMap.range (φ.domRestrict (invariantForms ρ))) =
      finrank k (alternatingInvariantForms ρ) := by
    rw [LinearMap.range_domRestrict, hrange]
  have hker' : finrank k (LinearMap.ker (φ.domRestrict (invariantForms ρ))) =
      finrank k (symmetricInvariantForms ρ) := by
    rw [hker]
    exact (Submodule.comapSubtypeEquivOfLe (symmetricInvariantForms_le ρ)).finrank_eq
  -- Instance search does not see `invariantForms ρ` as a subgroup of the additive group of forms,
  -- whose `AddCommMonoid` structure it carries from the semiring setting, so both are supplied.
  let : AddCommGroup (invariantForms ρ) :=
    Submodule.addCommGroup (M := BilinForm k V) (invariantForms ρ)
  have : FiniteDimensional k (invariantForms ρ) :=
    FiniteDimensional.finiteDimensional_submodule (V := BilinForm k V) (invariantForms ρ)
  have h := LinearMap.finrank_range_add_finrank_ker (K := k) (V₂ := BilinForm k V)
    (φ.domRestrict (invariantForms ρ))
  omega

end SymmetricAlternatingInvertible

/-! ### Invariant forms from invariant functionals on the tensor square -/

section TensorSquare

variable {k G V : Type*} [CommRing k] [Group G] [AddCommMonoid V] [Module k V]

/-- Over any commutative ring, currying (`TensorProduct.lcurry`) maps the invariant functionals on
the tensor square onto the invariant forms: a functional `ψ` on `V ⊗ V` is invariant exactly when
the form `(x, y) ↦ ψ (x ⊗ y)` is. -/
theorem map_lcurry_eq_invariantForms (ρ : Representation k G V) :
    Submodule.map (TensorProduct.lcurry (RingHom.id k) V V k) (ρ.tprod ρ).dual.invariants =
      invariantForms ρ := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.mpr fun ψ hψ => ?_) fun B hB => ?_
  · refine mem_invariantForms.mpr (isInvariantForm_iff.mpr fun g x y => ?_)
    simp only [TensorProduct.lcurry_apply]
    rw [← TensorProduct.map_tmul, ← tprod_apply, apply_of_mem_invariants_dual hψ]
  · refine ⟨TensorProduct.lift.equiv (RingHom.id k) V V k B,
      mem_invariants_dual_iff.mpr fun g u => ?_, ?_⟩
    · have hext : TensorProduct.lift.equiv (RingHom.id k) V V k B ∘ₗ (ρ.tprod ρ) g =
          TensorProduct.lift.equiv (RingHom.id k) V V k B :=
        TensorProduct.ext' fun x y => by
          simpa using (mem_invariantForms.mp hB).apply g x y
      exact LinearMap.congr_fun hext u
    · exact (TensorProduct.lift.equiv (RingHom.id k) V V k).symm_apply_apply B

end TensorSquare

/-- **The invariant forms and the invariants of the tensor square have the same `finrank`**,
whenever `|G|` is invertible in the field `k`: currying identifies the invariant forms with the
invariant functionals on `V ⊗ V` (`Representation.map_lcurry_eq_invariantForms`), and a
representation and its dual have equally many invariants
(`TauCeti.Representation.finrank_invariants_dual`).  They have the same dimension when
finite-dimensional, and both `finrank`s are `0`, by convention, when infinite-dimensional. -/
theorem finrank_invariantForms_eq_finrank_invariants_tprod_self {k G V : Type*} [Field k] [Group G]
    [AddCommGroup V] [Module k V] [Invertible (Nat.card G : k)] (ρ : Representation k G V) :
    finrank k (invariantForms ρ) = finrank k (ρ.tprod ρ).invariants := by
  rw [← map_lcurry_eq_invariantForms ρ]
  exact (LinearEquiv.finrank_map_eq (TensorProduct.lift.equiv (RingHom.id k) V V k).symm _).trans
    (finrank_invariants_dual _)

end Representation
