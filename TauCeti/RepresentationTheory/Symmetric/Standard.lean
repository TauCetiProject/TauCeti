/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Augmentation.Basic
public import TauCeti.RepresentationTheory.Irreducible
import Mathlib.Algebra.CharP.Two
import TauCeti.RepresentationTheory.Induction.Permutation
import TauCeti.RepresentationTheory.OfMulAction
import TauCeti.RepresentationTheory.Quotient

/-!
# The standard representation of the symmetric group

The symmetric group on a type `α` acts on `k[α]` by permuting the standard basis. Its
**standard representation** is the subrepresentation on which the coefficients sum to zero.
Over a nontrivial ring it is faithful except on two labels in characteristic two, when it is
the trivial line. The faithfulness criterion also applies to infinite sets of labels.

For finite nonempty `α` over a commutative ring `k`, the quotient is the trivial representation
on `k`, so the standard character is the permutation character minus `1`. When `|α|` is a unit
in `k`, the sum of the basis spans a complementary invariant line.

For finite `α` over a field, the standard representation has dimension `|α| - 1`. This file
proves that it is irreducible whenever `|α| ≥ 2` and either `|α| = 2` or `|α|` is invertible in `k`.

The hypothesis `2 ≤ |α|` is needed: for `|α| ≤ 1` the standard representation is zero, and the zero
representation is not irreducible.  Given `2 ≤ |α|`, the disjunction is sharp.  Invertibility of
`|α|` cannot simply be dropped: as soon as `3 ≤ |α|` and `|α| = 0` in `k`, the sum of the standard
basis itself has vanishing coefficient sum, so the invariant line lies *inside* the standard
subrepresentation, and it is a proper subrepresentation because the standard one has dimension
`|α| - 1 ≥ 2`, so the latter is reducible -- this is the first place the modular theory departs
from the ordinary one, and it is excluded here rather than developed.  The remaining case is the
first disjunct: for `|α| = 2` the standard subrepresentation is a line -- in characteristic `2` it
*is* the invariant line -- and hence irreducible whatever the characteristic.

The argument is elementary and uses only transpositions.  If `v` has vanishing coefficient sum and
is nonzero and `|α| ≠ 0` in `k`, two of its coefficients differ, say at `x` and `y`; subtracting
the transposition `(x y)` applied to `v` from `v` leaves exactly `(v x - v y) • (x - y)`. Thus any
nonzero invariant subspace contains one difference `x - y` of basis vectors. Transposing `y` with an
arbitrary `z` produces all the others, and those differences span.

## Main definitions

* `TauCeti.standardRepresentation`: the standard representation of `Equiv.Perm α` on the
  augmentation subrepresentation of `k[α]`, with
  `TauCeti.toRepresentation_augmentationSubrepresentation` naming it as the action that
  subrepresentation carries, which is the form a splitting of `k[α]` produces.

## Main results

* `TauCeti.sub_ofMulAction_swap`: applying a transposition to `v` and subtracting leaves a multiple
  of a difference of two standard basis vectors.  This is the whole computational content.
* `TauCeti.isAtom_augmentationSubrepresentation`: the standard subrepresentation is an atom of the
  lattice of subrepresentations of `k[α]` over any division ring.
* `TauCeti.isIrreducible_standardRepresentation`: over a field, the standard representation is
  irreducible under the cardinality and characteristic hypotheses above.
* `TauCeti.char_standardRepresentation`: for finite nonempty `α` over any commutative ring,
  the standard character is the character of `k[α]` less `1`.
* `TauCeti.char_standardRepresentation_fin_three`: for `α = Fin 3` the character is `2` at the
  identity, `0` at the transpositions and `-1` at the three-cycles, over every commutative ring.
* `TauCeti.nonempty_equiv_trivial_standardRepresentation_iff`: over a nontrivial semiring, the
  standard representation is equivalent to the trivial line exactly on two labels with `2 = 0`.
* `TauCeti.standardRepresentation_injective_iff`: over a nontrivial ring, the standard
  representation is faithful in exactly the other cases.

Two general results on permutation representations come from
`TauCeti.RepresentationTheory.Augmentation.Basic`. For finite `α` over a nontrivial commutative
ring the standard representation has rank `|α| - 1`
(`TauCeti.finrank_augmentationSubrepresentation`). The invariant line complements it exactly
when `α` is empty or `|α|` is a unit in `k`
(`TauCeti.isCompl_invariantLine_augmentationSubrepresentation_iff`).

## References

* W. Fulton and J. Harris, *Representation Theory: A First Course*, §2.1, where the standard
  representation of `Sₙ` is introduced as the complement of the trivial summand in the permutation
  representation.
* G. D. James, *The Representation Theory of the Symmetric Groups*, §4, for the same
  representation as the Specht module of the shape `(n-1, 1)`.
-/

public section

namespace TauCeti

-- `_root_.`, since `TauCeti.MonoidAlgebra` is a namespace of its own
open _root_.MonoidAlgebra

/-! ### Transpositions and differences of basis vectors -/

section Swap

variable {k : Type*} [Ring k] {α : Type*} [DecidableEq α]

/-- Subtracting from `v` the effect of the transposition `(x y)` leaves the difference of the two
coefficients times the difference of the two standard basis vectors: a transposition changes only
the two coefficients it swaps.  This is the step that produces a difference of basis vectors from
an arbitrary vector, and it needs no hypothesis relating `x` and `y`. -/
theorem sub_ofMulAction_swap (x y : α) (v : MonoidAlgebra k α) :
    v - Representation.ofMulAction k (Equiv.Perm α) α (Equiv.swap x y) v =
      (v.coeff x - v.coeff y) • (single x 1 - single y 1 : MonoidAlgebra k α) := by
  ext z
  by_cases hzx : z = x <;> by_cases hzy : z = y <;>
    simp_all [Representation.coeff_ofMulAction, Equiv.Perm.smul_def, Equiv.swap_apply_def]

end Swap

/-! ### The standard representation -/

section Defn

variable (k : Type*) [Semiring k] (α : Type*)

/-- The **standard representation** of the symmetric group on `α`: the action of `Equiv.Perm α` on
the vectors of `k[α]` whose coefficients sum to zero, for any semiring `k` and type `α`.
When `k` is a ring, `α` is finite, and `(Fintype.card α : k)` is a unit, it is a complement of
the invariant line in the permutation representation `k[α]`, by
`isCompl_invariantLine_augmentationSubrepresentation`, whereas when `(Fintype.card α : k) = 0` the
invariant line lies inside it instead.  Over any commutative ring `k`, on the labels
`α = Fin μ.card` of a Young diagram `μ` whose second row is a single cell and which has no third
row -- a shape `(m, 1)` -- it is the Specht module `S^μ`, by
`TauCeti.standardRepresentationEquivSpechtSubrepresentation` of
`TauCeti.RepresentationTheory.Symmetric.Specht.SingletonSecondRow`; for the partition `(n+1, 1)`
of `n+2` that reads, on `α = Fin (n+2)`, as `S^{(n+1,1)} = standard`. -/
noncomputable def standardRepresentation :
    Representation k (Equiv.Perm α)
      (augmentationSubrepresentation k (Equiv.Perm α) α).toSubmodule :=
  (augmentationSubrepresentation k (Equiv.Perm α) α).toRepresentation

/-- The standard representation is the action carried by the augmentation subrepresentation, which
is how a splitting of `k[α]` into subrepresentations names it. -/
@[simp]
theorem toRepresentation_augmentationSubrepresentation :
    (augmentationSubrepresentation k (Equiv.Perm α) α).toRepresentation =
      standardRepresentation k α :=
  -- `(rfl)`, not `rfl`: the body of `standardRepresentation` is not `@[expose]`d, so this must not
  -- be inferred `@[defeq]`.
  (rfl)

variable {k α}

/-- The standard representation acts by permuting the standard basis: on underlying elements of
`k[α]` it is the permutation representation. -/
@[simp]
theorem coe_standardRepresentation_apply (g : Equiv.Perm α)
    (v : (augmentationSubrepresentation k (Equiv.Perm α) α).toSubmodule) :
    (standardRepresentation k α g v : MonoidAlgebra k α) =
      Representation.ofMulAction k (Equiv.Perm α) α g v :=
  -- `(rfl)`, not `rfl`: the body of `standardRepresentation` is not `@[expose]`d, so this must not
  -- be inferred `@[defeq]`.
  (rfl)

end Defn

section Character

variable {k : Type*} [CommRing k]

/-- For finite nonempty `α`, **the character of the standard representation** is the character
of the permutation representation `k[α]` less `1`. The coefficient sum maps `k[α]` onto the
trivial representation on `k`, whose character is `1`. Additivity of trace gives the formula
even when `|α|` is not a unit in `k` and the invariant line does not complement the kernel. -/
@[simp]
theorem char_standardRepresentation {α : Type*} [Finite α] [Nonempty α] (g : Equiv.Perm α) :
    (standardRepresentation k α).character g =
      (Representation.ofMulAction k (Equiv.Perm α) α).character g - 1 :=
  character_augmentationSubrepresentation g

/-- **The character of the standard representation of `S₃`** over any commutative ring is `2` at
the identity, `0` at the transpositions (the odd permutations) and `-1` at the three-cycles. -/
theorem char_standardRepresentation_fin_three (σ : Equiv.Perm (Fin 3)) :
    (standardRepresentation k (Fin 3)).character σ =
      if σ = 1 then 2 else if Equiv.Perm.sign σ = -1 then 0 else -1 := by
  have hc : Nat.card {x : Fin 3 // σ • x = x} =
      if σ = 1 then 3 else if Equiv.Perm.sign σ = -1 then 1 else 0 := by
    rw [Nat.card_eq_fintype_card]
    revert σ
    decide
  rw [char_standardRepresentation, char_ofMulAction, hc]
  split_ifs <;> norm_num

end Character

section Ring

variable {k : Type*} [Ring k] {α : Type*}

/-- A subrepresentation containing one difference of standard basis vectors contains every
difference with the same base point `x`. -/
private theorem single_sub_single_mem_of_ne_of_single_sub_single_mem
    {τ : Subrepresentation (Representation.ofMulAction k (Equiv.Perm α) α)} {x y : α}
    (hxy : x ≠ y) (hmem : (single x 1 - single y 1 : MonoidAlgebra k α) ∈ τ.toSubmodule) (z : α) :
    (single z 1 - single x 1 : MonoidAlgebra k α) ∈ τ.toSubmodule := by
  classical
  -- Transpose `y` with `z`, which fixes `x`.
  rcases eq_or_ne z x with rfl | hzx
  · simp
  · have hswapx : (Equiv.swap y z) • x = x := by
      rw [Equiv.Perm.smul_def, Equiv.swap_apply_of_ne_of_ne hxy (Ne.symm hzx)]
    have hswapy : (Equiv.swap y z) • y = z := by
      rw [Equiv.Perm.smul_def, Equiv.swap_apply_left]
    have hm := τ.apply_mem_toSubmodule (Equiv.swap y z) hmem
    rw [map_sub, Representation.ofMulAction_single, Representation.ofMulAction_single,
      hswapx, hswapy] at hm
    simpa using τ.toSubmodule.neg_mem hm

end Ring

section Standard

variable {k : Type*} [DivisionRing k] {α : Type*} [Fintype α]

/-- The standard subrepresentation is an atom when `Fintype.card α = 2`, with no hypothesis on the
characteristic of `k`. -/
private theorem isAtom_augmentationSubrepresentation_of_card_eq_two (hcard : Fintype.card α = 2) :
    IsAtom (augmentationSubrepresentation k (Equiv.Perm α) α) := by
  -- For two elements the subrepresentation is a line, and a line is an atom of the lattice of
  -- subspaces; the lattice of subrepresentations embeds in it by `toSubmodule`.
  have hatom : IsAtom (augmentationSubrepresentation k (Equiv.Perm α) α).toSubmodule :=
    Submodule.isAtom_iff_finrank_eq_one.mpr
      (by rw [finrank_augmentationSubrepresentation, hcard])
  refine ⟨fun h => hatom.1 (by rw [h, Subrepresentation.toSubmodule_bot]), fun τ hτ =>
    Subrepresentation.toSubmodule_injective
      ((hatom.2 _ ?_).trans Subrepresentation.toSubmodule_bot.symm)⟩
  exact lt_of_le_of_ne hτ.le fun hc => hτ.ne (Subrepresentation.toSubmodule_injective hc)

omit [Fintype α] in
/-- A subrepresentation containing a vector whose `x`- and `y`-coefficients differ contains the
difference `single x 1 - single y 1`.

The two indices need not be distinct as a hypothesis — differing coefficients already force it. -/
private theorem single_sub_single_mem_of_mem_of_coeff_ne
    {τ : Subrepresentation (Representation.ofMulAction k (Equiv.Perm α) α)}
    {v : MonoidAlgebra k α} (hv : v ∈ τ.toSubmodule) {x y : α}
    (hcoeff : v.coeff x ≠ v.coeff y) :
    (single x 1 - single y 1 : MonoidAlgebra k α) ∈ τ.toSubmodule := by
  classical
  -- Subtract the transposition `swap x y` from `v`, then rescale.
  have hsub : v - Representation.ofMulAction k (Equiv.Perm α) α (Equiv.swap x y) v ∈
      τ.toSubmodule :=
    Submodule.sub_mem _ hv (τ.apply_mem_toSubmodule _ hv)
  rw [sub_ofMulAction_swap] at hsub
  have hsmul := τ.toSubmodule.smul_mem (v.coeff x - v.coeff y)⁻¹ hsub
  rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hcoeff), one_smul] at hsmul

/-- **The standard subrepresentation is minimal.**  A nonzero subrepresentation of the permutation
representation contained in the standard one is the whole of it: from a nonzero vector with
vanishing coefficient sum one produces, by transpositions, every difference of standard basis
vectors, and those span.  For a two-element `α` the standard subrepresentation is a line, so it is
minimal whatever the characteristic. The scalars may be any division ring. -/
theorem isAtom_augmentationSubrepresentation (h2 : 2 ≤ Fintype.card α)
    (hchar : Fintype.card α = 2 ∨ (Fintype.card α : k) ≠ 0) :
    IsAtom (augmentationSubrepresentation k (Equiv.Perm α) α) := by
  classical
  rcases hchar with hcard | hchar
  · exact isAtom_augmentationSubrepresentation_of_card_eq_two hcard
  obtain ⟨x₀, y₀, hx₀y₀⟩ := Fintype.exists_pair_of_one_lt_card (α := α) (by omega)
  constructor
  · -- the standard subrepresentation is nonzero
    intro hbot
    have hmem : (single x₀ 1 - single y₀ 1 : MonoidAlgebra k α) ∈
        augmentationSubrepresentation k (Equiv.Perm α) α :=
      single_sub_single_mem_augmentationSubrepresentation x₀ y₀
    rw [hbot] at hmem
    have hne : (single x₀ 1 - single y₀ 1 : MonoidAlgebra k α) ≠ 0 :=
      sub_ne_zero.mpr ((MonoidAlgebra.single_left_injective one_ne_zero).ne hx₀y₀)
    exact hne (Submodule.mem_bot k |>.mp hmem)
  · -- every strictly smaller subrepresentation is zero
    intro τ hτ
    by_contra hτbot
    have hτne : τ.toSubmodule ≠ ⊥ := fun hc =>
      hτbot (Subrepresentation.toSubmodule_injective hc)
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hτne
    have hvker : (MonoidAlgebra.basis α k).sumCoords v = 0 :=
      mem_augmentationSubrepresentation_iff.mp (hτ.le hv)
    obtain ⟨x, y, hxy, hcoeff⟩ :=
      (MonoidAlgebra.basis α k).exists_repr_ne_of_ne_zero_of_sumCoords_eq_zero
        (IsRegular.of_ne_zero hchar).left hv0 hvker
    have hdiff := single_sub_single_mem_of_mem_of_coeff_ne hv hcoeff
    -- `τ` then contains every difference of standard basis vectors, which span
    have hle : augmentationSubrepresentation k (Equiv.Perm α) α ≤ τ := by
      intro w hw
      have hw' : w ∈ LinearMap.ker (MonoidAlgebra.basis α k).sumCoords :=
        mem_augmentationSubrepresentation_iff.mp hw
      rw [(MonoidAlgebra.basis α k).ker_sumCoords_eq_span x] at hw'
      exact Submodule.span_le.mpr (by
        rintro _ ⟨z, rfl⟩
        exact single_sub_single_mem_of_ne_of_single_sub_single_mem hxy hdiff z) hw'
    exact absurd (le_antisymm hτ.le hle) hτ.ne

end Standard

section Irreducible

variable {k : Type*} [Field k] {α : Type*} [Fintype α]

/-- **The standard representation is irreducible.**  Given `2 ≤ |α|`, the hypothesis is sharp: for
`|α| = 2` the standard representation is a line, hence irreducible whatever the characteristic,
and for `3 ≤ |α|` with `|α| = 0` in `k` the invariant line is a proper nonzero subrepresentation
of it. -/
theorem isIrreducible_standardRepresentation (h2 : 2 ≤ Fintype.card α)
    (hchar : Fintype.card α = 2 ∨ (Fintype.card α : k) ≠ 0) :
    (standardRepresentation k α).IsIrreducible :=
  Representation.isIrreducible_toRepresentation_of_isAtom
    (isAtom_augmentationSubrepresentation h2 hchar)

end Irreducible

/-- The two-dimensional standard representation of S₃ is irreducible over a field in which
`3` is nonzero. -/
theorem isIrreducible_standardRepresentation_fin_three {k : Type*} [Field k]
    (h : (3 : k) ≠ 0) : (standardRepresentation k (Fin 3)).IsIrreducible :=
  isIrreducible_standardRepresentation (by decide) (Or.inr (by simpa using h))

/-! ### Faithfulness and the trivial line -/

section Faithful

variable {k : Type*} {α : Type*}

/-- If a kernel element moves `x`, test it on the vector with cancelling coefficients `a, b`
at `x, z`. Reading the coefficient at `g x` forces every `z ≠ x` to be `g x`, and `a = b`. -/
private theorem card_eq_two_and_add_self_eq_zero_of_standardRepresentation_eq_one [Semiring k]
    {g : Equiv.Perm α} (hg : standardRepresentation k α g = 1) {x : α} (hx : g x ≠ x)
    {a b : k} (ha : a ≠ 0) (hab : a + b = 0) : Nat.card α = 2 ∧ a + a = 0 := by
  classical
  have hcoeff (z : α) (hz : z ≠ x) : a = if g x = z then b else 0 := by
    have hv : single x a + single z b ∈ augmentationSubrepresentation k (Equiv.Perm α) α := by
      rw [mem_augmentationSubrepresentation_iff, map_add]
      simpa using hab
    have he := congrArg Subtype.val (LinearMap.congr_fun hg ⟨_, hv⟩)
    simpa [Equiv.Perm.smul_def, Finsupp.single_apply, hx, Ne.symm hz] using
      congrArg (MonoidAlgebra.coeff · (g x)) he
  constructor
  · refine (Nat.card_eq_two_iff' x).mpr ⟨g x, hx, fun z hz ↦ ?_⟩
    by_contra hne
    exact ha (by simpa [Ne.symm hne] using hcoeff z hz)
  · have h : a = b := by simpa using hcoeff (g x) hx
    simpa [h] using hab

/-- **The standard representation is equivalent to the trivial line** exactly on two labels
in characteristic two. Even over a semiring, a nonzero vector of coefficient sum zero supplies
a nonzero coefficient with an additive inverse. -/
theorem nonempty_equiv_trivial_standardRepresentation_iff [Semiring k] [Nontrivial k] :
    Nonempty ((Representation.trivial k (Equiv.Perm α) k).Equiv (standardRepresentation k α)) ↔
      Nat.card α = 2 ∧ (2 : k) = 0 := by
  classical
  constructor
  · rintro ⟨e⟩
    have hg (g : Equiv.Perm α) : standardRepresentation k α g = 1 := by
      simp only [← MonoidHom.mem_ker, ← e.ker_eq, Representation.ker_trivial, Subgroup.mem_top]
    let v : MonoidAlgebra k α := e 1
    have hv : v ≠ 0 :=
      Submodule.coe_eq_zero.not.mpr (e.toLinearEquiv.map_ne_zero_iff.mpr one_ne_zero)
    obtain ⟨x, hx⟩ := Finsupp.support_nonempty_iff.mpr (coeff_eq_zero.not.mpr hv)
    have ha := Finsupp.mem_support_iff.mp hx
    have hs : ∑ z ∈ v.coeff.support, v.coeff z = 0 := by
      simpa only [Module.Basis.coe_sumCoords, basis_repr, Finsupp.sum, id_eq] using
        (mem_augmentationSubrepresentation_iff (G := Equiv.Perm α)).mp (e 1).property
    rw [← Finset.add_sum_erase _ _ hx] at hs
    have hrest : ∑ z ∈ v.coeff.support.erase x, v.coeff z ≠ 0 :=
      fun h ↦ ha (by simpa [h] using hs)
    obtain ⟨y, hy, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hrest
    obtain ⟨hcard, h2⟩ := card_eq_two_and_add_self_eq_zero_of_standardRepresentation_eq_one
      (hg (Equiv.swap x y)) (x := x) (by simpa using (Finset.mem_erase.mp hy).1) ha hs
    -- All coefficients of `e 1` agree, so `e (1 + 1) = 0`.
    have hfix (g : Equiv.Perm α) : Representation.ofMulAction k (Equiv.Perm α) α g v = v := by
      simpa only [coe_standardRepresentation_apply, one_apply_eq_self] using
        congrArg Subtype.val (LinearMap.congr_fun (hg g) (e 1))
    refine ⟨hcard, EquivLike.injective e (Subtype.ext ?_)⟩
    suffices v + v = 0 by
      rwa [← one_add_one_eq_two, map_add, map_zero, Submodule.coe_add, Submodule.coe_zero]
    ext z
    have hz : v.coeff z = v.coeff x := by
      simpa [Equiv.Perm.smul_def] using coeff_smul_of_forall_ofMulAction_eq hfix (Equiv.swap x z) x
    simp [hz, h2]
  · rintro ⟨hcard, h2⟩
    obtain ⟨hne, hfin⟩ := Nat.card_ne_zero.mp (hcard.trans_ne (by decide))
    let := Fintype.ofFinite α
    have : CharP k 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h2
    obtain ⟨x, y, hxy, hu⟩ := Nat.card_eq_two_iff.mp hcard
    have huniv : (Finset.univ : Finset α) = {x, y} :=
      Finset.coe_injective (by simpa using hu.symm)
    have hline : augmentationSubrepresentation k (Equiv.Perm α) α =
        invariantLine k (Equiv.Perm α) α := SetLike.ext fun v ↦ by
      rw [mem_augmentationSubrepresentation_iff_sum_coeff, huniv, Finset.sum_pair hxy,
        CharTwo.add_eq_zero, mem_invariantLine_iff]
      refine ⟨fun h ↦ ⟨v.coeff x, ?_⟩, ?_⟩
      · ext z
        have hz := Finset.mem_univ z
        rw [huniv, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> simp [h]
      · rintro ⟨c, rfl⟩
        simp
    rw [← toRepresentation_augmentationSubrepresentation, hline]
    exact ⟨(invariantLineEquivTrivial k (Equiv.Perm α) α).symm⟩

/-- **The standard representation is faithful** over a nontrivial ring except on two labels
in characteristic two. This includes empty and singleton label types, whose permutation groups
are trivial, as well as infinite types. -/
theorem standardRepresentation_injective_iff [Ring k] [Nontrivial k] :
    Function.Injective (standardRepresentation k α) ↔ Nat.card α ≠ 2 ∨ (2 : k) ≠ 0 := by
  constructor
  · intro h
    by_contra! hh
    obtain ⟨e⟩ := nonempty_equiv_trivial_standardRepresentation_iff.mpr hh
    obtain ⟨x, y, hxy, -⟩ := Nat.card_eq_two_iff.mp hh.1
    have := nontrivial_of_ne x y hxy
    rw [← MonoidHom.ker_eq_bot_iff, ← e.ker_eq, Representation.ker_trivial] at h
    exact top_ne_bot h
  · rw [injective_iff_map_eq_one]
    intro h g hg
    refine Equiv.ext fun x ↦ ?_
    by_contra hx
    obtain ⟨hcard, h2⟩ := card_eq_two_and_add_self_eq_zero_of_standardRepresentation_eq_one
      hg hx one_ne_zero (add_neg_cancel (1 : k))
    rw [one_add_one_eq_two] at h2
    exact h.elim (· hcard) (· h2)

end Faithful

end TauCeti
