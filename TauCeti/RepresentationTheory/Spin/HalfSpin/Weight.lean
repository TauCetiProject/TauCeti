/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Spin.HalfSpin.Basic
public import TauCeti.RepresentationTheory.Spin.Weight
-- Private: `Module.Basis.exteriorAlgebra_mem_evenOdd_iff` is used only inside proofs, and
-- `HalfSpin/Basic.lean` imports this module privately too, so it is not available transitively.
import TauCeti.LinearAlgebra.CliffordAlgebra.Grading

/-!
# The weights of the half-spin summands

`TauCeti/RepresentationTheory/Spin/Weight.lean` diagonalizes the spinor module `S = ⋀·W` of a
polarization under the commuting diagonal bivectors `H i`: the weight spaces are the lines spanned
by the exterior basis vectors, the weight of the vector indexed by a finite set `s` of coordinates
being the sign vector `spinWeight K s = ½(±1, …, ±1)` whose `+` signs are the elements of `s`.
`TauCeti/RepresentationTheory/Spin/HalfSpin/Basic.lean` splits the same module along exterior
parity, as `S⁺ ⊕ S⁻`.

This file matches the two decompositions. Each is indexed by the exterior basis, so they are
compatible in the strongest sense: **every weight line lies in one of the two half-spin summands**,
and which one is decided by the parity of the number of `+` signs of its weight. So the weights of
`S⁺` are the sign vectors with an even number of `+` signs, those of `S⁻` the ones with an odd
number, and `S⁺` and `S⁻` are the sums of the corresponding weight lines.

The count that comes with this is the one a half-spin representation should have. On `l`
coordinates there are `2 ^ l` sign vectors (`TauCeti.ncard_range_spinWeight`), and for `l > 0`
parity splits them evenly, so each summand carries `2 ^ (l - 1)` weights. On no coordinates at all
the split is uneven: the one sign vector is the empty one, which is even, so `S⁺` carries that
single weight and `S⁻` carries none — which is why
`TauCeti.ncard_setOf_spinWeightSpace_ne_bot_and_le_spinMinus` asks the coordinates to be nonempty
and its `S⁺` counterpart does not. Over a field, and for a polarization whose `W` is
finite-dimensional and nonzero, `2 ^ (l - 1)` is also the dimension of each summand, computed
independently in `TauCeti/RepresentationTheory/Spin/Dimension.lean` by a Clifford-algebraic
argument (`TauCeti.finrank_spinPlus` and `TauCeti.finrank_spinMinus`, the latter of which
excludes `W = ⊥`, the degenerate case).

Nothing here needs a field, a nondegeneracy hypothesis, a finite dimension, or a polarization
without a line summand: the parity grading of `⋀·W` and the diagonalization are both available
over the commutative ring the polarization data lives over. The parity statements of the first
section hold over any commutative ring, nontriviality being needed only where a parity is *read
off* a basis vector, that vector having to be nonzero for its parity to be well defined. The
weight-space statements inherit from `TauCeti/RepresentationTheory/Spin/Weight.lean` the standing
hypothesis that `2` be invertible — without it the sign vector `TauCeti.spinWeight` is not even
defined — and that is the only extra hypothesis the inclusions and the identification of the two
summands carry; the exact descriptions of the weight sets of `S⁺` and `S⁻`, and the two counts of
weights read off them, ask in addition that `K` have no zero divisors, since deciding which weight
spaces are nonzero does.

As in `TauCeti/RepresentationTheory/Spin/Weight.lean`, "weight" means a tuple of simultaneous
eigenvalues for the family `H`, no Cartan subalgebra being exhibited; and no weight is called
highest, since no ordering of the coordinates is used to single out a Borel. What the parity
statements do supply for the type-`Dₗ` fork is the parity flip between the two candidate
highest-weight vectors of `TauCeti/RepresentationTheory/Spin/Polarization/TypeD/ForkWeights.lean`:
by `TauCeti.basis_mem_spinPlus_iff_basis_erase_mem_spinMinus`, specialized to `ι = Fin n` at
`s = Finset.univ` and `i` the final coordinate `⟨n - 1, _⟩` — the coordinate that `ForkWeights.lean`
erases — the basis vector with every coordinate occupied lies in `S⁺` exactly when the one obtained
from it by erasing that final coordinate lies in `S⁻`. For an arbitrary index type the theorem
erases an arbitrary occupied coordinate, that generality having no fork reading. That equivalence
between two memberships is all it says; which summand each of the two vectors actually lies in is
read off `TauCeti.basis_mem_spinPlus_iff` and `TauCeti.basis_mem_spinMinus_iff`, from the parity
of the number of coordinates.

## Main results

* `TauCeti.basis_mem_spinPlus_iff` and `TauCeti.basis_mem_spinMinus_iff`: **an exterior basis
  vector lies in the half-spin summand selected by the parity of its number of coordinates.**
* `TauCeti.spinWeightSpace_le_spinPlus_iff` and `TauCeti.spinWeightSpace_le_spinMinus_iff`: the
  same statement for the weight line the basis vector spans.
* `TauCeti.spinPlusBasis` and `TauCeti.spinMinusBasis`: the exterior basis vectors of even, and of
  odd, number of coordinates form bases of `S⁺` and of `S⁻`.
* `TauCeti.iSup_spinWeightSpace_even_eq_spinPlus` and
  `TauCeti.iSup_spinWeightSpace_odd_eq_spinMinus`: **each half-spin summand is the sum of the
  weight lines of its parity**, with `TauCeti.iSup_spinWeightSpace_even_le_spinPlus` and
  `TauCeti.iSup_spinWeightSpace_odd_le_spinMinus` the easy inclusions.
* `TauCeti.setOf_spinWeightSpace_ne_bot_and_le_spinPlus_eq_image_spinWeight_even` and
  `TauCeti.setOf_spinWeightSpace_ne_bot_and_le_spinMinus_eq_image_spinWeight_odd`: **the weights
  of a half-spin summand are the sign vectors of the matching parity**, and
  `TauCeti.ncard_setOf_spinWeightSpace_ne_bot_and_le_spinPlus` and
  `TauCeti.ncard_setOf_spinWeightSpace_ne_bot_and_le_spinMinus` count them, `2 ^ (l - 1)` each,
  the `S⁻` count on a nonempty set of coordinates.
* `TauCeti.basis_mem_spinPlus_iff_basis_erase_mem_spinMinus` and
  `TauCeti.basis_mem_spinMinus_iff_basis_erase_mem_spinPlus`: **erasing an occupied coordinate
  flips the summand**, a basis vector lying in `S⁺` exactly when the one obtained from it by
  erasing one of its coordinates lies in `S⁻`, and in `S⁻` exactly when that one lies in `S⁺`.
  Specialized to `ι = Fin n` at `s = Finset.univ` and `i` the final coordinate `⟨n - 1, _⟩`,
  these are the two type-`Dₗ` fork vectors.

## References

* W. Fulton and J. Harris, *Representation Theory: A First Course* (1991), §20.2: the half-spin
  representations `S⁺`, `S⁻` of `𝔰𝔬(2l)` and their weights, the sign vectors of even and of odd
  parity.
* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry* (1989), Chapter I §5.
-/

public section

open CliffordAlgebra

namespace TauCeti

universe u v w

section Parity

variable {K : Type u} [CommRing K]

section Nontrivial

variable [Nontrivial K] {V : Type v} [AddCommGroup V] [Module K V]
  {Q : QuadraticForm K V} (P : SpinPolarizationData Q)
  {ι : Type w} [LinearOrder ι] (b : Module.Basis ι K P.W)

/-- **An exterior basis vector lies in `S⁺` exactly when it has an even number of coordinates.**
The statement itself does not need `2` to be invertible. Where it is — the hypothesis under which
the sign vector `TauCeti.spinWeight` is defined at all — the `+` signs of the weight of this vector
are by definition its coordinates, so the condition also says that its weight has an even number of
`+` signs; read on the weight line that is `TauCeti.spinWeightSpace_le_spinPlus_iff`. -/
theorem basis_mem_spinPlus_iff (s : Finset ι) :
    b.ExteriorAlgebra s ∈ spinPlus Q P ↔ Even s.card := by
  rw [mem_spinPlus, b.exteriorAlgebra_mem_evenOdd_iff s 0, ZMod.natCast_eq_zero_iff_even]

/-- **An exterior basis vector lies in `S⁻` exactly when it has an odd number of coordinates.**
The statement itself does not need `2` to be invertible. Where it is — the hypothesis under which
the sign vector `TauCeti.spinWeight` is defined at all — the `+` signs of the weight of this vector
are by definition its coordinates, so the condition also says that its weight has an odd number of
`+` signs; read on the weight line that is `TauCeti.spinWeightSpace_le_spinMinus_iff`. -/
theorem basis_mem_spinMinus_iff (s : Finset ι) :
    b.ExteriorAlgebra s ∈ spinMinus Q P ↔ Odd s.card := by
  rw [mem_spinMinus, b.exteriorAlgebra_mem_evenOdd_iff s 1, ZMod.natCast_eq_one_iff_odd]

end Nontrivial

section Flip

variable {V : Type v} [AddCommGroup V] [Module K V]
  {Q : QuadraticForm K V} (P : SpinPolarizationData Q)
  {ι : Type w} [LinearOrder ι] (b : Module.Basis ι K P.W)

/-- Over a trivial ring every spinor is `0`, so it lies in every submodule of the spinor module.
This is the degenerate case of the two parity flips below, which is why neither of them needs a
nontriviality hypothesis. -/
private theorem mem_of_subsingleton [Subsingleton K] (x : ExteriorAlgebra K P.W)
    (N : Submodule K (ExteriorAlgebra K P.W)) : x ∈ N := by
  have : Subsingleton (ExteriorAlgebra K P.W) := Module.subsingleton K _
  rw [Subsingleton.elim x 0]
  exact N.zero_mem

/-- **Erasing an occupied coordinate flips the summand.** A basis vector lies in `S⁺` exactly when
the vector obtained from it by erasing one of its coordinates lies in `S⁻`, erasing a coordinate
changing the parity of the number of coordinates. This is the equivalence of the two memberships
only: which of the two summands each vector actually lies in depends on the parity of the number of
coordinates, and is `TauCeti.basis_mem_spinPlus_iff` together with
`TauCeti.basis_mem_spinMinus_iff`. Specialized to `ι = Fin n` at `s = Finset.univ` and `i` the
final coordinate `⟨n - 1, _⟩`, the two vectors are the ones that
`TauCeti/RepresentationTheory/Spin/Polarization/TypeD/ForkWeights.lean` shows to be annihilated by
every positive simple generator, with the type-`Dₗ` fork fundamental weights; at any other `i`, or
over any other index type, the statement is not about that fork. -/
theorem basis_mem_spinPlus_iff_basis_erase_mem_spinMinus {s : Finset ι} {i : ι} (hi : i ∈ s) :
    b.ExteriorAlgebra s ∈ spinPlus Q P ↔ b.ExteriorAlgebra (s.erase i) ∈ spinMinus Q P := by
  rcases subsingleton_or_nontrivial K with _ | _
  · exact ⟨fun _ => mem_of_subsingleton P _ _, fun _ => mem_of_subsingleton P _ _⟩
  have hpos : 1 ≤ s.card := Finset.card_pos.mpr ⟨i, hi⟩
  rw [basis_mem_spinPlus_iff, basis_mem_spinMinus_iff, Finset.card_erase_of_mem hi,
    Nat.even_iff, Nat.odd_iff]
  omega

/-- **Erasing an occupied coordinate flips the summand**, the other half of
`TauCeti.basis_mem_spinPlus_iff_basis_erase_mem_spinMinus`: a basis vector lies in `S⁻` exactly
when the vector obtained from it by erasing one of its coordinates lies in `S⁺`. -/
theorem basis_mem_spinMinus_iff_basis_erase_mem_spinPlus {s : Finset ι} {i : ι} (hi : i ∈ s) :
    b.ExteriorAlgebra s ∈ spinMinus Q P ↔ b.ExteriorAlgebra (s.erase i) ∈ spinPlus Q P := by
  rcases subsingleton_or_nontrivial K with _ | _
  · exact ⟨fun _ => mem_of_subsingleton P _ _, fun _ => mem_of_subsingleton P _ _⟩
  have hpos : 1 ≤ s.card := Finset.card_pos.mpr ⟨i, hi⟩
  rw [basis_mem_spinMinus_iff, basis_mem_spinPlus_iff, Finset.card_erase_of_mem hi,
    Nat.even_iff, Nat.odd_iff]
  omega

end Flip

section Basis

variable {V : Type v} [AddCommGroup V] [Module K V]
  {Q : QuadraticForm K V} (P : SpinPolarizationData Q)
  {ι : Type w} [LinearOrder ι] (b : Module.Basis ι K P.W)

/-- `S⁺` is spanned by the exterior basis vectors with an even number of coordinates. -/
private theorem span_range_exteriorAlgebra_even_eq_spinPlus :
    Submodule.span K (Set.range
        (b.ExteriorAlgebra ∘ Subtype.val : {s : Finset ι // Even s.card} → _)) =
      spinPlus Q P := by
  ext x
  rw [Set.range_comp, Subtype.range_coe_subtype, b.ExteriorAlgebra.mem_span_image,
    Finsupp.support_subset_iff, mem_spinPlus, b.mem_evenOdd_iff_exteriorAlgebra_repr_eq_zero]
  simp [ZMod.natCast_eq_zero_iff_even]

/-- `S⁻` is spanned by the exterior basis vectors with an odd number of coordinates. -/
private theorem span_range_exteriorAlgebra_odd_eq_spinMinus :
    Submodule.span K (Set.range
        (b.ExteriorAlgebra ∘ Subtype.val : {s : Finset ι // Odd s.card} → _)) =
      spinMinus Q P := by
  ext x
  rw [Set.range_comp, Subtype.range_coe_subtype, b.ExteriorAlgebra.mem_span_image,
    Finsupp.support_subset_iff, mem_spinMinus, b.mem_evenOdd_iff_exteriorAlgebra_repr_eq_zero]
  simp [ZMod.natCast_eq_one_iff_odd]

/-- **The exterior basis of `S⁺`.** The exterior basis vectors `e_s` indexed by the sets `s` of an
even number of coordinates form a basis of the even half-spin summand. -/
noncomputable def spinPlusBasis : Module.Basis {s : Finset ι // Even s.card} K (spinPlus Q P) :=
  (Module.Basis.span (b.ExteriorAlgebra.linearIndependent.comp _ Subtype.val_injective)).map
    (LinearEquiv.ofEq _ _ (span_range_exteriorAlgebra_even_eq_spinPlus P b))

/-- The vector of `TauCeti.spinPlusBasis` indexed by `s` is the exterior basis vector `e_s`. -/
@[simp]
theorem coe_spinPlusBasis_apply (s : {s : Finset ι // Even s.card}) :
    (spinPlusBasis P b s : ExteriorAlgebra K P.W) = b.ExteriorAlgebra s := by
  simp [spinPlusBasis, Module.Basis.span_apply]

/-- The coordinates of an element of `S⁺` in `TauCeti.spinPlusBasis` are its exterior
coordinates. -/
@[simp]
theorem spinPlusBasis_repr_apply (x : spinPlus Q P) (s : {s : Finset ι // Even s.card}) :
    (spinPlusBasis P b).repr x s = b.ExteriorAlgebra.repr (x : ExteriorAlgebra K P.W) s := by
  have h : (spinPlusBasis P b).coord s = b.ExteriorAlgebra.coord s ∘ₗ (spinPlus Q P).subtype :=
    (spinPlusBasis P b).ext fun t ↦ by simp [Finsupp.single_apply, Subtype.ext_iff]
  simpa using LinearMap.congr_fun h x

/-- **The exterior basis of `S⁻`.** The exterior basis vectors `e_s` indexed by the sets `s` of an
odd number of coordinates form a basis of the odd half-spin summand. -/
noncomputable def spinMinusBasis : Module.Basis {s : Finset ι // Odd s.card} K (spinMinus Q P) :=
  (Module.Basis.span (b.ExteriorAlgebra.linearIndependent.comp _ Subtype.val_injective)).map
    (LinearEquiv.ofEq _ _ (span_range_exteriorAlgebra_odd_eq_spinMinus P b))

/-- The vector of `TauCeti.spinMinusBasis` indexed by `s` is the exterior basis vector `e_s`. -/
@[simp]
theorem coe_spinMinusBasis_apply (s : {s : Finset ι // Odd s.card}) :
    (spinMinusBasis P b s : ExteriorAlgebra K P.W) = b.ExteriorAlgebra s := by
  simp [spinMinusBasis, Module.Basis.span_apply]

/-- The coordinates of an element of `S⁻` in `TauCeti.spinMinusBasis` are its exterior
coordinates. -/
@[simp]
theorem spinMinusBasis_repr_apply (x : spinMinus Q P) (s : {s : Finset ι // Odd s.card}) :
    (spinMinusBasis P b).repr x s = b.ExteriorAlgebra.repr (x : ExteriorAlgebra K P.W) s := by
  have h : (spinMinusBasis P b).coord s = b.ExteriorAlgebra.coord s ∘ₗ (spinMinus Q P).subtype :=
    (spinMinusBasis P b).ext fun t ↦ by simp [Finsupp.single_apply, Subtype.ext_iff]
  simpa using LinearMap.congr_fun h x

end Basis

end Parity

section WeightSpace

variable {K : Type u} [CommRing K] [Invertible (2 : K)]

section Line

variable [Nontrivial K] {V : Type v}
  [AddCommGroup V] [Module K V] {Q : QuadraticForm K V} (P : SpinPolarizationData Q)
  {ι : Type w} [LinearOrder ι] (b : Module.Basis ι K P.W)

/-- **A weight line lies in `S⁺` exactly when its sign vector has an even number of `+` signs.**
The weight space is the line spanned by an exterior basis vector, so this is
`TauCeti.basis_mem_spinPlus_iff` read on that line. -/
theorem spinWeightSpace_le_spinPlus_iff (s : Finset ι) :
    spinWeightSpace Q P b (spinWeight K s) ≤ spinPlus Q P ↔ Even s.card := by
  rw [spinWeightSpace_spinWeight, Submodule.span_singleton_le_iff_mem, basis_mem_spinPlus_iff]

/-- **A weight line lies in `S⁻` exactly when its sign vector has an odd number of `+` signs.** -/
theorem spinWeightSpace_le_spinMinus_iff (s : Finset ι) :
    spinWeightSpace Q P b (spinWeight K s) ≤ spinMinus Q P ↔ Odd s.card := by
  rw [spinWeightSpace_spinWeight, Submodule.span_singleton_le_iff_mem, basis_mem_spinMinus_iff]

end Line

section Sum

variable {V : Type v}
  [AddCommGroup V] [Module K V] {Q : QuadraticForm K V} (P : SpinPolarizationData Q)
  {ι : Type w} [LinearOrder ι] (b : Module.Basis ι K P.W)

/-- Splitting the exhaustion `TauCeti.iSup_spinWeightSpace_eq_top` by the parity of the index set:
the two parities of weight line already span the whole spinor module. -/
private theorem sup_iSup_spinWeightSpace_parity_eq_top :
    (⨆ (s : Finset ι) (_ : Even s.card), spinWeightSpace Q P b (spinWeight K s)) ⊔
        ⨆ (s : Finset ι) (_ : Odd s.card), spinWeightSpace Q P b (spinWeight K s) = ⊤ := by
  rw [eq_top_iff, ← iSup_spinWeightSpace_eq_top P b]
  refine iSup_le fun s => ?_
  rcases Nat.even_or_odd s.card with hs | hs
  · exact le_sup_of_le_left (le_iSup_of_le s (le_iSup_of_le hs le_rfl))
  · exact le_sup_of_le_right (le_iSup_of_le s (le_iSup_of_le hs le_rfl))

/-- The sum of the weight lines of even parity is contained in `S⁺`. -/
theorem iSup_spinWeightSpace_even_le_spinPlus :
    (⨆ (s : Finset ι) (_ : Even s.card), spinWeightSpace Q P b (spinWeight K s)) ≤
      spinPlus Q P := by
  refine iSup_le fun s => iSup_le fun hs => ?_
  rw [spinWeightSpace_spinWeight, Submodule.span_singleton_le_iff_mem, mem_spinPlus]
  have hcard := b.exteriorAlgebra_mem_evenOdd_card s
  rwa [ZMod.natCast_eq_zero_iff_even.mpr hs] at hcard

/-- The sum of the weight lines of odd parity is contained in `S⁻`. -/
theorem iSup_spinWeightSpace_odd_le_spinMinus :
    (⨆ (s : Finset ι) (_ : Odd s.card), spinWeightSpace Q P b (spinWeight K s)) ≤
      spinMinus Q P := by
  refine iSup_le fun s => iSup_le fun hs => ?_
  rw [spinWeightSpace_spinWeight, Submodule.span_singleton_le_iff_mem, mem_spinMinus]
  have hcard := b.exteriorAlgebra_mem_evenOdd_card s
  rwa [ZMod.natCast_eq_one_iff_odd.mpr hs] at hcard

/-- **`S⁺` is the sum of the weight lines of even parity.** -/
theorem iSup_spinWeightSpace_even_eq_spinPlus :
    (⨆ (s : Finset ι) (_ : Even s.card), spinWeightSpace Q P b (spinWeight K s)) =
      spinPlus Q P := by
  refine eq_of_le_of_inf_le_of_le_sup
    (z := ⨆ (s : Finset ι) (_ : Odd s.card), spinWeightSpace Q P b (spinWeight K s))
    (iSup_spinWeightSpace_even_le_spinPlus P b) ?_ ?_
  · refine le_trans (le_trans (inf_le_inf le_rfl (iSup_spinWeightSpace_odd_le_spinMinus P b))
      (isCompl_spinPlus_spinMinus P).inf_eq_bot.le) bot_le
  · rw [sup_iSup_spinWeightSpace_parity_eq_top P b]
    exact le_top

/-- **`S⁻` is the sum of the weight lines of odd parity**, the other half of
`TauCeti.iSup_spinWeightSpace_even_eq_spinPlus`. -/
theorem iSup_spinWeightSpace_odd_eq_spinMinus :
    (⨆ (s : Finset ι) (_ : Odd s.card), spinWeightSpace Q P b (spinWeight K s)) =
      spinMinus Q P := by
  refine eq_of_le_of_inf_le_of_le_sup
    (z := ⨆ (s : Finset ι) (_ : Even s.card), spinWeightSpace Q P b (spinWeight K s))
    (iSup_spinWeightSpace_odd_le_spinMinus P b) ?_ ?_
  · refine le_trans (le_trans (inf_le_inf le_rfl (iSup_spinWeightSpace_even_le_spinPlus P b))
      (isCompl_spinPlus_spinMinus P).symm.inf_eq_bot.le) bot_le
  · rw [sup_comm, sup_iSup_spinWeightSpace_parity_eq_top P b]
    exact le_top

end Sum

section Weights

variable [Nontrivial K] {V : Type v}
  [AddCommGroup V] [Module K V] {Q : QuadraticForm K V} (P : SpinPolarizationData Q)
  {ι : Type w} [LinearOrder ι] (b : Module.Basis ι K P.W) [NoZeroDivisors K]

/-- **The weights of `S⁺` are exactly the sign vectors with an even number of `+` signs.** A tuple
of eigenvalues counts as a weight of `S⁺` when its weight space is nonzero and contained in `S⁺`;
the nonvanishing clause is what rules out the tuples that occur nowhere, whose weight space is `⊥`
and so vacuously contained in both summands. -/
theorem setOf_spinWeightSpace_ne_bot_and_le_spinPlus_eq_image_spinWeight_even :
    {χ : ι → K | spinWeightSpace Q P b χ ≠ ⊥ ∧ spinWeightSpace Q P b χ ≤ spinPlus Q P} =
      spinWeight K '' {s : Finset ι | Even s.card} := by
  ext χ
  constructor
  · rintro ⟨hne, hle⟩
    obtain ⟨s, rfl⟩ := (spinWeightSpace_ne_bot_iff P b).mp hne
    exact ⟨s, (spinWeightSpace_le_spinPlus_iff P b s).mp hle, rfl⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨(spinWeightSpace_ne_bot_iff P b).mpr ⟨s, rfl⟩,
      (spinWeightSpace_le_spinPlus_iff P b s).mpr hs⟩

/-- **The weights of `S⁻` are exactly the sign vectors with an odd number of `+` signs.** -/
theorem setOf_spinWeightSpace_ne_bot_and_le_spinMinus_eq_image_spinWeight_odd :
    {χ : ι → K | spinWeightSpace Q P b χ ≠ ⊥ ∧ spinWeightSpace Q P b χ ≤ spinMinus Q P} =
      spinWeight K '' {s : Finset ι | Odd s.card} := by
  ext χ
  constructor
  · rintro ⟨hne, hle⟩
    obtain ⟨s, rfl⟩ := (spinWeightSpace_ne_bot_iff P b).mp hne
    exact ⟨s, (spinWeightSpace_le_spinMinus_iff P b s).mp hle, rfl⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨(spinWeightSpace_ne_bot_iff P b).mpr ⟨s, rfl⟩,
      (spinWeightSpace_le_spinMinus_iff P b s).mpr hs⟩

/-- **`S⁺` carries `2 ^ (l - 1)` weights** on `l` coordinates: for `l > 0` half the `2 ^ l`
weights of the spinor module, the other half being those of `S⁻`
(`TauCeti.ncard_setOf_spinWeightSpace_ne_bot_and_le_spinMinus`); on no coordinates at all it is no
half but the one weight the whole spinor module has, the empty sign vector being even, and
`2 ^ (0 - 1) = 1` counts it. Over a field and on nonempty coordinates this is the dimension
`TauCeti.finrank_spinPlus` of `S⁺`, as it must be, each weight space being a line. -/
theorem ncard_setOf_spinWeightSpace_ne_bot_and_le_spinPlus [Finite ι] :
    {χ : ι → K | spinWeightSpace Q P b χ ≠ ⊥ ∧
        spinWeightSpace Q P b χ ≤ spinPlus Q P}.ncard = 2 ^ (Nat.card ι - 1) := by
  rw [setOf_spinWeightSpace_ne_bot_and_le_spinPlus_eq_image_spinWeight_even P b,
    ncard_image_spinWeight_even]

/-- **`S⁻` carries `2 ^ (l - 1)` weights**, matching `TauCeti.finrank_spinMinus` over a field.
Unlike its `S⁺` counterpart this asks the coordinates to be nonempty, there being no weight at all
of odd parity on none. -/
theorem ncard_setOf_spinWeightSpace_ne_bot_and_le_spinMinus [Finite ι] [Nonempty ι] :
    {χ : ι → K | spinWeightSpace Q P b χ ≠ ⊥ ∧
        spinWeightSpace Q P b χ ≤ spinMinus Q P}.ncard = 2 ^ (Nat.card ι - 1) := by
  rw [setOf_spinWeightSpace_ne_bot_and_le_spinMinus_eq_image_spinWeight_odd P b,
    ncard_image_spinWeight_odd]

end Weights

end WeightSpace

end TauCeti
