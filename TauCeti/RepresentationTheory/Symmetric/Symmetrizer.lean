/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
public import Mathlib.GroupTheory.GroupAction.FixingSubgroup
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RingTheory.HopfAlgebra.Convolution
public import TauCeti.Algebra.MonoidAlgebra.Antipode
public import TauCeti.Combinatorics.Young.StandardTableau.Reading
public import TauCeti.RepresentationTheory.SubgroupCharSum
public import TauCeti.RepresentationTheory.Symmetric.RowColumnSubgroup
public import TauCeti.RepresentationTheory.Symmetric.SignCharacter

/-!
# Young symmetrizers

For a Young tableau `t`, this file defines the row symmetrizer `a_t`, the column
antisymmetrizer `b_t`, and the Young symmetrizer `c_t = a_t b_t` in the group algebra of the
symmetric group on the entries of `t` over any commutative ring.

The defining coefficient formulas are accompanied by the translation laws that characterize
the two factors: the row group fixes `a_t`, while the column group acts on `b_t` through the
sign character.  In particular, each factor squares to its subgroup order times itself.
Both factors are instances of a single construction: the character sum
`∑_{h ∈ H} χ(h) h` of a multiplicative character over a finite subgroup,
`TauCeti.subgroupCharSum`.  The row symmetrizer is the trivial character over the row group and
the column antisymmetrizer is the sign character over the column group, so the coefficient
formula, the two translation laws, the square, and the values on a trivial or full subgroup are
read off from that shared API instead of being proved once for each factor.
Both factors are also fixed by the antipode `σ ↦ σ⁻¹` of the group algebra, which therefore
reverses the Young symmetrizer to `b_t a_t` (`TauCeti.YoungTableau.antipode_youngSymmetrizer`);
this is the element by which `c_t` acts on a module made a right module through `σ ↦ σ⁻¹`.
These are the elementary inputs to the essential-idempotence theorem for `c_t` and the
construction of Specht modules.  The two extreme shapes are also evaluated here: a trivial row or
column group collapses the corresponding factor to `1`, so on a shape with at most one row the
whole group fixes `c_t`, and on a shape with at most one column it scales `c_t` by the sign.  The
same two degeneracies evaluate the transported symmetrizer `youngSymmetrizerOver` outright, as the
full symmetrization `∑_σ σ` and the full antisymmetrization `∑_σ sgn(σ) σ` of the group algebra.
Finally, `b_t` acting on an arbitrary representation is unfolded into the signed sum over the
column group, which is how every downstream computation with the operator `b_t` begins.

The file closes with a third signed sum at the sign character,
`TauCeti.antisymmetrizerOn R X`: the sum `∑ sgn(σ) σ`, over any commutative ring `R`, over the
permutations of an arbitrary type fixing everything outside a finite set `X`.  It is `b_t` with
the column group replaced by the pointwise fixing subgroup of the complement of `X`, so it shares
the coefficient formula, the translation law and the vanishing criterion with `b_t`, and it is the
element the Garnir relations of `TauCeti/RepresentationTheory/Symmetric/Specht/Garnir.lean` are
stated for.  Nothing about it refers to a tableau, only to the sign character
`TauCeti.signLinearCharacter`.

For a partition `μ` of `d`, `Nat.Partition.youngSymmetrizer` is the transported Young symmetrizer
of the row-superstandard tableau of the diagram of `μ`, with the labels of the diagram identified
with `Fin d`: the partition-indexed element `c_μ ∈ k[S_d]`.

The elementary symmetrizers and their coefficient, translation, and relabeling identities are
valid over any commutative ring. Their coefficients are integral sums of signs, so mapping
coefficients preserves `c_t` (`TauCeti.YoungTableau.mapRingHom_youngSymmetrizer`).
Nonvanishing of `c_t` needs only a nontrivial coefficient ring. The separate transport
`youngSymmetrizerOver` starts from the rational specialization and also permits noncommutative
target `ℚ`-algebras. The direct construction `youngSymmetrizer` needs no `ℚ`-algebra structure.

## References

* [G. D. James, *The Representation Theory of the Symmetric Groups*][james1978], Chapter 2.
-/

public section

namespace TauCeti

open scoped BigOperators

namespace YoungTableau

variable {R : Type*} [CommRing R] {μ : YoungDiagram}

noncomputable section

/-- Classical decidability of membership in the row group, used to form its finite sum. -/
local instance decidablePredMemRowSubgroup (t : YoungTableau μ) :
    DecidablePred (· ∈ rowSubgroup t) :=
  Classical.decPred _

/-- Classical decidability of membership in the column group, used to form its finite sum. -/
local instance decidablePredMemColSubgroup (t : YoungTableau μ) :
    DecidablePred (· ∈ colSubgroup t) :=
  Classical.decPred _

/-- The **row symmetrizer** `a_t`, the sum of the permutations preserving the rows of `t`. -/
def rowSymmetrizer (t : YoungTableau μ) :
    MonoidAlgebra R (Equiv.Perm (Fin μ.card)) :=
  ∑ p : rowSubgroup t, MonoidAlgebra.of R (Equiv.Perm (Fin μ.card)) p

/-- The **column antisymmetrizer** `b_t`, the signed sum of the permutations preserving the
columns of `t`. -/
def columnAntisymmetrizer (t : YoungTableau μ) :
    MonoidAlgebra R (Equiv.Perm (Fin μ.card)) :=
  ∑ q : colSubgroup t,
    ((Equiv.Perm.sign (q : Equiv.Perm (Fin μ.card)) : ℤ) : R) •
      MonoidAlgebra.of R (Equiv.Perm (Fin μ.card)) q

/-- The **Young symmetrizer** of `t`, with the convention `c_t = a_t b_t`. On a left module it
acts by column-antisymmetrization followed by row-symmetrization. -/
def youngSymmetrizer (t : YoungTableau μ) :
    MonoidAlgebra R (Equiv.Perm (Fin μ.card)) :=
  rowSymmetrizer (R := R) t * columnAntisymmetrizer (R := R) t

/-- The row symmetrizer is the sum of the basis elements indexed by the row group. -/
theorem rowSymmetrizer_def (t : YoungTableau μ) :
    rowSymmetrizer (R := R) t =
      ∑ p : rowSubgroup t, MonoidAlgebra.of R (Equiv.Perm (Fin μ.card)) p :=
  (rfl)

/-- The column antisymmetrizer is the sign-weighted sum of the basis elements indexed by the
column group. -/
theorem columnAntisymmetrizer_def (t : YoungTableau μ) :
    columnAntisymmetrizer (R := R) t =
      ∑ q : colSubgroup t,
        ((Equiv.Perm.sign (q : Equiv.Perm (Fin μ.card)) : ℤ) : R) •
          MonoidAlgebra.of R (Equiv.Perm (Fin μ.card)) q :=
  (rfl)

/-- The Young symmetrizer is the product `c_t = a_t b_t`. -/
theorem youngSymmetrizer_def (t : YoungTableau μ) :
    youngSymmetrizer (R := R) t = rowSymmetrizer (R := R) t * columnAntisymmetrizer (R := R) t :=
  (rfl)

/-- Mapping the coefficients of a Young symmetrizer gives the Young symmetrizer of the same
tableau over the target ring. -/
@[simp]
theorem mapRingHom_youngSymmetrizer {S : Type*} [CommRing S] (f : R →+* S)
    (t : YoungTableau μ) :
    MonoidAlgebra.mapRingHom _ f (youngSymmetrizer t) = youngSymmetrizer (R := S) t := by
  simp only [youngSymmetrizer_def, rowSymmetrizer_def, columnAntisymmetrizer_def, map_mul,
    map_sum, Int.cast_smul_eq_zsmul, map_zsmul, MonoidAlgebra.of_apply,
    MonoidAlgebra.mapRingHom_single, map_one]

/-- The row symmetrizer is the character sum of the trivial character over the row group. -/
theorem rowSymmetrizer_eq_subgroupCharSum (t : YoungTableau μ) :
    rowSymmetrizer (R := R) t = subgroupCharSum 1 (rowSubgroup t) := by
  rw [rowSymmetrizer_def, subgroupCharSum_def]
  simp

/-- The column antisymmetrizer is the character sum of the sign character over the column
group. -/
theorem columnAntisymmetrizer_eq_subgroupCharSum (t : YoungTableau μ) :
    columnAntisymmetrizer (R := R) t =
      subgroupCharSum ((Units.coeHom R).comp (signLinearCharacter R (Fin μ.card)))
        (colSubgroup t) := by
  rw [columnAntisymmetrizer_def, subgroupCharSum_def]
  simp

/-- The antipode `σ ↦ σ⁻¹` of the group algebra fixes the row symmetrizer, since the row group is
closed under inversion. -/
@[simp]
theorem antipode_rowSymmetrizer (t : YoungTableau μ) :
    HopfAlgebra.antipode R (rowSymmetrizer (R := R) t) = rowSymmetrizer t := by
  rw [rowSymmetrizer_eq_subgroupCharSum]
  exact antipode_subgroupCharSum _ _ fun _ _ => by simp

/-- The antipode `σ ↦ σ⁻¹` of the group algebra fixes the column antisymmetrizer, since the
column group is closed under inversion and `sgn(σ⁻¹) = sgn(σ)`. -/
@[simp]
theorem antipode_columnAntisymmetrizer (t : YoungTableau μ) :
    HopfAlgebra.antipode R (columnAntisymmetrizer (R := R) t) = columnAntisymmetrizer t := by
  rw [columnAntisymmetrizer_eq_subgroupCharSum]
  exact antipode_subgroupCharSum _ _ fun _ _ => by
    simp only [MonoidHom.coe_comp, Function.comp_apply, Units.coeHom_apply,
      coe_signLinearCharacter_apply, Equiv.Perm.sign_inv]

/-- **The antipode reverses the Young symmetrizer**: `S(a_t b_t) = b_t a_t`. -/
@[simp]
theorem antipode_youngSymmetrizer (t : YoungTableau μ) :
    HopfAlgebra.antipode R (youngSymmetrizer (R := R) t) =
      columnAntisymmetrizer t * rowSymmetrizer t := by
  rw [youngSymmetrizer_def, HopfAlgebra.antipode_mul_antidistrib, antipode_rowSymmetrizer,
    antipode_columnAntisymmetrizer]

/-- The coefficient of a permutation in the row symmetrizer is its row-group indicator. -/
@[simp]
theorem rowSymmetrizer_coeff (t : YoungTableau μ) (σ : Equiv.Perm (Fin μ.card)) :
    (rowSymmetrizer (R := R) t).coeff σ = if σ ∈ rowSubgroup t then 1 else 0 := by
  rw [rowSymmetrizer_eq_subgroupCharSum, subgroupCharSum_coeff]
  simp

/-- The coefficient of a permutation in the column antisymmetrizer is its sign on the column
group and zero off that group. -/
@[simp]
theorem columnAntisymmetrizer_coeff (t : YoungTableau μ) (σ : Equiv.Perm (Fin μ.card)) :
    (columnAntisymmetrizer (R := R) t).coeff σ =
      if σ ∈ colSubgroup t then ((Equiv.Perm.sign σ : ℤ) : R) else 0 := by
  rw [columnAntisymmetrizer_eq_subgroupCharSum, subgroupCharSum_coeff]
  simp

/-- Left multiplication by a member of the row group fixes the row symmetrizer. -/
@[simp]
theorem mul_rowSymmetrizer_left (t : YoungTableau μ) (p : rowSubgroup t) :
    MonoidAlgebra.single (p : Equiv.Perm (Fin μ.card)) 1 * rowSymmetrizer (R := R) t =
      rowSymmetrizer (R := R) t := by
  rw [rowSymmetrizer_eq_subgroupCharSum, single_mul_subgroupCharSum]
  simp

/-- Right multiplication by a member of the row group fixes the row symmetrizer. -/
@[simp]
theorem mul_rowSymmetrizer_right (t : YoungTableau μ) (p : rowSubgroup t) :
    rowSymmetrizer (R := R) t * MonoidAlgebra.single (p : Equiv.Perm (Fin μ.card)) 1 =
      rowSymmetrizer (R := R) t := by
  rw [rowSymmetrizer_eq_subgroupCharSum, subgroupCharSum_mul_single]
  simp

/-- Left multiplication by a member of the column group scales the column antisymmetrizer by
the sign of that member. -/
@[simp]
theorem mul_columnAntisymmetrizer_left (t : YoungTableau μ) (q : colSubgroup t) :
    MonoidAlgebra.single (q : Equiv.Perm (Fin μ.card)) 1 * columnAntisymmetrizer (R := R) t =
      ((Equiv.Perm.sign (q : Equiv.Perm (Fin μ.card)) : ℤ) : R) •
        columnAntisymmetrizer (R := R) t := by
  rw [columnAntisymmetrizer_eq_subgroupCharSum, single_mul_subgroupCharSum]
  simp only [MonoidHom.coe_comp, Function.comp_apply, Units.coeHom_apply,
    coe_signLinearCharacter_apply, Equiv.Perm.sign_inv]

/-- Right multiplication by a member of the column group scales the column antisymmetrizer by
the sign of that member. -/
@[simp]
theorem mul_columnAntisymmetrizer_right (t : YoungTableau μ) (q : colSubgroup t) :
    columnAntisymmetrizer (R := R) t * MonoidAlgebra.single (q : Equiv.Perm (Fin μ.card)) 1 =
      ((Equiv.Perm.sign (q : Equiv.Perm (Fin μ.card)) : ℤ) : R) •
        columnAntisymmetrizer (R := R) t := by
  rw [columnAntisymmetrizer_eq_subgroupCharSum, subgroupCharSum_mul_single]
  simp only [MonoidHom.coe_comp, Function.comp_apply, Units.coeHom_apply,
    coe_signLinearCharacter_apply, Equiv.Perm.sign_inv]

/-- The row symmetrizer squares to the order of the row group times itself. -/
@[simp]
theorem rowSymmetrizer_sq (t : YoungTableau μ) :
    rowSymmetrizer (R := R) t * rowSymmetrizer (R := R) t =
      Nat.card (rowSubgroup t) • rowSymmetrizer (R := R) t := by
  rw [rowSymmetrizer_eq_subgroupCharSum, subgroupCharSum_mul_self]

/-- The column antisymmetrizer squares to the order of the column group times itself. -/
@[simp]
theorem columnAntisymmetrizer_sq (t : YoungTableau μ) :
    columnAntisymmetrizer (R := R) t * columnAntisymmetrizer (R := R) t =
      Nat.card (colSubgroup t) • columnAntisymmetrizer (R := R) t := by
  rw [columnAntisymmetrizer_eq_subgroupCharSum, subgroupCharSum_mul_self]

/-- The row group fixes the Young symmetrizer on the left. -/
@[simp]
theorem mul_youngSymmetrizer_left (t : YoungTableau μ) (p : rowSubgroup t) :
    MonoidAlgebra.single (p : Equiv.Perm (Fin μ.card)) 1 * youngSymmetrizer (R := R) t =
      youngSymmetrizer (R := R) t := by
  rw [youngSymmetrizer_def, ← mul_assoc, mul_rowSymmetrizer_left]

/-- The column group acts on the Young symmetrizer on the right through its sign character. -/
@[simp]
theorem mul_youngSymmetrizer_right (t : YoungTableau μ) (q : colSubgroup t) :
    youngSymmetrizer (R := R) t * MonoidAlgebra.single (q : Equiv.Perm (Fin μ.card)) 1 =
      ((Equiv.Perm.sign (q : Equiv.Perm (Fin μ.card)) : ℤ) : R) •
        youngSymmetrizer (R := R) t := by
  rw [youngSymmetrizer_def, mul_assoc, mul_columnAntisymmetrizer_right, mul_smul_comm]

/-- The coefficient of the identity permutation in a Young symmetrizer is one. -/
@[simp]
theorem youngSymmetrizer_coeff_one (t : YoungTableau μ) :
    (youngSymmetrizer (R := R) t).coeff 1 = 1 := by
  rw [youngSymmetrizer_def, rowSymmetrizer_def, columnAntisymmetrizer_def,
    Finset.sum_mul]
  simp only [Finset.mul_sum, MonoidAlgebra.coeff_sum, MonoidAlgebra.of_apply]
  simp only [sum_apply, MonoidAlgebra.coeff_single_mul_apply,
    MonoidAlgebra.coeff_smul_apply, MonoidAlgebra.coeff_single,
    Finsupp.single_apply, one_mul]
  have heq (p : rowSubgroup t) (q : colSubgroup t) :
      (p : Equiv.Perm (Fin μ.card))⁻¹ * 1 =
          (q : Equiv.Perm (Fin μ.card)) ↔ p = 1 ∧ q = 1 := by
    refine ⟨fun h ↦ ?_, ?_⟩
    · have hpq := Subgroup.disjoint_iff_mul_eq_one.mp
        (disjoint_rowSubgroup_colSubgroup t) p.property q.property (by simp [← h])
      exact ⟨Subtype.ext hpq.1, Subtype.ext hpq.2⟩
    · rintro ⟨rfl, rfl⟩
      simp
  simp_rw [heq]
  rw [Finset.sum_eq_single (1 : rowSubgroup t)]
  · rw [Finset.sum_eq_single (1 : colSubgroup t)]
    · simp
    · intro q _ hq
      simp [hq]
    · simp
  · exact fun p _ hp => by simp [hp]
  · simp

/-- The coefficient of a row-group permutation in a Young symmetrizer is one: the row group
translates `c_t` to itself, so all of its coefficients on the row group agree with the
coefficient at the identity. -/
theorem youngSymmetrizer_coeff_eq_one_of_mem_rowSubgroup (t : YoungTableau μ)
    {p : Equiv.Perm (Fin μ.card)} (hp : p ∈ rowSubgroup t) :
    (youngSymmetrizer (R := R) t).coeff p = 1 := by
  have h := congrArg (fun x => MonoidAlgebra.coeff x p) (mul_youngSymmetrizer_left (R := R) t
    ⟨p, hp⟩)
  simpa using h.symm

/-- A Young symmetrizer is nonzero. -/
@[simp]
theorem youngSymmetrizer_ne_zero [Nontrivial R] (t : YoungTableau μ) :
    youngSymmetrizer (R := R) t ≠ 0 := by
  intro h
  have := congrArg (fun x =>
    x.coeff (1 : Equiv.Perm (Fin μ.card))) h
  simp at this

/-! ### The symmetrizers of an extreme shape -/

/-- A trivial row group leaves the row symmetrizer as the empty symmetrization, `1`. -/
theorem rowSymmetrizer_eq_one (t : YoungTableau μ) (h : rowSubgroup t = ⊥) :
    rowSymmetrizer (R := R) t = 1 := by
  rw [rowSymmetrizer_eq_subgroupCharSum, subgroupCharSum_eq_one _ _ h]

/-- A trivial column group leaves the column antisymmetrizer as the empty antisymmetrization,
`1`. -/
theorem columnAntisymmetrizer_eq_one (t : YoungTableau μ) (h : colSubgroup t = ⊥) :
    columnAntisymmetrizer (R := R) t = 1 := by
  rw [columnAntisymmetrizer_eq_subgroupCharSum, subgroupCharSum_eq_one _ _ h]

/-- With a trivial column group the Young symmetrizer is the row symmetrizer. -/
theorem youngSymmetrizer_eq_rowSymmetrizer (t : YoungTableau μ) (h : colSubgroup t = ⊥) :
    youngSymmetrizer (R := R) t = rowSymmetrizer (R := R) t := by
  rw [youngSymmetrizer_def, columnAntisymmetrizer_eq_one t h, mul_one]

/-- With a trivial row group the Young symmetrizer is the column antisymmetrizer. -/
theorem youngSymmetrizer_eq_columnAntisymmetrizer (t : YoungTableau μ) (h : rowSubgroup t = ⊥) :
    youngSymmetrizer (R := R) t = columnAntisymmetrizer (R := R) t := by
  rw [youngSymmetrizer_def, rowSymmetrizer_eq_one t h, one_mul]

/-- On a shape with at most one row every group element fixes the Young symmetrizer. -/
theorem single_mul_youngSymmetrizer_of_rowSubgroup_eq_top (t : YoungTableau μ)
    (h : rowSubgroup t = ⊤) (g : Equiv.Perm (Fin μ.card)) :
    MonoidAlgebra.single g (1 : R) * youngSymmetrizer (R := R) t = youngSymmetrizer (R := R) t :=
  mul_youngSymmetrizer_left t ⟨g, by rw [h]; exact Subgroup.mem_top g⟩

/-- On a shape with at most one column every group element scales the Young symmetrizer by its
sign. -/
theorem single_mul_youngSymmetrizer_of_colSubgroup_eq_top (t : YoungTableau μ)
    (h : colSubgroup t = ⊤) (g : Equiv.Perm (Fin μ.card)) :
    MonoidAlgebra.single g (1 : R) * youngSymmetrizer (R := R) t =
      ((Equiv.Perm.sign g : ℤ) : R) • youngSymmetrizer (R := R) t := by
  rw [youngSymmetrizer_eq_columnAntisymmetrizer t (rowSubgroup_eq_bot_of_colSubgroup_eq_top t h)]
  exact mul_columnAntisymmetrizer_left t ⟨g, by rw [h]; exact Subgroup.mem_top g⟩

/-! ### The column antisymmetrizer as an operator -/

/-- The column antisymmetrizer of `t` acts on any representation as the signed sum of the
permutations in the column group of `t`. -/
theorem asAlgebraHom_columnAntisymmetrizer_apply {V : Type*} [AddCommGroup V] [Module R V]
    (ρ : Representation R (Equiv.Perm (Fin μ.card)) V) (t : YoungTableau μ) (v : V) :
    ρ.asAlgebraHom (columnAntisymmetrizer (R := R) t) v =
      ∑ q : colSubgroup t,
        ((Equiv.Perm.sign (q : Equiv.Perm (Fin μ.card)) : ℤ) : R) • ρ q v := by
  rw [columnAntisymmetrizer_eq_subgroupCharSum, asAlgebraHom_subgroupCharSum_apply]
  simp

section Transport

variable (k : Type*) [Semiring k] [Algebra ℚ k]

/-- The Young symmetrizer `c_t` with the coefficients of its rational form transported into a
`ℚ`-algebra `k`, so that it can act on a `k`-module. The algebra `k` need not be commutative.

This transport uses the rational specialization as its source. The direct
`youngSymmetrizer` construction is available over every commutative ring without an
`ℚ`-algebra hypothesis. -/
def youngSymmetrizerOver (t : YoungTableau μ) :
    MonoidAlgebra k (Equiv.Perm (Fin μ.card)) :=
  MonoidAlgebra.mapAlgHom _ (Algebra.ofId ℚ k) (youngSymmetrizer t)

/-- The transport of a Young symmetrizer applies the structure map of the algebra to every
coefficient. -/
theorem youngSymmetrizerOver_def (t : YoungTableau μ) :
    youngSymmetrizerOver k t =
      MonoidAlgebra.mapAlgHom _ (Algebra.ofId ℚ k) (youngSymmetrizer t) :=
  (rfl)

/-- The coefficients of the transported Young symmetrizer are the images of the rational
coefficients. -/
@[simp]
theorem youngSymmetrizerOver_coeff (t : YoungTableau μ) (σ : Equiv.Perm (Fin μ.card)) :
    (youngSymmetrizerOver k t).coeff σ = algebraMap ℚ k ((youngSymmetrizer t).coeff σ) := by
  rw [youngSymmetrizerOver_def, MonoidAlgebra.coeff_mapAlgHom, Algebra.ofId_apply]

/-- **The column group acts on the transported Young symmetrizer through its sign character.**
The sign acts as a rational scalar, using the `ℚ`-algebra structure of `k`. -/
@[simp]
theorem mul_youngSymmetrizerOver_right (t : YoungTableau μ) (q : colSubgroup t) :
    youngSymmetrizerOver k t * MonoidAlgebra.single (q : Equiv.Perm (Fin μ.card)) 1 =
      ((Equiv.Perm.sign (q : Equiv.Perm (Fin μ.card)) : ℤ) : ℚ) • youngSymmetrizerOver k t := by
  have h := congrArg (MonoidAlgebra.mapAlgHom (Equiv.Perm (Fin μ.card)) (Algebra.ofId ℚ k))
    (mul_youngSymmetrizer_right t q)
  rw [map_mul, MonoidAlgebra.mapAlgHom_single, map_one, map_smul] at h
  rwa [youngSymmetrizerOver_def]

/-- **The Young symmetrizer of a shape with at most one row is the full symmetrization**
`∑_σ σ`: the row group is everything and the column group is trivial. -/
theorem youngSymmetrizerOver_eq_sum_of_rowSubgroup_eq_top (t : YoungTableau μ)
    (h : rowSubgroup t = ⊤) :
    youngSymmetrizerOver k t =
      ∑ σ : Equiv.Perm (Fin μ.card), MonoidAlgebra.of k (Equiv.Perm (Fin μ.card)) σ := by
  rw [youngSymmetrizerOver_def,
    youngSymmetrizer_eq_rowSymmetrizer t (colSubgroup_eq_bot_of_rowSubgroup_eq_top t h),
    rowSymmetrizer_eq_subgroupCharSum, subgroupCharSum_eq_sum_of_eq_top _ _ h, map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [MonoidHom.one_apply, one_smul, MonoidAlgebra.of_apply, MonoidAlgebra.mapAlgHom_single,
    map_one, MonoidAlgebra.of_apply]

end Transport

section TransportRing

-- The signed sum below uses the target ring's `ℤ`-action.
variable (k : Type*) [Ring k] [Algebra ℚ k]

/-- **The Young symmetrizer of a shape with at most one column is the full antisymmetrization**
`∑_σ sgn(σ) σ`: the column group is everything and the row group is trivial. -/
theorem youngSymmetrizerOver_eq_sum_of_colSubgroup_eq_top (t : YoungTableau μ)
    (h : colSubgroup t = ⊤) :
    youngSymmetrizerOver k t =
      ∑ σ : Equiv.Perm (Fin μ.card),
        (Equiv.Perm.sign σ : ℤ) • MonoidAlgebra.of k (Equiv.Perm (Fin μ.card)) σ := by
  rw [youngSymmetrizerOver_def,
    youngSymmetrizer_eq_columnAntisymmetrizer t (rowSubgroup_eq_bot_of_colSubgroup_eq_top t h),
    columnAntisymmetrizer_eq_subgroupCharSum, subgroupCharSum_eq_sum_of_eq_top _ _ h, map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [MonoidHom.coe_comp, Function.comp_apply, Units.coeHom_apply,
    coe_signLinearCharacter_apply]
  rw [Int.cast_smul_eq_zsmul ℚ, map_zsmul, MonoidAlgebra.of_apply,
    MonoidAlgebra.mapAlgHom_single, map_one, MonoidAlgebra.of_apply]

end TransportRing

end

end YoungTableau

/-! ## The antisymmetrizer of a set of points

The signed sum over the permutations supported in a finite set is the character sum of the sign
character over the pointwise fixing subgroup of the complement.  Nothing below refers to a
tableau, only to `TauCeti.signLinearCharacter`. -/

section AntisymmetrizerOn

variable (R : Type*) [CommRing R] {α : Type*} [DecidableEq α] [Fintype α]

/-- Classical decidability of membership in the subgroup of permutations fixing everything outside
a finite set, used to form its finite sum. -/
noncomputable local instance decidablePredMemFixingSubgroupCompl (X : Finset α) :
    DecidablePred (· ∈ fixingSubgroup (Equiv.Perm α) ((X : Set α)ᶜ)) :=
  Classical.decPred _

/-- The **antisymmetrizer** of a finite set `X` of points: the signed sum `∑ sgn(σ) σ`, in the
group algebra of `Equiv.Perm α` over a commutative ring `R`, over the permutations `σ` fixing every
point outside `X`.

For `X` the labels lying in one column of a Young tableau this is the factor of that tableau's
column antisymmetrizer belonging to that column; the relations it satisfies on the polytabloids of
a tableau are the Garnir relations. -/
noncomputable def antisymmetrizerOn (X : Finset α) : MonoidAlgebra R (Equiv.Perm α) :=
  subgroupCharSum ((Units.coeHom R).comp (signLinearCharacter R α))
    (fixingSubgroup (Equiv.Perm α) ((X : Set α)ᶜ))

/-- Unfolding `TauCeti.antisymmetrizerOn X`: the signed sum over the subgroup of permutations
fixing every point outside `X`. -/
theorem antisymmetrizerOn_def (X : Finset α) :
    antisymmetrizerOn R X =
      subgroupCharSum ((Units.coeHom R).comp (signLinearCharacter R α))
        (fixingSubgroup (Equiv.Perm α) ((X : Set α)ᶜ)) :=
  (rfl)

variable {R}

omit [DecidableEq α] [Fintype α] in
/-- A permutation fixing every point outside `X` belongs to the subgroup the antisymmetrizer of
`X` is summed over. -/
private theorem mem_fixingSubgroup_compl_of_forall_notMem {X : Finset α} {σ : Equiv.Perm α}
    (hσ : ∀ k ∉ X, σ k = k) : σ ∈ fixingSubgroup (Equiv.Perm α) ((X : Set α)ᶜ) :=
  (mem_fixingSubgroup_iff _).mpr fun k hk => hσ k (by simpa using hk)

/-- The coefficient of a permutation in `TauCeti.antisymmetrizerOn X` is its sign if it is
supported in `X`, and zero otherwise. -/
@[simp]
theorem antisymmetrizerOn_coeff (X : Finset α) (σ : Equiv.Perm α) :
    (antisymmetrizerOn R X).coeff σ =
      if ∀ k ∉ X, σ k = k then ((Equiv.Perm.sign σ : ℤ) : R) else 0 := by
  classical
  rw [antisymmetrizerOn_def, subgroupCharSum_coeff]
  simp [mem_fixingSubgroup_iff]

/-- A permutation lies in the `Finset` of those fixing every point outside `X` iff it lies in the
subgroup that `TauCeti.antisymmetrizerOn X` is summed over. -/
private theorem mem_filter_forall_notMem_iff (X : Finset α)
    [DecidablePred fun σ : Equiv.Perm α => ∀ k ∉ X, σ k = k] (σ : Equiv.Perm α) :
    σ ∈ ({σ : Equiv.Perm α | ∀ k ∉ X, σ k = k} : Finset (Equiv.Perm α)) ↔
      σ ∈ fixingSubgroup (Equiv.Perm α) ((X : Set α)ᶜ) := by
  simp [mem_fixingSubgroup_iff]

/-- The antisymmetrizer of a set, acting on a representation of the symmetric group, is the signed
sum of the actions of the permutations fixing everything outside that set.

The decidability of the summation range is an instance argument rather than a synthesized one, so
that the equation rewrites a sum however its own filter was built. -/
theorem asAlgebraHom_antisymmetrizerOn_apply {M : Type*} [AddCommGroup M] [Module R M]
    (V : Representation R (Equiv.Perm α) M) (X : Finset α)
    [DecidablePred fun σ : Equiv.Perm α => ∀ k ∉ X, σ k = k] (v : M) :
    V.asAlgebraHom (antisymmetrizerOn R X) v =
      ∑ σ ∈ {σ : Equiv.Perm α | ∀ k ∉ X, σ k = k},
        ((Equiv.Perm.sign σ : ℤ) : R) • V σ v := by
  rw [antisymmetrizerOn_def, asAlgebraHom_subgroupCharSum_apply,
    ← Finset.sum_subtype _ (mem_filter_forall_notMem_iff X)
      (fun σ => ((Units.coeHom R).comp (signLinearCharacter R α)) σ • V σ v)]
  simp

/-- **Right multiplication by a permutation supported in `X` scales the antisymmetrizer of `X` by
its sign**, since the antisymmetrizer absorbs it up to that sign. -/
@[simp]
theorem antisymmetrizerOn_mul_single {X : Finset α} {p : Equiv.Perm α} (hp : ∀ k ∉ X, p k = k) :
    antisymmetrizerOn R X * MonoidAlgebra.single p (1 : R) =
      ((Equiv.Perm.sign p : ℤ) : R) • antisymmetrizerOn R X := by
  rw [antisymmetrizerOn_def,
    subgroupCharSum_mul_single _ _ ⟨p, mem_fixingSubgroup_compl_of_forall_notMem hp⟩]
  simp only [MonoidHom.coe_comp, Function.comp_apply, Units.coeHom_apply,
    coe_signLinearCharacter_apply, Equiv.Perm.sign_inv]

/-- **A signed sum annihilates whatever an odd permutation in it fixes.**  If an odd permutation
supported in `X` fixes `v`, then the antisymmetrizer of `X` kills `v`: absorbing that permutation
negates the sum while leaving `v` alone, so twice the result vanishes, and doubling is assumed
injective on `M` (automatic over a `ℚ`-module). -/
theorem asAlgebraHom_antisymmetrizerOn_apply_eq_zero {M : Type*} [AddCommGroup M] [Module R M]
    (h2 : Function.Injective fun w : M => (2 : ℕ) • w)
    (V : Representation R (Equiv.Perm α) M) {X : Finset α} {p : Equiv.Perm α}
    (hp : ∀ k ∉ X, p k = k) (hsign : Equiv.Perm.sign p = -1) {v : M} (hv : V p v = v) :
    V.asAlgebraHom (antisymmetrizerOn R X) v = 0 := by
  rw [antisymmetrizerOn_def]
  refine asAlgebraHom_subgroupCharSum_apply_eq_zero _ _ h2 V
    (mem_fixingSubgroup_compl_of_forall_notMem hp) ?_ hv
  simp only [MonoidHom.coe_comp, Function.comp_apply, Units.coeHom_apply,
    coe_signLinearCharacter_apply, Equiv.Perm.sign_inv, hsign, Units.val_neg, Units.val_one,
    Int.cast_neg, Int.cast_one]

end AntisymmetrizerOn

end TauCeti

namespace Nat.Partition

open TauCeti

variable {d : ℕ} (μ : d.Partition) (k : Type*) [CommSemiring k] [Algebra ℚ k]

/-- **The Young symmetrizer of a partition** `μ` of `d`, as an element of `k[S_d]`: the Young
symmetrizer `c_t = a_t b_t` of the row-superstandard tableau `t` of the diagram of `μ`, transported
to `k` and with the labels of the diagram identified with `Fin d` along
`YoungDiagram.card_ofPartition`. This is the identification along which `TauCeti.spechtModule μ`
is a representation of `S_d`. -/
noncomputable def youngSymmetrizer : MonoidAlgebra k (Equiv.Perm (Fin d)) :=
  MonoidAlgebra.domCongr k k (finCongr (YoungDiagram.card_ofPartition μ)).permCongrHom
    (YoungTableau.youngSymmetrizerOver k
      (StandardYoungTableau.rowSuperstandard (YoungDiagram.ofPartition μ)).toTableau)

/-- The Young symmetrizer of a partition is the transported Young symmetrizer of the
row-superstandard tableau of its diagram. -/
theorem youngSymmetrizer_def :
    μ.youngSymmetrizer k =
      MonoidAlgebra.domCongr k k (finCongr (YoungDiagram.card_ofPartition μ)).permCongrHom
        (YoungTableau.youngSymmetrizerOver k
          (StandardYoungTableau.rowSuperstandard (YoungDiagram.ofPartition μ)).toTableau) :=
  (rfl)

/-- The coefficient of the identity in the Young symmetrizer is `1`. -/
@[simp]
theorem youngSymmetrizer_coeff_one : (μ.youngSymmetrizer k).coeff 1 = 1 := by
  rw [youngSymmetrizer_def, MonoidAlgebra.coeff_domCongr, map_one,
    YoungTableau.youngSymmetrizerOver_coeff, YoungTableau.youngSymmetrizer_coeff_one, map_one]

end Nat.Partition
