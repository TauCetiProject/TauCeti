/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.DomAct.Basic
public import TauCeti.Algebra.GroupAction.PermutationRepresentation
public import TauCeti.RepresentationTheory.Symmetric.PermutationModule.PowerSum
public import TauCeti.RepresentationTheory.Symmetric.Stable.FrobeniusCharacteristic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.MultiplicativeBasis
import TauCeti.GroupTheory.DoubleCoset.Orbits
import TauCeti.GroupTheory.GroupAction.DomAct
import TauCeti.Algebra.GroupAction.OrbitRelQuotient.Map

/-!
# The cycle index of a permutation group and of a group action

Let `G` be a subgroup of `Sₙ = Equiv.Perm (Fin n)`. For a partition `μ` of `n` let `o_μ` be the
number of orbits of the Young subgroup `S_μ` (`TauCeti.youngSubgroup μ`) on the cosets `Sₙ ⧸ G`.
The **cycle index** of `G` is the symmetric function of degree `n`

`Z_G = ∑_{μ ⊢ n} o_μ m_μ`,

`TauCeti.cycleIndex R G`, defined over every commutative semiring `R`; changing the coefficients
carries `Z_G` over one ring to `Z_G` over the other.

**Burnside's formula.** `|G| • Z_G = ∑_{g ∈ G} p_{cyc(g)}`, where `cyc(g)` is the cycle type of
`g`, fixed points included, as a partition of `n`. It holds over every commutative semiring. The
coordinate of `p_{cyc(g)}` at `m_μ` is the number of cosets in `Sₙ ⧸ S_μ` fixed by `g`
(`TauCeti.coeff_psumPart_eq_card_fixedPoints`), and the number of orbits of `G` on `Sₙ ⧸ S_μ` is
`o_μ`, both counting the double cosets of `S_μ` and `G`
(`TauCeti.orbitRelQuotientEquivOrbitRelQuotient`).

**Pólya's theorem.** Let `G` act on the colourings `c : Fin n → Fin d` by precomposition, through
`Gᵈᵐᵃ` (`DomMulAct`). In `d` variables the cycle index is the sum of the monomials
`∏_i x_{c(i)}` over a set of representatives `c` of the orbits. So its value at any
`x : Fin d → A` is `∑_c ∏_i x_{c(i)}`, and its value at `x = 1` is the number of orbits. This is
Burnside's formula read through the expansion of `p_{cyc(g)}` as the generating function of the
colourings fixed by `g` (`TauCeti.sum_psumPart_partition_eq_natCard_nsmul_sum_quotient`).

**Transitive permutation characters.** Over `ℂ` the cycle index is the Frobenius characteristic of
the permutation character of `Sₙ` on the cosets `Sₙ ⧸ G`. More generally, for a finite `Sₙ`-set
`Y` on which `Sₙ` acts transitively, the Frobenius characteristic of the permutation character of
`Y` is the cycle index of the stabilizer of any point of `Y`, since `Y` is the coset space of that
stabilizer.

**Actions on a finite set.** Let a group `G` act on a finite set `S` with `n` elements, not
necessarily faithfully. A numbering of `S` turns the permutations of `S` induced by `G` into a group
of permutations of `Fin n`, whose cycle index `Z_(G,S)` does not depend on the numbering. Pólya's
theorem holds for the colourings `S → Fin d`. For finite `G`, Burnside's formula holds with the sum
over `G` itself, and the resulting count `|G| * #((S → Fin d) / G) = ∑_{g ∈ G} d ^ ℓ(cyc(g))`, with
`ℓ(cyc(g))` the number of cycles of `g` on `S`, is
`TauCeti.MulAction.natCard_mul_natCard_orbitRelQuotient_colouring`.

## Main definitions

* `TauCeti.cycleIndex R G`: the cycle index `Z_G = ∑_μ o_μ m_μ` of a permutation group `G`.
* `TauCeti.mulActionCycleIndex R G S`: the cycle index `Z_(G,S)` of an action of a group `G` on a
  finite set `S`.

## Main results

* `TauCeti.stableMsymmBasis_repr_cycleIndex`: the monomial coordinates of `Z_G` are the orbit
  counts `o_μ`.
* `TauCeti.stableSymmetricMap_cycleIndex`: changing the coefficients preserves the cycle index.
* `TauCeti.natCard_smul_cycleIndex`: **Burnside's formula** `|G| • Z_G = ∑_{g ∈ G} p_{cyc(g)}`.
* `TauCeti.coe_stableSymmetricProj_cycleIndex_eq_sum_orbits`: in `d` variables, `Z_G` is the sum
  over the orbits of `G` on the colourings `Fin n → Fin d` of the monomial of one colouring in each
  orbit.
* `TauCeti.aeval_stableSymmetricProj_cycleIndex`: **Pólya's theorem**, the value of `Z_G` at
  `x : Fin d → A` is `∑_c ∏_i x_{c(i)}` over any set of representatives `c` of the orbits.
* `TauCeti.natCard_orbitRel_quotient_eq_eval_one`: the number of orbits of `G` on the colourings
  `Fin n → Fin d` is the value of `Z_G` at `d` variables equal to `1`.
* `TauCeti.stableFrobeniusCharacteristic_ofMulAction_eq_cycleIndex`: the Frobenius characteristic
  of the permutation character of a transitive finite `Sₙ`-set is the cycle index of a point
  stabilizer; in particular (`TauCeti.stableFrobeniusCharacteristic_ofMulAction_quotient`) the
  cycle index of `G` is the characteristic of the permutation character on `Sₙ ⧸ G`.
* `TauCeti.cycleIndex_bot`, `TauCeti.cycleIndex_top`: the cycle index of the trivial group is
  `p_{(1ⁿ)} = p_1ⁿ`, and that of the whole group `Sₙ` is `h_n`.
* `TauCeti.mulActionCycleIndex_eq_cycleIndex`: the cycle index of an action does not depend on the
  numbering of the points; `TauCeti.of_mulActionCycleIndex` is the form in the ring of symmetric
  functions, for a bijection `S ≃ Fin n`.
* `TauCeti.natCard_smul_mulActionCycleIndex`: Burnside's formula for an action of a finite group.
* `TauCeti.coe_stableSymmetricProj_mulActionCycleIndex_eq_sum_orbits` and
  `TauCeti.aeval_stableSymmetricProj_mulActionCycleIndex`: Pólya's theorem for an action;
  `TauCeti.natCard_orbitRel_quotient_eq_eval_one_mulActionCycleIndex` counts the orbits on
  colourings.
* `TauCeti.mulActionCycleIndex_of_smul_eq`, `TauCeti.mulActionCycleIndex_of_surjective`: the cycle
  index of a trivial action on `n` points is `p_1ⁿ`, and that of an action inducing every
  permutation of the points is `h_n`.

## Implementation notes

The cycle type of `g` is the partition of `n` indexing its conjugacy class,
`(TauCeti.partitionEquivConjClasses n).symm (ConjClasses.mk g)`, whose parts are those of
Mathlib's `Equiv.Perm.partition g` (`TauCeti.parts_partitionEquivConjClasses_symm_mk`); Mathlib's
partition is one of `Fintype.card (Fin n)` rather than of `n`.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 7, for the cycle index of a permutation group.
* R. P. Stanley, *Enumerative Combinatorics, Vol. 2*, §7.24, for the cycle index and Pólya's
  theorem.
* C. Defant, *EnumerativeCombinatorics* (AxiomMath, Apache-2.0), commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, file
  `EnumerativeCombinatorics/SymmetricFunction/PolyaEnumeration.lean`: Pólya's theorem for a group of
  permutations of an arbitrary finite set is `cycleIndicatorOf_eq_patternInventory` there.
-/

public section

namespace TauCeti

open Equiv Finset _root_.MulAction MvPolynomial

variable {R : Type*} [CommSemiring R] {n : ℕ}

variable (R) in
/-- **The cycle index** `Z_G` of a group `G` of permutations of `Fin n`: the symmetric function
`∑_μ o_μ m_μ` of degree `n`, where `o_μ` is the number of orbits of the Young subgroup of `μ` on
the cosets `Sₙ ⧸ G`. -/
noncomputable def cycleIndex (G : Subgroup (Perm (Fin n))) : stableSymmetricSubmodule R n :=
  ∑ μ : n.Partition,
    Nat.card (orbitRel.Quotient (youngSubgroup μ) (Perm (Fin n) ⧸ G)) • stableMsymm R μ

variable (G : Subgroup (Perm (Fin n)))

/-- In `d` variables the cycle index is `∑_μ o_μ m_μ`, a combination of the monomial symmetric
polynomials. -/
theorem coe_stableSymmetricProj_cycleIndex (d : ℕ) :
    (stableSymmetricProj R n d (cycleIndex R G) : MvPolynomial (Fin d) R) =
      ∑ μ : n.Partition,
        Nat.card (orbitRel.Quotient (youngSubgroup μ) (Perm (Fin n) ⧸ G)) •
          msymm (Fin d) R μ := by
  simp [cycleIndex]

/-- **Changing the coefficients preserves the cycle index.** -/
@[simp]
theorem stableSymmetricMap_cycleIndex {S : Type*} [CommSemiring S] (f : R →+* S) :
    stableSymmetricMap f n (cycleIndex R G) = cycleIndex S G := by
  simp [cycleIndex]

/-- **The monomial coordinates of the cycle index are orbit counts**: the coordinate of `Z_G` at
`m_μ` is the number of orbits of the Young subgroup of `μ` on `Sₙ ⧸ G`. -/
@[simp]
theorem stableMsymmBasis_repr_cycleIndex {R : Type*} [CommRing R] (μ : n.Partition) :
    (stableMsymmBasis R n).repr (cycleIndex R G) μ =
      Nat.card (orbitRel.Quotient (youngSubgroup μ) (Perm (Fin n) ⧸ G)) := by
  simp [cycleIndex, Finsupp.single_apply]

/-- **Burnside's formula for the cycle index**: `|G| • Z_G = ∑_{g ∈ G} p_{cyc(g)}`, where the
partition `cyc(g)` of `n` is the cycle type of `g`, fixed points included. It holds over every
commutative semiring. -/
theorem natCard_smul_cycleIndex [Fintype G] :
    Nat.card G • cycleIndex R G =
      ∑ g : G, stablePsumPart R
        ((partitionEquivConjClasses n).symm (ConjClasses.mk (g : Perm (Fin n)))) := by
  refine stableSymmetricSubmodule_ext fun d => Subtype.ext ?_
  simp only [map_nsmul, map_sum, Submodule.coe_smul_of_tower, Submodule.coe_sum,
    coe_stableSymmetricProj_stablePsumPart, coe_stableSymmetricProj_cycleIndex]
  -- The coordinate of the right side at `m_ν` is `|G|` times the number of orbits of `G` on
  -- `Sₙ ⧸ S_ν`, by Burnside's lemma.
  rw [eq_sum_smul_msymm_of_coeff (IsHomogeneous.sum _ _ _ fun g _ => isHomogeneous_psumPart R _)
    (fun ν => ((Nat.card G * Nat.card (orbitRel.Quotient G (Perm (Fin n) ⧸ youngSubgroup ν)) :
      ℕ) : R)) fun e he => ?_]
  · rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [smul_smul, Nat.cast_smul_eq_nsmul,
      Nat.card_congr (orbitRelQuotientEquivOrbitRelQuotient G (youngSubgroup ν))]
  · rw [coeff_sum]
    simp_rw [coeff_psumPart_eq_card_fixedPoints R
      ((partitionEquivConjClasses n).apply_symm_apply _).symm he]
    rw [← Nat.cast_sum]
    congr 1
    -- Burnside's lemma for `G` acting on `Sₙ ⧸ S_ν`, through `Sₙ`.
    have hB (H : Subgroup (Perm (Fin n))) :
        ∑ g : G, Nat.card {q : Perm (Fin n) ⧸ H // (g : Perm (Fin n)) • q = q} =
          Nat.card G * Nat.card (orbitRel.Quotient G (Perm (Fin n) ⧸ H)) := by
      classical
      have h := sum_card_fixedBy_eq_card_orbits_mul_card_group G (Perm (Fin n) ⧸ H)
      simp only [← Nat.card_eq_fintype_card] at h
      rw [mul_comm, ← h]
      exact Finset.sum_congr rfl fun g _ => Nat.card_congr <| Equiv.subtypeEquivRight fun q => by
        rw [mem_fixedBy, Subgroup.smul_def]
    -- The coefficient formula decides equality of letters classically.
    convert hB _

/-- **The cycle index in `d` variables is the orbit sum of the colourings**: it is the sum, over
the orbits of `G` on the colourings `c : Fin n → Fin d`, of the monomial `∏_i x_{c(i)}` of one
colouring in each orbit. -/
theorem coe_stableSymmetricProj_cycleIndex_eq_sum_orbits (d : ℕ)
    [Fintype (orbitRel.Quotient Gᵈᵐᵃ (Fin n → Fin d))] :
    (stableSymmetricProj R n d (cycleIndex R G) : MvPolynomial (Fin d) R) =
      ∑ ω : orbitRel.Quotient Gᵈᵐᵃ (Fin n → Fin d), ∏ i, X (ω.out i) := by
  have := Fintype.ofFinite G
  -- Over `ℕ` the factor `|G|` of Burnside's formula cancels.
  have hℕ : (stableSymmetricProj ℕ n d (cycleIndex ℕ G) : MvPolynomial (Fin d) ℕ) =
      ∑ ω : orbitRel.Quotient Gᵈᵐᵃ (Fin n → Fin d), ∏ i, X (ω.out i) := by
    refine nsmul_right_injective (Nat.card_pos (α := G)).ne' ?_
    beta_reduce
    have h := congrArg (fun x => (stableSymmetricProj ℕ n d x : MvPolynomial (Fin d) ℕ))
      (natCard_smul_cycleIndex (R := ℕ) G)
    simp only [map_nsmul, map_sum, Submodule.coe_smul_of_tower, Submodule.coe_sum,
      coe_stableSymmetricProj_stablePsumPart] at h
    rw [h, ← sum_psumPart_partition_eq_natCard_nsmul_sum_quotient]
    refine Finset.sum_congr rfl fun g _ => ?_
    have hg : toPerm g = (g : Perm (Fin n)) := Equiv.ext fun i => by simp [Subgroup.smul_def]
    rw [hg, psumPart_eq_psumPart_partition ℕ
      ((partitionEquivConjClasses n).apply_symm_apply _).symm]
  rw [← stableSymmetricMap_cycleIndex G (Nat.castRingHom R),
    coe_stableSymmetricProj_stableSymmetricMap, hℕ]
  simp

/-- **Pólya's theorem.** For `x : Fin d → A`, the value of the cycle index of `G` in `d` variables
is `∑_c ∏_i x_{c(i)}`, the sum over a set of representatives `c` of the orbits of `G` on the
colourings `Fin n → Fin d`. -/
theorem aeval_stableSymmetricProj_cycleIndex {A : Type*} [CommSemiring A] [Algebra R A] {d : ℕ}
    [Fintype (orbitRel.Quotient Gᵈᵐᵃ (Fin n → Fin d))] (x : Fin d → A)
    (r : orbitRel.Quotient Gᵈᵐᵃ (Fin n → Fin d) → Fin n → Fin d)
    (hr : ∀ ω, (Quotient.mk'' (r ω) : orbitRel.Quotient Gᵈᵐᵃ (Fin n → Fin d)) = ω) :
    aeval x (stableSymmetricProj R n d (cycleIndex R G) : MvPolynomial (Fin d) R) =
      ∑ ω, ∏ i, x (r ω i) := by
  simp only [coe_stableSymmetricProj_cycleIndex_eq_sum_orbits, map_sum, map_prod, aeval_X]
  exact Finset.sum_congr rfl fun ω _ => DomMulAct.prod_quotient_out_eq (hr ω) x

/-- **Counting orbits by the cycle index**: the number of orbits of `G` on the colourings
`Fin n → Fin d` is the value of `Z_G` at `d` variables equal to `1`. -/
theorem natCard_orbitRel_quotient_eq_eval_one (d : ℕ) :
    (Nat.card (orbitRel.Quotient Gᵈᵐᵃ (Fin n → Fin d)) : R) =
      eval 1 (stableSymmetricProj R n d (cycleIndex R G) : MvPolynomial (Fin d) R) := by
  classical
  rw [coe_stableSymmetricProj_cycleIndex_eq_sum_orbits, Nat.card_eq_fintype_card]
  simp

/-- **The characteristic of a transitive permutation character is the cycle index of a point
stabilizer.** For a finite set `Y` on which `Sₙ` acts transitively and `y : Y`, the Frobenius
characteristic of the permutation character of `Y` is the cycle index of the stabilizer of `y`. -/
theorem stableFrobeniusCharacteristic_ofMulAction_eq_cycleIndex (Y : Type*)
    [MulAction (Perm (Fin n)) Y] [IsPretransitive (Perm (Fin n)) Y] [Finite Y] (y : Y) :
    stableFrobeniusCharacteristic n
        (ClassFunction.ofCharacter (Representation.ofMulAction ℂ (Perm (Fin n)) Y)) =
      cycleIndex ℂ (stabilizer (Perm (Fin n)) y) := by
  rw [stableFrobeniusCharacteristic_ofMulAction, cycleIndex]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [Nat.cast_smul_eq_nsmul]
  -- `g ↦ g • y` identifies the cosets of the stabilizer `Sₙ`-equivariantly with `Y`, so the orbits
  -- of the Young subgroup on the two sides correspond.
  have hbij : Function.Bijective (ofQuotientStabilizer (Perm (Fin n)) y) :=
    ⟨injective_ofQuotientStabilizer _ y, fun z => by
      obtain ⟨g, rfl⟩ := exists_smul_eq (Perm (Fin n)) y z
      exact ⟨g, ofQuotientStabilizer_mk _ y g⟩⟩
  congr 1
  refine (Nat.card_congr (Quotient.congr (Equiv.ofBijective _ hbij) fun a b => ?_)).symm
  simp only [Equiv.ofBijective_apply]
  rw [orbitRel_apply, orbitRel_apply, mem_orbit_iff, mem_orbit_iff]
  refine exists_congr fun k => ?_
  rw [Subgroup.smul_def, Subgroup.smul_def, ← ofQuotientStabilizer_smul]
  exact (injective_ofQuotientStabilizer _ y).eq_iff.symm

/-- **The cycle index is the characteristic of a permutation character**: over `ℂ`, the cycle index
of `G` is the Frobenius characteristic of the permutation character of `Sₙ` on the cosets
`Sₙ ⧸ G`. -/
theorem stableFrobeniusCharacteristic_ofMulAction_quotient :
    stableFrobeniusCharacteristic n (ClassFunction.ofCharacter
        (Representation.ofMulAction ℂ (Perm (Fin n)) (Perm (Fin n) ⧸ G))) =
      cycleIndex ℂ G := by
  rw [stableFrobeniusCharacteristic_ofMulAction_eq_cycleIndex _ ((1 : Perm (Fin n)) : _ ⧸ G),
    stabilizer_quotient]

/-- **The cycle index of the trivial group** is the power-sum product `p_{(1ⁿ)} = p_1ⁿ`. -/
@[simp]
theorem cycleIndex_bot :
    cycleIndex R (⊥ : Subgroup (Perm (Fin n))) = stablePsumPart R (Nat.Partition.ones n) := by
  classical
  have h := natCard_smul_cycleIndex (R := R) (⊥ : Subgroup (Perm (Fin n)))
  rw [Subgroup.card_bot, one_smul, Fintype.sum_unique,
    Subgroup.mem_bot.mp (default : (⊥ : Subgroup (Perm (Fin n)))).property] at h
  rw [h]
  congr 1
  ext : 1
  rw [parts_partitionEquivConjClasses_symm_mk, Nat.Partition.ones_parts, Perm.parts_partition]
  simp

/-- **The cycle index of the whole symmetric group** is the complete homogeneous symmetric
function `h_n`: each Young subgroup has one orbit on the single coset `Sₙ ⧸ Sₙ`. -/
@[simp]
theorem cycleIndex_top : cycleIndex R (⊤ : Subgroup (Perm (Fin n))) = stableHsymm R n := by
  rw [stableHsymm_eq_sum_stableMsymm, cycleIndex]
  refine Finset.sum_congr rfl fun μ _ => ?_
  have := QuotientGroup.subsingleton_quotient_top (G := Perm (Fin n))
  rw [Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩, one_smul]

/-! ### The cycle index of an action on a finite set -/

section MulAction

variable (R) (G S : Type*) [Group G] [MulAction G S] [Fintype S]

/-- **The cycle index `Z_(G,S)` of an action** of a group `G` on a finite set `S` with `n`
elements: the cycle index of the group of permutations of `Fin n` induced by `G` through a
numbering of `S`. It does not depend on the numbering
(`TauCeti.mulActionCycleIndex_eq_cycleIndex`), and the action need not be faithful. -/
noncomputable def mulActionCycleIndex : stableSymmetricSubmodule R (Fintype.card S) :=
  cycleIndex R ((Fintype.equivFin S).permutationRepresentation (G := G)).range

/-- **Changing the coefficients preserves the cycle index of an action.** -/
@[simp]
theorem stableSymmetricMap_mulActionCycleIndex {R' : Type*} [CommSemiring R'] (f : R →+* R') :
    stableSymmetricMap f _ (mulActionCycleIndex R G S) = mulActionCycleIndex R' G S := by
  simp [mulActionCycleIndex]

variable {S}

/-- For any numbering `β` of `S`, the cycle index of the group of permutations of `Fin n` induced by
`G` is, in `d` variables, the orbit sum of the colourings of `S` by `Fin d`. The right side does not
mention `β`. -/
private theorem coe_stableSymmetricProj_cycleIndex_range_eq_sum_orbits (β : S ≃ Fin n) (d : ℕ)
    [Fintype (orbitRel.Quotient Gᵈᵐᵃ (S → Fin d))] :
    (stableSymmetricProj R n d (cycleIndex R (β.permutationRepresentation (G := G)).range) :
        MvPolynomial (Fin d) R) =
      ∑ ω : orbitRel.Quotient Gᵈᵐᵃ (S → Fin d), ∏ s, X (ω.out s) := by
  set ρ := β.permutationRepresentation (G := G)
  have := Fintype.ofFinite (orbitRel.Quotient ρ.rangeᵈᵐᵃ (Fin n → Fin d))
  have hρ (g : G) (i : Fin n) : ρ.rangeRestrict g • i = β (g • β.symm i) := by
    rw [Subgroup.smul_def, MonoidHom.coe_rangeRestrict, Perm.smul_def,
      permutationRepresentation_apply]
  -- Renumbering the colourings along `β` is equivariant along the surjection from `G` to its image.
  let φ : (S → Fin d) →ₑ[fun c : Gᵈᵐᵃ => DomMulAct.mk (ρ.rangeRestrict (DomMulAct.mk.symm c))]
      (Fin n → Fin d) :=
    { toFun := fun f => f ∘ β.symm
      map_smul' := fun c f => funext fun i => by
        simp [DomMulAct.smul_apply, hρ] }
  -- `φ` is the map of colourings underlying `β.arrowCongr (.refl _)`.
  have hφ : Function.Bijective φ := (β.arrowCongr (.refl (Fin d))).bijective
  rw [coe_stableSymmetricProj_cycleIndex_eq_sum_orbits]
  have hinj : Function.Injective φ.orbitRelQuotientMap := φ.orbitRelQuotientMap_injective hφ.1
    (DomMulAct.mk.surjective.comp (ρ.rangeRestrict_surjective.comp DomMulAct.mk.symm.surjective))
  have hsurj : Function.Surjective φ.orbitRelQuotientMap := Set.range_eq_univ.1 <| by
    rw [φ.range_orbitRelQuotientMap, hφ.2.range_eq, Set.image_univ, Quotient.mk_surjective.range_eq]
  refine (Fintype.sum_bijective _ ⟨hinj, hsurj⟩ _ _ fun ω => ?_).symm
  rw [DomMulAct.prod_quotient_out_eq (f := φ ω.out)
    (by rw [← φ.orbitRelQuotientMap_mk, Quotient.out_eq])]
  -- `φ f i` is `f (β.symm i)` by definition.
  exact (β.symm.prod_comp fun s => X (ω.out s)).symm

/-- **The cycle index of an action does not depend on the numbering**: it is the cycle index of the
group of permutations of `Fin n` induced by `G` through any bijection `β` of `S` with `Fin n`, for
`n` the number of elements of `S`. -/
theorem mulActionCycleIndex_eq_cycleIndex (β : S ≃ Fin (Fintype.card S)) :
    mulActionCycleIndex R G S = cycleIndex R (β.permutationRepresentation (G := G)).range :=
  stableSymmetricSubmodule_ext fun d => Subtype.ext <| by
    have := Fintype.ofFinite (orbitRel.Quotient Gᵈᵐᵃ (S → Fin d))
    simp only [mulActionCycleIndex, coe_stableSymmetricProj_cycleIndex_range_eq_sum_orbits]

/-- **The cycle index of an action in the ring of symmetric functions**: for a bijection `β` of `S`
with `Fin n`, the cycle index of the action of `G` on `S` and that of the group of permutations of
`Fin n` induced by `G` through `β` are the same symmetric function. -/
theorem of_mulActionCycleIndex (β : S ≃ Fin n) :
    (DirectSum.of _ _ (mulActionCycleIndex R G S) : SymmetricFunction R) =
      DirectSum.of _ n (cycleIndex R (β.permutationRepresentation (G := G)).range) := by
  obtain rfl : Fintype.card S = n := by simpa using Fintype.card_congr β
  rw [mulActionCycleIndex_eq_cycleIndex R G β]

/-- For a group `G` of permutations of `Fin n`, the cycle index of its action on `Fin n` is the
cycle index of `G`. -/
@[simp]
theorem of_mulActionCycleIndex_fin (G : Subgroup (Perm (Fin n))) :
    (DirectSum.of _ _ (mulActionCycleIndex R G (Fin n)) : SymmetricFunction R) =
      DirectSum.of _ n (cycleIndex R G) := by
  rw [of_mulActionCycleIndex R G (.refl _),
    permutationRepresentation_eq_of_map_smul (.refl _) (ρ := G.subtype) fun _ _ => by
      simp [Subgroup.smul_def], G.range_subtype]

variable (S)

/-- **The cycle index of an action in `d` variables is the orbit sum of the colourings**: it is the
sum, over the orbits of `G` on the colourings `c : S → Fin d`, of the monomial `∏_s x_{c(s)}` of one
colouring in each orbit. -/
theorem coe_stableSymmetricProj_mulActionCycleIndex_eq_sum_orbits (d : ℕ)
    [Fintype (orbitRel.Quotient Gᵈᵐᵃ (S → Fin d))] :
    (stableSymmetricProj R _ d (mulActionCycleIndex R G S) : MvPolynomial (Fin d) R) =
      ∑ ω : orbitRel.Quotient Gᵈᵐᵃ (S → Fin d), ∏ s, X (ω.out s) :=
  coe_stableSymmetricProj_cycleIndex_range_eq_sum_orbits R G _ d

/-- **Burnside's formula for the cycle index of an action** of a finite group `G`:
`|G| • Z_(G,S) = ∑_{g ∈ G} p_{cyc(g)}`, where the partition `cyc(g)` is the cycle type of the
permutation of `S` induced by `g`, fixed points included. It holds over every commutative
semiring. -/
theorem natCard_smul_mulActionCycleIndex [Fintype G] [DecidableEq S] :
    Nat.card G • mulActionCycleIndex R G S =
      ∑ g : G, stablePsumPart R (toPerm g : Perm S).partition := by
  refine stableSymmetricSubmodule_ext fun d => Subtype.ext ?_
  have := Fintype.ofFinite (orbitRel.Quotient Gᵈᵐᵃ (S → Fin d))
  simp only [map_nsmul, map_sum, Submodule.coe_smul_of_tower, Submodule.coe_sum,
    coe_stableSymmetricProj_stablePsumPart,
    coe_stableSymmetricProj_mulActionCycleIndex_eq_sum_orbits,
    sum_psumPart_partition_eq_natCard_nsmul_sum_quotient]

variable {R} in
/-- **Pólya's theorem for an action on a finite set.** For `x : Fin d → A`, the value of the cycle
index of the action of `G` on `S` in `d` variables is `∑_c ∏_s x_{c(s)}`, the sum over a set of
representatives `c` of the orbits of `G` on the colourings `S → Fin d`. -/
theorem aeval_stableSymmetricProj_mulActionCycleIndex {A : Type*} [CommSemiring A] [Algebra R A]
    {d : ℕ} [Fintype (orbitRel.Quotient Gᵈᵐᵃ (S → Fin d))] (x : Fin d → A)
    (r : orbitRel.Quotient Gᵈᵐᵃ (S → Fin d) → S → Fin d)
    (hr : ∀ ω, (Quotient.mk'' (r ω) : orbitRel.Quotient Gᵈᵐᵃ (S → Fin d)) = ω) :
    aeval x (stableSymmetricProj R _ d (mulActionCycleIndex R G S) : MvPolynomial (Fin d) R) =
      ∑ ω, ∏ s, x (r ω s) := by
  simp only [coe_stableSymmetricProj_mulActionCycleIndex_eq_sum_orbits, map_sum, map_prod, aeval_X]
  exact Finset.sum_congr rfl fun ω _ => DomMulAct.prod_quotient_out_eq (hr ω) x

/-- **Counting orbits by the cycle index of an action**: the number of orbits of `G` on the
colourings `S → Fin d` is the value of the cycle index of the action at `d` variables equal
to `1`. -/
theorem natCard_orbitRel_quotient_eq_eval_one_mulActionCycleIndex (d : ℕ) :
    (Nat.card (orbitRel.Quotient Gᵈᵐᵃ (S → Fin d)) : R) =
      eval 1 (stableSymmetricProj R _ d (mulActionCycleIndex R G S) : MvPolynomial (Fin d) R) := by
  have := Fintype.ofFinite (orbitRel.Quotient Gᵈᵐᵃ (S → Fin d))
  rw [coe_stableSymmetricProj_mulActionCycleIndex_eq_sum_orbits, Nat.card_eq_fintype_card]
  simp

/-- **The cycle index of a trivial action** is the power-sum product `p_{(1ⁿ)} = p_1ⁿ`, for `n` the
number of points. -/
theorem mulActionCycleIndex_of_smul_eq (h : ∀ (g : G) (s : S), g • s = s) :
    mulActionCycleIndex R G S = stablePsumPart R (Nat.Partition.ones (Fintype.card S)) := by
  rw [mulActionCycleIndex, permutationRepresentation_eq_of_map_smul _ (ρ := 1) fun _ _ => by
    simp [h], MonoidHom.range_one, cycleIndex_bot]

/-- **The cycle index of an action inducing every permutation** is the complete homogeneous
symmetric function `h_n`, for `n` the number of points. -/
theorem mulActionCycleIndex_of_surjective (h : Function.Surjective (toPermHom G S)) :
    mulActionCycleIndex R G S = stableHsymm R (Fintype.card S) := by
  rw [mulActionCycleIndex, MonoidHom.range_eq_top.2
    ((permutationRepresentation_surjective_iff _).2 h), cycleIndex_top]

end MulAction

end TauCeti
