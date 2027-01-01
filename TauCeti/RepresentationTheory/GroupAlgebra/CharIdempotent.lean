/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.RepresentationTheory.Invariants
public import TauCeti.Algebra.MonoidAlgebra.Augmentation.Basic
public import TauCeti.Algebra.MonoidAlgebra.SubgroupCharSum
public import TauCeti.GroupTheory.FiniteAbelian.CharacterOrthogonality
public import TauCeti.RepresentationTheory.LinearCharacter.Eigenspace
public import TauCeti.RingTheory.Idempotents.Module
public import TauCeti.RingTheory.Idempotents.SquareRootOne
import Mathlib.RingTheory.IntegralDomain
import TauCeti.Algebra.Ring.GeomSum
import TauCeti.GroupTheory.Exponent
import TauCeti.LinearAlgebra.Eigenspace.Involution

/-!
# Character idempotents of a finite group algebra

Let `H` be a finite group, `O` a commutative ring and `χ : H →* Oˣ` a character of `H` with values
in `O`. The **character idempotent** of `χ` is the element

`e_χ = (#H)⁻¹ ∑_{a ∈ H} χ(a)⁻¹ a`

of the group algebra `O[H]`, here `TauCeti.charIdempotent χ`, where `(#H)⁻¹` is
`Ring.inverse (#H)`. It is meaningful when the order of `H` is a unit of `O`, which is the
hypothesis `hH` of every statement below that needs it. A typical instance is `O = ℤ_p` and
`H = μ_{p-1}`, the torsion subgroup of `ℤ_pˣ` for odd `p`: its order `p - 1` is a unit of `ℤ_p`
and its characters take values in `μ_{p-1} ⊂ ℤ_p`.

The element `e_χ` is `(#H)⁻¹` times the character sum `TauCeti.subgroupCharSum` of `χ⁻¹` over the
whole group, so left or right multiplication by a group element `h` scales it by `χ(h)`, and it
squares to itself: when `#H` is a unit by the character sum identity, and otherwise because
`e_χ = 0`. Over a domain the character idempotents of distinct
characters are orthogonal, by row orthogonality of characters (`sum_hom_units_eq_zero`); this part
does not need `#H` to be a unit. For a finite commutative group with enough roots of unity in the
domain `O`, column orthogonality (`CommGroup.sum_monoidHom_apply_eq_ite`) shows that the character
idempotents sum to `1`, so they form a complete orthogonal family of idempotents of `O[H]`.

For a module `M` over `O[H]`, the piece `e_χ M` is the **`χ`-isotypic component**: once `#H` is a
unit, it consists exactly of the vectors on which every `h ∈ H` acts by the scalar `χ(h)`. The
complete orthogonal family then decomposes every `O[H]`-module as the internal direct sum of its
isotypic components, by the Peirce decomposition `TauCeti.isInternal_smul_top`. The components
are submodules over any ring `S` whose action on `M` commutes with that of `O[H]`. For a module over
the Iwasawa algebra of `ℤ_p × H`, taking `S` to be the Iwasawa algebra of `ℤ_p` splits it into
modules over that algebra, one for each character of `H`.

The trivial character gives Mathlib's averaging idempotent `GroupAlgebra.average`. Over an
algebraically closed field, the central idempotents of arbitrary irreducible characters are
`TauCeti.Representation.primitiveCentralIdempotent`; the present file needs no field and no
algebraic closure, only a domain, because the characters here are one-dimensional.

## Main definitions

* `TauCeti.charIdempotent χ`: the character idempotent `(#H)⁻¹ ∑ χ(a)⁻¹ a` in `O[H]`.

## Main results

* `TauCeti.single_mul_charIdempotent`, `TauCeti.charIdempotent_mul_single`: a group element `h`
  acts on `e_χ` by the scalar `χ(h)` from either side.
* `TauCeti.mul_charIdempotent`, `TauCeti.charIdempotent_mul_eq_smul`: every `x` acts on `e_χ`
  from either side by the scalar `χ(x)`, the value of the algebra homomorphism `O[H] → O`
  extending `χ`; for `χ = 1` this is the augmentation (`TauCeti.mul_charIdempotent_one`,
  `TauCeti.charIdempotent_one_mul_eq_smul`).
* `TauCeti.isIdempotentElem_charIdempotent` and
  `TauCeti.isIdempotentElem_mapDomainAlgHom_charIdempotent`: `e_χ` is idempotent, and so is its
  pushforward into `O[G]` along a subgroup inclusion `H ≤ G`.
* `TauCeti.charIdempotent_mul_charIdempotent_of_ne`: over a domain, `e_χ e_ψ = 0` for `χ ≠ ψ`.
* `TauCeti.charIdempotent_mul`: `e_χ e_ψ = δ_{χψ} e_χ`.
* `TauCeti.sum_charIdempotent_eq_one_of_sum_inv_apply_eq_ite`: when `#H` is a unit of `O`, a
  family of characters satisfying column orthogonality has character idempotents summing to `1`.
* `TauCeti.sum_filter_charIdempotent_eq_halfOneAdd`: filtering such a sum by the value at an
  involution gives the corresponding sign projector.
* `TauCeti.sum_charIdempotent`: for a finite commutative group with enough roots of unity in
  which `#H` is a unit, the character idempotents sum to `1`.
* `TauCeti.completeOrthogonalIdempotents_charIdempotent`: they form a complete orthogonal family.
* `TauCeti.MonoidAlgebra.completeOrthogonalIdempotents_mapAlgHom_charIdempotent`: the family
  stays complete and orthogonal after extending coefficients to any `O`-algebra. Its sum is
  still `1` (`IsUnit.sum_mapAlgHom_charIdempotent`).
* `TauCeti.sum_range_charIdempotent_pow` and
  `TauCeti.completeOrthogonalIdempotents_charIdempotent_pow`: for an injective character `χ` over
  a domain in which `#H` is a unit, the idempotents of the powers `χ ^ i`, `i < #H`, sum to `1`
  and form a complete orthogonal family.
* `TauCeti.mem_charIdempotent_smul_top_iff`: the eigencharacter criterion for the isotypic
  component `e_χ M`.
* `TauCeti.isInternal_charIdempotent_smul_top`: the isotypic decomposition `M = ⨁_χ e_χ M`.
* `Representation.asAlgebraHom_charIdempotent`: the character projector
  `ρ(e_χ) = (#H)⁻¹ ∑ χ(a)⁻¹ ρ(a)`, which is `(#H)⁻¹` times the character sum
  `Representation.charSum ρ χ` (`Representation.asAlgebraHom_charIdempotent_eq_smul_charSum`).
* `Representation.range_asAlgebraHom_charIdempotent`: when `#H` is a unit, the character
  projector has image the joint eigenspace `Representation.charEigenspace ρ χ`, the intersection
  `⨅ a, Eig(ρ(a), χ(a))`, which it fixes
  (`Representation.asAlgebraHom_charIdempotent_apply_of_mem`).
* `Representation.asAlgebraHom_charIdempotent_apply_of_mem_of_ne`: over a domain it kills the
  joint eigenspace of every other character.
* `Representation.eigenspace_eq_iSup_charEigenspace_of_sq_eq_one`: the sign eigenspace of an
  involution is the sum of the character eigenspaces of that sign when the character
  idempotents sum to one.
* `Representation.isInternal_charEigenspace_of_completeOrthogonalIdempotents`: a family of
  characters whose idempotents form a complete orthogonal family decomposes a representation into
  their eigensubmodules.
* `Representation.isInternal_charEigenspace`: for a finite commutative group and a domain with
  enough roots of unity in which `#H` is a unit, a representation is the internal direct sum of
  its character eigensubmodules.
* `Representation.isInternal_charEigenspace_pow`: for an injective character `χ` over a domain in
  which `#H` is a unit, a representation is the internal direct sum of the eigensubmodules of the
  powers `χ ^ i`, `i < #H`.

## References

* J. Rodrigues Jacinto, C. Williams, *An introduction to p-adic L-functions*, Lemma 13.4 and
  Definition 13.5.
* J.-P. Serre, *Linear Representations of Finite Groups*, §2.6, Theorem 8.
-/

public section

open MonoidAlgebra
open scoped Pointwise

namespace TauCeti

variable {O H : Type*} [CommRing O]

section Group

variable [Group H] [Fintype H]

open scoped Classical in
/-- The **character idempotent** `e_χ = (#H)⁻¹ ∑_{a ∈ H} χ(a)⁻¹ a` of a character `χ : H →* Oˣ` of a
finite group, an element of the group algebra `O[H]`. The factor `(#H)⁻¹` is `Ring.inverse (#H)`,
so `e_χ` is `0` unless `#H` is a unit of `O`. It is always idempotent
(`TauCeti.isIdempotentElem_charIdempotent`).

It is `(#H)⁻¹` times the character sum `TauCeti.subgroupCharSum` of `χ⁻¹` over the whole group;
`TauCeti.charIdempotent_eq_sum` expands it as a sum over `H`. -/
noncomputable def charIdempotent (χ : H →* Oˣ) : MonoidAlgebra O H :=
  Ring.inverse (Nat.card H : O) • subgroupCharSum ((Units.coeHom O).comp χ⁻¹) ⊤

/-- The character idempotent is `(#H)⁻¹` times the `χ⁻¹`-weighted sum of the group elements. -/
theorem charIdempotent_eq_sum (χ : H →* Oˣ) :
    charIdempotent χ =
      Ring.inverse (Nat.card H : O) • ∑ a : H, (((χ a)⁻¹ : Oˣ) : O) • of O H a := by
  classical
  rw [charIdempotent, subgroupCharSum_eq_sum_of_eq_top _ _ rfl]
  simp

/-- The character idempotent `e_χ` is `(#H)⁻¹` times the character sum `TauCeti.subgroupCharSum`
of `χ⁻¹` over the whole group `⊤ : Subgroup H`. -/
theorem charIdempotent_eq_smul_subgroupCharSum [Fintype (⊤ : Subgroup H)] (χ : H →* Oˣ) :
    charIdempotent χ =
      Ring.inverse (Nat.card H : O) •
        subgroupCharSum ((Units.coeHom O).comp χ⁻¹) (⊤ : Subgroup H) := by
  rw [charIdempotent_eq_sum, subgroupCharSum_eq_sum_of_eq_top _ _ rfl]
  simp

/-- The coefficient of `a` in the character idempotent `e_χ` is `(#H)⁻¹ χ(a)⁻¹`. -/
@[simp]
theorem coeff_charIdempotent (χ : H →* Oˣ) (a : H) :
    (charIdempotent χ).coeff a = Ring.inverse (Nat.card H : O) * (((χ a)⁻¹ : Oˣ) : O) := by
  classical
  simp [charIdempotent]

/-- **Left translation scales a character idempotent by the character**: `h e_χ = χ(h) e_χ`. -/
@[simp]
theorem single_mul_charIdempotent (χ : H →* Oˣ) (h : H) :
    single h (1 : O) * charIdempotent χ = (χ h : O) • charIdempotent χ := by
  classical
  rw [charIdempotent, mul_smul_comm,
    single_mul_subgroupCharSum _ ⊤ ⟨h, Subgroup.mem_top h⟩, smul_comm]
  simp

/-- **Right translation scales a character idempotent by the character**: `e_χ h = χ(h) e_χ`. -/
@[simp]
theorem charIdempotent_mul_single (χ : H →* Oˣ) (h : H) :
    charIdempotent χ * single h (1 : O) = (χ h : O) • charIdempotent χ := by
  classical
  rw [charIdempotent, smul_mul_assoc,
    subgroupCharSum_mul_single _ ⊤ ⟨h, Subgroup.mem_top h⟩, smul_comm]
  simp

/-- **Every element acts on a character idempotent by its value under the character**:
`x e_χ = χ(x) e_χ`, where `χ(x)` is the image of `x` under the algebra homomorphism
`O[H] → O` extending `χ`. The base-changed analogue for a commutative group is
`MonoidHom.mul_mapAlgHom_charIdempotent`. -/
theorem mul_charIdempotent (χ : H →* Oˣ) (x : MonoidAlgebra O H) :
    x * charIdempotent χ = lift O O H ((Units.coeHom O).comp χ) x • charIdempotent χ := by
  induction x using MonoidAlgebra.induction_on with
  | of h => simp [of_apply]
  | add x y hx hy => rw [add_mul, hx, hy, map_add, add_smul]
  | smul c x hx => rw [smul_mul_assoc, hx, map_smul, smul_smul, smul_eq_mul]

/-- **Every element acts on the averaging idempotent by its augmentation**:
`x e_1 = ε(x) e_1`. -/
theorem mul_charIdempotent_one (x : MonoidAlgebra O H) :
    x * charIdempotent (1 : H →* Oˣ) = augmentation O H x • charIdempotent 1 := by
  rw [mul_charIdempotent, MonoidHom.comp_one, lift_one_apply, Algebra.algebraMap_self_apply]

/-- **Every element acts on a character idempotent from the right by its value under the
character**: `e_χ x = χ(x) e_χ`. -/
theorem charIdempotent_mul_eq_smul (χ : H →* Oˣ) (x : MonoidAlgebra O H) :
    charIdempotent χ * x = lift O O H ((Units.coeHom O).comp χ) x • charIdempotent χ := by
  induction x using MonoidAlgebra.induction_on with
  | of h => simp [of_apply]
  | add x y hx hy => rw [mul_add, hx, hy, map_add, add_smul]
  | smul c x hx => rw [mul_smul_comm, hx, map_smul, smul_smul, smul_eq_mul]

/-- **The averaging idempotent absorbs every element from the right by its augmentation**:
`e_1 x = ε(x) e_1`. -/
theorem charIdempotent_one_mul_eq_smul (x : MonoidAlgebra O H) :
    charIdempotent (1 : H →* Oˣ) * x = augmentation O H x • charIdempotent 1 := by
  rw [charIdempotent_mul_eq_smul, MonoidHom.comp_one, lift_one_apply, Algebra.algebraMap_self_apply]

/-- **A character idempotent is idempotent.** When the order of the group is not a unit, the
character idempotent is `0`. -/
theorem isIdempotentElem_charIdempotent (χ : H →* Oˣ) :
    IsIdempotentElem (charIdempotent χ) := by
  classical
  rw [charIdempotent_eq_smul_subgroupCharSum, ← Subgroup.card_top]
  exact isIdempotentElem_ringInverse_natCard_smul_subgroupCharSum _ _

omit [Group H] [Fintype H] in
/-- The embedded character idempotent `e_χ ∈ O[G]` of `χ : H →* Oˣ` is idempotent. -/
theorem isIdempotentElem_mapDomainAlgHom_charIdempotent {G : Type*} [Group G]
    (H : Subgroup G) [Fintype H] (χ : H →* Oˣ) :
    IsIdempotentElem
      (MonoidAlgebra.mapDomainAlgHom O O H.subtype (charIdempotent χ)) :=
  (isIdempotentElem_charIdempotent χ).map _

/-- **Character idempotents of distinct characters are orthogonal** over a domain:
`e_χ e_ψ = 0` for `χ ≠ ψ`. Unlike idempotence, this needs no assumption on the order of `H`. -/
theorem charIdempotent_mul_charIdempotent_of_ne [IsDomain O] {χ ψ : H →* Oˣ} (hχψ : χ ≠ ψ) :
    charIdempotent χ * charIdempotent ψ = 0 := by
  have hsum : ∑ a : H, ((χ a : Oˣ) : O) * (((ψ a)⁻¹ : Oˣ) : O) = 0 := by
    have hne : (Units.coeHom O).comp (χ / ψ) ≠ 1 := fun h ↦ hχψ <| div_eq_one.mp <|
      MonoidHom.ext fun a ↦ Units.ext <| by simpa using DFunLike.congr_fun h a
    simpa [div_eq_mul_inv] using sum_hom_units_eq_zero _ hne
  rw [charIdempotent_eq_sum ψ, mul_smul_comm, Finset.mul_sum]
  simp only [of_apply, mul_smul_comm, charIdempotent_mul_single, smul_smul, ← Finset.sum_smul]
  simp [mul_comm (((ψ _)⁻¹ : Oˣ) : O), hsum]

/-- **Multiplication table of the character idempotents** over a domain:
`e_χ e_ψ = δ_{χψ} e_χ`. -/
theorem charIdempotent_mul [IsDomain O] [DecidableEq (H →* Oˣ)] (χ ψ : H →* Oˣ) :
    charIdempotent χ * charIdempotent ψ = if χ = ψ then charIdempotent χ else 0 := by
  split_ifs with hχψ
  · subst hχψ
    exact isIdempotentElem_charIdempotent χ
  · exact charIdempotent_mul_charIdempotent_of_ne hχψ

/-- Over a domain, the character idempotents form an orthogonal family of idempotents of `O[H]`,
indexed by the characters. -/
theorem orthogonalIdempotents_charIdempotent [IsDomain O] :
    OrthogonalIdempotents (charIdempotent : (H →* Oˣ) → MonoidAlgebra O H) :=
  ⟨isIdempotentElem_charIdempotent, fun _ _ h ↦ charIdempotent_mul_charIdempotent_of_ne h⟩

/-- The character idempotent of the trivial character is Mathlib's averaging idempotent
`GroupAlgebra.average`. -/
theorem charIdempotent_one [Invertible (Fintype.card H : O)] :
    charIdempotent (1 : H →* Oˣ) = GroupAlgebra.average O H := by
  rw [charIdempotent_eq_sum, GroupAlgebra.average, Nat.card_eq_fintype_card,
    Ring.inverse_invertible]
  simp

/-- **Column orthogonality gives completeness.** If a finite family of characters `χ_j` satisfies
`∑_j χ_j(a)⁻¹ = #H` for `a = 1` and `∑_j χ_j(a)⁻¹ = 0` otherwise, and `#H` is a unit of `O`, then
the character idempotents `e_{χ_j}` sum to `1`. -/
theorem sum_charIdempotent_eq_one_of_sum_inv_apply_eq_ite [DecidableEq H] {ι : Type*}
    {s : Finset ι} {χ : ι → H →* Oˣ} (hH : IsUnit (Nat.card H : O))
    (hcol : ∀ a : H, ∑ j ∈ s, (((χ j a)⁻¹ : Oˣ) : O) = if a = 1 then (Nat.card H : O) else 0) :
    ∑ j ∈ s, charIdempotent (χ j) = 1 := by
  simp_rw [charIdempotent_eq_sum, ← Finset.smul_sum]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, hcol, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, smul_smul, Ring.inverse_mul_cancel _ hH, one_smul, of_apply, one_def]

/-- If the character idempotents sum to one, those with `χ(c) = ε` sum to `(1 + ε [c]) / 2`
for any involution `c` and sign `ε`.

The two signs generalize the statements of `BernoulliRegular.plusIdempotent_eq_sum_even` and
`BernoulliRegular.minusIdempotent_eq_sum_odd` in AINTLIB (Chris Birkbeck, Apache-2.0,
FltRegularBernoulli, `BernoulliRegular.Idempotents`, revision
`c3bc9bfafaf32cf281da174a7ec287c1e56acc99`). The proof here uses left translation. -/
theorem sum_filter_charIdempotent_eq_halfOneAdd [NoZeroDivisors O] [Invertible (2 : O)]
    {ι : Type*} {s : Finset ι} {χ : ι → H →* Oˣ} {c : H} {ε : O}
    [DecidablePred fun i ↦ (χ i c : O) = ε]
    (hs : ∑ i ∈ s, charIdempotent (χ i) = 1) (hc : c ^ 2 = 1) (hε : ε ^ 2 = 1) :
    ∑ i ∈ s.filter (fun i ↦ (χ i c : O) = ε), charIdempotent (χ i) =
      halfOneAdd O (ε • single c (1 : O)) := by
  let a := ε • single c (1 : O)
  have hsum : halfOneAdd O a • (∑ i ∈ s, charIdempotent (χ i)) = halfOneAdd O a := by
    rw [hs, smul_eq_mul, mul_one]
  rw [← hsum, Finset.smul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hact : a • charIdempotent (χ i) = (ε * (χ i c : O)) • charIdempotent (χ i) := by
    rw [smul_eq_mul, smul_mul_assoc, single_mul_charIdempotent, smul_smul]
  have hmul : ε * ε = 1 := pow_two ε ▸ hε
  symm
  split_ifs with hi
  · apply (halfOneAdd_smul_eq_self_iff O).mpr
    simp only [hact, hi, hmul, one_smul]
  · have hsq : (χ i c : O) ^ 2 = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← map_pow, hc, map_one, Units.val_one]
    have hneg := (sq_eq_sq_iff_eq_or_eq_neg.mp (hsq.trans hε.symm)).resolve_left hi
    apply (halfOneAdd_smul_eq_zero_iff O).mpr
    simp only [hact, hneg, mul_neg, hmul, neg_one_smul]

/-- **The powers of a faithful character give a complete family of idempotents**: if
`χ : H →* Oˣ` is injective, `O` is a domain and `#H` is a unit of `O`, then
`∑_{i < #H} e_{χ^i} = 1`. The values of `χ` are `#H`-th roots of unity, and the geometric sum of
each value other than `1` vanishes. -/
theorem sum_range_charIdempotent_pow [IsDomain O] {χ : H →* Oˣ} (hχ : Function.Injective χ)
    (hH : IsUnit (Nat.card H : O)) :
    ∑ i ∈ Finset.range (Nat.card H), charIdempotent (χ ^ i) = 1 := by
  classical
  -- The `a`-th column of the powers sums to `#H` at `a = 1` and to `0` elsewhere.
  refine sum_charIdempotent_eq_one_of_sum_inv_apply_eq_ite (χ := (χ ^ ·)) hH fun a ↦ ?_
  have hpow (i : ℕ) : ((((χ ^ i) a)⁻¹ : Oˣ) : O) = (((χ a)⁻¹ : Oˣ) : O) ^ i := by simp
  simp_rw [hpow]
  split_ifs with ha
  · simp [ha]
  · have hne : (((χ a)⁻¹ : Oˣ) : O) ≠ 1 := fun h ↦ ha <| hχ <| by
      rw [map_one, ← inv_eq_one]
      exact Units.ext h
    have hroot : (((χ a)⁻¹ : Oˣ) : O) ^ Nat.card H = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← map_inv, ← map_pow, pow_card_eq_one', map_one,
        Units.val_one]
    exact (geom_sum_eq_zero_iff_pow_eq_one hne _).2 hroot

/-- **The powers of a faithful character give a complete orthogonal family of idempotents**: if
`χ : H →* Oˣ` is injective, `O` is a domain and `#H` is a unit of `O`, then the idempotents
`e_{χ^i}`, `i < #H`, form a complete orthogonal family of `O[H]`. The powers `χ ^ i` are distinct,
since `χ` has order `#H`: its image is a finite subgroup of the units of a domain, hence cyclic. -/
theorem completeOrthogonalIdempotents_charIdempotent_pow [IsDomain O] {χ : H →* Oˣ}
    (hχ : Function.Injective χ) (hH : IsUnit (Nat.card H : O)) :
    CompleteOrthogonalIdempotents fun i : Fin (Nat.card H) ↦ charIdempotent (χ ^ (i : ℕ)) := by
  have hord : orderOf χ = Nat.card H := by
    have := isCyclic_of_injective_ringHom ((Units.coeHom O).comp χ) (Units.val_injective.comp hχ)
    rw [MonoidHom.orderOf_eq_exponent_of_injective hχ, IsCyclic.exponent_eq_card]
  refine ⟨⟨fun i ↦ isIdempotentElem_charIdempotent _, fun i j hij ↦
    charIdempotent_mul_charIdempotent_of_ne fun h ↦ hij (Fin.ext ?_)⟩, ?_⟩
  · exact pow_injOn_Iio_orderOf (by rw [Set.mem_Iio, hord]; exact i.isLt)
      (by rw [Set.mem_Iio, hord]; exact j.isLt) h
  · rw [Fin.sum_univ_eq_sum_range (fun i ↦ charIdempotent (χ ^ i))]
    exact sum_range_charIdempotent_pow hχ hH

section Module

variable {S M : Type*} [Semiring S] [AddCommMonoid M] [Module S M] [Module O M]
  [Module (MonoidAlgebra O H) M] [IsScalarTower O (MonoidAlgebra O H) M]
  [SMulCommClass (MonoidAlgebra O H) S M]

/-- **The eigencharacter criterion for an isotypic component.** When `#H` is a unit of `O`, a
vector `m` of an `O[H]`-module lies in the `χ`-isotypic component `e_χ M` exactly when every
`h ∈ H` acts on `m` by the scalar `χ(h)`. -/
theorem mem_charIdempotent_smul_top_iff (hH : IsUnit (Nat.card H : O)) (χ : H →* Oˣ) {m : M} :
    m ∈ charIdempotent χ • (⊤ : Submodule S M) ↔ ∀ h : H, single h (1 : O) • m = (χ h : O) • m := by
  constructor
  · intro hm h
    obtain ⟨n, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hm
    rw [smul_smul, single_mul_charIdempotent, smul_assoc]
  · intro hm
    rw [(isIdempotentElem_charIdempotent χ).mem_smul_top_iff_smul_eq_self,
      charIdempotent_eq_sum, smul_assoc, Finset.sum_smul]
    simp only [smul_assoc, of_apply, hm, smul_smul, Units.inv_mul, one_smul, Finset.sum_const,
      Finset.card_univ, ← Nat.card_eq_fintype_card, ← Nat.cast_smul_eq_nsmul O,
      Ring.inverse_mul_cancel _ hH]

end Module

end Group

section CommGroup

variable [IsDomain O] [CommGroup H] [Fintype H]
  [HasEnoughRootsOfUnity O (Monoid.exponent H)]

/-- **The character idempotents sum to `1`**: for a finite commutative group `H` and a domain `O`
with enough roots of unity in which `#H` is a unit, `∑_χ e_χ = 1`. -/
theorem sum_charIdempotent (hH : IsUnit (Nat.card H : O)) :
    ∑ χ : H →* Oˣ, charIdempotent χ = 1 := by
  classical
  -- Column orthogonality: the inverse character values at `a` sum to `#H` or `0`.
  exact sum_charIdempotent_eq_one_of_sum_inv_apply_eq_ite (χ := fun χ ↦ χ) hH fun a ↦ by
    simp [← map_inv]

/-- **The character idempotents form a complete orthogonal family of idempotents** of `O[H]`,
for a finite commutative group `H` and a domain `O` with enough roots of unity in which `#H` is a
unit. -/
theorem completeOrthogonalIdempotents_charIdempotent (hH : IsUnit (Nat.card H : O)) :
    CompleteOrthogonalIdempotents (charIdempotent : (H →* Oˣ) → MonoidAlgebra O H) :=
  ⟨orthogonalIdempotents_charIdempotent, sum_charIdempotent hH⟩

/-- For a finite abelian group split over a domain in which its order is a unit, the character
idempotents remain a complete orthogonal family after extending coefficients to any algebra. -/
theorem MonoidAlgebra.completeOrthogonalIdempotents_mapAlgHom_charIdempotent
    (A : Type*) [Semiring A] [Algebra O A] (hH : IsUnit (Nat.card H : O)) :
    CompleteOrthogonalIdempotents fun χ : H →* Oˣ ↦
      mapAlgHom H (Algebra.ofId O A) (charIdempotent χ) := by
  simpa only [Function.comp_def, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] using
    (completeOrthogonalIdempotents_charIdempotent hH).map (mapAlgHom H (Algebra.ofId O A)).toRingHom

/-- After extending coefficients to any `O`-algebra `A`, the character idempotents still sum
to `1` when the finite abelian group splits over the domain `O` and its order is a unit. -/
theorem _root_.IsUnit.sum_mapAlgHom_charIdempotent {O A H : Type*} [CommRing O] [Semiring A]
    [Algebra O A] [CommGroup H] [Fintype H] [IsDomain O]
    [HasEnoughRootsOfUnity O (Monoid.exponent H)]
    (hH : IsUnit (Nat.card H : O)) :
    ∑ χ : H →* Oˣ, mapAlgHom H (Algebra.ofId O A) (charIdempotent χ) = 1 :=
  (MonoidAlgebra.completeOrthogonalIdempotents_mapAlgHom_charIdempotent A hH).complete

/-- **The isotypic decomposition**: for a finite commutative group `H` and a domain `O` with enough
roots of unity in which `#H` is a unit, every `O[H]`-module is the internal direct sum of its
isotypic components `e_χ M`, the component of `m` at `χ` being `e_χ m`
(`TauCeti.coe_ofBijective_coeLinearMap_symm_apply_smul_top`). -/
theorem isInternal_charIdempotent_smul_top {S M : Type*} [Semiring S] [AddCommMonoid M]
    [Module S M] [Module (MonoidAlgebra O H) M] [SMulCommClass (MonoidAlgebra O H) S M]
    [DecidableEq (H →* Oˣ)] (hH : IsUnit (Nat.card H : O)) :
    DirectSum.IsInternal fun χ : H →* Oˣ ↦ charIdempotent χ • (⊤ : Submodule S M) :=
  isInternal_smul_top (completeOrthogonalIdempotents_charIdempotent hH)

end CommGroup

end TauCeti

/-! ### Character projectors of a representation -/

namespace Representation

open TauCeti MonoidAlgebra Module

section Group

variable {k H V : Type*} [CommRing k] [Group H] [Fintype H] [AddCommGroup V] [Module k V]
  (ρ : Representation k H V)

/-- **The character projector.** Acting through a representation `ρ`, the character idempotent
`e_χ` is the operator `(#H)⁻¹ ∑_a χ(a)⁻¹ ρ(a)`. -/
theorem asAlgebraHom_charIdempotent (χ : H →* kˣ) :
    ρ.asAlgebraHom (charIdempotent χ) =
      Ring.inverse (Nat.card H : k) • ∑ a : H, (((χ a)⁻¹ : kˣ) : k) • ρ a := by
  simp [charIdempotent_eq_sum, map_sum]

/-- The character projector is `(#H)⁻¹` times the character sum `∑_a χ(a)⁻¹ ρ(a)`. -/
theorem asAlgebraHom_charIdempotent_eq_smul_charSum (χ : H →* kˣ) :
    ρ.asAlgebraHom (charIdempotent χ) = Ring.inverse (Nat.card H : k) • ρ.charSum χ := by
  rw [asAlgebraHom_charIdempotent, charSum_eq_sum]

/-- The character projector of `χ` takes values in the joint eigenspace of `χ`: every `ρ(a)` acts
on its image by the scalar `χ(a)`. -/
theorem asAlgebraHom_charIdempotent_apply_mem (χ : H →* kˣ) (v : V) :
    ρ.asAlgebraHom (charIdempotent χ) v ∈ ρ.charEigenspace χ := by
  refine (ρ.mem_charEigenspace_iff χ).2 fun a ↦ ?_
  simpa only [map_mul, mul_apply_eq_comp, asAlgebraHom_single_one, map_smul, LinearMap.smul_apply]
    using congr(ρ.asAlgebraHom $(single_mul_charIdempotent χ a) v)

/-- If the character idempotents sum to one, the `ε`-eigenspace of an involution `c` is the
sum of the character eigenspaces with `χ(c) = ε`. -/
theorem eigenspace_eq_iSup_charEigenspace_of_sq_eq_one [NoZeroDivisors k] [Invertible (2 : k)]
    {ι : Type*} {s : Finset ι} {χ : ι → H →* kˣ} {c : H} {ε : k}
    (hs : ∑ i ∈ s, charIdempotent (χ i) = 1) (hc : c ^ 2 = 1) (hε : ε ^ 2 = 1) :
    End.eigenspace (ρ c) ε = ⨆ i ∈ s, ⨆ (_ : (χ i c : k) = ε), ρ.charEigenspace (χ i) := by
  classical
  apply le_antisymm
  · intro x hx
    have hinv : Function.Involutive (ρ c) := by
      have hmul : ρ c * ρ c = 1 := by rw [← map_mul, ← pow_two, hc, map_one]
      intro y
      simpa only [mul_apply_eq_comp, one_apply_eq_self] using LinearMap.congr_fun hmul y
    have hfix : halfOneAdd k (ε • ρ c) x = x := by
      simpa only [End.coe_eigenProjOfInvolutive_apply, halfOneAdd_def,
        LinearMap.smul_apply, LinearMap.add_apply, one_apply_eq_self] using
        congrArg Subtype.val (End.eigenProjOfInvolutive_apply_of_mem hinv (pow_two ε ▸ hε) ⟨x, hx⟩)
    have hsum := congrArg ρ.asAlgebraHom (sum_filter_charIdempotent_eq_halfOneAdd hs hc hε)
    rw [map_sum, map_halfOneAdd, map_smul, asAlgebraHom_single_one] at hsum
    rw [← hsum, LinearMap.sum_apply] at hfix
    rw [← hfix]
    refine Submodule.sum_mem _ fun i hi ↦ ?_
    obtain ⟨his, hiε⟩ := Finset.mem_filter.mp hi
    exact Submodule.mem_iSup_of_mem i <| Submodule.mem_iSup_of_mem his <|
      Submodule.mem_iSup_of_mem hiε (ρ.asAlgebraHom_charIdempotent_apply_mem (χ i) x)
  · refine iSup_le fun i ↦ iSup_le fun _ ↦ iSup_le fun hi ↦ ?_
    rw [← hi, charEigenspace_def]
    exact iInf_le _ c

/-- When `#H` is a unit, the character projector of `χ` fixes the joint eigenspace of `χ`. -/
theorem asAlgebraHom_charIdempotent_apply_of_mem (hH : IsUnit (Nat.card H : k))
    {χ : H →* kˣ} {v : V} (hv : v ∈ ρ.charEigenspace χ) :
    ρ.asAlgebraHom (charIdempotent χ) v = v := by
  have hv' := (ρ.mem_charEigenspace_iff χ).1 hv
  simp only [asAlgebraHom_charIdempotent, LinearMap.smul_apply, LinearMap.coe_sum,
    Finset.sum_apply, LinearMap.smul_apply, hv', smul_smul, Units.inv_mul, one_smul,
    Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, ← Nat.cast_smul_eq_nsmul k,
    Ring.inverse_mul_cancel _ hH]

/-- **Character projectors of distinct characters are orthogonal on joint eigenspaces**: over a
domain, the character projector of `χ` kills the joint eigenspace of every character `ψ ≠ χ`.
This needs no assumption on the order of `H`. -/
theorem asAlgebraHom_charIdempotent_apply_of_mem_of_ne [IsDomain k] {χ ψ : H →* kˣ}
    (hχψ : χ ≠ ψ) {v : V} (hv : v ∈ ρ.charEigenspace ψ) :
    ρ.asAlgebraHom (charIdempotent χ) v = 0 := by
  have hv' := (ρ.mem_charEigenspace_iff ψ).1 hv
  have hsum : ∑ a : H, (((χ a)⁻¹ : kˣ) : k) * (ψ a : k) = 0 := by
    have hne : (Units.coeHom k).comp (χ⁻¹ * ψ) ≠ 1 := fun h ↦ hχψ <| (inv_mul_eq_one.mp <|
      MonoidHom.ext fun a ↦ Units.ext <| by simpa using DFunLike.congr_fun h a)
    simpa using sum_hom_units_eq_zero _ hne
  simp only [asAlgebraHom_charIdempotent, LinearMap.smul_apply, LinearMap.coe_sum,
    Finset.sum_apply, hv', smul_smul, ← Finset.sum_smul, hsum, zero_smul, smul_zero]

/-- When `#H` is a unit, the image of the character projector of `χ` is the joint eigenspace of
`χ`, the `χ`-isotypic component of `ρ`. -/
theorem range_asAlgebraHom_charIdempotent (hH : IsUnit (Nat.card H : k)) (χ : H →* kˣ) :
    LinearMap.range (ρ.asAlgebraHom (charIdempotent χ)) = ρ.charEigenspace χ :=
  le_antisymm (LinearMap.range_le_iff_comap.2 <| Submodule.eq_top_iff'.2 fun v ↦
      asAlgebraHom_charIdempotent_apply_mem ρ χ v)
    fun v hv ↦ ⟨v, asAlgebraHom_charIdempotent_apply_of_mem ρ hH hv⟩

/-- **A complete orthogonal family of character idempotents decomposes a representation**: if the
idempotents `e_{χ_i}` of a finite family of characters form a complete orthogonal family of
`k[H]`, then `V` is the internal direct sum of the eigensubmodules `V^(χ_i)`. Completeness forces
`#H` to be a unit of `k`, since otherwise every `e_{χ_i}` vanishes. -/
theorem isInternal_charEigenspace_of_completeOrthogonalIdempotents {ι : Type*} [Fintype ι]
    [DecidableEq ι] {χ : ι → H →* kˣ}
    (he : CompleteOrthogonalIdempotents fun i ↦ charIdempotent (χ i)) :
    DirectSum.IsInternal fun i ↦ ρ.charEigenspace (χ i) := by
  have hH : IsUnit (Nat.card H : k) := by
    nontriviality k
    by_contra h
    have h1 := he.complete
    simp only [charIdempotent, Ring.inverse_non_unit _ h, zero_smul, Finset.sum_const_zero] at h1
    exact zero_ne_one h1
  have hrange (i : ι) :
      (ρ.asAlgebraHom (charIdempotent (χ i))) • (⊤ : Submodule k V) = ρ.charEigenspace (χ i) :=
    (Module.End.smul_top_eq_range _).trans (ρ.range_asAlgebraHom_charIdempotent hH _)
  simpa only [Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hrange] using
    isInternal_smul_top (S := k) (M := V) (he.map ρ.asAlgebraHom.toRingHom)

end Group

section Faithful

variable {k H V : Type*} [CommRing k] [IsDomain k] [Group H] [Finite H] [AddCommGroup V]
  [Module k V] (ρ : Representation k H V)

/-- **The decomposition by the powers of a faithful character**: if `χ : H →* kˣ` is injective,
`k` is a domain and `#H` is a unit of `k`, then `V` is the internal direct sum of the
eigensubmodules `V^(χ^i)` for `i < #H`. Unlike `Representation.isInternal_charEigenspace`, this
asks for no roots of unity in `k` beyond the values of `χ`. -/
theorem isInternal_charEigenspace_pow {χ : H →* kˣ} (hχ : Function.Injective χ)
    (hH : IsUnit (Nat.card H : k)) :
    DirectSum.IsInternal fun i : Fin (Nat.card H) ↦ ρ.charEigenspace (χ ^ (i : ℕ)) := by
  have : Fintype H := Fintype.ofFinite H
  exact ρ.isInternal_charEigenspace_of_completeOrthogonalIdempotents
    (completeOrthogonalIdempotents_charIdempotent_pow hχ hH)

end Faithful

section CommGroup

variable {k H V : Type*} [CommRing k] [IsDomain k] [CommGroup H] [Finite H]
  [HasEnoughRootsOfUnity k (Monoid.exponent H)] [AddCommGroup V] [Module k V]
  (ρ : Representation k H V)

/-- **The character decomposition of a representation**: for a finite commutative group `H` and a
domain `k` with enough roots of unity in which `#H` is a unit, `V` is the internal direct sum of
the eigensubmodules `V^χ` over the characters `χ : H →* kˣ`. The character projectors form a
complete orthogonal family of idempotents of `End V`, whose images are the `V^χ`. -/
theorem isInternal_charEigenspace [DecidableEq (H →* kˣ)] (hH : IsUnit (Nat.card H : k)) :
    DirectSum.IsInternal ρ.charEigenspace := by
  have : Fintype H := Fintype.ofFinite H
  exact ρ.isInternal_charEigenspace_of_completeOrthogonalIdempotents
    (completeOrthogonalIdempotents_charIdempotent hH)

end CommGroup

end Representation
