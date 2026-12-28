/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.BlochGroup.InversionSymbol
public import TauCeti.RingTheory.BlochGroup.Matsumoto
import TauCeti.Algebra.Group.Subgroup.ZPowers
import TauCeti.Algebra.Ring.Card

/-!
# The exterior Bloch group

Let `A` be a commutative ring and write `U(A) = Additive Aˣ`. The Bloch boundary
`∂ : P(A) → antisymSquare ℤ U(A)`, `[x] ↦ x ∧ (1 - x)`, has the Bloch group `B(A)` as its kernel.
Following it by the exterior projection `antisymSquare ℤ U(A) → ⋀[ℤ]^2 U(A)`, which kills the
diagonal classes `a ∧ a`, gives a second boundary, whose kernel is the *exterior Bloch group*
$\tilde{B}(A)$. Over a field this is the group that Calegari, Garoufalidis and Zagier call
Suslin's Bloch group. It contains `B(A)`, in general strictly: over `𝔽₅` the symbol `[3]` lies in
$\tilde{B}(\mathbb{F}_5) = P(\mathbb{F}_5)$ but not in `B(𝔽₅)`. This and further checks, over
algebraically closed fields and over `ℚ`, are in `TauCeti.Examples.RingTheory.BlochGroup.Exterior`.

The kernel of the exterior projection is the image of the injective diagonal map
`Aˣ/Aˣ² → antisymSquare ℤ U(A)`, `a ↦ a ∧ a`, where `Aˣ/Aˣ²` is
`TauCeti.ElementaryTwoQuotient Aˣ`. So the boundary of $\xi \in \tilde{B}(A)$ is `a ∧ a` for a
unique class `a ∈ Aˣ/Aˣ²`, the *diagonal class* of `ξ`, and `ξ ∈ B(A)` exactly when it vanishes.
A class `a` occurs exactly when `a ∧ a` is a boundary. Over a field `F`, Matsumoto exactness of the
Bloch boundary says that this happens exactly when the symbol `{a, a} = {-1, a}` vanishes in
`K₂(F)`. This gives the exact sequence

$0 \to B(F) \to \tilde{B}(F) \to F^\times/F^{\times 2} \to K_2(F)$, `a ↦ {-1, a}`,

and so $\tilde{B}(F)/B(F)$ is isomorphic to the group of classes `a ∈ Fˣ/Fˣ²` with
`{-1, a} = 0`. This is all of `Fˣ/Fˣ²` for a finite field, whose `K₂` vanishes, and it is zero
when every unit is a square, for instance over `ℂ`.

## Main definitions

* `TauCeti.exteriorBlochGroup A`: the exterior Bloch group $\tilde{B}(A)$, a subgroup of `P(A)`.
* `TauCeti.exteriorBlochGroup.map`: the homomorphism induced by a ring homomorphism.
* `TauCeti.exteriorBlochGroup.diagClass A`: the diagonal class
  $\tilde{B}(A) \to A^\times/A^{\times 2}$.
* `TauCeti.exteriorBlochGroup.quotientBlochGroupEquiv F`: the isomorphism from
  $\tilde{B}(F)/B(F)$ onto the kernel of `Fˣ/Fˣ² → K₂(F)`.

## Main results

* `TauCeti.mem_exteriorBlochGroup`: $z \in \tilde{B}(A)$ exactly when the exterior projection of
  `∂z` vanishes.
* `TauCeti.blochGroup_le_exteriorBlochGroup`: $B(A) \le \tilde{B}(A)$.
* `TauCeti.two_nsmul_mem_blochGroup_of_mem_exteriorBlochGroup`: $2\tilde{B}(A) \le B(A)$.
* `TauCeti.map_mem_exteriorBlochGroup`: a ring homomorphism maps $\tilde{B}(A)$ into
  $\tilde{B}(B)$.
* `TauCeti.exteriorBlochGroup.diagModTwo_diagClass`: the boundary of `ξ` is the diagonal class of
  `diagClass A ξ`.
* `TauCeti.exteriorBlochGroup.diagClass_map`: the diagonal class is natural in ring
  homomorphisms.
* `TauCeti.exteriorBlochGroup.exact_inclusion_diagClass`:
  $0 \to B(A) \to \tilde{B}(A) \to A^\times/A^{\times 2}$ is exact.
* `TauCeti.exteriorBlochGroup.mem_range_diagClass_iff`: `a` is a diagonal class exactly when
  `a ∧ a` is a boundary.
* `TauCeti.exteriorBlochGroup.exact_diagClass_negOneSymbol`:
  $\tilde{B}(F) \to F^\times/F^{\times 2} \to K_2(F)$ is exact.
* `TauCeti.exteriorBlochGroup.diagClass_surjective`: over a finite field every class in `Fˣ/Fˣ²`
  is a diagonal class.
* `TauCeti.exteriorBlochGroup_eq_blochGroup`: $\tilde{B}(A) = B(A)$ when every unit of `A` is a
  square.
* `TauCeti.exteriorBlochGroup_eq_top`: $\tilde{B}(A) = P(A)$ when the unit group of `A` is
  cyclic, for instance when `A` is a finite field.
* `TauCeti.preBlochInvSubgroup_addSubgroupOf_eq_zmultiples`: over a field with `⟨-1⟩ ≠ 0`, the sums
  of inversion symbols `⟨x⟩ = [x] + [x⁻¹]` in a subgroup of $\tilde{B}(F)$ containing `⟨-1⟩` are the
  multiples of `⟨-1⟩`. If `|F| ≥ 4`, there are two of them
  (`TauCeti.card_preBlochInvSubgroup_addSubgroupOf`).

## References

* F. Calegari, S. Garoufalidis and D. Zagier, *Bloch groups, algebraic K-theory, units, and Nahm's
  conjecture*, arXiv:1712.04887v3 (2021), Definition 2.1.
* C. Weibel, *The K-book: an introduction to algebraic K-theory*, Graduate Studies in
  Mathematics **145**, AMS, 2013, Chapter VI, opening of §5 and Definition 5.1.
-/

public section

open Additive

namespace TauCeti

open antisymSquare

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]

/-! ### The exterior Bloch group -/

variable (A) in
/-- The *exterior Bloch group* $\tilde{B}(A)$ of a commutative ring `A`: the kernel of the composite
`P(A) → antisymSquare ℤ (Additive Aˣ) → ⋀[ℤ]^2 (Additive Aˣ)` of the Bloch boundary with the
exterior projection, which sends `[x]` to `x ∧ (1 - x)` in the exterior square. Over a field it is
the group that Calegari, Garoufalidis and Zagier call Suslin's Bloch group. It contains the Bloch
group `B(A)` (`TauCeti.blochGroup_le_exteriorBlochGroup`), in general strictly. -/
noncomputable def exteriorBlochGroup : AddSubgroup (preBloch A) :=
  ((toExterior ℤ (Additive Aˣ)).toAddMonoidHom.comp (preBloch.boundary A)).ker

/-- An element of the pre-Bloch group lies in the exterior Bloch group exactly when the exterior
projection of its boundary vanishes. -/
@[simp]
theorem mem_exteriorBlochGroup {z : preBloch A} :
    z ∈ exteriorBlochGroup A ↔ toExterior ℤ (Additive Aˣ) (preBloch.boundary A z) = 0 :=
  Iff.rfl

variable (A) in
/-- The Bloch group is contained in the exterior Bloch group. -/
theorem blochGroup_le_exteriorBlochGroup : blochGroup A ≤ exteriorBlochGroup A := fun z hz ↦ by
  rw [mem_exteriorBlochGroup, mem_blochGroup.1 hz, map_zero]

/-- The homomorphism of pre-Bloch groups induced by a ring homomorphism maps the exterior Bloch
group into the exterior Bloch group. -/
theorem map_mem_exteriorBlochGroup (f : A →+* B) {z : preBloch A}
    (hz : z ∈ exteriorBlochGroup A) : preBloch.map f z ∈ exteriorBlochGroup B := by
  rw [mem_exteriorBlochGroup] at hz ⊢
  rw [preBloch.boundary_map, toExterior_map, hz, map_zero]

/-- Twice an element of the exterior Bloch group lies in the Bloch group: its boundary is a diagonal
class `a ∧ a`, which is killed by two. -/
theorem two_nsmul_mem_blochGroup_of_mem_exteriorBlochGroup {z : preBloch A}
    (hz : z ∈ exteriorBlochGroup A) : 2 • z ∈ blochGroup A := by
  obtain ⟨a, ha⟩ := (toExterior_eq_zero_iff _).1 (mem_exteriorBlochGroup.1 hz)
  rw [mem_blochGroup, map_nsmul, ← ha, diag_apply, two_nsmul_mk_self]

namespace exteriorBlochGroup

/-- The homomorphism of exterior Bloch groups induced by a ring homomorphism `f : A →+* B`, the
restriction of `TauCeti.preBloch.map f`. -/
noncomputable def map (f : A →+* B) : exteriorBlochGroup A →+ exteriorBlochGroup B :=
  ((preBloch.map f).comp (exteriorBlochGroup A).subtype).codRestrict _ fun z ↦
    map_mem_exteriorBlochGroup f z.property

/-- The induced homomorphism of exterior Bloch groups is `TauCeti.preBloch.map f` on the
underlying elements. -/
@[simp]
theorem coe_map (f : A →+* B) (z : exteriorBlochGroup A) :
    (map f z : preBloch B) = preBloch.map f z :=
  (rfl)

/-- The identity ring homomorphism induces the identity of the exterior Bloch group. -/
@[simp]
theorem map_id : map (RingHom.id A) = AddMonoidHom.id (exteriorBlochGroup A) := by
  ext z
  simp

/-- The induced homomorphisms of exterior Bloch groups compose. -/
theorem map_comp (g : B →+* C) (f : A →+* B) : map (g.comp f) = (map g).comp (map f) := by
  ext z
  simp [preBloch.map_comp]

/-! ### The diagonal class -/

variable (A) in
/-- The *diagonal class* $\tilde{B}(A) \to A^\times/A^{\times 2}$. The boundary of an element `ξ`
of the exterior Bloch group lies in the kernel of the exterior projection, which is the image of
the injective diagonal map `Aˣ/Aˣ² → antisymSquare ℤ (Additive Aˣ)`, `a ↦ a ∧ a`; so
`∂ξ = a ∧ a` for a unique class `a`, and `ξ` is sent to `a`
(`TauCeti.exteriorBlochGroup.diagModTwo_diagClass`). Its kernel is the Bloch group
(`TauCeti.exteriorBlochGroup.exact_inclusion_diagClass`). -/
noncomputable def diagClass : exteriorBlochGroup A →+ ElementaryTwoQuotient Aˣ :=
  (AddMonoidHom.ofInjective (diagModTwo_injective (A := Additive Aˣ))).symm.toAddMonoidHom.comp <|
    ((preBloch.boundary A).comp (exteriorBlochGroup A).subtype).codRestrict _ fun ξ ↦
      AddMonoidHom.mem_range.mpr <|
        (exact_diagModTwo_toExterior _).1 (mem_exteriorBlochGroup.mp ξ.property)

/-- The boundary of an element `ξ` of the exterior Bloch group is the diagonal class `a ∧ a` of its
diagonal class `a`. -/
@[simp]
theorem diagModTwo_diagClass (ξ : exteriorBlochGroup A) :
    diagModTwo (Additive Aˣ) (diagClass A ξ) = preBloch.boundary A ξ := by
  -- Unfold `diagClass` into the inverse of the range equivalence of `diagModTwo`, applied to the
  -- boundary of `ξ` restricted to that range.
  simp only [diagClass, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    AddMonoidHom.apply_ofInjective_symm, AddMonoidHom.codRestrict_apply, AddSubgroup.coe_subtype]

/-- The diagonal class of `ξ` is `u` exactly when the boundary of `ξ` is the diagonal class of
`u`. -/
theorem diagClass_eq_iff {ξ : exteriorBlochGroup A} {u : ElementaryTwoQuotient Aˣ} :
    diagClass A ξ = u ↔ diagModTwo (Additive Aˣ) u = preBloch.boundary A ξ := by
  rw [← diagModTwo_diagClass, diagModTwo_injective.eq_iff, eq_comm]

/-- The diagonal class of `ξ` is the class of the unit `a` exactly when `∂ξ = a ∧ a`. -/
theorem diagClass_eq_elementaryTwoQuotientMk_iff {ξ : exteriorBlochGroup A} {a : Aˣ} :
    diagClass A ξ = elementaryTwoQuotientMk a ↔
      preBloch.boundary A ξ = antisymSquare.mk ℤ _ (ofMul a) (ofMul a) := by
  rw [diagClass_eq_iff, diagModTwo_elementaryTwoQuotientMk, eq_comm]

/-- An element of the exterior Bloch group lies in the Bloch group exactly when its diagonal class
vanishes. -/
theorem diagClass_eq_zero_iff {ξ : exteriorBlochGroup A} :
    diagClass A ξ = 0 ↔ (ξ : preBloch A) ∈ blochGroup A := by
  rw [diagClass_eq_iff, map_zero, eq_comm, mem_blochGroup]

variable (A) in
/-- The kernel of the diagonal class is the Bloch group, as a subgroup of the exterior Bloch
group. -/
theorem ker_diagClass :
    (diagClass A).ker = (blochGroup A).addSubgroupOf (exteriorBlochGroup A) := by
  ext ξ
  rw [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf, diagClass_eq_zero_iff]

/-- **Naturality of the diagonal class**: the diagonal class of the image of `ξ` under a ring
homomorphism `f : A →+* B` is the image of the diagonal class of `ξ` under the induced map
`Aˣ/Aˣ² → Bˣ/Bˣ²`. -/
@[simp]
theorem diagClass_map (f : A →+* B) (ξ : exteriorBlochGroup A) :
    diagClass B (map f ξ) =
      elementaryTwoQuotientMap (Units.map (f : A →* B)) (diagClass A ξ) := by
  rw [diagClass_eq_iff, coe_map, preBloch.boundary_map, ← diagModTwo_diagClass]
  obtain ⟨a, ha⟩ := elementaryTwoQuotientMk_surjective (diagClass A ξ)
  -- Both sides compute on `a` by `elementaryTwoQuotientMap_mk`,
  -- `diagModTwo_elementaryTwoQuotientMk` and `antisymSquare.map_mk`.
  rw [← ha]
  simp

variable (A) in
/-- **The Bloch group in the exterior Bloch group.** The sequence
$0 \to B(A) \to \tilde{B}(A) \to A^\times/A^{\times 2}$ is exact at $\tilde{B}(A)$: an element of
the exterior Bloch group lies in the Bloch group exactly when its diagonal class vanishes. The
inclusion $B(A) \to \tilde{B}(A)$ is injective (`AddSubgroup.inclusion_injective`). -/
theorem exact_inclusion_diagClass :
    Function.Exact (AddSubgroup.inclusion (blochGroup_le_exteriorBlochGroup A)) (diagClass A) :=
  fun ξ ↦ diagClass_eq_zero_iff.trans
    ⟨fun h ↦ ⟨⟨ξ, h⟩, rfl⟩, by rintro ⟨z, rfl⟩; exact z.property⟩

/-- A class `u ∈ Aˣ/Aˣ²` is the diagonal class of an element of the exterior Bloch group exactly
when its diagonal `u ∧ u` is a boundary. -/
theorem mem_range_diagClass_iff {u : ElementaryTwoQuotient Aˣ} :
    u ∈ Set.range (diagClass A) ↔
      diagModTwo (Additive Aˣ) u ∈ Set.range (preBloch.boundary A) := by
  refine ⟨fun ⟨ξ, hξ⟩ ↦ ⟨ξ, hξ ▸ (diagModTwo_diagClass ξ).symm⟩, fun ⟨z, hz⟩ ↦ ?_⟩
  refine ⟨⟨z, ?_⟩, diagClass_eq_iff.2 hz.symm⟩
  rw [mem_exteriorBlochGroup, hz]
  exact (exact_diagModTwo_toExterior _).2 ⟨u, rfl⟩

end exteriorBlochGroup

/-! ### The exact sequence over a field -/

section Field

variable {F : Type*} [Field F]

namespace exteriorBlochGroup

variable (F) in
/-- **The exact sequence at `Fˣ/Fˣ²`.** The sequence
$\tilde{B}(F) \to F^\times/F^{\times 2} \to K_2(F)$ is exact: a class `a` is the diagonal class of
an element of the exterior Bloch group exactly when `{-1, a} = 0`. This is Matsumoto exactness of
the Bloch boundary (`TauCeti.preBloch.exact_boundary_toSymbolGroup`) at the diagonal classes. -/
theorem exact_diagClass_negOneSymbol :
    Function.Exact (diagClass F) (SymbolGroup.negOneSymbol F) := fun u ↦ by
  rw [← toSymbolGroup_diagModTwo]
  exact (preBloch.exact_boundary_toSymbolGroup (diagModTwo _ u)).trans mem_range_diagClass_iff.symm

variable (F) in
/-- The image of the diagonal class is the kernel of `Fˣ/Fˣ² → K₂(F)`, `a ↦ {-1, a}`. -/
theorem range_diagClass : (diagClass F).range = (SymbolGroup.negOneSymbol F).ker :=
  (exact_diagClass_negOneSymbol F).addMonoidHom_ker_eq.symm

variable (F) in
/-- **The exterior Bloch group modulo the Bloch group.** The diagonal class induces an isomorphism
from $\tilde{B}(F)/B(F)$ onto the group of classes `a ∈ Fˣ/Fˣ²` with `{-1, a} = 0` in `K₂(F)`. -/
noncomputable def quotientBlochGroupEquiv :
    exteriorBlochGroup F ⧸ (blochGroup F).addSubgroupOf (exteriorBlochGroup F) ≃+
      (SymbolGroup.negOneSymbol F).ker :=
  (QuotientAddGroup.liftEquiv _ (diagClass F).rangeRestrict_surjective
    (by rw [AddMonoidHom.ker_rangeRestrict, ker_diagClass])).trans
      (AddEquiv.addSubgroupCongr (range_diagClass F))

/-- The isomorphism $\tilde{B}(F)/B(F) \simeq \ker(F^\times/F^{\times 2} \to K_2(F))$ sends the
class of `ξ` to its diagonal class. -/
@[simp]
theorem coe_quotientBlochGroupEquiv_mk (ξ : exteriorBlochGroup F) :
    (quotientBlochGroupEquiv F (QuotientAddGroup.mk ξ) : ElementaryTwoQuotient Fˣ) =
      diagClass F ξ := by
  simp [quotientBlochGroupEquiv]

/-- Over a finite field every class in `Fˣ/Fˣ²` is a diagonal class, since `K₂` of a finite field
vanishes: so $\tilde{B}(F)/B(F)$ is isomorphic to `Fˣ/Fˣ²`. -/
theorem diagClass_surjective [Finite F] : Function.Surjective (diagClass F) := fun _ ↦
  mem_range_diagClass_iff.2 (preBloch.boundary_surjective _)

end exteriorBlochGroup

end Field

/-! ### Unit groups of special form -/

/-- If every unit of `A` is a square, for instance if `A` is an algebraically closed field such as
`ℂ`, the exterior Bloch group is the Bloch group: the kernel of the exterior projection consists of
the diagonal classes `a ∧ a`, and `a ∧ a` vanishes when `a` is a square
(`TauCeti.antisymSquare.mk_ofMul_self_eq_zero_iff`). -/
theorem exteriorBlochGroup_eq_blochGroup (h : ∀ u : Aˣ, IsSquare u) :
    exteriorBlochGroup A = blochGroup A := by
  refine le_antisymm (fun z hz ↦ ?_) (blochGroup_le_exteriorBlochGroup A)
  obtain ⟨a, ha⟩ := (toExterior_eq_zero_iff _).1 (mem_exteriorBlochGroup.1 hz)
  obtain ⟨u, rfl⟩ := ofMul.surjective a
  rw [mem_blochGroup, ← ha, diag_apply, mk_ofMul_self_eq_zero_iff]
  exact h u

/-- If the unit group of `A` is cyclic, for instance if `A` is a finite field, every element of the
pre-Bloch group lies in the exterior Bloch group, since the exterior square of a cyclic group
vanishes. -/
theorem exteriorBlochGroup_eq_top [IsCyclic Aˣ] : exteriorBlochGroup A = ⊤ :=
  eq_top_iff.2 fun z _ ↦ by
    rw [mem_exteriorBlochGroup, toExterior_eq_zero_of_isAddCyclic, LinearMap.zero_apply]

/-! ### Inversion symbols in the exterior Bloch group -/

section InversionSymbol

variable {F : Type*} [Field F]

/-- Let `F` be a field with `⟨-1⟩ ≠ 0`. The sums of inversion symbols `⟨x⟩ = [x] + [x⁻¹]` lying in a
subgroup `K` of the exterior Bloch group that contains `⟨-1⟩`, such as the Bloch group, are the
multiples of `⟨-1⟩`. -/
theorem preBlochInvSubgroup_addSubgroupOf_eq_zmultiples (h : preBlochInvSymbol (-1 : F) ≠ 0)
    {K : AddSubgroup (preBloch F)} (hK : preBlochInvSymbol (-1 : F) ∈ K)
    (hKB : K ≤ exteriorBlochGroup F) :
    (preBlochInvSubgroup F).addSubgroupOf K = AddSubgroup.zmultiples ⟨_, hK⟩ := by
  rw [AddSubgroup.zmultiples_eq_addSubgroupOf]
  refine le_antisymm (fun z hz ↦ ?_) (AddSubgroup.addSubgroupOf_mono K
    (AddSubgroup.zmultiples_le_of_mem (preBlochInvSymbol_mem_preBlochInvSubgroup _)))
  rw [AddSubgroup.mem_addSubgroupOf] at hz ⊢
  by_cases hF : 4 ≤ ENat.card F
  · rw [← range_preBlochInvSymbolHom hF] at hz
    obtain ⟨u, hu⟩ := hz
    have htwo (v : Additive Fˣ) : preBlochInvSymbolHom F hF (2 • v) = 0 := by
      rw [map_nsmul, preBlochInvSymbolHom_apply, two_nsmul_preBlochInvSymbol hF]
    have hneg : preBlochInvSymbolHom F hF (ofMul (-1)) = preBlochInvSymbol (-1) := by simp
    -- The exterior boundary of `⟨u⟩` is `u ∧ (-u) = u ∧ (-1)`, and `-1` is not a square.
    have hwedge : toExterior ℤ _ (mk ℤ _ u (ofMul (-1))) = 0 := by
      have hz := mem_exteriorBlochGroup.1 (hKB z.property)
      rwa [← hu, preBlochInvSymbolHom_apply, preBloch.boundary_preBlochInvSymbol, ← mul_neg_one,
        ofMul_mul, ofMul_toMul, map_add, map_add, toExterior_mk_self, zero_add] at hz
    rw [← hu]
    rcases exists_eq_two_nsmul_or_exists_sub_eq_two_nsmul hwedge
      (fun ⟨v, hv⟩ ↦ h (by rw [← hneg, hv, htwo])) with ⟨v, rfl⟩ | ⟨v, hv⟩
    · rw [htwo]
      exact zero_mem _
    · rw [eq_add_of_sub_eq hv, map_add, htwo, zero_add, hneg]
      exact AddSubgroup.mem_zmultiples _
  · -- Every element of `F` is `0`, `1` or `-1`, and `⟨0⟩ = ⟨1⟩ = 0`.
    refine preBlochInvSubgroup_le_iff.2 (fun x ↦ ?_) hz
    rcases eq_or_ne x 0 with rfl | hx0
    · simp
    rcases eq_or_ne x 1 with rfl | hx1
    · simp
    rcases eq_or_ne x (-1) with rfl | hx
    · exact AddSubgroup.mem_zmultiples _
    exact absurd (four_le_enatCard_of_ne_zero_of_ne_one_of_ne_neg_one hx0 hx1 hx) hF

/-- Let `F` have at least four elements. If `⟨-1⟩ ≠ 0`, every subgroup of the exterior Bloch group
that contains `⟨-1⟩` contains exactly two sums of inversion symbols, namely `0` and `⟨-1⟩`. -/
theorem card_preBlochInvSubgroup_addSubgroupOf (hF : 4 ≤ ENat.card F)
    (h : preBlochInvSymbol (-1 : F) ≠ 0) {K : AddSubgroup (preBloch F)}
    (hK : preBlochInvSymbol (-1 : F) ∈ K) (hKB : K ≤ exteriorBlochGroup F) :
    Nat.card ((preBlochInvSubgroup F).addSubgroupOf K) = 2 := by
  rw [preBlochInvSubgroup_addSubgroupOf_eq_zmultiples h hK hKB, Nat.card_zmultiples,
    AddSubgroup.addOrderOf_mk, addOrderOf_eq_prime (two_nsmul_preBlochInvSymbol hF _) h]

end InversionSymbol

end TauCeti
