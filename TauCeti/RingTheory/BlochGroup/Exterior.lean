/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.ElementaryTwoQuotient.Basic
public import TauCeti.RingTheory.BlochGroup.Matsumoto
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.IntegralDomain
import TauCeti.RingTheory.BlochGroup.InversionSymbol

/-!
# The exterior Bloch group

Let `A` be a commutative ring and write `U(A) = Additive Aˣ`. The Bloch boundary
`∂ : P(A) → antisymSquare ℤ U(A)`, `[x] ↦ x ∧ (1 - x)`, has the Bloch group `B(A)` as its kernel.
Following it by the exterior projection `antisymSquare ℤ U(A) → ⋀[ℤ]^2 U(A)`, which kills the
diagonal classes `a ∧ a`, gives a second boundary, whose kernel is the *exterior Bloch group*
$\tilde{B}(A)$. Over a field this is the group that Calegari, Garoufalidis and Zagier call
Suslin's Bloch group. It contains `B(A)`, in general strictly: over `𝔽₅` the symbol `[3]` lies in
$\tilde{B}(\mathbb{F}_5) = P(\mathbb{F}_5)$ but not in `B(𝔽₅)`.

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
* `TauCeti.SymbolGroup.negOneSymbol F`: the homomorphism `Fˣ/Fˣ² → K₂(F)`, `a ↦ {-1, a}`.
* `TauCeti.exteriorBlochGroup.quotientBlochGroupEquiv F`: the isomorphism from
  $\tilde{B}(F)/B(F)$ onto the kernel of `Fˣ/Fˣ² → K₂(F)`.

## Main results

* `TauCeti.mem_exteriorBlochGroup`: $z \in \tilde{B}(A)$ exactly when the exterior projection of
  `∂z` vanishes.
* `TauCeti.blochGroup_le_exteriorBlochGroup`: $B(A) \le \tilde{B}(A)$.
* `TauCeti.map_mem_exteriorBlochGroup`: a ring homomorphism maps $\tilde{B}(A)$ into
  $\tilde{B}(B)$.
* `TauCeti.exteriorBlochGroup.diagModTwo_diagClass`: the boundary of `ξ` is the diagonal class of
  `diagClass A ξ`.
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

/-- The diagonal map `G/G² → antisymSquare ℤ (Additive G)` sends the class of `g` to `g ∧ g`. -/
@[simp]
theorem antisymSquare.diagModTwo_elementaryTwoQuotientMk {G : Type*} [CommGroup G] (g : G) :
    diagModTwo (Additive G) (elementaryTwoQuotientMk g) =
      antisymSquare.mk ℤ _ (ofMul g) (ofMul g) := by
  rw [elementaryTwoQuotientMk_eq_mkQ, ← diag_apply]
  exact diagModTwo_mkQ (ofMul g)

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
      (exact_diagModTwo_toExterior _).1 ξ.property

/-- The boundary of an element `ξ` of the exterior Bloch group is the diagonal class `a ∧ a` of its
diagonal class `a`. -/
@[simp]
theorem diagModTwo_diagClass (ξ : exteriorBlochGroup A) :
    diagModTwo (Additive Aˣ) (diagClass A ξ) = preBloch.boundary A ξ :=
  congrArg Subtype.val ((AddMonoidHom.ofInjective diagModTwo_injective).apply_symm_apply _)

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

variable (F : Type*) [Field F]

/-- The homomorphism `Fˣ/Fˣ² → K₂(F)`, `a ↦ {-1, a}`, into Matsumoto's presentation
`SymbolGroup F` of `K₂(F)` (`TauCeti.SymbolGroup.negOneSymbol_elementaryTwoQuotientMk`). It is
the diagonal map `a ↦ a ∧ a` followed by `a ∧ b ↦ {a, b}`, since `{a, a} = {-1, a}`. -/
noncomputable def SymbolGroup.negOneSymbol : ElementaryTwoQuotient Fˣ →+ SymbolGroup F :=
  (antisymSquare.toSymbolGroup F).toAddMonoidHom.comp (diagModTwo (Additive Fˣ))

variable {F}

/-- The homomorphism `Fˣ/Fˣ² → K₂(F)` is the diagonal map followed by the map onto the symbol
group. -/
theorem antisymSquare.toSymbolGroup_diagModTwo (u : ElementaryTwoQuotient Fˣ) :
    antisymSquare.toSymbolGroup F (diagModTwo (Additive Fˣ) u) = SymbolGroup.negOneSymbol F u :=
  (rfl)

/-- The homomorphism `Fˣ/Fˣ² → K₂(F)` sends the class of `a` to the symbol `{-1, a}`. -/
@[simp]
theorem SymbolGroup.negOneSymbol_elementaryTwoQuotientMk (a : Fˣ) :
    SymbolGroup.negOneSymbol F (elementaryTwoQuotientMk a) = SymbolGroup.symbol (-1) a := by
  rw [← antisymSquare.toSymbolGroup_diagModTwo, diagModTwo_elementaryTwoQuotientMk,
    toSymbolGroup_mk, SymbolGroup.symbol_self,
    SymbolGroup.isSteinbergPairing_symbol.map_neg_one_left]

namespace exteriorBlochGroup

variable (F) in
/-- **The exact sequence at `Fˣ/Fˣ²`.** The sequence
$\tilde{B}(F) \to F^\times/F^{\times 2} \to K_2(F)$ is exact: a class `a` is the diagonal class of
an element of the exterior Bloch group exactly when `{-1, a} = 0`. This is Matsumoto exactness of
the Bloch boundary (`TauCeti.preBloch.exact_boundary_toSymbolGroup`) at the diagonal classes. -/
theorem exact_diagClass_negOneSymbol :
    Function.Exact (diagClass F) (SymbolGroup.negOneSymbol F) := fun u ↦
  (preBloch.exact_boundary_toSymbolGroup (diagModTwo _ u)).trans mem_range_diagClass_iff.symm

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
  (QuotientAddGroup.quotientAddEquivOfEq (ker_diagClass F).symm).trans <|
    (QuotientAddGroup.quotientKerEquivRange (diagClass F)).trans <|
      AddEquiv.addSubgroupCongr (range_diagClass F)

/-- The isomorphism $\tilde{B}(F)/B(F) \simeq \ker(F^\times/F^{\times 2} \to K_2(F))$ sends the
class of `ξ` to its diagonal class. -/
@[simp]
theorem coe_quotientBlochGroupEquiv_mk (ξ : exteriorBlochGroup F) :
    (quotientBlochGroupEquiv F (QuotientAddGroup.mk ξ) : ElementaryTwoQuotient Fˣ) =
      diagClass F ξ :=
  (rfl)

/-- Over a finite field every class in `Fˣ/Fˣ²` is a diagonal class, since `K₂` of a finite field
vanishes: so $\tilde{B}(F)/B(F)$ is isomorphic to `Fˣ/Fˣ²`. -/
theorem diagClass_surjective [Finite F] : Function.Surjective (diagClass F) := fun _ ↦
  mem_range_diagClass_iff.2 (preBloch.boundary_surjective _)

end exteriorBlochGroup

end Field

/-! ### Unit groups of special form -/

/-- If every unit of `A` is a square, for instance if `A` is an algebraically closed field such as
`ℂ`, the exterior Bloch group is the Bloch group: the kernel of the exterior projection consists of
the diagonal classes `a ∧ a`, and these vanish when `a` is divisible by two. -/
theorem exteriorBlochGroup_eq_blochGroup (h : ∀ u : Aˣ, IsSquare u) :
    exteriorBlochGroup A = blochGroup A := by
  refine le_antisymm (fun z hz ↦ ?_) (blochGroup_le_exteriorBlochGroup A)
  obtain ⟨a, ha⟩ := (toExterior_eq_zero_iff _).1 (mem_exteriorBlochGroup.1 hz)
  obtain ⟨r, hr⟩ := h a.toMul
  rw [mem_blochGroup, ← ha, diag_eq_zero_iff]
  exact ⟨ofMul r, by rw [two_nsmul, ← ofMul_mul, ← hr, ofMul_toMul]⟩

/-- If the unit group of `A` is cyclic, for instance if `A` is a finite field, every element of the
pre-Bloch group lies in the exterior Bloch group, since the exterior square of a cyclic group
vanishes. -/
theorem exteriorBlochGroup_eq_top [IsCyclic Aˣ] : exteriorBlochGroup A = ⊤ :=
  eq_top_iff.2 fun z _ ↦ by
    rw [mem_exteriorBlochGroup, toExterior_eq_zero_of_isAddCyclic, LinearMap.zero_apply]

/-! ### Examples -/

/-- Over `𝔽₅` the Bloch group is strictly smaller than the exterior Bloch group. The exterior Bloch
group is all of `P(𝔽₅)`, since `𝔽₅ˣ` is cyclic, while the symbol `[3]` is not in the Bloch group:
its boundary is the diagonal class `3 ∧ 3`, which is nonzero because `3` is not a square in
`𝔽₅`. -/
example : blochGroup (ZMod 5) < exteriorBlochGroup (ZMod 5) := by
  have : IsCyclic (ZMod 5)ˣ := by
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    infer_instance
  refine lt_of_le_of_ne (blochGroup_le_exteriorBlochGroup _) fun h ↦ ?_
  have h3 : preBlochSymbol (3 : ZMod 5) ∈ blochGroup (ZMod 5) := by
    rw [h, exteriorBlochGroup_eq_top]
    exact AddSubgroup.mem_top _
  obtain ⟨u, hu⟩ : ∃ u : (ZMod 5)ˣ, (u : ZMod 5) = 3 := ⟨⟨3, 2, by decide, by decide⟩, rfl⟩
  rw [mem_blochGroup, ← hu, preBloch.boundary_preBlochSymbol_coe (v := u) (by rw [hu]; decide),
    ← diag_apply, diag_eq_zero_iff] at h3
  obtain ⟨c, hc⟩ := h3
  have hc3 : (c.toMul : ZMod 5) ^ 2 = 3 := by
    rw [← Units.val_pow_eq_pow_val, ← toMul_nsmul, ← hc, toMul_ofMul, hu]
  exact (by decide : ∀ a : ZMod 5, a ^ 2 ≠ 3) _ hc3

/-- Over an algebraically closed field, for instance `ℂ`, every unit is a square, so the exterior
Bloch group is the Bloch group. -/
example {K : Type*} [Field K] [IsAlgClosed K] : exteriorBlochGroup K = blochGroup K :=
  exteriorBlochGroup_eq_blochGroup fun _ ↦ Units.isSquare_coe_iff.1 (IsAlgClosed.isSquare _)

/-- Over `ℚ` the inversion symbol `⟨2⟩ = [2] + [1/2]` is not in the exterior Bloch group. Its
boundary is `2 ∧ (-2)` (`TauCeti.preBloch.boundary_preBlochInvSymbol`), and the alternating form
`(a, b) ↦ s(a) v₂(b) + v₂(a) s(b)` with values in `ZMod 2`, where `s` is the sign and `v₂` the
`2`-adic valuation, takes the value `1` on it. -/
example : preBlochInvSymbol (2 : ℚ) ∉ exteriorBlochGroup ℚ := by
  let s : Additive ℚˣ →+ ZMod 2 :=
    AddMonoidHom.mk' (fun a ↦ if (a.toMul : ℚ) < 0 then 1 else 0) fun a b ↦ by
      rcases a.toMul.ne_zero.lt_or_gt with ha | ha <;>
        rcases b.toMul.ne_zero.lt_or_gt with hb | hb <;>
        simp [ha, hb, ha.not_gt, hb.not_gt, mul_neg_iff, CharTwo.add_self_eq_zero]
  let v : Additive ℚˣ →+ ZMod 2 :=
    AddMonoidHom.mk' (fun a ↦ (padicValRat 2 a.toMul : ZMod 2)) fun a b ↦ by
      simp [padicValRat.mul a.toMul.ne_zero b.toMul.ne_zero]
  let ω := (LinearMap.mul ℤ (ZMod 2)).compl₁₂ s.toIntLinearMap v.toIntLinearMap +
    (LinearMap.mul ℤ (ZMod 2)).compl₁₂ v.toIntLinearMap s.toIntLinearMap
  have hω : ω.IsAlt := fun a ↦ by
    simp only [ω, LinearMap.add_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply']
    rw [mul_comm]
    exact CharTwo.add_self_eq_zero _
  rw [show (2 : ℚ) = ((Units.mk0 (2 : ℚ) two_ne_zero : ℚˣ) : ℚ) from rfl, mem_exteriorBlochGroup,
    preBloch.boundary_preBlochInvSymbol, toExterior_mk]
  intro h
  have h2 := congrArg (exteriorPower.alternatingMapLinearEquiv hω.toAlternatingMap) h
  rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, LinearMap.IsAlt.toAlternatingMap_apply,
    map_zero] at h2
  have hv : padicValRat 2 2 = 1 := by simpa using padicValRat.self (p := 2) one_lt_two
  simp [ω, s, v, hv, padicValRat.neg, show ¬(2 : ℚ) < 0 by norm_num] at h2

end TauCeti
