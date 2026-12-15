/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.BlochGroup.Basic

/-!
# The full-tensor lecture kernel

Let `A` be a commutative ring, `A₀(A)` the free abelian group on its exceptional units (over a
field `F`, on `F ∖ {0, 1}`), and `T(A) = Additive Aˣ ⊗[ℤ] Additive Aˣ` the full tensor square of
its unit group. The *lecture boundary* `λ : A₀(A) → T(A)` sends the generator `[x]` to
`(1 - x) ⊗ x` (`TauCeti.lectureBoundary`), and the *full-tensor lecture kernel*
`B_raw(A) ⊆ A₀(A)` is its kernel (`TauCeti.lectureKernel`), whose elements we call lecture cycles.
No five-term relation is imposed and the target is the full tensor square; the name refers to this
convention of Bloch's lectures. The group differs from the Bloch group `B(A) ⊆ P(A)`, the kernel of
the boundary `∂ : P(A) → antisymSquare ℤ (Additive Aˣ)` into the antisymmetric tensor cokernel.

The two are compared through the quotient map `q : A₀(A) → P(A)` of the reduced presentation
(`TauCeti.preBloch.reducedMk`), whose kernel is the subgroup `R₅` of five-term relations. Write
`π : T(A) → antisymSquare ℤ (Additive Aˣ)` for the quotient map. Then `∂ ∘ q = -π ∘ λ`
(`TauCeti.preBloch.boundary_reducedMk`), since `π((1 - x) ⊗ x) = (1 - x) ∧ x = -(x ∧ (1 - x))`.
So `q` maps `B_raw(A)` into `B(A)`, which gives `μ : B_raw(A) → B(A)`
(`TauCeti.lectureKernel.toBlochGroup`). A lecture cycle maps to zero exactly when it lies in `R₅`,
so the kernel of `μ` is `K_raw = R₅ ∩ B_raw(A)` (`TauCeti.lectureKernel.relations`,
`TauCeti.lectureKernel.ker_toBlochGroup`), and `μ` induces an injection `B_raw(A)/K_raw → B(A)`
with the same image (`TauCeti.lectureKernel.quotientToBlochGroup`).

The relations `R₅` need not lie in `B_raw(A)`, so `λ` does not factor through `P(A)`: over `𝔽₅`
the five-term element of the pair `(2, 3)` is `[4]`, and `λ[4] = 2 ⊗ 4` has order two. This and
further checks, over `𝔽₂`, `𝔽₃` and `ℚ`, are in
`TauCeti.Examples.RingTheory.BlochGroup.LectureKernel`.

## Main definitions

* `TauCeti.lectureBoundary A`: the lecture boundary `λ`, `[x] ↦ (1 - x) ⊗ x`.
* `TauCeti.lectureKernel A`: the full-tensor lecture kernel `B_raw(A)`, the kernel of `λ`
  (`TauCeti.lectureKernel_def`).
* `TauCeti.lectureKernel.map f`: the map of lecture kernels induced by a ring homomorphism.
* `TauCeti.lectureKernel.toBlochGroup A`: the map `μ : B_raw(A) → B(A)` induced by `q`.
* `TauCeti.lectureKernel.relations A`: the subgroup `K_raw = R₅ ∩ B_raw(A)` of `B_raw(A)`, the
  preimage of `R₅` under the inclusion (`TauCeti.lectureKernel.relations_def`).
* `TauCeti.lectureKernel.quotientToBlochGroup A`: the injection `B_raw(A)/K_raw → B(A)`.

## Main results

* `TauCeti.lectureBoundary_preBlochReducedRawSymbol_coe`: `λ[u] = v ⊗ u` for units with
  `u + v = 1`.
* `TauCeti.lectureBoundary_comp_preBlochReducedMap`: `λ` commutes with the maps induced by a ring
  homomorphism.
* `TauCeti.preBloch.boundary_reducedMk`, `TauCeti.preBloch.boundary_comp_reducedMk`:
  `∂ ∘ q = -π ∘ λ`.
* `TauCeti.lectureKernel.toBlochGroup_eq_zero_iff`, `TauCeti.lectureKernel.ker_toBlochGroup`: a
  lecture cycle maps to zero in `B(A)` exactly when it lies in `R₅`.
* `TauCeti.lectureKernel.toBlochGroup_map`: `μ` commutes with the maps induced by a ring
  homomorphism.
* `TauCeti.lectureKernel.quotientToBlochGroup_comp_mk'`: the induced map composed with the
  quotient map is `μ`.
* `TauCeti.lectureKernel.quotientToBlochGroup_injective`,
  `TauCeti.lectureKernel.range_quotientToBlochGroup`,
  `TauCeti.lectureKernel.eq_quotientToBlochGroup`: the induced map is injective, has the image of
  `μ`, and is the only map through which `μ` factors.

## References

* C. Weibel, *The K-book: an introduction to algebraic K-theory*, Graduate Studies in
  Mathematics **145**, AMS, 2013, Chapter VI, §5.
* S. Bloch, *Higher regulators, algebraic K-theory, and zeta functions of elliptic curves*, CRM
  Monograph Series **11**, AMS, 2000, Lecture 6, for the name of the convention.
-/

public section

open Additive TensorProduct

namespace TauCeti

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]

/-! ### The lecture boundary -/

variable (A) in
/-- The *lecture boundary* `λ : ℤ[exceptional units of A] → Additive Aˣ ⊗[ℤ] Additive Aˣ` of a
commutative ring `A`, sending the generator `[x]` of an exceptional unit `x` to `(1 - x) ⊗ x`
(`TauCeti.lectureBoundary_of`, `TauCeti.lectureBoundary_preBlochReducedRawSymbol_coe`). Its source
carries no five-term relation, and its target is the full tensor square of the unit group. -/
noncomputable def lectureBoundary :
    FreeAddCommGroup (exceptionalUnits A) →+ Additive Aˣ ⊗[ℤ] Additive Aˣ :=
  FreeAddCommGroup.lift fun w =>
    ofMul (mem_exceptionalUnits.1 w.property).2.unit ⊗ₜ
      ofMul (mem_exceptionalUnits.1 w.property).1.unit

/-- The lecture boundary of the generator `[w]` of an exceptional unit `w` is `(1 - w) ⊗ w`, with
the units `1 - w` and `w` that `w.property` provides. -/
@[simp]
theorem lectureBoundary_of (w : exceptionalUnits A) :
    lectureBoundary A (FreeAddCommGroup.of w) =
      ofMul (mem_exceptionalUnits.1 w.property).2.unit ⊗ₜ
        ofMul (mem_exceptionalUnits.1 w.property).1.unit := by
  rw [lectureBoundary, FreeAddCommGroup.lift_apply_of]

/-- The lecture boundary of the generator of a unit `u` whose complement `1 - u` is the unit `v`
is `v ⊗ u`. -/
theorem lectureBoundary_preBlochReducedRawSymbol_coe {u v : Aˣ} (huv : (u : A) + v = 1) :
    lectureBoundary A (preBlochReducedRawSymbol (u : A)) = ofMul v ⊗ₜ ofMul u := by
  have hv : 1 - (u : A) = v := (eq_sub_of_add_eq' huv).symm
  have hu : (u : A) ∈ exceptionalUnits A := mem_exceptionalUnits.2 ⟨u.isUnit, hv ▸ v.isUnit⟩
  rw [preBlochReducedRawSymbol_of_mem hu, lectureBoundary_of]
  congr 3
  · exact Units.ext (by rw [IsUnit.unit_spec, hv])
  · exact Units.ext (IsUnit.unit_spec _)

/-- Over a field, the lecture boundary of the generator of `x ∉ {0, 1}` is `(1 - x) ⊗ x`. -/
theorem lectureBoundary_preBlochReducedRawSymbol_mk0 {F : Type*} [Field F] {x : F} (hx : x ≠ 0)
    (hx1 : 1 - x ≠ 0) :
    lectureBoundary F (preBlochReducedRawSymbol x) =
      ofMul (Units.mk0 (1 - x) hx1) ⊗ₜ ofMul (Units.mk0 x hx) :=
  lectureBoundary_preBlochReducedRawSymbol_coe (u := Units.mk0 x hx) (by simp)

/-- The lecture boundary commutes with the maps induced by a ring homomorphism `f : A →+* B`, on
the free abelian groups on the exceptional units and on the tensor squares of the unit groups. -/
theorem lectureBoundary_comp_preBlochReducedMap (f : A →+* B) :
    (lectureBoundary B).comp (preBlochReducedMap f) =
      (TensorProduct.map (Units.map (f : A →* B)).toAdditive.toIntLinearMap
        (Units.map (f : A →* B)).toAdditive.toIntLinearMap).toAddMonoidHom.comp
        (lectureBoundary A) := by
  refine FreeAddCommGroup.lift_ext _ _ fun ⟨x, hx⟩ => ?_
  obtain ⟨⟨X, rfl⟩, P, hP⟩ := mem_exceptionalUnits.1 hx
  have hXP : (X : A) + P = 1 := by rw [hP]; ring
  have hfX : f X = (Units.map (f : A →* B) X : B) := by simp
  rw [← preBlochReducedRawSymbol_coe, AddMonoidHom.comp_apply,
    preBlochReducedMap_preBlochReducedRawSymbol f hx, hfX,
    lectureBoundary_preBlochReducedRawSymbol_coe (v := Units.map (f : A →* B) P)
      (by simp [← map_add, hXP]),
    AddMonoidHom.comp_apply, lectureBoundary_preBlochReducedRawSymbol_coe hXP]
  simp

/-- The lecture boundary commutes with the maps induced by a ring homomorphism, applied to an
element: see `TauCeti.lectureBoundary_comp_preBlochReducedMap`. -/
theorem lectureBoundary_preBlochReducedMap (f : A →+* B)
    (α : FreeAddCommGroup (exceptionalUnits A)) :
    lectureBoundary B (preBlochReducedMap f α) =
      TensorProduct.map (Units.map (f : A →* B)).toAdditive.toIntLinearMap
        (Units.map (f : A →* B)).toAdditive.toIntLinearMap (lectureBoundary A α) :=
  congr($(lectureBoundary_comp_preBlochReducedMap f) α)

/-! ### The lecture kernel -/

variable (A) in
/-- The *full-tensor lecture kernel* `B_raw(A)` of a commutative ring `A`: the kernel of the
lecture boundary `TauCeti.lectureBoundary A`, a subgroup of the free abelian group on the
exceptional units. Its elements are the *lecture cycles*. -/
noncomputable def lectureKernel : AddSubgroup (FreeAddCommGroup (exceptionalUnits A)) :=
  (lectureBoundary A).ker

variable (A) in
/-- `B_raw(A)` is the kernel of the lecture boundary. -/
theorem lectureKernel_def : lectureKernel A = (lectureBoundary A).ker := by
  rw [lectureKernel]

@[simp]
theorem mem_lectureKernel {α : FreeAddCommGroup (exceptionalUnits A)} :
    α ∈ lectureKernel A ↔ lectureBoundary A α = 0 :=
  Iff.rfl

/-- The map induced by a ring homomorphism sends lecture cycles to lecture cycles. -/
theorem preBlochReducedMap_mem_lectureKernel (f : A →+* B)
    {α : FreeAddCommGroup (exceptionalUnits A)} (hα : α ∈ lectureKernel A) :
    preBlochReducedMap f α ∈ lectureKernel B := by
  rw [mem_lectureKernel] at hα ⊢
  rw [lectureBoundary_preBlochReducedMap, hα, map_zero]

namespace lectureKernel

/-- The homomorphism of lecture kernels induced by a ring homomorphism `f : A →+* B`, the
restriction of `TauCeti.preBlochReducedMap f`. -/
noncomputable def map (f : A →+* B) : lectureKernel A →+ lectureKernel B :=
  ((preBlochReducedMap f).comp (lectureKernel A).subtype).codRestrict _ fun α =>
    preBlochReducedMap_mem_lectureKernel f α.property

@[simp]
theorem coe_map (f : A →+* B) (α : lectureKernel A) :
    (map f α : FreeAddCommGroup (exceptionalUnits B)) = preBlochReducedMap f α :=
  (rfl)

@[simp]
theorem map_id : map (RingHom.id A) = AddMonoidHom.id (lectureKernel A) := by
  ext α
  simp

theorem map_comp (g : B →+* C) (f : A →+* B) : map (g.comp f) = (map g).comp (map f) := by
  ext α
  simp [preBlochReducedMap_comp]

end lectureKernel

/-! ### Comparison with the Bloch group -/

/-- The boundary of the class in `P(A)` of an element `α` of the free abelian group on the
exceptional units is minus the class of its lecture boundary in the antisymmetric tensor cokernel.
On a generator `[x]` both sides are `x ∧ (1 - x) = -((1 - x) ∧ x)`. -/
theorem preBloch.boundary_reducedMk (α : FreeAddCommGroup (exceptionalUnits A)) :
    boundary A (reducedMk A α) = -Submodule.Quotient.mk (lectureBoundary A α) := by
  induction α using FreeAddCommGroup.induction_on with
  | zero => simp
  | of w =>
    obtain ⟨x, hx⟩ := w
    obtain ⟨⟨X, rfl⟩, P, hP⟩ := mem_exceptionalUnits.1 hx
    have hXP : (X : A) + P = 1 := by rw [hP]; ring
    rw [reducedMk_of, boundary_preBlochSymbol_coe hXP, ← preBlochReducedRawSymbol_coe,
      lectureBoundary_preBlochReducedRawSymbol_coe hXP, ← antisymSquare.mk_apply,
      antisymSquare.mk_swap]
  | neg w ih => simp only [map_neg, Submodule.Quotient.mk_neg, ih]
  | add α β hα hβ => simp only [map_add, Submodule.Quotient.mk_add, neg_add, hα, hβ]

/-- `∂ ∘ q = -π ∘ λ` as homomorphisms `ℤ[exceptional units of A] → antisymSquare ℤ (Additive Aˣ)`,
where `q` is the quotient map of the reduced presentation of `P(A)`, `λ` the lecture boundary and
`π` the quotient map from the tensor square onto the antisymmetric tensor cokernel. -/
theorem preBloch.boundary_comp_reducedMk :
    (boundary A).comp (reducedMk A) =
      -((Submodule.mkQ _).toAddMonoidHom.comp (lectureBoundary A)) :=
  AddMonoidHom.ext fun α => by simp [boundary_reducedMk]

/-- The class in `P(A)` of a lecture cycle lies in the Bloch group. -/
theorem preBloch.reducedMk_mem_blochGroup {α : FreeAddCommGroup (exceptionalUnits A)}
    (hα : α ∈ lectureKernel A) : reducedMk A α ∈ blochGroup A := by
  rw [mem_blochGroup, boundary_reducedMk, mem_lectureKernel.1 hα, Submodule.Quotient.mk_zero,
    neg_zero]

namespace lectureKernel

variable (A) in
/-- The map `μ : B_raw(A) → B(A)` from the full-tensor lecture kernel to the Bloch group, sending a
lecture cycle to its class in `P(A)` (`TauCeti.lectureKernel.coe_toBlochGroup`). -/
noncomputable def toBlochGroup : lectureKernel A →+ blochGroup A :=
  ((preBloch.reducedMk A).comp (lectureKernel A).subtype).codRestrict _ fun α =>
    preBloch.reducedMk_mem_blochGroup α.property

@[simp]
theorem coe_toBlochGroup (α : lectureKernel A) :
    (toBlochGroup A α : preBloch A) = preBloch.reducedMk A α :=
  (rfl)

/-- A lecture cycle maps to zero in the Bloch group exactly when it lies in the subgroup of
five-term relations. -/
@[simp]
theorem toBlochGroup_eq_zero_iff {α : lectureKernel A} :
    toBlochGroup A α = 0 ↔
      (α : FreeAddCommGroup (exceptionalUnits A)) ∈ preBlochReducedRelations A := by
  rw [← preBloch.reducedMk_eq_zero_iff, ← coe_toBlochGroup, ZeroMemClass.coe_eq_zero]

/-- `μ` commutes with the maps induced by a ring homomorphism `f : A →+* B`. -/
theorem toBlochGroup_map (f : A →+* B) (α : lectureKernel A) :
    toBlochGroup B (map f α) = blochGroup.map f (toBlochGroup A α) :=
  Subtype.ext <| by
    rw [coe_toBlochGroup, coe_map, blochGroup.coe_map, coe_toBlochGroup,
      preBloch.reducedMk_preBlochReducedMap]

variable (A) in
/-- The subgroup `K_raw = R₅ ∩ B_raw(A)` of the lecture cycles that lie in the subgroup of
five-term relations. It is the kernel of `μ : B_raw(A) → B(A)`
(`TauCeti.lectureKernel.ker_toBlochGroup`). -/
noncomputable def relations : AddSubgroup (lectureKernel A) :=
  (preBlochReducedRelations A).addSubgroupOf (lectureKernel A)

variable (A) in
/-- `K_raw` is the preimage of the subgroup `R₅` of five-term relations under the inclusion of
`B_raw(A)` into the free abelian group on the exceptional units. -/
theorem relations_def :
    relations A = (preBlochReducedRelations A).comap (lectureKernel A).subtype := by
  rw [relations, AddSubgroup.addSubgroupOf]

@[simp]
theorem mem_relations {α : lectureKernel A} :
    α ∈ relations A ↔ (α : FreeAddCommGroup (exceptionalUnits A)) ∈ preBlochReducedRelations A :=
  AddSubgroup.mem_addSubgroupOf

variable (A) in
/-- The kernel of `μ : B_raw(A) → B(A)` is `K_raw = R₅ ∩ B_raw(A)`. -/
@[simp]
theorem ker_toBlochGroup : (toBlochGroup A).ker = relations A :=
  AddSubgroup.ext fun _ => by rw [AddMonoidHom.mem_ker, toBlochGroup_eq_zero_iff, mem_relations]

variable (A) in
/-- The injection `B_raw(A)/K_raw → B(A)` induced by `μ`. -/
noncomputable def quotientToBlochGroup : lectureKernel A ⧸ relations A →+ blochGroup A :=
  QuotientAddGroup.lift (relations A) (toBlochGroup A) (ker_toBlochGroup A).ge

@[simp]
theorem quotientToBlochGroup_mk (α : lectureKernel A) :
    quotientToBlochGroup A (α : lectureKernel A ⧸ relations A) = toBlochGroup A α :=
  QuotientAddGroup.lift_mk _ _ _

variable (A) in
/-- `μ` factors through the quotient map `B_raw(A) → B_raw(A)/K_raw`: composed with it,
`B_raw(A)/K_raw → B(A)` is `μ`. -/
@[simp]
theorem quotientToBlochGroup_comp_mk' :
    (quotientToBlochGroup A).comp (QuotientAddGroup.mk' (relations A)) = toBlochGroup A :=
  AddMonoidHom.ext quotientToBlochGroup_mk

/-- The map `B_raw(A)/K_raw → B(A)` induced by `μ` is injective. -/
theorem quotientToBlochGroup_injective : Function.Injective (quotientToBlochGroup A) :=
  (QuotientAddGroup.injective_lift_iff _ _ _).2 (ker_toBlochGroup A).symm

/-- The image of `B_raw(A)/K_raw → B(A)` is the image of `μ`. -/
theorem range_quotientToBlochGroup :
    (quotientToBlochGroup A).range = (toBlochGroup A).range := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨α, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact ⟨α, (quotientToBlochGroup_mk α).symm⟩
  · rintro ⟨α, rfl⟩
    exact ⟨α, quotientToBlochGroup_mk α⟩

/-- `B_raw(A)/K_raw → B(A)` is the only homomorphism through which `μ` factors. -/
theorem eq_quotientToBlochGroup {g : lectureKernel A ⧸ relations A →+ blochGroup A}
    (hg : ∀ α : lectureKernel A, g α = toBlochGroup A α) : g = quotientToBlochGroup A :=
  QuotientAddGroup.addMonoidHom_ext _ <| by
    rw [quotientToBlochGroup_comp_mk']
    exact AddMonoidHom.ext hg

end lectureKernel

end TauCeti
