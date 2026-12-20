/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.BlochGroup.InversionSymbol
import TauCeti.Algebra.Ring.Card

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

The cokernel of `μ` is described by the *lecture obstruction*. Let `τ` be the flip of `T(A)`, let
`E = im λ ∩ range (1 + τ)` (`TauCeti.lectureObstruction.boundaries`), and let `L = λ(R₅) ≤ E`
(`TauCeti.lectureObstruction.relationBoundaries`). Since `π` has kernel `range (1 + τ)`, the
identity `∂ ∘ q = -π ∘ λ` shows that `E` is the set of lecture boundaries of the lifts to `A₀(A)`
of Bloch elements. Two lifts of one Bloch element differ by an element of `R₅`, so sending a Bloch
element to the lecture boundary of any lift, modulo `L`, is a well-defined homomorphism
`o : B(A) → E/L` (`TauCeti.lectureObstruction`). It is surjective, and it vanishes exactly on the
image of `μ`, so the sequence

`0 → K_raw → B_raw(A) → B(A) → E/L → 0`

is exact and `o` identifies the cokernel of `μ` with `E/L`
(`TauCeti.lectureKernel.quotientRangeToBlochGroupEquiv`).

Over every field `F`, `E/L` is killed by six. Let `σ[x] = [1 - x]`
(`TauCeti.preBlochReducedOneSub`) and let `deg(α)` be the sum of the coefficients of `α ∈ A₀(F)`.
If the class of `α` is a Bloch element, then `λ(α)` is a symmetrized tensor `s + τ s` and
`λ(σα) = τ λ(α)`, so `α - σα` is a lecture cycle, and so is `2 [-1]`. When `|F| ≥ 4`, the lecture
cycle `γ = 3 (α - σα) + deg(α) • 2 [-1]` has class `6 q(α)`, because `q(σα) = deg(α) • c - q(α)`
for Suslin's class `c = [x] + [1 - x]` and `3 c = 2 [-1]`. When `|F| < 4`, every unit is `1` or
`-1`, so `range (1 + τ)` and hence `E` vanish, and `μ` is surjective.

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
* `TauCeti.lectureObstruction.boundaries A`, `TauCeti.lectureObstruction.relationBoundaries A`:
  the groups `E = im λ ∩ range (1 + τ)` and `L = λ(R₅) ≤ E`.
* `TauCeti.lectureObstruction A`: the lecture obstruction `o : B(A) → E/L`.
* `TauCeti.lectureKernel.quotientRangeToBlochGroupEquiv A`: the cokernel of `μ` is `E/L`.
* `TauCeti.preBlochReducedOneSub A`: the reflection `σ : A₀(A) → A₀(A)`, `[x] ↦ [1 - x]`.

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
* `TauCeti.lectureObstruction_reducedMk`: `o` sends the class of `α` to the class of `λ(α)`.
* `TauCeti.lectureObstruction_surjective`, `TauCeti.lectureObstruction_exact`,
  `TauCeti.lectureKernel.exact_subtype_toBlochGroup`: the sequence
  `0 → K_raw → B_raw(A) → B(A) → E/L → 0` is exact.
* `TauCeti.three_nsmul_sub_preBlochReducedOneSub_add_mem_lectureKernel`,
  `TauCeti.preBloch.reducedMk_three_nsmul_sub_preBlochReducedOneSub_add`: for `|F| ≥ 4`, the
  lecture cycle `γ = 3 (α - σα) + deg(α) • 2 [-1]` lifts six times the class of `α`.
* `TauCeti.lectureObstruction.boundaries_eq_bot`, `TauCeti.lectureKernel.toBlochGroup_surjective`:
  for `|F| < 4`, `E = 0` and `μ` is surjective.
* `TauCeti.lectureKernel.six_nsmul_mem_range_toBlochGroup`,
  `TauCeti.lectureObstruction.six_nsmul_eq_zero`: over every field, the cokernel of `μ` and `E/L`
  are killed by six.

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

/-! ### The obstruction to lifting a Bloch element to a lecture cycle -/

/-- The lecture boundary of an element of `A₀(A)` is a symmetrized tensor, a sum of tensors
`a ⊗ b + b ⊗ a`, exactly when its class in `P(A)` lies in the Bloch group. -/
theorem lectureBoundary_mem_range_id_add_comm_iff {α : FreeAddCommGroup (exceptionalUnits A)} :
    lectureBoundary A α ∈ LinearMap.range
        (LinearMap.id + (TensorProduct.comm ℤ (Additive Aˣ) (Additive Aˣ)).toLinearMap) ↔
      preBloch.reducedMk A α ∈ blochGroup A := by
  rw [mem_blochGroup, preBloch.boundary_reducedMk, neg_eq_zero, Submodule.Quotient.mk_eq_zero]

namespace lectureObstruction

variable (A) in
/-- The group `E = im λ ∩ range (1 + τ)` of lecture boundaries that are symmetrized tensors, where
`τ` is the flip of the tensor square `T(A) = Additive Aˣ ⊗[ℤ] Additive Aˣ`. Equivalently, `E` is
the image under the lecture boundary `λ` of the elements of `A₀(A)` whose class in `P(A)` lies in
the Bloch group (`TauCeti.lectureObstruction.mem_boundaries_iff_exists`). -/
noncomputable def boundaries : AddSubgroup (Additive Aˣ ⊗[ℤ] Additive Aˣ) :=
  (lectureBoundary A).range ⊓
    (LinearMap.range
      (LinearMap.id + (TensorProduct.comm ℤ (Additive Aˣ) (Additive Aˣ)).toLinearMap)).toAddSubgroup

theorem mem_boundaries {t : Additive Aˣ ⊗[ℤ] Additive Aˣ} :
    t ∈ boundaries A ↔ t ∈ (lectureBoundary A).range ∧
      t ∈ LinearMap.range
        (LinearMap.id + (TensorProduct.comm ℤ (Additive Aˣ) (Additive Aˣ)).toLinearMap) :=
  AddSubgroup.mem_inf

/-- The lecture boundary of an element of `A₀(A)` whose class in `P(A)` lies in the Bloch group
lies in `E`. -/
theorem lectureBoundary_mem_boundaries {α : FreeAddCommGroup (exceptionalUnits A)}
    (hα : preBloch.reducedMk A α ∈ blochGroup A) : lectureBoundary A α ∈ boundaries A :=
  mem_boundaries.2 ⟨⟨α, rfl⟩, lectureBoundary_mem_range_id_add_comm_iff.2 hα⟩

/-- `E` consists of the lecture boundaries of the elements of `A₀(A)` whose class in `P(A)` lies in
the Bloch group. -/
theorem mem_boundaries_iff_exists {t : Additive Aˣ ⊗[ℤ] Additive Aˣ} :
    t ∈ boundaries A ↔
      ∃ α, preBloch.reducedMk A α ∈ blochGroup A ∧ lectureBoundary A α = t := by
  constructor
  · rintro h
    obtain ⟨⟨α, rfl⟩, hα⟩ := mem_boundaries.1 h
    exact ⟨α, lectureBoundary_mem_range_id_add_comm_iff.1 hα, rfl⟩
  · rintro ⟨α, hα, rfl⟩
    exact lectureBoundary_mem_boundaries hα

variable (A) in
/-- The lecture boundaries of the five-term relations lie in `E`, since the relations have class
zero in `P(A)`. -/
theorem map_preBlochReducedRelations_le_boundaries :
    (preBlochReducedRelations A).map (lectureBoundary A) ≤ boundaries A := by
  rintro _ ⟨r, hr, rfl⟩
  exact lectureBoundary_mem_boundaries <| by
    rw [preBloch.reducedMk_eq_zero_iff.2 hr]
    exact zero_mem _

variable (A) in
/-- The subgroup `L = λ(R₅)` of `E`, the lecture boundaries of the five-term relations
(`TauCeti.lectureObstruction.map_preBlochReducedRelations_le_boundaries`). -/
noncomputable def relationBoundaries : AddSubgroup (boundaries A) :=
  ((preBlochReducedRelations A).map (lectureBoundary A)).addSubgroupOf (boundaries A)

theorem mem_relationBoundaries {t : boundaries A} :
    t ∈ relationBoundaries A ↔
      ∃ r ∈ preBlochReducedRelations A, lectureBoundary A r = t := by
  rw [relationBoundaries, AddSubgroup.mem_addSubgroupOf, AddSubgroup.mem_map]

/-- The elements of `A₀(A)` whose class in `P(A)` lies in the Bloch group, mapped to their
classes. -/
private noncomputable def liftsToBlochGroup :
    (blochGroup A).comap (preBloch.reducedMk A) →+ blochGroup A :=
  ((preBloch.reducedMk A).comp (AddSubgroup.subtype _)).codRestrict _ fun α => α.property

private theorem liftsToBlochGroup_apply (α : (blochGroup A).comap (preBloch.reducedMk A)) :
    liftsToBlochGroup α = ⟨preBloch.reducedMk A α, α.property⟩ :=
  (rfl)

private theorem liftsToBlochGroup_surjective :
    Function.Surjective (liftsToBlochGroup (A := A)) := by
  rintro ⟨β, hβ⟩
  obtain ⟨α, rfl⟩ := preBloch.reducedMk_surjective β
  exact ⟨⟨α, hβ⟩, liftsToBlochGroup_apply _⟩

/-- The elements of `A₀(A)` whose class in `P(A)` lies in the Bloch group, mapped to their lecture
boundaries modulo `L`. -/
private noncomputable def liftsToQuotient :
    (blochGroup A).comap (preBloch.reducedMk A) →+ boundaries A ⧸ relationBoundaries A :=
  (QuotientAddGroup.mk' _).comp <|
    ((lectureBoundary A).comp (AddSubgroup.subtype _)).codRestrict _ fun α =>
      lectureBoundary_mem_boundaries α.property

private theorem liftsToQuotient_apply (α : (blochGroup A).comap (preBloch.reducedMk A)) :
    liftsToQuotient α =
      (⟨lectureBoundary A α, lectureBoundary_mem_boundaries α.property⟩ : boundaries A) :=
  (rfl)

/-- Two lifts of the same Bloch element differ by a five-term relation, so their lecture
boundaries agree modulo `L`. -/
private theorem ker_liftsToBlochGroup_le :
    (liftsToBlochGroup (A := A)).ker ≤ (liftsToQuotient (A := A)).ker := by
  intro α hα
  have h := AddMonoidHom.mem_ker.1 hα
  rw [liftsToBlochGroup_apply] at h
  have hr : (α : FreeAddCommGroup (exceptionalUnits A)) ∈ preBlochReducedRelations A :=
    preBloch.reducedMk_eq_zero_iff.1 congr(Subtype.val $h)
  rw [AddMonoidHom.mem_ker, liftsToQuotient_apply, QuotientAddGroup.eq_zero_iff]
  exact mem_relationBoundaries.2 ⟨α, hr, rfl⟩

end lectureObstruction

open lectureObstruction in
variable (A) in
/-- The *lecture obstruction* `o : B(A) → E/L`. For a Bloch element `β`, choose `α ∈ A₀(A)` whose
class in `P(A)` is `β`; then `o(β)` is the class of the lecture boundary `λ(α)` modulo the lecture
boundaries `L` of the five-term relations (`TauCeti.lectureObstruction_reducedMk`). It vanishes
exactly on the image of `μ : B_raw(A) → B(A)` (`TauCeti.lectureObstruction_exact`) and is
surjective (`TauCeti.lectureObstruction_surjective`), so it identifies the cokernel of `μ` with
`E/L` (`TauCeti.lectureKernel.quotientRangeToBlochGroupEquiv`). -/
noncomputable def lectureObstruction : blochGroup A →+ boundaries A ⧸ relationBoundaries A :=
  (QuotientAddGroup.lift _ liftsToQuotient ker_liftsToBlochGroup_le).comp
    (QuotientAddGroup.quotientKerEquivOfSurjective _
      liftsToBlochGroup_surjective).symm.toAddMonoidHom

open lectureObstruction

/-- The lecture obstruction of the class of `α ∈ A₀(A)` is the class of its lecture boundary
modulo `L`. -/
@[simp]
theorem lectureObstruction_reducedMk {α : FreeAddCommGroup (exceptionalUnits A)}
    (hα : preBloch.reducedMk A α ∈ blochGroup A) :
    lectureObstruction A ⟨preBloch.reducedMk A α, hα⟩ =
      ((⟨lectureBoundary A α, lectureBoundary_mem_boundaries hα⟩ : boundaries A) :
        boundaries A ⧸ relationBoundaries A) := by
  have h : (QuotientAddGroup.quotientKerEquivOfSurjective _ liftsToBlochGroup_surjective).symm
      ⟨preBloch.reducedMk A α, hα⟩ =
        ((⟨α, hα⟩ : (blochGroup A).comap (preBloch.reducedMk A)) : _ ⧸ _) := by
    rw [AddEquiv.symm_apply_eq, QuotientAddGroup.quotientKerEquivOfSurjective,
      QuotientAddGroup.quotientKerEquivOfRightInverse_apply, QuotientAddGroup.kerLift_mk,
      liftsToBlochGroup_apply]
  rw [lectureObstruction, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, h,
    QuotientAddGroup.lift_mk, liftsToQuotient_apply]

/-- Every class in `E/L` is a lecture obstruction. -/
theorem lectureObstruction_surjective : Function.Surjective (lectureObstruction A) := by
  intro z
  obtain ⟨⟨t, ht⟩, rfl⟩ := QuotientAddGroup.mk_surjective z
  obtain ⟨α, hα, rfl⟩ := mem_boundaries_iff_exists.1 ht
  exact ⟨⟨_, hα⟩, lectureObstruction_reducedMk hα⟩

/-- A Bloch element has vanishing lecture obstruction exactly when it is the image of a lecture
cycle. -/
theorem lectureObstruction_eq_zero_iff {β : blochGroup A} :
    lectureObstruction A β = 0 ↔ β ∈ (lectureKernel.toBlochGroup A).range := by
  obtain ⟨β, hβ⟩ := β
  obtain ⟨α, rfl⟩ := preBloch.reducedMk_surjective β
  rw [lectureObstruction_reducedMk hβ, QuotientAddGroup.eq_zero_iff, mem_relationBoundaries]
  constructor
  · -- Subtracting a relation with the same lecture boundary gives a lecture cycle with the same
    -- class.
    rintro ⟨r, hr, hrα⟩
    refine ⟨⟨α - r, ?_⟩, Subtype.ext ?_⟩
    · rw [mem_lectureKernel, map_sub, hrα, sub_self]
    · rw [lectureKernel.coe_toBlochGroup, map_sub, preBloch.reducedMk_eq_zero_iff.2 hr, sub_zero]
  · rintro ⟨γ, hγ⟩
    have hγ' : preBloch.reducedMk A γ = preBloch.reducedMk A α := congr(Subtype.val $hγ)
    refine ⟨α - γ, preBloch.reducedMk_eq_zero_iff.1 (by rw [map_sub, hγ', sub_self]), ?_⟩
    rw [map_sub, mem_lectureKernel.1 γ.property, sub_zero]

variable (A) in
/-- The sequence `B_raw(A) → B(A) → E/L` is exact: the kernel of the lecture obstruction is the
image of `μ`. -/
theorem lectureObstruction_exact :
    Function.Exact (lectureKernel.toBlochGroup A) (lectureObstruction A) := fun _ =>
  lectureObstruction_eq_zero_iff.trans AddMonoidHom.mem_range

variable (A) in
/-- The kernel of the lecture obstruction is the image of `μ : B_raw(A) → B(A)`. -/
@[simp]
theorem ker_lectureObstruction :
    (lectureObstruction A).ker = (lectureKernel.toBlochGroup A).range :=
  AddSubgroup.ext fun _ => lectureObstruction_eq_zero_iff

namespace lectureKernel

variable (A) in
/-- The sequence `0 → K_raw → B_raw(A) → B(A)` is exact at `B_raw(A)`; together with
`TauCeti.lectureObstruction_exact` and `TauCeti.lectureObstruction_surjective` this gives the
exact sequence `0 → K_raw → B_raw(A) → B(A) → E/L → 0`. -/
theorem exact_subtype_toBlochGroup :
    Function.Exact (relations A).subtype (toBlochGroup A) := fun α => by
  rw [← AddMonoidHom.mem_ker, ker_toBlochGroup]
  exact ⟨fun h => ⟨⟨α, h⟩, rfl⟩, by rintro ⟨γ, rfl⟩; exact γ.property⟩

variable (A) in
/-- The cokernel of `μ : B_raw(A) → B(A)` is `E/L`, through the lecture obstruction. -/
noncomputable def quotientRangeToBlochGroupEquiv :
    blochGroup A ⧸ (toBlochGroup A).range ≃+ boundaries A ⧸ relationBoundaries A :=
  (QuotientAddGroup.quotientAddEquivOfEq (ker_lectureObstruction A).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ lectureObstruction_surjective)

@[simp]
theorem quotientRangeToBlochGroupEquiv_mk (β : blochGroup A) :
    quotientRangeToBlochGroupEquiv A β = lectureObstruction A β :=
  (rfl)

end lectureKernel

/-! ### Six kills the lecture obstruction -/

variable (A) in
/-- The reflection `σ : A₀(A) → A₀(A)`, `[x] ↦ [1 - x]`, of the free abelian group on the
exceptional units. -/
noncomputable def preBlochReducedOneSub :
    FreeAddCommGroup (exceptionalUnits A) →+ FreeAddCommGroup (exceptionalUnits A) :=
  FreeAddCommGroup.map fun w => ⟨1 - w, one_sub_mem_exceptionalUnits.2 w.property⟩

@[simp]
theorem preBlochReducedOneSub_preBlochReducedRawSymbol (x : A) :
    preBlochReducedOneSub A (preBlochReducedRawSymbol x) = preBlochReducedRawSymbol (1 - x) := by
  by_cases hx : x ∈ exceptionalUnits A
  · rw [preBlochReducedRawSymbol_of_mem hx,
      preBlochReducedRawSymbol_of_mem (one_sub_mem_exceptionalUnits.2 hx), preBlochReducedOneSub,
      FreeAddCommGroup.map_of_apply]
  · rw [preBlochReducedRawSymbol_of_notMem hx, map_zero,
      preBlochReducedRawSymbol_of_notMem (mt one_sub_mem_exceptionalUnits.1 hx)]

/-- The lecture boundary intertwines the reflection `σ` with the flip of the tensor square:
`λ[1 - x] = x ⊗ (1 - x)` is the flip of `λ[x] = (1 - x) ⊗ x`. -/
theorem lectureBoundary_preBlochReducedOneSub (α : FreeAddCommGroup (exceptionalUnits A)) :
    lectureBoundary A (preBlochReducedOneSub A α) =
      TensorProduct.comm ℤ _ _ (lectureBoundary A α) := by
  induction α using FreeAddCommGroup.induction_on with
  | zero => simp
  | of w =>
    obtain ⟨x, hx⟩ := w
    obtain ⟨⟨X, rfl⟩, P, hP⟩ := mem_exceptionalUnits.1 hx
    have hXP : (X : A) + P = 1 := by rw [hP]; ring
    rw [← preBlochReducedRawSymbol_coe, preBlochReducedOneSub_preBlochReducedRawSymbol]
    rw [← hP, lectureBoundary_preBlochReducedRawSymbol_coe (by rwa [add_comm]),
      lectureBoundary_preBlochReducedRawSymbol_coe hXP, TensorProduct.comm_tmul]
  | neg w ih => simp only [map_neg, ih]
  | add α β hα hβ => simp only [map_add, hα, hβ]

/-- If the class of `α ∈ A₀(A)` lies in the Bloch group, then `α - σα` is a lecture cycle: the
lecture boundary of `α` is a symmetrized tensor `s + τ s`, and `λ(α - σα) = (1 - τ)(s + τ s) = 0`.
-/
theorem sub_preBlochReducedOneSub_mem_lectureKernel {α : FreeAddCommGroup (exceptionalUnits A)}
    (hα : preBloch.reducedMk A α ∈ blochGroup A) :
    α - preBlochReducedOneSub A α ∈ lectureKernel A := by
  obtain ⟨s, hs⟩ := lectureBoundary_mem_range_id_add_comm_iff.2 hα
  rw [mem_lectureKernel, map_sub, lectureBoundary_preBlochReducedOneSub, ← hs]
  simp only [LinearMap.add_apply, LinearMap.id_coe, id_eq, LinearEquiv.coe_toLinearMap, map_add,
    TensorProduct.comm_comm]
  abel

/-- `2 [-1]` is a lecture cycle: when `-1` is an exceptional unit, its lecture boundary is
`2 • (2 ⊗ (-1)) = 2 ⊗ (-1)² = 0`; otherwise `[-1] = 0`. -/
theorem two_nsmul_preBlochReducedRawSymbol_neg_one_mem_lectureKernel :
    2 • preBlochReducedRawSymbol (-1 : A) ∈ lectureKernel A := by
  by_cases h2 : IsUnit (2 : A)
  · have hsum : ((-1 : Aˣ) : A) + h2.unit = 1 := by rw [IsUnit.unit_spec]; norm_num
    rw [mem_lectureKernel, map_nsmul, ← Units.coe_neg_one,
      lectureBoundary_preBlochReducedRawSymbol_coe hsum, ← TensorProduct.tmul_smul, ← ofMul_pow,
      neg_one_sq, ofMul_one, TensorProduct.tmul_zero]
  · rw [preBlochReducedRawSymbol_of_notMem fun h => h2 <| by
      simpa [sub_neg_eq_add, one_add_one_eq_two] using (mem_exceptionalUnits.1 h).2, smul_zero]
    exact zero_mem _

/-- For every `α ∈ A₀(A)` whose class lies in the Bloch group,
`γ = 3 (α - σα) + deg(α) • 2 [-1]` is a lecture cycle, where `deg` counts generators with
multiplicity. Over a field with at least four elements its class in `P(F)` is six times that of
`α` (`TauCeti.preBloch.reducedMk_three_nsmul_sub_preBlochReducedOneSub_add`). -/
theorem three_nsmul_sub_preBlochReducedOneSub_add_mem_lectureKernel
    {α : FreeAddCommGroup (exceptionalUnits A)} (hα : preBloch.reducedMk A α ∈ blochGroup A) :
    3 • (α - preBlochReducedOneSub A α) +
        FreeAddCommGroup.lift (fun _ => (1 : ℤ)) α • 2 • preBlochReducedRawSymbol (-1 : A) ∈
      lectureKernel A :=
  add_mem (nsmul_mem (sub_preBlochReducedOneSub_mem_lectureKernel hα) 3)
    (zsmul_mem two_nsmul_preBlochReducedRawSymbol_neg_one_mem_lectureKernel _)

section Field

variable {F : Type*} [Field F]

/-- Over a field, `[x] + [1 - x]` is the universal torsion class `c` for every `x ∉ {0, 1}`, so
the class of `σα` is `deg(α) • c` minus the class of `α`. -/
theorem preBloch.reducedMk_preBlochReducedOneSub (α : FreeAddCommGroup (exceptionalUnits F)) :
    preBloch.reducedMk F (preBlochReducedOneSub F α) =
      FreeAddCommGroup.lift (fun _ => (1 : ℤ)) α • blochC F - preBloch.reducedMk F α := by
  induction α using FreeAddCommGroup.induction_on with
  | zero => simp
  | of w =>
    obtain ⟨x, hx⟩ := w
    obtain ⟨hx0, hx1⟩ := mem_exceptionalUnits_iff_ne.1 hx
    rw [← preBlochReducedRawSymbol_coe, preBlochReducedOneSub_preBlochReducedRawSymbol,
      preBloch.reducedMk_preBlochReducedRawSymbol, preBloch.reducedMk_preBlochReducedRawSymbol,
      preBlochReducedRawSymbol_coe, FreeAddCommGroup.lift_apply_of, one_zsmul, blochC_eq hx0 hx1,
      add_sub_cancel_left]
  | neg w ih =>
    rw [map_neg, map_neg, ih, map_neg, map_neg, neg_smul]
    abel
  | add α β hα hβ =>
    rw [map_add, map_add, hα, hβ, map_add, map_add, add_smul]
    abel

/-- Over a field with at least four elements, the lecture cycle
`γ = 3 (α - σα) + deg(α) • 2 [-1]` of
`TauCeti.three_nsmul_sub_preBlochReducedOneSub_add_mem_lectureKernel` has class six times that of
`α` in `P(F)`: the class of `σα` is `deg(α) • c` minus that of `α`, and `3 c = ⟨-1⟩ = 2 [-1]`.
Over `𝔽₃` this fails for `α = [-1]`, whose `γ` is `2 [-1]`. -/
theorem preBloch.reducedMk_three_nsmul_sub_preBlochReducedOneSub_add (hF : 4 ≤ ENat.card F)
    (α : FreeAddCommGroup (exceptionalUnits F)) :
    preBloch.reducedMk F (3 • (α - preBlochReducedOneSub F α) +
        FreeAddCommGroup.lift (fun _ => (1 : ℤ)) α • 2 • preBlochReducedRawSymbol (-1 : F)) =
      6 • preBloch.reducedMk F α := by
  have h3 : 3 • blochC F = 2 • preBlochSymbol (-1 : F) := by
    rw [three_nsmul_blochC hF, preBlochInvSymbol_neg_one]
  rw [map_add, map_nsmul, map_sub, preBloch.reducedMk_preBlochReducedOneSub, map_zsmul, map_nsmul,
    preBloch.reducedMk_preBlochReducedRawSymbol, ← h3]
  module

/-- Over a field with fewer than four elements, `E = 0`. Every unit is `1` or `-1`, so each
symmetrized tensor `s + τ s` vanishes: on `a ⊗ b` it is zero when `a` or `b` is `1`, and
`(-1) ⊗ (-1) + (-1) ⊗ (-1) = (-1) ⊗ 1 = 0`. -/
theorem lectureObstruction.boundaries_eq_bot (hF : ¬4 ≤ ENat.card F) : boundaries F = ⊥ := by
  have hu (u : Additive Fˣ) : u = 0 ∨ u.toMul = -1 := by
    by_contra! h
    refine hF (four_le_enatCard_of_sq_ne_one u.toMul.ne_zero (sq_ne_one_iff.2 ⟨fun h1 => ?_, ?_⟩))
    · exact h.1 (by rw [← ofMul_toMul u, Units.val_eq_one.1 h1, ofMul_one])
    · exact fun h1 => h.2 (Units.ext (by rw [h1, Units.val_neg, Units.val_one]))
  have hsymm (s : Additive Fˣ ⊗[ℤ] Additive Fˣ) : s + TensorProduct.comm ℤ _ _ s = 0 := by
    induction s using TensorProduct.inductionOn with
    | tmul a b =>
      rcases hu a with rfl | ha
      · simp
      rcases hu b with rfl | hb
      · simp
      have hbb : b + b = 0 := by
        rw [← ofMul_toMul (b + b), toMul_add, hb, neg_one_mul, neg_neg, ofMul_one]
      rw [TensorProduct.comm_tmul, toMul.injective (ha.trans hb.symm), ← TensorProduct.tmul_add,
        hbb, TensorProduct.tmul_zero]
    | add s t hs ht => rw [map_add, add_add_add_comm, hs, ht, add_zero]
  refine eq_bot_iff.2 fun t ht => ?_
  obtain ⟨-, s, rfl⟩ := mem_boundaries.1 ht
  exact hsymm s

/-- Over a field with fewer than four elements, `μ : B_raw(F) → B(F)` is surjective, since its
cokernel `E/L` vanishes with `E`. -/
theorem lectureKernel.toBlochGroup_surjective (hF : ¬4 ≤ ENat.card F) :
    Function.Surjective (lectureKernel.toBlochGroup F) := fun β => by
  rw [← AddMonoidHom.mem_range, ← lectureObstruction_eq_zero_iff]
  obtain ⟨⟨t, ht⟩, hz⟩ := QuotientAddGroup.mk_surjective (lectureObstruction F β)
  rw [← hz]
  obtain rfl : t = 0 := by rwa [boundaries_eq_bot hF, AddSubgroup.mem_bot] at ht
  exact (QuotientAddGroup.eq_zero_iff _).2 (zero_mem _)

/-- Over every field, six times every Bloch element is the image of a lecture cycle: the cokernel
of `μ : B_raw(F) → B(F)` is killed by six. For `|F| ≥ 4` the lecture cycle
`γ = 3 (α - σα) + deg(α) • 2 [-1]` lifts six times the class of `α`; for `|F| < 4` the
obstruction group `E` vanishes. -/
theorem lectureKernel.six_nsmul_mem_range_toBlochGroup (β : blochGroup F) :
    6 • β ∈ (lectureKernel.toBlochGroup F).range := by
  by_cases hF : 4 ≤ ENat.card F
  · obtain ⟨β, hβ⟩ := β
    obtain ⟨α, rfl⟩ := preBloch.reducedMk_surjective β
    refine ⟨⟨_, three_nsmul_sub_preBlochReducedOneSub_add_mem_lectureKernel hβ⟩, Subtype.ext ?_⟩
    rw [lectureKernel.coe_toBlochGroup,
      preBloch.reducedMk_three_nsmul_sub_preBlochReducedOneSub_add hF, AddSubgroup.coe_nsmul]
  · exact lectureKernel.toBlochGroup_surjective hF (6 • β)

/-- Over every field, the group `E/L` measuring the obstruction to lifting Bloch elements to
lecture cycles is killed by six. -/
theorem lectureObstruction.six_nsmul_eq_zero (z : boundaries F ⧸ relationBoundaries F) :
    6 • z = 0 := by
  obtain ⟨β, rfl⟩ := lectureObstruction_surjective z
  rw [← map_nsmul, lectureObstruction_eq_zero_iff]
  exact lectureKernel.six_nsmul_mem_range_toBlochGroup β

end Field

end TauCeti
