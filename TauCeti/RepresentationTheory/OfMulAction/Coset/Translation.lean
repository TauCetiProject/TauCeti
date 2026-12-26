/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.OfMulAction.Coset.Transfer
import TauCeti.Algebra.GroupAction.CosetRepresentation
import TauCeti.RepresentationTheory.Rep.OfMulAction

/-!
# Right translation between permutation representations on cosets

Let `U` and `V` be subgroups of a group `G` and `g ∈ G` with `g U g⁻¹ ≤ V`. Right multiplication by
`g⁻¹` maps the coset `x U` into the coset `x g⁻¹ V`, and so induces an intertwining map
`A[G ⧸ U] → A[G ⧸ V]` of permutation representations over any semiring `A`
(`Representation.cosetTranslation`). For `g = 1` it is the projection
`Representation.cosetProjection`, and translation by `h` after translation by `g` is translation by
`h g`. For `V = g U g⁻¹` it is an equivalence.

These maps are the action of `G` on the family of all the representations `A[G ⧸ U]`, which moves
the subgroup `U`. The projections `A[G ⧸ U'] → A[G ⧸ U]` and the transfers
`A[G ⧸ U] → A[G ⧸ U']` along `U' ≤ U` commute with it. An element of `V` acts through the
projection, so the normalizer of `U` acts on `A[G ⧸ U]` through its quotient by `U`. When `U'` is
normal in `U`, the transfer after the projection is the sum of the translations by `U ⧸ U'`
(`Representation.cosetTransfer_comp_cosetProjection`); this complements
`Representation.cosetProjection_comp_cosetTransfer`, which computes the other composite as the
index `[U : U']` without normality.

The condition `g U g⁻¹ ≤ V` is written with Mathlib's pointwise conjugation action, as
`ConjAct.toConjAct g • U ≤ V`.

## Main definitions

* `Representation.cosetTranslation A g h`: the intertwining map `A[G ⧸ U] → A[G ⧸ V]`,
  `x U ↦ x g⁻¹ V`, for `h : ConjAct.toConjAct g • U ≤ V`.
* `Representation.cosetTranslationEquiv A g h`: the equivalence `A[G ⧸ U] ≃ A[G ⧸ V]` for
  `h : ConjAct.toConjAct g • U = V`.

## Main results

* `Representation.coeff_cosetTranslation`: for `V = g U g⁻¹`, translation is the pullback of
  functions along `y V ↦ y g U`.
* `Representation.cosetTranslation_of_mem`: an element of `V` acts through the projection.
* `Representation.cosetTranslation_comp_cosetTranslation`: translations compose.
* `Representation.cosetTransfer_comp_cosetTranslation`: the transfers commute with translation.
* `Representation.cosetTransfer_comp_cosetProjection`: for `U'` normal in `U`, the transfer after
  the projection is `∑_{u ∈ U ⧸ U'}` of the translations by `u`.
* `Representation.relNorm_apply_conj`: the traces commute with translation.
-/

public section
noncomputable section

open scoped Pointwise

namespace Representation

variable {A G : Type*} [Semiring A] [Group G] {U' U V' V W : Subgroup G}

private theorem le_stabilizer_single_inv {g : G} (h : ConjAct.toConjAct g • U ≤ V) :
    U ≤ (ofMulAction A G (G ⧸ V)).stabilizer (MonoidAlgebra.single ((g⁻¹ : G) : G ⧸ V) 1) :=
  fun u hu ↦ by
    have hu' : g * u * g⁻¹ ∈ V := by
      simpa [ConjAct.toConjAct_smul] using h (Subgroup.smul_mem_pointwise_smul u _ U hu)
    rw [mem_stabilizer, ofMulAction_single, MulAction.Quotient.smul_coe, smul_eq_mul]
    congr 1
    exact (QuotientGroup.eq.2 (by simpa [mul_assoc] using hu')).symm

variable (A) in
/-- **Right translation** `A[G ⧸ U] → A[G ⧸ V]`, `x U ↦ x g⁻¹ V`, for `g U g⁻¹ ≤ V`. -/
def cosetTranslation (g : G) (h : ConjAct.toConjAct g • U ≤ V) :
    IntertwiningMap (ofMulAction A G (G ⧸ U)) (ofMulAction A G (G ⧸ V)) :=
  (ofMulAction A G (G ⧸ V)).cosetLift U _ (le_stabilizer_single_inv h)

@[simp]
theorem cosetTranslation_single {g : G} (h : ConjAct.toConjAct g • U ≤ V) (x : G) (c : A) :
    cosetTranslation A g h (MonoidAlgebra.single (x : G ⧸ U) c) =
      MonoidAlgebra.single ((x * g⁻¹ : G) : G ⧸ V) c := by
  simp [cosetTranslation, ofMulAction_single]

/-- **An element of the target subgroup acts through the projection**: if `g ∈ V` and
`g U g⁻¹ ≤ V`, then `U ≤ V` and translation by `g` is `x U ↦ x V`. -/
theorem cosetTranslation_of_mem {g : G} (hg : g ∈ V) (h : ConjAct.toConjAct g • U ≤ V) :
    cosetTranslation A g h =
      cosetProjection A (U := V) (U' := U)
        ((Subgroup.pointwise_smul_le_pointwise_smul_iff (a := ConjAct.toConjAct g)).1
          (h.trans (Subgroup.conjAct_pointwise_smul_eq_self (Subgroup.le_normalizer hg)).ge)) := by
  ext1
  rw [cosetTranslation_single, cosetProjection_single, one_mul]
  congr 1
  exact QuotientGroup.eq.2 (by simpa using hg)

/-- Translation by `1` is the projection. -/
@[simp]
theorem cosetTranslation_one (h : ConjAct.toConjAct (1 : G) • U ≤ V) :
    cosetTranslation A 1 h = cosetProjection A (by simpa using h) :=
  cosetTranslation_of_mem V.one_mem h

/-- **Translations compose**: translation by `g'` after translation by `g` is translation by
`g' g`. -/
@[simp]
theorem cosetTranslation_comp_cosetTranslation {g g' : G} (h' : ConjAct.toConjAct g' • V ≤ W)
    (h : ConjAct.toConjAct g • U ≤ V) :
    (cosetTranslation A g' h').comp (cosetTranslation A g h) =
      cosetTranslation A (g' * g) (by
        rw [map_mul, mul_smul]
        exact (Subgroup.pointwise_smul_le_pointwise_smul_iff.2 h).trans h') := by
  ext1
  simp [IntertwiningMap.comp_apply]

/-- Translation after a projection is translation. -/
@[simp]
theorem cosetTranslation_comp_cosetProjection {g : G} (h : ConjAct.toConjAct g • U ≤ V)
    (hU : U' ≤ U) :
    (cosetTranslation A g h).comp (cosetProjection A hU) =
      cosetTranslation A g ((Subgroup.pointwise_smul_le_pointwise_smul_iff.2 hU).trans h) := by
  ext1
  simp [IntertwiningMap.comp_apply]

/-- A projection after translation is translation. Together with
`Representation.cosetTranslation_comp_cosetProjection`, this says that the projections commute with
translation. -/
@[simp]
theorem cosetProjection_comp_cosetTranslation {g : G} (h : ConjAct.toConjAct g • U ≤ V)
    (hV : V ≤ W) :
    (cosetProjection A hV).comp (cosetTranslation A g h) = cosetTranslation A g (h.trans hV) := by
  ext1
  simp [IntertwiningMap.comp_apply]

section Equiv

variable (A) in
/-- **Right translation onto the conjugate** `V = g U g⁻¹`, as an equivalence
`A[G ⧸ U] ≃ A[G ⧸ V]`, `x U ↦ x g⁻¹ V`: the equivalence of permutation representations induced by
`Subgroup.quotientEquivOfConjAct`. -/
def cosetTranslationEquiv (g : G) (h : ConjAct.toConjAct g • U = V) :
    (ofMulAction A G (G ⧸ U)).Equiv (ofMulAction A G (G ⧸ V)) :=
  TauCeti.ofMulActionEquivCongr A (Subgroup.quotientEquivOfConjAct h)
    (Subgroup.quotientEquivOfConjAct_smul h)

@[simp]
theorem toIntertwiningMap_cosetTranslationEquiv (g : G) (h : ConjAct.toConjAct g • U = V) :
    (cosetTranslationEquiv A g h).toIntertwiningMap = cosetTranslation A g h.le := by
  ext1
  simp [cosetTranslationEquiv]

@[simp]
theorem cosetTranslationEquiv_apply (g : G) (h : ConjAct.toConjAct g • U = V)
    (x : MonoidAlgebra A (G ⧸ U)) :
    cosetTranslationEquiv A g h x = cosetTranslation A g h.le x :=
  congr($(toIntertwiningMap_cosetTranslationEquiv g h) x)

/-- The inverse of translation by `g` is translation by `g⁻¹`. -/
@[simp]
theorem cosetTranslationEquiv_symm (g : G) (h : ConjAct.toConjAct g • U = V) :
    (cosetTranslationEquiv A g h).symm =
      cosetTranslationEquiv A g⁻¹ (by rw [map_inv, ← h, inv_smul_smul]) := by
  have key : (cosetTranslationEquiv A g h).symm.toIntertwiningMap =
      cosetTranslation A g⁻¹ (by rw [map_inv, ← h, inv_smul_smul]) := by
    ext1
    simp [cosetTranslationEquiv]
  exact Equiv.ext <| funext fun x ↦ by simpa using congr($key x)

/-- **Translation onto the conjugate is pullback of functions**: for `V = g U g⁻¹`, the coefficient
of the translate of `x` at `y V` is the coefficient of `x` at `y g U`. -/
theorem coeff_cosetTranslation {g : G} (h : ConjAct.toConjAct g • U = V)
    (x : MonoidAlgebra A (G ⧸ U)) (y : G) :
    (cosetTranslation A g h.le x).coeff (y : G ⧸ V) = x.coeff ((y * g : G) : G ⧸ U) := by
  rw [← cosetTranslationEquiv_apply g h, cosetTranslationEquiv,
    TauCeti.coeff_ofMulActionEquivCongr, Subgroup.quotientEquivOfConjAct_symm_mk]

end Equiv

section Transfer

variable [Fintype (U ⧸ U'.subgroupOf U)]

/-- **The transfers commute with translation**: for `U' ≤ U` and their conjugates `V' = g U' g⁻¹`
and `V = g U g⁻¹`, translation by `g` carries the transfer from `U` to `U'` to the transfer from
`V` to `V'`. -/
theorem cosetTransfer_comp_cosetTranslation [Fintype (V ⧸ V'.subgroupOf V)] (hU : U' ≤ U) {g : G}
    (h' : ConjAct.toConjAct g • U' = V') (h : ConjAct.toConjAct g • U = V) :
    (cosetTransfer A V').comp (cosetTranslation A g h.le) =
      (cosetTranslation A g h'.le).comp (cosetTransfer A U') := by
  have hV : V' ≤ V := h' ▸ h ▸ Subgroup.pointwise_smul_le_pointwise_smul_iff.2 hU
  ext1
  ext q
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
  rw [IntertwiningMap.comp_apply, IntertwiningMap.comp_apply, coeff_cosetTransfer hV,
    coeff_cosetTranslation h, coeff_cosetTranslation h', coeff_cosetTransfer hU]

/-- **Transfer after projection, for a normal subgroup**: if `U'` is normal in `U`, then
`A[G ⧸ U'] → A[G ⧸ U] → A[G ⧸ U']` is the sum of the translations by representatives of
`U ⧸ U'`. -/
theorem cosetTransfer_comp_cosetProjection (hU : U' ≤ U) [(U'.subgroupOf U).Normal] :
    (cosetTransfer A U').comp (cosetProjection A hU) =
      ∑ q : U ⧸ U'.subgroupOf U, cosetTranslation A (q.out : G)
        (Subgroup.conjAct_pointwise_smul_eq_self
          (Subgroup.normal_subgroupOf_iff_le_normalizer hU |>.1 ‹_› q.out.property)).le := by
  ext1
  simp only [IntertwiningMap.comp_apply, cosetProjection_single, cosetTransfer_single, one_mul,
    IntertwiningMap.sum_apply, cosetTranslation_single]
  -- Inversion in the group `U ⧸ U'` matches the coset of `q.out⁻¹` with that of `q⁻¹.out`.
  refine Fintype.sum_equiv (Equiv.inv _) _ _ fun q ↦ ?_
  congr 1
  rw [QuotientGroup.eq, ← Subgroup.coe_inv, ← Subgroup.coe_inv, ← Subgroup.coe_mul,
    ← Subgroup.mem_subgroupOf, ← QuotientGroup.eq_one_iff]
  simp

end Transfer

section RelNorm

variable {X : Type*} [AddCommMonoid X] [Module A X] (ρ : Representation A G X)

/-- **The trace commutes with translation**: for the conjugates `V' = g U' g⁻¹` and `V = g U g⁻¹`,
`tr_{V/V'} (g x) = g tr_{U/U'} x` for a vector `x` fixed by `U'`. -/
theorem relNorm_apply_conj [Fintype (U ⧸ U'.subgroupOf U)] [Fintype (V ⧸ V'.subgroupOf V)] {g : G}
    (h' : ConjAct.toConjAct g • U' = V') (h : ConjAct.toConjAct g • U = V) {x : X}
    (hx : U' ≤ ρ.stabilizer x) :
    relNorm (ρ.comp V.subtype) (V'.subgroupOf V) (ρ g x) =
      ρ g (relNorm (ρ.comp U.subtype) (U'.subgroupOf U) x) := by
  have mem {W W' : Subgroup G} (hW : ConjAct.toConjAct g • W = W') (y : G) :
      y ∈ W' ↔ g⁻¹ * y * g ∈ W := by
    simp [← hW, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ConjAct.smul_def]
  -- Conjugation by `g` carries the transversal of `U'` in `U` to one of `V'` in `V`.
  let f (q : U ⧸ U'.subgroupOf U) : V := ⟨g * q.out * g⁻¹, (mem h _).2 (by simp [mul_assoc])⟩
  have hf : Function.Bijective fun q ↦ (f q : V ⧸ V'.subgroupOf V) := by
    refine ⟨fun q q' hq ↦ ?_, fun y ↦ ?_⟩
    · rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' q', QuotientGroup.eq]
      simpa [f, QuotientGroup.eq, Subgroup.mem_subgroupOf, mem h', mul_assoc] using hq
    · obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
      let u : U := ⟨g⁻¹ * y * g, (mem h _).1 y.property⟩
      refine ⟨QuotientGroup.mk u, ?_⟩
      have := QuotientGroup.eq.1 (QuotientGroup.out_eq' (QuotientGroup.mk u : U ⧸ U'.subgroupOf U))
      simpa [f, u, QuotientGroup.eq, Subgroup.mem_subgroupOf, mem h', mul_assoc] using this
  have hfix (v : V'.subgroupOf V) : ρ.comp V.subtype v (ρ g x) = ρ g x := by
    have := mem_stabilizer.1 (hx ((mem h' _).1 v.property))
    simpa [← mul_apply_eq_comp, ← map_mul, mul_assoc] using congr(ρ g $this)
  rw [relNorm_apply_eq_sum_of_bijective _ f hf hfix, relNorm_apply, map_sum]
  exact Finset.sum_congr rfl fun q _ ↦ by simp [f, ← mul_apply_eq_comp, ← map_mul]

end RelNorm

end Representation
