/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.TopologicalAbelianization.Basic
public import TauCeti.Topology.Algebra.Group.TopologicalAbelianization.Lift
public import TauCeti.Topology.Algebra.Group.Transfer

/-!
# The continuous transfer between topological abelianizations

Let `H` be an open subgroup of finite index of a topological group `G`. Mathlib's
`MonoidHom.transfer` of the projection `H → H^{ab}` onto the topological abelianization
`H^{ab} = H ⧸ closure [H, H]` is continuous (`TauCeti.continuous_transfer`). Its target is a
commutative group in which points are closed, so it kills the closure of the commutator subgroup
of `G` and descends to a continuous homomorphism

```text
TopologicalAbelianization.transfer H hH : G^{ab} →ₜ* H^{ab}.
```

This is the **transfer (Verlagerung)** of profinite group theory, the topological counterpart of
`Group.Abelianization.transfer`; in a compact group every open subgroup has finite index. In local
class field theory, for a finite extension `L/K` the transfer from the abelianized absolute Galois
group of `K` to that of `L` corresponds under reciprocity to the inclusion `Kˣ ⊆ Lˣ`.

The transfer is natural for topological group isomorphisms
(`transfer_topologicalAbelianizationCongr`), transitive in towers `K ≤ H ≤ G`
(`map_transfer_transfer`), the identity for `H = G` (`transfer_top`), and followed by the map
induced by the inclusion `H ≤ G` it is the `[G : H]`-th power map (`map_subtype_transfer`). For
`G` commutative it is `x ↦ x ^ [G : H]` read in `H` (`transfer_mk_of_isMulCommutative`). For `H`
normal its image is fixed by the conjugation action of `G ⧸ H` on `H^{ab}` (`smul_transfer`), and
on the class of an element of `H` it is the norm of that action (`transfer_mk_of_mem`).

## Main definitions

* `TopologicalAbelianization.transfer H hH`: the continuous transfer `G^{ab} →ₜ* H^{ab}` to an open
  subgroup `H` of finite index.

## Main results

* `TopologicalAbelianization.transfer_mk`: on the class of `g : G`, the transfer is Mathlib's
  `MonoidHom.transfer` of the projection `H → H^{ab}`.
* `TopologicalAbelianization.lift_transfer_mk`: the transfer of a continuous homomorphism from
  `H` to a commutative `T1` group factors through `transfer H hH`.
* `TopologicalAbelianization.transfer_topologicalAbelianizationCongr`: naturality for an
  isomorphism `G ≃ₜ* G'` carrying `H` onto `H'`.
* `TopologicalAbelianization.map_transfer_transfer`: transitivity for `K ≤ H ≤ G`.
* `TopologicalAbelianization.transfer_top`, `TopologicalAbelianization.map_subtype_transfer`,
  `TopologicalAbelianization.transfer_mk_of_isMulCommutative`: the transfer to `G` itself, the
  transfer followed by the inclusion, and the transfer of a commutative group.
* `TopologicalAbelianization.smul_transfer`, `TopologicalAbelianization.transfer_mk_of_mem`: for
  normal `H`, the image of the transfer lies in the invariants of `G ⧸ H` acting on `H^{ab}` by
  conjugation, and on `H` the transfer is the norm of this action.

## References

* J.-P. Serre, *Local Fields*, Chapter VII, §8 (the transfer) and Chapter XI, §3 (the transfer
  and reciprocity).
* J. Neukirch, A. Schmidt and K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (1.5.9).
-/

public section

namespace TopologicalAbelianization

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

section Transfer

variable (H : Subgroup G) [H.FiniteIndex] (hH : IsOpen (H : Set G))

/-- The **continuous transfer** `G^{ab} →ₜ* H^{ab}` between topological abelianizations, for an
open subgroup `H` of finite index in `G`: Mathlib's `MonoidHom.transfer` of the projection
`H → H^{ab}`, which is continuous and hence kills the closure of the commutator subgroup of `G`. -/
noncomputable def transfer : TopologicalAbelianization G →ₜ* TopologicalAbelianization H :=
  lift ⟨MonoidHom.transfer (QuotientGroup.mk' (commutator H).topologicalClosure),
    TauCeti.continuous_transfer hH QuotientGroup.continuous_mk⟩

/-- On the class of `g : G`, the continuous transfer is Mathlib's `MonoidHom.transfer` of the
projection `H → H^{ab}`. -/
@[simp]
theorem transfer_mk (g : G) :
    transfer H hH (g : TopologicalAbelianization G) =
      MonoidHom.transfer (QuotientGroup.mk' (commutator H).topologicalClosure) g :=
  lift_mk _ g

/-- **The transfer of a continuous homomorphism factors through the continuous transfer.** For a
continuous homomorphism `ϕ` from `H` to a commutative `T1` group, Mathlib's transfer of `ϕ` is the
continuous transfer followed by the homomorphism `H^{ab} →ₜ* A` induced by `ϕ`. -/
theorem lift_transfer_mk {A : Type*} [CommGroup A] [TopologicalSpace A] [T1Space A]
    (ϕ : H →ₜ* A) (g : G) :
    lift ϕ (transfer H hH (g : TopologicalAbelianization G)) =
      MonoidHom.transfer (ϕ : H →* A) g := by
  have h : (lift ϕ : TopologicalAbelianization H →* A).comp
      (QuotientGroup.mk' (commutator H).topologicalClosure) = ϕ :=
    MonoidHom.ext fun h ↦ lift_mk ϕ h
  rw [transfer_mk, ← h, MonoidHom.transfer_comp, MonoidHom.comp_apply, MonoidHom.coe_ofClass]

/-- **Naturality of the transfer.** A topological group isomorphism `e : G ≃ₜ* G'` carrying `H`
onto `H'` intertwines the transfers to `H` and to `H'`: `Ver_{G',H'} ∘ e^{ab} = (e|_H)^{ab} ∘
Ver_{G,H}`. -/
theorem transfer_topologicalAbelianizationCongr {G' : Type*} [Group G'] [TopologicalSpace G']
    [IsTopologicalGroup G'] (e : G ≃ₜ* G') {H' : Subgroup G'} [H'.FiniteIndex]
    (hH' : IsOpen (H' : Set G'))
    (he : H.map e.toMulEquiv.toMonoidHom = H') (x : TopologicalAbelianization G) :
    transfer H' hH' (e.topologicalAbelianizationCongr x) =
      (e.ofSubgroups H H' he).topologicalAbelianizationCongr (transfer H hH x) := by
  induction x using QuotientGroup.induction_on with | H g => ?_
  let ψ : H →* TopologicalAbelianization H' :=
    ((e.ofSubgroups H H' he).topologicalAbelianizationCongr : _ →* _).comp
      (QuotientGroup.mk' (commutator H).topologicalClosure)
  have key := MonoidHom.transfer_apply_of_mulEquiv ψ e.toMulEquiv he
    (QuotientGroup.mk' (commutator H').topologicalClosure) (fun h ↦ ?_) g
  · rw [MonoidHom.transfer_comp] at key
    rw [ContinuousMulEquiv.topologicalAbelianizationCongr_mk, transfer_mk, transfer_mk]
    exact key
  · simp only [ψ, MonoidHom.comp_apply, QuotientGroup.mk'_apply]
    rw [MonoidHom.coe_ofClass, ContinuousMulEquiv.topologicalAbelianizationCongr_mk]
    exact congrArg _ (Subtype.ext (ContinuousMulEquiv.coe_ofSubgroups_apply e he h).symm)

/-- The transfer to the improper subgroup `⊤ ≤ G` is the isomorphism `G^{ab} ≃ₜ* (⊤)^{ab}`
induced by `G ≃ₜ* ⊤`. -/
@[simp]
theorem transfer_top (x : TopologicalAbelianization G) :
    transfer (⊤ : Subgroup G) isOpen_univ x =
      Subgroup.topContinuousMulEquiv.symm.topologicalAbelianizationCongr x := by
  induction x using QuotientGroup.induction_on with | H g => ?_
  have : Subsingleton (G ⧸ (⊤ : Subgroup G)) := QuotientGroup.subsingleton_quotient_top
  have hbij : Function.Bijective fun _ : Unit ↦ ((1 : G) : G ⧸ (⊤ : Subgroup G)) :=
    ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun q ↦ ⟨(), Subsingleton.elim _ _⟩⟩
  rw [transfer_mk, ContinuousMulEquiv.topologicalAbelianizationCongr_mk,
    MonoidHom.transfer_eq_prod_of_bijective _ (fun _ : Unit ↦ (1 : G)) hbij g id
      (fun _ ↦ Subsingleton.elim _ _)]
  simp only [Finset.univ_unique, PUnit.default_eq_unit, inv_one, one_mul, mul_one,
    Finset.prod_singleton, QuotientGroup.mk'_apply]
  exact congrArg _ (Subtype.ext (by simp))

/-- **The transfer followed by the inclusion is a power.** The continuous transfer to `H` followed
by the map `H^{ab} →* G^{ab}` induced by the inclusion raises every element of `G^{ab}` to the
`[G : H]`-th power. -/
@[simp]
theorem map_subtype_transfer (x : TopologicalAbelianization G) :
    map H.subtype continuous_subtypeVal (transfer H hH x) = x ^ H.index := by
  classical
  induction x using QuotientGroup.induction_on with | H g => ?_
  let := H.fintypeQuotientOfFiniteIndex
  have h : (map H.subtype continuous_subtypeVal).comp
      (QuotientGroup.mk' (commutator H).topologicalClosure : H →* TopologicalAbelianization H) =
      (QuotientGroup.mk' (commutator G).topologicalClosure :
        G →* TopologicalAbelianization G).comp H.subtype :=
    MonoidHom.ext fun h ↦ map_mk _ _ h
  rw [transfer_mk, ← MonoidHom.comp_apply, ← MonoidHom.transfer_comp, h,
    MonoidHom.transfer_eq_prod_quotient_orbitRel_zpowers_quot]
  simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, QuotientGroup.mk'_apply,
    QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_pow, inv_mul_cancel_comm,
    Finset.prod_pow_eq_pow_sum, ← Subgroup.index_eq_sum_minimalPeriod H g]

open scoped IsMulCommutative in
/-- **The transfer of a commutative group** sends the class of `g` to the class of `g ^ [G : H]`,
an element of `H`. -/
theorem transfer_mk_of_isMulCommutative [IsMulCommutative G] (g : G) :
    transfer H hH (g : TopologicalAbelianization G) =
      ((⟨g ^ H.index, MonoidHom.transfer_eq_pow_aux g
        fun k g₀ _ ↦ inv_mul_cancel_comm g₀ (g ^ k)⟩ : H) : TopologicalAbelianization H) := by
  rw [transfer_mk]
  exact MonoidHom.transfer_eq_pow _ g fun k g₀ _ ↦ inv_mul_cancel_comm g₀ (g ^ k)

/-- **The image of the transfer is invariant.** For normal `H`, the conjugation action of `G ⧸ H`
on `H^{ab}` fixes every value of the transfer. -/
@[simp]
theorem smul_transfer [H.Normal] (q : G ⧸ H) (x : TopologicalAbelianization G) :
    q • transfer H hH x = transfer H hH x := by
  induction q using QuotientGroup.induction_on with | H a => ?_
  induction x using QuotientGroup.induction_on with | H g => ?_
  let φ : H →* TopologicalAbelianization H := QuotientGroup.mk' (commutator H).topologicalClosure
  let χ := MulDistribMulAction.toMonoidHom (TopologicalAbelianization H) (ConjAct.toConjAct a)
  have he : H.map (MulAut.conj a⁻¹).toMonoidHom = H := Subgroup.Normal.map_conj_eq H a⁻¹
  -- Conjugation by `a` on `H^{ab}` undoes conjugation by `a⁻¹` on `H`.
  have key := MonoidHom.transfer_apply_of_mulEquiv φ (MulAut.conj a⁻¹) he (χ.comp φ)
    (fun h ↦ ?_) g
  · simp only [χ, MonoidHom.transfer_comp, MonoidHom.comp_apply, map_inv, MulAut.conj_inv_apply,
      map_mul, inv_mul_cancel_comm, MulDistribMulAction.toMonoidHom_apply] at key
    rw [transfer_mk, mk_smul]
    exact key
  · simp only [χ, φ, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
      MulDistribMulAction.toMonoidHom_apply, toConjAct_smul_mk]
    exact congrArg _ (Subtype.ext (by simp [MulAut.conjNormal_apply, mul_assoc]))

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex in
/-- **On a normal subgroup the transfer is the norm.** For normal `H` and `h ∈ H`, the transfer
of the class of `h` is the product of the conjugates `q • [h]` over `q ∈ G ⧸ H`. -/
theorem transfer_mk_of_mem [H.Normal] (h : H) :
    transfer H hH ((h : G) : TopologicalAbelianization G) =
      ∏ q : G ⧸ H, q • (h : TopologicalAbelianization H) := by
  rw [transfer_mk, MonoidHom.transfer_eq_prod_mul_out]
  refine Finset.prod_congr rfl fun q _ ↦ ?_
  rw [← QuotientGroup.out_eq' q, mk_smul_mk, QuotientGroup.mk'_apply]
  congr 1
  apply Subtype.ext
  simp [MulAut.conjNormal_apply, (QuotientGroup.eq_one_iff (h : G)).mpr h.property]

end Transfer

/-- **Transitivity of the transfer.** For subgroups `K ≤ H ≤ G` with `K` open of finite index
(so that `H` is open of finite index too), transferring from `G` to `H` and then from `H` to
`K.subgroupOf H` agrees, after the isomorphism `K.subgroupOf H ≃* K`, with transferring directly
from `G` to `K`. -/
theorem map_transfer_transfer {K H : Subgroup G} (hKH : K ≤ H) [K.FiniteIndex]
    (hK : IsOpen (K : Set G)) (x : TopologicalAbelianization G) :
    haveI := Subgroup.finiteIndex_of_le hKH
    map (Subgroup.subgroupOfEquivOfLe hKH : K.subgroupOf H →* K)
        ((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _)
        (transfer (K.subgroupOf H) (hK.preimage continuous_subtypeVal)
          (transfer H (Subgroup.isOpen_mono hKH hK) x)) =
      transfer K hK x := by
  have := Subgroup.finiteIndex_of_le hKH
  induction x using QuotientGroup.induction_on with | H g => ?_
  have h₁ : (transfer (K.subgroupOf H) (hK.preimage continuous_subtypeVal) :
      TopologicalAbelianization H →* TopologicalAbelianization (K.subgroupOf H)).comp
        (QuotientGroup.mk' (commutator H).topologicalClosure) =
      MonoidHom.transfer (QuotientGroup.mk' (commutator (K.subgroupOf H)).topologicalClosure) :=
    MonoidHom.ext fun h ↦ transfer_mk _ _ h
  have h₂ : (map (Subgroup.subgroupOfEquivOfLe hKH : K.subgroupOf H →* K)
        ((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _)).comp
        (QuotientGroup.mk' (commutator (K.subgroupOf H)).topologicalClosure) =
      (QuotientGroup.mk' (commutator K).topologicalClosure).comp
        (Subgroup.subgroupOfEquivOfLe hKH : K.subgroupOf H →* K) :=
    MonoidHom.ext fun k ↦ map_mk _ _ k
  have key := DFunLike.congr_fun
    (MonoidHom.transfer_transfer hKH (QuotientGroup.mk' (commutator K).topologicalClosure)) g
  rw [← h₂, MonoidHom.transfer_comp, MonoidHom.transfer_comp, ← h₁, MonoidHom.transfer_comp]
    at key
  rw [transfer_mk, transfer_mk]
  exact key

end TopologicalAbelianization
