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

For subgroups `K ≤ H` of `G` with `K` open of finite index,
`transferOfLE hKH hK : H^{ab} →ₜ* K^{ab}` is the transfer of the topological group `H` to its open
subgroup `K`, read in `K`. It is natural for topological group isomorphisms
(`transferOfLE_topologicalAbelianizationCongr`) and, for `H` and `K` normal in `G`, equivariant for
conjugation by `G` (`transferOfLE_smul`). These are the transition maps of towers of open
subgroups, such as the Kummer sequences of anabelian geometry.

## Main definitions

* `TopologicalAbelianization.transfer H hH`: the continuous transfer `G^{ab} →ₜ* H^{ab}` to an open
  subgroup `H` of finite index.
* `TopologicalAbelianization.transferOfLE hKH hK`: the continuous transfer `H^{ab} →ₜ* K^{ab}`
  between subgroups `K ≤ H` of `G`.

## Main results

* `TopologicalAbelianization.transfer_mk`, `TopologicalAbelianization.transfer_comp_mk'`: on the
  class of `g : G`, the transfer is Mathlib's `MonoidHom.transfer` of the projection `H → H^{ab}`.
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
* `TopologicalAbelianization.transferOfLE_mk`,
  `TopologicalAbelianization.transferOfLE_topologicalAbelianizationCongr`,
  `TopologicalAbelianization.transferOfLE_smul`: the transfer between subgroups on classes, its
  naturality, and its equivariance for conjugation.

For normal `H`, invariance of the image comes from `MonoidHom.apply_transfer_eq_self_of_conj` and
the norm formula from `MonoidHom.transfer_apply_of_mem`; compare the pro-`p` transfer
`TauCeti.abelianizationProPTransfer` to the maximal pro-`p` quotient, whose
`TauCeti.smul_abelianizationProPTransfer` and `TauCeti.abelianizationProPTransfer_apply_of_mem`
are the analogous statements.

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
theorem transfer_mk (g : G) :
    transfer H hH (g : TopologicalAbelianization G) =
      MonoidHom.transfer (QuotientGroup.mk' (commutator H).topologicalClosure) g :=
  lift_mk _ g

/-- The continuous transfer after the projection `G → G^{ab}` is Mathlib's `MonoidHom.transfer` of
the projection `H → H^{ab}`. -/
theorem transfer_comp_mk' :
    (transfer H hH : TopologicalAbelianization G →* TopologicalAbelianization H).comp
        (QuotientGroup.mk' (commutator G).topologicalClosure : G →* TopologicalAbelianization G) =
      MonoidHom.transfer (QuotientGroup.mk' (commutator H).topologicalClosure) :=
  MonoidHom.ext (transfer_mk H hH)

/-- **The transfer of a continuous homomorphism factors through the continuous transfer.** For a
continuous homomorphism `ϕ` from `H` to a commutative `T1` group, Mathlib's transfer of `ϕ` is the
continuous transfer followed by the homomorphism `H^{ab} →ₜ* A` induced by `ϕ`. -/
theorem lift_transfer_mk {A : Type*} [CommGroup A] [TopologicalSpace A] [T1Space A]
    (ϕ : H →ₜ* A) (g : G) :
    lift ϕ (transfer H hH (g : TopologicalAbelianization G)) =
      MonoidHom.transfer (ϕ : H →* A) g := by
  rw [transfer_mk, ← coe_lift_comp_mk' ϕ, MonoidHom.transfer_comp, MonoidHom.comp_apply,
    MonoidHom.coe_ofClass]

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
  rw [transfer_mk, MonoidHom.transfer_top, ContinuousMulEquiv.topologicalAbelianizationCongr_mk,
    QuotientGroup.mk'_apply]
  exact congrArg _ (Subtype.ext (by simp))

/-- **The transfer followed by the inclusion is a power.** The continuous transfer to `H` followed
by the map `H^{ab} →* G^{ab}` induced by the inclusion raises every element of `G^{ab}` to the
`[G : H]`-th power. -/
@[simp]
theorem map_subtype_transfer (x : TopologicalAbelianization G) :
    map H.subtype continuous_subtypeVal (transfer H hH x) = x ^ H.index := by
  induction x using QuotientGroup.induction_on with | H g => ?_
  rw [transfer_mk, ← MonoidHom.comp_apply, ← MonoidHom.transfer_comp,
    map_comp_mk' H.subtype continuous_subtypeVal, MonoidHom.transfer_comp_subtype,
    QuotientGroup.mk'_apply]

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
  rw [transfer_mk]
  exact MonoidHom.apply_transfer_eq_self_of_conj _ a
    (MulDistribMulAction.toMonoidHom (TopologicalAbelianization H) (a : G ⧸ H))
    (fun h ↦ mk_smul_mk H a h) g

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex in
/-- **On a normal subgroup the transfer is the norm.** For normal `H` and `h ∈ H`, the transfer
of the class of `h` is the product of the conjugates `q • [h]` over `q ∈ G ⧸ H`. -/
theorem transfer_mk_of_mem [H.Normal] (h : H) :
    transfer H hH ((h : G) : TopologicalAbelianization G) =
      ∏ q : G ⧸ H, q • (h : TopologicalAbelianization H) := by
  rw [transfer_mk, MonoidHom.transfer_apply_of_mem]
  refine Finset.prod_congr rfl fun q _ ↦ ?_
  rw [QuotientGroup.mk'_apply, ← mk_smul_mk, QuotientGroup.out_eq']

end Transfer

section TransferOfLE

variable {H K : Subgroup G} (hKH : K ≤ H) [K.FiniteIndex] (hK : IsOpen (K : Set G))

/-- The **continuous transfer `H^{ab} →ₜ* K^{ab}` between subgroups** `K ≤ H` of `G`, for `K` open
of finite index: the continuous transfer of the topological group `H` to its open subgroup
`K.subgroupOf H`, read in `K` through the isomorphism `K.subgroupOf H ≃* K`. -/
noncomputable def transferOfLE : TopologicalAbelianization H →ₜ* TopologicalAbelianization K :=
  ContinuousMonoidHom.comp
    ⟨map (Subgroup.subgroupOfEquivOfLe hKH : K.subgroupOf H →* K)
        ((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _),
      continuous_map _ _⟩
    (transfer (K.subgroupOf H) (hK.preimage continuous_subtypeVal))

/-- On the class of `h : H`, the transfer between subgroups is Mathlib's `MonoidHom.transfer` of
the projection `K → K^{ab}`, regarded as a homomorphism on `K.subgroupOf H`. -/
theorem transferOfLE_mk (h : H) :
    transferOfLE hKH hK (h : TopologicalAbelianization H) =
      MonoidHom.transfer ((QuotientGroup.mk' (commutator K).topologicalClosure).comp
        (Subgroup.subgroupOfEquivOfLe hKH : K.subgroupOf H →* K)) h := by
  rw [← map_comp_mk' (Subgroup.subgroupOfEquivOfLe hKH : K.subgroupOf H →* K)
      ((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _),
    MonoidHom.transfer_comp, MonoidHom.comp_apply, ← transfer_mk]
  rfl

/-- **Naturality of the transfer between subgroups.** A topological group isomorphism
`e : G ≃ₜ* G'` carrying `K ≤ H` onto `K' ≤ H'` intertwines the transfers `H^{ab} → K^{ab}` and
`H'^{ab} → K'^{ab}`. -/
theorem transferOfLE_topologicalAbelianizationCongr {G' : Type*} [Group G'] [TopologicalSpace G']
    [IsTopologicalGroup G'] (e : G ≃ₜ* G') {H' K' : Subgroup G'} (hK'H' : K' ≤ H')
    [K'.FiniteIndex] (hK' : IsOpen (K' : Set G')) (eH : H.map e.toMulEquiv.toMonoidHom = H')
    (eK : K.map e.toMulEquiv.toMonoidHom = K') (x : TopologicalAbelianization H) :
    transferOfLE hK'H' hK' ((e.ofSubgroups H H' eH).topologicalAbelianizationCongr x) =
      (e.ofSubgroups K K' eK).topologicalAbelianizationCongr (transferOfLE hKH hK x) := by
  induction x using QuotientGroup.induction_on with | H h => ?_
  let f : H ≃* H' := (e.ofSubgroups H H' eH).toMulEquiv
  -- The restriction of `e` to `H` carries `K.subgroupOf H` onto `K'.subgroupOf H'`.
  have hsub : (K.subgroupOf H).map (f : H →* H') = K'.subgroupOf H' := by
    ext x'
    rw [Subgroup.map_equiv_eq_comap_symm, Subgroup.mem_comap, Subgroup.mem_subgroupOf,
      Subgroup.mem_subgroupOf, ← eK, Subgroup.mem_map_equiv]
    exact Iff.of_eq (congrArg (· ∈ K) (e.coe_ofSubgroups_symm_apply eH x'))
  have key := MonoidHom.transfer_apply_of_mulEquiv
    ((((e.ofSubgroups K K' eK).topologicalAbelianizationCongr :
        TopologicalAbelianization K →* TopologicalAbelianization K')).comp
      ((QuotientGroup.mk' (commutator K).topologicalClosure).comp
        (Subgroup.subgroupOfEquivOfLe hKH : K.subgroupOf H →* K))) f hsub
    ((QuotientGroup.mk' (commutator K').topologicalClosure).comp
      (Subgroup.subgroupOfEquivOfLe hK'H' : K'.subgroupOf H' →* K')) (fun k ↦ ?_) h
  · rw [MonoidHom.transfer_comp] at key
    rw [ContinuousMulEquiv.topologicalAbelianizationCongr_mk, transferOfLE_mk, transferOfLE_mk]
    exact key
  · simp only [MonoidHom.comp_apply, QuotientGroup.mk'_apply, MonoidHom.coe_ofClass,
      ContinuousMulEquiv.topologicalAbelianizationCongr_mk]
    exact congrArg _ (Subtype.ext (by simp [f]))

/-- **The transfer between normal subgroups is equivariant for conjugation.** For normal
subgroups `K ≤ H` of `G`, the transfer `H^{ab} → K^{ab}` commutes with conjugation by `G`. -/
theorem transferOfLE_smul [H.Normal] [K.Normal] (g : ConjAct G) (x : TopologicalAbelianization H) :
    transferOfLE hKH hK (g • x) = g • transferOfLE hKH hK x := by
  induction x using QuotientGroup.induction_on with | H h => ?_
  let f : H ≃* H := MulDistribMulAction.toMulEquiv H g
  -- Conjugation by `g` on `H` carries `K.subgroupOf H` onto itself.
  have hsub : (K.subgroupOf H).map (f : H →* H) = K.subgroupOf H := by
    ext x'
    rw [Subgroup.map_equiv_eq_comap_symm, Subgroup.mem_comap, Subgroup.mem_subgroupOf,
      Subgroup.mem_subgroupOf]
    have hx : ((f.symm x' : H) : G) = (ConjAct.ofConjAct g)⁻¹ * x' * ConjAct.ofConjAct g := by
      simp [f, ConjAct.Subgroup.val_conj_smul, ConjAct.smul_def]
    rw [MonoidHom.coe_ofClass, hx]
    refine ⟨fun hx' ↦ ?_,
      fun hx' ↦ by simpa using ‹K.Normal›.conj_mem _ hx' (ConjAct.ofConjAct g)⁻¹⟩
    simpa [mul_assoc] using ‹K.Normal›.conj_mem _ hx' (ConjAct.ofConjAct g)
  have key := MonoidHom.transfer_apply_of_mulEquiv
    ((MulDistribMulAction.toMonoidHom (TopologicalAbelianization K) g).comp
      ((QuotientGroup.mk' (commutator K).topologicalClosure).comp
        (Subgroup.subgroupOfEquivOfLe hKH : K.subgroupOf H →* K))) f hsub
    ((QuotientGroup.mk' (commutator K).topologicalClosure).comp
      (Subgroup.subgroupOfEquivOfLe hKH : K.subgroupOf H →* K)) (fun k ↦ ?_) h
  · rw [MonoidHom.transfer_comp] at key
    rw [MulAction.Quotient.smul_mk, transferOfLE_mk, transferOfLE_mk]
    exact key
  · simp only [MonoidHom.comp_apply, QuotientGroup.mk'_apply,
      MulDistribMulAction.toMonoidHom_apply, MulAction.Quotient.smul_mk]
    exact congrArg _ (Subtype.ext (by simp [f, ConjAct.Subgroup.val_conj_smul]))

end TransferOfLE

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
  have key := DFunLike.congr_fun
    (MonoidHom.transfer_transfer hKH (QuotientGroup.mk' (commutator K).topologicalClosure)) g
  rw [← map_comp_mk' (Subgroup.subgroupOfEquivOfLe hKH : K.subgroupOf H →* K)
      ((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _),
    MonoidHom.transfer_comp, MonoidHom.transfer_comp,
    ← transfer_comp_mk' (K.subgroupOf H) (hK.preimage continuous_subtypeVal),
    MonoidHom.transfer_comp] at key
  rw [transfer_mk, transfer_mk]
  exact key

end TopologicalAbelianization
