/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.OpenNormalSubgroup
import Mathlib.Algebra.Group.Submonoid.Finite
import Mathlib.GroupTheory.QuotientGroup.Basic
import TauCeti.GroupTheory.QuotientGroup.Map

/-!
# Open normal subgroups of a product of groups

An open normal subgroup `U` of a product `∀ i, G i` of topological groups constrains only finitely
many coordinates, up to open normal subgroups of the factors: it contains every family whose
coordinates in a suitable finite set `I` lie in suitable open normal subgroups `V i` of `G i`.
Hence `(∀ i, G i) ⧸ U` is a quotient of the finite product `∀ i : I, G i ⧸ V i`.

Likewise the quotient of a binary product `G × H` by an open normal subgroup is a quotient of some
`(G ⧸ V) × (H ⧸ W)`.

So a property of groups that passes to finite products and to quotients holds for the quotients of
`∀ i, G i` by open normal subgroups as soon as it holds for those of every factor. This is how
products of pro-`p` groups are seen to be pro-`p`, and products of pronilpotent groups to be
pronilpotent.

## Main results

* `OpenNormalSubgroup.exists_finset_forall_mem_pi`: an open normal subgroup of a product contains
  a box given by finitely many open normal subgroups of the factors.
* `OpenNormalSubgroup.exists_finset_surjective_pi_quotient`: a quotient of a product by an open
  normal subgroup is a quotient of a finite product of such quotients of the factors.
* `OpenNormalSubgroup.exists_surjective_prod_quotient`: the same for a binary product.
-/

public section

namespace OpenNormalSubgroup

variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]

/-- An open normal subgroup `U` of a product contains every family whose coordinates in some finite
set `I` lie in some open normal subgroups `V i` of the factors. -/
theorem exists_finset_forall_mem_pi (U : OpenNormalSubgroup (∀ i, G i)) :
    ∃ (I : Finset ι) (V : ∀ i, OpenNormalSubgroup (G i)),
      ∀ x : ∀ i, G i, (∀ i ∈ I, x i ∈ V i) → x ∈ U := by
  -- Take a basic box inside `U` around `1`, constraining only the coordinates in a finite set `I`,
  -- and let `V i` be the preimage of `U` under the `i`-th coordinate inclusion.
  classical
  obtain ⟨I, s, hs, hsU⟩ := isOpen_pi_iff.mp U.toOpenSubgroup.isOpen 1 U.toSubgroup.one_mem
  refine ⟨I, fun i ↦ U.comap (MonoidHom.mulSingle G i) (continuous_mulSingle i), fun x hx ↦ ?_⟩
  -- Split `x` into the part supported on `I`, a finite product of `Pi.mulSingle`s lying in `U`,
  -- times the complementary part, which lies in the box.
  have hsplit : x = (fun i ↦ if i ∈ I then x i else 1) * fun i ↦ if i ∈ I then 1 else x i := by
    funext i
    by_cases hi : i ∈ I <;> simp [hi]
  rw [hsplit]
  exact U.toSubgroup.mul_mem
    (Submonoid.pi_mem_of_mulSingle_mem_aux (H := U.toSubgroup.toSubmonoid) I _
      (fun i hi ↦ by simp [hi]) fun i hi ↦ by
        simp only [hi, ite_true]
        exact mem_comap.mp (hx i hi))
    (hsU fun i hi ↦ by simpa [Finset.mem_coe.mp hi] using (hs i (Finset.mem_coe.mp hi)).2)

/-- The quotient of a product by an open normal subgroup is a quotient of a finite product of
quotients of the factors by open normal subgroups. -/
theorem exists_finset_surjective_pi_quotient (U : OpenNormalSubgroup (∀ i, G i)) :
    ∃ (I : Finset ι) (V : ∀ i, OpenNormalSubgroup (G i))
      (φ : (∀ i : I, G i ⧸ (V i).toSubgroup) →* (∀ i, G i) ⧸ U.toSubgroup),
      Function.Surjective φ := by
  classical
  obtain ⟨I, V, hV⟩ := U.exists_finset_forall_mem_pi
  let f : (∀ i, G i) →* ∀ i : I, G i ⧸ (V i).toSubgroup :=
    MonoidHom.pi fun i ↦ (QuotientGroup.mk' (V i).toSubgroup).comp (Pi.evalMonoidHom G i)
  have hf : Function.Surjective f := fun y ↦ by
    choose z hz using fun i : I ↦ QuotientGroup.mk_surjective (y i)
    refine ⟨fun i ↦ if hi : i ∈ I then z ⟨i, hi⟩ else 1, funext fun i ↦ ?_⟩
    simpa [f] using hz i
  have hker : f.ker ≤ (QuotientGroup.mk' U.toSubgroup).ker := fun x hx ↦ by
    rw [QuotientGroup.ker_mk']
    refine hV x fun i hi ↦ (QuotientGroup.eq_one_iff (x i)).mp ?_
    simpa [f] using congrFun (MonoidHom.mem_ker.mp hx) ⟨i, hi⟩
  refine ⟨I, V, f.liftOfSurjective hf ⟨QuotientGroup.mk' U.toSubgroup, hker⟩, fun y ↦ ?_⟩
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
  exact ⟨f x, f.liftOfRightInverse_comp_apply _ _ ⟨QuotientGroup.mk' U.toSubgroup, hker⟩ x⟩

/-- The quotient of a binary product by an open normal subgroup is a quotient of the product of
quotients of the two factors by open normal subgroups. -/
theorem exists_surjective_prod_quotient {G H : Type*} [Group G] [TopologicalSpace G] [Group H]
    [TopologicalSpace H] (U : OpenNormalSubgroup (G × H)) :
    ∃ (V : OpenNormalSubgroup G) (W : OpenNormalSubgroup H)
      (φ : (G ⧸ V.toSubgroup) × (H ⧸ W.toSubgroup) →* (G × H) ⧸ U.toSubgroup),
      Function.Surjective φ := by
  -- Pull `U` back along the coordinate inclusions to open normal subgroups `V` and `W`. Then
  -- `V × W ≤ U`, so `(G × H) ⧸ U` is a quotient of `(G × H) ⧸ (V × W)`.
  let V := U.comap (ContinuousMonoidHom.inl G H).toMonoidHom
    (ContinuousMonoidHom.inl G H).continuous
  let W := U.comap (ContinuousMonoidHom.inr G H).toMonoidHom
    (ContinuousMonoidHom.inr G H).continuous
  have hVW : V.toSubgroup.prod W.toSubgroup ≤ U.toSubgroup :=
    Subgroup.prod_le_iff.mpr ⟨Subgroup.map_le_iff_le_comap.mpr fun g hg ↦ by simpa [V] using hg,
      Subgroup.map_le_iff_le_comap.mpr fun h hh ↦ by simpa [W] using hh⟩
  let e := QuotientGroup.prodMulEquiv V.toSubgroup W.toSubgroup
  exact ⟨V, W, (TauCeti.QuotientGroup.mapOfLE hVW).comp e.symm.toMonoidHom,
    (TauCeti.QuotientGroup.mapOfLE_surjective hVW).comp e.symm.surjective⟩

end OpenNormalSubgroup
