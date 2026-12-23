/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Admissible
public import TauCeti.RepresentationTheory.Tensor.Pi.Invariants
public import TauCeti.RepresentationTheory.Tensor.Restricted
import Mathlib.LinearAlgebra.PiTensorProduct.Finite
import TauCeti.LinearAlgebra.PiTensorProduct.Basis.Basic
import TauCeti.Topology.Algebra.RestrictedProduct.ProductLevel

/-!
# Invariants and admissibility of restricted tensor products

Let `ρ i` be representations of groups `G i` on vector spaces `W i`, with references `w i`
fixed by `K i` for almost all `i`, and let `V i` be subgroups of `G i`. The subgroup
`TauCeti.integralSubgroupOf K V` of `Πʳ i, [G i, K i]`, of the elements `x` with `x i ∈ V i` for all
`i`, acts on the restricted tensor product. It is the product `∏ i, V i` if `V i ≤ K i` for almost
all `i`. If the line spanned by `w i` is the space of invariants of `V i` for all `i` outside a
finite set `S`, then the invariants of `integralSubgroupOf K V` are the tensor product of the
invariants of the `V i` over `S` (`Representation.invariants_restrictedTensor_comp_subtype`). If
also `w i ≠ 0` for all `i` outside `S`, then their dimension is the product of the dimensions
(`Representation.finrank_invariants_restrictedTensor_comp_subtype`).

It follows that a restricted tensor product of admissible representations is admissible, when the
spherical spaces `(W i) ^ (K i)` are at most one-dimensional for almost all `i`
(`Representation.isAdmissible_restrictedTensor`): every compact open subgroup of the restricted
product contains a product `∏ i, V i` with `V i = K i` for almost all `i`.

## Main results

* `Representation.invariants_restrictedTensor_comp_subtype`: the invariants of the subgroup
  `integralSubgroupOf K V`.
* `Representation.finrank_invariants_restrictedTensor_comp_subtype`: their dimension.
* `Representation.isAdmissible_restrictedTensor`: admissibility.

## References

* D. Flath, *Decomposition of representations into tensor products*, in *Automorphic forms,
  representations and L-functions*, Proc. Sympos. Pure Math. **33**, Part 1 (1979), §2.
-/

public section

noncomputable section

open Filter TauCeti TauCeti.RestrictedTensor
open scoped RestrictedProduct TensorProduct

namespace Representation

variable {ι : Type*} [DecidableEq ι] {k : Type*} [Field k]
  {G : ι → Type*} [∀ i, Group (G i)] {K : ∀ i, Subgroup (G i)}
  {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]
  {ρ : ∀ i, Representation k (G i) (W i)} {w : ∀ i, W i}
  (hw : ∀ᶠ i in cofinite, ∀ g ∈ K i, ρ i g (w i) = w i)

section Invariants

variable {V : ∀ i, Subgroup (G i)} {S : Finset ι}

/-- A tensor of invariants at a stage `T ⊇ S` comes from the stage `S`, if the invariants outside
`S` are spanned by the references. -/
private theorem ofFinite_map_subtype_mem_range {T : Finset ι} (hST : S ⊆ T)
    (hV : ∀ i ∉ S, invariants ((ρ i).comp (V i).subtype) = k ∙ w i)
    (y : ⨂[k] i : T, invariants ((ρ i).comp (V i).subtype)) :
    ofFinite k W w T
        (PiTensorProduct.map (fun i : T ↦ (invariants ((ρ i).comp (V i).subtype)).subtype) y) ∈
      LinearMap.range (ofFinite k W w S ∘ₗ
        PiTensorProduct.map fun i : S ↦ (invariants ((ρ i).comp (V i).subtype)).subtype) := by
  induction y using PiTensorProduct.induction_on with
  | add y y' hy hy' => simpa only [map_add] using add_mem hy hy'
  | smul_tprod r f =>
    rw [map_smul, map_smul]
    refine Submodule.smul_mem _ r ?_
    -- Outside `S` the vector `f i` is a multiple `c i • w i`.
    have hc (i : T) : ∃ c : k, (f i : W i) =
        c • Function.updateFinset w S (fun j ↦ (f ⟨j, hST j.property⟩ : W j)) i := by
      by_cases hi : (i : ι) ∈ S
      · exact ⟨1, by rw [Function.updateFinset_apply_of_mem hi, one_smul]⟩
      · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 ((hV i hi).le (f i).property)
        exact ⟨c, by rw [Function.updateFinset_apply_of_notMem hi, hc]⟩
    choose c hc using hc
    refine ⟨(∏ i, c i) • PiTensorProduct.tprod k fun j : S ↦ f ⟨j, hST j.property⟩, ?_⟩
    rw [map_smul, LinearMap.comp_apply, PiTensorProduct.map_tprod, PiTensorProduct.map_tprod,
      ← ofFinite_stageMap hST, stageMap_tprod, ← map_smul]
    have hf : (fun i : T ↦ (invariants ((ρ i).comp (V i).subtype)).subtype (f i)) = fun i ↦
        c i • Function.updateFinset w S (fun j ↦ (f ⟨j, hST j.property⟩ : W j)) i :=
      funext fun i ↦ (Submodule.subtype_apply _).trans (hc i)
    rw [hf, MultilinearMap.map_smul_univ]
    simp only [Finset.restrict_def, Submodule.subtype_apply, RingHom.id_apply]

/-- An element of a finite stage `T` that is fixed by `integralSubgroupOf K V` is fixed by the
product of the `V i` over `T`, if the references outside `T` are nonzero. -/
private theorem mem_invariants_of_ofFinite_mem_invariants {T : Finset ι} (hw0 : ∀ i ∉ T, w i ≠ 0)
    {y : ⨂[k] i : T, W i} (hz : ofFinite k W w T y ∈
      invariants ((restrictedTensor ρ w hw).comp (integralSubgroupOf K V).subtype)) :
    y ∈ (piExternalTensor fun i : T ↦ (ρ i).comp (V i).subtype).invariants := by
  intro g
  -- Extend `g` by `1` outside `T` to an element of `integralSubgroupOf K V`.
  let x : Πʳ i, [G i, K i] :=
    ⟨fun i ↦ if h : i ∈ T then (g ⟨i, h⟩ : G i) else 1, by
      filter_upwards [T.finite_toSet.compl_mem_cofinite] with i hi
      rw [dite_eq_right (by simpa using hi)]
      exact (K i).one_mem⟩
  have hxT (i : T) : x i = g i := dite_eq_left i.property
  have hx1 (i : ι) (hi : i ∉ T) : x i = 1 := dite_eq_right hi
  have hx : x ∈ integralSubgroupOf K V := by
    rw [mem_integralSubgroupOf]
    intro i
    by_cases hi : i ∈ T
    · exact hxT ⟨i, hi⟩ ▸ (g ⟨i, hi⟩).property
    · exact hx1 i hi ▸ (V i).one_mem
  have := hz ⟨x, hx⟩
  rw [MonoidHom.comp_apply, Subgroup.subtype_apply,
    restrictedTensor_ofFinite hw x fun i hi ↦ by rw [hx1 i hi, map_one, one_apply_eq_self]]
    at this
  have := ofFinite_injective T hw0 this
  simpa only [hxT, piExternalTensor_apply, MonoidHom.comp_apply, Subgroup.subtype_apply]
    using this

/-- **Invariants in a restricted tensor product.** If outside the finite set `S` the references span
the invariants of `V i`, then the invariants of the subgroup of the elements `x` of the restricted
product with `x i ∈ V i` for all `i` are the image of `⨂_{i ∈ S} (W i) ^ (V i)`. -/
theorem invariants_restrictedTensor_comp_subtype
    (hV : ∀ i ∉ S, invariants ((ρ i).comp (V i).subtype) = k ∙ w i) :
    invariants ((restrictedTensor ρ w hw).comp (integralSubgroupOf K V).subtype) =
      LinearMap.range (ofFinite k W w S ∘ₗ
        PiTensorProduct.map fun i : S ↦ (invariants ((ρ i).comp (V i).subtype)).subtype) := by
  refine le_antisymm (fun z hz ↦ ?_) ?_
  · -- If infinitely many references vanish then the restricted tensor product is zero.
    by_cases h0 : {i | w i = 0}.Infinite
    · have _ : Subsingleton (RestrictedTensor k W w) :=
        subsingleton_of_infinite_setOf_ref_eq_zero h0
      exact Subsingleton.elim 0 z ▸ zero_mem _
    rw [Set.not_infinite] at h0
    obtain ⟨T₀, y₀, rfl⟩ := exists_ofFinite z
    -- Move to a stage `T` containing `S` and the places where the reference vanishes.
    obtain ⟨T, hST, h0T, y, hy⟩ : ∃ (T : Finset ι) (_ : S ⊆ T) (_ : h0.toFinset ⊆ T)
        (y : ⨂[k] i : T, W i), ofFinite k W w T₀ y₀ = ofFinite k W w T y :=
      ⟨T₀ ∪ (S ∪ h0.toFinset), Finset.subset_union_left.trans Finset.subset_union_right,
        Finset.subset_union_right.trans Finset.subset_union_right,
        stageMap k w Finset.subset_union_left y₀, by rw [ofFinite_stageMap]⟩
    rw [hy] at hz ⊢
    have hinv := mem_invariants_of_ofFinite_mem_invariants hw
      (fun i hi h ↦ hi (h0T (h0.mem_toFinset.2 h))) hz
    rw [invariants_piExternalTensor] at hinv
    obtain ⟨y', rfl⟩ := hinv
    exact ofFinite_map_subtype_mem_range hST hV y'
  · rintro _ ⟨y, rfl⟩ x
    have hx := (mem_integralSubgroupOf K V x.val).1 x.property
    have hfix (i : ι) (hi : i ∉ S) : ρ i (x.val i) (w i) = w i := by
      have : w i ∈ invariants ((ρ i).comp (V i).subtype) :=
        hV i hi ▸ Submodule.mem_span_singleton_self _
      exact this ⟨_, hx i⟩
    rw [MonoidHom.comp_apply, Subgroup.subtype_apply, LinearMap.comp_apply,
      restrictedTensor_ofFinite hw _ hfix, ← LinearMap.comp_apply (PiTensorProduct.map _),
      ← PiTensorProduct.map_comp]
    congr 3
    funext i
    ext v
    exact v.property ⟨_, hx i⟩

/-- **The dimension of the invariants in a restricted tensor product**: if outside the finite set
`S` the references are nonzero and span the invariants of `V i`, then the invariants of the subgroup
of the elements `x` with `x i ∈ V i` for all `i` have as dimension the product over `S` of the
dimensions of the invariants of the `V i`. -/
theorem finrank_invariants_restrictedTensor_comp_subtype (hw0 : ∀ i ∉ S, w i ≠ 0)
    (hV : ∀ i ∉ S, invariants ((ρ i).comp (V i).subtype) = k ∙ w i) :
    Module.finrank k
        (invariants ((restrictedTensor ρ w hw).comp (integralSubgroupOf K V).subtype)) =
      ∏ i ∈ S, Module.finrank k (invariants ((ρ i).comp (V i).subtype)) := by
  have hinj : Function.Injective (ofFinite k W w S ∘ₗ
      PiTensorProduct.map fun i : S ↦ (invariants ((ρ i).comp (V i).subtype)).subtype) :=
    (ofFinite_injective S hw0).comp fun y y' h ↦
      (piTensorProductInvariantsEquiv fun i : S ↦ (ρ i).comp (V i).subtype).injective
        (Subtype.ext (by simpa only [coe_piTensorProductInvariantsEquiv] using h))
  rw [invariants_restrictedTensor_comp_subtype hw hV, LinearMap.finrank_range_of_inj hinj,
    Module.finrank_piTensorProduct, ← Finset.prod_coe_sort S]

end Invariants

section Admissible

variable [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]

/-- **A restricted tensor product of admissible representations is admissible**, if the subgroups
`K i` are open and, for almost all `i`, the space of `K i`-fixed vectors of `W i` is at most
one-dimensional. -/
theorem isAdmissible_restrictedTensor (hK : ∀ i, IsOpen (K i : Set (G i)))
    [∀ i, IsAdmissible (ρ i)]
    (hsph : ∀ᶠ i in cofinite, Module.finrank k (invariants ((ρ i).comp (K i).subtype)) ≤ 1) :
    IsAdmissible (restrictedTensor ρ w hw) := by
  have _ : Fact (∀ i, IsOpen (K i : Set (G i))) := ⟨hK⟩
  have _ : IsSmooth (restrictedTensor ρ w hw) := isSmooth_restrictedTensor hw hK
  -- If infinitely many references vanish then the representation space is zero.
  by_cases hw0 : ∀ᶠ i in cofinite, w i ≠ 0
  swap
  · have _ : Subsingleton (RestrictedTensor k W w) :=
      subsingleton_of_infinite_setOf_ref_eq_zero fun h ↦
        hw0 (eventually_cofinite.2 (by simpa only [ne_eq, not_not] using h))
    infer_instance
  refine IsAdmissible.of_forall_le (ι := ∀ i, Subgroup (G i))
    (p := fun V ↦ (∀ i, IsOpen (V i : Set (G i))) ∧ (∀ i, IsCompact (V i : Set (G i))) ∧
      ∀ᶠ i in cofinite, V i = K i) (U := integralSubgroupOf K) (fun U hU ↦ ?_) ?_
  · obtain ⟨V, hVo, hVc, hVK, hVU⟩ := exists_compactOpen_product_le hK U hU
    exact ⟨V, ⟨hVo, hVc, hVK⟩, hVU⟩
  · rintro V ⟨hVo, hVc, hVK⟩
    have hfin (i : ι) : Module.Finite k (invariants ((ρ i).comp (V i).subtype)) :=
      IsAdmissible.finite_invariants (ρ := ρ i) ⟨V i, hVo i⟩ (hVc i)
    -- For almost all `i` the reference spans the invariants of `V i = K i`.
    have hV : ∀ᶠ i in cofinite, invariants ((ρ i).comp (V i).subtype) = k ∙ w i := by
      filter_upwards [hw, hw0, hsph, hVK] with i hi hi0 hi1 hiV
      have := hfin i
      rw [hiV] at this ⊢
      have hmem : w i ∈ invariants ((ρ i).comp (K i).subtype) := fun g ↦ hi g g.property
      refine (Submodule.eq_of_le_of_finrank_le
        ((Submodule.span_singleton_le_iff_mem _ _).2 hmem) ?_).symm
      rwa [finrank_span_singleton hi0]
    have hV' : {i | ¬invariants ((ρ i).comp (V i).subtype) = k ∙ w i}.Finite :=
      eventually_cofinite.1 hV
    rw [invariants_restrictedTensor_comp_subtype hw (S := hV'.toFinset)
      fun i hi ↦ by simpa using hi]
    exact isNoetherian_of_isNoetherianRing_of_finite k _

end Admissible

end Representation
