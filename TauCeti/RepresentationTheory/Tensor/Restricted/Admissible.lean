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
import TauCeti.RepresentationTheory.Tensor.Restricted.Local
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

Conversely, if a nonzero restricted tensor product is admissible, and the `K i` are compact and
open, then for almost all `i` the spherical space `(W i) ^ (K i)` is the line spanned by `w i`
(`Representation.eventually_invariants_eq_span_of_isAdmissible_restrictedTensor`). Otherwise the
invariants of a suitable `∏ i, V i` would contain tensor products of arbitrarily many spaces of
dimension at least two
(`Representation.prod_finrank_invariants_le_finrank_invariants_restrictedTensor`).

## Main results

* `Representation.invariants_restrictedTensor_comp_subtype`: the invariants of the subgroup
  `integralSubgroupOf K V`.
* `Representation.finrank_invariants_restrictedTensor_comp_subtype`: their dimension.
* `Representation.prod_finrank_invariants_le_finrank_invariants_restrictedTensor`: a lower bound for
  their dimension, when the references are only assumed to be invariant.
* `Representation.isAdmissible_restrictedTensor`: admissibility.
* `Representation.eventually_invariants_eq_span_of_isAdmissible_restrictedTensor`: the spherical
  lines of an admissible restricted tensor product.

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

/-- The tensors of invariants of the `V i` over a finite stage `S` are invariants of
`integralSubgroupOf K V`, if the references outside `S` are fixed by the `V i`. -/
private theorem range_ofFinite_map_subtype_le_invariants
    (hV : ∀ i ∉ S, w i ∈ invariants ((ρ i).comp (V i).subtype)) :
    LinearMap.range (ofFinite k W w S ∘ₗ
        PiTensorProduct.map fun i : S ↦ (invariants ((ρ i).comp (V i).subtype)).subtype) ≤
      invariants ((restrictedTensor ρ w hw).comp (integralSubgroupOf K V).subtype) := by
  rintro _ ⟨y, rfl⟩ x
  have hx := (mem_integralSubgroupOf K V x.val).1 x.property
  rw [MonoidHom.comp_apply, Subgroup.subtype_apply, LinearMap.comp_apply,
    restrictedTensor_ofFinite hw _ fun i hi ↦ hV i hi ⟨_, hx i⟩,
    ← LinearMap.comp_apply (PiTensorProduct.map _), ← PiTensorProduct.map_comp]
  congr 3
  funext i
  ext v
  exact v.property ⟨_, hx i⟩

/-- A finite stage `S` of tensors of invariants embeds in the restricted tensor product, if the
references outside `S` are nonzero. -/
private theorem ofFinite_comp_map_subtype_injective (hw0 : ∀ i ∉ S, w i ≠ 0) :
    Function.Injective (ofFinite k W w S ∘ₗ
      PiTensorProduct.map fun i : S ↦ (invariants ((ρ i).comp (V i).subtype)).subtype) :=
  (ofFinite_injective S hw0).comp fun y y' h ↦
    (piTensorProductInvariantsEquiv fun i : S ↦ (ρ i).comp (V i).subtype).injective
      (Subtype.ext (by simpa only [coe_piTensorProductInvariantsEquiv] using h))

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
    rcases subsingleton_or_nontrivial (RestrictedTensor k W w) with h | h
    · exact Subsingleton.elim 0 z ▸ zero_mem _
    have h0 : {i | w i = 0}.Finite := by
      simpa only [eventually_cofinite, ne_eq, not_not] using eventually_ref_ne_zero k (w := w)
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
  · exact range_ofFinite_map_subtype_le_invariants hw fun i hi ↦
      hV i hi ▸ Submodule.mem_span_singleton_self _

/-- **The dimension of the invariants in a restricted tensor product**: if outside the finite set
`S` the references are nonzero and span the invariants of `V i`, then the invariants of the subgroup
of the elements `x` with `x i ∈ V i` for all `i` have as dimension the product over `S` of the
dimensions of the invariants of the `V i`. -/
theorem finrank_invariants_restrictedTensor_comp_subtype (hw0 : ∀ i ∉ S, w i ≠ 0)
    (hV : ∀ i ∉ S, invariants ((ρ i).comp (V i).subtype) = k ∙ w i) :
    Module.finrank k
        (invariants ((restrictedTensor ρ w hw).comp (integralSubgroupOf K V).subtype)) =
      ∏ i ∈ S, Module.finrank k (invariants ((ρ i).comp (V i).subtype)) := by
  rw [invariants_restrictedTensor_comp_subtype hw hV,
    LinearMap.finrank_range_of_inj (ofFinite_comp_map_subtype_injective hw0),
    Module.finrank_piTensorProduct, ← Finset.prod_coe_sort S]

/-- If outside the finite set `S` the references are nonzero and fixed by the `V i`, then the
product over `S` of the dimensions of the invariants of the `V i` is at most the dimension of the
invariants of the subgroup of the elements `x` with `x i ∈ V i` for all `i`, if that is finite. -/
theorem prod_finrank_invariants_le_finrank_invariants_restrictedTensor (hw0 : ∀ i ∉ S, w i ≠ 0)
    (hV : ∀ i ∉ S, w i ∈ invariants ((ρ i).comp (V i).subtype))
    [Module.Finite k
      (invariants ((restrictedTensor ρ w hw).comp (integralSubgroupOf K V).subtype))] :
    ∏ i ∈ S, Module.finrank k (invariants ((ρ i).comp (V i).subtype)) ≤ Module.finrank k
      (invariants ((restrictedTensor ρ w hw).comp (integralSubgroupOf K V).subtype)) := by
  rw [← Finset.prod_coe_sort S, ← Module.finrank_piTensorProduct,
    ← LinearMap.finrank_range_of_inj (ofFinite_comp_map_subtype_injective hw0)]
  exact Submodule.finrank_mono (range_ofFinite_map_subtype_le_invariants hw hV)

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
  rcases subsingleton_or_nontrivial (RestrictedTensor k W w) with h | h
  · infer_instance
  have hw0 := eventually_ref_ne_zero k (w := w)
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

include hw in
/-- For a nonzero restricted tensor product of smooth representations, the subgroups `K i` can be
shrunk at finitely many places to compact open subgroups `V i` which all have nonzero fixed
vectors. -/
private theorem exists_compactOpen_forall_invariants_ne_bot
    [Nontrivial (RestrictedTensor k W w)] [∀ i, IsSmooth (ρ i)]
    (hKo : ∀ i, IsOpen (K i : Set (G i))) (hKc : ∀ i, IsCompact (K i : Set (G i))) :
    ∃ V : ∀ i, Subgroup (G i), (∀ i, IsOpen (V i : Set (G i))) ∧
      (∀ i, IsCompact (V i : Set (G i))) ∧ (∀ i, V i ≤ K i) ∧
      (∀ i, invariants ((ρ i).comp (V i).subtype) ≠ ⊥) ∧
      ∀ᶠ i in cofinite, w i ≠ 0 ∧ w i ∈ invariants ((ρ i).comp (K i).subtype) ∧ V i = K i := by
  obtain ⟨f, hf, hn⟩ := exists_forall_ne_zero k (w := w)
  have hVo (i : ι) : IsOpen ((K i ⊓ (ρ i).stabilizer (f i) : Subgroup (G i)) : Set (G i)) :=
    (hKo i).inter (IsSmooth.isOpen_stabilizer (ρ := ρ i) (f i))
  refine ⟨fun i ↦ K i ⊓ (ρ i).stabilizer (f i), hVo, fun i ↦ (hKc i).of_isClosed_subset
    (Subgroup.isClosed_of_isOpen _ (hVo i)) inf_le_left, fun i ↦ inf_le_left,
    fun i ↦ (Submodule.ne_bot_iff _).2 ⟨f i, fun g ↦ mem_stabilizer.1 g.property.2, hn i⟩, ?_⟩
  filter_upwards [hw, hf.eventually_cofinite_notMem] with i hi hfi
  have hfi : f i = w i := not_not.1 hfi
  exact ⟨hfi ▸ hn i, fun g ↦ hi g g.property,
    inf_eq_left.2 fun g hg ↦ mem_stabilizer.2 (by rw [hfi, hi g hg])⟩

variable {hw} in
/-- **The spherical lines of an admissible restricted tensor product.** If a nonzero restricted
tensor product is admissible and the subgroups `K i` are compact and open, then for almost all `i`
the vectors of `W i` fixed by `K i` are the multiples of the reference `w i`. -/
theorem eventually_invariants_eq_span_of_isAdmissible_restrictedTensor
    [Nontrivial (RestrictedTensor k W w)] [IsAdmissible (restrictedTensor ρ w hw)]
    (hKo : ∀ i, IsOpen (K i : Set (G i))) (hKc : ∀ i, IsCompact (K i : Set (G i))) :
    ∀ᶠ i in cofinite, invariants ((ρ i).comp (K i).subtype) = k ∙ w i := by
  have _ : Fact (∀ i, IsOpen (K i : Set (G i))) := ⟨hKo⟩
  have hadm (i : ι) : IsAdmissible (ρ i) := IsAdmissible.of_restrictedTensor (hw := hw)
    (fun U ↦ ⟨⟨U.toSubgroup ⊓ integralSubgroup K, U.isOpen.inter (isOpen_integralSubgroup K hKo)⟩,
      (isCompact_integralSubgroup K hKc).inter_left U.isClosed, fun _ h ↦ h.1⟩) i
  obtain ⟨V, hVo, hVc, hVK, hV0, hgood⟩ :=
    exists_compactOpen_forall_invariants_ne_bot hw hKo hKc
  have hfin : Module.Finite k
      (invariants ((restrictedTensor ρ w hw).comp (integralSubgroupOf K V).subtype)) :=
    IsAdmissible.finite_invariants (ρ := restrictedTensor ρ w hw) ⟨integralSubgroupOf K V,
      isOpen_integralSubgroupOf_of_eventually_le K V hVo (hgood.mono fun _ h ↦ h.2.2.ge)⟩
      (isCompact_integralSubgroupOf_of_eventually_le K V hVc (.of_forall hVK))
  have hfin' (i : ι) : Module.Finite k (invariants ((ρ i).comp (V i).subtype)) :=
    IsAdmissible.finite_invariants (ρ := ρ i) ⟨V i, hVo i⟩ (hVc i)
  -- Each further place at which the fixed vectors are not a line doubles the dimension.
  by_contra hinf
  obtain ⟨F, hF, hFcard⟩ := ((frequently_cofinite_iff_infinite.1 (not_eventually.1 hinf)).sdiff
    (eventually_cofinite.1 hgood)).exists_subset_card_eq (Module.finrank k
      (invariants ((restrictedTensor ρ w hw).comp (integralSubgroupOf K V).subtype)))
  let T := (eventually_cofinite.1 hgood).toFinset ∪ F
  have hT (i : ι) (hi : i ∉ T) := not_not.1 fun h ↦ hi (Finset.mem_union_left F
    ((eventually_cofinite.1 hgood).mem_toFinset.2 h))
  have hle := prod_finrank_invariants_le_finrank_invariants_restrictedTensor hw (S := T) (V := V)
    (fun i hi ↦ (hT i hi).1) fun i hi ↦ (hT i hi).2.2 ▸ (hT i hi).2.1
  have h2 : ∀ i ∈ F, 2 ≤ Module.finrank k (invariants ((ρ i).comp (V i).subtype)) := by
    intro i hi
    obtain ⟨hline, hgi⟩ := hF hi
    obtain ⟨hw0, hwi, hVi⟩ := not_not.1 hgi
    have := hfin' i
    rw [hVi] at this ⊢
    have := Submodule.finrank_lt_finrank_of_lt
      (((Submodule.span_singleton_le_iff_mem _ _).2 hwi).lt_of_ne (Ne.symm hline))
    rwa [finrank_span_singleton hw0] at this
  refine (Nat.lt_two_pow_self (n := F.card)).not_ge ?_
  calc 2 ^ F.card = ∏ _i ∈ F, 2 := by rw [Finset.prod_const]
    _ ≤ ∏ i ∈ F, Module.finrank k (invariants ((ρ i).comp (V i).subtype)) :=
      Finset.prod_le_prod h2
    _ ≤ ∏ i ∈ T, Module.finrank k (invariants ((ρ i).comp (V i).subtype)) :=
      Finset.prod_le_prod_of_subset_of_one_le Finset.subset_union_right fun i _ _ ↦
        Submodule.one_le_finrank_iff.2 (hV0 i)
    _ ≤ F.card := hFcard ▸ hle

end Admissible

end Representation
