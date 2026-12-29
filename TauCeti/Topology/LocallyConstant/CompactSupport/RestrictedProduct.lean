/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.PiTensorProduct.Restricted
public import TauCeti.Topology.LocallyConstant.CompactSupport.Kunneth
public import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace
import TauCeti.Topology.Algebra.RestrictedProduct.Box
import TauCeti.Topology.Algebra.RestrictedProduct.ContinuousRng

/-!
# Test functions on a restricted product

Let `X i` be Hausdorff spaces with compact open subsets `K i`, indexed by a possibly infinite type,
and `R` a commutative semiring. The locally constant functions with compact support on the
restricted product `Πʳ i, [X i, K i]` are the restricted tensor product of the spaces
`C_c^∞(X i, R)` with respect to the indicators `1_{K i}`
(`LocallyConstant.compactlySupported.restrictedTensorEquiv`). A restricted pure tensor `⨂ₜ i, f i`,
where `f i = 1_{K i}` for almost all `i`, corresponds to the function `x ↦ ∏ᶠ i, f i (x i)`, a
product with only finitely many factors different from `1`.

For the finite adeles of a number field this is the description of the Schwartz–Bruhat functions
as sums of products of local ones. For the finite adelic points of a reductive group it is the
factorization of the test functions over the finite places.

## Main definitions

* `LocallyConstant.compactlySupported.unitIndicator R hKo hKc`: the indicator `1_K` of a compact
  open set.
* `LocallyConstant.compactlySupported.restrictedTensorHom`: the map from the restricted tensor
  product of the `C_c^∞(X i, R)` to `C_c^∞(Πʳ i, [X i, K i], R)`.
* `LocallyConstant.compactlySupported.restrictedTensorEquiv`: the resulting equivalence.

## References

* D. Flath, *Decomposition of representations into tensor products*, in *Automorphic forms,
  representations and L-functions*, Proc. Sympos. Pure Math. **33**, Part 1 (1979), §2.
-/

public section

open Filter Function Set TauCeti
open scoped RestrictedProduct TensorProduct

namespace LocallyConstant.compactlySupported

variable (R : Type*) [CommSemiring R]

section Indicator

variable {X : Type*} [TopologicalSpace X] [T2Space X] {K : Set X}

/-- The indicator function `1_K` of a compact open subset `K` of a Hausdorff space, that is
`compactOpenIndicator K 1`, as an element of the space of locally constant functions with compact
support. -/
noncomputable def unitIndicator (hKo : IsOpen K) (hKc : IsCompact K) : compactlySupported R X R :=
  ⟨compactOpenIndicator ⟨⟨K, hKc⟩, hKo⟩ 1, compactOpenIndicator_mem_compactlySupported _ _⟩

theorem coe_unitIndicator (hKo : IsOpen K) (hKc : IsCompact K) :
    (unitIndicator R hKo hKc : LocallyConstant X R) = compactOpenIndicator ⟨⟨K, hKc⟩, hKo⟩ 1 :=
  (rfl)

@[simp]
theorem unitIndicator_apply (hKo : IsOpen K) (hKc : IsCompact K) (x : X) :
    (unitIndicator R hKo hKc : LocallyConstant X R) x = K.indicator 1 x := by
  rw [coe_unitIndicator, coe_compactOpenIndicator]
  rfl

end Indicator

variable {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)] {K : ∀ i, Set (X i)}

section Stage

variable (K) in
/-- The points of the restricted product lying in `K i` for every `i` outside a finite set `S`. -/
private def integralOff (S : Finset ι) : Set (Πʳ i, [X i, K i]) :=
  {x | ∀ i ∉ S, x i ∈ K i}

variable (K) in
/-- The projection of the restricted product to the coordinates in `S`. -/
private def restrictStage (S : Finset ι) : C(Πʳ i, [X i, K i], ∀ i : S, X i) :=
  ⟨fun x i ↦ x i, continuous_pi fun i ↦ RestrictedProduct.continuous_eval i.val⟩

section UpdateStage

variable [DecidableEq ι]

/-- Overwriting the coordinates in `S` of a point of the restricted product. -/
private def updateStage (x₀ : Πʳ i, [X i, K i]) (S : Finset ι) (z : ∀ i : S, X i) :
    Πʳ i, [X i, K i] :=
  ⟨updateFinset x₀ S z, (x₀.eventually.and S.eventually_cofinite_notMem).mono fun i hi ↦ by
    rw [updateFinset_apply_of_notMem hi.2]
    exact hi.1⟩

omit [∀ i, TopologicalSpace (X i)] in
private theorem updateStage_apply_of_mem (x₀ : Πʳ i, [X i, K i]) {S : Finset ι}
    (z : ∀ i : S, X i) {i : ι} (hi : i ∈ S) : updateStage x₀ S z i = z ⟨i, hi⟩ :=
  updateFinset_apply_of_mem hi

omit [∀ i, TopologicalSpace (X i)] in
private theorem updateStage_mem_integralOff {x₀ : Πʳ i, [X i, K i]} {S : Finset ι}
    (hx₀ : x₀ ∈ integralOff K S) (z : ∀ i : S, X i) : updateStage x₀ S z ∈ integralOff K S :=
  fun i hi ↦ by
    rw [show updateStage x₀ S z i = x₀ i from updateFinset_apply_of_notMem hi]
    exact hx₀ i hi

private theorem restrictStage_updateStage (x₀ : Πʳ i, [X i, K i]) (S : Finset ι)
    (z : ∀ i : S, X i) : restrictStage K S (updateStage x₀ S z) = z :=
  funext fun i ↦ updateStage_apply_of_mem x₀ z i.property

private theorem continuous_updateStage {x₀ : Πʳ i, [X i, K i]} {S : Finset ι}
    (hx₀ : x₀ ∈ integralOff K S) : Continuous (updateStage x₀ S) := by
  refine (continuous_restrictedProduct_iff_of_forall_mem (T := (S : Set ι)ᶜ)
    (le_principal_iff.2 S.finite_toSet.compl_mem_cofinite) fun z i hi ↦
      updateStage_mem_integralOff hx₀ z i hi).2 (continuous_pi fun i ↦ ?_)
  by_cases hi : i ∈ S
  · simpa only [updateStage_apply_of_mem x₀ _ hi] using continuous_apply _
  · exact continuous_const.congr fun z ↦ (updateFinset_apply_of_notMem hi).symm

end UpdateStage

variable {R} in
/-- A test function on the restricted product only depends on the coordinates in some finite set
`S`, on the points lying in `K i` for `i ∉ S`, and vanishes at the other points. -/
private theorem exists_finset_dependsOn (hKo : ∀ i, IsOpen (K i))
    (f : compactlySupported R (Πʳ i, [X i, K i]) R) (S₀ : Finset ι) :
    ∃ S, S₀ ⊆ S ∧ (∀ x, f.val x ≠ 0 → x ∈ integralOff K S) ∧
      ∀ x ∈ integralOff K S, ∀ y ∈ integralOff K S, (∀ i ∈ S, x i = y i) → f.val x = f.val y := by
  classical
  -- Cover the support by finitely many open boxes on which `f` is constant.
  have h (x : Πʳ i, [X i, K i]) := RestrictedProduct.exists_open_box_subset_of_isOpen
    (.of_forall hKo) (rfl : f.val x = f.val x) (f.val.isLocallyConstant.isOpen_fiber (f.val x))
  choose C hxC hCo hCK hCf using h
  obtain ⟨t, -, ht⟩ := (mem_compactlySupported.1 f.property).isCompact.elim_nhds_subcover
    (fun x ↦ RestrictedProduct.box (C x)) fun x _ ↦
      (RestrictedProduct.isOpen_box_of_eventually_eq (hCo x) (hCK x)).mem_nhds
        (RestrictedProduct.mem_box.2 (hxC x))
  let S := S₀ ∪ t.biUnion fun x ↦ (eventually_cofinite.1 (hCK x)).toFinset
  have hS {x} (hx : x ∈ t) {i} (hi : i ∉ S) : C x i = K i := by
    by_contra h
    exact hi (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨x, hx, by simpa using h⟩))
  have hcov {x} (hx : f.val x ≠ 0) : ∃ z ∈ t, ∀ i, x i ∈ C z i := by
    simpa using ht (subset_tsupport _ hx)
  have hconst {x z} (hx : ∀ i, x i ∈ C z i) : f.val x = f.val z :=
    hCf z (RestrictedProduct.mem_box.2 hx)
  have key {x y} (hx : f.val x ≠ 0) (hy : y ∈ integralOff K S) (hxy : ∀ i ∈ S, x i = y i) :
      f.val x = f.val y := by
    obtain ⟨z, hz, hxz⟩ := hcov hx
    refine (hconst hxz).trans (hconst fun i ↦ ?_).symm
    by_cases hi : i ∈ S
    · exact hxy i hi ▸ hxz i
    · exact hS hz hi ▸ hy i hi
  refine ⟨S, Finset.subset_union_left, fun x hx i hi ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
  · obtain ⟨z, hz, hxz⟩ := hcov hx
    exact hS hz hi ▸ hxz i
  · by_cases hx0 : f.val x = 0
    · by_contra hne
      exact hne (key (fun h ↦ hne (hx0.trans h.symm)) hx fun i hi ↦ (hxy i hi).symm).symm
    · exact key hx0 hy hxy

variable [∀ i, T2Space (X i)] (hKo : ∀ i, IsOpen (K i)) (hKc : ∀ i, IsCompact (K i))

include hKo hKc in
private theorem isClopen_integralOff (S : Finset ι) : IsClopen (integralOff K S) := by
  classical
  have h : integralOff K S = RestrictedProduct.box fun i ↦ if i ∈ S then univ else K i := by
    ext x
    rw [RestrictedProduct.mem_box]
    refine forall_congr' fun i ↦ ?_
    by_cases hi : i ∈ S <;> simp [hi]
  rw [h]
  refine ⟨RestrictedProduct.isClosed_box fun i ↦ ?_, RestrictedProduct.isOpen_box (fun i ↦ ?_)
    (.of_forall fun i ↦ ?_)⟩ <;> split_ifs
  exacts [isClosed_univ, (hKc i).isClosed, isOpen_univ, hKo i, subset_univ _, subset_rfl]

/-- The function `x ↦ g (x i)_{i ∈ S} · ∏_{i ∉ S} 1_{K i} (x i)` on the restricted product, for a
test function `g` on the finite product over `S`. -/
private noncomputable def ofStage (S : Finset ι) :
    compactlySupported R (∀ i : S, X i) R →ₗ[R] compactlySupported R (Πʳ i, [X i, K i]) R where
  toFun g := ⟨((g : LocallyConstant (∀ i : S, X i) R).comap (restrictStage K S)).indicator
      (isClopen_integralOff hKo hKc S), by
    classical
    have hc := (mem_compactlySupported.1 g.property).isCompact
    refine mem_compactlySupported.2
      ((LocallyConstant.isLocallyConstant _).hasCompactSupport_of_support_subset
        (RestrictedProduct.isCompact_box (𝓕 := cofinite)
          (C := fun i ↦ if hi : i ∈ S then (fun x : ∀ i : S, X i ↦ x ⟨i, hi⟩) '' tsupport g.val
            else K i) (fun i ↦ ?_) ?_) fun x hx ↦ RestrictedProduct.mem_box.2 fun i ↦ ?_)
    · split_ifs with hi
      exacts [hc.image (continuous_apply _), hKc i]
    · exact S.eventually_cofinite_notMem.mono fun i hi ↦ by simp [hi]
    · have hx' := Set.indicator_apply_ne_zero.1 hx
      split_ifs with hi
      · exact ⟨_, subset_tsupport _ hx'.2, rfl⟩
      · exact hx'.1 i hi⟩
  map_add' g g' := compactlySupported.ext fun x ↦ by
    by_cases hx : x ∈ integralOff K S <;> simp [hx]
  map_smul' c g := compactlySupported.ext fun x ↦ by
    by_cases hx : x ∈ integralOff K S <;> simp [hx]

private theorem ofStage_apply (S : Finset ι) (g : compactlySupported R (∀ i : S, X i) R)
    (x : Πʳ i, [X i, K i]) :
    (ofStage R hKo hKc S g : LocallyConstant (Πʳ i, [X i, K i]) R) x =
      (integralOff K S).indicator ((g : LocallyConstant (∀ i : S, X i) R) ∘ restrictStage K S) x :=
  rfl

variable {R hKo hKc} in
/-- For test functions `f i` on the factors, almost all of which are the indicators `1_{K i}`, and
a point `x` of the restricted product, almost all of the values `f i (x i)` are `1`. -/
theorem hasFiniteMulSupport_apply {f : ∀ i, compactlySupported R (X i) R}
    (hf : {i | f i ≠ unitIndicator R (hKo i) (hKc i)}.Finite) (x : Πʳ i, [X i, K i]) :
    HasFiniteMulSupport fun i ↦ (f i : LocallyConstant (X i) R) (x i) := by
  refine (hf.union (eventually_cofinite.1 x.eventually)).subset fun i hi ↦ ?_
  by_contra h
  simp only [mem_union, mem_ofPred_eq, not_or, not_not] at h
  exact hi (by simp [h.1, h.2])

private theorem ofStage_piTensorHom_tprod (S : Finset ι) (f : ∀ i, compactlySupported R (X i) R)
    (hf : ∀ i ∉ S, f i = unitIndicator R (hKo i) (hKc i)) (x : Πʳ i, [X i, K i]) :
    (ofStage R hKo hKc S (piTensorHom R _ (⨂ₜ[R] i : S, f i)) :
      LocallyConstant (Πʳ i, [X i, K i]) R) x =
      ∏ᶠ i, (f i : LocallyConstant (X i) R) (x i) := by
  rw [ofStage_apply]
  by_cases hx : x ∈ integralOff K S
  · rw [Set.indicator_of_mem hx, comp_apply, piTensorHom_tprod_apply]
    refine (Finset.prod_coe_sort S fun i ↦ (f i : LocallyConstant (X i) R) (x i)).trans
      (finprod_eq_prod_of_mulSupport_subset _ fun i hi ↦ ?_).symm
    by_contra hiS
    exact hi (by simp [hf i hiS, hx i hiS])
  · rw [Set.indicator_of_notMem hx]
    obtain ⟨i, hiS, hi⟩ : ∃ i ∉ S, x i ∉ K i := by simpa [integralOff] using hx
    refine (finprod_eq_zero _ i (by simp [hf i hiS, hi]) (hasFiniteMulSupport_apply
      (hKo := hKo) (hKc := hKc) (S.finite_toSet.subset fun i hi ↦ ?_) x)).symm
    by_contra h
    exact hi (hf i h)

variable [DecidableEq ι]

/-- The map from the restricted tensor product of the spaces `C_c^∞(X i, R)` with respect to the
indicators `1_{K i}` to `C_c^∞(Πʳ i, [X i, K i], R)`, sending a restricted pure tensor `⨂ₜ i, f i`
to `x ↦ ∏ᶠ i, f i (x i)`. It is an equivalence, `restrictedTensorEquiv`. -/
noncomputable def restrictedTensorHom :
    RestrictedTensor R (fun i ↦ compactlySupported R (X i) R)
      (fun i ↦ unitIndicator R (hKo i) (hKc i)) →ₗ[R]
        compactlySupported R (Πʳ i, [X i, K i]) R :=
  RestrictedTensor.lift (fun S ↦ ofStage R hKo hKc S ∘ₗ piTensorHom R _) fun S T h t ↦ by
    refine LinearMap.congr_fun (f := (ofStage R hKo hKc T ∘ₗ piTensorHom R _) ∘ₗ
      RestrictedTensor.stageMap R (fun i ↦ unitIndicator R (hKo i) (hKc i)) h)
        (PiTensorProduct.ext <| MultilinearMap.ext fun f ↦ compactlySupported.ext fun x ↦ ?_) t
    set F := updateFinset (fun i ↦ unitIndicator R (hKo i) (hKc i)) S f with hF
    have hFS (i) (hi : i ∉ S) : F i = unitIndicator R (hKo i) (hKc i) :=
      updateFinset_apply_of_notMem hi
    have hfF : f = fun i : S ↦ F i := funext fun i ↦ by
      rw [hF, updateFinset_apply_of_mem i.property]
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
      RestrictedTensor.stageMap_tprod, ← hF]
    rw [hfF]
    exact (ofStage_piTensorHom_tprod R hKo hKc T F (fun i hi ↦ hFS i fun h' ↦ hi (h h')) x).trans
      (ofStage_piTensorHom_tprod R hKo hKc S F hFS x).symm

private theorem restrictedTensorHom_ofFinite (S : Finset ι)
    (t : ⨂[R] i : S, compactlySupported R (X i) R) :
    restrictedTensorHom R hKo hKc (RestrictedTensor.ofFinite R _ _ S t) =
      ofStage R hKo hKc S (piTensorHom R _ t) := by
  rw [restrictedTensorHom, RestrictedTensor.lift_ofFinite, LinearMap.comp_apply]

variable {R}

/-- The function of a restricted pure tensor `⨂ₜ i, f i` is `x ↦ ∏ᶠ i, f i (x i)`. -/
@[simp]
theorem restrictedTensorHom_tprod_apply (f : ∀ i, compactlySupported R (X i) R)
    (hf : {i | f i ≠ unitIndicator R (hKo i) (hKc i)}.Finite) (x : Πʳ i, [X i, K i]) :
    (restrictedTensorHom R hKo hKc (RestrictedTensor.tprod R _ f hf) :
      LocallyConstant (Πʳ i, [X i, K i]) R) x = ∏ᶠ i, (f i : LocallyConstant (X i) R) (x i) := by
  have hS : ∀ i ∉ hf.toFinset, f i = unitIndicator R (hKo i) (hKc i) := by simp
  rw [RestrictedTensor.tprod_eq_ofFinite f hf _ hS, restrictedTensorHom_ofFinite,
    ofStage_piTensorHom_tprod R hKo hKc _ f hS]

omit [DecidableEq ι] in
private theorem ofStage_injective {x₀ : Πʳ i, [X i, K i]} {S : Finset ι}
    (hx₀ : x₀ ∈ integralOff K S) : Injective (ofStage R hKo hKc S) := by
  classical
  refine fun g g' h ↦ compactlySupported.ext fun z ↦ ?_
  have hz := congr_arg
    (fun f : compactlySupported R (Πʳ i, [X i, K i]) R ↦ f.val (updateStage x₀ S z)) h
  simpa [ofStage_apply, updateStage_mem_integralOff hx₀ z, restrictStage_updateStage] using hz

omit [DecidableEq ι] in
private theorem exists_ofStage_eq {x₀ : Πʳ i, [X i, K i]} {S : Finset ι}
    (hx₀ : x₀ ∈ integralOff K S) {f : compactlySupported R (Πʳ i, [X i, K i]) R}
    (hf : ∀ x, f.val x ≠ 0 → x ∈ integralOff K S)
    (hf' : ∀ x ∈ integralOff K S, ∀ y ∈ integralOff K S, (∀ i ∈ S, x i = y i) →
      f.val x = f.val y) : ∃ g, ofStage R hKo hKc S g = f := by
  classical
  refine ⟨⟨f.val.comap ⟨_, continuous_updateStage hx₀⟩, mem_compactlySupported.2
    ((LocallyConstant.isLocallyConstant _).hasCompactSupport_of_support_subset
      ((mem_compactlySupported.1 f.property).isCompact.image
        (f := fun x (i : S) ↦ x i) (continuous_pi fun i ↦ RestrictedProduct.continuous_eval i.val))
      fun z hz ↦ ⟨_, subset_tsupport _ hz, funext fun i ↦
        updateStage_apply_of_mem x₀ z i.property⟩)⟩, compactlySupported.ext fun x ↦ ?_⟩
  rw [ofStage_apply]
  by_cases hx : x ∈ integralOff K S
  · rw [Set.indicator_of_mem hx]
    exact hf' _ (updateStage_mem_integralOff hx₀ _) _ hx fun i hi ↦
      updateStage_apply_of_mem x₀ _ hi
  · rw [Set.indicator_of_notMem hx]
    exact (not_not.1 (mt (hf x) hx)).symm

variable (R)

/-- If the restricted product is empty, so that it carries no nonzero test function, the restricted
tensor product vanishes. -/
private theorem subsingleton_restrictedTensor [IsEmpty (Πʳ i, [X i, K i])] :
    Subsingleton (RestrictedTensor R (fun i ↦ compactlySupported R (X i) R)
      (fun i ↦ unitIndicator R (hKo i) (hKc i))) := by
  suffices h : (LinearMap.id : RestrictedTensor R (fun i ↦ compactlySupported R (X i) R)
      (fun i ↦ unitIndicator R (hKo i) (hKc i)) →ₗ[R] _) = 0 from
    ⟨fun a b ↦ (LinearMap.congr_fun h a).trans (LinearMap.congr_fun h b).symm⟩
  refine RestrictedTensor.hom_ext_tprod fun f hf ↦ ?_
  -- If no `f i` vanishes, points where they do not vanish form a point of the restricted product.
  obtain ⟨i, hi⟩ : ∃ i, f i = 0 := by
    by_contra! h
    have hx (i) : ∃ x, (f i : LocallyConstant (X i) R) x ≠ 0 := by
      by_contra! hi
      exact h i (compactlySupported.ext hi)
    choose x hx using hx
    exact IsEmpty.false (α := Πʳ i, [X i, K i]) ⟨x, eventually_cofinite.2 (hf.subset
      fun i hi hfi ↦ hx i (by simp [hfi, show x i ∉ K i from hi]))⟩
  exact RestrictedTensor.tprod_coord_zero f hf i hi

/-- **Test functions on a restricted product are a restricted tensor product**: the map
`restrictedTensorHom` is bijective. -/
theorem restrictedTensorHom_bijective : Bijective (restrictedTensorHom R hKo hKc) := by
  cases isEmpty_or_nonempty (Πʳ i, [X i, K i]) with
  | inl h =>
    have := subsingleton_restrictedTensor R hKo hKc
    exact ⟨injective_of_subsingleton _, fun f ↦ ⟨0, compactlySupported.ext fun x ↦ h.elim x⟩⟩
  | inr h =>
    obtain ⟨x₀⟩ := h
    let S₀ := (eventually_cofinite.1 x₀.eventually).toFinset
    have hx₀ {S} (hS : S₀ ⊆ S) : x₀ ∈ integralOff K S := fun i hi ↦ by
      by_contra h
      exact hi (hS (by simpa [S₀] using h))
    refine ⟨fun a b hab ↦ ?_, fun f ↦ ?_⟩
    · obtain ⟨S, a, rfl⟩ := RestrictedTensor.exists_ofFinite a
      obtain ⟨T, b, rfl⟩ := RestrictedTensor.exists_ofFinite b
      have hS : S ⊆ S₀ ∪ (S ∪ T) := Finset.subset_union_left.trans Finset.subset_union_right
      have hT : T ⊆ S₀ ∪ (S ∪ T) := Finset.subset_union_right.trans Finset.subset_union_right
      rw [← RestrictedTensor.ofFinite_stageMap hS, ← RestrictedTensor.ofFinite_stageMap hT] at hab ⊢
      rw [restrictedTensorHom_ofFinite, restrictedTensorHom_ofFinite] at hab
      rw [(piTensorHom_bijective R _).1
        (ofStage_injective hKo hKc (hx₀ Finset.subset_union_left) hab)]
    · obtain ⟨S, hS, hf, hf'⟩ := exists_finset_dependsOn hKo f S₀
      obtain ⟨g, rfl⟩ := exists_ofStage_eq hKo hKc (hx₀ hS) hf hf'
      obtain ⟨t, rfl⟩ := (piTensorHom_bijective R _).2 g
      exact ⟨_, restrictedTensorHom_ofFinite R hKo hKc S t⟩

/-- **Test functions on a restricted product.** For compact open subsets `K i` of Hausdorff spaces
`X i`, the functions `x ↦ ∏ᶠ i, f i (x i)`, with `f i = 1_{K i}` for almost all `i`, identify the
restricted tensor product of the `C_c^∞(X i, R)` with `C_c^∞(Πʳ i, [X i, K i], R)`. -/
noncomputable def restrictedTensorEquiv :
    RestrictedTensor R (fun i ↦ compactlySupported R (X i) R)
      (fun i ↦ unitIndicator R (hKo i) (hKc i)) ≃ₗ[R]
        compactlySupported R (Πʳ i, [X i, K i]) R :=
  .ofBijective _ (restrictedTensorHom_bijective R hKo hKc)

variable {R} in
@[simp]
theorem restrictedTensorEquiv_apply (t : RestrictedTensor R (fun i ↦ compactlySupported R (X i) R)
    (fun i ↦ unitIndicator R (hKo i) (hKc i))) :
    restrictedTensorEquiv R hKo hKc t = restrictedTensorHom R hKo hKc t :=
  (rfl)

end Stage

end LocallyConstant.compactlySupported
