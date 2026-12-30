/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.PiTensorProduct.Restricted
public import TauCeti.Topology.LocallyConstant.CompactSupport.Kunneth
public import TauCeti.Topology.Algebra.Group.CompactOpens
public import TauCeti.Topology.Algebra.RestrictedProduct.Basic
import TauCeti.Topology.Algebra.RestrictedProduct.Finprod
import TauCeti.Topology.Algebra.RestrictedProduct.UpdateFinset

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

The compact open sets enter as `C i : CompactOpens (X i)` with underlying sets `K i`, the reference
sets of the restricted product. For compact open subgroups `U i`, the restricted product is formed
with respect to the `U i`, and `C i` is `(U i).toCompactOpens`.

## Main definitions

* `LocallyConstant.compactlySupported.restrictedTensorHom`: the map from the restricted tensor
  product of the `C_c^∞(X i, R)` to `C_c^∞(Πʳ i, [X i, K i], R)`.
* `LocallyConstant.compactlySupported.restrictedTensorEquiv`: the resulting equivalence.

## Main results

* `LocallyConstant.compactlySupported.restrictedTensorHom_bijective`: the map is bijective.
* `LocallyConstant.compactlySupported.restrictedTensorHom_tprod_compactOpenIndicator_of_coe_eq_box`:
  the reference pure tensor `⨂ₜ i, 1_{K i}` is sent to the indicator of `∏ i, K i`.
* `LocallyConstant.compactlySupported.restrictedTensorHom_tprod_compactOpenIndicator`: the case of
  compact open subgroups `U i`.

## References

* D. Flath, *Decomposition of representations into tensor products*, in *Automorphic forms,
  representations and L-functions*, Proc. Sympos. Pure Math. **33**, Part 1 (1979), §2.
-/

public section

open Filter Function Set TauCeti TopologicalSpace
open scoped RestrictedProduct TensorProduct

namespace LocallyConstant.compactlySupported

variable (R : Type*) [CommSemiring R]

variable {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)] {K : ∀ i, Set (X i)}

section Stage

variable {R} in
/-- A test function on the restricted product only depends on the coordinates in some finite set
`S`, on the points lying in `K i` for `i ∉ S`, and vanishes at the other points. -/
private theorem exists_finset_dependsOn (hKo : ∀ i, IsOpen (K i))
    (f : compactlySupported R (Πʳ i, [X i, K i]) R) (S₀ : Finset ι) :
    ∃ S, S₀ ⊆ S ∧ (∀ x, f.val x ≠ 0 → ∀ i ∉ S, x i ∈ K i) ∧
      ∀ x y, (∀ i ∉ S, x i ∈ K i) → (∀ i ∉ S, y i ∈ K i) → (∀ i ∈ S, x i = y i) →
        f.val x = f.val y := by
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
  have key {x y} (hx : f.val x ≠ 0) (hy : ∀ i ∉ S, y i ∈ K i) (hxy : ∀ i ∈ S, x i = y i) :
      f.val x = f.val y := by
    obtain ⟨z, hz, hxz⟩ := hcov hx
    refine (hconst hxz).trans (hconst fun i ↦ ?_).symm
    by_cases hi : i ∈ S
    · exact hxy i hi ▸ hxz i
    · exact hS hz hi ▸ hy i hi
  refine ⟨S, Finset.subset_union_left, fun x hx i hi ↦ ?_, fun x y hx hy hxy ↦ ?_⟩
  · obtain ⟨z, hz, hxz⟩ := hcov hx
    exact hS hz hi ▸ hxz i
  · by_cases hx0 : f.val x = 0
    · by_contra hne
      exact hne (key (fun h ↦ hne (hx0.trans h.symm)) hx fun i hi ↦ (hxy i hi).symm).symm
    · exact key hx0 hy hxy

variable [∀ i, T2Space (X i)] {C : ∀ i, CompactOpens (X i)} (hC : ∀ i, (C i : Set (X i)) = K i)

include hC in
private theorem isClopen_forall_notMem_mem (S : Finset ι) :
    IsClopen {x : Πʳ i, [X i, K i] | ∀ i ∉ S, x i ∈ K i} :=
  RestrictedProduct.isClopen_forall_imp_mem fun i _ ↦ by
    rw [← hC i]
    exact ⟨(C i).isCompact.isClosed, (C i).isOpen⟩

/-- The function `x ↦ g (x i)_{i ∈ S} · ∏_{i ∉ S} 1_{K i} (x i)` on the restricted product, for a
test function `g` on the finite product over `S`. -/
private noncomputable def ofStage (S : Finset ι) :
    compactlySupported R (∀ i : S, X i) R →ₗ[R] compactlySupported R (Πʳ i, [X i, K i]) R where
  toFun g := ⟨((g : LocallyConstant (∀ i : S, X i) R).comap
      ⟨fun x : Πʳ i, [X i, K i] ↦ S.restrict x,
        continuous_pi fun i ↦ RestrictedProduct.continuous_eval i.val⟩).indicator
      (isClopen_forall_notMem_mem hC S), by
    classical
    have hc := (mem_compactlySupported.1 g.property).isCompact
    refine mem_compactlySupported.2
      ((LocallyConstant.isLocallyConstant _).hasCompactSupport_of_support_subset
        (RestrictedProduct.isCompact_box (𝓕 := cofinite)
          (C := fun i ↦ if hi : i ∈ S then (fun x : ∀ i : S, X i ↦ x ⟨i, hi⟩) '' tsupport g.val
            else K i) (fun i ↦ ?_) ?_) fun x hx ↦ RestrictedProduct.mem_box.2 fun i ↦ ?_)
    · split_ifs with hi
      exacts [hc.image (continuous_apply _), hC i ▸ (C i).isCompact]
    · exact S.eventually_cofinite_notMem.mono fun i hi ↦ by simp [hi]
    · have hx' := Set.indicator_apply_ne_zero.1 hx
      split_ifs with hi
      · exact ⟨_, subset_tsupport _ hx'.2, rfl⟩
      · exact hx'.1 i hi⟩
  map_add' g g' := compactlySupported.ext fun x ↦ by
    simp [Set.indicator, ite_add_ite]
  map_smul' c g := compactlySupported.ext fun x ↦ by
    simp [Set.indicator]

private theorem ofStage_apply_of_forall_mem {S : Finset ι}
    (g : compactlySupported R (∀ i : S, X i) R) {x : Πʳ i, [X i, K i]} (hx : ∀ i ∉ S, x i ∈ K i) :
    (ofStage R hC S g : LocallyConstant (Πʳ i, [X i, K i]) R) x =
      (g : LocallyConstant (∀ i : S, X i) R) (S.restrict x) :=
  LocallyConstant.indicator_of_mem _ (isClopen_forall_notMem_mem hC S) hx

private theorem ofStage_apply_of_not_forall_mem {S : Finset ι}
    (g : compactlySupported R (∀ i : S, X i) R) {x : Πʳ i, [X i, K i]}
    (hx : ¬∀ i ∉ S, x i ∈ K i) :
    (ofStage R hC S g : LocallyConstant (Πʳ i, [X i, K i]) R) x = 0 :=
  LocallyConstant.indicator_of_notMem _ (isClopen_forall_notMem_mem hC S) hx

private theorem ofStage_piTensorHom_tprod (S : Finset ι) (f : ∀ i, compactlySupported R (X i) R)
    (hf : ∀ i ∉ S, f i = ⟨compactOpenIndicator (C i) 1,
      compactOpenIndicator_mem_compactlySupported _ 1⟩) (x : Πʳ i, [X i, K i]) :
    (ofStage R hC S (piTensorHom R _ (⨂ₜ[R] i : S, f i)) :
      LocallyConstant (Πʳ i, [X i, K i]) R) x =
      ∏ᶠ i, (f i : LocallyConstant (X i) R) (x i) := by
  have hfK (i) (hi : i ∉ S) : ⇑(f i : LocallyConstant (X i) R) = (K i).indicator 1 := by
    rw [hf i hi, coe_compactOpenIndicator, hC, Pi.one_def]
  by_cases hx : ∀ i ∉ S, x i ∈ K i
  · rw [ofStage_apply_of_forall_mem R hC _ hx, piTensorHom_tprod_apply]
    refine (Finset.prod_coe_sort S fun i ↦ (f i : LocallyConstant (X i) R) (x i)).trans
      (finprod_eq_prod_of_mulSupport_subset _ fun i hi ↦ ?_).symm
    by_contra hiS
    exact mem_mulSupport.1 hi (by simp [hfK i hiS, hx i hiS])
  · rw [ofStage_apply_of_not_forall_mem R hC _ hx]
    obtain ⟨i, hiS, hi⟩ : ∃ i ∉ S, x i ∉ K i := by simpa using hx
    exact (finprod_eq_zero _ i (by simp [hfK i hiS, hi])
      (RestrictedProduct.hasFiniteMulSupport_apply_of_eventually_eq_indicator
        (S.eventually_cofinite_notMem.mono hfK) x)).symm

variable [DecidableEq ι]

/-- The map from the restricted tensor product of the spaces `C_c^∞(X i, R)` with respect to the
indicators `1_{K i}` to `C_c^∞(Πʳ i, [X i, K i], R)`, sending a restricted pure tensor `⨂ₜ i, f i`
to `x ↦ ∏ᶠ i, f i (x i)`, where `K i` is the set underlying the compact open set `C i`. It is an
equivalence, `restrictedTensorEquiv`. -/
noncomputable def restrictedTensorHom :
    RestrictedTensor R (fun i ↦ compactlySupported R (X i) R)
      (fun i ↦ ⟨compactOpenIndicator (C i) 1,
        compactOpenIndicator_mem_compactlySupported _ 1⟩) →ₗ[R]
        compactlySupported R (Πʳ i, [X i, K i]) R :=
  RestrictedTensor.lift (fun S ↦ ofStage R hC S ∘ₗ piTensorHom R _) fun S T h t ↦ by
    let w (i) : compactlySupported R (X i) R :=
      ⟨compactOpenIndicator (C i) 1, compactOpenIndicator_mem_compactlySupported _ 1⟩
    refine LinearMap.congr_fun (f := (ofStage R hC T ∘ₗ piTensorHom R _) ∘ₗ
      RestrictedTensor.stageMap R w h)
        (PiTensorProduct.ext <| MultilinearMap.ext fun f ↦ compactlySupported.ext fun x ↦ ?_) t
    set F := updateFinset w S f with hF
    have hFS (i) (hi : i ∉ S) : F i = w i := updateFinset_apply_of_notMem hi
    have hfF : f = fun i : S ↦ F i := funext fun i ↦ by
      rw [hF, updateFinset_apply_of_mem i.property]
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
      RestrictedTensor.stageMap_tprod, ← hF]
    rw [hfF]
    exact (ofStage_piTensorHom_tprod R hC T F (fun i hi ↦ hFS i fun h' ↦ hi (h h')) x).trans
      (ofStage_piTensorHom_tprod R hC S F hFS x).symm

private theorem restrictedTensorHom_ofFinite (S : Finset ι)
    (t : ⨂[R] i : S, compactlySupported R (X i) R) :
    restrictedTensorHom R hC (RestrictedTensor.ofFinite R _ _ S t) =
      ofStage R hC S (piTensorHom R _ t) := by
  rw [restrictedTensorHom, RestrictedTensor.lift_ofFinite, LinearMap.comp_apply]

variable {R}

/-- The function of a restricted pure tensor `⨂ₜ i, f i` is `x ↦ ∏ᶠ i, f i (x i)`. -/
@[simp]
theorem restrictedTensorHom_tprod_apply (f : ∀ i, compactlySupported R (X i) R)
    (hf : {i | f i ≠ ⟨compactOpenIndicator (C i) 1,
      compactOpenIndicator_mem_compactlySupported _ 1⟩}.Finite)
    (x : Πʳ i, [X i, K i]) :
    (restrictedTensorHom R hC (RestrictedTensor.tprod R _ f hf) :
      LocallyConstant (Πʳ i, [X i, K i]) R) x = ∏ᶠ i, (f i : LocallyConstant (X i) R) (x i) := by
  have hS : ∀ i ∉ hf.toFinset, f i = ⟨compactOpenIndicator (C i) 1,
      compactOpenIndicator_mem_compactlySupported _ 1⟩ := by simp
  rw [RestrictedTensor.tprod_eq_ofFinite f hf _ hS, restrictedTensorHom_ofFinite,
    ofStage_piTensorHom_tprod R hC _ f hS]

/-- The restricted pure tensor of the indicators `1_{K i}` is the indicator of the compact open set
`∏ i, K i` of the restricted product. -/
theorem restrictedTensorHom_tprod_compactOpenIndicator_of_coe_eq_box
    {D : CompactOpens (Πʳ i, [X i, K i])}
    (hD : (D : Set (Πʳ i, [X i, K i])) = RestrictedProduct.box K) :
    restrictedTensorHom R hC (RestrictedTensor.tprod R _
        (fun i ↦ ⟨compactOpenIndicator (C i) 1,
          compactOpenIndicator_mem_compactlySupported _ 1⟩) (by simp)) =
      ⟨compactOpenIndicator D 1, compactOpenIndicator_mem_compactlySupported _ 1⟩ := by
  have hDx (x : Πʳ i, [X i, K i]) : x ∈ D ↔ ∀ i, x i ∈ C i := by
    simp only [← SetLike.mem_coe, hD, hC, RestrictedProduct.mem_box]
  ext x
  rw [restrictedTensorHom_tprod_apply]
  by_cases hx : x ∈ D
  · rw [compactOpenIndicator_of_mem hx]
    exact finprod_eq_one_of_forall_eq_one fun i ↦ compactOpenIndicator_of_mem ((hDx x).1 hx i) 1
  · rw [compactOpenIndicator_of_notMem hx]
    obtain ⟨i, hi⟩ := not_forall.1 (mt (hDx x).2 hx)
    exact finprod_eq_zero _ i (compactOpenIndicator_of_notMem hi 1)
      (RestrictedProduct.hasFiniteMulSupport_apply_of_eventually_eq_indicator
        (.of_forall fun i ↦ by rw [coe_compactOpenIndicator, hC, Pi.one_def]) x)

omit [DecidableEq ι] in
private theorem ofStage_injective {x₀ : Πʳ i, [X i, K i]} {S : Finset ι}
    (hx₀ : ∀ i ∉ S, x₀ i ∈ K i) : Injective (ofStage R hC S) := by
  classical
  refine fun g g' h ↦ compactlySupported.ext fun z ↦ ?_
  have hz : ∀ i ∉ S, RestrictedProduct.updateFinset x₀ S z i ∈ K i := fun i hi ↦ by
    simpa [hi] using hx₀ i hi
  rw [← RestrictedProduct.restrict_updateFinset x₀ S z, ← ofStage_apply_of_forall_mem R hC g hz, h,
    ofStage_apply_of_forall_mem R hC g' hz]

omit [DecidableEq ι] in
private theorem exists_ofStage_eq {x₀ : Πʳ i, [X i, K i]} {S : Finset ι}
    (hx₀ : ∀ i ∉ S, x₀ i ∈ K i) {f : compactlySupported R (Πʳ i, [X i, K i]) R}
    (hf : ∀ x, f.val x ≠ 0 → ∀ i ∉ S, x i ∈ K i)
    (hf' : ∀ x y, (∀ i ∉ S, x i ∈ K i) → (∀ i ∉ S, y i ∈ K i) → (∀ i ∈ S, x i = y i) →
      f.val x = f.val y) : ∃ g, ofStage R hC S g = f := by
  classical
  refine ⟨⟨f.val.comap ⟨_, RestrictedProduct.continuous_updateFinset x₀ S⟩, mem_compactlySupported.2
    ((LocallyConstant.isLocallyConstant _).hasCompactSupport_of_support_subset
      ((mem_compactlySupported.1 f.property).isCompact.image
        (f := fun x : Πʳ i, [X i, K i] ↦ S.restrict x)
        (continuous_pi fun i ↦ RestrictedProduct.continuous_eval i.val))
      fun z hz ↦ ⟨RestrictedProduct.updateFinset x₀ S z, subset_tsupport _ hz,
        RestrictedProduct.restrict_updateFinset x₀ S z⟩)⟩,
    compactlySupported.ext fun x ↦ ?_⟩
  by_cases hx : ∀ i ∉ S, x i ∈ K i
  · rw [ofStage_apply_of_forall_mem R hC _ hx]
    exact hf' _ _ (fun i hi ↦ by simpa [hi] using hx₀ i hi) hx fun i hi ↦
      RestrictedProduct.updateFinset_apply_of_mem x₀ _ hi
  · rw [ofStage_apply_of_not_forall_mem R hC _ hx]
    exact (not_not.1 (mt (hf x) hx)).symm

variable (R)

/-- If the restricted product is empty, so that it carries no nonzero test function, the restricted
tensor product vanishes. -/
private theorem subsingleton_restrictedTensor (hC : ∀ i, (C i : Set (X i)) = K i)
    [IsEmpty (Πʳ i, [X i, K i])] :
    Subsingleton (RestrictedTensor R (fun i ↦ compactlySupported R (X i) R) (fun i ↦
      ⟨compactOpenIndicator (C i) 1, compactOpenIndicator_mem_compactlySupported _ 1⟩)) := by
  by_contra h
  rw [not_subsingleton_iff_nontrivial] at h
  obtain ⟨f, hf, h0⟩ := RestrictedTensor.exists_forall_ne_zero R
    (w := fun i ↦ (⟨compactOpenIndicator (C i) 1, compactOpenIndicator_mem_compactlySupported _ 1⟩ :
      compactlySupported R (X i) R))
  -- Points where the `f i` do not vanish form a point of the restricted product.
  have hx (i) : ∃ x, (f i : LocallyConstant (X i) R) x ≠ 0 := by
    by_contra! hi
    exact h0 i (compactlySupported.ext hi)
  choose x hx using hx
  exact IsEmpty.false (α := Πʳ i, [X i, K i]) ⟨x, eventually_cofinite.2 (hf.subset
    fun i hi hfi ↦ hx i (by
      rw [hfi, compactOpenIndicator_of_notMem]
      rwa [← SetLike.mem_coe, hC]))⟩

/-- **Test functions on a restricted product are a restricted tensor product**: the map
`restrictedTensorHom` is bijective. -/
theorem restrictedTensorHom_bijective : Bijective (restrictedTensorHom R hC) := by
  cases isEmpty_or_nonempty (Πʳ i, [X i, K i]) with
  | inl h =>
    have := subsingleton_restrictedTensor R hC
    exact ⟨injective_of_subsingleton _, fun f ↦ ⟨0, compactlySupported.ext fun x ↦ h.elim x⟩⟩
  | inr h =>
    obtain ⟨x₀⟩ := h
    let S₀ := (eventually_cofinite.1 x₀.eventually).toFinset
    have hx₀ {S} (hS : S₀ ⊆ S) : ∀ i ∉ S, x₀ i ∈ K i := fun i hi ↦ by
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
        (ofStage_injective hC (hx₀ Finset.subset_union_left) hab)]
    · obtain ⟨S, hS, hf, hf'⟩ := exists_finset_dependsOn (fun i ↦ hC i ▸ (C i).isOpen) f S₀
      obtain ⟨g, rfl⟩ := exists_ofStage_eq hC (hx₀ hS) hf hf'
      obtain ⟨t, rfl⟩ := (piTensorHom_bijective R _).2 g
      exact ⟨_, restrictedTensorHom_ofFinite R hC S t⟩

/-- **Test functions on a restricted product.** For compact open subsets `K i` of Hausdorff spaces
`X i`, the functions `x ↦ ∏ᶠ i, f i (x i)`, with `f i = 1_{K i}` for almost all `i`, identify the
restricted tensor product of the `C_c^∞(X i, R)` with `C_c^∞(Πʳ i, [X i, K i], R)`. -/
noncomputable def restrictedTensorEquiv :
    RestrictedTensor R (fun i ↦ compactlySupported R (X i) R)
      (fun i ↦ ⟨compactOpenIndicator (C i) 1,
        compactOpenIndicator_mem_compactlySupported _ 1⟩) ≃ₗ[R]
        compactlySupported R (Πʳ i, [X i, K i]) R :=
  .ofBijective _ (restrictedTensorHom_bijective R hC)

variable {R} in
@[simp]
theorem restrictedTensorEquiv_apply (t : RestrictedTensor R (fun i ↦ compactlySupported R (X i) R)
    (fun i ↦ ⟨compactOpenIndicator (C i) 1, compactOpenIndicator_mem_compactlySupported _ 1⟩)) :
    restrictedTensorEquiv R hC t = restrictedTensorHom R hC t :=
  (rfl)

end Stage

section Group

variable {R} {ι : Type*} [DecidableEq ι] {G : ι → Type*} [∀ i, Group (G i)]
  [∀ i, TopologicalSpace (G i)] [∀ i, T2Space (G i)] {U : ∀ i, OpenSubgroup (G i)}
  (hU : ∀ i, IsCompact (U i : Set (G i)))

/-- The restricted pure tensor of the indicators `1_{U i}` is the indicator of `∏ i, U i`. -/
@[simp]
theorem restrictedTensorHom_tprod_compactOpenIndicator :
    restrictedTensorHom R (fun i ↦ (U i).coe_toCompactOpens (hU i)) (RestrictedTensor.tprod R _
        (fun i ↦ ⟨compactOpenIndicator ((U i).toCompactOpens (hU i)) 1,
          compactOpenIndicator_mem_compactlySupported _ 1⟩) (by simp)) =
      ⟨compactOpenIndicator
          ((integralOpenSubgroup U).toCompactOpens (isCompact_integralOpenSubgroup hU)) 1,
        compactOpenIndicator_mem_compactlySupported _ 1⟩ :=
  restrictedTensorHom_tprod_compactOpenIndicator_of_coe_eq_box _ <| by
    rw [OpenSubgroup.coe_toCompactOpens, coe_integralOpenSubgroup_eq_box]

end Group

end LocallyConstant.compactlySupported
