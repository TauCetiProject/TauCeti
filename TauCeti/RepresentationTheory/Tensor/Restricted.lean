/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.PiTensorProduct.Restricted.ChangeReference
public import TauCeti.RepresentationTheory.Smooth.Basic
public import TauCeti.Topology.Algebra.RestrictedProduct.Basic

/-!
# The representation of a restricted product on a restricted tensor product

Let `G i` be groups with subgroups `K i`, and let `ρ i` be representations of `G i` on modules `W i`
with vectors `w i` such that, for almost all `i`, the vector `w i` is fixed by `K i`. An element `x`
of the restricted product `Πʳ i, [G i, K i]` satisfies `x i ∈ K i` for almost all `i`, so `x i`
fixes `w i` for almost all `i`, and

`x • ⨂ₜ f = ⨂ₜ (ρ i (x i) (f i))`

defines a representation of `Πʳ i, [G i, K i]` on the restricted tensor product
`TauCeti.RestrictedTensor R W w` (`Representation.restrictedTensor`). This is how a representation
of the group of finite adelic points is built from representations of the local groups. If the `G i`
are topological groups, the `K i` are open and the `ρ i` are smooth, then the representation is
smooth (`Representation.isSmooth_restrictedTensor`).

## Main definitions

* `Representation.restrictedTensor`: the representation.

## Main results

* `Representation.restrictedTensor_tprod`, `Representation.restrictedTensor_ofFinite`: the action on
  pure tensors and on finite stages.
* `Representation.restrictedTensor_mulSingle_ofFinite`: the action of one factor on a finite stage.
* `Representation.Equiv.restrictedTensor`: equivalences of the factors matching almost all
  references induce an equivalence of restricted tensor products, computed on pure tensors and on
  finite stages by `Representation.Equiv.restrictedTensor_tprod` and
  `Representation.Equiv.restrictedTensor_ofFinite`.
* `Representation.isSmooth_restrictedTensor`: smoothness, which is an instance
  (`Representation.isSmooth_restrictedTensor_openSubgroup`) when the subgroups are given as
  `OpenSubgroup`s.

## References

* D. Flath, *Decomposition of representations into tensor products*, in *Automorphic forms,
  representations and L-functions*, Proc. Sympos. Pure Math. **33**, Part 1 (1979), §2.
-/

public section

noncomputable section

open Filter TauCeti TauCeti.RestrictedTensor
open scoped RestrictedProduct TensorProduct

namespace Representation

variable {ι : Type*} [DecidableEq ι] {R : Type*} [CommSemiring R]
  {G : ι → Type*} [∀ i, Group (G i)] {K : ∀ i, Subgroup (G i)}
  {W : ι → Type*} [∀ i, AddCommMonoid (W i)] [∀ i, Module R (W i)]
  (ρ : ∀ i, Representation R (G i) (W i)) (w : ∀ i, W i)

omit [DecidableEq ι] in
variable {ρ w} in
/-- An element of the restricted product fixes almost all references. -/
theorem finite_setOf_apply_ref_ne (hw : ∀ᶠ i in cofinite, ∀ g ∈ K i, ρ i g (w i) = w i)
    (x : Πʳ i, [G i, K i]) : {i | ρ i (x i) (w i) ≠ w i}.Finite :=
  eventually_cofinite.1 <| (x.eventually.and hw).mono fun _ hi ↦ hi.2 _ hi.1

/-- **The representation of a restricted product of groups on a restricted tensor product**: if
almost all references `w i` are fixed by `K i`, then `Πʳ i, [G i, K i]` acts on
`RestrictedTensor R W w` factorwise, by `x • ⨂ₜ f = ⨂ₜ (ρ i (x i) (f i))`. -/
def restrictedTensor (hw : ∀ᶠ i in cofinite, ∀ g ∈ K i, ρ i g (w i) = w i) :
    Representation R (Πʳ i, [G i, K i]) (RestrictedTensor R W w) where
  toFun x := mapAlmost (fun i ↦ ρ i (x i)) (finite_setOf_apply_ref_ne hw x)
  map_one' := hom_ext_tprod fun f hf ↦ by simp
  map_mul' x y := hom_ext_tprod fun f hf ↦ by simp

variable {ρ w} (hw : ∀ᶠ i in cofinite, ∀ g ∈ K i, ρ i g (w i) = w i)

/-- An element of the restricted product acts on pure tensors factorwise. -/
@[simp]
theorem restrictedTensor_tprod (x : Πʳ i, [G i, K i]) (f : ∀ i, W i)
    (hf : {i | f i ≠ w i}.Finite) :
    restrictedTensor ρ w hw x (RestrictedTensor.tprod R w f hf) =
      RestrictedTensor.tprod R w (fun i ↦ ρ i (x i) (f i))
        (finite_setOf_map_ne (fun i ↦ ρ i (x i)) (finite_setOf_apply_ref_ne hw x) hf) :=
  mapAlmost_tprod ..

/-- If `x` fixes the references outside `S`, then it preserves the stage `S` and acts on it
factorwise. -/
theorem restrictedTensor_ofFinite (x : Πʳ i, [G i, K i]) {S : Finset ι}
    (hS : ∀ i ∉ S, ρ i (x i) (w i) = w i) (y : ⨂[R] i : S, W i) :
    restrictedTensor ρ w hw x (ofFinite R W w S y) =
      ofFinite R W w S (PiTensorProduct.map (fun i : S ↦ ρ i (x i)) y) :=
  mapAlmost_ofFinite _ _ hS y

/-- An element of one factor `G j` acts on a stage containing `j` in the slot `j`. -/
theorem restrictedTensor_mulSingle_ofFinite {S : Finset ι} (j : S) (g : G j)
    (y : ⨂[R] i : S, W i) :
    restrictedTensor ρ w hw (RestrictedProduct.mulSingle K (j : ι) g) (ofFinite R W w S y) =
      ofFinite R W w S
        (PiTensorProduct.map (Function.update (fun _ ↦ LinearMap.id) j (ρ j g)) y) := by
  rw [restrictedTensor_ofFinite hw _ fun i hi ↦ ?_]
  · congr 3
    funext i
    obtain rfl | hij := eq_or_ne i j
    · simp
    · rw [RestrictedProduct.mulSingle_eq_of_ne _ _ (Subtype.coe_injective.ne hij), map_one,
        Function.update_of_ne hij, Module.End.one_eq_id]
  · rw [RestrictedProduct.mulSingle_eq_of_ne _ _ fun h ↦ hi (by rw [h]; exact j.property), map_one,
      one_apply_eq_self]

/-- A pure tensor is fixed by the elements that fix all its factors. -/
theorem restrictedTensor_tprod_eq_self {x : Πʳ i, [G i, K i]} {f : ∀ i, W i}
    (hf : {i | f i ≠ w i}.Finite) (hx : ∀ i, ρ i (x i) (f i) = f i) :
    restrictedTensor ρ w hw x (RestrictedTensor.tprod R w f hf) =
      RestrictedTensor.tprod R w f hf := by
  simp only [restrictedTensor_tprod, hx]

section Equiv

variable {W' : ι → Type*} [∀ i, AddCommMonoid (W' i)] [∀ i, Module R (W' i)]
  {σ : ∀ i, Representation R (G i) (W' i)} {w' : ∀ i, W' i}

/-- **Equivalences of the factors induce an equivalence of restricted tensor products**, if they
match the references at almost all places. -/
def Equiv.restrictedTensor (hw' : ∀ᶠ i in cofinite, ∀ g ∈ K i, σ i g (w' i) = w' i)
    (e : ∀ i, (ρ i).Equiv (σ i)) (he : {i | e i (w i) ≠ w' i}.Finite) :
    (Representation.restrictedTensor ρ w hw).Equiv (Representation.restrictedTensor σ w' hw') :=
  .mk ((RestrictedTensor.congr (fun i ↦ (e i).toLinearEquiv) fun _ ↦ rfl).trans
      (changeRef R (fun i ↦ e i (w i)) w' he)) fun x ↦ hom_ext_tprod fun f hf ↦ by
    have h (i : ι) (v : W i) : e i (ρ i (x i) v) = σ i (x i) (e i v) :=
      (e i).toIntertwiningMap.isIntertwining _ _ (x i) v
    simp [h]

/-- The induced equivalence is computed factorwise on pure tensors. -/
@[simp]
theorem Equiv.restrictedTensor_tprod (hw' : ∀ᶠ i in cofinite, ∀ g ∈ K i, σ i g (w' i) = w' i)
    (e : ∀ i, (ρ i).Equiv (σ i)) (he : {i | e i (w i) ≠ w' i}.Finite) (f : ∀ i, W i)
    (hf : {i | f i ≠ w i}.Finite) :
    Equiv.restrictedTensor hw hw' e he (RestrictedTensor.tprod R w f hf) =
      RestrictedTensor.tprod R w' (fun i ↦ e i (f i))
        (finite_setOf_map_ne (fun i ↦ (e i).toLinearMap) he hf) := by
  simp [Equiv.restrictedTensor]

/-- On a stage containing the places where the references do not match, the induced equivalence is
the tensor map of the factors. -/
theorem Equiv.restrictedTensor_ofFinite
    (hw' : ∀ᶠ i in cofinite, ∀ g ∈ K i, σ i g (w' i) = w' i) (e : ∀ i, (ρ i).Equiv (σ i))
    (he : {i | e i (w i) ≠ w' i}.Finite) {S : Finset ι} (hS : ∀ i ∉ S, e i (w i) = w' i)
    (y : ⨂[R] i : S, W i) :
    Equiv.restrictedTensor hw hw' e he (ofFinite R W w S y) =
      ofFinite R W' w' S (PiTensorProduct.map (fun i : S ↦ (e i).toLinearMap) y) := by
  simp [Equiv.restrictedTensor, changeRef_ofFinite _ hS]

end Equiv

section Smooth

variable [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]

/-- **A restricted tensor product of smooth representations is smooth**, when the subgroups `K i`
are open. -/
theorem isSmooth_restrictedTensor (hK : ∀ i, IsOpen (K i : Set (G i))) [∀ i, IsSmooth (ρ i)] :
    IsSmooth (restrictedTensor ρ w hw) := by
  have _ : Fact (∀ i, IsOpen (K i : Set (G i))) := ⟨hK⟩
  rw [isSmooth_iff_forall_mem_smoothVectors]
  intro z
  obtain ⟨S, y, rfl⟩ := exists_ofFinite z
  induction y using PiTensorProduct.induction_on with
  | smul_tprod r f =>
    rw [map_smul, ofFinite_tprod]
    refine (smoothVectors _).toSubmodule.smul_mem r (mem_smoothVectors_iff.2 ?_)
    -- The product of the stabilizers of the factors is open and fixes the pure tensor.
    let u := Function.updateFinset w S f
    refine Subgroup.isOpen_mono (H₁ := integralSubgroupOf K fun i ↦ (ρ i).stabilizer (u i))
      (fun x hx ↦ ?_) (isOpen_integralSubgroupOf_of_eventually_le _ _
        (fun i ↦ IsSmooth.isOpen_stabilizer (u i)) ?_)
    · rw [mem_integralSubgroupOf] at hx
      exact restrictedTensor_tprod_eq_self hw _ hx
    · filter_upwards [hw, S.finite_toSet.compl_mem_cofinite] with i hi hiS g hg
      have : u i = w i := Function.updateFinset_apply_of_notMem hiS
      rw [this]
      exact hi g hg
  | add y y' hy hy' =>
    rw [map_add]
    exact (smoothVectors _).toSubmodule.add_mem hy hy'

/-- The restricted tensor product of smooth representations is smooth for the restricted product
with respect to open subgroups `U i`. -/
instance isSmooth_restrictedTensor_openSubgroup {U : ∀ i, OpenSubgroup (G i)}
    (hw : ∀ᶠ i in cofinite, ∀ g ∈ U i, ρ i g (w i) = w i) [∀ i, IsSmooth (ρ i)] :
    IsSmooth (restrictedTensor ρ w hw) :=
  isSmooth_restrictedTensor hw fun i ↦ (U i).isOpen

end Smooth

end Representation
