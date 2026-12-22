/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.PiTensorProduct.Restricted.Rescale
public import TauCeti.RepresentationTheory.Tensor.Restricted

/-!
# Changes of local representations in a restricted tensor product

A family of intertwiners gives a map of restricted tensor products if it
respects the reference vectors outside a finite set. In particular we can
change the models of the local representations. We also exhibit the
equivalence for a specified rescaling of the reference vectors, possibly
at infinitely many places.

This is the change of choices in AutomorphicFormsOnReductiveGroups §§3.4–3.5.
-/

public section

noncomputable section

open Filter TauCeti TauCeti.RestrictedTensor
open scoped RestrictedProduct

namespace Representation

variable {ι : Type*} [DecidableEq ι] {R : Type*} [CommSemiring R]
  {G : ι → Type*} [∀ i, Group (G i)] {K : ∀ i, Subgroup (G i)}
  {W : ι → Type*} [∀ i, AddCommMonoid (W i)] [∀ i, Module R (W i)]
  {W' : ι → Type*} [∀ i, AddCommMonoid (W' i)] [∀ i, Module R (W' i)]
  {ρ : ∀ i, Representation R (G i) (W i)} {σ : ∀ i, Representation R (G i) (W' i)}
  {w v : ∀ i, W i} {w' : ∀ i, W' i}
  (hw : ∀ᶠ i in cofinite, ∀ g ∈ K i, ρ i g (w i) = w i)
  (hw' : ∀ᶠ i in cofinite, ∀ g ∈ K i, σ i g (w' i) = w' i)

/-- A family of local intertwiners preserving almost all references acts factor by factor. -/
def IntertwiningMap.restrictedTensor (f : ∀ i, (ρ i).IntertwiningMap (σ i))
    (hf : ∀ᶠ i in cofinite, f i (w i) = w' i) :
    (restrictedTensor ρ w hw).IntertwiningMap (restrictedTensor σ w' hw') where
  toLinearMap := mapAlmost (fun i ↦ (f i).toLinearMap) (eventually_cofinite.mp hf)
  isIntertwining' g := by
    apply hom_ext_tprod
    intro u hu
    rw [LinearMap.comp_apply, LinearMap.comp_apply, restrictedTensor_tprod, mapAlmost_tprod,
      mapAlmost_tprod, restrictedTensor_tprod]
    congr 1
    exact funext fun i ↦ LinearMap.congr_fun ((f i).isIntertwining' (g i)) (u i)

@[simp]
theorem IntertwiningMap.restrictedTensor_tprod (f : ∀ i, (ρ i).IntertwiningMap (σ i))
    (hf : ∀ᶠ i in cofinite, f i (w i) = w' i) (u : ∀ i, W i) (hu : {i | u i ≠ w i}.Finite) :
    IntertwiningMap.restrictedTensor hw hw' f hf (RestrictedTensor.tprod R w u hu) =
      RestrictedTensor.tprod R w' (fun i ↦ f i (u i))
        (finite_setOf_map_ne (fun i ↦ (f i).toLinearMap) (eventually_cofinite.mp hf) hu) :=
  mapAlmost_tprod (fun i ↦ (f i).toLinearMap) (eventually_cofinite.mp hf) u hu

/-- A change of local models compatible with the reference vectors away from finitely
many places is an equivalence of representations of the restricted product. -/
def Equiv.restrictedTensor (e : ∀ i, (ρ i).Equiv (σ i))
    (he : ∀ᶠ i in cofinite, e i (w i) = w' i) :
    (restrictedTensor ρ w hw).Equiv (restrictedTensor σ w' hw') :=
  let a := RestrictedTensor.congr (w := w) (w' := fun i ↦ e i (w i))
    (fun i ↦ (e i).toLinearEquiv) fun _ ↦ rfl
  let b := changeRef R (fun i ↦ e i (w i)) w' (eventually_cofinite.mp he)
  Equiv.mk (a.trans b) fun g ↦ by
    apply hom_ext_tprod
    intro u hu
    simp only [a, b, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
      restrictedTensor_tprod, congr_tprod, changeRef_tprod]
    congr 1
    exact funext fun i ↦ LinearMap.congr_fun ((e i).isIntertwining' (g i)) (u i)

@[simp]
theorem Equiv.restrictedTensor_tprod (e : ∀ i, (ρ i).Equiv (σ i))
    (he : ∀ᶠ i in cofinite, e i (w i) = w' i) (u : ∀ i, W i) (hu : {i | u i ≠ w i}.Finite) :
    Equiv.restrictedTensor hw hw' e he (RestrictedTensor.tprod R w u hu) =
      RestrictedTensor.tprod R w' (fun i ↦ e i (u i))
        (finite_setOf_map_ne (fun i ↦ (e i).toLinearMap) (eventually_cofinite.mp he) hu) := by
  change changeRef R _ _ (eventually_cofinite.mp he)
    (RestrictedTensor.congr (w := w) (w' := fun i ↦ e i (w i))
      (fun i ↦ (e i).toLinearEquiv) (fun _ ↦ rfl) (RestrictedTensor.tprod R w u hu)) = _
  rw [congr_tprod, changeRef_tprod]
  rfl

variable (hv : ∀ᶠ i in cofinite, ∀ g ∈ K i, ρ i g (v i) = v i)

/-- Rescaling every reference vector by a specified unit gives an equivalence. -/
def restrictedTensorRescale (c : ι → Rˣ) (hc : ∀ i, v i = (c i : R) • w i) :
    (restrictedTensor ρ w hw).Equiv (restrictedTensor ρ v hv) :=
  Equiv.mk (rescale w v c hc) fun g ↦ by
    apply hom_ext_tprod
    intro u hu
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, restrictedTensor_tprod,
      rescale_tprod]
    congr 1
    exact funext fun i ↦ (map_smul (ρ i (g i)) (c i : R) (u i)).symm

@[simp]
theorem restrictedTensorRescale_toLinearEquiv (c : ι → Rˣ) (hc : ∀ i, v i = (c i : R) • w i) :
    (restrictedTensorRescale hw hv c hc).toLinearEquiv = rescale w v c hc :=
  (rfl)

@[simp]
theorem restrictedTensorRescale_tprod (c : ι → Rˣ) (hc : ∀ i, v i = (c i : R) • w i)
    (u : ∀ i, W i) (hu : {i | u i ≠ w i}.Finite) :
    restrictedTensorRescale hw hv c hc (RestrictedTensor.tprod R w u hu) =
      RestrictedTensor.tprod R v (fun i ↦ (c i : R) • u i)
        (hu.subset fun i hi h ↦ hi (by rw [h, hc])) :=
  rescale_tprod c hc u hu

/-- A family of local equivalences identifying the reference lines at almost
all places induces an equivalence once the scalars on those lines are specified.
There is no constraint at the exceptional places. -/
def Equiv.restrictedTensorOfRescale (e : ∀ i, (ρ i).Equiv (σ i)) (c : ι → Rˣ)
    (he : ∀ᶠ i in cofinite, (c i : R) • e i (w i) = w' i) :
    (Representation.restrictedTensor ρ w hw).Equiv
      (Representation.restrictedTensor σ w' hw') := by
  let v : ∀ i, W i := fun i ↦ (c i : R) • w i
  have hv : ∀ᶠ i in cofinite, ∀ g ∈ K i, ρ i g (v i) = v i :=
    hw.mono fun i hi g hg ↦ by simp only [v, map_smul, hi g hg]
  have h : ∀ᶠ i in cofinite, e i (v i) = w' i :=
    he.mono fun i hi ↦ (map_smul (e i) (c i : R) (w i)).trans hi
  exact (restrictedTensorRescale hw hv c fun _ ↦ rfl).trans
    (Equiv.restrictedTensor hv hw' e h)

end Representation
