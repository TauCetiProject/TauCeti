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

## References

* D. Flath, *Decomposition of representations into tensor products* (1979),
  §2, for the restricted tensor product of representations.
-/

public section

noncomputable section

open Filter TauCeti TauCeti.RestrictedTensor
open scoped RestrictedProduct TensorProduct

namespace Representation

variable {ι : Type*} [DecidableEq ι] {R : Type*} [CommSemiring R]
  {G : ι → Type*} [∀ i, Group (G i)] {K : ∀ i, Subgroup (G i)}
  {W : ι → Type*} [∀ i, AddCommMonoid (W i)] [∀ i, Module R (W i)]
  {W' : ι → Type*} [∀ i, AddCommMonoid (W' i)] [∀ i, Module R (W' i)]
  {ρ : ∀ i, Representation R (G i) (W i)} {σ : ∀ i, Representation R (G i) (W' i)}
  {w v : ∀ i, W i} {w' : ∀ i, W' i}
  (hw : ∀ᶠ i in cofinite, ∀ g ∈ K i, ρ i g (w i) = w i)

include hw in
omit [DecidableEq ι] in
/-- Local intertwiners that carry almost every reference vector to its counterpart
also transport the eventual fixed-vector condition. -/
theorem IntertwiningMap.eventually_fixed (f : ∀ i, (ρ i).IntertwiningMap (σ i))
    (hf : ∀ᶠ i in cofinite, f i (w i) = w' i) :
    ∀ᶠ i in cofinite, ∀ g ∈ K i, σ i g (w' i) = w' i := by
  filter_upwards [hw, hf] with i hi he
  intro g hg
  rw [← he, ← (f i).isIntertwining, hi g hg]

/-- A family of local intertwiners preserving almost all references acts factor by factor. -/
def IntertwiningMap.restrictedTensor (f : ∀ i, (ρ i).IntertwiningMap (σ i))
    (hf : ∀ᶠ i in cofinite, f i (w i) = w' i) :
    (restrictedTensor ρ w hw).IntertwiningMap
      (restrictedTensor σ w' (IntertwiningMap.eventually_fixed hw f hf)) where
  toLinearMap := mapAlmost (fun i ↦ (f i).toLinearMap) (eventually_cofinite.mp hf)
  isIntertwining' g := by
    apply hom_ext_tprod
    intro u hu
    rw [LinearMap.comp_apply, LinearMap.comp_apply, restrictedTensor_tprod, mapAlmost_tprod,
      mapAlmost_tprod, restrictedTensor_tprod]
    congr 1
    exact funext fun i ↦ IntertwiningMap.isIntertwining (ρ i) (σ i) (f i) (g i) (u i)

@[simp]
theorem IntertwiningMap.restrictedTensor_tprod (f : ∀ i, (ρ i).IntertwiningMap (σ i))
    (hf : ∀ᶠ i in cofinite, f i (w i) = w' i) (u : ∀ i, W i) (hu : {i | u i ≠ w i}.Finite) :
    IntertwiningMap.restrictedTensor hw f hf (RestrictedTensor.tprod R w u hu) =
      RestrictedTensor.tprod R w' (fun i ↦ f i (u i))
        (finite_setOf_map_ne (fun i ↦ (f i).toLinearMap) (eventually_cofinite.mp hf) hu) :=
  mapAlmost_tprod (fun i ↦ (f i).toLinearMap) (eventually_cofinite.mp hf) u hu

@[simp]
theorem IntertwiningMap.restrictedTensor_toLinearMap (f : ∀ i, (ρ i).IntertwiningMap (σ i))
    (hf : ∀ᶠ i in cofinite, f i (w i) = w' i) :
    (IntertwiningMap.restrictedTensor hw f hf).toLinearMap =
      mapAlmost (fun i ↦ (f i).toLinearMap) (eventually_cofinite.mp hf) := (rfl)

/-- On a finite stage containing the exceptional indices, use the tensor product of the
local intertwiners at that stage. -/
theorem IntertwiningMap.restrictedTensor_ofFinite (f : ∀ i, (ρ i).IntertwiningMap (σ i))
    (hf : ∀ᶠ i in cofinite, f i (w i) = w' i) {S : Finset ι} (hS : ∀ i ∉ S, f i (w i) = w' i)
    (x : ⨂[R] i : S, W i) :
    IntertwiningMap.restrictedTensor hw f hf (ofFinite R W w S x) =
      ofFinite R W' w' S (PiTensorProduct.map (fun i : S ↦ (f i).toLinearMap) x) :=
  mapAlmost_ofFinite (fun i ↦ (f i).toLinearMap) (eventually_cofinite.mp hf) hS x

/-- The restricted tensor of identity intertwiners is the identity. -/
@[simp]
theorem IntertwiningMap.restrictedTensor_id :
    IntertwiningMap.restrictedTensor hw (fun i ↦ IntertwiningMap.id (ρ i))
      (w' := w) (Eventually.of_forall fun _ ↦ rfl) =
        IntertwiningMap.id (Representation.restrictedTensor ρ w hw) :=
  IntertwiningMap.ext <| mapAlmost_id _

/-- Composition is computed factor by factor. -/
theorem IntertwiningMap.restrictedTensor_comp
    {W'' : ι → Type*} [∀ i, AddCommMonoid (W'' i)] [∀ i, Module R (W'' i)]
    {τ : ∀ i, Representation R (G i) (W'' i)} {w'' : ∀ i, W'' i}
    (g : ∀ i, (σ i).IntertwiningMap (τ i)) (hg : ∀ᶠ i in cofinite, g i (w' i) = w'' i)
    (f : ∀ i, (ρ i).IntertwiningMap (σ i)) (hf : ∀ᶠ i in cofinite, f i (w i) = w' i) :
    IntertwiningMap.restrictedTensor hw (fun i ↦ (g i).comp (f i)) (w' := w'')
      ((hf.and hg).mono fun i h ↦ (congrArg (g i) h.1).trans h.2) =
      (IntertwiningMap.restrictedTensor (IntertwiningMap.eventually_fixed hw f hf) g hg).comp
        (IntertwiningMap.restrictedTensor hw f hf) := by
  apply IntertwiningMap.ext
  exact mapAlmost_comp (fun i ↦ (g i).toLinearMap) (eventually_cofinite.mp hg)
    (fun i ↦ (f i).toLinearMap) (eventually_cofinite.mp hf) _

/-- A family of bijective intertwiners gives a bijective map, even if finitely many
references do not match. -/
theorem IntertwiningMap.bijective_restrictedTensor (f : ∀ i, (ρ i).IntertwiningMap (σ i))
    (hf : ∀ᶠ i in cofinite, f i (w i) = w' i) (hb : ∀ i, Function.Bijective (f i)) :
    Function.Bijective (IntertwiningMap.restrictedTensor hw f hf) := by
  let e i := (f i).ofBijective (hb i)
  have he : {i | e i (w i) ≠ w' i}.Finite := eventually_cofinite.mp hf
  let a := Equiv.restrictedTensor hw (IntertwiningMap.eventually_fixed hw f hf) e he
  have h : (IntertwiningMap.restrictedTensor hw f hf).toLinearMap =
      a.toLinearEquiv.toLinearMap := by
    apply hom_ext_tprod
    intro u hu
    rw [IntertwiningMap.coe_toLinearMap, IntertwiningMap.restrictedTensor_tprod,
      LinearEquiv.coe_toLinearMap, Equiv.toLinearEquiv_apply]
    exact (Equiv.restrictedTensor_tprod hw _ e he u hu).symm
  rw [← IntertwiningMap.coe_toLinearMap, h, LinearEquiv.coe_toLinearMap]
  exact a.toLinearEquiv.bijective

/-- A family of local equivalences matching the reference lines almost everywhere
induces an equivalence once the rescaling units have been specified. -/
def Equiv.restrictedTensorOfRescale (e : ∀ i, (ρ i).Equiv (σ i)) (c : ι → Rˣ)
    (he : ∀ᶠ i in cofinite, (c i : R) • e i (w i) = w' i) :
    (Representation.restrictedTensor ρ w hw).Equiv (Representation.restrictedTensor σ w'
      (IntertwiningMap.eventually_fixed hw (fun i ↦ (c i : R) • (e i).toIntertwiningMap) he)) :=
  (IntertwiningMap.restrictedTensor hw (fun i ↦ (c i : R) • (e i).toIntertwiningMap) he).ofBijective
    (IntertwiningMap.bijective_restrictedTensor hw _ he fun i ↦
      ((e i).toLinearEquiv.trans (LinearEquiv.smulOfUnit (c i))).bijective)

@[simp]
theorem Equiv.restrictedTensorOfRescale_tprod (e : ∀ i, (ρ i).Equiv (σ i)) (c : ι → Rˣ)
    (he : ∀ᶠ i in cofinite, (c i : R) • e i (w i) = w' i) (u : ∀ i, W i)
    (hu : {i | u i ≠ w i}.Finite) :
    Equiv.restrictedTensorOfRescale hw e c he (RestrictedTensor.tprod R w u hu) =
      RestrictedTensor.tprod R w' (fun i ↦ (c i : R) • e i (u i))
        (finite_setOf_map_ne (fun i ↦ (c i : R) • (e i).toLinearMap)
          (eventually_cofinite.mp he) hu) := by
  rw [Equiv.restrictedTensorOfRescale, IntertwiningMap.coe_ofBijective]
  exact IntertwiningMap.restrictedTensor_tprod hw
    (fun i ↦ (c i : R) • (e i).toIntertwiningMap) he u hu

/-- On a finite stage containing the exceptional indices, tensor the rescaled maps. -/
theorem Equiv.restrictedTensorOfRescale_ofFinite (e : ∀ i, (ρ i).Equiv (σ i)) (c : ι → Rˣ)
    (he : ∀ᶠ i in cofinite, (c i : R) • e i (w i) = w' i) {S : Finset ι}
    (hS : ∀ i ∉ S, (c i : R) • e i (w i) = w' i) (x : ⨂[R] i : S, W i) :
    Equiv.restrictedTensorOfRescale hw e c he (ofFinite R W w S x) =
      ofFinite R W' w' S (PiTensorProduct.map (fun i : S ↦ (c i : R) • (e i).toLinearMap) x) := by
  rw [Equiv.restrictedTensorOfRescale, IntertwiningMap.coe_ofBijective]
  exact IntertwiningMap.restrictedTensor_ofFinite hw
    (fun i ↦ (c i : R) • (e i).toIntertwiningMap) he hS x

/-- Rescaling every reference vector by a specified unit gives an equivalence. -/
def restrictedTensorRescale (c : ι → Rˣ) (hc : ∀ i, v i = (c i : R) • w i) :
    (restrictedTensor ρ w hw).Equiv (restrictedTensor ρ v
      (IntertwiningMap.eventually_fixed hw (fun i ↦ (c i : R) • IntertwiningMap.id (ρ i))
        (Eventually.of_forall fun i ↦ (hc i).symm))) :=
  Equiv.restrictedTensorOfRescale hw (fun i ↦ .refl (ρ i)) c
    (Eventually.of_forall fun i ↦ (hc i).symm)

@[simp]
theorem restrictedTensorRescale_tprod (c : ι → Rˣ) (hc : ∀ i, v i = (c i : R) • w i)
    (u : ∀ i, W i) (hu : {i | u i ≠ w i}.Finite) :
    restrictedTensorRescale hw c hc (RestrictedTensor.tprod R w u hu) =
      RestrictedTensor.tprod R v (fun i ↦ (c i : R) • u i)
        (hu.subset fun i hi h ↦ hi (by rw [h, hc])) := by
  rw [restrictedTensorRescale, Equiv.restrictedTensorOfRescale_tprod]
  simp

@[simp]
theorem restrictedTensorRescale_toLinearEquiv (c : ι → Rˣ) (hc : ∀ i, v i = (c i : R) • w i) :
    (restrictedTensorRescale hw c hc).toLinearEquiv = rescale w v c hc := by
  apply LinearEquiv.toLinearMap_injective
  apply hom_ext_tprod
  intro u hu
  rw [LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, Equiv.toLinearEquiv_apply,
    Equiv.coe_toIntertwiningMap, restrictedTensorRescale_tprod, rescale_tprod]

/-- Rescaling references multiplies a finite stage by the product of its units. -/
theorem restrictedTensorRescale_ofFinite (c : ι → Rˣ) (hc : ∀ i, v i = (c i : R) • w i)
    (S : Finset ι) (x : ⨂[R] i : S, W i) :
    restrictedTensorRescale hw c hc (ofFinite R W w S x) =
      (∏ i ∈ S, (c i : R)) • ofFinite R W v S x := by
  change (restrictedTensorRescale hw c hc).toLinearEquiv (ofFinite R W w S x) = _
  rw [restrictedTensorRescale_toLinearEquiv, rescale_ofFinite]

end Representation
