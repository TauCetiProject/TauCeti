/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.PiTensorProduct.Restricted.Rescale
public import TauCeti.RepresentationTheory.Intertwining.Smul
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

section

variable {ι : Type*} {l : Filter ι} {R : Type*} [Semiring R]
  {G : ι → Type*} [∀ i, Group (G i)] {K : ∀ i, Subgroup (G i)}
  {W : ι → Type*} [∀ i, AddCommMonoid (W i)] [∀ i, Module R (W i)]
  {W' : ι → Type*} [∀ i, AddCommMonoid (W' i)] [∀ i, Module R (W' i)]
  {ρ : ∀ i, Representation R (G i) (W i)} {σ : ∀ i, Representation R (G i) (W' i)}
  {w : ∀ i, W i} {w' : ∀ i, W' i}
  (hw : ∀ᶠ i in l, ∀ g ∈ K i, ρ i g (w i) = w i)

include hw in
/-- Local intertwiners that carry almost every reference vector to its counterpart
also transport the eventual fixed-vector condition. -/
theorem IntertwiningMap.eventually_forall_mem_apply_ref_eq_self
    (f : ∀ i, (ρ i).IntertwiningMap (σ i))
    (hf : ∀ᶠ i in l, f i (w i) = w' i) :
    ∀ᶠ i in l, ∀ g ∈ K i, σ i g (w' i) = w' i := by
  filter_upwards [hw, hf] with i hi he
  intro g hg
  rw [← he, ← (f i).isIntertwining, hi g hg]

include hw in
/-- Scalar multiples of almost everywhere fixed references are again almost everywhere fixed. -/
theorem eventually_forall_mem_apply_ref_eq_self_of_eq_smul {v : ∀ i, W i} (c : ι → R)
    (hc : ∀ᶠ i in l, v i = c i • w i) :
    ∀ᶠ i in l, ∀ g ∈ K i, ρ i g (v i) = v i := by
  filter_upwards [hw, hc] with i hi he
  intro g hg
  rw [he, map_smul, hi g hg]

end

variable {ι : Type*} [DecidableEq ι] {R : Type*} [CommSemiring R]
  {G : ι → Type*} [∀ i, Group (G i)] {K : ∀ i, Subgroup (G i)}
  {W : ι → Type*} [∀ i, AddCommMonoid (W i)] [∀ i, Module R (W i)]
  {W' : ι → Type*} [∀ i, AddCommMonoid (W' i)] [∀ i, Module R (W' i)]
  {ρ : ∀ i, Representation R (G i) (W i)} {σ : ∀ i, Representation R (G i) (W' i)}
  {w v : ∀ i, W i} {w' : ∀ i, W' i}
  (hw : ∀ᶠ i in cofinite, ∀ g ∈ K i, ρ i g (w i) = w i)

/-- A family of local intertwiners preserving almost all references acts factor by factor. -/
def IntertwiningMap.restrictedTensor (f : ∀ i, (ρ i).IntertwiningMap (σ i))
    (hf : ∀ᶠ i in cofinite, f i (w i) = w' i) :
    (restrictedTensor ρ w hw).IntertwiningMap
      (restrictedTensor σ w'
        (IntertwiningMap.eventually_forall_mem_apply_ref_eq_self hw f hf)) where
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
    {S : Finset ι} (hS : ∀ i ∉ S, f i (w i) = w' i)
    (x : ⨂[R] i : S, W i) :
    IntertwiningMap.restrictedTensor hw f (S.eventually_cofinite_notMem.mono hS)
      (ofFinite R W w S x) =
      ofFinite R W' w' S (PiTensorProduct.map (fun i : S ↦ (f i).toLinearMap) x) :=
  mapAlmost_ofFinite (fun i ↦ (f i).toLinearMap) _ hS x

/-- The restricted tensor of identity intertwiners is the identity. -/
@[simp]
theorem IntertwiningMap.restrictedTensor_id :
    IntertwiningMap.restrictedTensor hw (fun i ↦ IntertwiningMap.id (ρ i))
      (w' := w) (Eventually.of_forall fun _ ↦ rfl) =
        IntertwiningMap.id (Representation.restrictedTensor ρ w hw) :=
  IntertwiningMap.ext <| by
    simp only [IntertwiningMap.restrictedTensor_toLinearMap, IntertwiningMap.toLinearMap_id,
      mapAlmost_id]

/-- Composition is computed factor by factor. -/
theorem IntertwiningMap.restrictedTensor_comp
    {W'' : ι → Type*} [∀ i, AddCommMonoid (W'' i)] [∀ i, Module R (W'' i)]
    {τ : ∀ i, Representation R (G i) (W'' i)} {w'' : ∀ i, W'' i}
    (g : ∀ i, (σ i).IntertwiningMap (τ i)) (hg : ∀ᶠ i in cofinite, g i (w' i) = w'' i)
    (f : ∀ i, (ρ i).IntertwiningMap (σ i)) (hf : ∀ᶠ i in cofinite, f i (w i) = w' i) :
    IntertwiningMap.restrictedTensor hw (fun i ↦ (g i).comp (f i)) (w' := w'')
      ((hf.and hg).mono fun i h ↦ (congrArg (g i) h.1).trans h.2) =
      (IntertwiningMap.restrictedTensor
        (IntertwiningMap.eventually_forall_mem_apply_ref_eq_self hw f hf) g hg).comp
        (IntertwiningMap.restrictedTensor hw f hf) := by
  apply IntertwiningMap.ext
  simp only [IntertwiningMap.restrictedTensor_toLinearMap, IntertwiningMap.comp_toLinearMap]
  exact mapAlmost_comp (fun i ↦ (g i).toLinearMap) (eventually_cofinite.mp hg)
    (fun i ↦ (f i).toLinearMap) (eventually_cofinite.mp hf) _

/-- The tensor equivalence acts by the tensor product of the underlying intertwiners. -/
@[simp]
theorem Equiv.restrictedTensor_toIntertwiningMap
    (e : ∀ i, (ρ i).Equiv (σ i)) (he : {i | e i (w i) ≠ w' i}.Finite) :
    (Equiv.restrictedTensor hw
      (IntertwiningMap.eventually_forall_mem_apply_ref_eq_self hw (fun i ↦ (e i).toIntertwiningMap)
        (eventually_cofinite.mpr he)) e he).toIntertwiningMap =
      IntertwiningMap.restrictedTensor hw (fun i ↦ (e i).toIntertwiningMap)
        (eventually_cofinite.mpr he) := by
  apply IntertwiningMap.toLinearMap_injective
  apply hom_ext_tprod
  intro u hu
  rw [IntertwiningMap.coe_toLinearMap, IntertwiningMap.coe_toLinearMap,
    Equiv.coe_toIntertwiningMap, Equiv.restrictedTensor_tprod,
    IntertwiningMap.restrictedTensor_tprod]
  simp only [Equiv.coe_toIntertwiningMap]

/-- A family of bijective intertwiners gives a bijective map, even if finitely many
references do not match. -/
theorem IntertwiningMap.restrictedTensor_bijective (f : ∀ i, (ρ i).IntertwiningMap (σ i))
    (hf : ∀ᶠ i in cofinite, f i (w i) = w' i) (hb : ∀ i, Function.Bijective (f i)) :
    Function.Bijective (IntertwiningMap.restrictedTensor hw f hf) := by
  obtain ⟨e, rfl⟩ : ∃ e : ∀ i, (ρ i).Equiv (σ i), (fun i ↦ (e i).toIntertwiningMap) = f :=
    ⟨fun i ↦ (f i).ofBijective (hb i),
      funext fun i ↦ IntertwiningMap.toIntertwiningMap_ofBijective (f i) (hb i)⟩
  have he : {i | e i (w i) ≠ w' i}.Finite := by
    simpa only [Equiv.coe_toIntertwiningMap] using eventually_cofinite.mp hf
  rw [← Equiv.restrictedTensor_toIntertwiningMap hw e he, Equiv.coe_toIntertwiningMap]
  exact EquivLike.bijective _

/-- Taking the inverse of a tensor equivalence inverts the local equivalences. -/
@[simp]
theorem Equiv.restrictedTensor_symm
    (e : ∀ i, (ρ i).Equiv (σ i)) (he : {i | e i (w i) ≠ w' i}.Finite) :
    let hw' := IntertwiningMap.eventually_forall_mem_apply_ref_eq_self hw
      (fun i ↦ (e i).toIntertwiningMap)
      (eventually_cofinite.mpr he)
    (Equiv.restrictedTensor hw hw' e he).symm =
      Equiv.restrictedTensor hw' hw (fun i ↦ (e i).symm)
        (he.subset fun i hi h ↦ hi (by rw [← h, Equiv.symm_apply_apply])) := by
  intro hw'
  apply Equiv.toLinearEquiv_injective
  apply LinearEquiv.toLinearMap_injective
  apply hom_ext_tprod
  intro u hu
  simp only [Equiv.coe_toLinearMap]
  apply EquivLike.injective (Equiv.restrictedTensor hw hw' e he)
  simp only [Equiv.apply_symm_apply, Equiv.restrictedTensor_tprod]

/-- The tensor of identity equivalences is the identity. -/
@[simp]
theorem Equiv.restrictedTensor_refl :
    Equiv.restrictedTensor hw hw (fun i ↦ Equiv.refl (ρ i))
      (eventually_cofinite.mp (Eventually.of_forall fun _ ↦ rfl)) = .refl _ := by
  ext x
  rw [← Equiv.coe_toIntertwiningMap, Equiv.restrictedTensor_toIntertwiningMap]
  simp only [Equiv.toIntertwiningMap_refl, IntertwiningMap.restrictedTensor_id,
    IntertwiningMap.id_apply, Equiv.refl_apply]

/-- Composition of tensor equivalences is computed factor by factor. -/
@[simp]
theorem Equiv.restrictedTensor_trans
    {W'' : ι → Type*} [∀ i, AddCommMonoid (W'' i)] [∀ i, Module R (W'' i)]
    {τ : ∀ i, Representation R (G i) (W'' i)} {w'' : ∀ i, W'' i}
    (e : ∀ i, (ρ i).Equiv (σ i)) (he : {i | e i (w i) ≠ w' i}.Finite)
    (f : ∀ i, (σ i).Equiv (τ i)) (hf : {i | f i (w' i) ≠ w'' i}.Finite) :
    let hw' := IntertwiningMap.eventually_forall_mem_apply_ref_eq_self hw
      (fun i ↦ (e i).toIntertwiningMap)
      (eventually_cofinite.mpr he)
    let hw'' := IntertwiningMap.eventually_forall_mem_apply_ref_eq_self hw'
      (fun i ↦ (f i).toIntertwiningMap)
      (eventually_cofinite.mpr hf)
    (Equiv.restrictedTensor hw hw' e he).trans (Equiv.restrictedTensor hw' hw'' f hf) =
      Equiv.restrictedTensor hw hw'' (fun i ↦ (e i).trans (f i))
        (eventually_cofinite.mp (((eventually_cofinite.mpr he).and
          (eventually_cofinite.mpr hf)).mono fun i h ↦ by rw [Equiv.trans_apply, h.1, h.2])) := by
  intro hw' hw''
  apply Equiv.toLinearEquiv_injective
  apply LinearEquiv.toLinearMap_injective
  apply hom_ext_tprod
  intro u hu
  simp only [Equiv.coe_toLinearMap, Equiv.trans_apply, Equiv.restrictedTensor_tprod]

/-- Rescaling every reference vector by a specified unit gives an equivalence. -/
def restrictedTensorRescale (c : ι → Rˣ) (hc : ∀ i, v i = (c i : R) • w i) :
    (restrictedTensor ρ w hw).Equiv (restrictedTensor ρ v
      (eventually_forall_mem_apply_ref_eq_self_of_eq_smul hw
        (fun i ↦ (c i : R)) (Eventually.of_forall hc))) :=
  Equiv.restrictedTensor hw
    (eventually_forall_mem_apply_ref_eq_self_of_eq_smul hw
      (fun i ↦ (c i : R)) (Eventually.of_forall hc))
    (fun i ↦ (Equiv.refl (ρ i)).smulOfUnit (c i))
    (eventually_cofinite.mp (Eventually.of_forall fun i ↦ by simp [hc]))

@[simp]
theorem restrictedTensorRescale_tprod (c : ι → Rˣ) (hc : ∀ i, v i = (c i : R) • w i)
    (u : ∀ i, W i) (hu : {i | u i ≠ w i}.Finite) :
    restrictedTensorRescale hw c hc (RestrictedTensor.tprod R w u hu) =
      RestrictedTensor.tprod R v (fun i ↦ (c i : R) • u i)
        (hu.subset fun i hi h ↦ hi (by rw [h, hc])) := by
  rw [restrictedTensorRescale, Equiv.restrictedTensor_tprod]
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
@[simp]
theorem restrictedTensorRescale_ofFinite (c : ι → Rˣ) (hc : ∀ i, v i = (c i : R) • w i)
    (S : Finset ι) (x : ⨂[R] i : S, W i) :
    restrictedTensorRescale hw c hc (ofFinite R W w S x) =
      (∏ i ∈ S, (c i : R)) • ofFinite R W v S x := by
  rw [← Equiv.coe_toIntertwiningMap, ← Equiv.toLinearEquiv_apply,
    restrictedTensorRescale_toLinearEquiv, rescale_ofFinite]

/-- Reversing the change of references uses the inverse units. -/
@[simp]
theorem restrictedTensorRescale_symm (c : ι → Rˣ) (hc : ∀ i, v i = (c i : R) • w i) :
    (restrictedTensorRescale hw c hc).symm =
      restrictedTensorRescale
        (eventually_forall_mem_apply_ref_eq_self_of_eq_smul hw
          (fun i ↦ (c i : R)) (Eventually.of_forall hc))
        (fun i ↦ (c i)⁻¹) (fun i ↦ by simp [hc, smul_smul]) := by
  rw [restrictedTensorRescale, restrictedTensorRescale, Equiv.restrictedTensor_symm]
  congr! 1
  funext i
  rw [Equiv.smulOfUnit_symm, Equiv.refl_symm]

/-- Rescaling every reference by `1` is the identity equivalence. -/
@[simp]
theorem restrictedTensorRescale_one :
    restrictedTensorRescale hw (fun _ ↦ 1) (fun _ ↦ (one_smul R _).symm) = .refl _ := by
  rw [restrictedTensorRescale, ← Equiv.restrictedTensor_refl hw]
  congr! 1
  exact funext fun i ↦ Equiv.smulOfUnit_one (Equiv.refl (ρ i))

/-- Two successive changes of references use the product of their units. -/
@[simp]
theorem restrictedTensorRescale_trans {u : ∀ i, W i}
    (c d : ι → Rˣ) (hc : ∀ i, v i = (c i : R) • w i) (hd : ∀ i, u i = (d i : R) • v i) :
    (restrictedTensorRescale hw c hc).trans
      (restrictedTensorRescale
        (eventually_forall_mem_apply_ref_eq_self_of_eq_smul hw
          (fun i ↦ (c i : R)) (Eventually.of_forall hc)) d hd) =
      restrictedTensorRescale hw (c * d) fun i ↦ by simp [hc, hd, smul_smul, mul_comm] := by
  unfold restrictedTensorRescale
  rw [Equiv.restrictedTensor_trans]
  congr! 1
  funext i
  have hid : (Equiv.refl (ρ i)).trans (Equiv.refl (ρ i)) = Equiv.refl (ρ i) := by
    ext x
    simp
  rw [Equiv.smulOfUnit_trans, Pi.mul_apply, hid]

end Representation
