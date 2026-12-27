/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Pi.TensorProduct
public import TauCeti.RepresentationTheory.GKModule.Hom
public import TauCeti.RepresentationTheory.Tensor.Pi.GFinite

/-!
# Tensor products of modules for a product of Harish-Chandra pairs

A pair mapping to a product of pairs acts on the tensor product of their
modules. The compact group acts factor by factor. The Lie algebra acts by
summing over the factors. Tensor products of local morphisms preserve
identities and composition.

For applications to number fields, the finite index set consists of the
infinite places. Diagonal maps also give tensor products for a single pair.
The Lie action works over a commutative ring. Bundling the resulting module
with the compact group action uses a field.
-/

public section

noncomputable section

open scoped TensorProduct
open TauCeti.PiTensorProduct

namespace TauCeti.GKModule

attribute [local instance 100] LieRing.ofAssociativeRing

section CommRing

variable {ι : Type*} {k K L : Type*} [CommRing k] [Monoid K] [LieRing L] [LieAlgebra k L]
  {G 𝔤 : ι → Type*} [∀ i, Monoid (G i)] [∀ i, LieRing (𝔤 i)] [∀ i, LieAlgebra k (𝔤 i)]

/-- A map to a product of pairs respecting the adjoint actions. -/
structure ProductHom (Ad : Representation k K L)
    (α : ∀ i, Representation k (G i) (𝔤 i)) where
  /-- The multiplicative coordinates, applied to compact groups in the real case. -/
  compact : K →* ∀ i, G i
  /-- The homomorphism to the product of the local Lie algebras. -/
  lie : L →ₗ⁅k⁆ ∀ i, 𝔤 i
  /-- The Lie algebra map intertwines the group actions. -/
  map_ad : ∀ g X i, lie (Ad g X) i = α i (compact g i) (lie X i)

namespace ProductHom

variable {Ad : Representation k K L} {α : ∀ i, Representation k (G i) (𝔤 i)}
  (p : ProductHom Ad α)

/-- An injective Lie algebra map detects preservation of brackets by the group. -/
theorem isLieAction [∀ i, (α i).IsLieAction] (hi : Function.Injective p.lie) :
    Ad.IsLieAction where
  map_lie g X Y := by
    apply hi
    rw [p.lie.map_lie]
    funext i
    simp only [p.map_ad, p.lie.map_lie, LieAlgebra.Pi.bracket_apply,
      Representation.IsLieAction.map_lie]

variable [Fintype ι] [DecidableEq ι] (V : ι → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
  [∀ i, LieRingModule (𝔤 i) (V i)] [∀ i, LieModule k (𝔤 i) (V i)]

/-- The Lie ring action on the tensor product in the given coordinates. -/
abbrev lieRingModule : LieRingModule L (⨂[k] i, V i) :=
  LieRingModule.compLieHom (⨂[k] i, V i) ((LieModule.piTensorProduct k 𝔤 V).comp p.lie)

/-- The Lie ring action is linear over the coefficient ring. -/
theorem lieModule : letI := p.lieRingModule V; LieModule k L (⨂[k] i, V i) :=
  LieModule.compLieHom (⨂[k] i, V i) ((LieModule.piTensorProduct k 𝔤 V).comp p.lie)

variable {V}

/-- Differentiate one tensor factor at a time. -/
@[simp]
theorem lie_tprod (X : L) (v : ∀ i, V i) :
    letI := p.lieRingModule V
    ⁅X, PiTensorProduct.tprod k v⁆ =
      ∑ i, PiTensorProduct.tprod k (Function.update v i ⁅p.lie X i, v i⁆) := by
  exact LieModule.piTensorProduct_tprod k 𝔤 V (p.lie X) v

end ProductHom

end CommRing

/-- Morphisms from a module on an indexed tensor product agree if they agree on pure
tensors. The representation on the target need not be a tensor product. -/
@[ext]
theorem Hom.piTensorProduct_ext {ι k K L : Type*} [Field k] [Monoid K] [LieRing L] [LieAlgebra k L]
    {Ad : Representation k K L} [Ad.IsLieAction]
    {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    [LieRingModule L (⨂[k] i, V i)] [LieModule k L (⨂[k] i, V i)]
    {W : Type*} [AddCommGroup W] [Module k W] [LieRingModule L W] [LieModule k L W]
    {M : GKModule Ad (⨂[k] i, V i)} {N : GKModule Ad W} {f g : M.Hom N}
    (h : ∀ v, f (PiTensorProduct.tprod k v) = g (PiTensorProduct.tprod k v)) : f = g := by
  apply LinearMap.ofClass_injective
  exact LinearMap.ext_on_range PiTensorProduct.span_tprod_eq_top h

namespace ProductHom

variable {ι : Type*} {k K L : Type*} [Field k] [Monoid K] [LieRing L] [LieAlgebra k L]
  {G 𝔤 : ι → Type*} [∀ i, Monoid (G i)] [∀ i, LieRing (𝔤 i)] [∀ i, LieAlgebra k (𝔤 i)]

variable [Fintype ι] [DecidableEq ι]
  {Ad : Representation k K L} {α : ∀ i, Representation k (G i) (𝔤 i)}
  (p : ProductHom Ad α)
  (V : ι → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
  [∀ i, LieRingModule (𝔤 i) (V i)] [∀ i, LieModule k (𝔤 i) (V i)]

variable {V} [Ad.IsLieAction] [∀ i, (α i).IsLieAction]
  (M : ∀ i, GKModule (α i) (V i))

/-- The tensor product pulled back along a map to the product of pairs. -/
def tensor :
    letI := p.lieRingModule V
    letI := p.lieModule V
    GKModule Ad (⨂[k] i, V i) := by
  letI := p.lieRingModule V
  letI := p.lieModule V
  refine ⟨(Representation.piExternalTensor (fun i ↦ (M i).ρ)).comp p.compact,
    ?_, fun x ↦ (Representation.isGFinite_piExternalTensor (fun i ↦ (M i).isGFinite) x).comp
      p.compact⟩
  intro g X x
  let a (i : ι) := (M i).ρ (p.compact g i)
  -- In product coordinates the two actions are the external action and the slot sum.
  change Representation.piExternalTensor (fun i ↦ (M i).ρ) (p.compact g)
      (LieModule.piTensorProduct k 𝔤 V (p.lie X) x) =
    LieModule.piTensorProduct k 𝔤 V (p.lie (Ad g X))
      (Representation.piExternalTensor (fun i ↦ (M i).ρ) (p.compact g) x)
  rw [Representation.piExternalTensor_apply, LieModule.piTensorProduct_apply,
    LieModule.piTensorProduct_apply]
  symm
  refine LinearMap.congr_fun (slotSum_comp_map a ?_) x
  intro i
  apply LinearMap.ext
  intro v
  simp only [LinearMap.comp_apply, LieModule.toEnd_apply_apply, a, p.map_ad, map_lie]

/-- The compact action is the pullback of the external tensor product. -/
theorem tensor_ρ :
    letI := p.lieRingModule V
    letI := p.lieModule V
    (p.tensor M).ρ = (Representation.piExternalTensor (fun i ↦ (M i).ρ)).comp p.compact :=
  (rfl)

/-- The action on a pure tensor is the tensor of the local actions. -/
@[simp]
theorem tensor_tprod (g : K) (v : ∀ i, V i) :
    letI := p.lieRingModule V
    letI := p.lieModule V
    (p.tensor M).ρ g (PiTensorProduct.tprod k v) =
      PiTensorProduct.tprod k (fun i ↦ (M i).ρ (p.compact g i) (v i)) := by
  exact Representation.piExternalTensor_apply_tprod (fun i ↦ (M i).ρ) (p.compact g) v

variable {M} {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]
  [∀ i, LieRingModule (𝔤 i) (W i)] [∀ i, LieModule k (𝔤 i) (W i)]
  {N : ∀ i, GKModule (α i) (W i)}

/-- A family of local morphisms gives a morphism of the tensor products. -/
def tensorHom (q : ∀ i, (M i).Hom (N i)) :
    letI := p.lieRingModule V
    letI := p.lieModule V
    letI := p.lieRingModule W
    letI := p.lieModule W
    (p.tensor M).Hom (p.tensor N) := by
  letI := p.lieRingModule V
  letI := p.lieModule V
  letI := p.lieRingModule W
  letI := p.lieModule W
  let f (i : ι) := (q i).toLieModuleHom.toLinearMap
  refine ⟨⟨PiTensorProduct.map f, ?_⟩, ?_⟩
  · intro X v
    -- The bracket for the pulled back module is the tensor action evaluated at p.lie X.
    change PiTensorProduct.map f (LieModule.piTensorProduct k 𝔤 V (p.lie X) v) =
      LieModule.piTensorProduct k 𝔤 W (p.lie X) (PiTensorProduct.map f v)
    exact (LinearMap.congr_fun
      (LieModule.piTensorProduct_comp_map k (fun i ↦ (q i).toLieModuleHom) (p.lie X)) v).symm
  · intro g v
    have eq (i : ι) : (q i).toIntertwiningMap.toLinearMap = f i := by
      ext x
      simp only [Representation.IntertwiningMap.coe_toLinearMap, Hom.coe_toIntertwiningMap, f,
        LieModuleHom.coe_toLinearMap, Hom.coe_toLieModuleHom]
    have h := (Representation.IntertwiningMap.piTensorProduct
      (fun i ↦ (q i).toIntertwiningMap.res (Pi.evalMonoidHom G i))).isIntertwining' (p.compact g)
    simp only [Representation.IntertwiningMap.piTensorProduct_toLinearMap,
      Representation.IntertwiningMap.toLinearMap_res, eq] at h
    -- The compact representations are pulled back from the external tensor products.
    change PiTensorProduct.map f
        (Representation.piExternalTensor (fun i ↦ (M i).ρ) (p.compact g) v) =
      Representation.piExternalTensor (fun i ↦ (N i).ρ) (p.compact g) (PiTensorProduct.map f v)
    simp only [Representation.piExternalTensor_eq_piTensorProduct]
    exact LinearMap.congr_fun h v

/-- The underlying linear map is the indexed tensor product of the underlying maps. -/
theorem tensorHom_toLinearMap (q : ∀ i, (M i).Hom (N i)) :
    letI := p.lieRingModule V
    letI := p.lieModule V
    letI := p.lieRingModule W
    letI := p.lieModule W
    (p.tensorHom q).toLieModuleHom.toLinearMap =
      PiTensorProduct.map (fun i ↦ (q i).toLieModuleHom.toLinearMap) :=
  (rfl)

/-- The tensor product morphism acts factor by factor on pure tensors. -/
@[simp]
theorem tensorHom_tprod (q : ∀ i, (M i).Hom (N i)) (v : ∀ i, V i) :
    letI := p.lieRingModule V
    letI := p.lieModule V
    letI := p.lieRingModule W
    letI := p.lieModule W
    p.tensorHom q (PiTensorProduct.tprod k v) =
      PiTensorProduct.tprod k (fun i ↦ q i (v i)) := by
  exact PiTensorProduct.map_tprod (fun i ↦ (q i).toLieModuleHom.toLinearMap) v

/-- A family of isomorphisms induces a bijection on the tensor products. -/
theorem tensorHom_bijective {q : ∀ i, (M i).Hom (N i)} (hq : ∀ i, Function.Bijective (q i)) :
    letI := p.lieRingModule V
    letI := p.lieModule V
    letI := p.lieRingModule W
    letI := p.lieModule W
    Function.Bijective (p.tensorHom q) := by
  let := p.lieRingModule V
  let := p.lieModule V
  let := p.lieRingModule W
  let := p.lieModule W
  let e (i : ι) := LinearEquiv.ofBijective (q i).toLieModuleHom.toLinearMap (hq i)
  have he : (p.tensorHom q).toLieModuleHom.toLinearMap =
      (PiTensorProduct.congr e).toLinearMap := by
    refine LinearMap.ext_on_range PiTensorProduct.span_tprod_eq_top fun v ↦ ?_
    simp only [LieModuleHom.coe_toLinearMap, Hom.coe_toLieModuleHom, tensorHom_tprod,
      LinearEquiv.coe_toLinearMap, PiTensorProduct.congr_tprod, e, LinearEquiv.ofBijective_apply]
  rw [← Hom.coe_toLieModuleHom, ← LieModuleHom.coe_toLinearMap, he, LinearEquiv.coe_toLinearMap]
  exact (PiTensorProduct.congr e).bijective

/-- Tensoring identity maps gives the identity map. -/
@[simp]
theorem tensorHom_id (M : ∀ i, GKModule (α i) (V i)) :
    letI := p.lieRingModule V
    letI := p.lieModule V
    p.tensorHom (fun i ↦ Hom.id (M i)) = Hom.id (p.tensor M) := by
  let := p.lieRingModule V
  let := p.lieModule V
  apply LinearMap.ofClass_injective
  have hi (i : ι) : (Hom.id (M i)).toLieModuleHom.toLinearMap = LinearMap.id :=
    LinearMap.ext (Hom.id_apply (M := M i))
  have h := p.tensorHom_toLinearMap (fun i ↦ Hom.id (M i))
  simp only [hi, PiTensorProduct.map_id] at h
  exact h.trans (LinearMap.ext fun v ↦ (Hom.id_apply (M := p.tensor M) v).symm)

variable {U : ι → Type*} [∀ i, AddCommGroup (U i)] [∀ i, Module k (U i)]
  [∀ i, LieRingModule (𝔤 i) (U i)] [∀ i, LieModule k (𝔤 i) (U i)]
  {P : ∀ i, GKModule (α i) (U i)}

/-- Composition of tensor product maps is computed on the local factors. -/
@[simp]
theorem tensorHom_comp (r : ∀ i, (N i).Hom (P i)) (q : ∀ i, (M i).Hom (N i)) :
    letI := p.lieRingModule V
    letI := p.lieModule V
    letI := p.lieRingModule W
    letI := p.lieModule W
    letI := p.lieRingModule U
    letI := p.lieModule U
    (p.tensorHom r).comp (p.tensorHom q) = p.tensorHom (fun i ↦ (r i).comp (q i)) := by
  let := p.lieRingModule V
  let := p.lieModule V
  let := p.lieRingModule W
  let := p.lieModule W
  let := p.lieRingModule U
  let := p.lieModule U
  apply LinearMap.ofClass_injective
  have hc (i : ι) : ((r i).comp (q i)).toLieModuleHom.toLinearMap =
      (r i).toLieModuleHom.toLinearMap.comp (q i).toLieModuleHom.toLinearMap :=
    LinearMap.ext (Hom.comp_apply _ _)
  have h := p.tensorHom_toLinearMap (fun i ↦ (r i).comp (q i))
  simp only [hc, PiTensorProduct.map_comp] at h
  refine Eq.trans ?_ h.symm
  rw [← p.tensorHom_toLinearMap, ← p.tensorHom_toLinearMap]
  exact LinearMap.ext (Hom.comp_apply _ _)

end ProductHom

end TauCeti.GKModule
