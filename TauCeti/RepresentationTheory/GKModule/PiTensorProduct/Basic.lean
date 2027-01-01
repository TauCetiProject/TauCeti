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

If a pair is identified with a product of pairs, each factor is included in it
(`TauCeti.GKModule.ProductHom.compactMulSingle` and `TauCeti.GKModule.ProductHom.lieSingle`), the
inclusions of distinct factors commute, and every element is the product, or the sum, of its
components.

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
@[ext]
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

section Single

variable [DecidableEq ι]

/-- The inclusion of the compact group of the factor at `i`, if `p` is an isomorphism on compact
groups. -/
def compactMulSingle (hc : Function.Bijective p.compact) (i : ι) : G i →* K :=
  (MulEquiv.ofBijective p.compact hc).symm.toMonoidHom.comp (MonoidHom.mulSingle G i)

/-- The inclusion of the factor at `i` is the inverse of `p.compact` on one-point families. -/
theorem compactMulSingle_def (hc : Function.Bijective p.compact) (i : ι) (g : G i) :
    p.compactMulSingle hc i g = (MulEquiv.ofBijective p.compact hc).symm (Pi.mulSingle i g) :=
  (rfl)

@[simp]
theorem compact_compactMulSingle (hc : Function.Bijective p.compact) (i : ι) (g : G i) :
    p.compact (p.compactMulSingle hc i g) = Pi.mulSingle i g :=
  (MulEquiv.ofBijective p.compact hc).apply_symm_apply _

/-- The inclusion of the Lie algebra of the factor at `i`, if `p` is an isomorphism on Lie
algebras. -/
def lieSingle (hl : Function.Bijective p.lie) (i : ι) : 𝔤 i →ₗ⁅k⁆ L :=
  (LieEquiv.ofBijective p.lie hl).symm.toLieHom.comp (LieHom.single k 𝔤 i)

/-- The inclusion of the factor at `i` is the inverse of `p.lie` on one-point families. -/
theorem lieSingle_def (hl : Function.Bijective p.lie) (i : ι) (X : 𝔤 i) :
    p.lieSingle hl i X = (LieEquiv.ofBijective p.lie hl).symm (Pi.single i X) :=
  congrArg (LieEquiv.ofBijective p.lie hl).symm (LieHom.single_apply i X)

@[simp]
theorem lie_lieSingle (hl : Function.Bijective p.lie) (i : ι) (X : 𝔤 i) :
    p.lie (p.lieSingle hl i X) = Pi.single i X :=
  ((LieEquiv.ofBijective p.lie hl).apply_symm_apply _).trans (LieHom.single_apply i X)

variable {p} (hc : Function.Bijective p.compact) (hl : Function.Bijective p.lie)

/-- The inclusions of the factor at `i` form a morphism of pairs. -/
theorem lieSingle_ad (i : ι) (g : G i) (X : 𝔤 i) :
    p.lieSingle hl i (α i g X) = Ad (p.compactMulSingle hc i g) (p.lieSingle hl i X) := by
  refine hl.1 (funext fun j ↦ ?_)
  rw [p.map_ad, lie_lieSingle, lie_lieSingle, compact_compactMulSingle]
  obtain rfl | hij := eq_or_ne j i
  · simp
  · simp [hij]

/-- The compact group of one factor acts trivially on the Lie algebra of another. -/
theorem ad_compactMulSingle_lieSingle_of_ne {i j : ι} (hij : i ≠ j) (g : G i) (X : 𝔤 j) :
    Ad (p.compactMulSingle hc i g) (p.lieSingle hl j X) = p.lieSingle hl j X := by
  refine hl.1 (funext fun l ↦ ?_)
  rw [p.map_ad, lie_lieSingle, compact_compactMulSingle]
  obtain rfl | hlj := eq_or_ne l j
  · simp [hij.symm]
  · simp [hlj]

/-- The Lie algebras of distinct factors commute. -/
theorem lie_lieSingle_lieSingle_of_ne {i j : ι} (hij : i ≠ j) (X : 𝔤 i) (Y : 𝔤 j) :
    ⁅p.lieSingle hl i X, p.lieSingle hl j Y⁆ = 0 :=
  hl.1 <| by rw [LieHom.map_lie, lie_lieSingle, lie_lieSingle, map_zero,
    LieAlgebra.Pi.lie_single_single_of_ne hij]

/-- The compact groups of distinct factors commute. -/
theorem commute_compactMulSingle_of_ne {i j : ι} (hij : i ≠ j) (g : G i) (h : G j) :
    Commute (p.compactMulSingle hc i g) (p.compactMulSingle hc j h) :=
  hc.1 <| by simpa using (Pi.mulSingle_commute hij g h).eq

/-- An element of the compact group is the product of its components. -/
theorem noncommProd_compactMulSingle_compact [Fintype ι] (g : K) :
    Finset.univ.noncommProd (fun i ↦ p.compactMulSingle hc i (p.compact g i))
      (fun _ _ _ _ hij ↦ commute_compactMulSingle_of_ne hc hij _ _) = g :=
  hc.1 <| (Finset.map_noncommProd _ _ _ p.compact).trans <| by
    simpa only [compact_compactMulSingle] using Finset.noncommProd_mulSingle (p.compact g)

/-- An element of the Lie algebra is the sum of its components. -/
theorem sum_lieSingle_lie [Fintype ι] (X : L) : ∑ i, p.lieSingle hl i (p.lie X i) = X :=
  hl.1 <| by simp [map_sum, Finset.univ_sum_single]

end Single

variable [Fintype ι] [DecidableEq ι] (V : ι → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
  [∀ i, LieRingModule (𝔤 i) (V i)] [∀ i, LieModule k (𝔤 i) (V i)]

/-- The Lie ring action on the tensor product in the given coordinates. -/
abbrev lieRingModule : LieRingModule L (⨂[k] i, V i) :=
  LieRingModule.compLieHom (⨂[k] i, V i) ((LieModule.piTensorProduct k 𝔤 V).comp p.lie)

/-- The Lie ring action is linear over the coefficient ring. -/
theorem lieModule : letI := p.lieRingModule V; LieModule k L (⨂[k] i, V i) :=
  LieModule.compLieHom (⨂[k] i, V i) ((LieModule.piTensorProduct k 𝔤 V).comp p.lie)

variable {V}

/-- On an arbitrary tensor the pullback bracket is the product Lie action at the image of
the Lie algebra element. -/
theorem lie_eq_piTensorProduct (X : L) (x : ⨂[k] i, V i) :
    letI := p.lieRingModule V
    ⁅X, x⁆ = LieModule.piTensorProduct k 𝔤 V (p.lie X) x := by
  rw [LieRingModule.compLieHom_apply, LieHom.comp_apply, Module.End.lie_apply]

/-- An element of the Lie algebra acts by the sum of the actions of its components in the
individual factors. -/
theorem lie_eq_sum_map_update (X : L) (x : ⨂[k] i, V i) :
    letI := p.lieRingModule V
    ⁅X, x⁆ = ∑ i, PiTensorProduct.map
      (Function.update (fun _ ↦ LinearMap.id) i (LieModule.toEnd k (𝔤 i) (V i) (p.lie X i))) x := by
  rw [p.lie_eq_piTensorProduct, LieModule.piTensorProduct_apply, slotSum_apply]

/-- An element of the Lie algebra whose only component is `Y` in the factor `i` acts by `Y` in that
factor of the tensor product. -/
theorem lie_of_lie_eq_single {X : L} {i : ι} {Y : 𝔤 i} (h : p.lie X = Pi.single i Y)
    (x : ⨂[k] i, V i) :
    letI := p.lieRingModule V
    ⁅X, x⁆ = PiTensorProduct.map
      (Function.update (fun _ ↦ LinearMap.id) i (LieModule.toEnd k (𝔤 i) (V i) Y)) x := by
  rw [p.lie_eq_piTensorProduct, h, LieModule.piTensorProduct_single]

/-- Differentiate one tensor factor at a time. -/
@[simp]
theorem lie_tprod (X : L) (v : ∀ i, V i) :
    letI := p.lieRingModule V
    ⁅X, PiTensorProduct.tprod k v⁆ =
      ∑ i, PiTensorProduct.tprod k (Function.update v i ⁅p.lie X i, v i⁆) := by
  rw [p.lie_eq_piTensorProduct, LieModule.piTensorProduct_tprod]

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
  rw [p.lie_eq_piTensorProduct, p.lie_eq_piTensorProduct, MonoidHom.comp_apply,
    Representation.piExternalTensor_apply, LieModule.piTensorProduct_apply,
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

/-- An element of the compact group acts by the tensor product of the actions of its components. -/
theorem tensor_ρ_apply (g : K) (x : ⨂[k] i, V i) :
    letI := p.lieRingModule V
    letI := p.lieModule V
    (p.tensor M).ρ g x = PiTensorProduct.map (fun i ↦ (M i).ρ (p.compact g i)) x := by
  rw [tensor_ρ, MonoidHom.comp_apply, Representation.piExternalTensor_apply]

/-- An element of the compact group whose only nontrivial component is `h` in the factor `i` acts
by `h` in that factor of the tensor product. -/
theorem tensor_ρ_of_compact_eq_mulSingle {g : K} {i : ι} {h : G i}
    (hg : p.compact g = Pi.mulSingle i h) (x : ⨂[k] i, V i) :
    letI := p.lieRingModule V
    letI := p.lieModule V
    (p.tensor M).ρ g x =
      PiTensorProduct.map (Function.update (fun _ ↦ LinearMap.id) i ((M i).ρ h)) x := by
  rw [tensor_ρ, MonoidHom.comp_apply, hg, Representation.piExternalTensor_mulSingle]

/-- The action on a pure tensor is the tensor of the local actions. -/
@[simp]
theorem tensor_ρ_apply_tprod (g : K) (v : ∀ i, V i) :
    letI := p.lieRingModule V
    letI := p.lieModule V
    (p.tensor M).ρ g (PiTensorProduct.tprod k v) =
      PiTensorProduct.tprod k (fun i ↦ (M i).ρ (p.compact g i) (v i)) := by
  rw [tensor_ρ, MonoidHom.comp_apply, Representation.piExternalTensor_apply_tprod]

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
    rw [p.lie_eq_piTensorProduct, p.lie_eq_piTensorProduct]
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
    simp only [tensor_ρ, MonoidHom.comp_apply, Representation.piExternalTensor_eq_piTensorProduct]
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
  let := p.lieRingModule V
  let := p.lieModule V
  let := p.lieRingModule W
  let := p.lieModule W
  rw [← Hom.coe_toLieModuleHom, ← LieModuleHom.coe_toLinearMap, tensorHom_toLinearMap,
    PiTensorProduct.map_tprod]
  simp only [LieModuleHom.coe_toLinearMap, Hom.coe_toLieModuleHom]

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
  refine Hom.piTensorProduct_ext fun v ↦ ?_
  simp only [tensorHom_tprod, Hom.id_apply]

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
  refine Hom.piTensorProduct_ext fun v ↦ ?_
  simp only [Hom.comp_apply, tensorHom_tprod]

end ProductHom

end TauCeti.GKModule
