/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.PiTensorProduct.KoszulReindex
public import TauCeti.RepresentationTheory.Tensor.Induction.Basic

/-!
# The Koszul wreath-product action

The wreath product acts on the tensor power of an internally graded representation.
The base group acts in each slot and the symmetric group permutes the slots with Koszul
signs. This action preserves the total degree and commutes with the signed differential
whenever the differentials of the factors commute with the base action.

In the tensor resolution for the Evens norm, the Schreier factors act through the base
group and the permutation part comes from the action on the left cosets. A diagonal
tensor of a fixed, homogeneous vector of even degree is fixed by the wreath-product
action. Together with the signed differential, this gives the invariant diagonal
cocycles used for the norm in even degrees.

## References

* L. Evens, *A generalization of the transfer map in the cohomology of groups*,
  Trans. Amer. Math. Soc. **108** (1963), §§4–5.
-/

public section

open scoped TensorProduct

namespace Representation

open TauCeti

variable {R D M ι : Type*} [CommRing R] [Group D] [AddCommGroup M] [Module R M]
  [Fintype ι] [LinearOrder ι]
  (ρ : Representation R D M) (G : InternalGrading R M ℤ)

private noncomputable def koszulWreathTensorMap (a : WreathProduct D ι) :
    Module.End R (⨂[R] _ : ι, M) :=
  PiTensorProduct.map (fun j ↦ ρ (a.left j)) ∘ₗ
    PiTensorProduct.koszulReindex (fun _ : ι ↦ G) a.right

private theorem koszulWreathTensorMap_tprod (a : WreathProduct D ι) {p : ι → ℤ} {x : ι → M}
    (hx : ∀ i, x i ∈ G.piece (p i)) :
    koszulWreathTensorMap ρ G a (PiTensorProduct.tprod R x) =
      (((a.right.koszulSign p : ℤˣ) : ℤ) : R) •
        PiTensorProduct.tprod R (fun j ↦ ρ (a.left j) (x (a.right.symm j))) := by
  rw [koszulWreathTensorMap, LinearMap.comp_apply, PiTensorProduct.koszulReindex_tprod _ _ hx,
    map_smul, PiTensorProduct.map_tprod]

/-- The graded wreath-product action on a finite tensor power. The base acts in each slot
after the top permutation reindexes the slots with the Koszul sign. -/
noncomputable def koszulWreathTensor
    (hρ : ∀ g, LinearMap.IsHomogeneous (ρ g) G.piece G.piece 0) :
    Representation R (WreathProduct D ι) (⨂[R] _ : ι, M) where
  toFun := koszulWreathTensorMap ρ G
  map_one' := by
    apply PiTensorProduct.linearMap_ext_of_tprod_mem (fun _ : ι ↦ G)
    intro p x hx
    rw [koszulWreathTensorMap_tprod ρ G _ hx]
    have hsign : (1 : Equiv.Perm ι).koszulSign p = 1 :=
      _root_.Equiv.koszulSign_refl p
    simp [hsign]
    rfl
  map_mul' a b := by
    apply PiTensorProduct.linearMap_ext_of_tprod_mem (fun _ : ι ↦ G)
    intro p x hx
    have hb (j : ι) : ρ (b.left j) (x (b.right.symm j)) ∈ G.piece (p (b.right.symm j)) := by
      simpa only [add_zero] using (hρ _).map_mem (hx (b.right.symm j))
    have hsign : (a * b).right.koszulSign p = b.right.koszulSign p *
        a.right.koszulSign (fun j ↦ p (b.right.symm j)) :=
      _root_.Equiv.koszulSign_trans b.right a.right p
    rw [koszulWreathTensorMap_tprod ρ G _ hx, mul_apply_eq_comp,
      koszulWreathTensorMap_tprod ρ G _ hx, map_smul,
      koszulWreathTensorMap_tprod ρ G a hb, smul_smul, ← Int.cast_mul, ← Units.val_mul,
      hsign]
    congr 1
    apply congrArg (PiTensorProduct.tprod R)
    funext j
    simp [PermutationWreathProduct.mul_left]
    rfl

variable (hρ : ∀ g, LinearMap.IsHomogeneous (ρ g) G.piece G.piece 0)

/-- The base action on each factor follows the Koszul reindexing along the top permutation. -/
theorem koszulWreathTensor_apply (a : WreathProduct D ι) :
    ρ.koszulWreathTensor G hρ a =
      PiTensorProduct.map (fun j ↦ ρ (a.left j)) ∘ₗ
        PiTensorProduct.koszulReindex (fun _ : ι ↦ G) a.right :=
  (rfl)

/-- On a homogeneous pure tensor the Koszul wreath-product action is the usual
wreath-product action scaled by the sign of the top permutation. -/
theorem koszulWreathTensor_apply_tprod (a : WreathProduct D ι) {p : ι → ℤ} {x : ι → M}
    (hx : ∀ i, x i ∈ G.piece (p i)) :
    ρ.koszulWreathTensor G hρ a (PiTensorProduct.tprod R x) =
      (((a.right.koszulSign p : ℤˣ) : ℤ) : R) •
        ρ.wreathTensor ι a (PiTensorProduct.tprod R x) := by
  rw [wreathTensor_apply_tprod]
  exact koszulWreathTensorMap_tprod ρ G a hx

/-- An even-degree diagonal tensor of a fixed vector is invariant under the Koszul
wreath-product action. -/
theorem koszulWreathTensor_tprod_const_eq_self (a : WreathProduct D ι)
    {p : ℤ} (hp : Even p) {x : M} (hx : x ∈ G.piece p) (hfixed : ∀ g, ρ g x = x) :
    ρ.koszulWreathTensor G hρ a (PiTensorProduct.tprod R (fun _ : ι ↦ x)) =
      PiTensorProduct.tprod R (fun _ : ι ↦ x) := by
  rw [koszulWreathTensor_apply, LinearMap.comp_apply,
    PiTensorProduct.koszulReindex_tprod_of_even _ _ (fun _ ↦ hx) (fun _ ↦ hp),
    PiTensorProduct.map_tprod]
  simp [hfixed]

/-- The Koszul wreath-product action preserves the total tensor degree. -/
theorem isHomogeneous_koszulWreathTensor (a : WreathProduct D ι) :
    LinearMap.IsHomogeneous (ρ.koszulWreathTensor G hρ a)
      (PiTensorProduct.totalDegreePiece ι fun _ ↦ G.piece)
      (PiTensorProduct.totalDegreePiece ι fun _ ↦ G.piece) 0 := by
  have h := (PiTensorProduct.isHomogeneous_map fun j ↦ hρ (a.left j)).comp
    (PiTensorProduct.isHomogeneous_koszulReindex (fun _ : ι ↦ G) a.right)
  rw [koszulWreathTensor_apply]
  simpa only [Finset.sum_const_zero, add_zero] using h

/-- A degree-one differential commuting with the base action induces a signed tensor
differential commuting with the entire Koszul wreath-product action. -/
theorem signedDifferential_comp_koszulWreathTensor (a : WreathProduct D ι)
    {d : Module.End R M} (hd : LinearMap.IsHomogeneous d G.piece G.piece 1)
    (hcomm : ∀ g, d ∘ₗ ρ g = ρ g ∘ₗ d) :
    PiTensorProduct.signedDifferential (fun _ : ι ↦ G) (fun _ ↦ d) ∘ₗ ρ.koszulWreathTensor G hρ a =
      ρ.koszulWreathTensor G hρ a ∘ₗ
        PiTensorProduct.signedDifferential (fun _ : ι ↦ G) (fun _ ↦ d) := by
  rw [koszulWreathTensor_apply, ← LinearMap.comp_assoc,
    PiTensorProduct.signedDifferential_comp_map _ _ _ _ _ (fun j ↦ hρ (a.left j))
      (fun j ↦ hcomm (a.left j)), LinearMap.comp_assoc,
    ← PiTensorProduct.koszulReindex_comp_signedDifferential _ _ _ (fun _ ↦ hd),
    LinearMap.comp_assoc]

end Representation
