/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.TrivialF2.Basic
public import TauCeti.RepresentationTheory.Tensor.Pi.Prepend
import TauCeti.LinearAlgebra.PiTensorProduct.Basic

/-!
# Products of `𝔽₂`-valued maps on a tensor product of discrete representations

Let `X i` be finitely many discrete `ℤ`-representations of a topological group `H`. A family of
equivariant maps `f i : X i → 𝔽₂` to the trivial `𝔽₂` coefficients multiplies to a map
`⨂ i, X i → 𝔽₂`, `⊗ i, y i ↦ ∏ i, f i (y i)`, which is again equivariant
(`TauCeti.smoothPiTensorProductTrivialF2Mul`). Over `Fin (k + 1)`, it carries the prepending
pairing `TauCeti.smoothPiTensorProductConsPairing` to the multiplication of `𝔽₂`
(`TauCeti.smoothPiTensorProductTrivialF2Mul_hom_hom_consPairing`), so that classes of tensors split
into cup products by the prepending pairing are pushed forward to cup products in mod-two
cohomology.

## Main definitions

* `TauCeti.piTensorProductTrivialF2Mul`: the `ZMod 2`-valued product of a family of maps.
* `TauCeti.smoothPiTensorProductTrivialF2Mul`: the same product as a morphism of smooth discrete
  representations to the trivial `𝔽₂` coefficients.

## Main results

* `TauCeti.piTensorProductTrivialF2Mul_tprod` and
  `TauCeti.trivialF2Equiv_smoothPiTensorProductTrivialF2Mul_hom_hom_apply`: the values of the
  product map.
* `TauCeti.piTensorProductTrivialF2Mul_finConsEquiv`: the product over `Fin (k + 1)` of a tensor
  with a prepended first factor.
* `TauCeti.smoothPiTensorProductTrivialF2Mul_hom_hom_consPairing`: the product map carries the
  prepending pairing to the multiplication of `𝔽₂`.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti

universe u

-- Instance search would pick `AddCommGroup.toIntModule`, which is not the module structure that
-- the tensor products of discrete representations are formed with.
attribute [local instance 1100] DiscreteRep.module

variable {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

section Mul

variable {ι : Type} [Fintype ι] {X : ι → DiscreteRep.{0, u, u} ℤ H}
  (f : ∀ i, (toSmoothDiscrete ℤ H).obj (X i) ⟶ ⟨trivialF2 H, isSmoothDiscrete_trivialF2 H⟩)

/-- The `ZMod 2`-valued `ℤ`-linear map underlying `f i`. -/
private noncomputable def trivialF2ValueLinearMap (i : ι) : (X i).V →ₗ[ℤ] ZMod 2 where
  toFun x := trivialF2Equiv H ((f i).hom.hom x)
  map_add' x y := (congrArg (trivialF2Equiv H) (map_add (f i).hom.hom x y)).trans (map_add _ _ _)
  map_smul' r x := by
    refine (congrArg (trivialF2Equiv H) ((congrArg (f i).hom.hom (int_smul_eq_zsmul _ r x)).trans
      (map_zsmul (f i).hom.hom r x))).trans ?_
    exact (map_zsmul _ r _).trans (int_smul_eq_zsmul _ r _).symm

/-- **The product of `𝔽₂`-valued maps**, `⊗ i, y i ↦ ∏ i, f i (y i)`, as a `ZMod 2`-valued
linear map on the tensor product. -/
noncomputable def piTensorProductTrivialF2Mul : (⨂[ℤ] i, (X i).V) →ₗ[ℤ] ZMod 2 :=
  PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra ℤ ι (ZMod 2)).compLinearMap
    (trivialF2ValueLinearMap f))

omit [IsTopologicalGroup H] in
/-- On a pure tensor, the product of `𝔽₂`-valued maps multiplies their values. -/
@[simp]
theorem piTensorProductTrivialF2Mul_tprod (x : ∀ i, (X i).V) :
    piTensorProductTrivialF2Mul f (PiTensorProduct.tprod ℤ x) =
      ∏ i, trivialF2Equiv H ((f i).hom.hom (x i)) := by
  simp only [piTensorProductTrivialF2Mul, PiTensorProduct.lift.tprod,
    MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply, trivialF2ValueLinearMap,
    LinearMap.coe_mk, AddHom.coe_mk]

omit [IsTopologicalGroup H] in
/-- The product of `𝔽₂`-valued maps is invariant: each `f i` is equivariant and the action on
`𝔽₂` is trivial. -/
private theorem piTensorProductTrivialF2Mul_ρ (g : H) (z : ⨂[ℤ] i, (X i).V) :
    piTensorProductTrivialF2Mul f ((DiscreteRep.piTensorProduct X).ρ g z) =
      piTensorProductTrivialF2Mul f z := by
  have h : piTensorProductTrivialF2Mul f ∘ₗ PiTensorProduct.map (fun i ↦ (X i).ρ g) =
      piTensorProductTrivialF2Mul f := by
    refine PiTensorProduct.ext (MultilinearMap.ext fun x ↦ ?_)
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, PiTensorProduct.map_tprod,
      piTensorProductTrivialF2Mul_tprod]
    refine Finset.prod_congr rfl fun i _ ↦ congrArg (trivialF2Equiv H) ?_
    exact (TopRep.hom_comm_apply (f i).hom g (x i)).trans (trivialF2_ρ_apply_apply H g _)
  exact (congrArg _ (DiscreteRep.piTensorProduct_ρ_apply X g z)).trans (LinearMap.congr_fun h z)

/-- The product of `𝔽₂`-valued maps as an equivariant map to the trivial `𝔽₂` coefficients. -/
private noncomputable def discretePiTensorProductTrivialF2Mul :
    DiscreteRep.piTensorProduct X ⟶ DiscreteRep.trivialF2 H :=
  letI : Module ℤ (DiscreteRep.trivialF2 H).V := (DiscreteRep.trivialF2 H).module
  (((trivialF2Equiv H).symm.toIntLinearEquiv (modM := AddCommGroup.toIntModule (ZMod 2))
    (modM₂ := (DiscreteRep.trivialF2 H).module)).toLinearMap ∘ₗ
      piTensorProductTrivialF2Mul f).intertwiningMap_of_isIntertwiningMap _ _
    fun g z ↦ by
      have hρ : ∀ y, (DiscreteRep.trivialF2 H).ρ g y = y := trivialF2_ρ_apply_apply H g
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hρ]
      exact congrArg _ (piTensorProductTrivialF2Mul_ρ f g z)

/-- **The product of `𝔽₂`-valued maps** `⊗ i, y i ↦ ∏ i, f i (y i)`, as a morphism of smooth
discrete representations from the tensor product to the trivial `𝔽₂` coefficients. Its values are
given by `TauCeti.trivialF2Equiv_smoothPiTensorProductTrivialF2Mul_hom_hom_apply`. -/
noncomputable def smoothPiTensorProductTrivialF2Mul :
    (toSmoothDiscrete ℤ H).obj (DiscreteRep.piTensorProduct X) ⟶
      ⟨trivialF2 H, isSmoothDiscrete_trivialF2 H⟩ :=
  (toSmoothDiscrete ℤ H).map (discretePiTensorProductTrivialF2Mul f)

/-- The underlying value in `ZMod 2` of the product morphism is the product map. -/
@[simp]
theorem trivialF2Equiv_smoothPiTensorProductTrivialF2Mul_hom_hom_apply (z : ⨂[ℤ] i, (X i).V) :
    trivialF2Equiv H ((smoothPiTensorProductTrivialF2Mul f).hom.hom z) =
      piTensorProductTrivialF2Mul f z :=
  (trivialF2Equiv H).apply_symm_apply _

end Mul

section Cons

variable {k : ℕ} {X : Fin (k + 1) → DiscreteRep.{0, u, u} ℤ H}
  (f : ∀ i, (toSmoothDiscrete ℤ H).obj (X i) ⟶ ⟨trivialF2 H, isSmoothDiscrete_trivialF2 H⟩)

omit [IsTopologicalGroup H] in
/-- The product over `Fin (k + 1)` of a tensor with a prepended first factor is the value of the
first map times the product over the remaining factors. -/
theorem piTensorProductTrivialF2Mul_finConsEquiv (a : (X 0).V)
    (b : ⨂[ℤ] j : Fin k, (X j.succ).V) :
    piTensorProductTrivialF2Mul f (PiTensorProduct.finConsEquiv ℤ (fun i ↦ (X i).V) (a ⊗ₜ b)) =
      trivialF2Equiv H ((f 0).hom.hom a) *
        piTensorProductTrivialF2Mul (fun j : Fin k ↦ f j.succ) b := by
  induction b using PiTensorProduct.induction_on_int with
  | tprod x =>
    rw [PiTensorProduct.finConsEquiv_tmul, piTensorProductTrivialF2Mul_tprod,
      piTensorProductTrivialF2Mul_tprod, Fin.prod_univ_succ, Fin.cons_zero]
    simp only [Fin.cons_succ]
  | add b b' hb hb' => rw [TensorProduct.tmul_add, map_add, map_add, hb, hb', map_add, mul_add]
  | neg b hb => rw [TensorProduct.tmul_neg, map_neg, map_neg, hb, map_neg, mul_neg]

/-- **The product map carries the prepending pairing to the multiplication of `𝔽₂`.** -/
theorem smoothPiTensorProductTrivialF2Mul_hom_hom_consPairing
    (a : ((toSmoothDiscrete ℤ H).obj (X 0)).obj.V)
    (b : ((toSmoothDiscrete ℤ H).obj
      (DiscreteRep.piTensorProduct fun j : Fin k ↦ X j.succ)).obj.V) :
    (smoothPiTensorProductTrivialF2Mul f).hom.hom ((smoothPiTensorProductConsPairing X).bil a b) =
      (trivialF2TopPairing H).bil ((f 0).hom.hom a)
        ((smoothPiTensorProductTrivialF2Mul fun j : Fin k ↦ f j.succ).hom.hom b) := by
  apply (trivialF2Equiv H).injective
  refine (trivialF2Equiv_smoothPiTensorProductTrivialF2Mul_hom_hom_apply f _).trans ?_
  refine (congrArg _ (smoothPiTensorProductConsPairing_bil_apply X a b)).trans ?_
  refine (piTensorProductTrivialF2Mul_finConsEquiv f a b).trans ?_
  rw [trivialF2TopPairing_bil_apply, AddEquiv.apply_symm_apply]
  exact congrArg _ (trivialF2Equiv_smoothPiTensorProductTrivialF2Mul_hom_hom_apply _ b).symm

end Cons

end TauCeti
