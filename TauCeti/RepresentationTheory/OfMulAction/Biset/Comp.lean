/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupAction.BisetProduct
public import TauCeti.RepresentationTheory.OfMulAction.Biset.Tensor

/-!
# Composing the functors attached to bisets

A `(G, H)`-biset `X` gives a functor `k[X] ⊗_{k[H]} -` from representations of `H` to
representations of `G` (`TauCeti.bisetTensorFunctor`). This file shows that the assignment is
compatible with composition: for a `(G, H)`-biset `X`, an `(H, L)`-biset `Y` and a representation
`V` of `L`,

`k[X] ⊗_{k[H]} (k[Y] ⊗_{k[L]} V) ≃ k[X ×_H Y] ⊗_{k[L]} V`, `[x] ⊗ ([y] ⊗ v) ↦ [⟦x, y⟧] ⊗ v`,

naturally in `V`, where `X ×_H Y` is the balanced product `TauCeti.BisetProduct H X Y`. This is
the associativity of the tensor product of bimodules, combined with the identification of
`k[X] ⊗_{k[H]} k[Y]` with `k[X ×_H Y]`. No finiteness is assumed.

Together with the fact that isomorphic bisets give isomorphic functors
(`TauCeti.bisetTensorFunctorCongr`), this turns an identity between composites of bisets into a
natural isomorphism between composites of functors such as induction, inflation, restriction and
coinvariants.

## Main definitions

* `Representation.bisetTensorCompEquiv`, `TauCeti.bisetTensorFunctorCompIso`: the
  isomorphism `k[X] ⊗_{k[H]} (k[Y] ⊗_{k[L]} V) ≃ k[X ×_H Y] ⊗_{k[L]} V`.

## References

* S. Bouc, *Biset functors for finite groups*, Lecture Notes in Math. **1990**, Springer, 2010,
  Chapters 1 and 2 (the functor attached to a biset, and its compatibility with the composition
  `X ×_H Y` of bisets).
-/

public noncomputable section

open CategoryTheory MonoidAlgebra MulOpposite
open scoped TensorProduct

universe w u v v' v'' x y

namespace Representation

variable {k G H L V : Type*} [CommRing k] [Monoid G] [Group H] [Group L] [AddCommGroup V]
  [Module k V]

/-! ### Composition of bisets -/

section Comp

variable (X : Type*) [MulAction Hᵐᵒᵖ X] (Y : Type*) [MulAction H Y] [MulAction Lᵐᵒᵖ Y]
  [SMulCommClass H Lᵐᵒᵖ Y] (ρ : Representation k L V)

/-- The map `k[X] ⊗_{k[H]} (k[Y] ⊗_{k[L]} V) → k[X ×_H Y] ⊗_{k[L]} V`,
`[x] ⊗ ([y] ⊗ v) ↦ [⟦x, y⟧] ⊗ v`. -/
private def bisetTensorCompHom :
    ((ρ.bisetTensor H Y).bisetTprod X).Coinvariants →ₗ[k]
      (ρ.bisetTprod (TauCeti.BisetProduct H X Y)).Coinvariants :=
  Coinvariants.lift _
    (TensorProduct.lift (Finsupp.linearCombination k (fun x ↦
        bisetTensorMapDomain ρ (TauCeti.BisetProduct.mk H x) fun _ _ ↦ by simp) ∘ₗ
      (coeffLinearEquiv k).toLinearMap)) fun h ↦ by
    ext x y v
    simp [← TauCeti.BisetProduct.mk_op_smul]

private theorem bisetTensorCompHom_mk (x : X) (y : Y) (r s : k) (v : V) :
    bisetTensorCompHom X Y ρ
        (Coinvariants.mk _ (single x r ⊗ₜ Coinvariants.mk (ρ.bisetTprod Y) (single y s ⊗ₜ v))) =
      Coinvariants.mk _ (single (TauCeti.BisetProduct.mk H x y) (r * s) ⊗ₜ v) := by
  simp [bisetTensorCompHom, ← map_smul, TensorProduct.smul_tmul']

/-- The map `k[X ×_H Y] ⊗_{k[L]} V → k[X] ⊗_{k[H]} (k[Y] ⊗_{k[L]} V)`,
`[⟦x, y⟧] ⊗ v ↦ [x] ⊗ ([y] ⊗ v)`. -/
private def bisetTensorCompInv :
    (ρ.bisetTprod (TauCeti.BisetProduct H X Y)).Coinvariants →ₗ[k]
      ((ρ.bisetTensor H Y).bisetTprod X).Coinvariants :=
  Coinvariants.lift _
    (TensorProduct.lift (Finsupp.linearCombination k (TauCeti.BisetProduct.lift
        (fun x y ↦ Coinvariants.mk _ ∘ₗ TensorProduct.mk k k[X] _ (single x 1) ∘ₗ
          Coinvariants.mk _ ∘ₗ TensorProduct.mk k k[Y] V (single y 1)) fun h x y ↦ by
          ext v
          simp) ∘ₗ
      (coeffLinearEquiv k).toLinearMap)) fun l ↦ by
    ext z v
    induction z using TauCeti.BisetProduct.ind with
    | h x y =>
      obtain ⟨y, rfl⟩ := MulAction.surjective (op l) y
      simp

private theorem bisetTensorCompInv_mk (x : X) (y : Y) (r : k) (v : V) :
    bisetTensorCompInv X Y ρ
        (Coinvariants.mk _ (single (TauCeti.BisetProduct.mk H x y) r ⊗ₜ v)) =
      Coinvariants.mk _ (single x r ⊗ₜ Coinvariants.mk (ρ.bisetTprod Y) (single y 1 ⊗ₜ v)) := by
  simp [bisetTensorCompInv, ← map_smul, TensorProduct.smul_tmul']

variable (G) [MulAction G X] [SMulCommClass G Hᵐᵒᵖ X]

/-- **Tensoring with permutation bimodules composes as bisets do**: for a `(G, H)`-biset `X`, an
`(H, L)`-biset `Y` and a representation `ρ` of `L` on `V`, the equivalence
`k[X] ⊗_{k[H]} (k[Y] ⊗_{k[L]} V) ≃ k[X ×_H Y] ⊗_{k[L]} V` of representations of `G`, by
`[x] ⊗ ([y] ⊗ v) ↦ [⟦x, y⟧] ⊗ v`. -/
def bisetTensorCompEquiv :
    ((ρ.bisetTensor H Y).bisetTensor G X).Equiv
      (ρ.bisetTensor G (TauCeti.BisetProduct H X Y)) :=
  .mk (.ofLinearMap (bisetTensorCompHom X Y ρ) (bisetTensorCompInv X Y ρ)
      (by
        ext z v
        induction z using TauCeti.BisetProduct.ind with
        | h x y => simp [bisetTensorCompHom_mk, bisetTensorCompInv_mk])
      (by
        ext x y v
        simp [bisetTensorCompHom_mk, bisetTensorCompInv_mk])) fun g ↦ by
    ext x y v
    simp [bisetTensorCompHom_mk]

variable {G X Y ρ}

/-- `Representation.bisetTensorCompEquiv` sends the generator `[x] ⊗ ([y] ⊗ v)` to
`[⟦x, y⟧] ⊗ v`. -/
@[simp]
theorem bisetTensorCompEquiv_mk (x : X) (y : Y) (r s : k) (v : V) :
    ρ.bisetTensorCompEquiv G X Y
        (Coinvariants.mk _ (single x r ⊗ₜ Coinvariants.mk (ρ.bisetTprod Y) (single y s ⊗ₜ v))) =
      Coinvariants.mk _ (single (TauCeti.BisetProduct.mk H x y) (r * s) ⊗ₜ v) :=
  bisetTensorCompHom_mk X Y ρ x y r s v

/-- The inverse of `Representation.bisetTensorCompEquiv` sends the generator `[⟦x, y⟧] ⊗ v` to
`[x] ⊗ ([y] ⊗ v)`. -/
@[simp]
theorem bisetTensorCompEquiv_symm_mk (x : X) (y : Y) (r : k) (v : V) :
    (ρ.bisetTensorCompEquiv G X Y).symm
        (Coinvariants.mk _ (single (TauCeti.BisetProduct.mk H x y) r ⊗ₜ v)) =
      Coinvariants.mk _ (single x r ⊗ₜ Coinvariants.mk (ρ.bisetTprod Y) (single y 1 ⊗ₜ v)) :=
  bisetTensorCompInv_mk X Y ρ x y r v

/-- The equivalence `Representation.bisetTensorCompEquiv` is natural in the representation
of `L`. -/
theorem bisetTensorCompEquiv_bisetTensor_apply {W : Type*} [AddCommGroup W] [Module k W]
    {σ : Representation k L W} (f : IntertwiningMap ρ σ)
    (z : ((ρ.bisetTensor H Y).bisetTprod X).Coinvariants) :
    σ.bisetTensorCompEquiv G X Y ((f.bisetTensor H Y).bisetTensor G X z) =
      f.bisetTensor G (TauCeti.BisetProduct H X Y) (ρ.bisetTensorCompEquiv G X Y z) := by
  suffices h : (σ.bisetTensorCompEquiv G X Y).toLinearMap ∘ₗ
      ((f.bisetTensor H Y).bisetTensor G X).toLinearMap =
        (f.bisetTensor G (TauCeti.BisetProduct H X Y)).toLinearMap ∘ₗ
          (ρ.bisetTensorCompEquiv G X Y).toLinearMap from LinearMap.congr_fun h z
  ext x y v
  simp

end Comp

end Representation

namespace TauCeti

variable (k : Type u) [CommRing k] (G : Type v) [Monoid G] {H : Type v'} [Group H] {L : Type v''}
  [Group L]

section Comp

variable (X : Type x) [MulAction Hᵐᵒᵖ X] [MulAction G X] [SMulCommClass G Hᵐᵒᵖ X]
  (Y : Type y) [MulAction H Y] [MulAction Lᵐᵒᵖ Y] [SMulCommClass H Lᵐᵒᵖ Y]

/-- **The functor of a composite of bisets is the composite of the functors**: for a
`(G, H)`-biset `X` and an `(H, L)`-biset `Y`, applying `k[Y] ⊗_{k[L]} -` and then
`k[X] ⊗_{k[H]} -` is naturally isomorphic to `k[X ×_H Y] ⊗_{k[L]} -`. -/
def bisetTensorFunctorCompIso :
    bisetTensorFunctor.{w} k H (L := L) Y ⋙ bisetTensorFunctor k G X ≅
      bisetTensorFunctor.{w} k G (BisetProduct H X Y) :=
  NatIso.ofComponents (fun M ↦ Rep.mkIso (M.ρ.bisetTensorCompEquiv G X Y)) fun f ↦ by
    ext z
    -- As in `TauCeti.bisetTensorFunctorCongr`, evaluating the naturality square at `z` unfolds it
    -- to the elementwise statement.
    exact Representation.bisetTensorCompEquiv_bisetTensor_apply f.hom z

variable {k G X Y}

/-- The components of `TauCeti.bisetTensorFunctorCompIso` are the equivalences
`Representation.bisetTensorCompEquiv`. -/
@[simp]
theorem _root_.Rep.bisetTensorFunctorCompIso_hom_app (M : Rep.{w} k L) :
    (bisetTensorFunctorCompIso (H := H) k G X Y).hom.app M =
      (Rep.mkIso (M.ρ.bisetTensorCompEquiv G X Y)).hom :=
  (rfl)

/-- The components of the inverse of `TauCeti.bisetTensorFunctorCompIso` are the inverses of the
equivalences `Representation.bisetTensorCompEquiv`. -/
@[simp]
theorem _root_.Rep.bisetTensorFunctorCompIso_inv_app (M : Rep.{w} k L) :
    (bisetTensorFunctorCompIso (H := H) k G X Y).inv.app M =
      (Rep.mkIso (M.ρ.bisetTensorCompEquiv G X Y)).inv :=
  (rfl)

end Comp

end TauCeti
