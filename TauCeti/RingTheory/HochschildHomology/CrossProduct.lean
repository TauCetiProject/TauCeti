/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialObject.HomologyCross
public import TauCeti.RingTheory.HochschildHomology.Shuffle
import TauCeti.Algebra.Homology.Monoidal.Homology.Kunneth.Basic

/-!
# The external product on Hochschild homology

Let `A` and `B` be associative unital algebras over a commutative ring `k`. The external product is
the `k`-bilinear map

`HHₚ(A) × HH_q(B) → HHₙ(A ⊗[k] B)`, for `p + q = n`,

which sends the classes of two cycles to the class of their shuffle product
(`TauCeti.hochschildShuffle`). It is defined without flatness assumptions. It is natural in both
algebras, associative, and graded commutative: the interchange `A ⊗[k] B ≃ B ⊗[k] A` sends `a × b`
to `(-1)^(p q) b × a`. The external product with the class of an element `a : A` in degree zero is
the map induced by `B → A ⊗[k] B`, `b ↦ a ⊗ b`, on coefficients and by the inclusion of `B` on
the other entries of chains.

For commutative `A`, composing with the map induced by the multiplication `A ⊗[k] A → A` gives the
product on the Hochschild homology of `A`.

## Main definitions

* `TauCeti.hochschildHomologyCross`: the external product.

## Main results

* `TauCeti.hochschildHomologyCross_homologyπ`: its value on classes of cycles.
* `TauCeti.hochschildHomologyMap_hochschildHomologyCross`: naturality in both algebras.
* `TauCeti.hochschildHomologyMap_assoc_hochschildHomologyCross`: associativity.
* `TauCeti.hochschildHomologyMap_comm_hochschildHomologyCross`: graded commutativity.
* `TauCeti.hochschildHomologyCross_hochschildHomologyZeroMk_left`,
  `TauCeti.hochschildHomologyCross_hochschildHomologyZeroMk_right`: the external product with
  classes of degree zero.

## References

* J.-L. Loday, *Cyclic Homology*, §4.2.
* C. A. Weibel, *An Introduction to Homological Algebra*, §9.4.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicTopology HomologicalComplex PiTensorProduct Opposite
open scoped TensorProduct Simplicial

namespace TauCeti

universe u

variable (k A B : Type u) [CommRing k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]

/-- **The external product on Hochschild homology** `HHₚ(A) × HH_q(B) → HHₙ(A ⊗[k] B)`, for
`p + q = n`: the class of the shuffle product of two cycles. -/
def hochschildHomologyCross (p q n : ℕ) (h : p + q = n) :
    hochschildHomology k A A p →ₗ[k] hochschildHomology k B B q →ₗ[k]
      hochschildHomology k (A ⊗[k] B) (A ⊗[k] B) n :=
  TensorProduct.curry (homologyCross (hochschildChainComplex k A A) (hochschildChainComplex k B B)
    p q n h ≫ homologyMap (hochschildShuffle k A B) n).hom

variable {k A B}

/-- The external product of the classes of two cycles is the class of their shuffle product. -/
theorem hochschildHomologyCross_homologyπ {p q n : ℕ} (h : p + q = n)
    (z : (hochschildChainComplex k A A).cycles p) (w : (hochschildChainComplex k B B).cycles q) :
    hochschildHomologyCross k A B p q n h ((hochschildChainComplex k A A).homologyπ p z)
        ((hochschildChainComplex k B B).homologyπ q w) =
      (hochschildChainComplex k (A ⊗[k] B) (A ⊗[k] B)).homologyπ n
        (cyclesMap (hochschildShuffle k A B) n
          (cyclesCross (hochschildChainComplex k A A) (hochschildChainComplex k B B) p q n h
            (z ⊗ₜ[k] w))) :=
  moduleCat_homologyMap_homologyCross_tmul _ _ p q n h (hochschildShuffle k A B) z w

/-- The morphism of homology induced by a morphism of simplicial modules. -/
private abbrev simplicialHomologyMap {X Y : SimplicialObject (ModuleCat.{u} k)} (f : X ⟶ Y)
    (n : ℕ) :=
  homologyMap ((alternatingFaceMapComplex (ModuleCat.{u} k)).map f) n

/-- The external product is the homology cross product of the Hochschild simplicial modules,
followed by the identification of their tensor product. -/
private theorem hochschildHomologyCross_eq {p q n : ℕ} (h : p + q = n)
    (a : hochschildHomology k A A p) (b : hochschildHomology k B B q) :
    hochschildHomologyCross k A B p q n h a b =
      (SimplicialObject.homologyCross (hochschildSimplicial k A A) (hochschildSimplicial k B B)
        p q n h ≫ simplicialHomologyMap (hochschildSimplicialTensorIso k A B).hom n).hom
          (a ⊗ₜ[k] b) := by
  have hs : homologyMap (hochschildShuffle k A B) n =
      homologyMap (SimplicialObject.shuffle _ _) n ≫
        simplicialHomologyMap (hochschildSimplicialTensorIso k A B).hom n := by
    rw [hochschildShuffle_def]
    exact homologyMap_comp _ _ _
  rw [hochschildHomologyCross, hs, SimplicialObject.homologyCross_def, Category.assoc]
  -- the two sides are the values of a curried map and of the map itself
  rfl

/-- The map induced by an algebra homomorphism, on the level of simplicial modules. -/
private theorem algHom_hochschildHomologyMap_eq (φ : A →ₐ[k] B) (n : ℕ) :
    φ.hochschildHomologyMap n = (simplicialHomologyMap (hochschildSimplicialMap φ φ.toLinearMap
      (map_mul φ) (fun x y ↦ map_mul φ y x)) n).hom := by
  rw [AlgHom.hochschildHomologyMap, hochschildHomologyMap_def, hochschildChainComplexMap_def]
  -- `TauCeti.hochschildChainComplex` is an alternating face map complex by definition
  rfl

/-- The image of an external product under the map induced by an algebra homomorphism out of
`A ⊗[k] B`, on the level of simplicial modules. -/
private theorem hochschildHomologyMap_hochschildHomologyCross_eq {C : Type u} [Ring C]
    [Algebra k C] (χ : A ⊗[k] B →ₐ[k] C) {p q n : ℕ} (h : p + q = n)
    (a : hochschildHomology k A A p) (b : hochschildHomology k B B q) :
    χ.hochschildHomologyMap n (hochschildHomologyCross k A B p q n h a b) =
      (SimplicialObject.homologyCross (hochschildSimplicial k A A) (hochschildSimplicial k B B)
        p q n h ≫ simplicialHomologyMap ((hochschildSimplicialTensorIso k A B).hom ≫
          hochschildSimplicialMap χ χ.toLinearMap (map_mul χ) (fun x y ↦ map_mul χ y x)) n).hom
          (a ⊗ₜ[k] b) := by
  rw [hochschildHomologyCross_eq, algHom_hochschildHomologyMap_eq, simplicialHomologyMap,
    simplicialHomologyMap, simplicialHomologyMap, Functor.map_comp, homologyMap_comp]
  -- the value of a composite is the composite of the values
  rfl

/-- **Naturality of the external product** in both algebras. -/
theorem hochschildHomologyMap_hochschildHomologyCross {A' B' : Type u} [Ring A'] [Algebra k A']
    [Ring B'] [Algebra k B'] (φ : A →ₐ[k] A') (ψ : B →ₐ[k] B') {p q n : ℕ} (h : p + q = n)
    (a : hochschildHomology k A A p) (b : hochschildHomology k B B q) :
    (Algebra.TensorProduct.map φ ψ).hochschildHomologyMap n
        (hochschildHomologyCross k A B p q n h a b) =
      hochschildHomologyCross k A' B' p q n h (φ.hochschildHomologyMap p a)
        (ψ.hochschildHomologyMap q b) := by
  rw [hochschildHomologyMap_hochschildHomologyCross_eq, hochschildHomologyCross_eq,
    algHom_hochschildHomologyMap_eq, algHom_hochschildHomologyMap_eq,
    ← hochschildSimplicialTensorIso_hom_naturality, simplicialHomologyMap, Functor.map_comp,
    homologyMap_comp, ← SimplicialObject.homologyCross_naturality_assoc]
  -- the value of a tensor product of maps at a pure tensor is the tensor product of the values
  rfl

variable (A B) in
/-- Associativity of the external product, on the level of simplicial modules. -/
private theorem homologyCross_assoc_aux (D : Type u) [Ring D] [Algebra k D]
    {p q r pq qr n : ℕ} (hpq : p + q = pq) (hqr : q + r = qr) (hn : pq + r = n)
    (hn' : p + qr = n) :
    (SimplicialObject.homologyCross (hochschildSimplicial k A A) (hochschildSimplicial k B B)
        p q pq hpq ≫ simplicialHomologyMap (hochschildSimplicialTensorIso k A B).hom pq) ▷ _ ≫
      SimplicialObject.homologyCross (hochschildSimplicial k (A ⊗[k] B) (A ⊗[k] B))
        (hochschildSimplicial k D D) pq r n hn ≫
          simplicialHomologyMap ((hochschildSimplicialTensorIso k (A ⊗[k] B) D).hom ≫
            hochschildSimplicialMap (Algebra.TensorProduct.assoc k k k A B D).toAlgHom
              (Algebra.TensorProduct.assoc k k k A B D).toAlgHom.toLinearMap
              (map_mul (Algebra.TensorProduct.assoc k k k A B D))
              (fun x y ↦ map_mul (Algebra.TensorProduct.assoc k k k A B D) y x)) n =
      (α_ _ _ _).hom ≫ _ ◁ (SimplicialObject.homologyCross (hochschildSimplicial k B B)
          (hochschildSimplicial k D D) q r qr hqr ≫
            simplicialHomologyMap (hochschildSimplicialTensorIso k B D).hom qr) ≫
        SimplicialObject.homologyCross (hochschildSimplicial k A A)
          (hochschildSimplicial k (B ⊗[k] D) (B ⊗[k] D)) p qr n hn' ≫
            simplicialHomologyMap (hochschildSimplicialTensorIso k A (B ⊗[k] D)).hom n := by
  have hΨ := SimplicialObject.homologyCross_naturality (hochschildSimplicialTensorIso k A B).hom
    (𝟙 (hochschildSimplicial k D D)) pq r n hn
  have hΨ' := SimplicialObject.homologyCross_naturality (𝟙 (hochschildSimplicial k A A))
    (hochschildSimplicialTensorIso k B D).hom p qr n hn'
  rw [CategoryTheory.Functor.map_id, homologyMap_id, tensorHom_id, tensorHom_id] at hΨ
  rw [CategoryTheory.Functor.map_id, homologyMap_id, id_tensorHom, id_tensorHom] at hΨ'
  have h := congrArg (simplicialHomologyMap · n)
    (hochschildSimplicialTensorIso_hom_comp_hochschildSimplicialMap_assoc (k := k) (A := A)
      (B := B) (D := D))
  simp only [simplicialHomologyMap, Functor.map_comp, homologyMap_comp] at h ⊢
  rw [comp_whiskerRight, Category.assoc, reassoc_of% hΨ, h, whiskerLeft_comp, Category.assoc,
    reassoc_of% hΨ', SimplicialObject.homologyCross_assoc_assoc (hn' := hn') (hqr := hqr)]

/-- **Associativity of the external product**: `(a × b) × d = a × (b × d)`, up to the associator of
the tensor product of algebras. -/
theorem hochschildHomologyMap_assoc_hochschildHomologyCross {D : Type u} [Ring D] [Algebra k D]
    {p q r pq qr n : ℕ} (hpq : p + q = pq) (hqr : q + r = qr) (hn : pq + r = n) (hn' : p + qr = n)
    (a : hochschildHomology k A A p) (b : hochschildHomology k B B q)
    (d : hochschildHomology k D D r) :
    (Algebra.TensorProduct.assoc k k k A B D).toAlgHom.hochschildHomologyMap n
        (hochschildHomologyCross k (A ⊗[k] B) D pq r n hn
          (hochschildHomologyCross k A B p q pq hpq a b) d) =
      hochschildHomologyCross k A (B ⊗[k] D) p qr n hn' a
        (hochschildHomologyCross k B D q r qr hqr b d) := by
  rw [hochschildHomologyMap_hochschildHomologyCross_eq, hochschildHomologyCross_eq (h := hpq),
    hochschildHomologyCross_eq (h := hn'), hochschildHomologyCross_eq (h := hqr)]
  -- the value of a composite is the composite of the values, and the associator of modules regroups
  -- pure tensors
  exact congr($(homologyCross_assoc_aux A B D hpq hqr hn hn').hom ((a ⊗ₜ[k] b) ⊗ₜ[k] d))

/-- **Graded commutativity of the external product**: the interchange `A ⊗[k] B ≃ B ⊗[k] A` sends
`a × b` to `(-1)^(p q) b × a`. -/
theorem hochschildHomologyMap_comm_hochschildHomologyCross {p q n : ℕ} (h : p + q = n)
    (a : hochschildHomology k A A p) (b : hochschildHomology k B B q) :
    (Algebra.TensorProduct.comm k A B).toAlgHom.hochschildHomologyMap n
        (hochschildHomologyCross k A B p q n h a b) =
      (-1 : ℤ) ^ (p * q) • hochschildHomologyCross k B A q p n (by omega) b a := by
  rw [hochschildHomologyMap_hochschildHomologyCross_eq, hochschildHomologyCross_eq,
    hochschildSimplicialTensorIso_hom_comp_hochschildSimplicialMap_comm, simplicialHomologyMap,
    Functor.map_comp, homologyMap_comp,
    SimplicialObject.homologyCross_comp_homologyMap_braiding_assoc, Preadditive.zsmul_comp,
    ModuleCat.hom_zsmul, LinearMap.smul_apply]
  -- the braiding of modules interchanges the factors of a pure tensor
  rfl

/-- The underlying chain of the product of two Hochschild cycles is the tensor product of their
underlying chains. -/
private theorem iCycles_cyclesCross_tmul {p q n : ℕ} (h : p + q = n)
    (z : (hochschildChainComplex k A A).cycles p) (w : (hochschildChainComplex k B B).cycles q) :
    (hochschildChainComplex k A A ⊗ hochschildChainComplex k B B).iCycles n
        (cyclesCross (hochschildChainComplex k A A) (hochschildChainComplex k B B) p q n h
          (z ⊗ₜ[k] w)) =
      ιTensorObj (hochschildChainComplex k A A) (hochschildChainComplex k B B) p q n h
        ((hochschildChainComplex k A A).iCycles p z ⊗ₜ[k]
          (hochschildChainComplex k B B).iCycles q w) :=
  -- a tensor product of maps is evaluated on a pure tensor factor by factor, by definition
  ConcreteCategory.congr_hom (cyclesCross_iCycles (hochschildChainComplex k A A)
    (hochschildChainComplex k B B) p q n h) (z ⊗ₜ[k] w)

/-- **The external product with a class of degree zero on the left** is the map induced by
`b ↦ a ⊗ b` on coefficients and by the inclusion of `B` on the other entries of chains. -/
theorem hochschildHomologyCross_hochschildHomologyZeroMk_left (a : A) {n : ℕ}
    (b : hochschildHomology k B B n) :
    hochschildHomologyCross k A B 0 n n (zero_add n) (hochschildHomologyZeroMk k A A a) b =
      hochschildHomologyMap (Algebra.TensorProduct.includeRight : B →ₐ[k] A ⊗[k] B)
        (TensorProduct.mk k A B a) (by simp) (by simp) n b := by
  obtain ⟨w, rfl⟩ := (hochschildChainComplex k B B).moduleCat_homologyπ_surjective n b
  rw [hochschildHomologyZeroMk_apply, hochschildHomologyCross_homologyπ,
    hochschildHomologyMap_homologyπ]
  refine congrArg _ ((hochschildChainComplex k _ _).moduleCat_iCycles_injective n ?_)
  rw [moduleCat_iCycles_cyclesMap_apply, moduleCat_iCycles_cyclesMap_apply]
  -- not rewrites, since the terms of the complexes are the modules of chains only by definition
  refine (congrArg _ ((iCycles_cyclesCross_tmul _ _ _).trans (congrArg
    (fun x : hochschildChains k A A 0 ↦ (ιTensorObj (hochschildChainComplex k A A)
      (hochschildChainComplex k B B) 0 n n (zero_add n)).hom
        (x ⊗ₜ[k] (hochschildChainComplex k B B).iCycles n w))
    ((iCycles_moduleCatCyclesMk _ _ _ _ _ _).trans
      (hochschildChainsZeroEquiv_symm_apply a))))).trans ?_
  exact (hochschildShuffle_f_zero_left_tmul _ _ _).trans
    (LinearMap.congr_fun (hochschildChainComplexMap_f_hom _ _ _ _ n) _).symm

/-- **The external product with a class of degree zero on the right** is the map induced by
`a ↦ a ⊗ b` on coefficients and by the inclusion of `A` on the other entries of chains. -/
theorem hochschildHomologyCross_hochschildHomologyZeroMk_right {n : ℕ}
    (a : hochschildHomology k A A n) (b : B) :
    hochschildHomologyCross k A B n 0 n (add_zero n) a (hochschildHomologyZeroMk k B B b) =
      hochschildHomologyMap (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] B)
        ((TensorProduct.mk k A B).flip b) (by simp) (by simp) n a := by
  obtain ⟨z, rfl⟩ := (hochschildChainComplex k A A).moduleCat_homologyπ_surjective n a
  rw [hochschildHomologyZeroMk_apply, hochschildHomologyCross_homologyπ,
    hochschildHomologyMap_homologyπ]
  refine congrArg _ ((hochschildChainComplex k _ _).moduleCat_iCycles_injective n ?_)
  rw [moduleCat_iCycles_cyclesMap_apply, moduleCat_iCycles_cyclesMap_apply]
  -- as in the previous proof, not rewrites
  refine (congrArg _ ((iCycles_cyclesCross_tmul _ _ _).trans (congrArg
    (fun y : hochschildChains k B B 0 ↦ (ιTensorObj (hochschildChainComplex k A A)
      (hochschildChainComplex k B B) n 0 n (add_zero n)).hom
        ((hochschildChainComplex k A A).iCycles n z ⊗ₜ[k] y))
    ((iCycles_moduleCatCyclesMk _ _ _ _ _ _).trans
      (hochschildChainsZeroEquiv_symm_apply b))))).trans ?_
  exact (hochschildShuffle_f_zero_right_tmul _ _ _).trans
    (LinearMap.congr_fun (hochschildChainComplexMap_f_hom _ _ _ _ n) _).symm

end TauCeti
