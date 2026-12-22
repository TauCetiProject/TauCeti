/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Equiv
public import TauCeti.Algebra.MonoidAlgebra.Basis
public import TauCeti.Algebra.MonoidAlgebra.TensorProduct
import TauCeti.RepresentationTheory.Finsupp

/-!
# Untwisting a regular tensor representation

Let `G` be a group, `k` a commutative semiring, and `S` a `k`-linear representation of `G`.  The
diagonal action on `k[G] ⊗ S` is equivalent to the action on the regular factor alone.  The
equivalence sends

`g ⊗ s ↦ g ⊗ g⁻¹s`.

This Hopf-module calculation is the structural input for proving that the conjugation module
`Hom_k(P, S)` is projective when `P` is finitely generated projective over a finite group algebra.
That projectivity, in turn, is needed in Swan's rational detection theorem for projective
`\mathbb Z_p[G]`-lattices.

For a finite group the regular representation is self-dual: a functional `f` on `k[G]`
corresponds to the element whose coefficient at `g` is `f g`. So is every free representation on
finitely many labels, summand by summand. This transports freeness over the group ring from a
representation to its dual without inverting the order of `G`: the dual of a free `ℤ[G]`-lattice
of rank `r` is again free of rank `r`.

## Main results

* `Representation.leftRegularTensorEquivTrivial`: untwists the diagonal action on
  `k[G] ⊗ S` to the action on the regular factor alone.
* `Representation.dualLeftRegularEquiv`: identifies the regular representation of a
  finite group with its dual.
* `Representation.dualFreeEquiv`: identifies the free representation of a finite group on
  finitely many labels with its dual, summand by summand.

## References

* J.-P. Serre, *Linear Representations of Finite Groups*, Part III, §14–16.
* R. G. Swan, *Induced representations and projective modules*, Ann. of Math. 71 (1960).
* OpenAI, [*Modularity of elliptic curves over imaginary quadratic fields*](
  https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Modularity-of-elliptic-curves-over-imaginary-quadratic-fields-October-4-2026/paper.pdf),
  proof of Proposition 4.2, p. 9, for the integral self-duality through the coefficient pairing.
-/

public section

open scoped MonoidAlgebra TensorProduct

noncomputable section

namespace Representation

universe u v w

variable {k : Type u} [CommSemiring k] {G : Type v} [Group G]
  {W : Type w} [AddCommMonoid W] [Module k W]

/-- The pointwise change of coordinates on finitely supported functions which sends the value at
`g` through `σ(g⁻¹)`.  Its inverse sends the value at `g` through `σ(g)`. -/
private def finsuppTwistEquiv (σ : Representation k G W) :
    (G →₀ W) ≃ₗ[k] (G →₀ W) :=
  LinearEquiv.ofLinearMap
    (Finsupp.lsum k fun g ↦ (Finsupp.lsingle g).comp (σ g⁻¹))
    (Finsupp.lsum k fun g ↦ (Finsupp.lsingle g).comp (σ g))
    (by
      ext g x h
      simp)
    (by
      ext g x h
      simp)

@[simp]
private theorem finsuppTwistEquiv_single (σ : Representation k G W) (g : G) (w : W) :
    finsuppTwistEquiv σ (Finsupp.single g w) = Finsupp.single g (σ g⁻¹ w) := by
  simp [finsuppTwistEquiv]

/-- The linear equivalence underlying regular-tensor untwisting. -/
private def leftRegularTensorLinearEquiv (σ : Representation k G W) :
    MonoidAlgebra k G ⊗[k] W ≃ₗ[k] MonoidAlgebra k G ⊗[k] W :=
  TauCeti.MonoidAlgebra.tensorEquivFinsupp k G W |>.trans <|
    (finsuppTwistEquiv σ).trans
      (TauCeti.MonoidAlgebra.tensorEquivFinsupp k G W).symm

@[simp]
private theorem leftRegularTensorLinearEquiv_single_tmul (σ : Representation k G W)
    (g : G) (r : k) (w : W) :
    leftRegularTensorLinearEquiv σ (MonoidAlgebra.single g r ⊗ₜ[k] w) =
      MonoidAlgebra.single g r ⊗ₜ[k] σ g⁻¹ w := by
  apply (TauCeti.MonoidAlgebra.tensorEquivFinsupp k G W).injective
  simp [leftRegularTensorLinearEquiv, TauCeti.MonoidAlgebra.tensorEquivFinsupp_single_tmul,
    finsuppTwistEquiv_single]

/-- **Untwisting the regular tensor factor.**  The diagonal action on `k[G] ⊗ S` is equivalent
to the action on the regular factor alone.  On pure tensors the equivalence is
`g ⊗ s ↦ g ⊗ g⁻¹s`.

No finiteness hypothesis on `G` or `S` is needed. -/
def leftRegularTensorEquivTrivial (σ : Representation k G W) :
    ((leftRegular k G).tprod σ).Equiv
      ((leftRegular k G).tprod (trivial k G W)) :=
  .mk
    (leftRegularTensorLinearEquiv σ)
    (fun h ↦ by
      ext g w
      simp [leftRegularTensorLinearEquiv_single_tmul,
        Representation.inv_self_apply])

/-- Untwisting sends `g ⊗ s` to `g ⊗ g⁻¹s`. -/
@[simp]
theorem leftRegularTensorEquivTrivial_apply_single_tmul (σ : Representation k G W)
    (g : G) (r : k) (w : W) :
    leftRegularTensorEquivTrivial σ (MonoidAlgebra.single g r ⊗ₜ[k] w) =
      MonoidAlgebra.single g r ⊗ₜ[k] σ g⁻¹ w := by
  exact leftRegularTensorLinearEquiv_single_tmul σ g r w

/-- The inverse of untwisting sends `g ⊗ s` to `g ⊗ gs`. -/
@[simp]
theorem leftRegularTensorEquivTrivial_symm_apply_single_tmul (σ : Representation k G W)
    (g : G) (r : k) (w : W) :
    (leftRegularTensorEquivTrivial σ).symm (MonoidAlgebra.single g r ⊗ₜ[k] w) =
      MonoidAlgebra.single g r ⊗ₜ[k] σ g w := by
  apply (leftRegularTensorEquivTrivial σ).injective
  simp [Representation.inv_self_apply]

section Finite

variable [Finite G]

open scoped Classical in
/-- **The regular representation is self-dual.** The coefficient pairing identifies the dual of
the left regular representation with the left regular representation. -/
def dualLeftRegularEquiv :
    (leftRegular k G).dual.Equiv (leftRegular k G) :=
  .mk (MonoidAlgebra.basis G k).toDualEquiv.symm fun g ↦ by
    ext f h
    simp [Module.Dual.coeff_basis_toDualEquiv_symm_apply,
      Module.Dual.transpose_apply, smul_eq_mul]

/-- Under regular self-duality, the coefficient at `g` is evaluation on the basis vector `g`. -/
@[simp]
theorem dualLeftRegularEquiv_apply_coeff (f : Module.Dual k (MonoidAlgebra k G)) (g : G) :
    (dualLeftRegularEquiv (k := k) (G := G) f).coeff g = f (MonoidAlgebra.single g 1) := by
  classical
  exact f.coeff_basis_toDualEquiv_symm_apply g

/-- The inverse of regular self-duality evaluates on the basis vector `g` as the coefficient
at `g`. -/
@[simp]
theorem dualLeftRegularEquiv_symm_apply_single (x : MonoidAlgebra k G) (g : G) :
    (dualLeftRegularEquiv (k := k) (G := G)).symm x (MonoidAlgebra.single g 1) = x.coeff g := by
  rw [← dualLeftRegularEquiv_apply_coeff, Representation.Equiv.apply_symm_apply]

variable (ι : Type*) [Finite ι]

/-- The linear isomorphism underlying `Representation.dualFreeEquiv`: a functional on
`ι →₀ k[G]` is the family of its restrictions to the summands, each identified with an element
of `k[G]` by the coefficient pairing. -/
private def dualFreeLinearEquiv :
    Module.Dual k (ι →₀ MonoidAlgebra k G) ≃ₗ[k] (ι →₀ MonoidAlgebra k G) :=
  (Finsupp.lsum k).symm ≪≫ₗ
    LinearEquiv.piCongrRight (fun _ ↦ (dualLeftRegularEquiv (k := k) (G := G)).toLinearEquiv) ≪≫ₗ
    (Finsupp.linearEquivFunOnFinite k (MonoidAlgebra k G) ι).symm

private theorem dualFreeLinearEquiv_apply_apply (f : Module.Dual k (ι →₀ MonoidAlgebra k G))
    (i : ι) :
    dualFreeLinearEquiv ι f i = dualLeftRegularEquiv (f ∘ₗ Finsupp.lsingle i) := by
  simp [dualFreeLinearEquiv, Representation.Equiv.toLinearEquiv_apply, Finsupp.lsum_symm_apply]

/-- **The free representation on finitely many labels is self-dual.** For a finite group `G` and
a finite set of labels `ι`, the dual of `ι →₀ k[G]` is identified with `ι →₀ k[G]` summand by
summand, through the coefficient pairing of `Representation.dualLeftRegularEquiv`. No inverse of
the order of `G` is needed. -/
def dualFreeEquiv : (free k G ι).dual.Equiv (free k G ι) :=
  .mk (dualFreeLinearEquiv ι) fun g ↦ by
    refine LinearMap.ext fun f ↦ Finsupp.ext fun i ↦ ?_
    have hf : (free k G ι).dual g f ∘ₗ Finsupp.lsingle i =
        (leftRegular k G).dual g (f ∘ₗ Finsupp.lsingle i) :=
      LinearMap.ext fun x ↦ by simp [dual_apply, Module.Dual.transpose_apply]
    simp only [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
      dualFreeLinearEquiv_apply_apply, finsupp_apply_apply, hf]
    exact IntertwiningMap.isIntertwining _ _
      (dualLeftRegularEquiv (k := k) (G := G)).toIntertwiningMap g _

/-- Under the self-duality of the free representation, the coefficient at `g` of the component
at `i` is evaluation on the generator `single i (single g 1)`. -/
@[simp]
theorem dualFreeEquiv_apply_coeff (f : Module.Dual k (ι →₀ MonoidAlgebra k G)) (i : ι) (g : G) :
    (dualFreeEquiv ι f i).coeff g = f (Finsupp.single i (MonoidAlgebra.single g 1)) := by
  rw [dualFreeEquiv, Representation.Equiv.mk_apply, dualFreeLinearEquiv_apply_apply,
    dualLeftRegularEquiv_apply_coeff, LinearMap.comp_apply, Finsupp.lsingle_apply]

/-- The inverse of the self-duality of the free representation evaluates on the generator
`single i (single g 1)` as the coefficient at `g` of the component at `i`. -/
@[simp]
theorem dualFreeEquiv_symm_apply_single (x : ι →₀ MonoidAlgebra k G) (i : ι) (g : G) :
    (dualFreeEquiv ι).symm x (Finsupp.single i (MonoidAlgebra.single g 1)) = (x i).coeff g := by
  rw [← dualFreeEquiv_apply_coeff, Representation.Equiv.apply_symm_apply]

end Finite

end Representation
