/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.Product.Pi.Factor
public import TauCeti.RepresentationTheory.HeckeAlgebra.HeckeRing
public import TauCeti.RepresentationTheory.HeckeAlgebra.Spherical.Character
public import TauCeti.RingTheory.PiTensorProduct.Equiv
import TauCeti.RepresentationTheory.HeckeOperator.Pullback

/-!
# Hecke functions on a finite product of groups

Let `K i` be a subgroup of a group `G i`, for `i` in a finite type, such that `G i` commensurates
`K i`. Let `A` be a commutative ring. The algebra of Hecke functions of `(∏ G i, ∏ K i)` is the
tensor product of the algebras of Hecke functions of the pairs `(G i, K i)`: a tensor `⨂ f i`
corresponds to the function `x ↦ ∏ f i (x i)`. Hence it is commutative exactly when all the factors
are, and its characters are the products of characters of the factors.

If the algebras of the factors act on the vectors of a representation of `∏ G i` that are fixed by
`∏ K i` through characters `χ i`, then the algebra of the product acts on them through the product
of the `χ i`. No decomposition of the representation as a tensor product is used.

The tensor product decomposition and the inclusions of the factors are those of the double-coset
Hecke rings, `HeckeCosetModule.piTensorTopAlgEquiv` and `HeckeCosetModule.mulSingleAlgHom`, in terms
of functions.

## Main definitions

* `Subgroup.HeckeFunctionAlgebra.piTensorAlgEquiv`: the isomorphism of the tensor product with the
  algebra of the product.
* `Subgroup.HeckeFunctionAlgebra.mulSingleAlgHom`: the algebra of a factor, in that of the product.
* `Subgroup.HeckeFunctionAlgebra.piCharacter`: the product of characters of the factors.

## Main results

* `Subgroup.HeckeFunctionAlgebra.toHeckeRingAlgEquiv_piTensorAlgEquiv`,
  `Subgroup.HeckeFunctionAlgebra.toHeckeRingAlgEquiv_mulSingleAlgHom`: the decomposition and the
  algebra of a factor in terms of the double-coset Hecke rings.
* `Subgroup.HeckeFunctionAlgebra.isMulCommutative_pi_iff`: the algebra of the product is commutative
  exactly when those of the factors are.
* `Subgroup.HeckeFunctionAlgebra.piCharacter_comp_mulSingleAlgHom`: every character of the algebra
  of the product is the product of its restrictions to the factors.
* `Representation.heckeOp_mulSingleAlgHom`: the action of the algebra of a factor.
* `Representation.hasSphericalCharacter_piCharacter_iff`,
  `Representation.hasSphericalCharacter_piCharacter`: the spherical character of a representation of
  the product is the product of those of its restrictions to the factors.

## References

* D. Flath, *Decomposition of representations into tensor products*, in *Automorphic forms,
  representations and L-functions*, Proc. Sympos. Pure Math. **33**, Part 1 (1979), 179–183.
-/

public section

open Representation Subgroup
open scoped TensorProduct HeckeCosetModule

variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)] {K : ∀ i, Subgroup (G i)}

namespace Subgroup.HeckeFunctionAlgebra

section Tensor

variable [Fintype ι] (K) (A : Type*) [CommRing A]
  [∀ i, IsHeckeTriple (⊤ : Submonoid (G i)) (K i) (K i)]

/-- **Hecke functions on a finite product are the tensor product of the Hecke functions on the
factors.** The tensor `⨂ f i` corresponds to the function `x ↦ ∏ f i (x i)`
(`piTensorAlgEquiv_tprod_apply`). -/
noncomputable def piTensorAlgEquiv :
    (⨂[A] i, (K i).HeckeFunctionAlgebra A) ≃ₐ[A]
      (Subgroup.pi Set.univ K).HeckeFunctionAlgebra A :=
  ((PiTensorProduct.congrAlgEquiv fun i ↦ toHeckeRingAlgEquiv (K i) A).trans
    (HeckeCosetModule.piTensorTopAlgEquiv A)).trans (toHeckeRingAlgEquiv _ A).symm

variable {K A}

/-- The comparison with the double-coset Hecke rings carries `piTensorAlgEquiv` to
`HeckeCosetModule.piTensorTopAlgEquiv`. -/
theorem toHeckeRingAlgEquiv_piTensorAlgEquiv (t : ⨂[A] i, (K i).HeckeFunctionAlgebra A) :
    toHeckeRingAlgEquiv _ A (piTensorAlgEquiv K A t) = HeckeCosetModule.piTensorTopAlgEquiv A
      (PiTensorProduct.congrAlgEquiv (fun i ↦ toHeckeRingAlgEquiv (K i) A) t) := by
  simp [piTensorAlgEquiv]

/-- The function which corresponds to `⨂ f i` has the value `∏ f i (x i)` at `x`. -/
@[simp]
theorem piTensorAlgEquiv_tprod_apply (f : ∀ i, (K i).HeckeFunctionAlgebra A) (x : ∀ i, G i) :
    piTensorAlgEquiv K A (⨂ₜ[A] i, f i) x = ∏ i, f i (x i) := by
  simp [piTensorAlgEquiv]

/-- The tensor of the indicators of `K i g_i K i` corresponds to the indicator of the double coset
of `g`. -/
@[simp]
theorem piTensorAlgEquiv_tprod_indicatorDoubleCoset (g : ∀ i, G i) :
    piTensorAlgEquiv K A (⨂ₜ[A] i, indicatorDoubleCoset (K i) A (g i)) =
      indicatorDoubleCoset (Subgroup.pi Set.univ K) A g := by
  simp [piTensorAlgEquiv]

variable [DecidableEq ι]

variable (K A) in
/-- **The algebra of Hecke functions of a factor maps to that of a finite product**: `f` goes to the
function with the value `f (x i)` at `x` if `x j ∈ K j` for all `j ≠ i`, and `0` otherwise. This is
`HeckeCosetModule.mulSingleAlgHom`, in terms of functions. -/
noncomputable def mulSingleAlgHom (i : ι) :
    (K i).HeckeFunctionAlgebra A →ₐ[A] (Subgroup.pi Set.univ K).HeckeFunctionAlgebra A :=
  (toHeckeRingAlgEquiv _ A).symm.toAlgHom.comp
    ((HeckeCosetModule.mulSingleAlgHom A i).comp (toHeckeRingAlgEquiv (K i) A).toAlgHom)

/-- The comparison with the double-coset Hecke rings carries `mulSingleAlgHom` to
`HeckeCosetModule.mulSingleAlgHom`. -/
theorem toHeckeRingAlgEquiv_mulSingleAlgHom (i : ι) (f : (K i).HeckeFunctionAlgebra A) :
    toHeckeRingAlgEquiv _ A (mulSingleAlgHom K A i f) =
      HeckeCosetModule.mulSingleAlgHom A i (toHeckeRingAlgEquiv (K i) A f) := by
  simp [mulSingleAlgHom]

/-- `mulSingleAlgHom K A i f` corresponds to the tensor with `f` at `i` and `1` elsewhere. -/
theorem mulSingleAlgHom_eq_piTensorAlgEquiv (i : ι) (f : (K i).HeckeFunctionAlgebra A) :
    mulSingleAlgHom K A i f = piTensorAlgEquiv K A (⨂ₜ[A] j,
      (Pi.mulSingle i f : ∀ j, (K j).HeckeFunctionAlgebra A) j) := by
  apply (toHeckeRingAlgEquiv _ A).injective
  rw [toHeckeRingAlgEquiv_mulSingleAlgHom, HeckeCosetModule.mulSingleAlgHom_eq_piTensorTopAlgEquiv]
  simp only [toHeckeRingAlgEquiv_piTensorAlgEquiv, PiTensorProduct.congrAlgEquiv_tprod,
    Pi.apply_mulSingle (fun j ↦ toHeckeRingAlgEquiv (K j) A) fun _ ↦ map_one _]

/-- The value of `mulSingleAlgHom K A i f` at `x` is `f (x i)`, if `x j ∈ K j` for all `j ≠ i`. -/
@[simp]
theorem mulSingleAlgHom_apply_of_mem (i : ι) (f : (K i).HeckeFunctionAlgebra A) {x : ∀ i, G i}
    (hx : ∀ j ≠ i, x j ∈ K j) : mulSingleAlgHom K A i f x = f (x i) := by
  rw [← toHeckeRingAlgEquiv_apply_mk, toHeckeRingAlgEquiv_mulSingleAlgHom,
    HeckeCosetModule.mulSingleAlgHom_apply_mk_of_mem A i _ hx, toHeckeRingAlgEquiv_apply_mk]

/-- The value of `mulSingleAlgHom K A i f` at `x` is `0`, if `x j ∉ K j` for some `j ≠ i`. -/
@[simp]
theorem mulSingleAlgHom_apply_of_notMem (i : ι) (f : (K i).HeckeFunctionAlgebra A) {x : ∀ i, G i}
    (hx : ∃ j ≠ i, x j ∉ K j) : mulSingleAlgHom K A i f x = 0 := by
  rw [← toHeckeRingAlgEquiv_apply_mk, toHeckeRingAlgEquiv_mulSingleAlgHom,
    HeckeCosetModule.mulSingleAlgHom_apply_mk_of_notMem A i _ hx]

/-- The value of `mulSingleAlgHom K A i f` at `Pi.mulSingle i x` is `f x`. -/
@[simp]
theorem mulSingleAlgHom_apply_mulSingle (i : ι) (f : (K i).HeckeFunctionAlgebra A) (x : G i) :
    mulSingleAlgHom K A i f (Pi.mulSingle i x) = f x := by
  rw [← toHeckeRingAlgEquiv_apply_mk, toHeckeRingAlgEquiv_mulSingleAlgHom,
    HeckeCosetModule.mulSingleAlgHom_apply_mk_mulSingle, toHeckeRingAlgEquiv_apply_mk]

/-- `mulSingleAlgHom K A i` sends the indicator of `K i g K i` to that of the double coset of
`Pi.mulSingle i g`. -/
@[simp]
theorem mulSingleAlgHom_indicatorDoubleCoset (i : ι) (g : G i) :
    mulSingleAlgHom K A i (indicatorDoubleCoset (K i) A g) =
      indicatorDoubleCoset (Subgroup.pi Set.univ K) A (Pi.mulSingle i g) := by
  apply (toHeckeRingAlgEquiv _ A).injective
  rw [toHeckeRingAlgEquiv_mulSingleAlgHom, toHeckeRingAlgEquiv_indicatorDoubleCoset,
    toHeckeRingAlgEquiv_indicatorDoubleCoset, HeckeCosetModule.mulSingleAlgHom_single_mk]

/-- The algebra of Hecke functions of a factor embeds in that of the product. -/
theorem mulSingleAlgHom_injective (i : ι) : Function.Injective (mulSingleAlgHom K A i) :=
  .of_comp (f := toHeckeRingAlgEquiv _ A) <| by
    simpa only [Function.comp_def, toHeckeRingAlgEquiv_mulSingleAlgHom] using
      (HeckeCosetModule.mulSingleAlgHom_injective A i).comp (toHeckeRingAlgEquiv (K i) A).injective

/-- Two homomorphisms from the algebra of Hecke functions of a finite product are equal if they
agree on the algebras of the factors. -/
@[ext high]
theorem algHom_ext_mulSingle {S : Type*} [Semiring S] [Algebra A S]
    ⦃f g : (Subgroup.pi Set.univ K).HeckeFunctionAlgebra A →ₐ[A] S⦄
    (h : ∀ i, f.comp (mulSingleAlgHom K A i) = g.comp (mulSingleAlgHom K A i)) : f = g := by
  have key : f.comp (piTensorAlgEquiv K A).toAlgHom = g.comp (piTensorAlgEquiv K A).toAlgHom := by
    refine PiTensorProduct.algHom_ext fun i ↦ AlgHom.ext fun a ↦ ?_
    simpa [mulSingleAlgHom_eq_piTensorAlgEquiv, MonoidHom.mulSingle_apply] using congr($(h i) a)
  ext x
  simpa using congr($key ((piTensorAlgEquiv K A).symm x))

end Tensor

/-- **The algebra of Hecke functions of a finite product is commutative** exactly when those of the
factors are. -/
theorem isMulCommutative_pi_iff [Finite ι] {A : Type*} [CommRing A]
    [∀ i, IsHeckeTriple (⊤ : Submonoid (G i)) (K i) (K i)] :
    IsMulCommutative ((Subgroup.pi Set.univ K).HeckeFunctionAlgebra A) ↔
      ∀ i, IsMulCommutative ((K i).HeckeFunctionAlgebra A) := by
  classical
  cases nonempty_fintype ι
  refine ⟨fun h i ↦ .of_comm fun f f' ↦ mulSingleAlgHom_injective (K := K) i <| by
    rw [map_mul, map_mul, mul_comm'], fun h ↦ ?_⟩
  rw [(toHeckeRingAlgEquiv _ A).toMulEquiv.isMulCommutative, isMulCommutative_iff]
  refine HeckeCosetModule.mul_comm_top_pi A fun i ↦ isMulCommutative_iff.1 ?_
  exact (toHeckeRingAlgEquiv (K i) A).toMulEquiv.isMulCommutative.1 (h i)

section Character

variable [Fintype ι] {A : Type*} [CommRing A]
  [∀ i, IsHeckeTriple (⊤ : Submonoid (G i)) (K i) (K i)]

/-- **The product of characters** of the algebras of Hecke functions of the factors, a character of
the algebra of the product. Its value at `x ↦ ∏ f i (x i)` is `∏ χ i (f i)`
(`piCharacter_apply_of_forall_apply_eq_prod`). -/
noncomputable def piCharacter (χ : ∀ i, (K i).HeckeFunctionAlgebra A →ₐ[A] A) :
    (Subgroup.pi Set.univ K).HeckeFunctionAlgebra A →ₐ[A] A :=
  (PiTensorProduct.productMap χ).comp (piTensorAlgEquiv K A).symm.toAlgHom

variable (χ : ∀ i, (K i).HeckeFunctionAlgebra A →ₐ[A] A)

/-- The value of `piCharacter χ` at the function which corresponds to `⨂ f i` is `∏ χ i (f i)`. -/
@[simp]
theorem piCharacter_piTensorAlgEquiv_tprod (f : ∀ i, (K i).HeckeFunctionAlgebra A) :
    piCharacter χ (piTensorAlgEquiv K A (⨂ₜ[A] i, f i)) = ∏ i, χ i (f i) := by
  simp [piCharacter]

/-- The value of `piCharacter χ` at the function `x ↦ ∏ f i (x i)` is `∏ χ i (f i)`. -/
theorem piCharacter_apply_of_forall_apply_eq_prod
    {F : (Subgroup.pi Set.univ K).HeckeFunctionAlgebra A} (f : ∀ i, (K i).HeckeFunctionAlgebra A)
    (hF : ∀ x, F x = ∏ i, f i (x i)) : piCharacter χ F = ∏ i, χ i (f i) := by
  rw [← piCharacter_piTensorAlgEquiv_tprod]
  congr 1
  ext x
  rw [hF, piTensorAlgEquiv_tprod_apply]

/-- The value of `piCharacter χ` at the indicator of the double coset of `g` is the product of the
values of the `χ i` at the indicators of `K i g_i K i`. -/
@[simp]
theorem piCharacter_indicatorDoubleCoset (g : ∀ i, G i) :
    piCharacter χ (indicatorDoubleCoset (Subgroup.pi Set.univ K) A g) =
      ∏ i, χ i (indicatorDoubleCoset (K i) A (g i)) := by
  rw [← piTensorAlgEquiv_tprod_indicatorDoubleCoset, piCharacter_piTensorAlgEquiv_tprod]

/-- `piCharacter χ` restricts to `χ i` on the algebra of the factor at `i`. -/
@[simp]
theorem piCharacter_mulSingleAlgHom [DecidableEq ι] (i : ι) (f : (K i).HeckeFunctionAlgebra A) :
    piCharacter χ (mulSingleAlgHom K A i f) = χ i f := by
  rw [mulSingleAlgHom_eq_piTensorAlgEquiv, piCharacter_piTensorAlgEquiv_tprod,
    Finset.prod_eq_single i (fun j _ hj ↦ ?_) (by simp), Pi.mulSingle_eq_same]
  rw [Pi.mulSingle_eq_of_ne hj, map_one]

/-- **Every character of the algebra of Hecke functions of a finite product** is the product of its
restrictions to the algebras of the factors. -/
@[simp]
theorem piCharacter_comp_mulSingleAlgHom [DecidableEq ι]
    (Χ : (Subgroup.pi Set.univ K).HeckeFunctionAlgebra A →ₐ[A] A) :
    piCharacter (fun i ↦ Χ.comp (mulSingleAlgHom K A i)) = Χ :=
  algHom_ext_mulSingle fun i ↦ AlgHom.ext fun f ↦ by simp

end Character

end Subgroup.HeckeFunctionAlgebra

namespace Representation

open Subgroup.HeckeFunctionAlgebra

variable [DecidableEq ι] {A : Type*} [CommRing A] {V : Type*} [AddCommMonoid V] [Module A V]
  (π : Representation A (∀ i, G i) V)

variable [Fintype ι] [∀ i, IsHeckeTriple (⊤ : Submonoid (G i)) (K i) (K i)]

/-- **The action of the algebra of a factor.** On a vector fixed by `∏ K i`, the function
`mulSingleAlgHom K A i f` acts through `π` as `f` acts through the restriction of `π` to `G i`. -/
theorem heckeOp_mulSingleAlgHom (i : ι) (f : (K i).HeckeFunctionAlgebra A) {v : V}
    (hv : v ∈ weightSpace (π.comp (Subgroup.pi Set.univ K).subtype) 1) :
    π.heckeOp (Subgroup.pi Set.univ K) (mulSingleAlgHom K A i f) v =
      heckeOp (π.comp (MonoidHom.mulSingle G i)) (K i) f v := by
  have hK : (Subgroup.pi Set.univ K).comap (MonoidHom.mulSingle G i) = K i := by
    ext x
    simp [Subgroup.mem_comap]
  have hf : mulSingleAlgHom K A i f ∘ MonoidHom.mulSingle G i = f :=
    funext (mulSingleAlgHom_apply_mulSingle i f)
  have h := heckeOperator_comp_apply_of_forall_mem_range (f := mulSingleAlgHom K A i f)
    (MonoidHom.mulSingle G i) (fun x hx ↦ ⟨x i, QuotientGroup.eq.2 fun j _ ↦ ?_⟩)
    (fun x _ hk ↦ (mulSingleAlgHom K A i f).isHeckeFunction.mul_right x hk) hv
  · rw [hK, hf, heckeOperator_apply_eq_heckeOp _ f.isHeckeFunction.finite_support,
      heckeOperator_apply_eq_heckeOp _ (isHeckeFunction _).finite_support] at h
    exact h.symm
  · by_cases hj : j = i
    · subst hj
      simp
    · by_contra hxj
      exact hx (mulSingleAlgHom_apply_of_notMem i f ⟨j, hj, by simpa [hj] using hxj⟩)

/-- The algebra of Hecke functions of `(∏ G i, ∏ K i)` acts through the product of the characters
`χ i` on the vectors fixed by `∏ K i` exactly when these are not all zero and, for every `i`, the
algebra of `(G i, K i)` acts on them through `χ i`. -/
theorem hasSphericalCharacter_piCharacter_iff {χ : ∀ i, (K i).HeckeFunctionAlgebra A →ₐ[A] A} :
    π.HasSphericalCharacter (Subgroup.pi Set.univ K) (piCharacter χ) ↔
      Nontrivial (weightSpace (π.comp (Subgroup.pi Set.univ K).subtype) 1) ∧
        ∀ (i) (f : (K i).HeckeFunctionAlgebra A),
          ∀ v ∈ weightSpace (π.comp (Subgroup.pi Set.univ K).subtype) 1,
            heckeOp (π.comp (MonoidHom.mulSingle G i)) (K i) f v = χ i f • v := by
  rw [hasSphericalCharacter_iff]
  refine and_congr_right fun _ ↦ ⟨fun h i f v hv ↦ ?_, fun h ↦ ?_⟩
  · rw [← π.heckeOp_mulSingleAlgHom i f hv, h _ v hv, piCharacter_mulSingleAlgHom]
  -- the action on the fixed vectors and the character are homomorphisms of algebras, so that it
  -- suffices to compare them on the factors
  have key : π.heckeAction (Subgroup.pi Set.univ K) =
      (Algebra.ofId A (Module.End A _)).comp (piCharacter χ) :=
    algHom_ext_mulSingle fun i ↦ AlgHom.ext fun f ↦ LinearMap.ext fun v ↦ Subtype.ext <| by
      simp [π.heckeOp_mulSingleAlgHom i f v.property, h i f v v.property, Algebra.ofId_apply]
  intro F v hv
  simpa [Algebra.ofId_apply] using congrArg Subtype.val (congr($key F ⟨v, hv⟩))

/-- **The spherical character of a representation of a finite product** is the product of the
spherical characters of its restrictions to the factors, if `∏ K i` fixes a nonzero vector. -/
theorem hasSphericalCharacter_piCharacter {χ : ∀ i, (K i).HeckeFunctionAlgebra A →ₐ[A] A}
    (h : ∀ i, HasSphericalCharacter (K i) (π.comp (MonoidHom.mulSingle G i)) (χ i))
    (hn : Nontrivial (weightSpace (π.comp (Subgroup.pi Set.univ K).subtype) 1)) :
    π.HasSphericalCharacter (Subgroup.pi Set.univ K) (piCharacter χ) :=
  π.hasSphericalCharacter_piCharacter_iff.2 ⟨hn, fun i f v hv ↦
    ((hasSphericalCharacter_iff _ _ _).1 (h i)).2 f v
      (π.mem_weightSpace_pi_subtype_one_iff.1 hv i)⟩

end Representation
