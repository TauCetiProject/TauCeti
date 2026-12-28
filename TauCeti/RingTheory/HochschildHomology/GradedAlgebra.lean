/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Monoidal.GradedRing
public import TauCeti.RingTheory.HochschildHomology.Commutative
public import TauCeti.RingTheory.HochschildHomology.CrossProduct

/-!
# The graded algebra structure on the Hochschild homology of a commutative algebra

Let `A` be a commutative algebra over a commutative ring `k`. The multiplication `A ⊗[k] A → A` is
then a homomorphism of algebras, and composing the external product
`HHₚ(A) × HH_q(A) → HHₙ(A ⊗[k] A)` with the map it induces gives a product

`HHₚ(A) × HH_q(A) → HHₙ(A)`, for `p + q = n`.

It makes `HH_*(A) = ⨁ n, HHₙ(A)` a graded `k`-algebra, which is commutative up to the sign
`x y = (-1)^(p q) y x` for `x ∈ HHₚ(A)` and `y ∈ HH_q(A)`. Its part of degree zero is `A`, and
multiplication by `a ∈ A` is the action of `a` on the `A`-module `HHₙ(A)`. Homomorphisms of
commutative algebras induce homomorphisms of graded algebras.

## Main definitions

* `TauCeti.hochschildHomologyMul`: the product `HHₚ(A) × HH_q(A) → HHₙ(A)`.
* `TauCeti.hochschildHomologyGRing`, `TauCeti.hochschildHomologyGAlgebra`: the graded algebra
  structure on Hochschild homology.
* `TauCeti.gradedHochschildHomology`: the algebra `⨁ n, HHₙ(A)`.
* `TauCeti.gradedHochschildHomologyOfAlgHom`: the inclusion of `A` as the part of degree zero.
* `AlgHom.gradedHochschildHomologyMap`: the functoriality of `⨁ n, HHₙ(A)` in `A`.

## Main results

* `TauCeti.hochschildHomologyMul_assoc`, `TauCeti.hochschildHomologyMul_comm`: associativity and
  graded commutativity.
* `TauCeti.hochschildHomologyMul_hochschildHomologyZeroMk_left`: the product with a class of degree
  zero.
* `TauCeti.hochschildCommHomologyRestrictScalarsIso_hom_smul`: the product with the class of `a : A`
  is the action of `a`.
* `TauCeti.of_mul_of_hochschildHomology`, `TauCeti.of_mul_of_hochschildHomology_comm`: the product
  of homogeneous elements of `⨁ n, HHₙ(A)`, and its graded commutativity.
* `TauCeti.gradedHochschildHomologyOfAlgHom_injective`,
  `TauCeti.range_gradedHochschildHomologyOfAlgHom`: the part of degree zero is `A`.

## References

* J.-L. Loday, *Cyclic Homology*, §4.2.
* C. A. Weibel, *An Introduction to Homological Algebra*, §9.4.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory PiTensorProduct Opposite
open scoped TensorProduct DirectSum

namespace TauCeti

universe u

variable (k A : Type u) [CommRing k] [CommRing A] [Algebra k A]

/-! ### The product -/

/-- **The product on the Hochschild homology of a commutative algebra**, `HHₚ(A) × HH_q(A) → HHₙ(A)`
for `p + q = n`: the external product followed by the map induced by the multiplication
`A ⊗[k] A → A`. -/
def hochschildHomologyMul (p q n : ℕ) (h : p + q = n) :
    hochschildHomology k A A p →ₗ[k] hochschildHomology k A A q →ₗ[k] hochschildHomology k A A n :=
  (hochschildHomologyCross k A A p q n h).compr₂
    ((Algebra.TensorProduct.lmul' k : A ⊗[k] A →ₐ[k] A).hochschildHomologyMap n)

variable {k A}

/-- The product is the image of the external product under the multiplication of `A`. -/
theorem hochschildHomologyMul_apply {p q n : ℕ} (h : p + q = n) (x : hochschildHomology k A A p)
    (y : hochschildHomology k A A q) :
    hochschildHomologyMul k A p q n h x y =
      (Algebra.TensorProduct.lmul' k : A ⊗[k] A →ₐ[k] A).hochschildHomologyMap n
        (hochschildHomologyCross k A A p q n h x y) :=
  (rfl)

/-- **Naturality of the product**: a homomorphism of commutative algebras preserves it. -/
theorem hochschildHomologyMap_hochschildHomologyMul {B : Type u} [CommRing B] [Algebra k B]
    (φ : A →ₐ[k] B) {p q n : ℕ} (h : p + q = n) (x : hochschildHomology k A A p)
    (y : hochschildHomology k A A q) :
    φ.hochschildHomologyMap n (hochschildHomologyMul k A p q n h x y) =
      hochschildHomologyMul k B p q n h (φ.hochschildHomologyMap p x)
        (φ.hochschildHomologyMap q y) := by
  have hφ : φ.comp (Algebra.TensorProduct.lmul' k) =
      (Algebra.TensorProduct.lmul' k).comp (Algebra.TensorProduct.map φ φ) := by ext <;> simp
  rw [hochschildHomologyMul_apply, hochschildHomologyMul_apply,
    ← hochschildHomologyMap_hochschildHomologyCross, ← AlgHom.hochschildHomologyMap_comp_apply,
    ← AlgHom.hochschildHomologyMap_comp_apply, hφ]

/-- **Associativity of the product** on the Hochschild homology of a commutative algebra. -/
theorem hochschildHomologyMul_assoc {p q r pq qr n : ℕ} (hpq : p + q = pq) (hqr : q + r = qr)
    (hn : pq + r = n) (hn' : p + qr = n) (x : hochschildHomology k A A p)
    (y : hochschildHomology k A A q) (z : hochschildHomology k A A r) :
    hochschildHomologyMul k A pq r n hn (hochschildHomologyMul k A p q pq hpq x y) z =
      hochschildHomologyMul k A p qr n hn' x (hochschildHomologyMul k A q r qr hqr y z) := by
  let μ : A ⊗[k] A →ₐ[k] A := Algebra.TensorProduct.lmul' k
  have hμ : μ.comp (Algebra.TensorProduct.map μ (AlgHom.id k A)) =
      (μ.comp (Algebra.TensorProduct.map (AlgHom.id k A) μ)).comp
        (Algebra.TensorProduct.assoc k k k A A A).toAlgHom := by
    ext <;> simp [μ, Algebra.TensorProduct.one_def]
  have hl := hochschildHomologyMap_hochschildHomologyCross μ (AlgHom.id k A) hn
    (hochschildHomologyCross k A A p q pq hpq x y) z
  have hr := hochschildHomologyMap_hochschildHomologyCross (AlgHom.id k A) μ hn' x
    (hochschildHomologyCross k A A q r qr hqr y z)
  rw [AlgHom.hochschildHomologyMap_id, LinearMap.id_apply] at hl hr
  simp only [hochschildHomologyMul_apply]
  rw [← hl, ← hr, ← hochschildHomologyMap_assoc_hochschildHomologyCross hpq hqr hn hn',
    ← AlgHom.hochschildHomologyMap_comp_apply, hμ, AlgHom.hochschildHomologyMap_comp_apply,
    AlgHom.hochschildHomologyMap_comp_apply]

/-- **Graded commutativity of the product**: `x y = (-1)^(p q) y x`. -/
theorem hochschildHomologyMul_comm {p q n : ℕ} (h : p + q = n) (x : hochschildHomology k A A p)
    (y : hochschildHomology k A A q) :
    hochschildHomologyMul k A p q n h x y =
      (-1 : ℤ) ^ (p * q) • hochschildHomologyMul k A q p n (by omega) y x := by
  have hμ : (Algebra.TensorProduct.lmul' k : A ⊗[k] A →ₐ[k] A) =
      (Algebra.TensorProduct.lmul' k).comp (Algebra.TensorProduct.comm k A A).toAlgHom := by
    ext <;> simp
  rw [hochschildHomologyMul_apply, hochschildHomologyMul_apply, ← map_zsmul,
    ← hochschildHomologyMap_comm_hochschildHomologyCross h,
    ← AlgHom.hochschildHomologyMap_comp_apply, ← hμ]

/-- The product with the class of `a : A` on the left is the map induced by multiplication by `a` on
the coefficients. -/
theorem hochschildHomologyMul_hochschildHomologyZeroMk_left (a : A) {n : ℕ}
    (x : hochschildHomology k A A n) :
    hochschildHomologyMul k A 0 n n (zero_add n) (hochschildHomologyZeroMk k A A a) x =
      hochschildHomologyMap (AlgHom.id k A) (LinearMap.mulLeft k a) (by simp [mul_left_comm])
        (by simp [mul_assoc]) n x := by
  rw [hochschildHomologyMul_apply, hochschildHomologyCross_hochschildHomologyZeroMk_left,
    ← LinearMap.comp_apply, ← hochschildHomologyMap_comp (hl := fun b m ↦ by simp [mul_left_comm])
      (hr := fun b m ↦ by simp [mul_assoc])]
  have ha : (Algebra.TensorProduct.lmul' k : A ⊗[k] A →ₐ[k] A).toLinearMap ∘ₗ
      TensorProduct.mk k A A a = LinearMap.mulLeft k a := by ext; simp
  simp only [ha, Algebra.TensorProduct.lmul'_comp_includeRight]

/-- The product with the class of `a : A` on the right is the map induced by multiplication by `a`
on the coefficients. -/
theorem hochschildHomologyMul_hochschildHomologyZeroMk_right {n : ℕ}
    (x : hochschildHomology k A A n) (a : A) :
    hochschildHomologyMul k A n 0 n (add_zero n) x (hochschildHomologyZeroMk k A A a) =
      hochschildHomologyMul k A 0 n n (zero_add n) (hochschildHomologyZeroMk k A A a) x := by
  rw [hochschildHomologyMul_comm, mul_zero, pow_zero, one_smul]

/-- The product of two classes of degree zero is the class of the product in `A`. -/
@[simp]
theorem hochschildHomologyMul_hochschildHomologyZeroMk (a b : A) :
    hochschildHomologyMul k A 0 0 0 (add_zero 0) (hochschildHomologyZeroMk k A A a)
        (hochschildHomologyZeroMk k A A b) = hochschildHomologyZeroMk k A A (a * b) := by
  rw [hochschildHomologyMul_hochschildHomologyZeroMk_left,
    hochschildHomologyMap_hochschildHomologyZeroMk, LinearMap.mulLeft_apply]

/-- The class of `1` is a left unit for the product. -/
@[simp]
theorem hochschildHomologyMul_one_left {n : ℕ} (x : hochschildHomology k A A n) :
    hochschildHomologyMul k A 0 n n (zero_add n) (hochschildHomologyZeroMk k A A 1) x = x := by
  rw [hochschildHomologyMul_hochschildHomologyZeroMk_left]
  simp only [LinearMap.mulLeft_one, hochschildHomologyMap_id, LinearMap.id_apply]

/-- The class of `1` is a right unit for the product. -/
@[simp]
theorem hochschildHomologyMul_one_right {n : ℕ} (x : hochschildHomology k A A n) :
    hochschildHomologyMul k A n 0 n (add_zero n) x (hochschildHomologyZeroMk k A A 1) = x := by
  rw [hochschildHomologyMul_hochschildHomologyZeroMk_right, hochschildHomologyMul_one_left]

/-- The action of `a : A` on the `A`-module `HHₙ(A)` (`TauCeti.hochschildCommHomology`) is the
product with the class of `a`. -/
theorem hochschildCommHomologyRestrictScalarsIso_hom_smul {n : ℕ} (a : A)
    (x : hochschildCommHomology k A A n) :
    (hochschildCommHomologyRestrictScalarsIso k A A n).hom.hom (a • x) =
      hochschildHomologyMul k A 0 n n (zero_add n) (hochschildHomologyZeroMk k A A a)
        ((hochschildCommHomologyRestrictScalarsIso k A A n).hom.hom x) := by
  obtain ⟨z, rfl⟩ := (hochschildCommChainComplex k A A).moduleCat_homologyπ_surjective n x
  -- the cycle over `k` with the same underlying chain as `z`
  let w := (hochschildChainComplex k A A).moduleCatCyclesMk _ _ rfl
    ((hochschildCommChainComplex_d_apply_eq_zero_iff _).1
      ((hochschildCommChainComplex k A A).moduleCat_d_iCycles_apply n _ z))
  have hw : (hochschildChainComplex k A A).iCycles n w =
      (hochschildCommChainComplex k A A).iCycles n z :=
    HomologicalComplex.iCycles_moduleCatCyclesMk _ _ _ _ _ _
  have ha : LinearMap.mulLeft k a = DistribSMul.toLinearMap k A a := by ext; simp
  rw [hochschildHomologyMul_hochschildHomologyZeroMk_left, ← map_smul]
  refine (hochschildCommHomologyRestrictScalarsIso_hom_homologyπ (a • z)
    (HomologicalComplex.cyclesMap (hochschildChainComplexMap (AlgHom.id k A)
      (LinearMap.mulLeft k a) (by simp [mul_left_comm]) (by simp [mul_assoc])) n w) ?_).trans ?_
  · rw [HomologicalComplex.moduleCat_iCycles_cyclesMap_apply, hw, map_smul]
    refine (LinearMap.congr_fun (hochschildChainComplexMap_f_hom _ _ _ _ n) _).trans ?_
    rw [ha]
    exact hochschildChainsMap_id_distribSMulToLinearMap_apply _ _
  · rw [hochschildCommHomologyRestrictScalarsIso_hom_homologyπ z w hw,
      hochschildHomologyMap_homologyπ]

/-! ### The graded algebra -/

variable (k A)

/-- The unit `k ⟶ HH₀(A)`, which sends `r` to the class of `r · 1`. -/
private abbrev hochschildHomologyUnit : 𝟙_ (ModuleCat.{u} k) ⟶ hochschildHomology k A A 0 :=
  ModuleCat.ofHom (hochschildHomologyZeroMk k A A ∘ₗ Algebra.linearMap k A)

/-- The product `HHₚ(A) ⊗ HH_q(A) ⟶ HH_{p+q}(A)`, as a morphism out of the tensor product. -/
private abbrev hochschildHomologyMulHom (p q : ℕ) :
    hochschildHomology k A A p ⊗ hochschildHomology k A A q ⟶ hochschildHomology k A A (p + q) :=
  ModuleCat.ofHom (TensorProduct.lift (hochschildHomologyMul k A p q (p + q) rfl))

/-- The unit sends `1` to the class of `1`. -/
private theorem hochschildHomologyUnit_one :
    (hochschildHomologyUnit k A).hom (1 : k) = hochschildHomologyZeroMk k A A 1 :=
  congrArg (hochschildHomologyZeroMk k A A) (map_one (algebraMap k A))

/-- **The graded ring structure on the Hochschild homology of a commutative algebra.** The product
is `TauCeti.hochschildHomologyMul` and the unit is the class of `1 : A`. -/
instance hochschildHomologyGRing : DirectSum.GRing fun n ↦ hochschildHomology k A A n :=
  ModuleCat.gRingOfHomogeneous _
    (ModuleCat.ofHom (hochschildHomologyZeroMk k A A ∘ₗ Algebra.linearMap k A))
    (fun p q ↦ ModuleCat.ofHom (TensorProduct.lift (hochschildHomologyMul k A p q (p + q) rfl)))
    (fun _ ↦ ModuleCat.one_mul_of_bilinear _ (hochschildHomologyMul k A) fun x ↦ by
      rw [hochschildHomologyUnit_one, hochschildHomologyMul_one_left])
    (fun _ ↦ ModuleCat.mul_one_of_bilinear _ (hochschildHomologyMul k A) fun x ↦ by
      rw [hochschildHomologyUnit_one, hochschildHomologyMul_one_right])
    (fun _ _ _ ↦ ModuleCat.mul_assoc_of_bilinear (hochschildHomologyMul k A)
      (hochschildHomologyMul_assoc _ _ _ _))

/-- **The graded `k`-algebra structure on the Hochschild homology of a commutative algebra**: the
structure map sends `r : k` to the class of `r · 1` in `HH₀(A)`. -/
instance hochschildHomologyGAlgebra : DirectSum.GAlgebra k fun n ↦ hochschildHomology k A A n :=
  ModuleCat.gAlgebraOfHomogeneous (fun n ↦ hochschildHomology k A A n)
    (ModuleCat.ofHom (hochschildHomologyZeroMk k A A ∘ₗ Algebra.linearMap k A))
    (fun p q ↦ ModuleCat.ofHom (TensorProduct.lift (hochschildHomologyMul k A p q (p + q) rfl)))
    _ _ _

/-- **The Hochschild homology algebra** `HH_*(A) = ⨁ n, HHₙ(A)` of a commutative `k`-algebra `A`, a
`k`-algebra under the product `TauCeti.hochschildHomologyMul`. -/
abbrev gradedHochschildHomology : Type u := ⨁ n, hochschildHomology k A A n

variable {k A}

/-- The product of homogeneous elements in the graded ring `HH_*(A)`. -/
@[simp]
theorem hochschildHomologyGRing_gMul {p q : ℕ} (x : hochschildHomology k A A p)
    (y : hochschildHomology k A A q) :
    GradedMonoid.GMul.mul (A := fun n ↦ hochschildHomology k A A n) x y =
      hochschildHomologyMul k A p q (p + q) rfl x y :=
  (ModuleCat.gRingOfHomogeneous_gMul _ (hochschildHomologyUnit k A) (hochschildHomologyMulHom k A)
    _ _ _ x y).trans (ModuleCat.MonoidalCategory.ofHom_lift_hom_tmul _ x y)

variable (k A) in
/-- The unit of the graded ring `HH_*(A)` is the class of `1 : A`. -/
@[simp]
theorem hochschildHomologyGRing_gOne :
    GradedMonoid.GOne.one (A := fun n ↦ hochschildHomology k A A n) =
      hochschildHomologyZeroMk k A A 1 :=
  (ModuleCat.gRingOfHomogeneous_gOne _ (hochschildHomologyUnit k A) (hochschildHomologyMulHom k A)
    _ _ _).trans (hochschildHomologyUnit_one k A)

/-- The structure map of the graded algebra `HH_*(A)` sends `r : k` to the class of `r · 1`. -/
@[simp]
theorem hochschildHomologyGAlgebra_toFun (r : k) :
    DirectSum.GAlgebra.toFun (R := k) (A := fun n ↦ hochschildHomology k A A n) r =
      hochschildHomologyZeroMk k A A (algebraMap k A r) :=
  ModuleCat.gAlgebraOfHomogeneous_toFun _ (hochschildHomologyUnit k A)
    (hochschildHomologyMulHom k A) _ _ _ r

/-- The product of homogeneous elements in `⨁ n, HHₙ(A)`, in any degree `n = p + q`. -/
theorem of_mul_of_hochschildHomology {p q n : ℕ} (h : p + q = n) (x : hochschildHomology k A A p)
    (y : hochschildHomology k A A q) :
    (DirectSum.of (fun n ↦ hochschildHomology k A A n) p x *
        DirectSum.of (fun n ↦ hochschildHomology k A A n) q y : gradedHochschildHomology k A) =
      DirectSum.of (fun n ↦ hochschildHomology k A A n) n
        (hochschildHomologyMul k A p q n h x y) := by
  subst h
  rw [DirectSum.of_mul_of, hochschildHomologyGRing_gMul]

/-- **Graded commutativity of `⨁ n, HHₙ(A)`**: `x y = (-1)^(p q) y x` for `x ∈ HHₚ(A)` and
`y ∈ HH_q(A)`. -/
theorem of_mul_of_hochschildHomology_comm {p q : ℕ} (x : hochschildHomology k A A p)
    (y : hochschildHomology k A A q) :
    (DirectSum.of (fun n ↦ hochschildHomology k A A n) p x *
        DirectSum.of (fun n ↦ hochschildHomology k A A n) q y : gradedHochschildHomology k A) =
      (-1 : ℤ) ^ (p * q) • (DirectSum.of (fun n ↦ hochschildHomology k A A n) q y *
        DirectSum.of (fun n ↦ hochschildHomology k A A n) p x) := by
  rw [of_mul_of_hochschildHomology rfl, of_mul_of_hochschildHomology (add_comm q p),
    hochschildHomologyMul_comm, map_zsmul]

/-! ### The part of degree zero -/

variable (k A) in
/-- The inclusion of `A` into its Hochschild homology algebra `⨁ n, HHₙ(A)`, as the part of degree
zero. -/
def gradedHochschildHomologyOfAlgHom : A →ₐ[k] gradedHochschildHomology k A :=
  AlgHom.ofLinearMap
    (DirectSum.lof k ℕ (fun n ↦ hochschildHomology k A A n) 0 ∘ₗ hochschildHomologyZeroMk k A A)
    (congrArg (DirectSum.of (fun n ↦ hochschildHomology k A A n) 0)
      (hochschildHomologyGRing_gOne k A).symm)
    fun a b ↦ ((of_mul_of_hochschildHomology (add_zero 0) _ _).trans
      (congrArg _ (hochschildHomologyMul_hochschildHomologyZeroMk a b))).symm

/-- The inclusion of `A` sends `a` to its class in degree zero. -/
@[simp]
theorem gradedHochschildHomologyOfAlgHom_apply (a : A) :
    gradedHochschildHomologyOfAlgHom k A a =
      DirectSum.of (fun n ↦ hochschildHomology k A A n) 0 (hochschildHomologyZeroMk k A A a) :=
  (rfl)

/-- `A` is a subalgebra of its Hochschild homology algebra. -/
theorem gradedHochschildHomologyOfAlgHom_injective :
    Function.Injective (gradedHochschildHomologyOfAlgHom k A) :=
  (DirectSum.of_injective (β := fun n ↦ hochschildHomology k A A n) 0).comp
    hochschildHomologyZeroMk_injective

/-- The image of `A` in its Hochschild homology algebra is the part of degree zero. -/
theorem range_gradedHochschildHomologyOfAlgHom :
    LinearMap.range (gradedHochschildHomologyOfAlgHom k A).toLinearMap =
      LinearMap.range (DirectSum.lof k ℕ (fun n ↦ hochschildHomology k A A n) 0) :=
  -- the linear map underlying the inclusion is the composite `A → HH₀(A) → ⨁ n, HHₙ(A)`
  (congrArg LinearMap.range (AlgHom.toLinearMap_ofLinearMap _ _ _)).trans
    (LinearMap.range_comp_of_range_eq_top _
      (LinearMap.range_eq_top.2 hochschildHomologyZeroMk_surjective))

/-! ### Functoriality -/

variable {B C : Type u} [CommRing B] [Algebra k B] [CommRing C] [Algebra k C]

/-- The homomorphism `⨁ n, HHₙ(A) → ⨁ n, HHₙ(B)` of Hochschild homology algebras induced by a
homomorphism `φ : A → B` of commutative algebras. -/
def _root_.AlgHom.gradedHochschildHomologyMap (φ : A →ₐ[k] B) :
    gradedHochschildHomology k A →ₐ[k] gradedHochschildHomology k B :=
  DirectSum.toAlgebra k (fun n ↦ hochschildHomology k A A n)
    (fun n ↦ DirectSum.lof k ℕ (fun n ↦ hochschildHomology k B B n) n ∘ₗ φ.hochschildHomologyMap n)
    (by
      rw [hochschildHomologyGRing_gOne, LinearMap.comp_apply,
        hochschildHomologyMap_hochschildHomologyZeroMk, DirectSum.one_def,
        hochschildHomologyGRing_gOne, AlgHom.toLinearMap_apply, map_one, DirectSum.lof_eq_of])
    (fun x y ↦ by
      rw [hochschildHomologyGRing_gMul, LinearMap.comp_apply, LinearMap.comp_apply,
        LinearMap.comp_apply, hochschildHomologyMap_hochschildHomologyMul, DirectSum.lof_eq_of,
        DirectSum.lof_eq_of, DirectSum.lof_eq_of, of_mul_of_hochschildHomology rfl])

/-- The induced homomorphism is `HHₙ(φ)` on the part of degree `n`. -/
@[simp]
theorem _root_.AlgHom.gradedHochschildHomologyMap_of (φ : A →ₐ[k] B) {n : ℕ}
    (x : hochschildHomology k A A n) :
    φ.gradedHochschildHomologyMap (DirectSum.of (fun n ↦ hochschildHomology k A A n) n x) =
      DirectSum.of (fun n ↦ hochschildHomology k B B n) n (φ.hochschildHomologyMap n x) := by
  rw [AlgHom.gradedHochschildHomologyMap, DirectSum.toAlgebra_apply]
  -- `DirectSum.toSemiring` is `DirectSum.toAddMonoid` on elements, by definition
  exact DirectSum.toAddMonoid_of (fun n ↦ (DirectSum.lof k ℕ (fun n ↦ hochschildHomology k B B n) n
    ∘ₗ φ.hochschildHomologyMap n).toAddMonoidHom) n x

/-- The identity of `A` induces the identity of its Hochschild homology algebra. -/
@[simp]
theorem _root_.AlgHom.gradedHochschildHomologyMap_id :
    (AlgHom.id k A).gradedHochschildHomologyMap = AlgHom.id k (gradedHochschildHomology k A) :=
  DirectSum.algHom_ext k _ fun n x ↦ by
    rw [AlgHom.gradedHochschildHomologyMap_of, AlgHom.hochschildHomologyMap_id,
      LinearMap.id_apply, AlgHom.id_apply]

/-- The homomorphisms of Hochschild homology algebras compose. -/
theorem _root_.AlgHom.gradedHochschildHomologyMap_comp (ψ : B →ₐ[k] C) (φ : A →ₐ[k] B) :
    (ψ.comp φ).gradedHochschildHomologyMap =
      ψ.gradedHochschildHomologyMap.comp φ.gradedHochschildHomologyMap :=
  DirectSum.algHom_ext k _ fun n x ↦ by
    rw [AlgHom.comp_apply, AlgHom.gradedHochschildHomologyMap_of,
      AlgHom.gradedHochschildHomologyMap_of, AlgHom.gradedHochschildHomologyMap_of,
      AlgHom.hochschildHomologyMap_comp_apply]

/-- The inclusion of the part of degree zero is natural in `A`. -/
theorem _root_.AlgHom.gradedHochschildHomologyMap_comp_gradedHochschildHomologyOfAlgHom
    (φ : A →ₐ[k] B) :
    φ.gradedHochschildHomologyMap.comp (gradedHochschildHomologyOfAlgHom k A) =
      (gradedHochschildHomologyOfAlgHom k B).comp φ :=
  AlgHom.ext fun a ↦ by simp

end TauCeti
