/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TensorProduct.Module
public import TauCeti.RingTheory.HochschildCohomology.Coboundary
public import TauCeti.AlgebraicTopology.SimplexCategory.GeneratorsRelations
public import TauCeti.AlgebraicTopology.AlternatingCofaceMapComplex
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Central.Defs
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Abel
import TauCeti.Algebra.Homology.ModuleCat.Basic
import TauCeti.Algebra.Subalgebra.Center.Basic

/-!
# Hochschild cohomology with coefficients in a bimodule

Let `A` be an algebra over a commutative ring `R` and `M` an `A`-bimodule, written as a left
`A`-module and a left `Aᵐᵒᵖ`-module whose actions commute. The Hochschild cochains
`Cⁿ(A, M) = Hom_R(A^{⊗n}, M)` are the `R`-multilinear maps `Aⁿ → M`, including the constant
`0`-cochains, the elements of `M`. Under the Hochschild coboundary
`TauCeti.hochschildBimoduleCoboundary`,

`(δψ)(a₀, …, aₙ) = a₀ ψ(a₁, …, aₙ) + ∑_{j < n} (-1)ʲ⁺¹ ψ(a₀, …, aⱼaⱼ₊₁, …, aₙ)`
`  + (-1)ⁿ⁺¹ ψ(a₀, …, aₙ₋₁) aₙ`,

they form the Hochschild cochain complex `TauCeti.hochschildBimoduleCochainComplex R A M`, whose
cohomology is the Hochschild cohomology `HHⁿ(A, M)`.

The cochains form a cosimplicial `R`-module `Y(A, M)`, `TauCeti.hochschildBimoduleCosimplicial`,
whose cofaces are the cofaces `∂ᵢ` of `δ` and whose codegeneracies
`TauCeti.hochschildBimoduleCodegeneracy` insert the unit as an argument,
`(σⱼψ)(a₀, …, aₙ₋₁) = ψ(a₀, …, aⱼ₋₁, 1, aⱼ, …, aₙ₋₁)`. It is assembled from its cofaces and
codegeneracies through Mathlib's presentation `SimplexCategoryGenRel` of the simplex category, as
the Hochschild simplicial module `TauCeti.hochschildSimplicial` of the chains is. The cochain
complex is its alternating coface map complex, so its differential is `δ = ∑ᵢ (-1)ⁱ ∂ᵢ`
(`TauCeti.hochschildBimoduleCochainComplex_d`), and the normalized cochains of
`TauCeti.RingTheory.HochschildCohomology.Normalized.Basic` are the cochains killed by every
codegeneracy.

The degree of a cochain is its number of arguments. For `M = A`, with the actions by left and right
multiplication, this is the Hochschild cohomology `HHⁿ(A, A)` of an ordinary associative algebra,
whose degree-two classes are the infinitesimal deformations of `A` and whose degree-three classes
contain the obstructions.

The class map `TauCeti.hochschildBimoduleCohomology.mk` is surjective, and its kernel consists
exactly of the coboundaries. In degree zero there are no coboundaries and the cocycles are the
central elements of `M`; for the bimodule `A` itself the unit is central, and `f ↦ f 1` identifies
the bimodule maps `A → M` with the centre of `M`. In degree one the cocycles are the derivations
`A → M` and the coboundaries the inner derivations `a ↦ a m - m a`.

## Main definitions

* `TauCeti.hochschildBimoduleCocycles`, `TauCeti.hochschildBimoduleCoboundaries`: Hochschild
  cocycles and coboundaries with coefficients in `M`.
* `TauCeti.hochschildBimoduleCocyclesZeroEquivHom`: the centre of a bimodule `M`, that is, its
  module of cocycles in degree zero, is the module of bimodule maps `A → M`.
* `TauCeti.hochschildBimoduleCosimplicial`: the Hochschild cosimplicial module `Y(A, M)`.
* `TauCeti.hochschildBimoduleCochainComplex`: the Hochschild cochain complex `C^•(A, M)`, the
  alternating coface map complex of `Y(A, M)`.
* `TauCeti.hochschildBimoduleCohomology`: the Hochschild cohomology `HHⁿ(A, M)`.
* `TauCeti.hochschildBimoduleCohomology.mk`: the class of a Hochschild cocycle.
* `TauCeti.hochschildBimoduleCohomology.desc`: the linear map out of Hochschild cohomology induced
  by a linear map on cocycles vanishing on coboundaries.
* `TauCeti.hochschildBimoduleCohomology.zeroEquiv`: `HH⁰(A, M)` is the module of degree-zero
  cocycles.

## Main results

* `TauCeti.hochschildBimoduleCosimplicial_δ`, `TauCeti.hochschildBimoduleCosimplicial_σ`: the
  cofaces and codegeneracies of `Y(A, M)`.
* `TauCeti.hochschildBimoduleCochainComplex_d`: the differential of `C^•(A, M)` is the Hochschild
  coboundary.
* `TauCeti.objD_hochschildBimoduleCosimplicial`,
  `TauCeti.objD_hochschildBimoduleCosimplicial_apply`: the alternating sum of the cofaces of
  `Y(A, M)` is the Hochschild coboundary.
* `TauCeti.hochschildBimoduleCochainComplexIsoAlternatingCofaceMapComplex`: `C^•(A, M)` is the
  alternating coface map complex of `Y(A, M)`. This identification lets downstream files compare
  the two constructions without unfolding the body of the complex.
* `TauCeti.hochschildBimoduleCohomology.mk_eq_homologyπ`: the class of a cocycle is the homology
  class of any cycle of the cochain complex representing it.
* `TauCeti.hochschildBimoduleCohomology.mk_surjective`,
  `TauCeti.hochschildBimoduleCohomology.mk_eq_zero_iff`,
  `TauCeti.hochschildBimoduleCohomology.mk_eq_mk_iff`: the classes are the cocycles modulo the
  coboundaries.
* `TauCeti.zsmul_mem_hochschildBimoduleCoboundaries`,
  `TauCeti.neg_mem_hochschildBimoduleCoboundaries`: the coboundaries are closed under integer
  multiples and negation, even over a semiring of scalars.
* `TauCeti.mem_hochschildBimoduleCocycles_zero_iff`: the degree-zero cocycles are the central
  elements.
* `TauCeti.map_hochschildBimoduleCocycles_zero_self`: with coefficients in `A`, the degree-zero
  cocycles are the centre of `A`, so they are one-dimensional for a central algebra with faithful
  scalars (`TauCeti.finrank_hochschildBimoduleCocycles_zero_self_of_isCentral`).
* `TauCeti.hochschildBimoduleCoboundary_zero_comp_constLinearEquivOfIsEmpty`: with coefficients in
  `A`, the degree-zero coboundary is `m ↦ (a ↦ a m - m a)`, that is `-ad`, so its range is the
  module of inner derivations (`TauCeti.range_hochschildBimoduleCoboundary_zero_self`).
* `TauCeti.mem_hochschildBimoduleCocycles_one_iff`: the degree-one cocycles are the derivations.
* `TauCeti.mem_hochschildBimoduleCocycles_two_iff`: the degree-two cocycle identity, explicitly.
* `TauCeti.mem_hochschildBimoduleCoboundaries_one_iff`,
  `TauCeti.hochschildBimoduleCohomology.mk_one_eq_zero_iff`: a degree-one cochain is a coboundary
  exactly when it is an inner derivation.
* `TauCeti.apply_swap_of_mem_hochschildBimoduleCoboundaries_two`: for commutative `A` and equal left
  and right actions, the degree-two coboundaries are symmetric.

The construction of the complex and of the class map follows the bounded Hochschild complex in
`TauCeti.Analysis.Normed.Algebra.HochschildCohomology.Complex` and the Hochschild complex with
coefficients in `Hom_R(A, M)` in `TauCeti.RingTheory.HochschildCohomology.Complex`.

## References

* G. Hochschild, *On the cohomology groups of an associative algebra*, Annals of Mathematics 46
  (1945), 58--67.
* M. Gerstenhaber, *On the deformation of rings and algebras*, Annals of Mathematics 79 (1964),
  59--103.
* J.-L. Loday, *Cyclic Homology*, §1.5.
-/

public section

noncomputable section

open CategoryTheory MulOpposite

namespace TauCeti

section Cocycles

variable (R A M : Type*) [CommSemiring R] [Semiring A] [Algebra R A] [AddCommGroup M]
  [Module R M] [Module A M] [Module Aᵐᵒᵖ M] [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M]

/-- The Hochschild `n`-cocycles with coefficients in the bimodule `M`: the kernel of the
Hochschild coboundary on `n`-cochains. -/
def hochschildBimoduleCocycles (n : ℕ) :
    Submodule R ((Fin n → A) →ₘₗ[R] M) :=
  LinearMap.ker (hochschildBimoduleCoboundary R A M n)

variable {R A M} in
/-- A cochain is a cocycle exactly when its coboundary vanishes. -/
@[simp]
theorem mem_hochschildBimoduleCocycles_iff {n : ℕ}
    {ψ : (Fin n → A) →ₘₗ[R] M} :
    ψ ∈ hochschildBimoduleCocycles R A M n ↔ hochschildBimoduleCoboundary R A M n ψ = 0 :=
  LinearMap.mem_ker

/-- The Hochschild `n`-coboundaries with coefficients in the bimodule `M`: zero in degree zero,
and the range of the preceding coboundary in positive degree. -/
def hochschildBimoduleCoboundaries :
    (n : ℕ) → Submodule R ((Fin n → A) →ₘₗ[R] M)
  | 0 => ⊥
  | n + 1 => LinearMap.range (hochschildBimoduleCoboundary R A M n)

/-- There are no nonzero degree-zero coboundaries. -/
@[simp]
theorem hochschildBimoduleCoboundaries_zero : hochschildBimoduleCoboundaries R A M 0 = ⊥ :=
  (rfl)

/-- In positive degree the coboundaries are the range of the preceding coboundary. -/
theorem hochschildBimoduleCoboundaries_succ (n : ℕ) :
    hochschildBimoduleCoboundaries R A M (n + 1) =
      LinearMap.range (hochschildBimoduleCoboundary R A M n) :=
  (rfl)

variable {R A M} in
/-- A positive-degree coboundary is the coboundary of a cochain. -/
@[simp]
theorem mem_hochschildBimoduleCoboundaries_succ_iff {n : ℕ}
    {ψ : (Fin (n + 1) → A) →ₘₗ[R] M} :
    ψ ∈ hochschildBimoduleCoboundaries R A M (n + 1) ↔
      ∃ φ, hochschildBimoduleCoboundary R A M n φ = ψ :=
  LinearMap.mem_range

variable {R A M} in
/-- Integer multiples of Hochschild coboundaries are coboundaries. Over a semiring `R` this is not
an instance of `zsmul_mem`, since a submodule need not be closed under negation. -/
theorem zsmul_mem_hochschildBimoduleCoboundaries {n : ℕ} {ψ : (Fin n → A) →ₘₗ[R] M}
    (hψ : ψ ∈ hochschildBimoduleCoboundaries R A M n) (z : ℤ) :
    z • ψ ∈ hochschildBimoduleCoboundaries R A M n := by
  cases n with
  | zero =>
    rw [hochschildBimoduleCoboundaries_zero, Submodule.mem_bot] at hψ ⊢
    rw [hψ, smul_zero]
  | succ n =>
    obtain ⟨φ, rfl⟩ := mem_hochschildBimoduleCoboundaries_succ_iff.1 hψ
    exact mem_hochschildBimoduleCoboundaries_succ_iff.2 ⟨z • φ, map_zsmul _ z φ⟩

variable {R A M} in
/-- The Hochschild coboundaries are closed under negation, even when `R` is only a semiring. -/
theorem neg_mem_hochschildBimoduleCoboundaries {n : ℕ} {ψ : (Fin n → A) →ₘₗ[R] M}
    (hψ : ψ ∈ hochschildBimoduleCoboundaries R A M n) :
    -ψ ∈ hochschildBimoduleCoboundaries R A M n := by
  simpa only [neg_smul, one_smul] using zsmul_mem_hochschildBimoduleCoboundaries hψ (-1)

/-- Every Hochschild coboundary is a cocycle. -/
theorem hochschildBimoduleCoboundaries_le_hochschildBimoduleCocycles [SMulCommClass A Aᵐᵒᵖ M]
    (n : ℕ) : hochschildBimoduleCoboundaries R A M n ≤ hochschildBimoduleCocycles R A M n := by
  cases n with
  | zero => exact bot_le
  | succ n =>
    rintro _ ⟨φ, rfl⟩
    exact hochschildBimoduleCoboundary_hochschildBimoduleCoboundary φ

variable {R A M} in
/-- A degree-zero cochain is a cocycle exactly when its value is central. -/
theorem mem_hochschildBimoduleCocycles_zero_iff (ψ : (Fin 0 → A) →ₘₗ[R] M) :
    ψ ∈ hochschildBimoduleCocycles R A M 0 ↔ ∀ x : A, x • ψ 0 = op x • ψ 0 := by
  obtain ⟨m, rfl⟩ := (MultilinearMap.constLinearEquivOfIsEmpty R (RingHom.id R)
    (fun _ : Fin 0 ↦ A) M).surjective ψ
  rw [MultilinearMap.constLinearEquivOfIsEmpty_apply, mem_hochschildBimoduleCocycles_iff,
    hochschildBimoduleCoboundary_constOfIsEmpty_eq_zero_iff, MultilinearMap.constOfIsEmpty_apply,
    Function.const_apply]

variable {R A M} in
/-- A degree-one cochain is a cocycle exactly when it is a derivation, satisfying the Leibniz rule
`ψ (x y) = x • ψ y + ψ x • y`. -/
theorem mem_hochschildBimoduleCocycles_one_iff (ψ : (Fin 1 → A) →ₘₗ[R] M) :
    ψ ∈ hochschildBimoduleCocycles R A M 1 ↔
      ∀ x y : A, ψ (fun _ ↦ x * y) = x • ψ (fun _ ↦ y) + op y • ψ (fun _ ↦ x) := by
  obtain ⟨f, rfl⟩ := (MultilinearMap.ofSubsingleton (RingHom.id R) A M (0 : Fin 1)).surjective ψ
  simp only [mem_hochschildBimoduleCocycles_iff,
    hochschildBimoduleCoboundary_ofSubsingleton_eq_zero_iff,
    MultilinearMap.ofSubsingleton_apply_apply]

variable {R A M} in
/-- A degree-two cochain is a cocycle exactly when
`a • ψ(b, c) - ψ(a b, c) + ψ(a, b c) - ψ(a, b) • c = 0` for all `a`, `b`, `c`. -/
theorem mem_hochschildBimoduleCocycles_two_iff (ψ : (Fin 2 → A) →ₘₗ[R] M) :
    ψ ∈ hochschildBimoduleCocycles R A M 2 ↔
      ∀ a b c : A, a • ψ ![b, c] - ψ ![a * b, c] + ψ ![a, b * c] - op c • ψ ![a, b] = 0 := by
  rw [mem_hochschildBimoduleCocycles_iff]
  refine ⟨fun h a b c ↦ ?_, fun h ↦ ?_⟩
  · rw [← hochschildBimoduleCoboundary_two_apply, h, zero_apply]
  · ext x
    rw [← FinVec.etaExpand_eq x]
    exact (hochschildBimoduleCoboundary_two_apply ψ (x 0) (x 1) (x 2)).trans (h _ _ _)

variable {R A M} in
/-- A degree-one cochain is a coboundary exactly when it is an inner derivation
`a ↦ a • m - op a • m`. -/
theorem mem_hochschildBimoduleCoboundaries_one_iff
    (ψ : (Fin 1 → A) →ₘₗ[R] M) :
    ψ ∈ hochschildBimoduleCoboundaries R A M 1 ↔
      ∃ m : M, ∀ a : A, ψ (fun _ ↦ a) = a • m - op a • m := by
  rw [mem_hochschildBimoduleCoboundaries_succ_iff]
  constructor
  · rintro ⟨φ, rfl⟩
    obtain ⟨m, rfl⟩ := (MultilinearMap.constLinearEquivOfIsEmpty R (RingHom.id R)
      (fun _ : Fin 0 ↦ A) M).surjective φ
    refine ⟨m, fun a ↦ ?_⟩
    rw [MultilinearMap.constLinearEquivOfIsEmpty_apply, hochschildBimoduleCoboundary_constOfIsEmpty]
  · rintro ⟨m, hm⟩
    refine ⟨MultilinearMap.constOfIsEmpty (RingHom.id R) (fun _ : Fin 0 ↦ A) m, ?_⟩
    ext a
    rw [hochschildBimoduleCoboundary_constOfIsEmpty]
    have ha : (fun _ : Fin 1 ↦ a 0) = a := funext fun i ↦ congrArg a (Subsingleton.elim 0 i)
    simpa only [ha] using (hm (a 0)).symm

end Cocycles

section Commutative

variable {R A M : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A] [AddCommGroup M]
  [Module R M] [Module A M] [Module Aᵐᵒᵖ M] [IsCentralScalar A M] [IsScalarTower R A M]
  [IsScalarTower R Aᵐᵒᵖ M]

/-- A `2`-coboundary of a commutative algebra with coefficients in a module is symmetric. -/
theorem apply_swap_of_mem_hochschildBimoduleCoboundaries_two {f : (Fin 2 → A) →ₘₗ[R] M}
    (hf : f ∈ hochschildBimoduleCoboundaries R A M 2) (a b : A) : f ![a, b] = f ![b, a] := by
  obtain ⟨χ, rfl⟩ := mem_hochschildBimoduleCoboundaries_succ_iff.1 hf
  obtain ⟨g, rfl⟩ := (MultilinearMap.ofSubsingleton (RingHom.id R) A M (0 : Fin 1)).surjective χ
  simp only [hochschildBimoduleCoboundary_ofSubsingleton, Matrix.cons_val_zero,
    Matrix.cons_val_one, op_smul_eq_smul, mul_comm b a]
  abel

end Commutative

section Center

variable (R A : Type*) [CommSemiring R] [Ring A] [Algebra R A]

/-- With coefficients in `A` itself, the values of the degree-zero Hochschild cocycles are the
centre of `A`. -/
theorem map_hochschildBimoduleCocycles_zero_self :
    (hochschildBimoduleCocycles R A A 0).map (MultilinearMap.constLinearEquivOfIsEmpty R
      (RingHom.id R) (fun _ : Fin 0 ↦ A) A).symm.toLinearMap =
      Subalgebra.toSubmodule (Subalgebra.center R A) := by
  ext m
  rw [Submodule.mem_map_equiv, mem_hochschildBimoduleCocycles_zero_iff,
    Subalgebra.mem_toSubmodule, Subalgebra.mem_center_iff]
  simp [eq_comm]

/-- The degree-zero Hochschild cocycles of a central algebra with faithful scalars, with
coefficients in itself, are one-dimensional: they are its centre. -/
theorem finrank_hochschildBimoduleCocycles_zero_self_of_isCentral [FaithfulSMul R A]
    [Algebra.IsCentral R A] : Module.finrank R (hochschildBimoduleCocycles R A A 0) = 1 := by
  rw [← LinearEquiv.finrank_map_eq (MultilinearMap.constLinearEquivOfIsEmpty R (RingHom.id R)
    (fun _ : Fin 0 ↦ A) A).symm, map_hochschildBimoduleCocycles_zero_self]
  exact finrank_center_of_isCentral R A

end Center

/-! ### The centre of a bimodule as bimodule maps -/

section BimoduleMaps

open scoped TensorProduct

-- The action `(a ⊗ op b) • m = a • op b • m` of the enveloping algebra on a bimodule, and its
-- action `(a ⊗ op b) • c = a * c * b` on `A`.
attribute [local instance 10] TensorProduct.Algebra.module
attribute [local instance] Algebra.TensorProduct.isScalarTower_module instModuleTensorProductMop

variable (k A M : Type*) [CommSemiring k] [Semiring A] [Algebra k A] [AddCommGroup M]
  [Module k M] [Module A M] [Module Aᵐᵒᵖ M] [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M]
  [SMulCommClass A Aᵐᵒᵖ M]

/-- **The centre of a bimodule as bimodule maps out of the algebra**, `Mᴬ ≃ Hom_{Aᵉ}(A, M)`. The
centre is the module of Hochschild cocycles in degree zero; a central element `m` corresponds to the
bimodule map `a ↦ a m`, and a bimodule map to its value at `1`. -/
def hochschildBimoduleCocyclesZeroEquivHom :
    hochschildBimoduleCocycles k A M 0 ≃ₗ[k] (A →ₗ[A ⊗[k] Aᵐᵒᵖ] M) where
  toFun ψ := Algebra.TensorProduct.linearMapOfFactors A
    ((LinearMap.toSpanSingleton A M (ψ.val 0)).restrictScalars k)
    (fun a b ↦ by simp [TensorProduct.Algebra.smul_def, mul_smul])
    (fun a b ↦ by
      obtain ⟨a, rfl⟩ := op_surjective a
      have hψ := (mem_hochschildBimoduleCocycles_zero_iff ψ.val).1 ψ.property a
      simp only [TensorProduct.Algebra.smul_def, LinearMap.restrictScalars_apply,
        LinearMap.toSpanSingleton_apply, one_smul, op_smul_eq_mul, mul_smul]
      rw [hψ, smul_comm])
  map_add' ψ φ := LinearMap.ext fun a ↦ by simp
  map_smul' c ψ := LinearMap.ext fun a ↦ by simp [smul_comm a c]
  invFun g := ⟨.constOfIsEmpty (RingHom.id k) (fun _ : Fin 0 ↦ A) (g 1),
    (mem_hochschildBimoduleCocycles_zero_iff _).2 fun a ↦ by
      have h : a • g 1 = op a • g 1 := by
        rw [← g.map_smul_left_of_tensorProductAlgebraModule,
          ← g.map_smul_right_of_tensorProductAlgebraModule, smul_eq_mul, op_smul_eq_mul, mul_one,
          one_mul]
      simpa using h⟩
  left_inv ψ := Subtype.ext <| MultilinearMap.ext fun v ↦ by
    simp [Subsingleton.elim v 0]
  right_inv g := LinearMap.ext fun a ↦ by
    simpa using (g.map_smul_left_of_tensorProductAlgebraModule a 1).symm

variable {k A M}

/-- The bimodule map attached to a central element `m` is `a ↦ a m`. -/
@[simp]
theorem hochschildBimoduleCocyclesZeroEquivHom_apply (ψ : hochschildBimoduleCocycles k A M 0)
    (a : A) : hochschildBimoduleCocyclesZeroEquivHom k A M ψ a = a • ψ.val 0 :=
  Algebra.TensorProduct.linearMapOfFactors_apply ..

/-- The central element attached to a bimodule map is its value at `1`. -/
@[simp]
theorem hochschildBimoduleCocyclesZeroEquivHom_symm_apply (g : A →ₗ[A ⊗[k] Aᵐᵒᵖ] M)
    (v : Fin 0 → A) :
    ((hochschildBimoduleCocyclesZeroEquivHom k A M).symm g).val v = g 1 :=
  (rfl)

end BimoduleMaps

section Inner

variable (R A : Type*) [CommRing R] [Ring A] [Algebra R A]

attribute [local instance 100] LieRing.ofAssociativeRing

/-- With coefficients in `A` itself, the degree-zero Hochschild coboundary sends `m` to the inner
derivation `a ↦ a m - m a`, that is to `-ad m`. -/
theorem hochschildBimoduleCoboundary_zero_comp_constLinearEquivOfIsEmpty :
    hochschildBimoduleCoboundary R A A 0 ∘ₗ (MultilinearMap.constLinearEquivOfIsEmpty R
      (RingHom.id R) (fun _ : Fin 0 ↦ A) A).toLinearMap =
      (MultilinearMap.ofSubsingletonₗ R (RingHom.id R) A A (0 : Fin 1)).toLinearMap ∘ₗ
        (-(LieAlgebra.ad R A).toLinearMap) := by
  refine LinearMap.ext fun m ↦ MultilinearMap.ext fun a ↦ ?_
  rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    MultilinearMap.constLinearEquivOfIsEmpty_apply, hochschildBimoduleCoboundary_constOfIsEmpty]
  simp [Ring.lie_def]

/-- With coefficients in `A` itself, the degree-one Hochschild coboundaries are the inner
derivations: the range of the degree-zero coboundary is the image of `range (ad)`. -/
theorem range_hochschildBimoduleCoboundary_zero_self :
    LinearMap.range (hochschildBimoduleCoboundary R A A 0) =
      (LinearMap.range (LieAlgebra.ad R A).toLinearMap).map
        (MultilinearMap.ofSubsingletonₗ R (RingHom.id R) A A (0 : Fin 1)).toLinearMap := by
  rw [← LinearMap.range_comp_of_range_eq_top _ (MultilinearMap.constLinearEquivOfIsEmpty R
      (RingHom.id R) (fun _ : Fin 0 ↦ A) A).range,
    hochschildBimoduleCoboundary_zero_comp_constLinearEquivOfIsEmpty, LinearMap.range_comp,
    LinearMap.range_neg]

end Inner

section Cosimplicial

universe u v w

variable (R : Type u) (A : Type v) (M : Type w) [CommRing R] [Semiring A] [Algebra R A]
  [AddCommGroup M] [Module R M] [Module A M] [Module Aᵐᵒᵖ M] [IsScalarTower R A M]
  [IsScalarTower R Aᵐᵒᵖ M]

/-- The Hochschild cochains on the generating cofaces and codegeneracies of the simplex
category. -/
-- Public and exposed because the exposed body of `hochschildBimoduleCosimplicial` refers to it, so
-- that the terms of the cosimplicial module compute.
@[expose] def hochschildBimoduleQuiver : FreeSimplexQuiver ⥤q ModuleCat.{max v w} R where
  obj n := ModuleCat.of R ((Fin n.len → A) →ₘₗ[R] M)
  map f := match f with
    | .δ i => ModuleCat.ofHom (hochschildBimoduleCoface R A M i)
    | .σ i => ModuleCat.ofHom (hochschildBimoduleCodegeneracy R A M _ i)

/-- The lift of the quiver map to paths agrees with it on generators. -/
private lemma hochschildBimodulePaths_map {a b : FreeSimplexQuiver} (f : a ⟶ b) :
    (Paths.lift (hochschildBimoduleQuiver R A M)).map ((Paths.of _).map f) =
      (hochschildBimoduleQuiver R A M).map f :=
  Paths.lift_toPath _ f

variable [SMulCommClass A Aᵐᵒᵖ M]

/-- The cofaces and codegeneracies satisfy the relations presenting the simplex category. -/
private lemma hochschildBimodulePaths_respects :
    ∀ ⦃a b : Paths FreeSimplexQuiver⦄ (f g : a ⟶ b), FreeSimplexQuiver.homRel f g →
      (Paths.lift (hochschildBimoduleQuiver R A M)).map f =
        (Paths.lift (hochschildBimoduleQuiver R A M)).map g := by
  intro _ _ _ _ h
  cases h
  all_goals simp only [Functor.map_comp, hochschildBimodulePaths_map]
  -- Each relation is the image under `ModuleCat.ofHom` of the corresponding cosimplicial identity
  -- of linear maps, since `ModuleCat.ofHom` sends composites and identities to composites and
  -- identities by definition.
  case δ_comp_δ h =>
    exact congrArg ModuleCat.ofHom (hochschildBimoduleCoface_comp_hochschildBimoduleCoface h)
  case δ_comp_σ_of_le h =>
    exact congrArg ModuleCat.ofHom
      (hochschildBimoduleCodegeneracy_comp_hochschildBimoduleCoface_of_le h)
  case δ_comp_σ_self i =>
    exact congrArg ModuleCat.ofHom
      (hochschildBimoduleCodegeneracy_comp_hochschildBimoduleCoface_castSucc i)
  case δ_comp_σ_succ i =>
    exact congrArg ModuleCat.ofHom
      (hochschildBimoduleCodegeneracy_comp_hochschildBimoduleCoface_succ i)
  case δ_comp_σ_of_gt h =>
    exact congrArg ModuleCat.ofHom
      (hochschildBimoduleCodegeneracy_comp_hochschildBimoduleCoface_of_gt h)
  case σ_comp_σ h =>
    exact congrArg ModuleCat.ofHom
      (hochschildBimoduleCodegeneracy_comp_hochschildBimoduleCodegeneracy h)

/-- The Hochschild cosimplicial module `Y(A, M)` of an `R`-algebra `A` with coefficients in an
`A`-bimodule `M`: its term of degree `n` is the module of `R`-multilinear maps `Aⁿ → M`, its
cofaces are the cofaces of the Hochschild coboundary and its codegeneracies insert the unit as an
argument. -/
-- Exposed so that its terms unfold to the modules of cochains in the statements below.
@[expose] def hochschildBimoduleCosimplicial : CosimplicialObject (ModuleCat.{max v w} R) :=
  SimplexCategoryGenRel.fromSimplexCategory ⋙
    CategoryTheory.Quotient.lift _ (Paths.lift (hochschildBimoduleQuiver R A M))
      (by exact hochschildBimodulePaths_respects R A M)

/-- The term of degree `n` of the cosimplicial module is the module of `n`-cochains. -/
@[simp]
theorem hochschildBimoduleCosimplicial_obj (n : ℕ) :
    (hochschildBimoduleCosimplicial R A M).obj (SimplexCategory.mk n) =
      ModuleCat.of R ((Fin n → A) →ₘₗ[R] M) :=
  (rfl)

/-- The lifted presentation sends each generator to the corresponding coface or codegeneracy. -/
private lemma hochschildBimodulePresentation_map {a b : FreeSimplexQuiver} (f : a ⟶ b) :
    (CategoryTheory.Quotient.lift _ (Paths.lift (hochschildBimoduleQuiver R A M))
        (hochschildBimodulePaths_respects R A M)).map
      ((CategoryTheory.Quotient.functor _).map ((Paths.of _).map f)) =
      (hochschildBimoduleQuiver R A M).map f :=
  (CategoryTheory.Quotient.lift_map_functor_map ..).trans (hochschildBimodulePaths_map R A M f)

/-- The cofaces of the cosimplicial module are the cofaces of the Hochschild coboundary. -/
@[simp]
theorem hochschildBimoduleCosimplicial_δ {n : ℕ} (i : Fin (n + 2)) :
    (hochschildBimoduleCosimplicial R A M).δ i =
      ModuleCat.ofHom (hochschildBimoduleCoface R A M (n := n) i) :=
  -- `Y.δ i` unfolds to the lifted presentation applied to
  -- `fromSimplexCategory.map (SimplexCategory.δ i)`, the generator `δ i`.
  (congrArg (CategoryTheory.Quotient.lift _ (Paths.lift (hochschildBimoduleQuiver R A M))
      (hochschildBimodulePaths_respects R A M)).map
    (SimplexCategoryGenRel.fromSimplexCategory_map_δ i)).trans
    (hochschildBimodulePresentation_map R A M (FreeSimplexQuiver.δ i))

/-- The codegeneracies of the cosimplicial module insert the unit as an argument. -/
@[simp]
theorem hochschildBimoduleCosimplicial_σ {n : ℕ} (i : Fin (n + 1)) :
    (hochschildBimoduleCosimplicial R A M).σ i =
      ModuleCat.ofHom (hochschildBimoduleCodegeneracy R A M n i) :=
  -- As for the cofaces, through the generator `σ i`.
  (congrArg (CategoryTheory.Quotient.lift _ (Paths.lift (hochschildBimoduleQuiver R A M))
      (hochschildBimodulePaths_respects R A M)).map
    (SimplexCategoryGenRel.fromSimplexCategory_map_σ i)).trans
    (hochschildBimodulePresentation_map R A M (FreeSimplexQuiver.σ i))

end Cosimplicial

variable (R A M : Type*) [CommRing R] [Semiring A] [Algebra R A] [AddCommGroup M]
  [Module R M] [Module A M] [Module Aᵐᵒᵖ M] [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M]
  [SMulCommClass A Aᵐᵒᵖ M]

section Complex

/-- The Hochschild cochain complex `C⁰(A, M) → C¹(A, M) → ⋯` with coefficients in the bimodule
`M`: the alternating coface map complex of the Hochschild cosimplicial module. In degree `n` it is
the module of `R`-multilinear maps `Aⁿ → M` (`hochschildBimoduleCochainComplexXIso`), and its
differential is the Hochschild coboundary (`hochschildBimoduleCochainComplex_d`). -/
def hochschildBimoduleCochainComplex : CochainComplex (ModuleCat R) ℕ :=
  (AlgebraicTopology.alternatingCofaceMapComplex _).obj (hochschildBimoduleCosimplicial R A M)

/-- The degree-`n` term of the Hochschild cochain complex is the module of `n`-cochains. -/
def hochschildBimoduleCochainComplexXIso (n : ℕ) :
    (hochschildBimoduleCochainComplex R A M).X n ≅
      ModuleCat.of R ((Fin n → A) →ₘₗ[R] M) :=
  Iso.refl _

/-- The Hochschild cochain complex is the alternating coface map complex of the Hochschild
cosimplicial module. The identification is an isomorphism rather than the body of
`hochschildBimoduleCochainComplex`, so that the two constructions can be compared downstream
without unfolding the complex. -/
def hochschildBimoduleCochainComplexIsoAlternatingCofaceMapComplex :
    hochschildBimoduleCochainComplex R A M ≅
      (AlgebraicTopology.alternatingCofaceMapComplex _).obj
        (hochschildBimoduleCosimplicial R A M) :=
  Iso.refl _

/-- In each degree, the identification of the Hochschild cochain complex with the alternating
coface map complex is the identification of its term with the module of cochains. -/
@[simp]
theorem hochschildBimoduleCochainComplexIsoAlternatingCofaceMapComplex_hom_f (n : ℕ) :
    (hochschildBimoduleCochainComplexIsoAlternatingCofaceMapComplex R A M).hom.f n =
      (hochschildBimoduleCochainComplexXIso R A M n).hom :=
  (rfl)

/-- In each degree, the inverse identification is the inverse of the identification of the term
of the Hochschild cochain complex with the module of cochains. -/
@[simp]
theorem hochschildBimoduleCochainComplexIsoAlternatingCofaceMapComplex_inv_f (n : ℕ) :
    (hochschildBimoduleCochainComplexIsoAlternatingCofaceMapComplex R A M).inv.f n =
      (hochschildBimoduleCochainComplexXIso R A M n).inv :=
  (rfl)

variable {R A M} in
/-- Two elements of the Hochschild cochain complex are equal exactly when their underlying
cochains are. -/
theorem hochschildBimoduleCochainComplex_X_ext_iff {n : ℕ}
    {x y : (hochschildBimoduleCochainComplex R A M).X n} :
    x = y ↔ (hochschildBimoduleCochainComplexXIso R A M n).hom x =
      (hochschildBimoduleCochainComplexXIso R A M n).hom y :=
  (hochschildBimoduleCochainComplexXIso R A M n).toLinearEquiv.injective.eq_iff.symm

/-- Under the identifications `hochschildBimoduleCochainComplexXIso`, the differential of the
Hochschild cochain complex is the Hochschild coboundary. -/
@[reassoc, elementwise]
theorem hochschildBimoduleCochainComplex_d (n : ℕ) :
    (hochschildBimoduleCochainComplex R A M).d n (n + 1) ≫
        (hochschildBimoduleCochainComplexXIso R A M (n + 1)).hom =
      (hochschildBimoduleCochainComplexXIso R A M n).hom ≫
        ModuleCat.ofHom (hochschildBimoduleCoboundary R A M n) := by
  -- The differential is the alternating sum of the cofaces of the cosimplicial module, which are
  -- the cofaces of the Hochschild coboundary.
  have h : (hochschildBimoduleCochainComplex R A M).d n (n + 1) =
      ModuleCat.ofHom (hochschildBimoduleCoboundary R A M n) := by
    refine (AlgebraicTopology.AlternatingCofaceMapComplex.obj_d_eq
      (hochschildBimoduleCosimplicial R A M) n).trans (ModuleCat.hom_ext ?_)
    refine (ModuleCat.hom_sum _ _).trans ?_
    refine (Finset.sum_congr rfl fun i _ ↦ (ModuleCat.hom_zsmul _ _).trans
      (congrArg _ (congrArg ModuleCat.Hom.hom (hochschildBimoduleCosimplicial_δ R A M i)))).trans ?_
    rw [hochschildBimoduleCoboundary_eq_sum]
    -- Both sides are `ModuleCat.hom_ofHom`, which holds by `rfl` but does not fire as a rewrite
    -- here: the morphisms are typed between the terms of the cosimplicial module, which are only
    -- definitionally the modules of cochains (`hochschildBimoduleCosimplicial_obj`).
    rfl
  -- The identifications `hochschildBimoduleCochainComplexXIso` are identities.
  rw [h]
  exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The alternating sum of the cofaces of the Hochschild cosimplicial module is the Hochschild
coboundary, as a morphism of modules. -/
theorem objD_hochschildBimoduleCosimplicial (n : ℕ) :
    AlgebraicTopology.AlternatingCofaceMapComplex.objD (hochschildBimoduleCosimplicial R A M) n =
      ModuleCat.ofHom (hochschildBimoduleCoboundary R A M n) := by
  rw [← AlgebraicTopology.alternatingCofaceMapComplex_obj_d]
  have h := (hochschildBimoduleCochainComplexIsoAlternatingCofaceMapComplex R A M).hom.comm
    n (n + 1)
  rw [hochschildBimoduleCochainComplexIsoAlternatingCofaceMapComplex_hom_f,
    hochschildBimoduleCochainComplexIsoAlternatingCofaceMapComplex_hom_f] at h
  exact (cancel_epi (hochschildBimoduleCochainComplexXIso R A M n).hom).1
    (h.trans (hochschildBimoduleCochainComplex_d R A M n))

variable {R A M} in
/-- The alternating sum of the cofaces of the Hochschild cosimplicial module is the Hochschild
coboundary. -/
theorem objD_hochschildBimoduleCosimplicial_apply {n : ℕ} (ψ : (Fin n → A) →ₘₗ[R] M) :
    AlgebraicTopology.AlternatingCofaceMapComplex.objD (hochschildBimoduleCosimplicial R A M) n ψ =
      hochschildBimoduleCoboundary R A M n ψ :=
  ConcreteCategory.congr_hom (objD_hochschildBimoduleCosimplicial R A M n) ψ

variable {R A M} in
/-- An element of the Hochschild cochain complex is killed by the differential exactly when its
underlying cochain is a Hochschild cocycle. -/
theorem hochschildBimoduleCochainComplex_d_eq_zero_iff {n : ℕ}
    (y : (hochschildBimoduleCochainComplex R A M).X n) :
    (hochschildBimoduleCochainComplex R A M).d n (n + 1) y = 0 ↔
      (hochschildBimoduleCochainComplexXIso R A M n).hom y ∈
        hochschildBimoduleCocycles R A M n := by
  rw [mem_hochschildBimoduleCocycles_iff,
    ← (hochschildBimoduleCochainComplex R A M).moduleCat_d_inv_eq_zero_iff
      (hochschildBimoduleCoboundary R A M) (hochschildBimoduleCochainComplex_d R A M),
    Iso.hom_inv_id_apply]

end Complex

/-- The **Hochschild cohomology** `HHⁿ(A, M)` of `A` with coefficients in the bimodule `M`, the
cohomology of the Hochschild cochain complex. For `M = A` it is `HHⁿ(A, A)`. -/
abbrev hochschildBimoduleCohomology (n : ℕ) : ModuleCat R :=
  (hochschildBimoduleCochainComplex R A M).homology n

private theorem mem_hochschildBimoduleCocycles_iff_complex (n : ℕ)
    (ψ : (Fin n → A) →ₘₗ[R] M) :
    ψ ∈ hochschildBimoduleCocycles R A M n ↔
      (hochschildBimoduleCochainComplex R A M).d n (n + 1)
        ((hochschildBimoduleCochainComplexXIso R A M n).inv ψ) = 0 := by
  rw [hochschildBimoduleCochainComplex_d_eq_zero_iff, Iso.inv_hom_id_apply]

private theorem mem_hochschildBimoduleCoboundaries_iff_complex (n : ℕ)
    (ψ : (Fin n → A) →ₘₗ[R] M) :
    ψ ∈ hochschildBimoduleCoboundaries R A M n ↔
      ∃ y : (hochschildBimoduleCochainComplex R A M).X ((ComplexShape.up ℕ).prev n),
        (hochschildBimoduleCochainComplex R A M).d ((ComplexShape.up ℕ).prev n) n y =
          (hochschildBimoduleCochainComplexXIso R A M n).inv ψ :=
  (hochschildBimoduleCochainComplex R A M).moduleCat_mem_iff_exists_d_eq_inv
    (hochschildBimoduleCoboundaries R A M) (hochschildBimoduleCoboundary R A M)
    (hochschildBimoduleCochainComplex_d R A M) (hochschildBimoduleCoboundaries_zero R A M)
    (hochschildBimoduleCoboundaries_succ R A M) n ψ

namespace hochschildBimoduleCohomology

/-- The Hochschild cohomology class of a Hochschild cocycle. -/
def mk (n : ℕ) : hochschildBimoduleCocycles R A M n →ₗ[R] hochschildBimoduleCohomology R A M n :=
  (hochschildBimoduleCochainComplex R A M).moduleCatCohomologyClassOfIso
    (fun n ↦ (Fin n → A) →ₘₗ[R] M) (hochschildBimoduleCocycles R A M)
    (hochschildBimoduleCochainComplexXIso R A M)
    (mem_hochschildBimoduleCocycles_iff_complex R A M) n

/-- The class of a Hochschild cocycle `ψ` is the homology class of any cycle of the Hochschild
cochain complex whose underlying cochain is `ψ`. -/
theorem mk_eq_homologyπ {n : ℕ} (ψ : hochschildBimoduleCocycles R A M n)
    (z : (hochschildBimoduleCochainComplex R A M).cycles n)
    (hz : (hochschildBimoduleCochainComplexXIso R A M n).hom
      ((hochschildBimoduleCochainComplex R A M).iCycles n z) = ψ) :
    mk R A M n ψ = (hochschildBimoduleCochainComplex R A M).homologyπ n z :=
  (hochschildBimoduleCochainComplex R A M).moduleCatCohomologyClassOfIso_eq_homologyπ
    (fun n ↦ (Fin n → A) →ₘₗ[R] M) (hochschildBimoduleCocycles R A M)
    (hochschildBimoduleCochainComplexXIso R A M)
    (mem_hochschildBimoduleCocycles_iff_complex R A M) ψ z hz

/-- Every Hochschild cohomology class is the class of a Hochschild cocycle. -/
theorem mk_surjective (n : ℕ) : Function.Surjective (mk R A M n) :=
  (hochschildBimoduleCochainComplex R A M).moduleCatCohomologyClassOfIso_surjective
    (fun n ↦ (Fin n → A) →ₘₗ[R] M) (hochschildBimoduleCocycles R A M)
    (hochschildBimoduleCochainComplexXIso R A M)
    (mem_hochschildBimoduleCocycles_iff_complex R A M) n

/-- A Hochschild cocycle has zero class exactly when it is a Hochschild coboundary. -/
@[simp]
theorem mk_eq_zero_iff (n : ℕ) (ψ : hochschildBimoduleCocycles R A M n) :
    mk R A M n ψ = 0 ↔
      (ψ : (Fin n → A) →ₘₗ[R] M) ∈ hochschildBimoduleCoboundaries R A M n :=
  (hochschildBimoduleCochainComplex R A M).moduleCatCohomologyClassOfIso_eq_zero_iff
    (fun n ↦ (Fin n → A) →ₘₗ[R] M) (hochschildBimoduleCocycles R A M)
    (hochschildBimoduleCoboundaries R A M) (hochschildBimoduleCochainComplexXIso R A M)
    (mem_hochschildBimoduleCocycles_iff_complex R A M)
    (mem_hochschildBimoduleCoboundaries_iff_complex R A M) n ψ

/-- Two Hochschild cocycles have the same class exactly when they differ by a Hochschild
coboundary. -/
theorem mk_eq_mk_iff (n : ℕ) (ψ φ : hochschildBimoduleCocycles R A M n) :
    mk R A M n ψ = mk R A M n φ ↔
      (ψ : (Fin n → A) →ₘₗ[R] M) - φ ∈
        hochschildBimoduleCoboundaries R A M n :=
  (hochschildBimoduleCochainComplex R A M).moduleCatCohomologyClassOfIso_eq_iff
    (fun n ↦ (Fin n → A) →ₘₗ[R] M) (hochschildBimoduleCocycles R A M)
    (hochschildBimoduleCoboundaries R A M) (hochschildBimoduleCochainComplexXIso R A M)
    (mem_hochschildBimoduleCocycles_iff_complex R A M)
    (mem_hochschildBimoduleCoboundaries_iff_complex R A M) n ψ φ

variable {R A M} {N : Type*} [AddCommGroup N] [Module R N]

/-- Linear maps out of Hochschild cohomology are determined by their values on classes of
cocycles. -/
@[ext]
theorem linearMap_ext {n : ℕ} {f g : hochschildBimoduleCohomology R A M n →ₗ[R] N}
    (h : f ∘ₗ mk R A M n = g ∘ₗ mk R A M n) : f = g :=
  LinearMap.ext fun z ↦ by
    obtain ⟨ψ, rfl⟩ := mk_surjective R A M n z
    exact LinearMap.congr_fun h ψ

/-- A linear map on Hochschild cocycles vanishing on coboundaries descends to Hochschild
cohomology. -/
def desc (n : ℕ) (f : hochschildBimoduleCocycles R A M n →ₗ[R] N)
    (hf : ∀ ψ : hochschildBimoduleCocycles R A M n,
      (ψ : (Fin n → A) →ₘₗ[R] M) ∈ hochschildBimoduleCoboundaries R A M n →
        f ψ = 0) :
    hochschildBimoduleCohomology R A M n →ₗ[R] N :=
  (mk R A M n).liftOfSurjective (mk_surjective R A M n)
    ⟨f, fun ψ hψ ↦ LinearMap.mem_ker.2
      (hf ψ ((mk_eq_zero_iff R A M n ψ).1 (LinearMap.mem_ker.1 hψ)))⟩

/-- The descended map evaluates on a class by evaluating on its representative. -/
@[simp]
theorem desc_mk (n : ℕ) (f : hochschildBimoduleCocycles R A M n →ₗ[R] N)
    (hf : ∀ ψ : hochschildBimoduleCocycles R A M n,
      (ψ : (Fin n → A) →ₘₗ[R] M) ∈ hochschildBimoduleCoboundaries R A M n →
        f ψ = 0)
    (ψ : hochschildBimoduleCocycles R A M n) :
    desc n f hf (mk R A M n ψ) = f ψ :=
  LinearMap.equivOfSurjective_apply _ _

/-- The descended map composed with the class map is the original map. -/
@[simp]
theorem desc_comp_mk (n : ℕ) (f : hochschildBimoduleCocycles R A M n →ₗ[R] N)
    (hf : ∀ ψ : hochschildBimoduleCocycles R A M n,
      (ψ : (Fin n → A) →ₘₗ[R] M) ∈ hochschildBimoduleCoboundaries R A M n →
        f ψ = 0) :
    desc n f hf ∘ₗ mk R A M n = f :=
  LinearMap.ext (desc_mk n f hf)

variable (R A M) in
/-- A degree-one cocycle has zero class exactly when it is an inner derivation. -/
theorem mk_one_eq_zero_iff (ψ : hochschildBimoduleCocycles R A M 1) :
    mk R A M 1 ψ = 0 ↔ ∃ m : M, ∀ a : A, ψ.val (fun _ ↦ a) = a • m - op a • m := by
  rw [mk_eq_zero_iff, mem_hochschildBimoduleCoboundaries_one_iff]

variable (R A M) in
/-- In degree zero there are no coboundaries, so distinct cocycles have distinct classes. -/
theorem mk_zero_injective : Function.Injective (mk R A M 0) := fun ψ φ h ↦ Subtype.ext <|
  sub_eq_zero.mp (by
    simpa only [hochschildBimoduleCoboundaries_zero, Submodule.mem_bot] using
      (mk_eq_mk_iff R A M 0 ψ φ).1 h)

variable (R A M) in
/-- Degree-zero Hochschild cohomology is the module of degree-zero cocycles, the centre of `M`:
there are no degree-zero coboundaries. -/
def zeroEquiv : hochschildBimoduleCocycles R A M 0 ≃ₗ[R] hochschildBimoduleCohomology R A M 0 :=
  LinearEquiv.ofBijective (mk R A M 0) ⟨mk_zero_injective R A M, mk_surjective R A M 0⟩

/-- The identification of degree-zero cohomology with the cocycles is the class map. -/
@[simp]
theorem zeroEquiv_apply (ψ : hochschildBimoduleCocycles R A M 0) :
    zeroEquiv R A M ψ = mk R A M 0 ψ :=
  (rfl)

/-- The inverse of `zeroEquiv` recovers a degree-zero cocycle from its class. -/
@[simp]
theorem zeroEquiv_symm_mk (ψ : hochschildBimoduleCocycles R A M 0) :
    (zeroEquiv R A M).symm (mk R A M 0 ψ) = ψ :=
  (zeroEquiv R A M).symm_apply_apply ψ

end hochschildBimoduleCohomology

end TauCeti

end
