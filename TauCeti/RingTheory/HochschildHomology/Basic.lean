/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.AlgebraicTopology.SimplexCategory.ToMkOne
public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import TauCeti.Algebra.Algebra.BimoduleCommutator
public import TauCeti.Algebra.Homology.ModuleCat.Basic
public import TauCeti.AlgebraicTopology.SimplexCategory.GeneratorsRelations
public import TauCeti.LinearAlgebra.Multilinear.ContractNth
public import TauCeti.LinearAlgebra.Multilinear.Curry
public import TauCeti.RingTheory.HochschildCohomology.Coboundary
import TauCeti.Data.Fin.SuccAbove
import TauCeti.Data.Fin.Tuple.Basic
import TauCeti.LinearAlgebra.PiTensorProduct.Fin

/-!
# The Hochschild simplicial module and Hochschild homology

Let `A` be an algebra over a commutative ring `k` and `M` an `A`-bimodule, written as a left
`A`-module and a left `Aᵐᵒᵖ`-module whose actions commute, the right action of `a` being
`op a • m`. The Hochschild chains of `A` with coefficients in `M` are the `k`-modules
`Cₙ(A, M) = M ⊗[k] A^{⊗n}`. Their faces `dᵢ : Cₙ₊₁(A, M) → Cₙ(A, M)` are

* `d₀(m ⊗ a₀ ⊗ ⋯ ⊗ aₙ) = m a₀ ⊗ a₁ ⊗ ⋯ ⊗ aₙ`,
* `dᵢ(m ⊗ a₀ ⊗ ⋯ ⊗ aₙ) = m ⊗ ⋯ ⊗ aᵢ₋₁ aᵢ ⊗ ⋯` for `0 < i < n + 1`,
* `dₙ₊₁(m ⊗ a₀ ⊗ ⋯ ⊗ aₙ) = aₙ m ⊗ a₀ ⊗ ⋯ ⊗ aₙ₋₁`,

and their degeneracies `sⱼ : Cₙ(A, M) → Cₙ₊₁(A, M)` insert the unit `1` at position `j`. They
satisfy the simplicial identities, so they form a simplicial `k`-module `X(A, M)`. The Hochschild
chain complex is its alternating face map complex, whose differential is the Hochschild boundary
`b = ∑ᵢ (-1)ⁱ dᵢ`, and Hochschild homology `HHₙ(A, M)` is the homology of this complex. In degree
one, `b(m ⊗ a) = m a - a m`.

On pure tensors the faces are the coface formulas `TauCeti.hochschildBimoduleCofaceFun` of the
Hochschild coboundary, read with values in functions of `m`: the right and left actions of `A` on
`M` act on such functions by precomposition. The face identities are therefore the cosimplicial
identities `TauCeti.hochschildBimoduleCofaceFun_hochschildBimoduleCofaceFun` of the coboundary, and
the identities between faces and degeneracies are their companions for insertions,
`TauCeti.hochschildBimoduleCofaceFun_castSucc_insertNth_succ` and the lemmas following it. The
simplicial module is assembled from its faces and degeneracies through Mathlib's presentation
`SimplexCategoryGenRel` of the simplex category, as in `TauCeti.Comodule.hochschildCosimplicial`.

Every element of `HHₙ(A, M)` is the class of a cycle (`HomologicalComplex.homologyπ` is surjective,
`HomologicalComplex.moduleCat_homologyπ_surjective`), and two cycles have the same class exactly
when their difference is the Hochschild boundary of a chain
(`TauCeti.hochschildChainComplex_homologyπ_eq_iff`).

## Main definitions

* `TauCeti.hochschildChains`: the chains `M ⊗[k] A^{⊗n}`.
* `TauCeti.hochschildChainFace`, `TauCeti.hochschildChainDegeneracy`: the faces and degeneracies.
* `TauCeti.hochschildSimplicial`: the Hochschild simplicial module `X(A, M)`.
* `TauCeti.hochschildChainComplex`: the Hochschild chain complex `C•(A, M)`.
* `TauCeti.hochschildBoundary`: the Hochschild boundary `b`.
* `TauCeti.hochschildHomology`: Hochschild homology `HHₙ(A, M)`.
* `TauCeti.hochschildChainsZeroEquiv`: the identification `C₀(A, M) ≃ M`.
* `TauCeti.hochschildHomologyZeroMk`: the class map `M → HH₀(A, M)`.
* `TauCeti.quotientBimoduleCommutatorEquivHochschildHomologyZero`: the identification
  `M / [A, M] ≃ HH₀(A, M)`.
* `TauCeti.hochschildHomologyZeroEquiv`: the identification `HH₀(A, M) ≃ M` for a symmetric
  bimodule.

## Main results

* `TauCeti.hochschildChainFace_comp_hochschildChainFace`,
  `TauCeti.hochschildChainDegeneracy_comp_hochschildChainDegeneracy` and the four lemmas
  following the first one, which relate faces to degeneracies: the simplicial identities.
* `TauCeti.hochschildSimplicial_map_toMk₁_op_tmul_tprod`: the simplicial operators from chains of
  degree one fill all entries but one with the unit.
* `TauCeti.hochschildChainComplex_d`: the differential of the chain complex is `b`.
* `TauCeti.hochschildBoundary_tmul_tprod`: the explicit formula for `b` on pure tensors.
* `TauCeti.hochschildBoundary_self_tmul_tprod`: the formula for `b` with coefficients in the algebra
  itself, through the faces `TauCeti.hochschildFace` of the cyclic theory.
* `TauCeti.hochschildChainsZeroEquiv_hochschildBoundary_zero`: `b(m ⊗ a) = m a - a m` in degree one.
* `TauCeti.map_hochschildChainsZeroEquiv_range_hochschildBoundary_zero`,
  `TauCeti.hochschildChainComplex_homologyπ_zero_eq_zero_iff`: the boundaries in degree zero are the
  commutators `[A, M]`, so a class in `HH₀(A, M)` vanishes exactly when it is represented by one.
* `TauCeti.hochschildBoundary_hochschildBoundary`,
  `TauCeti.hochschildBoundary_comp_hochschildBoundary`: `b ∘ b = 0`.
* `TauCeti.isZero_hochschildHomology_succ_of_exact`: `HHₙ₊₁(A, M) = 0` if the cycles of degree
  `n + 1` are boundaries.
* `TauCeti.hochschildBoundary_zero_eq_zero`: for a symmetric bimodule, such as a commutative
  algebra with coefficients in itself, the boundary out of degree one vanishes.
* `TauCeti.hochschildHomologyZeroMk_surjective`, `TauCeti.ker_hochschildHomologyZeroMk`: every class
  in `HH₀(A, M)` is the class of an element of `M`, which is unique up to the commutators
  `m a - a m`. It is unique for a symmetric bimodule (`TauCeti.hochschildHomologyZeroMk_injective`).
* `TauCeti.hochschildChainsZeroEquiv_hochschildBoundary_matrix`: for `A = M = Mat₂(k)`,
  `b(E₁₂ ⊗ E₂₁) = E₁₁ - E₂₂`, which is nonzero when `k` is nontrivial.

## References

* G. Hochschild, *On the cohomology groups of an associative algebra*, Ann. of Math. 46 (1945).
* H. Cartan and S. Eilenberg, *Homological Algebra*, Chapter IX.
* J.-L. Loday, *Cyclic Homology*, §1.1.
* C. A. Weibel, *An Introduction to Homological Algebra*, §9.1.
* V. Ginzburg, *Lectures on noncommutative geometry*, §5.1.
-/

public section

open CategoryTheory MulOpposite PiTensorProduct
open scoped TensorProduct

namespace TauCeti

universe u

variable (k A M : Type u) [CommRing k] [Ring A] [Algebra k A] [AddCommGroup M] [Module k M]

/-- The Hochschild `n`-chains `Cₙ(A, M) = M ⊗[k] A^{⊗n}` of a `k`-algebra `A` with coefficients in
an `A`-bimodule `M`. -/
abbrev hochschildChains (n : ℕ) : Type u :=
  M ⊗[k] ⨂[k]^n A

/-! ### Faces and degeneracies -/

section Degeneracies

/-- The pure chain `m ⊗ a₁ ⊗ ⋯ ⊗ aₙ`, multilinear in `(a₁, …, aₙ)` with values in linear maps
of `m`. -/
private noncomputable def pureChain (n : ℕ) :
    (Fin n → A) →ₘₗ[k] (M →ₗ[k] hochschildChains k A M n) :=
  (TensorProduct.mk k M (⨂[k]^n A)).flip.compMultilinearMap (tprod k)

private theorem pureChain_apply {n : ℕ} (a : Fin n → A) (m : M) :
    pureChain k A M n a m = m ⊗ₜ tprod k a :=
  (rfl)

/-- The `j`-th degeneracy `sⱼ : Cₙ(A, M) → Cₙ₊₁(A, M)` of the Hochschild chains, inserting the
unit at position `j`. -/
noncomputable def hochschildChainDegeneracy (n : ℕ) (j : Fin (n + 1)) :
    hochschildChains k A M n →ₗ[k] hochschildChains k A M (n + 1) :=
  LinearMap.lTensor M (PiTensorProduct.insertNth k (fun _ ↦ A) j 1)

variable {k A M}

/-- The degeneracy `sⱼ` inserts the unit at position `j`. -/
@[simp]
theorem hochschildChainDegeneracy_tmul_tprod {n : ℕ} (j : Fin (n + 1)) (m : M) (a : Fin n → A) :
    hochschildChainDegeneracy k A M n j (m ⊗ₜ tprod k a) =
      m ⊗ₜ tprod k (j.insertNth (α := fun _ ↦ A) 1 a) := by
  simp [hochschildChainDegeneracy]

/-- Two semilinear maps out of the Hochschild chains agree once they agree on pure tensors. -/
theorem hochschildChains_hom_ext {k' N : Type*} [CommRing k'] {σ : k →+* k'} [AddCommGroup N]
    [Module k' N] {n : ℕ} {f g : hochschildChains k A M n →ₛₗ[σ] N}
    (h : ∀ (m : M) (a : Fin n → A), f (m ⊗ₜ tprod k a) = g (m ⊗ₜ tprod k a)) : f = g :=
  TensorProduct.ext <| LinearMap.ext fun m ↦ PiTensorProduct.ext <| MultilinearMap.ext (h m)

/-- Two linear maps out of a tensor product of two modules of Hochschild chains agree once they
agree on the tensors of two pure chains. -/
theorem hochschildChains_tensor_hom_ext {B M' : Type u} [Ring B] [Algebra k B] [AddCommGroup M']
    [Module k M'] {N : Type*} [AddCommGroup N] [Module k N] {n n' : ℕ}
    {f g : hochschildChains k A M n ⊗[k] hochschildChains k B M' n' →ₗ[k] N}
    (h : ∀ (m : M) (a : Fin n → A) (m' : M') (b : Fin n' → B),
      f ((m ⊗ₜ tprod k a) ⊗ₜ (m' ⊗ₜ tprod k b)) = g ((m ⊗ₜ tprod k a) ⊗ₜ (m' ⊗ₜ tprod k b))) :
    f = g :=
  TensorProduct.ext <| hochschildChains_hom_ext fun m a ↦ hochschildChains_hom_ext (h m a)

/-- The simplicial identity `sᵢ ∘ sⱼ = sⱼ₊₁ ∘ sᵢ` for `i ≤ j`. -/
theorem hochschildChainDegeneracy_comp_hochschildChainDegeneracy {n : ℕ} {i j : Fin (n + 1)}
    (hij : i ≤ j) :
    hochschildChainDegeneracy k A M (n + 1) i.castSucc ∘ₗ hochschildChainDegeneracy k A M n j =
      hochschildChainDegeneracy k A M (n + 1) j.succ ∘ₗ hochschildChainDegeneracy k A M n i := by
  refine hochschildChains_hom_ext fun m a ↦ ?_
  simp only [LinearMap.comp_apply, hochschildChainDegeneracy_tmul_tprod]
  rw [Fin.insertNth_insertNth,
    Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.2 hij),
    Fin.predAbove_castSucc_of_le _ _ hij]

variable (k A M) in
/-- The Hochschild chains of degree zero are the coefficients: `C₀(A, M) = M ⊗[k] k ≃ M`. -/
noncomputable def hochschildChainsZeroEquiv : hochschildChains k A M 0 ≃ₗ[k] M :=
  (LinearEquiv.lTensor M (PiTensorProduct.isEmptyEquiv (Fin 0))) ≪≫ₗ TensorProduct.rid k M

/-- The identification `C₀(A, M) ≃ M` sends `m ⊗ ()` to `m`. -/
@[simp]
theorem hochschildChainsZeroEquiv_tmul_tprod (m : M) (a : Fin 0 → A) :
    hochschildChainsZeroEquiv k A M (m ⊗ₜ tprod k a) = m := by
  simp [hochschildChainsZeroEquiv]

/-- The inverse of the identification `C₀(A, M) ≃ M` sends `m` to `m ⊗ ()`. -/
@[simp]
theorem hochschildChainsZeroEquiv_symm_apply (m : M) :
    (hochschildChainsZeroEquiv k A M).symm m = m ⊗ₜ tprod k (isEmptyElim : Fin 0 → A) :=
  (LinearEquiv.symm_apply_eq _).2 (hochschildChainsZeroEquiv_tmul_tprod m _).symm

end Degeneracies

variable [Module A M] [Module Aᵐᵒᵖ M] [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M]

section Faces

/-- The zeroth face `m ⊗ a₀ ⊗ ⋯ ⊗ aₙ ↦ m a₀ ⊗ a₁ ⊗ ⋯ ⊗ aₙ`, before tensoring. -/
private noncomputable def leftFace (n : ℕ) :
    (Fin (n + 1) → A) →ₘₗ[k] (M →ₗ[k] hochschildChains k A M n) :=
  (multilinearCurryFirstEquiv (RingHom.id k) (fun _ : Fin (n + 1) ↦ A) _).symm
    (((LinearMap.llcomp k M M (hochschildChains k A M n)).compl₂
      ((Algebra.lsmul k k M).toLinearMap ∘ₗ (opLinearEquiv k (M := A)).toLinearMap)
      ).compMultilinearMap (pureChain k A M n))

/-- The last face `m ⊗ a₀ ⊗ ⋯ ⊗ aₙ ↦ aₙ m ⊗ a₀ ⊗ ⋯ ⊗ aₙ₋₁`, before tensoring. -/
private noncomputable def rightFace (n : ℕ) :
    (Fin (n + 1) → A) →ₘₗ[k] (M →ₗ[k] hochschildChains k A M n) :=
  MultilinearMap.uncurryRight (M := fun _ : Fin (n + 1) ↦ A)
    (((LinearMap.llcomp k M M (hochschildChains k A M n)).compl₂
      (Algebra.lsmul k k M (A := A)).toLinearMap).compMultilinearMap (pureChain k A M n))

/-- The `i`-th face, before tensoring: the zeroth and last faces act on the coefficient, and the
inner faces multiply two adjacent entries. -/
private noncomputable def faceMultilinear (n : ℕ) (i : Fin (n + 2)) :
    (Fin (n + 1) → A) →ₘₗ[k] (M →ₗ[k] hochschildChains k A M n) :=
  Fin.cases (leftFace k A M n)
    (Fin.lastCases (rightFace k A M n) fun j ↦ (pureChain k A M n).compContractNth j) i

/-- The `i`-th face `dᵢ : Cₙ₊₁(A, M) → Cₙ(A, M)` of the Hochschild chains: the zeroth face
multiplies the coefficient on the right by the first entry, the last face multiplies it on the
left by the last entry, and the others multiply two adjacent entries. -/
noncomputable def hochschildChainFace (n : ℕ) (i : Fin (n + 2)) :
    hochschildChains k A M (n + 1) →ₗ[k] hochschildChains k A M n :=
  TensorProduct.lift (PiTensorProduct.lift (faceMultilinear k A M n i)).flip

variable {k A M}

/-- On pure tensors, the faces are the coface formulas of the Hochschild coboundary, with values in
functions of the coefficient, on which `A` acts by precomposition with its actions on `M`. -/
theorem hochschildChainFace_tmul_tprod {n : ℕ} (i : Fin (n + 2)) (m : M) (a : Fin (n + 1) → A) :
    hochschildChainFace k A M n i (m ⊗ₜ tprod k a) =
      hochschildBimoduleCofaceFun (M := M → hochschildChains k A M n)
        (fun x φ m ↦ φ (op x • m)) (fun x φ m ↦ φ (x • m)) (fun b m ↦ m ⊗ₜ[k] tprod k b) i a m := by
  simp only [hochschildChainFace, TensorProduct.lift.tmul, LinearMap.flip_apply,
    PiTensorProduct.lift.tprod, faceMultilinear]
  induction i using Fin.cases with
  | zero => simp [leftFace, pureChain_apply]
  | succ i =>
    induction i using Fin.lastCases with
    | last =>
      rw [Fin.cases_succ, Fin.lastCases_last, Fin.succ_last, hochschildBimoduleCofaceFun_last]
      simp [rightFace, pureChain_apply]
    | cast j => simp [pureChain_apply]

/-- The zeroth face multiplies the coefficient on the right by the first entry. -/
@[simp]
theorem hochschildChainFace_zero_tmul_tprod {n : ℕ} (m : M) (a : Fin (n + 1) → A) :
    hochschildChainFace k A M n 0 (m ⊗ₜ tprod k a) = (op (a 0) • m) ⊗ₜ tprod k (Fin.tail a) := by
  rw [hochschildChainFace_tmul_tprod, hochschildBimoduleCofaceFun_zero]

/-- The last face multiplies the coefficient on the left by the last entry. -/
@[simp]
theorem hochschildChainFace_last_tmul_tprod {n : ℕ} (m : M) (a : Fin (n + 1) → A) :
    hochschildChainFace k A M n (Fin.last (n + 1)) (m ⊗ₜ tprod k a) =
      (a (Fin.last n) • m) ⊗ₜ tprod k (Fin.init a) := by
  rw [hochschildChainFace_tmul_tprod, hochschildBimoduleCofaceFun_last]

/-- The inner faces multiply two adjacent entries. -/
@[simp]
theorem hochschildChainFace_castSucc_succ_tmul_tprod {n : ℕ} (j : Fin n) (m : M)
    (a : Fin (n + 1) → A) :
    hochschildChainFace k A M n j.castSucc.succ (m ⊗ₜ tprod k a) =
      m ⊗ₜ tprod k (Fin.contractNth j.castSucc (· * ·) a) := by
  rw [hochschildChainFace_tmul_tprod, hochschildBimoduleCofaceFun_castSucc_succ]

/-- A Hochschild face of a chain `a₀ ⊗ a₁ ⊗ ⋯ ⊗ aₙ₊₁` with coefficients in the algebra itself is the
corresponding Hochschild face of the tuple `(a₀, …, aₙ₊₁)`. -/
theorem hochschildChainFace_self_tmul_tprod {n : ℕ} (i : Fin (n + 2)) (a₀ : A)
    (a : Fin (n + 1) → A) :
    hochschildChainFace k A A n i (a₀ ⊗ₜ tprod k a) =
      hochschildFace i (Fin.cons a₀ a) 0 ⊗ₜ
        tprod k (Fin.tail (hochschildFace i (Fin.cons a₀ a))) := by
  induction i using Fin.lastCases with
  | last =>
    rw [hochschildChainFace_last_tmul_tprod, hochschildFace_last, Fin.cons_zero, Fin.tail_cons,
      ← Fin.succ_last, Fin.cons_succ, smul_eq_mul]
    -- The remaining tuples `(a₁, …, aₙ)` agree entry by entry.
    exact congrArg (fun b ↦ (a (Fin.last n) * a₀) ⊗ₜ[k] tprod k b)
      (funext fun j ↦ (Fin.cons_succ (α := fun _ ↦ A) a₀ a j.castSucc).symm)
  | cast j =>
    rw [hochschildFace_castSucc]
    induction j using Fin.cases with
    | zero =>
      rw [Fin.castSucc_zero, hochschildChainFace_zero_tmul_tprod, Fin.contractNth_zero_cons,
        Fin.cons_zero, Fin.tail_cons, op_smul_eq_mul]
    | succ j =>
      rw [← Fin.succ_castSucc, hochschildChainFace_castSucc_succ_tmul_tprod,
        Fin.contractNth_succ_cons, Fin.cons_zero, Fin.tail_cons]

/-- A map applied to a coface formula with values in functions of the coefficient is the coface
formula of the composite. -/
private theorem apply_hochschildBimoduleCofaceFun {X Y : Type*} (g : X → Y) {p : ℕ}
    (F : (Fin p → A) → M → X) (i : Fin (p + 2)) (a : Fin (p + 1) → A) (m : M) :
    g (hochschildBimoduleCofaceFun (M := M → X) (fun x φ m ↦ φ (op x • m))
        (fun x φ m ↦ φ (x • m)) F i a m) =
      hochschildBimoduleCofaceFun (M := M → Y) (fun x φ m ↦ φ (op x • m))
        (fun x φ m ↦ φ (x • m)) (fun b m ↦ g (F b m)) i a m :=
  congrFun (congrFun (comp_hochschildBimoduleCofaceFun (fun φ ↦ g ∘ φ) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) F i) a) m

end Faces

/-! ### The simplicial identities -/

section SimplicialIdentities

variable {k A M} [SMulCommClass A Aᵐᵒᵖ M] {n : ℕ}

/-- The simplicial identity `dᵢ ∘ dⱼ₊₁ = dⱼ ∘ dᵢ` for `i ≤ j`. -/
theorem hochschildChainFace_comp_hochschildChainFace {i j : Fin (n + 2)} (hij : i ≤ j) :
    hochschildChainFace k A M n i ∘ₗ hochschildChainFace k A M (n + 1) j.succ =
      hochschildChainFace k A M n j ∘ₗ hochschildChainFace k A M (n + 1) i.castSucc := by
  refine hochschildChains_hom_ext fun m a ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hochschildChainFace_tmul_tprod,
    hochschildChainFace_tmul_tprod,
    apply_hochschildBimoduleCofaceFun (hochschildChainFace k A M n i),
    apply_hochschildBimoduleCofaceFun (hochschildChainFace k A M n j)]
  simp only [hochschildChainFace_tmul_tprod]
  -- The two composites are the two sides of the cosimplicial identity between coface formulas.
  exact congrFun (congrFun (hochschildBimoduleCofaceFun_hochschildBimoduleCofaceFun
    (M := M → hochschildChains k A M n) (l := fun x φ m ↦ φ (op x • m))
    (r := fun x φ m ↦ φ (x • m)) _ (fun _ _ _ ↦ funext fun _ ↦ by simp [mul_smul])
    (fun _ _ _ ↦ funext fun _ ↦ by simp [mul_smul])
    (fun _ _ _ ↦ funext fun _ ↦ by simp [smul_comm]) hij) a) m

omit [SMulCommClass A Aᵐᵒᵖ M] in
/-- The simplicial identity `dᵢ ∘ sⱼ₊₁ = sⱼ ∘ dᵢ` for `i ≤ j`. -/
theorem hochschildChainFace_comp_hochschildChainDegeneracy_of_le {i : Fin (n + 2)}
    {j : Fin (n + 1)} (hij : i ≤ j.castSucc) :
    hochschildChainFace k A M (n + 1) i.castSucc ∘ₗ hochschildChainDegeneracy k A M (n + 1) j.succ =
      hochschildChainDegeneracy k A M n j ∘ₗ hochschildChainFace k A M n i := by
  refine hochschildChains_hom_ext fun m a ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hochschildChainDegeneracy_tmul_tprod,
    hochschildChainFace_tmul_tprod, hochschildChainFace_tmul_tprod,
    apply_hochschildBimoduleCofaceFun (hochschildChainDegeneracy k A M n j)]
  simp only [hochschildChainDegeneracy_tmul_tprod]
  exact congrFun (hochschildBimoduleCofaceFun_castSucc_insertNth_succ _ _ hij a) m

omit [SMulCommClass A Aᵐᵒᵖ M] in
/-- The simplicial identity `dⱼ ∘ sⱼ = id`. -/
theorem hochschildChainFace_castSucc_comp_hochschildChainDegeneracy (j : Fin (n + 1)) :
    hochschildChainFace k A M n j.castSucc ∘ₗ hochschildChainDegeneracy k A M n j =
      LinearMap.id := by
  refine hochschildChains_hom_ext fun m a ↦ ?_
  simp only [LinearMap.comp_apply, hochschildChainDegeneracy_tmul_tprod,
    hochschildChainFace_tmul_tprod, LinearMap.id_apply]
  rw [hochschildBimoduleCofaceFun_castSucc_of_apply_eq_one _ (fun _ ↦ by simp)
    (Fin.insertNth_apply_same _ _ _), Fin.removeNth_insertNth]

omit [SMulCommClass A Aᵐᵒᵖ M] in
/-- The simplicial identity `dⱼ₊₁ ∘ sⱼ = id`. -/
theorem hochschildChainFace_succ_comp_hochschildChainDegeneracy (j : Fin (n + 1)) :
    hochschildChainFace k A M n j.succ ∘ₗ hochschildChainDegeneracy k A M n j =
      LinearMap.id := by
  refine hochschildChains_hom_ext fun m a ↦ ?_
  simp only [LinearMap.comp_apply, hochschildChainDegeneracy_tmul_tprod,
    hochschildChainFace_tmul_tprod, LinearMap.id_apply]
  rw [hochschildBimoduleCofaceFun_succ_of_apply_eq_one _ (fun _ ↦ by simp)
    (Fin.insertNth_apply_same _ _ _), Fin.removeNth_insertNth]

omit [SMulCommClass A Aᵐᵒᵖ M] in
/-- The simplicial identity `dᵢ₊₁ ∘ sⱼ = sⱼ ∘ dᵢ` for `j < i`. -/
theorem hochschildChainFace_comp_hochschildChainDegeneracy_of_gt {i : Fin (n + 2)}
    {j : Fin (n + 1)} (hji : j.castSucc < i) :
    hochschildChainFace k A M (n + 1) i.succ ∘ₗ
        hochschildChainDegeneracy k A M (n + 1) j.castSucc =
      hochschildChainDegeneracy k A M n j ∘ₗ hochschildChainFace k A M n i := by
  refine hochschildChains_hom_ext fun m a ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hochschildChainDegeneracy_tmul_tprod,
    hochschildChainFace_tmul_tprod, hochschildChainFace_tmul_tprod,
    apply_hochschildBimoduleCofaceFun (hochschildChainDegeneracy k A M n j)]
  simp only [hochschildChainDegeneracy_tmul_tprod]
  exact congrFun (hochschildBimoduleCofaceFun_succ_insertNth_castSucc _ _ hji a) m

end SimplicialIdentities

/-! ### The simplicial module -/

section Simplicial

/-- The Hochschild chains on the generating faces and degeneracies of the simplex category. -/
-- Public and exposed because the exposed body of `hochschildSimplicial` refers to it, so that the
-- terms of the simplicial module compute.
@[expose] noncomputable def hochschildQuiver : FreeSimplexQuiver ⥤q (ModuleCat.{u} k)ᵒᵖ where
  obj n := Opposite.op (ModuleCat.of k (hochschildChains k A M n.len))
  map f := match f with
    | .δ i => (ModuleCat.ofHom (hochschildChainFace k A M _ i)).op
    | .σ i => (ModuleCat.ofHom (hochschildChainDegeneracy k A M _ i)).op

/-- The lift of the quiver map to paths agrees with it on generators. -/
private lemma hochschildPaths_map {a b : FreeSimplexQuiver} (f : a ⟶ b) :
    (Paths.lift (hochschildQuiver k A M)).map ((Paths.of _).map f) =
      (hochschildQuiver k A M).map f :=
  Paths.lift_toPath _ f

variable [SMulCommClass A Aᵐᵒᵖ M]

/-- The faces and degeneracies satisfy the relations presenting the simplex category. -/
private lemma hochschildPaths_respects : ∀ ⦃a b : Paths FreeSimplexQuiver⦄ (f g : a ⟶ b),
    FreeSimplexQuiver.homRel f g →
      (Paths.lift (hochschildQuiver k A M)).map f =
        (Paths.lift (hochschildQuiver k A M)).map g := by
  intro _ _ _ _ h
  cases h
  all_goals simp only [Functor.map_comp, hochschildPaths_map]
  all_goals apply Quiver.Hom.unop_inj
  -- Each relation is the image under `ModuleCat.ofHom` of the corresponding simplicial identity
  -- of linear maps, read in the opposite category.
  case δ_comp_δ h =>
    exact congrArg ModuleCat.ofHom (hochschildChainFace_comp_hochschildChainFace h)
  case δ_comp_σ_of_le h =>
    exact congrArg ModuleCat.ofHom (hochschildChainFace_comp_hochschildChainDegeneracy_of_le h)
  case δ_comp_σ_self i =>
    exact congrArg ModuleCat.ofHom (hochschildChainFace_castSucc_comp_hochschildChainDegeneracy i)
  case δ_comp_σ_succ i =>
    exact congrArg ModuleCat.ofHom (hochschildChainFace_succ_comp_hochschildChainDegeneracy i)
  case δ_comp_σ_of_gt h =>
    exact congrArg ModuleCat.ofHom (hochschildChainFace_comp_hochschildChainDegeneracy_of_gt h)
  case σ_comp_σ h =>
    exact congrArg ModuleCat.ofHom (hochschildChainDegeneracy_comp_hochschildChainDegeneracy h)

/-- The Hochschild simplicial module `X(A, M)` of a `k`-algebra `A` with coefficients in an
`A`-bimodule `M`: its term of degree `n` is `M ⊗[k] A^{⊗n}`, its faces are the Hochschild faces
and its degeneracies insert the unit. -/
-- Exposed so that its terms unfold to the chain modules in the statements below.
@[expose] noncomputable def hochschildSimplicial : SimplicialObject (ModuleCat.{u} k) :=
  (SimplexCategoryGenRel.fromSimplexCategory ⋙
    CategoryTheory.Quotient.lift _ (Paths.lift (hochschildQuiver k A M))
      (by exact hochschildPaths_respects k A M)).leftOp

/-- The term of degree `n` of the simplicial module is the module of `n`-chains. -/
@[simp]
theorem hochschildSimplicial_obj (n : ℕ) :
    (hochschildSimplicial k A M).obj (Opposite.op (SimplexCategory.mk n)) =
      ModuleCat.of k (hochschildChains k A M n) :=
  (rfl)

/-- The lifted presentation sends each generator to the corresponding face or degeneracy. -/
private lemma hochschildPresentation_map {a b : FreeSimplexQuiver} (f : a ⟶ b) :
    (CategoryTheory.Quotient.lift _ (Paths.lift (hochschildQuiver k A M))
        (hochschildPaths_respects k A M)).map
      ((CategoryTheory.Quotient.functor _).map ((Paths.of _).map f)) =
      (hochschildQuiver k A M).map f :=
  (CategoryTheory.Quotient.lift_map_functor_map ..).trans (hochschildPaths_map k A M f)

/-- The faces of the simplicial module are the Hochschild faces. -/
@[simp]
theorem hochschildSimplicial_δ {n : ℕ} (i : Fin (n + 2)) :
    (hochschildSimplicial k A M).δ i = ModuleCat.ofHom (hochschildChainFace k A M n i) :=
  -- `X.δ i` unfolds to the unopposite of the lifted presentation applied to
  -- `fromSimplexCategory.map (SimplexCategory.δ i)`, the generator `δ i`.
  congrArg Quiver.Hom.unop <| (congrArg (CategoryTheory.Quotient.lift _
      (Paths.lift (hochschildQuiver k A M)) (hochschildPaths_respects k A M)).map
    (SimplexCategoryGenRel.fromSimplexCategory_map_δ i)).trans
    (hochschildPresentation_map k A M (FreeSimplexQuiver.δ i))

/-- The degeneracies of the simplicial module are the Hochschild degeneracies. -/
@[simp]
theorem hochschildSimplicial_σ {n : ℕ} (i : Fin (n + 1)) :
    (hochschildSimplicial k A M).σ i = ModuleCat.ofHom (hochschildChainDegeneracy k A M n i) :=
  -- As for the faces, through the generator `σ i`.
  congrArg Quiver.Hom.unop <| (congrArg (CategoryTheory.Quotient.lift _
      (Paths.lift (hochschildQuiver k A M)) (hochschildPaths_respects k A M)).map
    (SimplexCategoryGenRel.fromSimplexCategory_map_σ i)).trans
    (hochschildPresentation_map k A M (FreeSimplexQuiver.σ i))

variable {k A M} in
/-- The iterated degeneracy `C₀(A, M) → C_q(A, M)` fills the new entries with the unit. The morphism
`f : ⦋q⦌ ⟶ ⦋0⦌` is unique. -/
theorem hochschildSimplicial_map_op_tmul_tprod_of_zero {q : ℕ}
    (f : SimplexCategory.mk q ⟶ SimplexCategory.mk 0) (m : M) (a : Fin 0 → A) :
    ((hochschildSimplicial k A M).map f.op).hom (m ⊗ₜ tprod k a) =
      m ⊗ₜ tprod k fun _ : Fin q ↦ (1 : A) := by
  induction q with
  | zero =>
    rw [Subsingleton.elim f (𝟙 _), op_id, CategoryTheory.Functor.map_id,
      Subsingleton.elim (fun _ ↦ 1) a, ModuleCat.hom_id]
    -- not a rewrite, for the reason given in the next case
    exact LinearMap.id_apply _
  | succ q ih =>
    have hf : f = SimplexCategory.σ 0 ≫ SimplexCategory.const _ _ 0 := Subsingleton.elim _ _
    have hσ := hochschildChainDegeneracy_tmul_tprod (k := k) (0 : Fin (q + 1)) m fun _ ↦ (1 : A)
    rw [hf, op_comp, CategoryTheory.Functor.map_comp, ModuleCat.hom_comp]
    -- not rewrites, since the terms of the simplicial module are the modules of chains only by
    -- definition
    refine (LinearMap.comp_apply _ _ _).trans ((congrArg _ (ih _)).trans ?_)
    refine (congrArg (fun g ↦ g.hom (m ⊗ₜ[k] tprod k fun _ : Fin q ↦ (1 : A)))
      (hochschildSimplicial_σ k A M (0 : Fin (q + 1)))).trans (hσ.trans ?_)
    exact congrArg (fun b : Fin (q + 1) → A ↦ m ⊗ₜ[k] tprod k b)
      (Fin.insertNth_self_removeNth 0 fun _ ↦ 1)

variable {k A M} in
/-- The operator `C₁(A, M) → C_{q+1}(A, M)` given by the morphism `⦋q + 1⦌ ⟶ ⦋1⦌` whose value is
`0` on `0, …, i` and `1` on `i + 1, …, q + 1` puts the entry in position `i` and fills the other
entries with the unit. -/
theorem hochschildSimplicial_map_toMk₁_op_tmul_tprod {q : ℕ} (i : Fin (q + 1)) (m : M)
    (a : Fin 1 → A) :
    ((hochschildSimplicial k A M).map (SimplexCategory.toMk₁ i.succ.castSucc).op).hom
        (m ⊗ₜ tprod k a) =
      m ⊗ₜ[k] tprod k (Pi.mulSingle i (a 0) : Fin (q + 1) → A) := by
  -- if the morphism factors through a degeneracy, the unit is inserted in the remaining entries
  have step {n : ℕ} {g : SimplexCategory.mk (n + 1) ⟶ SimplexCategory.mk 1} (j : Fin (n + 2))
      {b : Fin (n + 1) → A} {c : Fin (n + 2) → A}
      (hb : ((hochschildSimplicial k A M).map g.op).hom (m ⊗ₜ tprod k a) = m ⊗ₜ[k] tprod k b)
      (hc : j.insertNth (α := fun _ ↦ A) 1 b = c) :
      ((hochschildSimplicial k A M).map (SimplexCategory.σ j ≫ g).op).hom (m ⊗ₜ tprod k a) =
        m ⊗ₜ[k] tprod k c := by
    have hσ := hochschildChainDegeneracy_tmul_tprod (k := k) j m b
    rw [hc] at hσ
    rw [op_comp, CategoryTheory.Functor.map_comp, ModuleCat.hom_comp]
    -- not rewrites, since the terms of the simplicial module are the modules of chains only by
    -- definition
    refine (LinearMap.comp_apply _ _ _).trans ((congrArg _ hb).trans ?_)
    exact (congrArg (fun g ↦ g.hom (m ⊗ₜ[k] tprod k b))
      (hochschildSimplicial_σ k A M j)).trans hσ
  induction q with
  | zero =>
    have h : SimplexCategory.toMk₁ i.succ.castSucc = 𝟙 (SimplexCategory.mk 1) := by
      ext j; fin_cases i; fin_cases j <;> rfl
    have ha : (Pi.mulSingle i (a 0) : Fin 1 → A) = a := by
      ext j; fin_cases i; fin_cases j; exact Pi.mulSingle_eq_same _ _
    rw [h, ha, op_id, CategoryTheory.Functor.map_id, ModuleCat.hom_id]
    -- not a rewrite, for the same reason
    exact LinearMap.id_apply _
  | succ q ih =>
    cases i using Fin.cases with
    | zero =>
      have h := step (Fin.last (q + 1)) (ih 0) (c := Pi.mulSingle 0 (a 0)) <|
        Fin.insertNth_eq_iff.2 ⟨by simp, by ext j; simp [Fin.removeNth_apply, Pi.mulSingle_apply]⟩
      rwa [SimplexCategory.σ_comp_toMk₁_of_le _ _ (by simp [Fin.le_def])] at h
    | succ i =>
      have h := step 0 (ih i) (c := Pi.mulSingle i.succ (a 0)) <|
        Fin.insertNth_eq_iff.2 ⟨by simp, by ext j; simp [Fin.removeNth_apply, Pi.mulSingle_apply]⟩
      rwa [SimplexCategory.σ_comp_toMk₁_of_lt _ _ (by simp [Fin.lt_def])] at h

end Simplicial

/-! ### The Hochschild boundary and the chain complex -/

section Boundary

/-- The Hochschild boundary `b = ∑ᵢ (-1)ⁱ dᵢ : Cₙ₊₁(A, M) → Cₙ(A, M)`. -/
noncomputable def hochschildBoundary (n : ℕ) :
    hochschildChains k A M (n + 1) →ₗ[k] hochschildChains k A M n :=
  ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • hochschildChainFace k A M n i

variable {k A M}

/-- The Hochschild boundary of a chain is the alternating sum of its faces. -/
theorem hochschildBoundary_apply (n : ℕ) (x : hochschildChains k A M (n + 1)) :
    hochschildBoundary k A M n x =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • hochschildChainFace k A M n i x := by
  simp [hochschildBoundary]

/-- The Hochschild boundary on a pure tensor:
`b(m ⊗ a₀ ⊗ ⋯ ⊗ aₙ) = m a₀ ⊗ a₁ ⊗ ⋯ ⊗ aₙ + ∑ⱼ (-1)ʲ⁺¹ m ⊗ ⋯ ⊗ aⱼ aⱼ₊₁ ⊗ ⋯
  + (-1)ⁿ⁺¹ aₙ m ⊗ a₀ ⊗ ⋯ ⊗ aₙ₋₁`. -/
theorem hochschildBoundary_tmul_tprod (n : ℕ) (m : M) (a : Fin (n + 1) → A) :
    hochschildBoundary k A M n (m ⊗ₜ tprod k a) =
      (op (a 0) • m) ⊗ₜ tprod k (Fin.tail a) +
        ∑ j : Fin n, (-1 : ℤ) ^ ((j : ℕ) + 1) •
          m ⊗ₜ[k] tprod k (Fin.contractNth j.castSucc (· * ·) a) +
        (-1 : ℤ) ^ (n + 1) • (a (Fin.last n) • m) ⊗ₜ tprod k (Fin.init a) := by
  rw [hochschildBoundary_apply, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  simp [add_assoc]

/-- The Hochschild boundary out of degree two: `b(m ⊗ x ⊗ y) = m x ⊗ y - m ⊗ x y + y m ⊗ x`. -/
theorem hochschildBoundary_one_tmul_tprod (m : M) (x y : A) :
    hochschildBoundary k A M 1 (m ⊗ₜ tprod k ![x, y]) =
      (op x • m) ⊗ₜ tprod k ![y] - m ⊗ₜ tprod k ![x * y] + (y • m) ⊗ₜ tprod k ![x] := by
  have h₁ : Fin.contractNth (0 : Fin 1).castSucc (· * ·) ![x, y] = ![x * y] := by
    ext j
    fin_cases j
    rfl
  have h₂ : Fin.init ![x, y] = ![x] := by
    ext j
    fin_cases j
    rfl
  rw [hochschildBoundary_tmul_tprod, Fin.sum_univ_one, h₁, h₂]
  simp [sub_eq_add_neg]

/-- The Hochschild boundary of a chain `a₀ ⊗ a₁ ⊗ ⋯ ⊗ aₙ₊₁` with coefficients in the algebra itself
is the alternating sum of the Hochschild faces of the tuple `(a₀, …, aₙ₊₁)`. -/
theorem hochschildBoundary_self_tmul_tprod (n : ℕ) (a₀ : A) (a : Fin (n + 1) → A) :
    hochschildBoundary k A A n (a₀ ⊗ₜ tprod k a) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • hochschildFace i (Fin.cons a₀ a) 0 ⊗ₜ[k]
        tprod k (Fin.tail (hochschildFace i (Fin.cons a₀ a))) := by
  simp only [hochschildBoundary_apply, hochschildChainFace_self_tmul_tprod]

variable (k A M) [SMulCommClass A Aᵐᵒᵖ M]

/-- The Hochschild chain complex `C•(A, M)` of a `k`-algebra `A` with coefficients in an
`A`-bimodule `M`: the alternating face map complex of the Hochschild simplicial module. -/
-- Exposed so that its terms unfold to the chain modules in the statements below.
@[expose] noncomputable def hochschildChainComplex : ChainComplex (ModuleCat.{u} k) ℕ :=
  (AlgebraicTopology.alternatingFaceMapComplex _).obj (hochschildSimplicial k A M)

/-- The term of degree `n` of the Hochschild chain complex is `M ⊗[k] A^{⊗n}`. -/
@[simp]
theorem hochschildChainComplex_X (n : ℕ) :
    (hochschildChainComplex k A M).X n = ModuleCat.of k (hochschildChains k A M n) :=
  (rfl)

/-- The differential of the Hochschild chain complex is the Hochschild boundary. -/
@[simp]
theorem hochschildChainComplex_d (n : ℕ) :
    (hochschildChainComplex k A M).d (n + 1) n = ModuleCat.ofHom (hochschildBoundary k A M n) := by
  -- The differential of the alternating face map complex is the alternating sum of the faces of
  -- the simplicial module, which are the Hochschild faces.
  refine (AlgebraicTopology.AlternatingFaceMapComplex.obj_d_eq _ n).trans
    (ModuleCat.hom_ext ((ModuleCat.hom_sum _ _).trans ?_))
  exact Finset.sum_congr rfl fun i _ ↦ (ModuleCat.hom_zsmul _ _).trans
    (congrArg _ (congrArg ModuleCat.Hom.hom (hochschildSimplicial_δ k A M i)))

variable {k A M} in
/-- The Hochschild boundary squares to zero: `b (b x) = 0`. -/
@[simp]
theorem hochschildBoundary_hochschildBoundary (n : ℕ) (x : hochschildChains k A M (n + 2)) :
    hochschildBoundary k A M n (hochschildBoundary k A M (n + 1) x) = 0 := by
  have h := (hochschildChainComplex k A M).d_comp_d (n + 1 + 1) (n + 1) n
  rw [hochschildChainComplex_d, hochschildChainComplex_d] at h
  exact LinearMap.congr_fun ((ModuleCat.hom_comp _ _).symm.trans
    ((congrArg ModuleCat.Hom.hom h).trans ModuleCat.hom_zero)) x

variable {k A M} in
/-- The Hochschild boundary squares to zero, as a composite of linear maps. -/
@[simp]
theorem hochschildBoundary_comp_hochschildBoundary (n : ℕ) :
    hochschildBoundary k A M n ∘ₗ hochschildBoundary k A M (n + 1) = 0 :=
  LinearMap.ext (hochschildBoundary_hochschildBoundary n)

/-- Hochschild homology `HHₙ(A, M)` of a `k`-algebra `A` with coefficients in an `A`-bimodule `M`:
the homology in degree `n` of the Hochschild chain complex. -/
noncomputable abbrev hochschildHomology (n : ℕ) : ModuleCat.{u} k :=
  (hochschildChainComplex k A M).homology n

variable {k A M}

/-- Two cycles of degree `n` have the same class in `HHₙ(A, M)` exactly when their difference is
the Hochschild boundary of an `(n + 1)`-chain. -/
theorem hochschildChainComplex_homologyπ_eq_iff {n : ℕ}
    (z w : (hochschildChainComplex k A M).cycles n) :
    (hochschildChainComplex k A M).homologyπ n z = (hochschildChainComplex k A M).homologyπ n w ↔
      ∃ y : hochschildChains k A M (n + 1), hochschildBoundary k A M n y =
        (hochschildChainComplex k A M).iCycles n z -
          (hochschildChainComplex k A M).iCycles n w := by
  -- The incoming differential is the Hochschild boundary, `hochschildChainComplex_d`. Applying
  -- `ModuleCat.ofHom (hochschildBoundary k A M n)` is applying the boundary; the lemma
  -- `ModuleCat.ofHom_apply` does not fire here because the morphism is typed between the terms
  -- of the complex, which are only definitionally the modules of chains
  -- (`hochschildChainComplex_X`).
  rw [(hochschildChainComplex k A M).moduleCat_homologyπ_eq_iff (ChainComplex.prev ℕ n),
    hochschildChainComplex_d]
  exact Iff.rfl

/-- The Hochschild homology `HHₙ₊₁(A, M)` vanishes if every cycle of degree `n + 1` is a boundary:
`Cₙ₊₂(A, M) → Cₙ₊₁(A, M) → Cₙ(A, M)` is exact. -/
theorem isZero_hochschildHomology_succ_of_exact {n : ℕ}
    (h : Function.Exact (hochschildBoundary k A M (n + 1)) (hochschildBoundary k A M n)) :
    Limits.IsZero (hochschildHomology k A M (n + 1)) := by
  refine (((hochschildChainComplex k A M).exactAt_iff_range_eq_ker (ChainComplex.prev ℕ (n + 1))
    (ChainComplex.next_nat_succ n)).2 ?_).isZero_homology
  rw [hochschildChainComplex_d, hochschildChainComplex_d]
  exact (LinearMap.exact_iff.1 h).symm

end Boundary

/-! ### Low degrees -/

section LowDegree

/-- In degree one the Hochschild boundary is `m ⊗ a ↦ m a - a m`. -/
theorem hochschildChainsZeroEquiv_hochschildBoundary_zero (m : M) (x : A) :
    hochschildChainsZeroEquiv k A M (hochschildBoundary k A M 0 (m ⊗ₜ tprod k fun _ ↦ x)) =
      op x • m - x • m := by
  simp [hochschildBoundary_tmul_tprod, sub_eq_add_neg]

/-- Under `C₀(A, M) ≃ M`, the boundaries in degree zero form the submodule `[A, M]` spanned by the
commutators `m a - a m`. -/
theorem map_hochschildChainsZeroEquiv_range_hochschildBoundary_zero :
    (LinearMap.range (hochschildBoundary k A M 0)).map
        (hochschildChainsZeroEquiv k A M).toLinearMap = bimoduleCommutator k A M := by
  rw [← LinearMap.range_comp]
  refine le_antisymm ?_ (bimoduleCommutator_le_iff.2 fun a m ↦ ⟨m ⊗ₜ tprod k fun _ ↦ a,
    hochschildChainsZeroEquiv_hochschildBoundary_zero k A M m a⟩)
  rw [← Submodule.ker_mkQ (bimoduleCommutator k A M), LinearMap.range_le_ker_iff]
  refine hochschildChains_hom_ext fun m a ↦ ?_
  rw [show a = fun _ ↦ a 0 from funext fun i ↦ congrArg a (Fin.fin_one_eq_zero i)]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.zero_apply,
    hochschildChainsZeroEquiv_hochschildBoundary_zero, map_sub, Submodule.mkQ_apply]
  rw [mk_op_smul_eq_mk_smul, sub_self]

/-- The class in `HH₀(A, M)` of a cycle vanishes exactly when the cycle, as an element of `M`, lies
in the submodule `[A, M]` spanned by the commutators: `HH₀(A, M)` is `M / [A, M]`. -/
theorem hochschildChainComplex_homologyπ_zero_eq_zero_iff [SMulCommClass A Aᵐᵒᵖ M]
    (z : (hochschildChainComplex k A M).cycles 0) :
    (hochschildChainComplex k A M).homologyπ 0 z = 0 ↔
      hochschildChainsZeroEquiv k A M ((hochschildChainComplex k A M).iCycles 0 z) ∈
        bimoduleCommutator k A M := by
  have h (x : hochschildChains k A M 0) : (∃ y, hochschildBoundary k A M 0 y = x) ↔
      hochschildChainsZeroEquiv k A M x ∈ bimoduleCommutator k A M := by
    rw [← map_hochschildChainsZeroEquiv_range_hochschildBoundary_zero, Submodule.mem_map_equiv,
      LinearEquiv.symm_apply_apply, LinearMap.mem_range]
  rw [← map_zero ((hochschildChainComplex k A M).homologyπ 0).hom]
  refine (hochschildChainComplex_homologyπ_eq_iff z 0).trans ?_
  rw [map_zero, sub_zero]
  -- The term of degree zero of the complex is `C₀(A, M)` by definition
  -- (`hochschildChainComplex_X`).
  exact h _

/-- For a symmetric bimodule, one whose right action agrees with its left action, the Hochschild
boundary out of degree one vanishes: `b(m ⊗ a) = m a - a m = 0`. This applies to a commutative
algebra with coefficients in itself. -/
theorem hochschildBoundary_zero_eq_zero [IsCentralScalar A M] : hochschildBoundary k A M 0 = 0 := by
  refine hochschildChains_hom_ext fun m a ↦ (hochschildChainsZeroEquiv k A M).injective ?_
  have ha : a = fun _ ↦ a 0 := funext fun i ↦ congrArg a (Fin.fin_one_eq_zero i)
  rw [ha, hochschildChainsZeroEquiv_hochschildBoundary_zero, op_smul_eq_smul, sub_self,
    LinearMap.zero_apply, map_zero]

section HomologyZero

variable {k A M} [SMulCommClass A Aᵐᵒᵖ M]

/-- Every Hochschild chain of degree zero is a cycle. -/
theorem hochschildChainComplex_d_zero_apply (x : (hochschildChainComplex k A M).X 0) :
    (hochschildChainComplex k A M).d 0 0 x = 0 := by
  rw [(hochschildChainComplex k A M).shape 0 0 (by simp)]
  -- the linear map underlying the zero morphism is zero, as in `ModuleCat.hom_zero`
  exact LinearMap.zero_apply x

variable (k A M) in
/-- The class in `HH₀(A, M)` of an element of `M`, as a linear map `M → HH₀(A, M)`. -/
noncomputable def hochschildHomologyZeroMk : M →ₗ[k] hochschildHomology k A M 0 :=
  (hochschildChainComplex k A M).moduleCatHomologyClass ChainComplex.next_nat_zero
    (hochschildChainsZeroEquiv k A M).symm.toLinearMap fun _ ↦
      hochschildChainComplex_d_zero_apply _

/-- The class of `m` in `HH₀(A, M)` is the class of the cycle `m ⊗ ()`. -/
theorem hochschildHomologyZeroMk_apply (m : M) :
    hochschildHomologyZeroMk k A M m = (hochschildChainComplex k A M).homologyπ 0
      ((hochschildChainComplex k A M).moduleCatCyclesMk ((hochschildChainsZeroEquiv k A M).symm m) 0
        ChainComplex.next_nat_zero (hochschildChainComplex_d_zero_apply _)) :=
  HomologicalComplex.moduleCatHomologyClass_apply _ _ _ _ _

/-- Under `C₀(A, M) ≃ M`, the chain underlying the cycle `m ⊗ ()` is `m`. -/
theorem hochschildChainsZeroEquiv_iCycles_moduleCatCyclesMk (m : M) :
    hochschildChainsZeroEquiv k A M ((hochschildChainComplex k A M).iCycles 0
      ((hochschildChainComplex k A M).moduleCatCyclesMk ((hochschildChainsZeroEquiv k A M).symm m) 0
        ChainComplex.next_nat_zero (hochschildChainComplex_d_zero_apply _))) = m :=
  -- not rewrites, since the term of degree zero of the complex is the module of chains only by
  -- definition
  (congrArg (hochschildChainsZeroEquiv k A M)
    (HomologicalComplex.iCycles_moduleCatCyclesMk _ _ _ _ _ _)).trans
      ((hochschildChainsZeroEquiv k A M).apply_symm_apply m)

/-- The class of a cycle of degree zero is the class of the corresponding element of `M`. -/
theorem hochschildHomologyZeroMk_hochschildChainsZeroEquiv_iCycles
    (z : (hochschildChainComplex k A M).cycles 0) :
    hochschildHomologyZeroMk k A M
        (hochschildChainsZeroEquiv k A M ((hochschildChainComplex k A M).iCycles 0 z)) =
      (hochschildChainComplex k A M).homologyπ 0 z := by
  rw [hochschildHomologyZeroMk_apply]
  exact congrArg _ ((hochschildChainComplex k A M).moduleCat_iCycles_injective 0
    ((hochschildChainsZeroEquiv k A M).injective
      (hochschildChainsZeroEquiv_iCycles_moduleCatCyclesMk _)))

/-- Every class in `HH₀(A, M)` is the class of an element of `M`. -/
theorem hochschildHomologyZeroMk_surjective :
    Function.Surjective (hochschildHomologyZeroMk k A M) :=
  (hochschildChainComplex k A M).moduleCatHomologyClass_surjective _ _ _ fun x _ ↦
    ⟨hochschildChainsZeroEquiv k A M x, (hochschildChainsZeroEquiv k A M).symm_apply_apply x⟩

variable (k A M) in
/-- The kernel of the class map `M → HH₀(A, M)` is the submodule `[A, M]` spanned by the commutators
`m a - a m`. -/
@[simp]
theorem ker_hochschildHomologyZeroMk :
    LinearMap.ker (hochschildHomologyZeroMk k A M) = bimoduleCommutator k A M := by
  ext m
  rw [LinearMap.mem_ker, hochschildHomologyZeroMk_apply,
    hochschildChainComplex_homologyπ_zero_eq_zero_iff,
    hochschildChainsZeroEquiv_iCycles_moduleCatCyclesMk]

/-- In `HH₀(A, M)` the elements `m a` and `a m` have the same class. -/
theorem hochschildHomologyZeroMk_op_smul (a : A) (m : M) :
    hochschildHomologyZeroMk k A M (op a • m) = hochschildHomologyZeroMk k A M (a • m) :=
  (bimoduleCommutator_le_ker_iff _).1 (ker_hochschildHomologyZeroMk k A M).ge a m

variable (k A M) in
/-- **Hochschild homology in degree zero** is the quotient of the module of coefficients by the
commutators: `M / [A, M] ≃ HH₀(A, M)`. -/
noncomputable def quotientBimoduleCommutatorEquivHochschildHomologyZero :
    (M ⧸ bimoduleCommutator k A M) ≃ₗ[k] hochschildHomology k A M 0 :=
  Submodule.quotEquivOfEq _ _ (ker_hochschildHomologyZeroMk k A M).symm ≪≫ₗ
    (hochschildHomologyZeroMk k A M).quotKerEquivOfSurjective hochschildHomologyZeroMk_surjective

/-- The identification `M / [A, M] ≃ HH₀(A, M)` sends the coset of an element to its class. -/
@[simp]
theorem quotientBimoduleCommutatorEquivHochschildHomologyZero_mk (m : M) :
    quotientBimoduleCommutatorEquivHochschildHomologyZero k A M (Submodule.Quotient.mk m) =
      hochschildHomologyZeroMk k A M m := by
  rw [quotientBimoduleCommutatorEquivHochschildHomologyZero, LinearEquiv.trans_apply,
    Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk]

/-- The identification `HH₀(A, M) ≃ M / [A, M]` sends the class of an element to its coset. -/
@[simp]
theorem quotientBimoduleCommutatorEquivHochschildHomologyZero_symm_hochschildHomologyZeroMk
    (m : M) :
    (quotientBimoduleCommutatorEquivHochschildHomologyZero k A M).symm
        (hochschildHomologyZeroMk k A M m) = Submodule.Quotient.mk m := by
  rw [LinearEquiv.symm_apply_eq, quotientBimoduleCommutatorEquivHochschildHomologyZero_mk]

/-- For a symmetric bimodule, an element of `M` is determined by its class in `HH₀(A, M)`. -/
theorem hochschildHomologyZeroMk_injective [IsCentralScalar A M] :
    Function.Injective (hochschildHomologyZeroMk k A M) :=
  LinearMap.ker_eq_bot.1 <| (ker_hochschildHomologyZeroMk k A M).trans (bimoduleCommutator_eq_bot k)

variable (k A M) in
/-- For a symmetric bimodule, such as a commutative algebra with coefficients in itself, Hochschild
homology in degree zero is the module of coefficients. -/
noncomputable def hochschildHomologyZeroEquiv [IsCentralScalar A M] :
    hochschildHomology k A M 0 ≃ₗ[k] M :=
  (LinearEquiv.ofBijective (hochschildHomologyZeroMk k A M)
    ⟨hochschildHomologyZeroMk_injective, hochschildHomologyZeroMk_surjective⟩).symm

/-- The identification `M ≃ HH₀(A, M)` sends an element to its class. -/
@[simp]
theorem hochschildHomologyZeroEquiv_symm_apply [IsCentralScalar A M] (m : M) :
    (hochschildHomologyZeroEquiv k A M).symm m = hochschildHomologyZeroMk k A M m :=
  (rfl)

/-- The identification `HH₀(A, M) ≃ M` sends the class of an element to this element. -/
@[simp]
theorem hochschildHomologyZeroEquiv_hochschildHomologyZeroMk [IsCentralScalar A M] (m : M) :
    hochschildHomologyZeroEquiv k A M (hochschildHomologyZeroMk k A M m) = m := by
  rw [← hochschildHomologyZeroEquiv_symm_apply, LinearEquiv.apply_symm_apply]

/-- The identification `HH₀(A, M) ≃ M` sends the class of a cycle to the cycle, as an element
of `M`. -/
@[simp]
theorem hochschildHomologyZeroEquiv_homologyπ [IsCentralScalar A M]
    (z : (hochschildChainComplex k A M).cycles 0) :
    hochschildHomologyZeroEquiv k A M ((hochschildChainComplex k A M).homologyπ 0 z) =
      hochschildChainsZeroEquiv k A M ((hochschildChainComplex k A M).iCycles 0 z) := by
  rw [← hochschildHomologyZeroMk_hochschildChainsZeroEquiv_iCycles,
    hochschildHomologyZeroEquiv_hochschildHomologyZeroMk]

end HomologyZero

/-- For `A = M = Mat₂(k)`, the Hochschild boundary of `E₁₂ ⊗ E₂₁` is `E₁₁ - E₂₂`. -/
theorem hochschildChainsZeroEquiv_hochschildBoundary_matrix :
    hochschildChainsZeroEquiv k (Matrix (Fin 2) (Fin 2) k) (Matrix (Fin 2) (Fin 2) k)
        (hochschildBoundary k (Matrix (Fin 2) (Fin 2) k) (Matrix (Fin 2) (Fin 2) k) 0
          (Matrix.single 0 1 1 ⊗ₜ tprod k fun _ ↦ Matrix.single 1 0 1)) =
      Matrix.single 0 0 1 - Matrix.single 1 1 1 := by
  rw [hochschildChainsZeroEquiv_hochschildBoundary_zero, op_smul_eq_mul, smul_eq_mul,
    Matrix.single_mul_single_same, Matrix.single_mul_single_same, mul_one]

/-- For `A = M = Mat₂(k)` over a nontrivial ring `k`, the Hochschild boundary of `E₁₂ ⊗ E₂₁` is
nonzero. -/
theorem hochschildBoundary_matrix_ne_zero [Nontrivial k] :
    hochschildBoundary k (Matrix (Fin 2) (Fin 2) k) (Matrix (Fin 2) (Fin 2) k) 0
      (Matrix.single 0 1 1 ⊗ₜ tprod k fun _ ↦ Matrix.single 1 0 1) ≠ 0 := by
  intro h
  have h₀ := hochschildChainsZeroEquiv_hochschildBoundary_matrix (k := k)
  rw [h, map_zero] at h₀
  have := congrFun (congrFun h₀ 0) 0
  simp at this

end LowDegree

end TauCeti
