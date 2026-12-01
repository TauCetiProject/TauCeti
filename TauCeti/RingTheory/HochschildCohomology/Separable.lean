/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.HochschildCohomology.Bimodule
public import TauCeti.RingTheory.SeparabilityIdempotent
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Module.BigOperators
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.Tactic.LinearCombination
import TauCeti.Data.Fin.Tuple.Basic
import TauCeti.LinearAlgebra.Matrix.Derivation

/-!
# Hochschild cohomology of a separable algebra vanishes in positive degree; derivations are inner

A separability idempotent for an `R`-algebra `A` (`TauCeti.IsSeparabilityIdempotent`) is an
element `e = ∑ᵢ xᵢ ⊗ yᵢ` of `A ⊗[R] A` with `∑ᵢ xᵢ yᵢ = 1` and `(a ⊗ 1) e = e (1 ⊗ a)` for every
`a : A`; despite the name, it is idempotent in `A ⊗[R] Aᵐᵒᵖ` rather than in the ring `A ⊗[R] A`.
For such an `e` and any `A`-bimodule `M`, every Hochschild cocycle `ψ` of positive degree `n + 1`
is the coboundary of the `n`-cochain `(a₁, …, aₙ) ↦ ∑ᵢ xᵢ ψ(yᵢ, a₁, …, aₙ)`. Hence
`HHⁿ⁺¹(A, M) = 0`.

The ground ring `R` (with `e = 1 ⊗ 1`) and the matrix algebras `Matrix ι ι R` (with
`e = ∑ⱼ Eⱼᵣ ⊗ Eᵣⱼ` for a fixed index `r`) have separability idempotents
(`TauCeti.isSeparabilityIdempotent_one_tmul_one`,
`TauCeti.isSeparabilityIdempotent_matrix_sum_single`). Hence `R` and `Matrix ι ι R` have
`HH^{≥1}(A, M) = 0`, while `HH⁰(A, A)` is the centre
(`TauCeti.mem_hochschildBimoduleCocycles_zero_iff`).

In degree one, the vanishing of `HH¹(A, M)` for separable `A` says that every derivation `A → M`
(degree-one cocycle) is inner, that is, of the form `a ↦ a m - m a`. Over a field and for
finite-dimensional `M`, rank-nullity for `m ↦ (a ↦ a m - m a)` then gives
`dim Der(A, M) + dim Z(M) = dim M`, where the centre `Z(M)` is `HH⁰(A, M)`. Over a nontrivial
commutative ring `K`, the derivations of `Matrix ι ι K` have dimension `card ι ^ 2 - 1` and, for
nonempty `ι`, its centre, the scalar matrices, is one-dimensional. If the two actions on `M`
agree, every inner derivation vanishes, so a separable algebra has no nonzero derivations into
such an `M`; in particular, for a commutative ring `R`, every `R`-linear derivation `R → R` is
zero.

## Main results

* `IsSeparabilityIdempotent.hochschildBimoduleCocycles_succ_le_hochschildBimoduleCoboundaries`:
  in positive degree every cocycle is a coboundary.
* `TauCeti.hochschildBimoduleCohomology.subsingleton_succ_of_isSeparabilityIdempotent`:
  `HHⁿ⁺¹(A, M) = 0`.
* `TauCeti.IsSeparabilityIdempotent.hochschildBimoduleCocycles_one_eq_range`: every derivation
  `A → M` is inner.
* `TauCeti.IsSeparabilityIdempotent.finrank_hochschildBimoduleCocycles_one_add_finrank_zero`:
  over a field and for finite-dimensional `M`, `dim Der(A, M) + dim Z(M) = dim M`.
* `TauCeti.finrank_hochschildBimoduleCocycles_one_matrix`,
  `TauCeti.finrank_hochschildBimoduleCocycles_zero_matrix`: over a nontrivial commutative ring
  `K`, the derivations of `Matrix ι ι K` have dimension `card ι ^ 2 - 1` and, for nonempty `ι`,
  its centre has dimension `1`.
* `TauCeti.IsSeparabilityIdempotent.hochschildBimoduleCocycles_one_eq_bot`: a separable algebra
  has no nonzero derivations into a bimodule whose two actions agree.
* `TauCeti.hochschildBimoduleCocycles_one_self_eq_bot`: a commutative ring `R` has no nonzero
  `R`-linear derivations `R → R`.

## References

* G. Hochschild, *On the cohomology groups of an associative algebra*, Ann. of Math. (2) 46
  (1945), 58–67.
* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge Studies in Advanced
  Mathematics 38, Cambridge University Press, 1994, §9.2.
* F. DeMeyer and E. Ingraham, *Separable Algebras over Commutative Rings*, Lecture Notes in
  Mathematics 181, Springer, 1971.
-/

public section

noncomputable section

open MulOpposite TensorProduct

namespace TauCeti

section Vanishing

variable {R A M : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [AddCommGroup M]
  [Module R M] [Module A M] [Module Aᵐᵒᵖ M] [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M]
  [SMulCommClass A Aᵐᵒᵖ M]

omit [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M] in
/-- The contracting cochain `(a₁, …, aₙ) ↦ ∑ᵢ xᵢ ψ(yᵢ, a₁, …, aₙ)` of a finite family. -/
private def separabilityCochain {ι : Type*} (s : Finset ι) (x y : ι → A) {n : ℕ}
    (ψ : (Fin (n + 1) → A) →ₘₗ[R] M) : (Fin n → A) →ₘₗ[R] M :=
  ∑ i ∈ s, x i • ψ.curryLeft (y i)

omit [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M] in
private theorem separabilityCochain_apply {ι : Type*} (s : Finset ι) (x y : ι → A) {n : ℕ}
    (ψ : (Fin (n + 1) → A) →ₘₗ[R] M) (a : Fin n → A) :
    separabilityCochain s x y ψ a = ∑ i ∈ s, x i • ψ (Fin.cons (y i) a) := by
  simp [separabilityCochain]

omit [SMulCommClass A Aᵐᵒᵖ M] in
/-- The cocycle identity at `(yᵢ, a₀, …, aₙ)`, in the form used by the contraction. -/
private theorem coboundary_cons_eq {n : ℕ} (ψ : (Fin (n + 1) → A) →ₘₗ[R] M) (z : A)
    (a : Fin (n + 1) → A) :
    hochschildBimoduleCoboundary R A M (n + 1) ψ (Fin.cons z a) =
      z • ψ a - ψ (Fin.cons (z * a 0) (Fin.tail a)) -
        (∑ k : Fin n, (-1 : ℤ) ^ ((k : ℕ) + 1) •
          ψ (Fin.cons z (Fin.contractNth k.castSucc (· * ·) a))) -
        (-1 : ℤ) ^ (n + 1) • op (a (Fin.last n)) • ψ (Fin.cons z (Fin.init a)) := by
  rw [hochschildBimoduleCoboundary_apply_eq_add_sum_add, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.tail_cons, Fin.castSucc_zero, Fin.val_zero, zero_add, pow_one,
    neg_one_zsmul, Fin.contractNth_zero_cons, Fin.val_succ, ← Fin.succ_castSucc,
    Fin.contractNth_succ_cons, Fin.init_cons, ← Fin.succ_last, Fin.cons_succ]
  simp only [pow_succ, mul_neg_one, neg_zsmul, Finset.sum_neg_distrib]
  abel

/-- For a finite family with `∑ᵢ xᵢ yᵢ = 1` and `∑ᵢ a xᵢ ⊗ yᵢ = ∑ᵢ xᵢ ⊗ yᵢ a` (tested against
every bilinear map), the contracting cochain of a positive-degree cocycle has that cocycle as its
coboundary. -/
private theorem hochschildBimoduleCoboundary_separabilityCochain {ι : Type*} (s : Finset ι)
    (x y : ι → A) (hxy : ∑ i ∈ s, x i * y i = 1)
    (hcomm : ∀ (a : A) (T : A →ₗ[R] A →ₗ[R] M),
      ∑ i ∈ s, T (a * x i) (y i) = ∑ i ∈ s, T (x i) (y i * a))
    {n : ℕ} (ψ : (Fin (n + 1) → A) →ₘₗ[R] M)
    (hψ : hochschildBimoduleCoboundary R A M (n + 1) ψ = 0) :
    hochschildBimoduleCoboundary R A M n (separabilityCochain s x y ψ) = ψ := by
  ext a
  -- The bilinear map `(u, v) ↦ u • ψ(v, b)`.
  let T (b : Fin n → A) : A →ₗ[R] A →ₗ[R] M :=
    LinearMap.mk₂ R (fun u v ↦ u • ψ (Fin.cons v b)) (fun u u' v ↦ add_smul u u' _)
      (fun r u v ↦ by simp [smul_assoc]) (fun u v v' ↦ by rw [MultilinearMap.cons_add, smul_add])
      (fun r u v ↦ by rw [MultilinearMap.cons_smul, smul_comm, RingHom.id_apply])
  have hleft : ∑ i ∈ s, x i • ψ (Fin.cons (y i * a 0) (Fin.tail a)) =
      a 0 • ∑ i ∈ s, x i • ψ (Fin.cons (y i) (Fin.tail a)) := by
    have h := (hcomm (a 0) (T (Fin.tail a))).symm
    simp only [T, LinearMap.mk₂_apply, mul_smul] at h
    rw [h, Finset.smul_sum]
  have hunit : ∑ i ∈ s, x i • y i • ψ a = ψ a := by
    simp only [← mul_smul, ← Finset.sum_smul, hxy, one_smul]
  have hsum :
      ∑ i ∈ s, x i • hochschildBimoduleCoboundary R A M (n + 1) ψ (Fin.cons (y i) a) = 0 := by
    simp [hψ]
  simp only [coboundary_cons_eq, smul_sub, Finset.sum_sub_distrib, Finset.smul_sum,
    smul_comm (x _) ((-1 : ℤ) ^ _), smul_comm (x _) (op _)] at hsum
  rw [hunit, hleft, Finset.sum_comm, Finset.smul_sum] at hsum
  rw [hochschildBimoduleCoboundary_apply_eq_add_sum_add]
  simp only [separabilityCochain_apply, Finset.smul_sum]
  linear_combination (norm := abel) -hsum

variable (R A M) in
/-- **Separable algebras have no Hochschild cohomology in positive degree.** For a separability
idempotent `e`, every Hochschild cocycle of degree `n + 1` with coefficients in any bimodule is a
coboundary. -/
theorem IsSeparabilityIdempotent.hochschildBimoduleCocycles_succ_le_hochschildBimoduleCoboundaries
    {e : A ⊗[R] A} (he : IsSeparabilityIdempotent R A e) (n : ℕ) :
    hochschildBimoduleCocycles R A M (n + 1) ≤ hochschildBimoduleCoboundaries R A M (n + 1) := by
  intro ψ hψ
  obtain ⟨S, rfl⟩ := TensorProduct.exists_finset e
  rw [mem_hochschildBimoduleCoboundaries_succ_iff]
  refine ⟨separabilityCochain S Prod.fst Prod.snd ψ,
    hochschildBimoduleCoboundary_separabilityCochain S Prod.fst Prod.snd ?_ ?_ ψ
      (mem_hochschildBimoduleCocycles_iff.mp hψ)⟩
  · simpa [map_sum] using he.mul'_eq_one
  · intro a T
    have h := congrArg (TensorProduct.lift T) (he.tmul_one_mul_eq_mul_one_tmul a)
    simpa [Finset.mul_sum, Finset.sum_mul, Algebra.TensorProduct.tmul_mul_tmul, map_sum] using h

end Vanishing

namespace hochschildBimoduleCohomology

variable {R A M : Type*} [CommRing R] [Semiring A] [Algebra R A] [AddCommGroup M]
  [Module R M] [Module A M] [Module Aᵐᵒᵖ M] [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M]
  [SMulCommClass A Aᵐᵒᵖ M]

variable (M) in
/-- **`HHⁿ⁺¹(A, M) = 0` for a separable algebra `A`** and every `A`-bimodule `M`. -/
theorem subsingleton_succ_of_isSeparabilityIdempotent {e : A ⊗[R] A}
    (he : IsSeparabilityIdempotent R A e) (n : ℕ) :
    Subsingleton (hochschildBimoduleCohomology R A M (n + 1)) := by
  refine subsingleton_of_forall_eq 0 fun z ↦ ?_
  obtain ⟨ψ, rfl⟩ := mk_surjective R A M (n + 1) z
  rw [mk_eq_zero_iff]
  exact he.hochschildBimoduleCocycles_succ_le_hochschildBimoduleCoboundaries R A M n ψ.property

end hochschildBimoduleCohomology

section DegreeOne

variable {R A M : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [AddCommGroup M]
  [Module R M] [Module A M] [Module Aᵐᵒᵖ M] [IsScalarTower R A M] [IsScalarTower R Aᵐᵒᵖ M]
  [SMulCommClass A Aᵐᵒᵖ M]

variable (M) in
/-- **Every derivation of a separable algebra is inner.** For a separability idempotent, the
degree-one Hochschild cocycles, the derivations `A → M`, are exactly the coboundaries of the
degree-zero cochains, the inner derivations `a ↦ a • m - op a • m`. -/
theorem IsSeparabilityIdempotent.hochschildBimoduleCocycles_one_eq_range {e : A ⊗[R] A}
    (he : IsSeparabilityIdempotent R A e) :
    hochschildBimoduleCocycles R A M 1 =
      LinearMap.range (hochschildBimoduleCoboundary R A M 0) := by
  rw [← hochschildBimoduleCoboundaries_succ]
  exact le_antisymm (he.hochschildBimoduleCocycles_succ_le_hochschildBimoduleCoboundaries R A M 0)
    (hochschildBimoduleCoboundaries_le_hochschildBimoduleCocycles R A M 1)

variable (M) in
/-- **A separable algebra has no derivations into a symmetric bimodule.** If `A` has a
separability idempotent and the two actions on `M` agree, `op a • m = a • m`, then every derivation
`A → M` (degree-one cocycle) is inner, and every inner derivation `a ↦ a • m - op a • m` is zero. -/
theorem IsSeparabilityIdempotent.hochschildBimoduleCocycles_one_eq_bot {e : A ⊗[R] A}
    (he : IsSeparabilityIdempotent R A e) (hM : ∀ (a : A) (m : M), op a • m = a • m) :
    hochschildBimoduleCocycles R A M 1 = ⊥ := by
  rw [he.hochschildBimoduleCocycles_one_eq_range M, ← hochschildBimoduleCoboundaries_succ,
    eq_bot_iff]
  intro ψ hψ
  obtain ⟨m, hm⟩ := (mem_hochschildBimoduleCoboundaries_one_iff ψ).mp hψ
  rw [Submodule.mem_bot]
  ext x
  rw [show x = fun _ ↦ x 0 from funext fun i ↦ congrArg x (Subsingleton.elim i 0), hm]
  simp [hM]

end DegreeOne

section Finrank

variable {K A M : Type*} [Field K] [Semiring A] [Algebra K A] [AddCommGroup M]
  [Module K M] [Module A M] [Module Aᵐᵒᵖ M] [IsScalarTower K A M] [IsScalarTower K Aᵐᵒᵖ M]
  [SMulCommClass A Aᵐᵒᵖ M] [FiniteDimensional K M]

variable (M) in
/-- Over a field, for a separable algebra and a finite-dimensional bimodule `M`, the dimensions of
the derivations `A → M` (the degree-one cocycles) and of the centre of `M` (the degree-zero
cocycles) add up to the dimension of `M`: the derivations are the image of
`m ↦ (a ↦ a • m - op a • m)`, whose kernel is the centre. -/
theorem IsSeparabilityIdempotent.finrank_hochschildBimoduleCocycles_one_add_finrank_zero
    {e : A ⊗[K] A} (he : IsSeparabilityIdempotent K A e) :
    Module.finrank K (hochschildBimoduleCocycles K A M 1) +
        Module.finrank K (hochschildBimoduleCocycles K A M 0) = Module.finrank K M := by
  let c := hochschildBimoduleCochainZeroEquiv K A M
  have : FiniteDimensional K ((Fin 0 → A) →ₘₗ[K] M) := c.symm.finiteDimensional
  have h₀ : hochschildBimoduleCocycles K A M 0 =
      LinearMap.ker (hochschildBimoduleCoboundary K A M 0) :=
    Submodule.ext fun _ ↦ mem_hochschildBimoduleCocycles_iff
  rw [he.hochschildBimoduleCocycles_one_eq_range M, h₀, LinearMap.finrank_range_add_finrank_ker,
    c.finrank_eq]

end Finrank

section Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

variable (K ι : Type*) [Fintype ι] [DecidableEq ι]

variable [CommRing K] [Nontrivial K]

/-- **The derivations of `Matrix ι ι K` have dimension `card ι ^ 2 - 1`.** They are the
degree-one Hochschild cocycles; they are all inner, and `m ↦ (a ↦ a m - m a)` identifies them
with the inner derivations `ad(Matrix ι ι K)`. -/
theorem finrank_hochschildBimoduleCocycles_one_matrix :
    Module.finrank K (hochschildBimoduleCocycles K (Matrix ι ι K) (Matrix ι ι K) 1) =
      Fintype.card ι ^ 2 - 1 := by
  cases isEmpty_or_nonempty ι with
  | inl h =>
    have : Subsingleton ((Fin 1 → Matrix ι ι K) →ₘₗ[K] Matrix ι ι K) :=
      ⟨fun _ _ ↦ MultilinearMap.ext fun _ ↦ Subsingleton.elim _ _⟩
    simp [Module.finrank_zero_of_subsingleton]
  | inr h =>
    let c := (hochschildBimoduleCochainZeroEquiv K (Matrix ι ι K) (Matrix ι ι K)).symm
    let φ := MultilinearMap.ofSubsingletonₗ K (RingHom.id K) (Matrix ι ι K) (Matrix ι ι K)
      (0 : Fin 1)
    have hc : hochschildBimoduleCoboundary K _ _ 0 ∘ₗ c.toLinearMap =
        φ.toLinearMap ∘ₗ (-(LieAlgebra.ad K (Matrix ι ι K)).toLinearMap) := by
      refine LinearMap.ext fun m ↦ MultilinearMap.ext fun a ↦ ?_
      rw [LinearMap.comp_apply, LinearEquiv.coe_coe, hochschildBimoduleCochainZeroEquiv_symm_apply,
        hochschildBimoduleCoboundary_constOfIsEmpty]
      simp [φ, Ring.lie_def]
    rw [(isSeparabilityIdempotent_matrix_sum_single K (Classical.arbitrary ι)
      ).hochschildBimoduleCocycles_one_eq_range (Matrix ι ι K),
      ← LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range c), hc, LinearMap.range_comp,
      LinearMap.range_neg, φ.finrank_map_eq]
    exact Matrix.finrank_adRange K ι

/-- The centre of `Matrix ι ι K` for nonempty `ι`, as the degree-zero Hochschild cocycles, is
one-dimensional. -/
theorem finrank_hochschildBimoduleCocycles_zero_matrix [Nonempty ι] :
    Module.finrank K (hochschildBimoduleCocycles K (Matrix ι ι K) (Matrix ι ι K) 0) = 1 := by
  let c := hochschildBimoduleCochainZeroEquiv K (Matrix ι ι K) (Matrix ι ι K)
  have hc : (hochschildBimoduleCocycles K _ _ 0).map c.toLinearMap =
      LinearMap.range (Algebra.linearMap K (Matrix ι ι K)) := by
    ext m
    rw [Submodule.mem_map_equiv, mem_hochschildBimoduleCocycles_zero_iff, LinearMap.mem_range]
    simp_rw [c, hochschildBimoduleCochainZeroEquiv_symm_apply, MultilinearMap.constOfIsEmpty_apply,
      Function.const_apply, smul_eq_mul, op_smul_eq_mul, ← Semigroup.mem_center_iff,
      Matrix.center_eq_range, Set.mem_range, Algebra.linearMap_apply, Matrix.algebraMap_eq_diagonal,
      Matrix.scalar_apply, Pi.algebraMap_def, Algebra.algebraMap_self, RingHom.id_apply]
  rw [← c.finrank_map_eq, hc, LinearMap.finrank_range_of_inj, Module.finrank_self]
  intro r s h
  simpa [Matrix.algebraMap_eq_diagonal, Matrix.diagonal_eq_diagonal_iff] using h

end Matrix

/-- A commutative ring `R` has no nonzero `R`-linear derivations `R → R`: its degree-one
Hochschild cocycles vanish. -/
theorem hochschildBimoduleCocycles_one_self_eq_bot (R : Type*) [CommRing R] :
    hochschildBimoduleCocycles R R R 1 = ⊥ :=
  (isSeparabilityIdempotent_one_tmul_one R).hochschildBimoduleCocycles_one_eq_bot R
    fun a m => by simp [mul_comm]

end TauCeti
