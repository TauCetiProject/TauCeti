/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.Basic
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import TauCeti.Algebra.BigOperators.NatAntidiagonal
public import TauCeti.Combinatorics.Enumerative.Composition
public import TauCeti.LinearAlgebra.FreeAlgebra

/-!
# Noncommutative symmetric functions

The semiring `NSym` of noncommutative symmetric functions over a commutative semiring `R` (a ring
when `R` is a commutative ring) is the free `R`-algebra on generators `H₁, H₂, …`, graded with
`H_n` in degree `n`. Setting `H₀ = 1`, the product `H_α = H_(a₁) ⋯ H_(a_k)` over the parts of a
composition `α = (a₁, …, a_k)`, in order, gives an `R`-basis indexed by all compositions. The
comultiplication `Δ(H_n) = ∑_{i + j = n} H_i ⊗ H_j` and the counit `ε(H_n) = 0` for `n ≥ 1` make
`NSym` a cocommutative bialgebra, which is not commutative when `R` is nontrivial:
`H₁ H₂ ≠ H₂ H₁`.

Under the pairing of `NSym` with the quasisymmetric functions the basis `H_α` is dual to the
monomial quasisymmetric functions `M_α`, and `H_n ↦ h_n` extends to a surjective homomorphism from
`NSym` onto the symmetric functions, which forgets the order of the factors.

## Main definitions

* `TauCeti.NoncommSymmetricFunction R`: the semiring `NSym` over `R`, the free algebra on `ℕ`, the
  generator `r` standing for `H_(r + 1)`.
* `TauCeti.NoncommSymmetricFunction.hsymm R n`: the complete homogeneous generator `H_n`, with
  `H₀ = 1`.
* `TauCeti.NoncommSymmetricFunction.lift`: the universal property, an algebra homomorphism out
  of `NSym` is given freely by the images of `H₁, H₂, …`.
* `TauCeti.NoncommSymmetricFunction.hsymmComposition R α`: the product `H_α` over a composition.
* `TauCeti.NoncommSymmetricFunction.basisHsymm R`: the basis `H_α` indexed by `Σ n, Composition n`.
* `TauCeti.NoncommSymmetricFunction.homogeneousSubmodule R n`: the degree `n` component, spanned
  by the `H_α` with `α` a composition of `n`; `instGradedAlgebra` is the grading, and
  `basisHomogeneousSubmodule R n` is the basis `H_α` of the degree `n` component.
* `TauCeti.NoncommSymmetricFunction.instBialgebra`: the bialgebra structure.

## Main results

* `TauCeti.NoncommSymmetricFunction.basisHsymm_apply`: the basis vector at `α` is `H_α`.
* `TauCeti.NoncommSymmetricFunction.comul_hsymm`: `Δ(H_n) = ∑_{i + j = n} H_i ⊗ H_j`.
* `TauCeti.NoncommSymmetricFunction.counit_hsymm`: `ε(H_n)` is `1` for `n = 0` and `0` otherwise.
* `TauCeti.NoncommSymmetricFunction.instIsCocomm`: the comultiplication is cocommutative.
* `TauCeti.NoncommSymmetricFunction.not_commute_hsymm_one_hsymm_two`: over a nontrivial semiring,
  `H₁ H₂ ≠ H₂ H₁`.

## References

* I. M. Gelfand, D. Krob, A. Lascoux, B. Leclerc, V. S. Retakh and J.-Y. Thibon,
  *Noncommutative symmetric functions*, Adv. Math. 112 (1995), 218–348.
* D. Grinberg and V. Reiner, *Hopf algebras in combinatorics*, arXiv:1409.8356, §5.4.
* The bialgebra instance is built with `Bialgebra.ofAlgHom` from maps given by the universal
  property, following `TauCeti.SymmetricFunction.instBialgebra` and Mathlib's
  `SymmetricAlgebra.instBialgebra`; the grading is built with `GradedAlgebra.ofAlgHom`, following
  Mathlib's `TensorAlgebra.gradedAlgebra`.
-/

public section

open DirectSum Finset TensorProduct

namespace TauCeti

variable (R : Type*) [CommSemiring R]

/-- The semiring `NSym` of **noncommutative symmetric functions** over `R`: the free `R`-algebra on
`ℕ`, the generator `r` standing for the complete homogeneous function `H_(r + 1)`
(`TauCeti.NoncommSymmetricFunction.hsymm`). -/
@[expose] def NoncommSymmetricFunction : Type _ := FreeAlgebra R ℕ

namespace NoncommSymmetricFunction

instance : Semiring (NoncommSymmetricFunction R) :=
  inferInstanceAs (Semiring (FreeAlgebra R ℕ))

instance : Algebra R (NoncommSymmetricFunction R) :=
  inferInstanceAs (Algebra R (FreeAlgebra R ℕ))

instance {R : Type*} [CommRing R] : Ring (NoncommSymmetricFunction R) :=
  inferInstanceAs (Ring (FreeAlgebra R ℕ))

/-- The **noncommutative complete homogeneous function** `H_n`: the unit for `n = 0`, and the free
generator `n - 1` otherwise. -/
def hsymm : ℕ → NoncommSymmetricFunction R
  | 0 => 1
  | r + 1 => FreeAlgebra.ι R r

@[simp]
theorem hsymm_zero : hsymm R 0 = 1 := (rfl)

section Lift

variable {R} {A : Type*} [Semiring A] [Algebra R A]

/-- **The universal property of `NSym`**: an algebra homomorphism out of `NSym` is given freely by
the images of `H₁, H₂, …`, the value at `r` being the image of `H_(r + 1)`. -/
def lift : (ℕ → A) ≃ (NoncommSymmetricFunction R →ₐ[R] A) :=
  FreeAlgebra.lift R

@[simp]
theorem lift_hsymm_succ (f : ℕ → A) (r : ℕ) : lift f (hsymm R (r + 1)) = f r :=
  FreeAlgebra.lift_ι_apply f r

@[simp]
theorem lift_symm_apply (φ : NoncommSymmetricFunction R →ₐ[R] A) (r : ℕ) :
    lift.symm φ r = φ (hsymm R (r + 1)) :=
  congrFun (FreeAlgebra.lift_symm_apply (R := R) (X := ℕ) (A := A) φ) r

/-- Two algebra homomorphisms out of `NSym` agreeing on `H₁, H₂, …` are equal. -/
@[ext]
theorem algHom_ext {φ ψ : NoncommSymmetricFunction R →ₐ[R] A}
    (h : ∀ r, φ (hsymm R (r + 1)) = ψ (hsymm R (r + 1))) : φ = ψ :=
  FreeAlgebra.hom_ext (funext h)

end Lift

/-! ### The basis `H_α` -/

/-- The product `H_α = H_(a₁) ⋯ H_(a_k)` over the parts of a composition `α = (a₁, …, a_k)`, in
order. -/
def hsymmComposition {n : ℕ} (α : Composition n) : NoncommSymmetricFunction R :=
  (α.blocks.map (hsymm R)).prod

theorem hsymmComposition_def {n : ℕ} (α : Composition n) :
    hsymmComposition R α = (α.blocks.map (hsymm R)).prod := (rfl)

@[simp]
theorem hsymmComposition_single {n : ℕ} (h : 0 < n) :
    hsymmComposition R (Composition.single n h) = hsymm R n := by
  simp [hsymmComposition_def]

@[simp]
theorem hsymmComposition_ones (n : ℕ) :
    hsymmComposition R (Composition.ones n) = hsymm R 1 ^ n := by
  simp [hsymmComposition_def, Composition.ones_blocks]

@[simp]
theorem hsymmComposition_append {m n : ℕ} (α : Composition m) (β : Composition n) :
    hsymmComposition R (α.append β) = hsymmComposition R α * hsymmComposition R β := by
  simp [hsymmComposition_def]

/-- **The basis `H_α` of `NSym`**, indexed by the compositions of all sizes. -/
noncomputable def basisHsymm : Module.Basis (Σ n, Composition n) R (NoncommSymmetricFunction R) :=
  (FreeAlgebra.basisFreeMonoid R ℕ).reindex
    (FreeMonoid.toListEquiv.trans Composition.sigmaEquivList.symm)

@[simp]
theorem basisHsymm_apply (α : Σ n, Composition n) : basisHsymm R α = hsymmComposition R α.2 := by
  have h := (FreeAlgebra.basisFreeMonoid R ℕ).reindex_apply
    (FreeMonoid.toListEquiv.trans Composition.sigmaEquivList.symm) α
  -- `FreeMonoid.toListEquiv` is `FreeMonoid.toList`, with inverse `FreeMonoid.ofList`
  have hw : ((FreeMonoid.toListEquiv.trans Composition.sigmaEquivList.symm).symm α).toList =
      α.2.blocks.map (· - 1) := by
    rw [Equiv.symm_trans_apply, Equiv.symm_symm, Composition.sigmaEquivList_apply]
    exact FreeMonoid.toListEquiv.apply_symm_apply _
  rw [basisFreeMonoid_apply, hw, List.map_map] at h
  refine h.trans ?_
  rw [hsymmComposition_def]
  congr 1
  refine List.map_congr_left fun b hb => ?_
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (α.2.blocks_pos hb).ne'
  -- `hsymm R (r + 1)` is the generator `FreeAlgebra.ι R r` by definition
  rfl

/-- **`NSym` is not commutative**: over a nontrivial semiring, `H₁ H₂ ≠ H₂ H₁`. -/
theorem not_commute_hsymm_one_hsymm_two [Nontrivial R] : ¬Commute (hsymm R 1) (hsymm R 2) := by
  have h12 : hsymm R 1 * hsymm R 2 = basisHsymm R ⟨3, ⟨[1, 2], by simp, rfl⟩⟩ := by
    simp [hsymmComposition_def]
  have h21 : hsymm R 2 * hsymm R 1 = basisHsymm R ⟨3, ⟨[2, 1], by simp, rfl⟩⟩ := by
    simp [hsymmComposition_def]
  rw [Commute, SemiconjBy, h12, h21]
  exact (basisHsymm R).injective.ne (by decide)

/-! ### The grading -/

/-- The **degree `n` component** of `NSym`: the span of the `H_α` with `α` a composition of `n`. -/
def homogeneousSubmodule (n : ℕ) : Submodule R (NoncommSymmetricFunction R) :=
  Submodule.span R (Set.range (hsymmComposition R (n := n)))

theorem hsymmComposition_mem_homogeneousSubmodule {n : ℕ} (α : Composition n) :
    hsymmComposition R α ∈ homogeneousSubmodule R n :=
  Submodule.subset_span (Set.mem_range_self α)

theorem hsymm_mem_homogeneousSubmodule (n : ℕ) : hsymm R n ∈ homogeneousSubmodule R n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simpa using hsymmComposition_mem_homogeneousSubmodule R (Composition.ones 0)
  · simpa using hsymmComposition_mem_homogeneousSubmodule R (Composition.single n hn)

/-- The `H_α` with `α` a composition of `n` are linearly independent. -/
theorem linearIndependent_hsymmComposition (n : ℕ) :
    LinearIndependent R (hsymmComposition R (n := n)) := by
  simpa [Function.comp_def] using
    (basisHsymm R).linearIndependent.comp (Sigma.mk n) sigma_mk_injective

/-- **The basis `H_α` of the degree `n` component**, indexed by the compositions of `n`. -/
noncomputable def basisHomogeneousSubmodule (n : ℕ) :
    Module.Basis (Composition n) R (homogeneousSubmodule R n) :=
  Module.Basis.span (linearIndependent_hsymmComposition R n)

@[simp]
theorem coe_basisHomogeneousSubmodule_apply (n : ℕ) (α : Composition n) :
    (basisHomogeneousSubmodule R n α : NoncommSymmetricFunction R) = hsymmComposition R α :=
  Module.Basis.coe_span_apply _ α

instance : SetLike.GradedMonoid (homogeneousSubmodule R) where
  one_mem := by simpa using hsymm_mem_homogeneousSubmodule R 0
  mul_mem i j x y hx hy := by
    have h : homogeneousSubmodule R i * homogeneousSubmodule R j ≤
        homogeneousSubmodule R (i + j) := by
      rw [homogeneousSubmodule, homogeneousSubmodule, Submodule.span_mul_span,
        Submodule.span_le]
      rintro _ ⟨_, ⟨α, rfl⟩, _, ⟨β, rfl⟩, rfl⟩
      simpa using hsymmComposition_mem_homogeneousSubmodule R (α.append β)
    exact h (Submodule.mul_mem_mul hx hy)

/- The decomposition of `NSym` into its homogeneous components is the algebra homomorphism sending
`H_n` to itself, placed in degree `n`. It is written out in the statements below, rather than
named by a private definition, because the grading instance must not refer to private
declarations. -/

private theorem lift_of_hsymm (n : ℕ) :
    lift (fun r => DirectSum.of (fun i => homogeneousSubmodule R i) (r + 1)
        ⟨hsymm R (r + 1), hsymm_mem_homogeneousSubmodule R (r + 1)⟩) (hsymm R n) =
      DirectSum.of (fun i => homogeneousSubmodule R i) n
        ⟨hsymm R n, hsymm_mem_homogeneousSubmodule R n⟩ := by
  cases n with
  | zero => exact (map_one _).trans (DirectSum.of_zero_one _).symm
  | succ r => exact lift_hsymm_succ _ r

private theorem list_prod_hsymm_mem (l : List ℕ) :
    (l.map (hsymm R)).prod ∈ homogeneousSubmodule R l.sum := by
  simpa using SetLike.list_prod_map_mem_graded l id (hsymm R)
    fun j _ => hsymm_mem_homogeneousSubmodule R j

private theorem lift_of_list_prod_hsymm (l : List ℕ) :
    lift (fun r => DirectSum.of (fun i => homogeneousSubmodule R i) (r + 1)
        ⟨hsymm R (r + 1), hsymm_mem_homogeneousSubmodule R (r + 1)⟩) (l.map (hsymm R)).prod =
      DirectSum.of (fun i => homogeneousSubmodule R i) l.sum
        ⟨(l.map (hsymm R)).prod, list_prod_hsymm_mem R l⟩ := by
  induction l with
  | nil => exact (map_one _).trans (DirectSum.of_zero_one _).symm
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, map_mul, ih, lift_of_hsymm, DirectSum.of_mul_of]
    exact DirectSum.of_eq_of_gradedMonoid_eq (Sigma.subtype_ext List.sum_cons.symm rfl)

/-- **The grading of `NSym`** with `H_n` in degree `n`: the degree `n` component is
`TauCeti.NoncommSymmetricFunction.homogeneousSubmodule R n`. -/
noncomputable instance instGradedAlgebra : GradedAlgebra (homogeneousSubmodule R) :=
  GradedAlgebra.ofAlgHom _
    (lift fun r => DirectSum.of (fun i => homogeneousSubmodule R i) (r + 1)
      ⟨hsymm R (r + 1), hsymm_mem_homogeneousSubmodule R (r + 1)⟩)
    (algHom_ext fun r => by simp)
    fun i x => by
      obtain ⟨x, hx⟩ := x
      rw [Subtype.coe_mk]
      induction hx using Submodule.span_induction with
      | mem _ h =>
        obtain ⟨α, rfl⟩ := h
        -- `hsymmComposition R α` is the list product `lift_of_list_prod_hsymm` computes
        refine (lift_of_list_prod_hsymm R α.blocks).trans ?_
        exact DirectSum.of_eq_of_gradedMonoid_eq (Sigma.subtype_ext α.blocks_sum rfl)
      | zero => exact (map_zero _).trans (map_zero (DirectSum.of _ i)).symm
      -- in the last two cases, the operations of a submodule are those of the ambient module
      | add x y hx hy ihx ihy =>
        rw [map_add, ihx, ihy, ← map_add]
        rfl
      | smul r x hx ih =>
        simp only [map_smul, ih, ← DirectSum.of_smul]
        rfl

/-! ### The bialgebra structure -/

/- The comultiplication is the algebra homomorphism prescribed on the generators by
`H_(r + 1) ↦ ∑_{i + j = r + 1} H_i ⊗ H_j`, and the counit is the one killing every generator. The
two are written out in the statements below, rather than named by private definitions, because the
bialgebra instance must not refer to private declarations. -/

private theorem lift_comul_hsymm (n : ℕ) :
    (lift fun r => ∑ p ∈ antidiagonal (r + 1), hsymm R p.1 ⊗ₜ[R] hsymm R p.2) (hsymm R n) =
      ∑ p ∈ antidiagonal n, hsymm R p.1 ⊗ₜ[R] hsymm R p.2 := by
  cases n with
  | zero => simp [Algebra.TensorProduct.one_def]
  | succ r => exact lift_hsymm_succ _ r

private theorem lift_counit_hsymm (n : ℕ) :
    (lift fun _ => (0 : R)) (hsymm R n) = if n = 0 then 1 else 0 := by
  cases n <;> simp

section Laws

variable {R} {Δ : NoncommSymmetricFunction R →ₐ[R]
    NoncommSymmetricFunction R ⊗[R] NoncommSymmetricFunction R}
  {ε : NoncommSymmetricFunction R →ₐ[R] R}

/-- A comultiplication with `Δ(H_n) = ∑_{i + j = n} H_i ⊗ H_j` is coassociative. -/
private theorem coassoc_of_comul_hsymm
    (hΔ : ∀ n, Δ (hsymm R n) = ∑ p ∈ antidiagonal n, hsymm R p.1 ⊗ₜ[R] hsymm R p.2) :
    (Algebra.TensorProduct.assoc R R R _ _ _).toAlgHom.comp
        ((Algebra.TensorProduct.map Δ (.id R _)).comp Δ) =
      (Algebra.TensorProduct.map (.id R _) Δ).comp Δ := by
  refine algHom_ext fun r => ?_
  simp only [AlgHom.comp_apply, hΔ, map_sum, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
    sum_tmul, tmul_sum, AlgEquiv.coe_toAlgHom, Algebra.TensorProduct.assoc_tmul]
  exact Finset.Nat.sum_antidiagonal_sum_antidiagonal_fst _ fun a b c =>
    hsymm R a ⊗ₜ[R] (hsymm R b ⊗ₜ[R] hsymm R c)

/-- The left counit law for `Δ(H_n) = ∑_{i + j = n} H_i ⊗ H_j` and `ε(H_n) = δ_{n0}`. -/
private theorem rTensor_counit_comp_comul_of_hsymm
    (hΔ : ∀ n, Δ (hsymm R n) = ∑ p ∈ antidiagonal n, hsymm R p.1 ⊗ₜ[R] hsymm R p.2)
    (hε : ∀ n, ε (hsymm R n) = if n = 0 then 1 else 0) :
    (Algebra.TensorProduct.map ε (.id R _)).comp Δ =
      (Algebra.TensorProduct.lid R (NoncommSymmetricFunction R)).symm :=
  algHom_ext fun r => by simp [hΔ, hε, Finset.Nat.sum_antidiagonal_succ]

/-- The right counit law for `Δ(H_n) = ∑_{i + j = n} H_i ⊗ H_j` and `ε(H_n) = δ_{n0}`. -/
private theorem lTensor_counit_comp_comul_of_hsymm
    (hΔ : ∀ n, Δ (hsymm R n) = ∑ p ∈ antidiagonal n, hsymm R p.1 ⊗ₜ[R] hsymm R p.2)
    (hε : ∀ n, ε (hsymm R n) = if n = 0 then 1 else 0) :
    (Algebra.TensorProduct.map (.id R _) ε).comp Δ =
      (Algebra.TensorProduct.rid R R (NoncommSymmetricFunction R)).symm :=
  algHom_ext fun r => by simp [hΔ, hε, Finset.Nat.sum_antidiagonal_succ']

end Laws

/-- **The bialgebra of noncommutative symmetric functions**: the comultiplication sends `H_n` to
`∑_{i + j = n} H_i ⊗ H_j` (`TauCeti.NoncommSymmetricFunction.comul_hsymm`), and the counit kills
`H_n` for `n ≥ 1` (`TauCeti.NoncommSymmetricFunction.counit_hsymm`). -/
noncomputable instance instBialgebra : Bialgebra R (NoncommSymmetricFunction R) :=
  .ofAlgHom (lift fun r => ∑ p ∈ antidiagonal (r + 1), hsymm R p.1 ⊗ₜ[R] hsymm R p.2)
    (lift fun _ => 0)
    (by exact coassoc_of_comul_hsymm (lift_comul_hsymm R))
    (by exact rTensor_counit_comp_comul_of_hsymm (lift_comul_hsymm R) (lift_counit_hsymm R))
    (by exact lTensor_counit_comp_comul_of_hsymm (lift_comul_hsymm R) (lift_counit_hsymm R))

/-- **The coproduct of a complete homogeneous function**: `Δ(H_n) = ∑_{i + j = n} H_i ⊗ H_j`. -/
@[simp]
theorem comul_hsymm (n : ℕ) :
    Coalgebra.comul (R := R) (hsymm R n) =
      ∑ p ∈ antidiagonal n, hsymm R p.1 ⊗ₜ[R] hsymm R p.2 :=
  lift_comul_hsymm R n

/-- **The counit of a complete homogeneous function**: `ε(H₀) = 1` and `ε(H_n) = 0` for
`n ≥ 1`. -/
@[simp]
theorem counit_hsymm (n : ℕ) :
    Coalgebra.counit (R := R) (hsymm R n) = if n = 0 then 1 else 0 :=
  lift_counit_hsymm R n

/-- **The comultiplication of `NSym` is cocommutative.** -/
instance instIsCocomm : Coalgebra.IsCocomm R (NoncommSymmetricFunction R) where
  comm_comp_comul := by
    have h : (Algebra.TensorProduct.comm R (NoncommSymmetricFunction R)
        (NoncommSymmetricFunction R)).toAlgHom.comp (Bialgebra.comulAlgHom R _) =
        Bialgebra.comulAlgHom R (NoncommSymmetricFunction R) :=
      algHom_ext fun r => by
        simp only [AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, comul_hsymm, map_sum]
        exact Finset.Nat.sum_antidiagonal_swap.symm.trans (by simp)
    congrm ($h).toLinearMap

end NoncommSymmetricFunction

end TauCeti
