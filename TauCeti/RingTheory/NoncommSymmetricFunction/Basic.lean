/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Composition
public import TauCeti.LinearAlgebra.FreeAlgebra

/-!
# Noncommutative symmetric functions

The semiring `NSym` of noncommutative symmetric functions over a commutative semiring `R` (a ring
when `R` is a commutative ring) is the free `R`-algebra on generators `H₁, H₂, …`. Setting
`H₀ = 1`, the product `H_α = H_(a₁) ⋯ H_(a_k)` over the parts of a composition
`α = (a₁, …, a_k)`, in order, gives an `R`-basis indexed by all compositions. Over a nontrivial
semiring, two generators `H_m` and `H_n` commute exactly when one of them is `H₀ = 1` or `m = n`,
so `NSym` is not commutative: `H₁ H₂ ≠ H₂ H₁`.

The grading, with `H_n` in degree `n`, is in
`TauCeti.RingTheory.NoncommSymmetricFunction.Grading`, and the cocommutative bialgebra structure,
with `Δ(H_n) = ∑_{i + j = n} H_i ⊗ H_j`, is in
`TauCeti.RingTheory.NoncommSymmetricFunction.Bialgebra`. Over a commutative ring, the elementary
functions `E_n` are in `TauCeti.RingTheory.NoncommSymmetricFunction.Elementary`, the Hopf algebra
structure in `TauCeti.RingTheory.NoncommSymmetricFunction.HopfAlgebra`, and the surjection
`H_n ↦ h_n` onto the symmetric functions, which forgets the order of the factors, in
`TauCeti.RingTheory.NoncommSymmetricFunction.SymmetricFunction`.

The pairing of `NSym` with the quasisymmetric functions, for which the basis `H_α` is dual to the
monomial quasisymmetric functions `M_α`, is in
`TauCeti.RingTheory.NoncommSymmetricFunction.Pairing`.

## Main definitions

* `TauCeti.NoncommSymmetricFunction R`: the semiring `NSym` over `R`.
* `TauCeti.NoncommSymmetricFunction.hsymm R n`: the complete homogeneous generator `H_n`, with
  `H₀ = 1`.
* `TauCeti.NoncommSymmetricFunction.hsymmAlgEquiv R`: `NSym` is the free algebra on `ℕ`, the
  generator `r` standing for `H_(r + 1)`.
* `TauCeti.NoncommSymmetricFunction.lift`: the universal property, an algebra homomorphism out
  of `NSym` is given freely by the images of `H₁, H₂, …`.
* `TauCeti.NoncommSymmetricFunction.hsymmComposition R α`: the product `H_α` over a composition.
* `TauCeti.NoncommSymmetricFunction.basisHsymm R`: the basis `H_α` indexed by `Σ n, Composition n`.

## Main results

* `TauCeti.NoncommSymmetricFunction.lift_hsymm`: for `g` with `g 0 = 1`, the lift of
  `r ↦ g (r + 1)` sends every `H_n` to `g n`.
* `TauCeti.NoncommSymmetricFunction.adjoin_range_hsymm_succ`: `H₁, H₂, …` generate `NSym`.
* `TauCeti.NoncommSymmetricFunction.prod_ofFn_hsymm`: the product `H_(a_0) ⋯ H_(a_(d-1))` over an
  exponent vector `a` is `H_α`, for `α` the composition of the nonzero exponents.
* `TauCeti.NoncommSymmetricFunction.basisHsymm_apply`: the basis vector at `α` is `H_α`.
* `TauCeti.NoncommSymmetricFunction.linearMap_ext_prod_ofFn_hsymm`: these products determine the
  linear maps out of `NSym`.
* `TauCeti.NoncommSymmetricFunction.commute_hsymm_iff`: over a nontrivial semiring, `H_m` and
  `H_n` commute exactly when `m = 0`, `n = 0` or `m = n`.
* `TauCeti.NoncommSymmetricFunction.not_commute_hsymm_one_hsymm_two`: over a nontrivial semiring,
  `H₁ H₂ ≠ H₂ H₁`.

## References

* I. M. Gelfand, D. Krob, A. Lascoux, B. Leclerc, V. S. Retakh and J.-Y. Thibon,
  *Noncommutative symmetric functions*, Adv. Math. 112 (1995), 218–348.
* D. Grinberg and V. Reiner, *Hopf algebras in combinatorics*, arXiv:1409.8356, §5.4.
-/

public section

namespace TauCeti

variable (R : Type*) [CommSemiring R]

/-- The semiring `NSym` of **noncommutative symmetric functions** over `R`: the free `R`-algebra on
`ℕ`, the generator `r` standing for the complete homogeneous function `H_(r + 1)`
(`TauCeti.NoncommSymmetricFunction.hsymm`). Use `TauCeti.NoncommSymmetricFunction.hsymmAlgEquiv`
to pass to the free algebra. -/
def NoncommSymmetricFunction : Type _ := FreeAlgebra R ℕ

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

/-- **`NSym` is the free algebra on `ℕ`**, the generator `r` standing for `H_(r + 1)`. -/
def hsymmAlgEquiv : FreeAlgebra R ℕ ≃ₐ[R] NoncommSymmetricFunction R :=
  AlgEquiv.refl

/-- The free generator `r` corresponds to `H_(r + 1)`. -/
@[simp]
theorem hsymmAlgEquiv_ι (r : ℕ) : hsymmAlgEquiv R (FreeAlgebra.ι R r) = hsymm R (r + 1) := (rfl)

/-- The generator `H_(r + 1)` corresponds to the free generator `r`. -/
@[simp]
theorem hsymmAlgEquiv_symm_hsymm_succ (r : ℕ) :
    (hsymmAlgEquiv R).symm (hsymm R (r + 1)) = FreeAlgebra.ι R r := (rfl)

section Lift

variable {R} {A : Type*} [Semiring A] [Algebra R A]

/-- **The universal property of `NSym`**: an algebra homomorphism out of `NSym` is given freely by
the images of `H₁, H₂, …`, the value at `r` being the image of `H_(r + 1)`. -/
def lift : (ℕ → A) ≃ (NoncommSymmetricFunction R →ₐ[R] A) :=
  FreeAlgebra.lift R

/-- The lift of `f` sends `H_(r + 1)` to `f r`. -/
@[simp]
theorem lift_hsymm_succ (f : ℕ → A) (r : ℕ) : lift f (hsymm R (r + 1)) = f r :=
  FreeAlgebra.lift_ι_apply f r

/-- For a family `g` with `g 0 = 1`, the lift of `r ↦ g (r + 1)` sends every `H_n` to `g n`,
including `H₀ = 1 ↦ g 0`. -/
theorem lift_hsymm (g : ℕ → A) (h0 : g 0 = 1) (n : ℕ) :
    lift (fun r => g (r + 1)) (hsymm R n) = g n := by
  cases n with
  | zero => rw [hsymm_zero, map_one, h0]
  | succ r => exact lift_hsymm_succ _ r

/-- The inverse of `TauCeti.NoncommSymmetricFunction.lift` recovers the images of the generators:
its value at `r` is the image of `H_(r + 1)`. -/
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

/-- **`NSym` is generated as an algebra by `H₁, H₂, …`.** -/
theorem adjoin_range_hsymm_succ :
    Algebra.adjoin R (Set.range fun r => hsymm R (r + 1)) = ⊤ :=
  FreeAlgebra.adjoin_range_ι R ℕ

/-! ### The basis `H_α` -/

/-- The product `H_α = H_(a₁) ⋯ H_(a_k)` over the parts of a composition `α = (a₁, …, a_k)`, in
order. -/
def hsymmComposition {n : ℕ} (α : Composition n) : NoncommSymmetricFunction R :=
  (α.blocks.map (hsymm R)).prod

/-- `H_α` is the ordered product of the `H_(a_i)` over the parts of `α`. -/
theorem hsymmComposition_def {n : ℕ} (α : Composition n) :
    hsymmComposition R α = (α.blocks.map (hsymm R)).prod := (rfl)

/-- The composition with a single part `n` gives `H_n`. -/
@[simp]
theorem hsymmComposition_single {n : ℕ} (h : 0 < n) :
    hsymmComposition R (Composition.single n h) = hsymm R n := by
  simp [hsymmComposition_def]

/-- The composition `(1, …, 1)` of `n` gives `H₁ ^ n`. -/
@[simp]
theorem hsymmComposition_ones (n : ℕ) :
    hsymmComposition R (Composition.ones n) = hsymm R 1 ^ n := by
  simp [hsymmComposition_def, Composition.ones_blocks]

/-- **Concatenation is ordered multiplication**: `H_(α ++ β) = H_α H_β`. -/
@[simp]
theorem hsymmComposition_append {m n : ℕ} (α : Composition m) (β : Composition n) :
    hsymmComposition R (α.append β) = hsymmComposition R α * hsymmComposition R β := by
  simp [hsymmComposition_def]

/-- **The product `H_(a_0) ⋯ H_(a_(d-1))` over an exponent vector `a`** on `Fin d` is `H_α`, for `α`
the composition of the nonzero exponents of `a` in the order of the letters, since `H₀ = 1`. -/
theorem prod_ofFn_hsymm {n d : ℕ} (a : Fin d →₀ ℕ) (ha : a.degree = n) :
    (List.ofFn fun i => hsymm R (a i)).prod = hsymmComposition R (.ofFinsupp a ha) := by
  rw [hsymmComposition_def, Composition.prod_map_blocks_ofFinsupp _ (hsymm_zero R)]

/-- **The basis `H_α` of `NSym`**, indexed by the compositions of all sizes. -/
noncomputable def basisHsymm : Module.Basis (Σ n, Composition n) R (NoncommSymmetricFunction R) :=
  (FreeAlgebra.basisFreeMonoid R ℕ).reindex
    (FreeMonoid.toListEquiv.trans Composition.sigmaEquivList.symm)

/-- **The basis vector of `TauCeti.NoncommSymmetricFunction.basisHsymm` at `α` is `H_α`.** -/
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

/-- **The coordinates of `H_α` in the basis `H_α`**: it is the basis vector of index `α`. -/
@[simp]
theorem basisHsymm_repr_hsymmComposition {n : ℕ} (α : Composition n) :
    (basisHsymm R).repr (hsymmComposition R α) = Finsupp.single ⟨n, α⟩ 1 := by
  rw [← basisHsymm_apply R ⟨n, α⟩, Module.Basis.repr_self]

/-- **Linear maps out of `NSym` are determined by their values at the products
`H_(a_0) ⋯ H_(a_(d-1))`** over the exponent vectors `a`, since these contain the basis `H_α`. -/
theorem linearMap_ext_prod_ofFn_hsymm {M : Type*} [AddCommMonoid M] [Module R M]
    {φ ψ : NoncommSymmetricFunction R →ₗ[R] M}
    (h : ∀ (d : ℕ) (a : Fin d →₀ ℕ), φ (List.ofFn fun i => hsymm R (a i)).prod =
      ψ (List.ofFn fun i => hsymm R (a i)).prod) : φ = ψ :=
  (basisHsymm R).ext fun ⟨n, α⟩ => by
    have hα := h _ (∑ i, Finsupp.single (id i) (α.blocksFun i))
    rwa [prod_ofFn_hsymm R _ (α.degree_sum_single_blocksFun id),
      α.ofFinsupp_sum_single strictMono_id, ← basisHsymm_apply R ⟨n, α⟩] at hα

/-- **When two generators commute**: over a nontrivial semiring, `H_m` and `H_n` commute exactly
when one of them is `H₀ = 1` or `m = n`. -/
theorem commute_hsymm_iff [Nontrivial R] {m n : ℕ} :
    Commute (hsymm R m) (hsymm R n) ↔ m = 0 ∨ n = 0 ∨ m = n := by
  refine ⟨fun h => ?_, ?_⟩
  · by_contra! hmn
    obtain ⟨hm, hn, hne⟩ := hmn
    have hpos : ∀ {i}, i ∈ [m, n] → 0 < i := by simp [Nat.pos_iff_ne_zero, hm, hn]
    have hpos' : ∀ {i}, i ∈ [n, m] → 0 < i := by simp [Nat.pos_iff_ne_zero, hm, hn]
    have hmn : hsymm R m * hsymm R n = basisHsymm R ⟨m + n, ⟨[m, n], hpos, by simp⟩⟩ := by
      simp [hsymmComposition_def]
    have hnm : hsymm R n * hsymm R m = basisHsymm R ⟨n + m, ⟨[n, m], hpos', by simp⟩⟩ := by
      simp [hsymmComposition_def]
    rw [Commute, SemiconjBy, hmn, hnm] at h
    have h' := Composition.sigma_eq_iff_blocks_eq.mp ((basisHsymm R).injective h)
    simp only [List.cons.injEq, and_true] at h'
    exact hne h'.1
  · rintro (rfl | rfl | rfl) <;> simp

/-- **`NSym` is not commutative**: over a nontrivial semiring, `H₁ H₂ ≠ H₂ H₁`. -/
theorem not_commute_hsymm_one_hsymm_two [Nontrivial R] : ¬Commute (hsymm R 1) (hsymm R 2) := by
  simp [commute_hsymm_iff]

end NoncommSymmetricFunction

end TauCeti
