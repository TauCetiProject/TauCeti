/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Derivation.PrincipalSymbol
public import TauCeti.RingTheory.FilteredAlgebra.AssociatedGraded.AlmostCommutative
import TauCeti.LinearAlgebra.Graded.ExtendByZero

/-!
# Symbols of differential operators

Let `A` be a commutative `R`-algebra. The differential operators `A → A` of order at most `m`
(`TauCeti.differentialOperators`) are the steps of an increasing multiplicative filtration. This
file indexes it by `ℤ`, with zero steps in negative degrees, and constructs its associated graded
algebra

`gr D_{A/R} = ⨁ₘ D^{≤ m} / D^{≤ m-1}`.

The class of an operator of order at most `m` in degree `m` is its *symbol* of degree `m`. Symbols
multiply: the product of the symbols of `P` and `Q` is the symbol of `P ∘ Q`. The commutator of
operators of orders at most `m` and `k` has order at most `m + k - 1`
(`TauCeti.lie_mem_differentialOperators`), so `gr D_{A/R}` is commutative, and it is an algebra
over its part `A` of degree zero.

## Main definitions and results

* `TauCeti.orderFiltration R A M N`: the filtration of the linear maps `M → N` by the order as
  differential operators, indexed by `ℤ`.
* `TauCeti.isAlmostCommutative_orderFiltration`: for `M = N = A` the filtration is almost
  commutative over `A`. So the general properties of symbols in `TauCeti.IsAlmostCommutative` apply:
  the symbol of degree `p` vanishes exactly on the operators of order at most `p - 1`
  (`TauCeti.IsAlmostCommutative.symbol_eq_zero_iff`) and is multiplicative
  (`TauCeti.IsAlmostCommutative.symbol_mul_symbol`).
* `TauCeti.orderFiltration.AssociatedGraded R A`: the associated graded algebra for `M = N = A`, a
  commutative `A`-algebra.
* `TauCeti.orderFiltration.symbol R A p`: the symbol of degree `p`.
* `TauCeti.orderFiltration.gradedPiece R A p`: the symbols of degree `p`, which grade the associated
  graded algebra over `A`.
* `TauCeti.orderFiltration.symmetricAlgebraToAssociatedGraded R A`: the canonical map from the
  symmetric algebra of the derivations of `A`. It is an isomorphism when `A` is a `ℚ`-algebra and
  `Ω[A⁄R]` is finite and projective, see
  `TauCeti.Algebra.LieRinehartAlgebra.EnvelopingAlgebra.DifferentialOperator`.

## Implementation notes

`TauCeti.commutatorSymbol` and the symbols of
`TauCeti.RingTheory.Derivation.DifferentialOperator.PrincipalParts.Symbol.Basic` describe the symbol
of one operator as a function on differentials. They also vanish exactly on the operators of lower
order (`TauCeti.orderFiltration.symbol_eq_zero_iff_commutatorSymbol`). The symbols of this file are
elements of an algebra, and can be added and multiplied for varying orders.

The filtration lives on all of `M →ₗ[R] N`, and it exhausts only the operators of finite order. The
associated graded algebra does not see the difference.

## References

* A. Grothendieck, *Éléments de géométrie algébrique IV*, Quatrième partie, §16.8.
* R. Hotta, K. Takeuchi, T. Tanisaki, *D-Modules, Perverse Sheaves, and Representation Theory*,
  §1.1.
-/

public section

noncomputable section

namespace TauCeti

/-! ### The order filtration -/

section Filtration

variable (R A M N : Type*) [CommSemiring R] [CommSemiring A] [Algebra R A]
  [AddCommMonoid M] [Module A M] [Module R M] [IsScalarTower R A M]
  [AddCommGroup N] [Module A N] [Module R N] [IsScalarTower R A N]

/-- The filtration of the `R`-linear maps `M → N` by their order as differential operators, indexed
by `ℤ`: the step of index `m : ℕ` consists of the operators of order at most `m`, and the steps of
negative index vanish. -/
def orderFiltration : ℤ → Submodule R (M →ₗ[R] N) :=
  Graded.extendByZero (differentialOperators R A M N)

variable {R A M N}

@[simp]
theorem orderFiltration_natCast (m : ℕ) :
    orderFiltration R A M N m = differentialOperators R A M N m :=
  Graded.extendByZero_natCast _ m

@[simp]
theorem orderFiltration_natCast_add_one (m : ℕ) :
    orderFiltration R A M N (m + 1) = differentialOperators R A M N (m + 1) :=
  mod_cast orderFiltration_natCast (m + 1)

@[simp]
theorem orderFiltration_zero :
    orderFiltration R A M N 0 = differentialOperators R A M N 0 :=
  mod_cast orderFiltration_natCast 0

@[simp]
theorem orderFiltration_one :
    orderFiltration R A M N 1 = differentialOperators R A M N 1 :=
  mod_cast orderFiltration_natCast 1

/-- The steps of negative index vanish. -/
theorem orderFiltration_eq_bot {p : ℤ} (hp : p < 0) : orderFiltration R A M N p = ⊥ :=
  Graded.extendByZero_of_neg _ hp

variable (R A M N) in
/-- The order filtration is increasing. -/
theorem orderFiltration_mono : Monotone (orderFiltration R A M N) := by
  intro p q hpq
  obtain hp | hp := lt_or_ge p 0
  · exact (orderFiltration_eq_bot hp).trans_le bot_le
  · lift p to ℕ using hp
    lift q to ℕ using by omega
    simpa using differentialOperators_mono (by exact_mod_cast hpq)

/-- The steps of the order filtration are stable under multiplication by elements of `A`. -/
theorem smul_mem_orderFiltration (a : A) {p : ℤ} {P : M →ₗ[R] N}
    (hP : P ∈ orderFiltration R A M N p) : a • P ∈ orderFiltration R A M N p := by
  obtain hp | hp := lt_or_ge p 0
  · rw [orderFiltration_eq_bot hp, Submodule.mem_bot] at hP ⊢
    rw [hP, smul_zero]
  · lift p to ℕ using hp
    rw [orderFiltration_natCast] at hP ⊢
    exact smul_mem_differentialOperators a hP

/-- An operator has order at most `p`, for `p ≥ 0`, exactly when its commutators with the
multiplications by elements of `A` have order at most `p - 1`. -/
theorem mem_orderFiltration_iff_smulCommutator {p : ℤ} (hp : 0 ≤ p) {P : M →ₗ[R] N} :
    P ∈ orderFiltration R A M N p ↔
      ∀ a : A, smulCommutator R a P ∈ orderFiltration R A M N (p - 1) := by
  lift p to ℕ using hp
  cases p with
  | zero => simp [orderFiltration_eq_bot, mem_differentialOperators_zero_iff_smulCommutator]
  | succ m => simp [mem_differentialOperators_succ_iff]

/-- Commutators with multiplications by elements of `A` lower the order by one. -/
theorem smulCommutator_mem_orderFiltration (a : A) {p : ℤ} {P : M →ₗ[R] N}
    (hP : P ∈ orderFiltration R A M N p) :
    smulCommutator R a P ∈ orderFiltration R A M N (p - 1) := by
  obtain hp | hp := lt_or_ge p 0
  · rw [orderFiltration_eq_bot hp, Submodule.mem_bot] at hP
    simp [hP]
  · exact (mem_orderFiltration_iff_smulCommutator hp).1 hP a

variable (R A N) in
/-- The order filtration of the `R`-linear endomorphisms of `N` is multiplicative. -/
instance : SetLike.GradedMonoid (orderFiltration R A N N) where
  one_mem := by simpa using SetLike.GradedOne.one_mem (A := differentialOperators R A N N)
  mul_mem _ _ _ _ := Graded.mul_mem_extendByZero fun hP hQ ↦
    SetLike.mul_mem_graded (A := differentialOperators R A N N) hP hQ

variable (R A N) in
/-- The identity lies in the step of index `1`, as the construction of the associated graded algebra
requires. -/
theorem one_mem_orderFiltration_one : (1 : Module.End R N) ∈ orderFiltration R A N N 1 :=
  orderFiltration_mono R A N N zero_le_one SetLike.GradedOne.one_mem

end Filtration

section Commutator

variable {R A : Type*} [CommSemiring R] [CommRing A] [Algebra R A]

/-- The commutator of operators on `A` of orders at most `p` and `q` has order at most
`p + q - 1`. For `p = q = 0` this says that the operators commute, which the truncated subtraction
of natural numbers in `TauCeti.lie_mem_differentialOperators` does not see. -/
theorem lie_mem_orderFiltration {p q : ℤ} {P Q : Module.End R A}
    (hP : P ∈ orderFiltration R A A A p) (hQ : Q ∈ orderFiltration R A A A q) :
    ⁅P, Q⁆ ∈ orderFiltration R A A A (p + q - 1) := by
  obtain hp | hp := lt_or_ge p 0
  · rw [orderFiltration_eq_bot hp, Submodule.mem_bot] at hP
    simp [hP, Ring.lie_def]
  obtain hq | hq := lt_or_ge q 0
  · rw [orderFiltration_eq_bot hq, Submodule.mem_bot] at hQ
    simp [hQ, Ring.lie_def]
  lift p to ℕ using hp
  lift q to ℕ using hq
  rw [orderFiltration_natCast] at hP hQ
  obtain h | h := Nat.eq_zero_or_pos (p + q)
  · obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := by omega
    rw [lie_eq_zero_of_mem_differentialOperators_zero hP hQ]
    exact zero_mem _
  · rw [show (p + q - 1 : ℤ) = (p + q - 1 : ℕ) by omega, orderFiltration_natCast]
    exact lie_mem_differentialOperators hP hQ

end Commutator

/-! ### The associated graded algebra -/

/-- The order filtration of the operators on `A` is almost commutative over `A`, which acts by
multiplication. -/
theorem isAlmostCommutative_orderFiltration (R A : Type*) [CommRing R] [CommRing A] [Algebra R A] :
    IsAlmostCommutative (orderFiltration R A A A) (Algebra.lsmul R R A : A →ₐ[R] _) where
  one_mem_one := one_mem_orderFiltration_one R A A
  map_mem_zero a := by
    simpa using Algebra.lsmul_mem_differentialOperators_zero (R := R) (A := A) (M := A) a
  mul_sub_mul_mem hP hQ := by simpa only [Ring.lie_def] using lie_mem_orderFiltration hP hQ

namespace orderFiltration

variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]

/-- The associated graded algebra of the differential operators on the commutative `R`-algebra `A`,
for the filtration by the order. It is a commutative `A`-algebra. -/
abbrev AssociatedGraded : Type _ :=
  (isAlmostCommutative_orderFiltration R A).AssociatedGraded

/-- The symbol of degree `p` of a differential operator on `A` of order at most `p`. -/
abbrev symbol (p : ℤ) : orderFiltration R A A A p →+ AssociatedGraded R A :=
  (isAlmostCommutative_orderFiltration R A).symbol p

/-- The homogeneous part of degree `p` of the associated graded algebra: the symbols of
degree `p`. -/
abbrev gradedPiece (p : ℤ) : Submodule A (AssociatedGraded R A) :=
  (isAlmostCommutative_orderFiltration R A).gradedPiece p

variable {R A}

/-- The symbol of degree `m + 1` vanishes exactly when the symbol defined by `m + 1`-fold iterated
commutators with elements of `A` does. -/
theorem symbol_eq_zero_iff_commutatorSymbol {m : ℕ} (P : differentialOperators R A A A (m + 1)) :
    symbol R A (m + 1) ⟨P, by simp⟩ = 0 ↔ commutatorSymbol R A A A (m + 1) P = 0 := by
  simp [IsAlmostCommutative.symbol_eq_zero_iff, commutatorSymbol_eq_zero_iff]

/-- The scalar multiplication of `A` on symbols multiplies the values of the operators. -/
theorem smul_symbol (a : A) {p : ℤ} (P : orderFiltration R A A A p) :
    a • symbol R A p P = symbol R A p ⟨a • P, smul_mem_orderFiltration a P.property⟩ := by
  rw [IsAlmostCommutative.smul_symbol]
  exact IsAlmostCommutative.symbol_congr rfl (LinearMap.ext fun _ ↦ by simp)

/-! ### The map from the symmetric algebra of the derivations -/

variable (R A) in
/-- **The canonical map `Sym_A(Der_R(A)) → gr D_{A/R}`** of commutative `A`-algebras, which sends a
derivation to its symbol of degree `1`. -/
def symmetricAlgebraToAssociatedGraded :
    SymmetricAlgebra A (Derivation R A A) →ₐ[A] AssociatedGraded R A :=
  SymmetricAlgebra.lift
    { toFun δ := symbol R A 1 ⟨δ, by simpa using δ.mem_differentialOperators_one⟩
      map_add' δ ε := by simp [← map_add]
      map_smul' a δ := by simp [smul_symbol] }

@[simp]
theorem symmetricAlgebraToAssociatedGraded_ι (δ : Derivation R A A) :
    symmetricAlgebraToAssociatedGraded R A (SymmetricAlgebra.ι A _ δ) =
      symbol R A 1 ⟨δ, by simpa using δ.mem_differentialOperators_one⟩ :=
  SymmetricAlgebra.lift_ι_apply _ δ

/-- A composite of `n` derivations of `A` is a differential operator of order at most `n`. -/
theorem prod_map_derivation_mem_orderFiltration (l : List (Derivation R A A)) :
    (l.map fun δ : Derivation R A A ↦ (δ.toLinearMap : Module.End R A)).prod ∈
      orderFiltration R A A A l.length := by
  simpa using SetLike.list_prod_map_mem_graded (A := orderFiltration R A A A) l (fun _ ↦ 1)
    (fun δ ↦ δ.toLinearMap) fun δ _ ↦ by simpa using δ.mem_differentialOperators_one

/-- The canonical map sends the product of `n` derivations to the symbol of degree `n` of their
composite. -/
theorem symmetricAlgebraToAssociatedGraded_prod_map_ι (l : List (Derivation R A A)) :
    symmetricAlgebraToAssociatedGraded R A (l.map (SymmetricAlgebra.ι A _)).prod =
      symbol R A l.length ⟨(l.map fun δ : Derivation R A A ↦ (δ.toLinearMap : Module.End R A)).prod,
        prod_map_derivation_mem_orderFiltration l⟩ := by
  rw [map_list_prod, List.map_map]
  simp only [Function.comp_def, symmetricAlgebraToAssociatedGraded_ι]
  rw [IsAlmostCommutative.prod_map_symbol l (fun _ ↦ 1) fun δ : Derivation R A A ↦
    ⟨δ.toLinearMap, by simpa using δ.mem_differentialOperators_one⟩]
  exact IsAlmostCommutative.symbol_congr (by simp) rfl

/-- The canonical map sends forms of degree `n` to homogeneous elements of degree `n`. -/
theorem symmetricAlgebraToAssociatedGraded_mem_gradedPiece {n : ℕ}
    {s : SymmetricAlgebra A (Derivation R A A)}
    (hs : s ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule A (Derivation R A A) n) :
    symmetricAlgebraToAssociatedGraded R A s ∈ gradedPiece R A n :=
  IsAlmostCommutative.apply_mem_gradedPiece_of_mem_homogeneousSubmodule (fun δ ↦ by simp) hs

end orderFiltration

end TauCeti
