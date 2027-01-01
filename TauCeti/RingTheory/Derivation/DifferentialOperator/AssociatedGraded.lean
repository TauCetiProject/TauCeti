/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SymmetricAlgebra.Homogeneous
public import TauCeti.RingTheory.Derivation.PrincipalSymbol
public import TauCeti.RingTheory.FilteredAlgebra.AssociatedGraded.Rees
import TauCeti.Algebra.DirectSum.Internal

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
* `TauCeti.orderFiltration.AssociatedGraded R A`: the associated graded algebra for `M = N = A`, a
  commutative `A`-algebra.
* `TauCeti.orderFiltration.symbol R A p`: the symbol of degree `p`. It vanishes exactly on the
  operators of order at most `p - 1` (`TauCeti.orderFiltration.symbol_eq_zero_iff`) and is
  multiplicative (`TauCeti.orderFiltration.symbol_mul_symbol`).
* `TauCeti.orderFiltration.gradedPiece R A p`: the symbols of degree `p`, which grade the associated
  graded algebra over `A`.
* `TauCeti.orderFiltration.symmetricAlgebraMap R A`: the canonical map from the symmetric algebra of
  the derivations of `A`. It is an isomorphism in characteristic zero when `Ω[A⁄R]` is finite and
  projective, see `TauCeti.Algebra.LieRinehartAlgebra.EnvelopingAlgebra.DifferentialOperator`.

## Implementation notes

`TauCeti.commutatorSymbol` and the symbols of
`TauCeti.RingTheory.Derivation.DifferentialOperator.PrincipalParts.Symbol.Basic` describe the symbol
of one operator as a function on differentials. They also vanish exactly on the operators of lower
order (`TauCeti.orderFiltration.symbol_eq_zero_iff_commutatorSymbol`). The symbols of this file are
elements of an algebra, and can be added and multiplied for varying orders.

The filtration lives on all of `M →ₗ[R] N`, and it exhausts only the operators of finite order. The
associated graded algebra does not see the difference.

As for the enveloping algebra of a Lie–Rinehart algebra
(`TauCeti.LieRinehartAlgebra.EnvelopingAlgebra.AssociatedGraded`), whose file this one follows, the
associated graded algebra is `TauCeti.laurentCoeffSubalgebra.AssociatedGraded` under a new name that
carries the `A`-algebra structure. For `A = R` that structure is not definitionally the `R`-algebra
structure of the quotient of the Rees algebra, so the latter is only available through
`TauCeti.orderFiltration.AssociatedGraded.equivRees`.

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
def orderFiltration : ℤ → Submodule R (M →ₗ[R] N)
  | .ofNat m => differentialOperators R A M N m
  | .negSucc _ => ⊥

variable {R A M N}

@[simp]
theorem orderFiltration_natCast (m : ℕ) :
    orderFiltration R A M N m = differentialOperators R A M N m :=
  (rfl)

@[simp]
theorem orderFiltration_natCast_add_one (m : ℕ) :
    orderFiltration R A M N (m + 1) = differentialOperators R A M N (m + 1) :=
  (rfl)

@[simp]
theorem orderFiltration_zero :
    orderFiltration R A M N 0 = differentialOperators R A M N 0 :=
  (rfl)

@[simp]
theorem orderFiltration_one :
    orderFiltration R A M N 1 = differentialOperators R A M N 1 :=
  (rfl)

/-- The steps of negative index vanish. -/
theorem orderFiltration_eq_bot {p : ℤ} (hp : p < 0) : orderFiltration R A M N p = ⊥ := by
  obtain ⟨n, rfl⟩ := Int.eq_negSucc_of_lt_zero hp
  rfl

variable (R A M N) in
/-- The order filtration is increasing. -/
theorem orderFiltration_mono : Monotone (orderFiltration R A M N) := by
  intro p q hpq
  obtain hp | hp := lt_or_ge p 0
  · exact (orderFiltration_eq_bot hp).trans_le bot_le
  · lift p to ℕ using hp
    lift q to ℕ using by omega
    exact differentialOperators_mono (by exact_mod_cast hpq)

/-- The steps of the order filtration are stable under multiplication by elements of `A`. -/
theorem smul_mem_orderFiltration (a : A) {p : ℤ} {P : M →ₗ[R] N}
    (hP : P ∈ orderFiltration R A M N p) : a • P ∈ orderFiltration R A M N p := by
  obtain hp | hp := lt_or_ge p 0
  · rw [orderFiltration_eq_bot hp, Submodule.mem_bot] at hP ⊢
    rw [hP, smul_zero]
  · lift p to ℕ using hp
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

variable (R N) in
/-- Multiplication by an element of `A` has order zero. -/
theorem lsmul_mem_orderFiltration_zero (a : A) :
    Algebra.lsmul R R N a ∈ orderFiltration R A N N 0 :=
  LinearMap.restrictScalars_mem_differentialOperators_zero (LinearMap.lsmul A N a)

variable (R A N) in
/-- The order filtration of the `R`-linear endomorphisms of `N` is multiplicative. -/
instance : SetLike.GradedMonoid (orderFiltration R A N N) where
  one_mem := SetLike.GradedOne.one_mem (A := differentialOperators R A N N)
  mul_mem p q P Q hP hQ := by
    obtain hp | hp := lt_or_ge p 0
    · rw [orderFiltration_eq_bot hp, Submodule.mem_bot] at hP
      rw [hP, zero_mul]
      exact zero_mem _
    obtain hq | hq := lt_or_ge q 0
    · rw [orderFiltration_eq_bot hq, Submodule.mem_bot] at hQ
      rw [hQ, mul_zero]
      exact zero_mem _
    lift p to ℕ using hp
    lift q to ℕ using hq
    rw [← Nat.cast_add]
    exact SetLike.mul_mem_graded (A := differentialOperators R A N N) hP hQ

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
  obtain h | h := Nat.eq_zero_or_pos (p + q)
  · obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := by omega
    rw [lie_eq_zero_of_mem_differentialOperators_zero hP hQ]
    exact zero_mem _
  · rw [show (p + q - 1 : ℤ) = (p + q - 1 : ℕ) by omega]
    exact lie_mem_differentialOperators hP hQ

end Commutator

/-! ### The associated graded algebra -/

namespace orderFiltration

variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]

/-- The associated graded algebra of the differential operators on the commutative `R`-algebra `A`,
for the filtration by the order. It is a commutative `A`-algebra. -/
def AssociatedGraded : Type _ :=
  laurentCoeffSubalgebra.AssociatedGraded (orderFiltration R A A A)
    (one_mem_orderFiltration_one R A A)

instance : Ring (AssociatedGraded R A) :=
  inferInstanceAs (Ring (laurentCoeffSubalgebra.AssociatedGraded (orderFiltration R A A A)
    (one_mem_orderFiltration_one R A A)))

/-- The associated graded algebra is, as a ring, the one constructed from the Rees algebra of the
filtration. -/
def AssociatedGraded.equivRees : AssociatedGraded R A ≃+*
    laurentCoeffSubalgebra.AssociatedGraded (orderFiltration R A A A)
      (one_mem_orderFiltration_one R A A) :=
  RingEquiv.refl _

instance : CommRing (AssociatedGraded R A) where
  mul_comm u v := (AssociatedGraded.equivRees R A).injective <| by
    rw [map_mul, map_mul]
    exact laurentCoeffSubalgebra.AssociatedGraded.mul_comm_of_forall_sub_mem _
      (fun _ _ _ hP _ hQ ↦ lie_mem_orderFiltration hP hQ) _ _

/-! ### Symbols -/

/-- The symbol of degree `p` of a differential operator on `A` of order at most `p`. -/
def symbol (p : ℤ) : orderFiltration R A A A p →+ AssociatedGraded R A :=
  (AssociatedGraded.equivRees R A).symm.toAddMonoidHom.comp
    (laurentCoeffSubalgebra.symbol _ (one_mem_orderFiltration_one R A A) p).toAddMonoidHom

@[simp]
theorem AssociatedGraded.equivRees_symbol (p : ℤ) (P : orderFiltration R A A A p) :
    equivRees R A (symbol R A p P) =
      laurentCoeffSubalgebra.symbol _ (one_mem_orderFiltration_one R A A) p P :=
  (rfl)

@[simp]
theorem AssociatedGraded.equivRees_symm_symbol (p : ℤ) (P : orderFiltration R A A A p) :
    (equivRees R A).symm
      (laurentCoeffSubalgebra.symbol _ (one_mem_orderFiltration_one R A A) p P) =
        symbol R A p P := by
  rw [RingEquiv.symm_apply_eq, equivRees_symbol]

variable {R A}

/-- The symbol of degree `p` vanishes exactly on the operators of order at most `p - 1`. -/
theorem symbol_eq_zero_iff {p : ℤ} (P : orderFiltration R A A A p) :
    symbol R A p P = 0 ↔ (P : Module.End R A) ∈ orderFiltration R A A A (p - 1) := by
  rw [← map_eq_zero_iff _ (AssociatedGraded.equivRees R A).injective,
    AssociatedGraded.equivRees_symbol, laurentCoeffSubalgebra.symbol_eq_zero_iff]

/-- The symbol of degree `m + 1` vanishes exactly when the symbol defined by `m + 1`-fold iterated
commutators with elements of `A` does. -/
theorem symbol_eq_zero_iff_commutatorSymbol {m : ℕ} (P : differentialOperators R A A A (m + 1)) :
    symbol R A (m + 1) ⟨P, by simp⟩ = 0 ↔ commutatorSymbol R A A A (m + 1) P = 0 := by
  simp [symbol_eq_zero_iff, commutatorSymbol_eq_zero_iff]

/-- Two symbols of degree `p` agree exactly when the operators agree up to order `p - 1`. -/
theorem symbol_eq_symbol_iff {p : ℤ} (P Q : orderFiltration R A A A p) :
    symbol R A p P = symbol R A p Q ↔
      (P : Module.End R A) - Q ∈ orderFiltration R A A A (p - 1) := by
  rw [← sub_eq_zero, ← map_sub, symbol_eq_zero_iff, Submodule.coe_sub]

/-- **The symbol is multiplicative**: the product of the symbols of `P` and `Q` is the symbol of the
composite `P ∘ Q`. -/
@[simp]
theorem symbol_mul_symbol {p q : ℤ} (P : orderFiltration R A A A p)
    (Q : orderFiltration R A A A q) :
    symbol R A p P * symbol R A q Q =
      symbol R A (p + q) ⟨P * Q, SetLike.mul_mem_graded P.property Q.property⟩ :=
  (AssociatedGraded.equivRees R A).injective <| by simp

/-- The symbol of degree `0` of the identity is the unit. -/
@[simp]
theorem symbol_zero_one : symbol R A 0 ⟨1, SetLike.GradedOne.one_mem⟩ = 1 :=
  (AssociatedGraded.equivRees R A).injective <| by simp

/-- Two symbols agree if their degrees and the operators do. -/
theorem symbol_congr {p q : ℤ} (hpq : p = q) {P : orderFiltration R A A A p}
    {Q : orderFiltration R A A A q} (hPQ : (P : Module.End R A) = Q) :
    symbol R A p P = symbol R A q Q :=
  (AssociatedGraded.equivRees R A).injective <| by
    simpa using laurentCoeffSubalgebra.symbol_congr hpq hPQ

/-- The structure map of the `A`-algebra `gr D_{A/R}` sends `a : A` to the symbol of degree `0` of
the multiplication by `a`. -/
instance : Algebra A (AssociatedGraded R A) :=
  RingHom.toAlgebra
    { toFun a := symbol R A 0 ⟨Algebra.lsmul R R A a, lsmul_mem_orderFiltration_zero R A a⟩
      map_one' := by simp
      map_mul' a b := by simp
      map_zero' := (symbol_eq_zero_iff _).2 (by simp)
      map_add' a b := by simp [← map_add] }

theorem algebraMap_associatedGraded_apply (a : A) :
    algebraMap A (AssociatedGraded R A) a =
      symbol R A 0 ⟨Algebra.lsmul R R A a, lsmul_mem_orderFiltration_zero R A a⟩ :=
  (rfl)

/-- The scalars of `R`, acting through `A`, are those of the quotient of the Rees algebra. -/
@[simp]
theorem AssociatedGraded.equivRees_algebraMap_algebraMap (r : R) :
    equivRees R A (algebraMap A _ (algebraMap R A r)) = algebraMap R _ r := by
  have h : (⟨Algebra.lsmul R R A (algebraMap R A r), lsmul_mem_orderFiltration_zero R A _⟩ :
      orderFiltration R A A A 0) = r • ⟨1, SetLike.GradedOne.one_mem⟩ :=
    Subtype.ext (by simp [Algebra.algebraMap_eq_smul_one])
  rw [algebraMap_associatedGraded_apply, equivRees_symbol, h, map_smul,
    laurentCoeffSubalgebra.symbol_zero_one, ← Algebra.algebraMap_eq_smul_one]

@[simp]
theorem AssociatedGraded.equivRees_symm_algebraMap (r : R) :
    (equivRees R A).symm (algebraMap R _ r) = algebraMap A _ (algebraMap R A r) := by
  rw [RingEquiv.symm_apply_eq, equivRees_algebraMap_algebraMap]

/-- The scalar multiplication of `A` on symbols multiplies the values of the operators. -/
theorem smul_symbol (a : A) {p : ℤ} (P : orderFiltration R A A A p) :
    a • symbol R A p P = symbol R A p ⟨a • P, smul_mem_orderFiltration a P.property⟩ := by
  rw [Algebra.smul_def, algebraMap_associatedGraded_apply, symbol_mul_symbol]
  exact symbol_congr (zero_add p) (LinearMap.ext fun _ ↦ rfl)

/-- The scalars of `R` act on symbols through `A`. -/
theorem symbol_smul (r : R) {p : ℤ} (P : orderFiltration R A A A p) :
    symbol R A p (r • P) = algebraMap R A r • symbol R A p P := by
  rw [smul_symbol]
  exact symbol_congr rfl (by simp)

/-- Induction on the associated graded algebra: its elements are the sums of symbols. -/
@[elab_as_elim]
theorem AssociatedGraded.induction {motive : AssociatedGraded R A → Prop}
    (symbol : ∀ p P, motive (symbol R A p P))
    (add : ∀ u v, motive u → motive v → motive (u + v)) (u : AssociatedGraded R A) :
    motive u := by
  induction h : equivRees R A u using laurentCoeffSubalgebra.AssociatedGraded.induction
    generalizing u with
  | symbol p P =>
    rw [← equivRees_symbol] at h
    exact (equivRees R A).injective h ▸ symbol p P
  | add v w hv hw =>
    obtain rfl := (equivRees R A).eq_symm_apply.2 h
    rw [map_add]
    exact add _ _ (hv _ (by simp)) (hw _ (by simp))

/-! ### The grading -/

variable (R A) in
/-- The homogeneous part of degree `p` of the associated graded algebra: the symbols of
degree `p`. -/
def gradedPiece (p : ℤ) : Submodule A (AssociatedGraded R A) where
  toAddSubmonoid := AddMonoidHom.mrange (symbol R A p)
  smul_mem' := by
    rintro a _ ⟨P, rfl⟩
    exact ⟨_, (smul_symbol a P).symm⟩

/-- The homogeneous elements of degree `p` are the symbols of degree `p`. -/
theorem mem_gradedPiece_iff {p : ℤ} {u : AssociatedGraded R A} :
    u ∈ gradedPiece R A p ↔ ∃ P, symbol R A p P = u :=
  Iff.rfl

/-- A symbol of degree `p` is homogeneous of degree `p`. -/
@[simp]
theorem symbol_mem_gradedPiece (p : ℤ) (P : orderFiltration R A A A p) :
    symbol R A p P ∈ gradedPiece R A p :=
  mem_gradedPiece_iff.2 ⟨P, rfl⟩

/-- The homogeneous parts of negative degree vanish. -/
theorem gradedPiece_eq_bot {p : ℤ} (hp : p < 0) : gradedPiece R A p = ⊥ := by
  refine eq_bot_iff.2 fun u hu ↦ ?_
  obtain ⟨P, rfl⟩ := mem_gradedPiece_iff.1 hu
  exact (symbol_eq_zero_iff P).2 ((orderFiltration_eq_bot hp).trans_le bot_le P.property)

instance : SetLike.GradedMonoid (gradedPiece R A) where
  one_mem := symbol_zero_one (R := R) (A := A) ▸ symbol_mem_gradedPiece 0 _
  mul_mem p q u v hu hv := by
    obtain ⟨P, rfl⟩ := mem_gradedPiece_iff.1 hu
    obtain ⟨Q, rfl⟩ := mem_gradedPiece_iff.1 hv
    rw [symbol_mul_symbol]
    exact symbol_mem_gradedPiece _ _

variable (R A) in
/-- The associated graded algebra is the direct sum of its homogeneous parts. -/
theorem isInternal_gradedPiece : DirectSum.IsInternal (gradedPiece R A) := by
  refine TauCeti.DirectSum.isInternal_comap
    (laurentCoeffSubalgebra.gradedPiece (orderFiltration R A A A)
      (one_mem_orderFiltration_one R A A)) _
    (AssociatedGraded.equivRees R A) (AssociatedGraded.equivRees R A).injective
    (fun p u ↦ ?_) fun _ _ ↦ (AssociatedGraded.equivRees R A).surjective _
  simp only [mem_gradedPiece_iff, laurentCoeffSubalgebra.mem_gradedPiece_iff,
    ← AssociatedGraded.equivRees_symbol, EmbeddingLike.apply_eq_iff_eq]

instance : GradedAlgebra (gradedPiece R A) :=
  (isInternal_gradedPiece R A).gradedAlgebra

/-! ### The map from the symmetric algebra of the derivations -/

/-- A derivation of `A` lies in the step of index `1` of the order filtration. -/
theorem derivation_mem_orderFiltration_one (δ : Derivation R A A) :
    (δ : A →ₗ[R] A) ∈ orderFiltration R A A A 1 := by
  simpa using δ.mem_differentialOperators_one

variable (R A) in
/-- **The canonical map `Sym_A(Der_R(A)) → gr D_{A/R}`** of commutative `A`-algebras, which sends a
derivation to its symbol of degree `1`. -/
def symmetricAlgebraMap :
    SymmetricAlgebra A (Derivation R A A) →ₐ[A] AssociatedGraded R A :=
  SymmetricAlgebra.lift
    { toFun δ := symbol R A 1 ⟨δ, derivation_mem_orderFiltration_one δ⟩
      map_add' δ ε := by simp [← map_add]
      map_smul' a δ := by simp [smul_symbol] }

@[simp]
theorem symmetricAlgebraMap_ι (δ : Derivation R A A) :
    symmetricAlgebraMap R A (SymmetricAlgebra.ι A _ δ) =
      symbol R A 1 ⟨δ, derivation_mem_orderFiltration_one δ⟩ :=
  SymmetricAlgebra.lift_ι_apply _ δ

/-- A composite of `n` derivations of `A` is a differential operator of order at most `n`. -/
theorem prod_map_derivation_mem_orderFiltration (l : List (Derivation R A A)) :
    (l.map fun δ : Derivation R A A ↦ (δ.toLinearMap : Module.End R A)).prod ∈
      orderFiltration R A A A l.length := by
  induction l with
  | nil => exact SetLike.GradedOne.one_mem
  | cons δ l ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons, Nat.cast_succ, add_comm]
    exact SetLike.mul_mem_graded (derivation_mem_orderFiltration_one δ) ih

/-- The canonical map sends the product of `n` derivations to the symbol of degree `n` of their
composite. -/
theorem symmetricAlgebraMap_prod_map_ι (l : List (Derivation R A A)) :
    symmetricAlgebraMap R A (l.map (SymmetricAlgebra.ι A _)).prod =
      symbol R A l.length ⟨(l.map fun δ : Derivation R A A ↦ (δ.toLinearMap : Module.End R A)).prod,
        prod_map_derivation_mem_orderFiltration l⟩ := by
  induction l with
  | nil => exact (map_one _).trans symbol_zero_one.symm
  | cons δ l ih =>
    rw [List.map_cons, List.prod_cons, map_mul, ih, symmetricAlgebraMap_ι, symbol_mul_symbol]
    exact symbol_congr (by simp [add_comm]) rfl

/-- The canonical map sends forms of degree `n` to homogeneous elements of degree `n`. -/
theorem symmetricAlgebraMap_mem_gradedPiece {n : ℕ}
    {s : SymmetricAlgebra A (Derivation R A A)}
    (hs : s ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule A (Derivation R A A) n) :
    symmetricAlgebraMap R A s ∈ gradedPiece R A n := by
  rw [TauCeti.SymmetricAlgebra.homogeneousSubmodule_eq_span] at hs
  refine (Submodule.span_le (p := (gradedPiece R A n).comap
    (symmetricAlgebraMap R A).toLinearMap)).2 ?_ hs
  rintro _ ⟨l, rfl, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, AlgHom.toLinearMap_apply,
    symmetricAlgebraMap_prod_map_ι]
  exact symbol_mem_gradedPiece _ _

end orderFiltration

end TauCeti
