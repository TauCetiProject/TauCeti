/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LambdaRing.Arithmetic.EtalePair.BaseChange
public import TauCeti.RingTheory.LambdaRing.Arithmetic.EtalePair.Completion

/-!
# The Frobenius between the Adams twists of an étale algebra

Let `(A, R)` be a pair of a perfectly covered `Λ`-ring and an étale algebra
(`TauCeti.EtaleLambdaPair`), with Adams twists `R^(n) = A ⊗_{A,ψ_n} R`, regarded as `A`-algebras
through the left factor. Let `p` be a prime and `n = p m`. The twist `R^(m)` is étale over `A`, so
its `p`-adic completion has a Frobenius `φ_p`, which is semilinear over the Adams operation `ψ_p` of
`A`. As `ψ_n = ψ_p ∘ ψ_m`, there is an `A`-linear form of it on the twist of order `n`,

`R^(n) → (R^(m))^_p`, `a ⊗ r ↦ a * φ_p (1 ⊗ r)`,

the *twist Frobenius* `TauCeti.EtaleLambdaPair.twistFrobenius`. Equivalently one applies the
Frobenius of `R^_p` to `r` and extends coefficients to the twist
(`TauCeti.EtaleLambdaPair.twistFrobenius_tmul_eq_mapₐ`). It is natural in the pair. It compares the
coefficients of the relative Habiro ring at the roots of unity of orders `n` and `m`.

## Main definitions

* `TauCeti.EtaleLambdaPair.Twist`, `TauCeti.EtaleLambdaPair.TwistCompletion`: the ring `R^(n)` and
  its `p`-adic completion.
* `TauCeti.EtaleLambdaPair.twistMap`, `TauCeti.EtaleLambdaPair.twistCompletionMap`: the ring
  homomorphisms `R^(n) → R'^(n)` and `(R^(m))^_p → (R'^(m))^_p` of a morphism of pairs.
* `TauCeti.EtaleLambdaPair.twistFrobenius`: the homomorphism of `A`-algebras `R^(n) → (R^(m))^_p`.

## Main results

* `TauCeti.EtaleLambdaPair.twistFrobenius_twistMap`: naturality in the pair.

## References

* F. Wagner, *q-Hodge complexes over the Habiro ring*, arXiv:2510.04782v2, §2.7, pp. 15–16, and
  §2.11, p. 17.
-/

public section

noncomputable section

open CategoryTheory Ideal

universe u

namespace TauCeti.EtaleLambdaPair

open DeltaRing

variable {P Q Q' : EtaleLambdaPair.{u, u}}

/-- The ring `R^(n) = A ⊗_{A,ψ_n} R`, the étale algebra of the Adams twist
`(TauCeti.EtaleLambdaPair.adamsTwist n).obj P`. -/
abbrev Twist (P : EtaleLambdaPair.{u, u}) (n : ℕ+) : Type u :=
  TensorAlong ((P.base.adams n).hom : P.base →+* P.base) P.alg

/-- The `p`-adic completion `(R^(m))^_p` of the Adams twist of order `m`. -/
abbrev TwistCompletion (P : EtaleLambdaPair.{u, u}) (p : ℕ) (m : ℕ+) : Type u :=
  AdicCompletion (span {(p : P.Twist m)}) (P.Twist m)

/-- The ring homomorphism `R^(n) → R'^(n)` induced by a morphism of pairs `(A, R) ⟶ (A', R')`: the
map of étale algebras of `(TauCeti.EtaleLambdaPair.adamsTwist n).map φ`. -/
def twistMap (φ : P ⟶ Q) (n : ℕ+) : P.Twist n →+* Q.Twist n :=
  ((adamsTwist n).map φ).alg

@[simp]
theorem twistMap_tmul (φ : P ⟶ Q) (n : ℕ+) (a : P.base) (r : P.alg) :
    twistMap φ n (TensorAlong.tmul a r) = TensorAlong.tmul (φ.base.hom a) (φ.alg r) :=
  adamsTwist_map_alg_tmul n φ a r

/-- The map of twists restricts to the map of the bases. -/
theorem twistMap_algebraMap (φ : P ⟶ Q) (n : ℕ+) (a : P.base) :
    twistMap φ n (algebraMap P.base _ a) = algebraMap Q.base _ (φ.base.hom a) := by
  simp

@[simp]
theorem twistMap_id (P : EtaleLambdaPair.{u, u}) (n : ℕ+) :
    twistMap (𝟙 P) n = RingHom.id (P.Twist n) :=
  congr(($((adamsTwist n).map_id P)).alg)

theorem twistMap_comp (φ : P ⟶ Q) (ψ : Q ⟶ Q') (n : ℕ+) :
    twistMap (φ ≫ ψ) n = (twistMap ψ n).comp (twistMap φ n) :=
  congr(($((adamsTwist n).map_comp φ ψ)).alg)

/-- The ring homomorphism `(R^(m))^_p → (R'^(m))^_p` induced by a morphism of pairs: the completion
of `TauCeti.EtaleLambdaPair.twistMap φ m`. -/
def twistCompletionMap (φ : P ⟶ Q) (p : ℕ) (m : ℕ+) :
    P.TwistCompletion p m →+* Q.TwistCompletion p m :=
  AdicCompletion.mapₐ (twistMap φ m).toIntAlgHom (span_natCast_le_comap (n := p))

@[simp]
theorem twistCompletionMap_algebraMap (φ : P ⟶ Q) (p : ℕ) (m : ℕ+) (x : P.Twist m) :
    twistCompletionMap φ p m (algebraMap _ _ x) = algebraMap _ _ (twistMap φ m x) :=
  AdicCompletion.mapₐ_of _ _ x

@[simp]
theorem twistCompletionMap_id (P : EtaleLambdaPair.{u, u}) (p : ℕ) (m : ℕ+) :
    twistCompletionMap (𝟙 P) p m = RingHom.id (P.TwistCompletion p m) := by
  have h : (twistMap (𝟙 P) m).toIntAlgHom = AlgHom.id ℤ (P.Twist m) :=
    AlgHom.ext fun x ↦ by simp
  ext x
  simp only [twistCompletionMap, h, AdicCompletion.mapₐ_id]
  simp

theorem twistCompletionMap_comp (φ : P ⟶ Q) (ψ : Q ⟶ Q') (p : ℕ) (m : ℕ+) :
    twistCompletionMap (φ ≫ ψ) p m =
      (twistCompletionMap ψ p m).comp (twistCompletionMap φ p m) :=
  RingHom.ext fun x ↦ by
    have h := AdicCompletion.mapₐ_mapₐ (twistMap ψ m).toIntAlgHom
      (span_natCast_le_comap (n := p)) (twistMap φ m).toIntAlgHom
      (span_natCast_le_comap (n := p)) x
    refine Eq.trans ?_ h.symm
    exact AdicCompletion.mapₐ_congr (fun y ↦ by simp [twistMap_comp]) x

section Frobenius

variable (p : ℕ) [Fact p.Prime] {m n : ℕ+}

variable (P) in
/-- The **twist Frobenius** `R^(n) → (R^(m))^_p` for `n = p * m`: the homomorphism of `A`-algebras
`a ⊗ r ↦ a * φ_p (1 ⊗ r)`, where `φ_p` is the completed étale Frobenius of the twist `R^(m)`. -/
def twistFrobenius (h : (n : ℕ) = p * m) :
    P.Twist n →ₐ[P.base] P.TwistCompletion p m where
  __ := TensorAlong.liftRingHom (algebraMap P.base _)
    (((P.isFrobeniusLift_adams_base p).completedEtaleFrobenius (P.Twist m)).comp
      ((algebraMap (P.Twist m) _).comp (TensorAlong.includeRightRingHom _ _))) fun a ↦ by
        -- Both sides are the image of `ψ_n a = ψ_p (ψ_m a)`.
        obtain rfl : n = ⟨p, (Fact.out : p.Prime).pos⟩ * m := PNat.eq h
        rw [RingHom.comp_apply, RingHom.comp_apply, TensorAlong.includeRightRingHom_algebraMap,
          ← IsScalarTower.algebraMap_apply, IsFrobeniusLift.completedEtaleFrobenius_algebraMap]
        simp only [ArithmeticLambdaRingCat.hom_adams, RingHom.coe_coe,
          ArithmeticLambdaStructure.coe_adamsHom]
        exact congrArg _ (P.base.lambda.adams_adams _ m a)
  commutes' a := RingHom.congr_fun (TensorAlong.liftRingHom_comp_algebraMap _ _ _) a

variable (h : (n : ℕ) = p * m)

@[simp]
theorem twistFrobenius_tmul (a : P.base) (r : P.alg) :
    twistFrobenius P p h (TensorAlong.tmul a r) =
      algebraMap P.base _ a * (P.isFrobeniusLift_adams_base p).completedEtaleFrobenius (P.Twist m)
        (algebraMap (P.Twist m) _ (TensorAlong.tmul 1 r)) :=
  (TensorAlong.liftRingHom_tmul _ _ _ a r).trans (by simp)

/-- On `r ∈ R` the twist Frobenius is the Frobenius of the `p`-adic completion of `R`, followed by
the completion of the map `r ↦ 1 ⊗ r` from `R` to the twist `R^(m)`. -/
theorem twistFrobenius_tmul_eq_mapₐ (a : P.base) (r : P.alg) :
    twistFrobenius P p h (TensorAlong.tmul a r) = algebraMap P.base _ a *
      AdicCompletion.mapₐ
        (P.toBaseChange P.isPerfectlyCovered (P.base.adams m)).alg.toIntAlgHom
        (span_natCast_le_comap (n := p))
        ((P.isFrobeniusLift_adams_base p).completedEtaleFrobenius P.alg
          (algebraMap P.alg _ r)) := by
  rw [twistFrobenius_tmul, mapₐ_completedEtaleFrobenius]
  exact congrArg _ <| congrArg _
    ((AdicCompletion.mapₐ_of _ _ r).trans (congrArg _ (toBaseChange_alg_apply ..))).symm

/-- **Naturality of the twist Frobenius.** For a morphism of pairs `(A, R) ⟶ (A', R')` the twist
Frobenius maps commute with the induced maps of twists and of their completions. -/
theorem twistFrobenius_twistMap (φ : P ⟶ Q) (x : P.Twist n) :
    twistFrobenius Q p h (twistMap φ n x) =
      twistCompletionMap φ p m (twistFrobenius P p h x) := by
  induction x using TensorAlong.inductionOn with
  | tmul a r =>
    -- By definition, `twistMap φ m` is the map of algebras of the twist of `φ`, and
    -- `twistCompletionMap φ p m` is its completion.
    let φ' : P.baseChange P.isPerfectlyCovered (P.base.adams m) ⟶
      Q.baseChange Q.isPerfectlyCovered (Q.base.adams m) := (adamsTwist m).map φ
    have key := mapₐ_completedEtaleFrobenius p φ'
      (algebraMap (P.Twist m) _ (TensorAlong.tmul 1 r))
    rw [twistMap_tmul, twistFrobenius_tmul, twistFrobenius_tmul, map_mul,
      IsScalarTower.algebraMap_apply P.base (P.Twist m), twistCompletionMap_algebraMap,
      twistMap_algebraMap, ← IsScalarTower.algebraMap_apply]
    refine congrArg _ (Eq.trans (congrArg _ ?_) key.symm)
    exact ((twistCompletionMap_algebraMap φ p m _).trans (by rw [twistMap_tmul, map_one])).symm
  | add x y hx hy => simp only [map_add, hx, hy]

end Frobenius

end TauCeti.EtaleLambdaPair
