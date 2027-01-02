/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LambdaRing.Arithmetic.EtalePair.BaseChange
public import TauCeti.RingTheory.LambdaRing.Arithmetic.EtalePair.Completion
import TauCeti.RingTheory.AdicCompletion.Regular.Basic
import TauCeti.RingTheory.Etale.FrobeniusLift.Linearization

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
(`TauCeti.EtaleLambdaPair.twistFrobenius_one_tmul`). It is natural in the pair. It compares the
coefficients of the relative Habiro ring at the roots of unity of orders `n` and `m`.

The twist Frobenius extends to an isomorphism of the `p`-adic completions of `R^(n)` and `R^(m)`,
because `R` is étale over `A`. More generally, for `n = p ^ v m` the iterates `φ_p ^ v` give an
isomorphism `(R^(n))^_p ≃ (R^(m))^_p` (`TauCeti.EtaleLambdaPair.twistFrobeniusEquiv`). So after
completion all twists along a chain `m, p m, p ^ 2 m, …` can be identified with the first one.

## Main definitions

* `TauCeti.EtaleLambdaPair.TwistCompletion`: the `p`-adic completion of the ring `R^(m)`.
* `TauCeti.EtaleLambdaPair.twistCompletionMap`: the ring homomorphism `(R^(m))^_p → (R'^(m))^_p` of
  a morphism of pairs.
* `TauCeti.EtaleLambdaPair.twistFrobenius`: the homomorphism of `A`-algebras `R^(n) → (R^(m))^_p`.
* `TauCeti.EtaleLambdaPair.twistCompletionInclude`: the completion `R^_p → (R^(m))^_p` of the map
  `r ↦ 1 ⊗ r`.
* `TauCeti.EtaleLambdaPair.twistFrobeniusEquiv`: the isomorphism of `A`-algebras
  `(R^(n))^_p ≃ (R^(m))^_p` for `n = p ^ v * m`.

## Main results

* `TauCeti.EtaleLambdaPair.twistFrobenius_twistMap`: naturality in the pair.
* `TauCeti.EtaleLambdaPair.twistCompletionMap_completedEtaleFrobenius`: the completed maps of twists
  commute with the Frobenius maps.
* `TauCeti.EtaleLambdaPair.twistFrobeniusEquiv_algebraMap_eq_twistFrobenius`,
  `TauCeti.EtaleLambdaPair.twistFrobeniusEquiv_twistCompletionInclude`,
  `TauCeti.EtaleLambdaPair.twistFrobeniusEquiv_zero`,
  `TauCeti.EtaleLambdaPair.twistFrobeniusEquiv_twistFrobeniusEquiv`,
  `TauCeti.EtaleLambdaPair.twistFrobeniusEquiv_twistCompletionMap`: the isomorphism extends the
  twist Frobenius, is the `v`-th iterate of the Frobenius on `R^_p`, is the identity for `v = 0`, is
  compatible with composition, and is natural in the pair.
* `TauCeti.EtaleLambdaPair.twistCompletionInclude_injective`: the completed inclusion
  `R^_p → (R^(m))^_p` is injective.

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

/-- The `p`-adic completion `(R^(m))^_p` of the Adams twist of order `m`. -/
abbrev TwistCompletion (P : EtaleLambdaPair.{u, u}) (p : ℕ) (m : ℕ+) : Type u :=
  AdicCompletion (span {(p : P.Twist m)}) (P.Twist m)

/-- The completed twists `(R^(m))^_p` are torsion-free. -/
instance isTorsionFree_int_twistCompletion (P : EtaleLambdaPair.{u, u}) (p : ℕ) (m : ℕ+) :
    Module.IsTorsionFree ℤ (P.TwistCompletion p m) :=
  AdicCompletion.isTorsionFree_int_span_natCast (M := P.Twist m) p (R := P.Twist m)

/-- The ring homomorphism `(R^(m))^_p → (R'^(m))^_p` induced by a morphism of pairs: the completion
of `TauCeti.EtaleLambdaPair.twistMap φ m`. -/
def twistCompletionMap (φ : P ⟶ Q) (p : ℕ) (m : ℕ+) :
    P.TwistCompletion p m →+* Q.TwistCompletion p m :=
  ((completion p).map ((adamsTwist m).map φ)).hom

theorem twistCompletionMap_eq_completion_map (φ : P ⟶ Q) (p : ℕ) (m : ℕ+) :
    twistCompletionMap φ p m = ((completion p).map ((adamsTwist m).map φ)).hom :=
  (rfl)

@[simp]
theorem twistCompletionMap_algebraMap (φ : P ⟶ Q) (p : ℕ) (m : ℕ+) (x : P.Twist m) :
    twistCompletionMap φ p m (algebraMap _ _ x) = algebraMap _ _ (twistMap φ m x) :=
  -- By definition, `twistCompletionMap φ p m` is the completion of the twist of `φ`.
  (completion_map_algebraMap p ((adamsTwist m).map φ) x).trans
    (congrArg _ congr($(twistMap_eq_adamsTwist_map_alg φ m) x).symm)

/-- The completed map of twists restricts to the map of the bases. -/
@[simp]
theorem twistCompletionMap_algebraMap_base (φ : P ⟶ Q) (p : ℕ) (m : ℕ+) (a : P.base) :
    twistCompletionMap φ p m (algebraMap P.base _ a) = algebraMap Q.base _ (φ.base.hom a) := by
  rw [IsScalarTower.algebraMap_apply P.base (P.Twist m), twistCompletionMap_algebraMap,
    twistMap_algebraMap, ← IsScalarTower.algebraMap_apply]

@[simp]
theorem twistCompletionMap_id (P : EtaleLambdaPair.{u, u}) (p : ℕ) (m : ℕ+) :
    twistCompletionMap (𝟙 P) p m = RingHom.id (P.TwistCompletion p m) :=
  -- By definition, `twistCompletionMap φ p m` is given by `(adamsTwist m ⋙ completion p).map φ`.
  (congrArg CommRingCat.Hom.hom ((adamsTwist m ⋙ completion p).map_id P)).trans CommRingCat.hom_id

theorem twistCompletionMap_comp (φ : P ⟶ Q) (ψ : Q ⟶ Q') (p : ℕ) (m : ℕ+) :
    twistCompletionMap (φ ≫ ψ) p m =
      (twistCompletionMap ψ p m).comp (twistCompletionMap φ p m) :=
  -- By definition, `twistCompletionMap φ p m` is given by `(adamsTwist m ⋙ completion p).map φ`.
  (congrArg CommRingCat.Hom.hom ((adamsTwist m ⋙ completion p).map_comp φ ψ)).trans
    (CommRingCat.hom_comp _ _)

/-- The completed map of twists commutes with the completed étale Frobenius maps of the twists. -/
theorem twistCompletionMap_completedEtaleFrobenius (φ : P ⟶ Q) (p : ℕ) [Fact p.Prime] (m : ℕ+)
    (x : P.TwistCompletion p m) :
    twistCompletionMap φ p m
        ((P.isFrobeniusLift_adams_base p).completedEtaleFrobenius (P.Twist m) x) =
      (Q.isFrobeniusLift_adams_base p).completedEtaleFrobenius (Q.Twist m)
        (twistCompletionMap φ p m x) :=
  -- By definition, `twistCompletionMap φ p m` is the completion of the twist of `φ`.
  completion_map_completedEtaleFrobenius p ((adamsTwist m).map φ) x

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
theorem twistFrobenius_one_tmul (r : P.alg) :
    twistFrobenius P p h (TensorAlong.tmul 1 r) =
      ((completion p).map (P.toBaseChange P.isPerfectlyCovered (P.base.adams m))).hom
        ((P.isFrobeniusLift_adams_base p).completedEtaleFrobenius P.alg
          (algebraMap P.alg _ r)) := by
  rw [twistFrobenius_tmul, completion_map_completedEtaleFrobenius, completion_map_algebraMap,
    toBaseChange_alg_apply, map_one, one_mul]

/-- **Naturality of the twist Frobenius.** For a morphism of pairs `(A, R) ⟶ (A', R')` the twist
Frobenius maps commute with the induced maps of twists and of their completions. -/
theorem twistFrobenius_twistMap (φ : P ⟶ Q) (x : P.Twist n) :
    twistFrobenius Q p h (twistMap φ n x) =
      twistCompletionMap φ p m (twistFrobenius P p h x) := by
  induction x using TensorAlong.inductionOn with
  | tmul a r =>
    simp [twistCompletionMap_completedEtaleFrobenius]
  | add x y hx hy => simp only [map_add, hx, hy]

end Frobenius

section Equiv

variable (P) (p : ℕ)

/-- The completed twist `(R^(m))^_p` as the completed twist of `R^_p` along `ψ_m`. -/
private def completionTwistEquiv (m : ℕ+) : P.TwistCompletion p m ≃ₐ[P.base]
    AlgebraTwist.Completion (AdicCompletion (span {(p : P.alg)}) P.alg)
      ((P.base.adams m).hom : P.base →+* P.base) p :=
  (AdicCompletion.congrₐ (TensorAlong.algebraTwistEquiv _ P.alg).symm
    (by simp [Ideal.map_span])).trans (AlgebraTwist.completionEquiv P.alg _ p)

private theorem completionTwistEquiv_one_tmul (m : ℕ+) (r : P.alg) :
    completionTwistEquiv P p m (algebraMap (P.Twist m) _ (TensorAlong.tmul 1 r)) =
      AlgebraTwist.completionMk _ _ p (algebraMap P.alg _ r) := by
  rw [← AlgebraTwist.completionEquiv_completionMk, ← AlgebraTwist.algebraMap_mk_eq_completionMk]
  simp [completionTwistEquiv, AdicCompletion.algebraMap_apply]

/-- The homomorphism `R^_p → (R^(m))^_p`, the completion of the map `r ↦ 1 ⊗ r`. -/
def twistCompletionInclude (m : ℕ+) :
    AdicCompletion (span {(p : P.alg)}) P.alg →+* P.TwistCompletion p m :=
  ((completion p).map (P.toBaseChange P.isPerfectlyCovered (P.base.adams m))).hom

theorem twistCompletionInclude_eq_completion_map (m : ℕ+) :
    twistCompletionInclude P p m =
      ((completion p).map (P.toBaseChange P.isPerfectlyCovered (P.base.adams m))).hom :=
  (rfl)

/-- On `R` the completed inclusion is `r ↦ 1 ⊗ r`. -/
@[simp]
theorem twistCompletionInclude_algebraMap (m : ℕ+) (r : P.alg) :
    twistCompletionInclude P p m (algebraMap P.alg _ r) =
      algebraMap (P.Twist m) _ (TensorAlong.tmul 1 r) := by
  rw [twistCompletionInclude_eq_completion_map]
  -- By definition, `R^(m)` is the algebra of the base change of the pair along `ψ_m`.
  exact (completion_map_algebraMap p _ r).trans (congrArg _ (toBaseChange_alg_apply ..))

/-- The completed inclusion `R^_p → (R^(m))^_p` is injective, as `r ↦ 1 ⊗ r` is a base change of
the faithfully flat Adams operation `ψ_m`, hence injective modulo every power of `p`. -/
theorem twistCompletionInclude_injective (m : ℕ+) :
    Function.Injective (twistCompletionInclude P p m) := by
  have hψ : ((P.base.adams m).hom : P.base →+* P.base).FaithfullyFlat := by
    rw [ArithmeticLambdaRingCat.hom_adams, ArithmeticLambdaStructure.toRingHom_adamsHom]
    exact P.isPerfectlyCovered.faithfullyFlat m
  have hι : (P.toBaseChange P.isPerfectlyCovered (P.base.adams m)).alg.FaithfullyFlat := by
    have h : (P.toBaseChange P.isPerfectlyCovered (P.base.adams m)).alg =
        TensorAlong.includeRightRingHom _ _ := RingHom.ext fun r ↦ by
      rw [toBaseChange_alg_apply, TensorAlong.includeRightRingHom_apply]
    exact h ▸ TensorAlong.faithfullyFlat_includeRightRingHom P.alg hψ
  rw [twistCompletionInclude_eq_completion_map, completion_map_hom]
  refine AdicCompletion.mapₐ_injective _ _ fun k ↦ quotientMap_injective' ?_
  algebraize [(P.toBaseChange P.isPerfectlyCovered (P.base.adams m)).alg]
  have h := comap_map_eq_self_of_faithfullyFlat
    (B := (P.baseChange P.isPerfectlyCovered (P.base.adams m)).alg) (span {(p : P.alg)} ^ k)
  rw [RingHom.algebraMap_toAlgebra, Ideal.map_pow, map_span_natCast] at h
  exact h.le

private theorem completionTwistEquiv_twistCompletionInclude (m : ℕ+)
    (x : AdicCompletion (span {(p : P.alg)}) P.alg) :
    completionTwistEquiv P p m (twistCompletionInclude P p m x) =
      AlgebraTwist.completionMk _ _ p x := by
  let T := AlgebraTwist.Completion (AdicCompletion (span {(p : P.alg)}) P.alg)
      ((P.base.adams m).hom : P.base →+* P.base) p
  have key : (completionTwistEquiv P p m : _ →+* T).comp (twistCompletionInclude P p m) =
      AlgebraTwist.completionMk _ _ p :=
    AdicCompletion.ringHom_ext (J := span {(p : T)}) (Submodule.fg_span_singleton _)
      (by rw [map_span_natCast]; exact span_natCast_le_comap)
      (by rw [map_span_natCast]; exact span_natCast_le_comap)
      (RingHom.ext fun r ↦ by
        rw [RingHom.comp_apply, RingHom.comp_apply, twistCompletionInclude_algebraMap]
        exact completionTwistEquiv_one_tmul P p m r)
  exact RingHom.congr_fun key x

variable {P} [Fact p.Prime] {l m n : ℕ+} {v w : ℕ}

omit [Fact p.Prime] in
private theorem adams_mul_pow (m q : ℕ+) (v : ℕ) :
    ((P.base.adams (m * q ^ v)).hom : P.base →+* P.base) =
      ((P.base.adams m).hom : P.base →+* P.base).comp (P.base.lambda.adams q ^ v) := by
  rw [ArithmeticLambdaRingCat.hom_adams, ArithmeticLambdaRingCat.hom_adams,
    ArithmeticLambdaStructure.toRingHom_adamsHom, ArithmeticLambdaStructure.toRingHom_adamsHom]
  simp only [← ArithmeticLambdaStructure.adamsMonoidHom_apply, map_mul, map_pow, RingHom.mul_def]

private theorem adams_eq_comp_pow (h : (n : ℕ) = p ^ v * m) :
    ((P.base.adams n).hom : P.base →+* P.base) = ((P.base.adams m).hom : P.base →+* P.base).comp
      (P.base.lambda.adams ⟨p, (Fact.out : p.Prime).pos⟩ ^ v) := by
  obtain ⟨q, rfl⟩ : ∃ q : ℕ+, (q : ℕ) = p := ⟨⟨p, (Fact.out : p.Prime).pos⟩, rfl⟩
  obtain rfl : n = m * q ^ v := PNat.eq (by rw [h, PNat.mul_coe, PNat.pow_coe, mul_comm])
  exact adams_mul_pow m q v

variable (P) in
/-- **The iterated twist Frobenius is an isomorphism of the completions.** For `n = p ^ v * m`, this
is the isomorphism of `A`-algebras `(R^(n))^_p ≃ (R^(m))^_p`, `a ⊗ r ↦ a * φ_p ^ v (1 ⊗ r)`. For
`v = 1` it extends the twist Frobenius (`twistFrobeniusEquiv_algebraMap_eq_twistFrobenius`). -/
def twistFrobeniusEquiv (h : (n : ℕ) = p ^ v * m) :
    P.TwistCompletion p n ≃ₐ[P.base] P.TwistCompletion p m :=
  ((completionTwistEquiv P p n).trans
    ((P.isFrobeniusLift_adams_base p).completedEtaleFrobeniusTwistEquiv P.alg v
      (adams_eq_comp_pow p h))).trans (completionTwistEquiv P p m).symm

private theorem completionTwistEquiv_twistFrobeniusEquiv (h : (n : ℕ) = p ^ v * m)
    (x : P.TwistCompletion p n) :
    completionTwistEquiv P p m (twistFrobeniusEquiv P p h x) =
      (P.isFrobeniusLift_adams_base p).completedEtaleFrobeniusTwist P.alg v
        (adams_eq_comp_pow p h) (completionTwistEquiv P p n x) := by
  simp [twistFrobeniusEquiv]

/-- On the completed inclusion of `R^_p` the iterated twist Frobenius is the `v`-th iterate of the
Frobenius of `R^_p`. -/
@[simp]
theorem twistFrobeniusEquiv_twistCompletionInclude (h : (n : ℕ) = p ^ v * m)
    (x : AdicCompletion (span {(p : P.alg)}) P.alg) :
    twistFrobeniusEquiv P p h (twistCompletionInclude P p n x) =
      twistCompletionInclude P p m
        (((P.isFrobeniusLift_adams_base p).completedEtaleFrobenius P.alg)^[v] x) := by
  apply (completionTwistEquiv P p m).injective
  rw [completionTwistEquiv_twistFrobeniusEquiv, completionTwistEquiv_twistCompletionInclude,
    completionTwistEquiv_twistCompletionInclude,
    IsFrobeniusLift.completedEtaleFrobeniusTwist_completionMk]

/-- The inverse of the iterated twist Frobenius undoes the `v`-th iterate of the Frobenius of `R^_p`
on the completed inclusion. -/
@[simp]
theorem twistFrobeniusEquiv_symm_twistCompletionInclude (h : (n : ℕ) = p ^ v * m)
    (x : AdicCompletion (span {(p : P.alg)}) P.alg) :
    (twistFrobeniusEquiv P p h).symm (twistCompletionInclude P p m
        (((P.isFrobeniusLift_adams_base p).completedEtaleFrobenius P.alg)^[v] x)) =
      twistCompletionInclude P p n x := by
  rw [AlgEquiv.symm_apply_eq, twistFrobeniusEquiv_twistCompletionInclude]

/-- On `a ⊗ r` the iterated twist Frobenius is `a` times the image of `r` under the `v`-th iterate
of the Frobenius of `R^_p`, followed by the completed inclusion `R^_p → (R^(m))^_p`. -/
@[simp]
theorem twistFrobeniusEquiv_tmul (h : (n : ℕ) = p ^ v * m) (a : P.base) (r : P.alg) :
    twistFrobeniusEquiv P p h (algebraMap (P.Twist n) _ (TensorAlong.tmul a r)) =
      algebraMap P.base _ a * twistCompletionInclude P p m
        (((P.isFrobeniusLift_adams_base p).completedEtaleFrobenius P.alg)^[v]
          (algebraMap P.alg _ r)) := by
  have ha : (TensorAlong.tmul a r : P.Twist n) = algebraMap P.base _ a * TensorAlong.tmul 1 r := by
    simp
  rw [ha, map_mul, map_mul, ← IsScalarTower.algebraMap_apply, AlgEquiv.commutes,
    ← twistCompletionInclude_algebraMap, twistFrobeniusEquiv_twistCompletionInclude]

/-- For `n = p * m` the isomorphism of completions extends the twist Frobenius. -/
theorem twistFrobeniusEquiv_algebraMap_eq_twistFrobenius (h : (n : ℕ) = p * m)
    (h' : (n : ℕ) = p ^ 1 * m) (x : P.Twist n) :
    twistFrobeniusEquiv P p h' (algebraMap (P.Twist n) _ x) = twistFrobenius P p h x := by
  induction x using TensorAlong.inductionOn with
  | tmul a r =>
    have ha : (TensorAlong.tmul a r : P.Twist n) =
        algebraMap P.base _ a * TensorAlong.tmul 1 r := by simp
    rw [twistFrobeniusEquiv_tmul, ha, map_mul, AlgHom.commutes, twistFrobenius_one_tmul,
      Function.iterate_one]
    exact congrArg _ (RingHom.congr_fun (twistCompletionInclude_eq_completion_map P p m) _)
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The iterated twist Frobenius maps compose, adding the exponents. -/
theorem twistFrobeniusEquiv_twistFrobeniusEquiv (h : (m : ℕ) = p ^ v * l)
    (h' : (n : ℕ) = p ^ w * m) (h'' : (n : ℕ) = p ^ (v + w) * l) (x : P.TwistCompletion p n) :
    twistFrobeniusEquiv P p h (twistFrobeniusEquiv P p h' x) = twistFrobeniusEquiv P p h'' x := by
  apply (completionTwistEquiv P p l).injective
  simp only [completionTwistEquiv_twistFrobeniusEquiv]
  exact DFunLike.congr_fun ((P.isFrobeniusLift_adams_base p).completedEtaleFrobeniusTwist_comp
    (R := P.alg) v w (adams_eq_comp_pow p h) (adams_eq_comp_pow p h'))
    (completionTwistEquiv P p n x)

/-- For `n = m` the isomorphism is the identity. -/
@[simp]
theorem twistFrobeniusEquiv_zero (h : (m : ℕ) = p ^ 0 * m) :
    twistFrobeniusEquiv P p h = AlgEquiv.refl :=
  AlgEquiv.ext fun x ↦ (twistFrobeniusEquiv P p h).injective <| by
    rw [twistFrobeniusEquiv_twistFrobeniusEquiv p h h h, AlgEquiv.coe_refl, id_eq]

omit [Fact p.Prime] in
/-- The completed inclusion is natural in the pair. -/
@[simp]
theorem twistCompletionMap_twistCompletionInclude {Q : EtaleLambdaPair.{u, u}} (φ : P ⟶ Q)
    (x : AdicCompletion (span {(p : P.alg)}) P.alg) :
    twistCompletionMap φ p m (twistCompletionInclude P p m x) =
      twistCompletionInclude Q p m (((completion p).map φ).hom x) := by
  have h := congr((completion p).map $(toBaseChange_adamsTwist_map m φ))
  rw [Functor.map_comp, Functor.map_comp] at h
  rw [twistCompletionMap_eq_completion_map, twistCompletionInclude_eq_completion_map,
    twistCompletionInclude_eq_completion_map]
  -- By definition, a composite in `CommRingCat` is the composite of the ring homomorphisms.
  exact congr(($h).hom x)

/-- **Naturality of the iterated twist Frobenius** in the pair. -/
theorem twistFrobeniusEquiv_twistCompletionMap {Q : EtaleLambdaPair.{u, u}} (φ : P ⟶ Q)
    (h : (n : ℕ) = p ^ v * m) (x : P.TwistCompletion p n) :
    twistFrobeniusEquiv Q p h (twistCompletionMap φ p n x) =
      twistCompletionMap φ p m (twistFrobeniusEquiv P p h x) := by
  have key : (twistFrobeniusEquiv Q p h : _ →+* _).comp (twistCompletionMap φ p n) =
      (twistCompletionMap φ p m).comp (twistFrobeniusEquiv P p h : _ →+* _) := by
    refine AdicCompletion.ringHom_ext (J := span {(p : Q.TwistCompletion p m)})
      (Submodule.fg_span_singleton _)
      (by rw [map_span_natCast]; exact span_natCast_le_comap)
      (by rw [map_span_natCast]; exact span_natCast_le_comap)
      (TensorAlong.ringHom_ext (RingHom.ext fun a ↦ ?_) (RingHom.ext fun r ↦ ?_))
    · simp only [RingHom.comp_apply, RingHom.coe_coe, ← IsScalarTower.algebraMap_apply,
        twistCompletionMap_algebraMap_base, AlgEquiv.commutes]
    · have hs : Function.Semiconj ((completion p).map φ).hom
          ((P.isFrobeniusLift_adams_base p).completedEtaleFrobenius P.alg)
          ((Q.isFrobeniusLift_adams_base p).completedEtaleFrobenius Q.alg) :=
        fun y ↦ completion_map_completedEtaleFrobenius p φ y
      simp only [RingHom.comp_apply, RingHom.coe_coe, TensorAlong.includeRightRingHom_apply,
        twistCompletionMap_algebraMap, twistMap_tmul, map_one, twistFrobeniusEquiv_tmul,
        one_mul, twistCompletionMap_twistCompletionInclude]
      exact congrArg _ (((hs.iterate_right v).eq _).trans
        (congrArg _ (completion_map_algebraMap p φ r))).symm
  exact RingHom.congr_fun key x

end Equiv

end TauCeti.EtaleLambdaPair
