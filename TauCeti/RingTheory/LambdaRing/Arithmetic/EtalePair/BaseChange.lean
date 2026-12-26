/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.FiberedCategory.Opposite
public import TauCeti.RingTheory.LambdaRing.Arithmetic.EtalePair.Basic
public import TauCeti.RingTheory.TensorProduct.Along

/-!
# Base change and Adams twists of étale algebras over `Λ`-rings

Let `(A, R)` be a pair of a perfectly covered `Λ`-ring and an étale algebra
(`TauCeti.EtaleLambdaPair`), and `f : A → A'` a `Λ`-map to a perfectly covered `Λ`-ring. The base
change `(A', A' ⊗_{A,f} R)` is again such a pair, with a morphism from `(A, R)` over `f`. It is
universal: a morphism from `(A, R)` over a composite `g ∘ f` factors through it by a unique
morphism over `g`. In other words, the morphism to the base change is strongly cocartesian for the
projection `(A, R) ↦ A`, and this projection is an opfibration. A general morphism of pairs over
`f` need not be a base change.

The Adams operation `ψ_n` of `A` is a `Λ`-map. The base change along it is the *Adams twist*
`(A, R^(n))` with `R^(n) = A ⊗_{A,ψ_n} R`. Since `Λ`-maps commute with `ψ_n`, the twist is a functor
of the pair. There are natural isomorphisms `R^(1) ≅ R` and `(R^(m))^(n) ≅ R^(mn)`.

The étale algebras in this file lie in the same universe as the bases, so that a base change is an
object of the same category.

## Main definitions

* `TauCeti.EtaleLambdaPair.baseChange`, `TauCeti.EtaleLambdaPair.toBaseChange`: the base change of a
  pair along a `Λ`-map, and the morphism to it.
* `TauCeti.EtaleLambdaPair.baseChangeDesc`: the morphism out of the base change given by its
  universal property.
* `TauCeti.EtaleLambdaPair.baseChangeIdIso`, `TauCeti.EtaleLambdaPair.baseChangeCompIso`: base
  change along the identity and along a composite.
* `TauCeti.EtaleLambdaPair.adamsTwist`, `TauCeti.EtaleLambdaPair.toAdamsTwist`: the functor
  `(A, R) ↦ (A, R^(n))`, and the natural transformation to it from the identity.
* `TauCeti.EtaleLambdaPair.adamsTwistOne`, `TauCeti.EtaleLambdaPair.adamsTwistMul`: the
  isomorphisms `R^(1) ≅ R` and `(R^(m))^(n) ≅ R^(mn)`.

## Main results

* `TauCeti.EtaleLambdaPair.isStronglyCocartesian_toBaseChange`: the universal property.
* `TauCeti.EtaleLambdaPair.isFibered_op_baseFunctor`: the projection `(A, R) ↦ A` is an
  opfibration.

## References

* F. Wagner, *q-Witt vectors and q-Hodge complexes*, arXiv:2410.23078v5, §2.45, p. 31.
* F. Wagner, *q-Hodge complexes over the Habiro ring*, arXiv:2510.04782v2, §2, pp. 13–16.
-/

public section

noncomputable section

open CategoryTheory

universe u

namespace TauCeti.EtaleLambdaPair

/-! ### Base change along a `Λ`-map -/

section BaseChange

variable (P : EtaleLambdaPair.{u, u}) {A : ArithmeticLambdaRingCat.{u}}
  (hA : A.lambda.IsPerfectlyCovered) (f : P.base ⟶ A)

/-- The base change `(A', A' ⊗_{A,f} R)` of a pair `(A, R)` along a `Λ`-map `f : A → A'` to a
perfectly covered `Λ`-ring. -/
abbrev baseChange : EtaleLambdaPair.{u, u} where
  base := A
  isPerfectlyCovered := hA
  alg := TensorAlong (f.hom : P.base →+* A) P.alg

/-- The morphism from a pair to its base change along `f`, consisting of `f` and `r ↦ 1 ⊗ r`. -/
def toBaseChange : P ⟶ P.baseChange hA f where
  base := f
  alg := TensorAlong.includeRightRingHom _ _
  alg_algebraMap := TensorAlong.includeRightRingHom_algebraMap (f := (f.hom : P.base →+* A))

@[simp]
theorem toBaseChange_base : (P.toBaseChange hA f).base = f :=
  (rfl)

@[simp]
theorem toBaseChange_alg_apply (r : P.alg) :
    (P.toBaseChange hA f).alg r =
      (TensorAlong.tmul 1 r : TensorAlong (f.hom : P.base →+* A) P.alg) :=
  TensorAlong.includeRightRingHom_apply r

variable {P hA f} {Q : EtaleLambdaPair.{u, u}}

/-- Morphisms out of a base change are equal if they agree on the base and after composition with
the morphism to the base change. -/
theorem baseChange_hom_ext {φ ψ : P.baseChange hA f ⟶ Q} (hbase : φ.base = ψ.base)
    (h : P.toBaseChange hA f ≫ φ = P.toBaseChange hA f ≫ ψ) : φ = ψ := by
  refine hom_ext hbase (TensorAlong.ringHom_ext (RingHom.ext fun a ↦ ?_) (congrArg Hom.alg h))
  exact (φ.alg_algebraMap a).trans (hbase ▸ (ψ.alg_algebraMap a).symm)

variable (hA)

/-- The morphism `(A', A' ⊗_{A,f} R) ⟶ (B, S)` over `g : A' → B` induced by a morphism
`φ : (A, R) ⟶ (B, S)` over `g ∘ f`. It sends `a ⊗ r` to `g a * φ r`. -/
def baseChangeDesc (φ : P ⟶ Q) (g : A ⟶ Q.base) (h : f ≫ g = φ.base) :
    P.baseChange hA f ⟶ Q where
  base := g
  alg := TensorAlong.liftRingHom ((algebraMap Q.base Q.alg).comp (g.hom : A →+* Q.base))
    φ.alg fun a ↦ by simp [← h]
  alg_algebraMap := RingHom.congr_fun (TensorAlong.liftRingHom_comp_algebraMap _ _ _)

section

variable (φ : P ⟶ Q) (g : A ⟶ Q.base) (h : f ≫ g = φ.base)

@[simp]
theorem baseChangeDesc_base : (baseChangeDesc hA φ g h).base = g :=
  (rfl)

@[simp]
theorem baseChangeDesc_alg_tmul (a : A) (r : P.alg) :
    (baseChangeDesc hA φ g h).alg
        (TensorAlong.tmul a r : TensorAlong (f.hom : P.base →+* A) P.alg) =
      algebraMap Q.base Q.alg (g.hom a) * φ.alg r :=
  TensorAlong.liftRingHom_tmul _ _ _ a r

@[reassoc (attr := simp)]
theorem toBaseChange_baseChangeDesc :
    P.toBaseChange hA f ≫ baseChangeDesc hA φ g h = φ :=
  hom_ext h (TensorAlong.liftRingHom_comp_includeRightRingHom _ _ _)

end

/-- **The universal property of base change.** The morphism from a pair to its base change along
`f` is strongly cocartesian over `f`. -/
instance isStronglyCocartesian_toBaseChange (P : EtaleLambdaPair.{u, u})
    {A : PerfectlyCoveredLambdaRingCat.{u}} (f : baseFunctor.obj P ⟶ A) :
    baseFunctor.IsStronglyCocartesian f (P.toBaseChange A.property f.hom) where
  toIsHomLift := .map (p := baseFunctor) (P.toBaseChange A.property f.hom)
  universal_property' {Q} g φ _ := by
    have h : f.hom ≫ g.hom = φ.base :=
      congr(($(IsHomLift.eq_of_isHomLift baseFunctor (f ≫ g) φ)).hom)
    refine ⟨baseChangeDesc A.property φ g.hom h,
      ⟨.map (p := baseFunctor) (baseChangeDesc A.property φ g.hom h),
        toBaseChange_baseChangeDesc ..⟩, fun ψ hψ ↦ ?_⟩
    have hg : g = baseFunctor.map ψ :=
      @IsHomLift.eq_of_isHomLift _ _ _ _ baseFunctor (P.baseChange A.property f.hom) Q g ψ hψ.1
    exact baseChange_hom_ext congr(($hg).hom).symm
      (hψ.2.trans (toBaseChange_baseChangeDesc A.property φ g.hom h).symm)

/-- The projection `(A, R) ↦ A` is an opfibration: the cocartesian lifts are the base changes. -/
instance isFibered_op_baseFunctor : baseFunctor.{u, u}.op.IsFibered :=
  (Functor.IsFibered.op_iff_exists_isStronglyCocartesian _).2 fun P A f ↦
    ⟨P.baseChange A.property f.hom, P.toBaseChange A.property f.hom,
      isStronglyCocartesian_toBaseChange P f⟩

/-- Base change along the identity: `(A, A ⊗_A R) ≅ (A, R)`. -/
@[expose, simps]
def baseChangeIdIso (P : EtaleLambdaPair.{u, u}) (f : P.base ⟶ P.base) (hf : f = 𝟙 P.base) :
    P.baseChange P.isPerfectlyCovered f ≅ P where
  hom := baseChangeDesc P.isPerfectlyCovered (𝟙 P) (𝟙 P.base) (by simp [hf])
  inv := P.toBaseChange P.isPerfectlyCovered f
  hom_inv_id := baseChange_hom_ext (by simp [hf]) (by simp)
  inv_hom_id := by simp

/-- Base change in two steps: `(A'', A'' ⊗_{A',g} (A' ⊗_{A,f} R)) ≅ (A'', A'' ⊗_{A,g ∘ f} R)`. -/
@[expose, simps]
def baseChangeCompIso (P : EtaleLambdaPair.{u, u}) {A B : ArithmeticLambdaRingCat.{u}}
    (hA : A.lambda.IsPerfectlyCovered) (hB : B.lambda.IsPerfectlyCovered) (f : P.base ⟶ A)
    (g : A ⟶ B) (k : P.base ⟶ B) (hk : f ≫ g = k) :
    (P.baseChange hA f).baseChange hB g ≅ P.baseChange hB k where
  hom := baseChangeDesc hB (baseChangeDesc hA (P.toBaseChange hB k) g (by simp [hk])) (𝟙 B)
    (by simp)
  inv := baseChangeDesc hB (P.toBaseChange hA f ≫ (P.baseChange hA f).toBaseChange hB g) (𝟙 B)
    (by simp [hk])
  hom_inv_id := baseChange_hom_ext (by simp) (baseChange_hom_ext (by simp) (by simp))
  inv_hom_id := baseChange_hom_ext (by simp) (by simp)

end BaseChange

/-! ### Adams twists -/

section AdamsTwist

/-- The **Adams twist** `(A, R) ↦ (A, R^(n))`, where `R^(n) = A ⊗_{A,ψ_n} R` is the base change of
`R` along the Adams operation `ψ_n` of `A`. The isomorphism `TauCeti.TensorAlong.algebraTwistEquiv`
compares `R^(n)` with `TauCeti.AlgebraTwist`. -/
abbrev adamsTwist (n : ℕ+) : EtaleLambdaPair.{u, u} ⥤ EtaleLambdaPair.{u, u} where
  obj P := P.baseChange P.isPerfectlyCovered (P.base.adams n)
  map {P Q} φ := baseChangeDesc P.isPerfectlyCovered
    (φ ≫ Q.toBaseChange Q.isPerfectlyCovered (Q.base.adams n)) φ.base
    ((ArithmeticLambdaRingCat.adams_naturality φ.base n).trans (by simp))
  map_id P := baseChange_hom_ext (by simp) (by simp)
  map_comp φ ψ := baseChange_hom_ext (by simp) (by simp)

/-- The map `R^(n) → R'^(n)` induced by `(f, g) : (A, R) ⟶ (A', R')` sends `a ⊗ r` to
`f a ⊗ g r`. -/
theorem adamsTwist_map_alg_tmul (n : ℕ+) {P Q : EtaleLambdaPair.{u, u}} (φ : P ⟶ Q) (a : P.base)
    (r : P.alg) :
    ((adamsTwist n).map φ).alg (TensorAlong.tmul a r :
        TensorAlong ((P.base.adams n).hom : P.base →+* P.base) P.alg) =
      (TensorAlong.tmul (φ.base.hom a) (φ.alg r) :
        TensorAlong ((Q.base.adams n).hom : Q.base →+* Q.base) Q.alg) := by
  refine (baseChangeDesc_alg_tmul (Q := Q.baseChange Q.isPerfectlyCovered (Q.base.adams n))
    P.isPerfectlyCovered (φ ≫ Q.toBaseChange Q.isPerfectlyCovered (Q.base.adams n)) φ.base
    ((ArithmeticLambdaRingCat.adams_naturality φ.base n).trans (by simp)) a r).trans ?_
  rw [TensorAlong.algebraMap_apply, comp_alg, RingHom.comp_apply, toBaseChange_alg_apply,
    TensorAlong.tmul_mul_tmul, mul_one, one_mul]

/-- The natural morphism `(A, R) ⟶ (A, R^(n))`, consisting of `ψ_n` and `r ↦ 1 ⊗ r`. -/
@[expose, simps]
def toAdamsTwist (n : ℕ+) : 𝟭 EtaleLambdaPair.{u, u} ⟶ adamsTwist n where
  app P := P.toBaseChange P.isPerfectlyCovered (P.base.adams n)
  naturality _ _ _ := (toBaseChange_baseChangeDesc ..).symm

/-- The twist by `ψ_1 = id` is isomorphic to the identity. -/
@[expose, simps! hom_app inv_app]
def adamsTwistOne : adamsTwist.{u} 1 ≅ 𝟭 EtaleLambdaPair.{u, u} :=
  NatIso.ofComponents (fun P ↦ P.baseChangeIdIso _ P.base.adams_one)
    fun φ ↦ baseChange_hom_ext (by simp) (by simp)

/-- Twisting by `ψ_m` and then by `ψ_n` is isomorphic to twisting by `ψ_{mn}`. -/
@[expose, simps! hom_app inv_app]
def adamsTwistMul (m n : ℕ+) : adamsTwist.{u} m ⋙ adamsTwist n ≅ adamsTwist (m * n) :=
  NatIso.ofComponents
    (fun P ↦ P.baseChangeCompIso P.isPerfectlyCovered P.isPerfectlyCovered _ _ _
      (P.base.adams_comp_adams m n))
    fun φ ↦ baseChange_hom_ext (by simp) <| baseChange_hom_ext
      (by simp [ArithmeticLambdaRingCat.adams_naturality]) (by simp)

end AdamsTwist

end TauCeti.EtaleLambdaPair
