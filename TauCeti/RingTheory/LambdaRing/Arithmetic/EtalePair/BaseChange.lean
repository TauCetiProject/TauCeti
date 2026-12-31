/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.FiberedCategory.Opposite
public import TauCeti.RingTheory.LambdaRing.Arithmetic.EtalePair.Basic
public import TauCeti.RingTheory.TensorProduct.Along
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Smooth.Flat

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
* `TauCeti.EtaleLambdaPair.Twist`, `TauCeti.EtaleLambdaPair.twistMap`: the ring `R^(n)`, and the
  ring homomorphism `R^(n) → R'^(n)` of a morphism of pairs.
* `TauCeti.EtaleLambdaPair.twistOneEquiv`: the isomorphism `R^(1) ≃ R` of `A`-algebras.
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
  refine hom_ext hbase (TensorAlong.ringHom_ext (RingHom.ext fun a ↦ ?_)
    -- By definition, the map of algebras of `P.toBaseChange hA f` is `includeRightRingHom`.
    (congrArg Hom.alg h))
  rw [RingHom.comp_apply, RingHom.comp_apply, φ.alg_algebraMap, ψ.alg_algebraMap, hbase]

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
    P.toBaseChange hA f ≫ baseChangeDesc hA φ g h = φ := by
  refine hom_ext h (RingHom.ext fun r ↦ ?_)
  rw [comp_alg, RingHom.comp_apply, toBaseChange_alg_apply, baseChangeDesc_alg_tmul]
  simp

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
    -- By definition, `A` is the image under `baseFunctor` of the base change.
    let g' : baseFunctor.obj (P.baseChange A.property f.hom) ⟶ baseFunctor.obj Q := g
    have : baseFunctor.IsHomLift g' ψ := hψ.1
    have hg : g' = baseFunctor.map ψ := IsHomLift.eq_of_isHomLift baseFunctor g' ψ
    exact baseChange_hom_ext congr(($hg).hom).symm
      (hψ.2.trans (toBaseChange_baseChangeDesc A.property φ g.hom h).symm)

/-- The projection `(A, R) ↦ A` is an opfibration: the cocartesian lifts are the base changes. -/
instance isFibered_op_baseFunctor : baseFunctor.{u, u}.op.IsFibered :=
  (Functor.IsFibered.op_iff_exists_isStronglyCocartesian _).2 fun P A f ↦
    ⟨P.baseChange A.property f.hom, P.toBaseChange A.property f.hom,
      isStronglyCocartesian_toBaseChange P f⟩

/-- Base change along the identity: `(A, A ⊗_A R) ≅ (A, R)`. -/
def baseChangeIdIso (P : EtaleLambdaPair.{u, u}) (f : P.base ⟶ P.base) (hf : f = 𝟙 P.base) :
    P.baseChange P.isPerfectlyCovered f ≅ P where
  hom := baseChangeDesc P.isPerfectlyCovered (𝟙 P) (𝟙 P.base) (by simp [hf])
  inv := P.toBaseChange P.isPerfectlyCovered f
  hom_inv_id := baseChange_hom_ext (by simp [hf]) (by simp)
  inv_hom_id := by simp

@[simp]
theorem baseChangeIdIso_hom (P : EtaleLambdaPair.{u, u}) (f : P.base ⟶ P.base)
    (hf : f = 𝟙 P.base) :
    (P.baseChangeIdIso f hf).hom =
      baseChangeDesc P.isPerfectlyCovered (𝟙 P) (𝟙 P.base) (by simp [hf]) :=
  (rfl)

@[simp]
theorem baseChangeIdIso_inv (P : EtaleLambdaPair.{u, u}) (f : P.base ⟶ P.base)
    (hf : f = 𝟙 P.base) :
    (P.baseChangeIdIso f hf).inv = P.toBaseChange P.isPerfectlyCovered f :=
  (rfl)

section

variable (P : EtaleLambdaPair.{u, u}) {A B : ArithmeticLambdaRingCat.{u}}
  (hA : A.lambda.IsPerfectlyCovered) (hB : B.lambda.IsPerfectlyCovered) (f : P.base ⟶ A)
  (g : A ⟶ B) (k : P.base ⟶ B) (hk : f ≫ g = k)

/-- Base change in two steps: `(A'', A'' ⊗_{A',g} (A' ⊗_{A,f} R)) ≅ (A'', A'' ⊗_{A,g ∘ f} R)`. -/
def baseChangeCompIso :
    (P.baseChange hA f).baseChange hB g ≅ P.baseChange hB k where
  hom := baseChangeDesc hB (baseChangeDesc hA (P.toBaseChange hB k) g (by simp [hk])) (𝟙 B)
    (by simp)
  inv := baseChangeDesc hB (P.toBaseChange hA f ≫ (P.baseChange hA f).toBaseChange hB g) (𝟙 B)
    (by simp [hk])
  hom_inv_id := baseChange_hom_ext (by simp) (baseChange_hom_ext (by simp) (by simp))
  inv_hom_id := baseChange_hom_ext (by simp) (by simp)

@[simp]
theorem baseChangeCompIso_hom :
    (P.baseChangeCompIso hA hB f g k hk).hom =
      baseChangeDesc hB (baseChangeDesc hA (P.toBaseChange hB k) g (by simp [hk])) (𝟙 B)
        (by simp) :=
  (rfl)

@[simp]
theorem baseChangeCompIso_inv :
    (P.baseChangeCompIso hA hB f g k hk).inv =
      baseChangeDesc hB (P.toBaseChange hA f ≫ (P.baseChange hA f).toBaseChange hB g) (𝟙 B)
        (by simp [hk]) :=
  (rfl)

end

end BaseChange

/-! ### Adams twists -/

section AdamsTwist

-- The body is exposed, and reducible in implicit arguments, so that `(adamsTwist n).obj P` is seen
-- to be the base change of `P`, also by `simp`.
/-- The **Adams twist** `(A, R) ↦ (A, R^(n))`, where `R^(n) = A ⊗_{A,ψ_n} R` is the base change of
`R` along the Adams operation `ψ_n` of `A`. The isomorphism `TauCeti.TensorAlong.algebraTwistEquiv`
compares `R^(n)` with `TauCeti.AlgebraTwist`. -/
@[expose, implicit_reducible, simps obj_base]
def adamsTwist (n : ℕ+) : EtaleLambdaPair.{u, u} ⥤ EtaleLambdaPair.{u, u} where
  obj P := P.baseChange P.isPerfectlyCovered (P.base.adams n)
  map {P Q} φ := baseChangeDesc P.isPerfectlyCovered
    (φ ≫ Q.toBaseChange Q.isPerfectlyCovered (Q.base.adams n)) φ.base
    ((ArithmeticLambdaRingCat.adams_naturality φ.base n).trans (by simp))
  map_id P := baseChange_hom_ext (by simp) (by simp)
  map_comp φ ψ := baseChange_hom_ext (by simp) (by simp)

/-- The twist of `(A, R)` is its base change along `ψ_n`. It is not a `simp` lemma, because
rewriting the objects in the type of `(adamsTwist n).map φ` keeps `adamsTwist_map_alg_tmul` from
applying. -/
theorem adamsTwist_obj (n : ℕ+) (P : EtaleLambdaPair.{u, u}) :
    (adamsTwist n).obj P = P.baseChange P.isPerfectlyCovered (P.base.adams n) :=
  rfl

@[simp]
theorem adamsTwist_map_base (n : ℕ+) {P Q : EtaleLambdaPair.{u, u}} (φ : P ⟶ Q) :
    ((adamsTwist n).map φ).base = φ.base :=
  (rfl)

/-- The twist of a morphism `φ` is the morphism of base changes induced by `φ`. -/
@[reassoc (attr := simp)]
theorem toBaseChange_adamsTwist_map (n : ℕ+) {P Q : EtaleLambdaPair.{u, u}} (φ : P ⟶ Q) :
    P.toBaseChange P.isPerfectlyCovered (P.base.adams n) ≫ (adamsTwist n).map φ =
      φ ≫ Q.toBaseChange Q.isPerfectlyCovered (Q.base.adams n) := by
  simp [adamsTwist]

/-- The map `R^(n) → R'^(n)` induced by `(f, g) : (A, R) ⟶ (A', R')` sends `a ⊗ r` to
`f a ⊗ g r`. -/
@[simp]
theorem adamsTwist_map_alg_tmul (n : ℕ+) {P Q : EtaleLambdaPair.{u, u}} (φ : P ⟶ Q) (a : P.base)
    (r : P.alg) :
    ((adamsTwist n).map φ).alg (TensorAlong.tmul a r :
        TensorAlong ((P.base.adams n).hom : P.base →+* P.base) P.alg) =
      (TensorAlong.tmul (φ.base.hom a) (φ.alg r) :
        TensorAlong ((Q.base.adams n).hom : Q.base →+* Q.base) Q.alg) := by
  dsimp only [adamsTwist]
  rw [baseChangeDesc_alg_tmul, comp_alg, RingHom.comp_apply, toBaseChange_alg_apply]
  simp only [TensorAlong.algebraMap_apply, TensorAlong.tmul_mul_tmul, mul_one, one_mul]

section Twist

variable {P Q Q' : EtaleLambdaPair.{u, u}}

/-- The ring `R^(n) = A ⊗_{A,ψ_n} R`, the étale algebra of the Adams twist
`(TauCeti.EtaleLambdaPair.adamsTwist n).obj P`. -/
abbrev Twist (P : EtaleLambdaPair.{u, u}) (n : ℕ+) : Type u :=
  TensorAlong ((P.base.adams n).hom : P.base →+* P.base) P.alg

/-- The twists `R^(n)` are torsion-free, being flat over `A`. -/
instance isTorsionFree_int_twist (P : EtaleLambdaPair.{u, u}) (n : ℕ+) :
    Module.IsTorsionFree ℤ (P.Twist n) :=
  .trans P.base

/-- The twists `R^(n)` of a nonzero algebra `R` are nonzero, as `ψ_n` is faithfully flat. -/
instance nontrivial_twist (P : EtaleLambdaPair.{u, u}) [Nontrivial P.alg] (n : ℕ+) :
    Nontrivial (P.Twist n) :=
  TensorAlong.nontrivial (by
    rw [ArithmeticLambdaRingCat.hom_adams, ArithmeticLambdaStructure.toRingHom_adamsHom]
    exact P.isPerfectlyCovered.faithfullyFlat n) _

/-- The ring homomorphism `R^(n) → R'^(n)` induced by a morphism of pairs `(A, R) ⟶ (A', R')`: the
map of étale algebras of `(TauCeti.EtaleLambdaPair.adamsTwist n).map φ`. -/
def twistMap (φ : P ⟶ Q) (n : ℕ+) : P.Twist n →+* Q.Twist n :=
  ((adamsTwist n).map φ).alg

theorem twistMap_eq_adamsTwist_map_alg (φ : P ⟶ Q) (n : ℕ+) :
    twistMap φ n = ((adamsTwist n).map φ).alg :=
  (rfl)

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
  -- By definition, `twistMap φ n` is the map of algebras of `(adamsTwist n).map φ`.
  (congrArg Hom.alg ((adamsTwist n).map_id P)).trans (id_alg _)

theorem twistMap_comp (φ : P ⟶ Q) (ψ : Q ⟶ Q') (n : ℕ+) :
    twistMap (φ ≫ ψ) n = (twistMap ψ n).comp (twistMap φ n) :=
  -- By definition, `twistMap φ n` is the map of algebras of `(adamsTwist n).map φ`.
  (congrArg Hom.alg ((adamsTwist n).map_comp φ ψ)).trans (comp_alg _ _)

end Twist

/-- The natural morphism `(A, R) ⟶ (A, R^(n))`, consisting of `ψ_n` and `r ↦ 1 ⊗ r`. -/
def toAdamsTwist (n : ℕ+) : 𝟭 EtaleLambdaPair.{u, u} ⟶ adamsTwist n where
  app P := P.toBaseChange P.isPerfectlyCovered (P.base.adams n)
  naturality _ _ φ := by simp

@[simp]
theorem toAdamsTwist_app (n : ℕ+) (P : EtaleLambdaPair.{u, u}) :
    (toAdamsTwist n).app P = P.toBaseChange P.isPerfectlyCovered (P.base.adams n) :=
  (rfl)

/-- The twist by `ψ_1 = id` is isomorphic to the identity. -/
def adamsTwistOne : adamsTwist.{u} 1 ≅ 𝟭 EtaleLambdaPair.{u, u} :=
  NatIso.ofComponents (fun P ↦ P.baseChangeIdIso _ P.base.adams_one)
    fun φ ↦ baseChange_hom_ext (by simp) (by simp)

@[simp]
theorem adamsTwistOne_hom_app (P : EtaleLambdaPair.{u, u}) :
    adamsTwistOne.hom.app P = (P.baseChangeIdIso _ P.base.adams_one).hom :=
  (rfl)

@[simp]
theorem adamsTwistOne_inv_app (P : EtaleLambdaPair.{u, u}) :
    adamsTwistOne.inv.app P = (P.baseChangeIdIso _ P.base.adams_one).inv :=
  (rfl)

/-- The twist of order `1` is the algebra itself: the isomorphism `R^(1) ≃ R` of `A`-algebras which
sends `a ⊗ r` to `a • r`. It is the map of algebras of `adamsTwistOne`. -/
def twistOneEquiv (P : EtaleLambdaPair.{u, u}) : P.Twist 1 ≃ₐ[P.base] P.alg :=
  .ofCommutes (.ofRingHom (adamsTwistOne.hom.app P).alg (adamsTwistOne.inv.app P).alg
    ((comp_alg _ _).symm.trans ((congrArg Hom.alg (adamsTwistOne.inv_hom_id_app P)).trans
      (id_alg _)))
    ((comp_alg _ _).symm.trans ((congrArg Hom.alg (adamsTwistOne.hom_inv_id_app P)).trans
      (id_alg _)))) fun a ↦
        ((adamsTwistOne.hom.app P).alg_algebraMap a).trans (congrArg _ (by simp))

/-- As a ring homomorphism, `twistOneEquiv P` is the map of algebras of `adamsTwistOne`. -/
theorem coe_twistOneEquiv (P : EtaleLambdaPair.{u, u}) :
    (twistOneEquiv P : P.Twist 1 →+* P.alg) = (adamsTwistOne.hom.app P).alg :=
  (rfl)

/-- As a ring homomorphism, the inverse of `twistOneEquiv P` is the map of algebras of the inverse
of `adamsTwistOne`. -/
theorem coe_twistOneEquiv_symm (P : EtaleLambdaPair.{u, u}) :
    ((twistOneEquiv P).symm : P.alg →+* P.Twist 1) = (adamsTwistOne.inv.app P).alg :=
  (rfl)

@[simp]
theorem twistOneEquiv_tmul (P : EtaleLambdaPair.{u, u}) (a : P.base) (r : P.alg) :
    twistOneEquiv P (TensorAlong.tmul a r) = a • r := by
  refine (RingHom.congr_fun (coe_twistOneEquiv P) _).trans ?_
  rw [adamsTwistOne_hom_app, baseChangeIdIso_hom, baseChangeDesc_alg_tmul, Algebra.smul_def]
  simp

@[simp]
theorem twistOneEquiv_symm_apply (P : EtaleLambdaPair.{u, u}) (r : P.alg) :
    (twistOneEquiv P).symm r = TensorAlong.tmul 1 r := by
  rw [AlgEquiv.symm_apply_eq, twistOneEquiv_tmul, one_smul]

/-- The isomorphism `R^(1) ≃ R` is natural in the pair. -/
@[simp]
theorem twistOneEquiv_twistMap {P Q : EtaleLambdaPair.{u, u}} (φ : P ⟶ Q) (x : P.Twist 1) :
    twistOneEquiv Q (twistMap φ 1 x) = φ.alg (twistOneEquiv P x) := by
  induction x using TensorAlong.inductionOn with
  | tmul a r => simp [Algebra.smul_def]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Twisting by `ψ_m` and then by `ψ_n` is isomorphic to twisting by `ψ_{mn}`. -/
def adamsTwistMul (m n : ℕ+) : adamsTwist.{u} m ⋙ adamsTwist n ≅ adamsTwist (m * n) :=
  NatIso.ofComponents
    (fun P ↦ P.baseChangeCompIso P.isPerfectlyCovered P.isPerfectlyCovered _ _ _
      (P.base.adams_comp_adams m n))
    fun φ ↦ baseChange_hom_ext (by simp) <| baseChange_hom_ext
      (by simp [ArithmeticLambdaRingCat.adams_naturality]) (by simp [adamsTwist_obj])

@[simp]
theorem adamsTwistMul_hom_app (m n : ℕ+) (P : EtaleLambdaPair.{u, u}) :
    (adamsTwistMul m n).hom.app P =
      (P.baseChangeCompIso P.isPerfectlyCovered P.isPerfectlyCovered _ _ _
        (P.base.adams_comp_adams m n)).hom :=
  (rfl)

@[simp]
theorem adamsTwistMul_inv_app (m n : ℕ+) (P : EtaleLambdaPair.{u, u}) :
    (adamsTwistMul m n).inv.app P =
      (P.baseChangeCompIso P.isPerfectlyCovered P.isPerfectlyCovered _ _ _
        (P.base.adams_comp_adams m n)).inv :=
  (rfl)

end AdamsTwist

end TauCeti.EtaleLambdaPair
