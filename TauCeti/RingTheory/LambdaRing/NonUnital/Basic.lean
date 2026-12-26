/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Algebra.Unitization
public import TauCeti.RingTheory.LambdaRing.Adams
public import TauCeti.RingTheory.LambdaRing.Special
import TauCeti.Algebra.MvPolynomial.Eval

/-!
# Nonunital λ-algebras

A *nonunital pre-λ structure* on a nonunital commutative ring `I` consists of operations `λⁿ` for
`n ≥ 1` such that `λ¹ x = x` and `λⁿ (x + y) = λⁿ x + λⁿ y + ∑ λⁱ x * λʲ y`, the sum over
`i + j = n` with `i, j ≥ 1`. If `I` is an algebra over a pre-λ ring `R`, such a structure extends
the pre-λ structure of `R` to the unitization `R ⊕ I`, by

```text
λⁿ (a + x) = λⁿ a + ∑ i < n, λⁱ a • λⁿ⁻ⁱ x.
```

`I` is a *nonunital λ-algebra* over `R` if the λ-ring `R ⊕ I` is special. Examples are λ-ideals,
and the higher K-groups of a ring or scheme, which are nonunital λ-algebras over `K₀`.

The Adams operations of `R ⊕ I` are componentwise. Those of `I` do not depend on `R`, and are
therefore defined for every nonunital pre-λ ring, through its unitization over `ℤ`.

## Main definitions

* `TauCeti.NonUnitalPreLambdaStructure`: nonunital pre-λ structures.
* `TauCeti.PreLambdaStructure.nonUnitalComap`: the structure pulled back along an injective
  nonunital ring homomorphism into a pre-λ ring.
* `TauCeti.PreLambdaStructure.unitization`: the pre-λ structure on `R ⊕ I`, with the morphisms
  `TauCeti.PreLambdaStructure.unitizationFst` and `TauCeti.PreLambdaStructure.unitizationInl`.
* `TauCeti.PreLambdaStructure.unitizationLift`: morphisms out of `R ⊕ I`.
* `TauCeti.NonUnitalPreLambdaHom`: morphisms of nonunital pre-λ algebras over `R`.
* `TauCeti.NonUnitalPreLambdaStructure.adams`: the Adams operations.
* `TauCeti.NonUnitalPreLambdaStructure.IsSpecialOver`: nonunital λ-algebras.

## Main results

* `TauCeti.PreLambdaStructure.unitization_lambda_inl_add_inr`: the displayed formula.
* `TauCeti.PreLambdaStructure.eq_unitization`: uniqueness of the structure on `R ⊕ I`.
* `TauCeti.PreLambdaStructure.unitization_adams`: `ψⁿ (a + x) = ψⁿ a + ψⁿ x`.
* `TauCeti.NonUnitalPreLambdaStructure.isSpecialOver_iff_totalSeries`: the identities on `I` that
  characterize nonunital λ-algebras.
* `TauCeti.NonUnitalPreLambdaStructure.IsSpecialOver.adams_mul`,
  `TauCeti.NonUnitalPreLambdaStructure.IsSpecialOver.adams_smul`,
  `TauCeti.NonUnitalPreLambdaStructure.IsSpecialOver.adams_adams`: `ψⁿ (x y) = ψⁿ x ψⁿ y`,
  `ψⁿ (a • x) = ψⁿ a • ψⁿ x` and `ψⁿ (ψᵐ x) = ψⁿᵐ x` in a nonunital λ-algebra.
* `TauCeti.NonUnitalPreLambdaStructure.IsSpecialOver.restrictScalars`: restriction of scalars.

## References

* C. Soulé, *Opérations en K-théorie algébrique*, Canad. J. Math. 37 (1985), 488–550, §1.4 and
  Proposition 4.
* C. A. Weibel, *The K-book*, §II.4.
-/

public noncomputable section

open Finset PowerSeries Unitization

namespace TauCeti

/-- A pre-λ structure on a nonunital commutative ring `I`: operations `λⁿ : I → I` for `n ≥ 1` with
`λ¹ x = x` and `λⁿ (x + y) = λⁿ x + λⁿ y + ∑ i + j = n, i, j ≥ 1, λⁱ x * λʲ y`.

The unital convention `λ⁰ x = 1` has no meaning in `I`. The operation of index `0` is normalized to
be `0`, so that the sum over all `i + j = n` has the terms with `i, j ≥ 1` only. -/
@[ext]
structure NonUnitalPreLambdaStructure (I : Type*) [NonUnitalCommRing I] where
  /-- The `n`th λ-operation `λⁿ`, for `n ≥ 1`; it is `0` for `n = 0`. -/
  lambda : ℕ → I → I
  lambda_zero (x : I) : lambda 0 x = 0
  lambda_one (x : I) : lambda 1 x = x
  lambda_add (n : ℕ) (x y : I) : lambda n (x + y) =
    lambda n x + lambda n y + ∑ p ∈ antidiagonal n, lambda p.1 x * lambda p.2 y

attribute [simp] NonUnitalPreLambdaStructure.lambda_zero NonUnitalPreLambdaStructure.lambda_one

/-- The nonunital pre-λ structure pulled back along an injective nonunital ring homomorphism
`j : I → R` from a pre-λ structure on `R`, given operations on `I` that `j` carries to the `λⁿ` with
`n ≥ 1`. -/
def PreLambdaStructure.nonUnitalComap {R I : Type*} [CommRing R] [NonUnitalCommRing I]
    (Λ : PreLambdaStructure R) (j : I →ₙ+* R) (hj : Function.Injective j) (l : ℕ → I → I)
    (h₀ : ∀ x, l 0 x = 0) (h : ∀ n, n ≠ 0 → ∀ x, j (l n x) = Λ.lambda n (j x)) :
    NonUnitalPreLambdaStructure I where
  lambda := l
  lambda_zero := h₀
  lambda_one x := hj (by simp [h])
  lambda_add n x y := hj <| by
    -- the total operation of `j x` is `1 + ∑ₙ j (λⁿ x) tⁿ`
    have hT (x : I) : Λ.totalSeries (j x) = 1 + PowerSeries.mk fun n => j (l n x) := by
      ext n
      rcases eq_or_ne n 0 with rfl | hn <;> simp [*, coeff_one]
    have hxy := congrArg (coeff n) (Λ.totalSeries_add (j x) (j y))
    rw [← map_add, hT, hT, hT, add_mul, mul_add, mul_add, one_mul, mul_one, one_mul] at hxy
    simp only [map_add, coeff_mul, coeff_mk, map_sum, map_mul] at hxy ⊢
    linear_combination hxy

@[simp]
theorem PreLambdaStructure.nonUnitalComap_lambda {R I : Type*} [CommRing R] [NonUnitalCommRing I]
    (Λ : PreLambdaStructure R) (j : I →ₙ+* R) (hj : Function.Injective j) (l : ℕ → I → I)
    (h₀ : ∀ x, l 0 x = 0) (h : ∀ n, n ≠ 0 → ∀ x, j (l n x) = Λ.lambda n (j x)) :
    (Λ.nonUnitalComap j hj l h₀ h).lambda = l :=
  (rfl)

variable {R S I J K : Type*} [CommRing R] [CommRing S] [NonUnitalCommRing I] [Module R I]
  [NonUnitalCommRing J] [Module R J] [NonUnitalCommRing K] [Module R K]

/-! ### The unitization -/

namespace PreLambdaStructure

variable [IsScalarTower R I I] [SMulCommClass R I I]
variable (Λ : PreLambdaStructure R) (N : NonUnitalPreLambdaStructure I)

variable (R) in
/-- The series `1 + ∑ₙ λⁿ x tⁿ` of an element `x` of `I`, as a power series over the
unitization. -/
private def inrTotalSeries (x : I) : (Unitization R I)⟦X⟧ :=
  1 + PowerSeries.mk fun n => (N.lambda n x : Unitization R I)

private theorem constantCoeff_inrTotalSeries (x : I) :
    constantCoeff (inrTotalSeries R N x) = 1 := by
  rw [inrTotalSeries, map_add, map_one, ← coeff_zero_eq_constantCoeff_apply, coeff_mk,
    N.lambda_zero, inr_zero, add_zero]

private theorem inrTotalSeries_add (x y : I) :
    inrTotalSeries R N (x + y) = inrTotalSeries R N x * inrTotalSeries R N y := by
  have h : PowerSeries.mk (fun n => (N.lambda n (x + y) : Unitization R I)) =
      PowerSeries.mk (fun n => (N.lambda n x : Unitization R I)) +
        PowerSeries.mk (fun n => (N.lambda n y : Unitization R I)) +
          PowerSeries.mk (fun n => (N.lambda n x : Unitization R I)) *
            PowerSeries.mk (fun n => (N.lambda n y : Unitization R I)) := by
    ext1 n
    simp [coeff_mul, N.lambda_add]
  rw [inrTotalSeries, inrTotalSeries, inrTotalSeries, h]
  ring

private theorem inrTotalSeries_zero : inrTotalSeries R N 0 = 1 := by
  have h := inrTotalSeries_add (R := R) N 0 0
  rw [add_zero] at h
  exact (isUnit_iff_constantCoeff.2 <| by simp [constantCoeff_inrTotalSeries]).mul_eq_left.1 h.symm

/-- The pre-λ structure on the unitization `R ⊕ I` given by the operations of `R` and of `I`:
`λⁿ (a + x) = λⁿ a + ∑ i < n, λⁱ a • λⁿ⁻ⁱ x`. -/
def unitization : PreLambdaStructure (Unitization R I) :=
  ofTotalHom
    { toFun x := PowerSeries.map (inlRingHom R I) (Λ.totalSeries x.toAdd.fst) *
        inrTotalSeries R N x.toAdd.snd
      map_one' := by simp [inrTotalSeries_zero]
      map_mul' x y := by
        simp only [toAdd_mul, fst_add, snd_add, totalSeries_add, map_mul, inrTotalSeries_add]
        ring }
    (fun x => by
      rw [MonoidHom.coe_mk, OneHom.coe_mk, map_mul, constantCoeff_inrTotalSeries, mul_one,
        ← coeff_zero_eq_constantCoeff_apply, coeff_map]
      simp)
    (fun x => by
      simpa [inrTotalSeries, coeff_mul, Nat.antidiagonal_succ, coeff_one, add_comm] using
        inl_fst_add_inr_snd_eq x.toAdd)

private theorem unitization_lambda_eq (n : ℕ) (x : Unitization R I) :
    (Λ.unitization N).lambda n x = inl (Λ.lambda n x.fst) +
      ((∑ p ∈ antidiagonal n, Λ.lambda p.1 x.fst • N.lambda p.2 x.snd : I) : Unitization R I) := by
  simp [unitization, inrTotalSeries, mul_add, coeff_mul, inl_mul_inr, -inr_smul]

/-- The `R`-component of the operations on the unitization. -/
@[simp]
theorem fst_unitization_lambda (n : ℕ) (x : Unitization R I) :
    ((Λ.unitization N).lambda n x).fst = Λ.lambda n x.fst := by
  simp [unitization_lambda_eq, -inr_sum]

/-- The `I`-component of the operations on the unitization, as a sum over `i + j = n`. The term with
`j = 0` is zero. -/
theorem snd_unitization_lambda (n : ℕ) (x : Unitization R I) :
    ((Λ.unitization N).lambda n x).snd =
      ∑ p ∈ antidiagonal n, Λ.lambda p.1 x.fst • N.lambda p.2 x.snd := by
  simp [unitization_lambda_eq, -inr_sum]

/-- The defining formula of the operations on the unitization:
`λⁿ (a + x) = λⁿ a + ∑ i < n, λⁱ a • λⁿ⁻ⁱ x`. -/
theorem unitization_lambda_inl_add_inr (n : ℕ) (a : R) (x : I) :
    (Λ.unitization N).lambda n (inl a + (x : Unitization R I)) = inl (Λ.lambda n a) +
      ((∑ i ∈ range n, Λ.lambda i a • N.lambda (n - i) x : I) : Unitization R I) := by
  rw [Λ.unitization_lambda_eq N, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ]
  simp

/-- The operations on a nonunital pre-λ ring vanish at `0`. -/
@[simp]
theorem _root_.TauCeti.NonUnitalPreLambdaStructure.lambda_apply_zero (n : ℕ) :
    N.lambda n 0 = 0 := by
  have h := congrArg (fun φ => (coeff n φ).snd) (inrTotalSeries_zero (R := ℤ) N)
  simpa [inrTotalSeries, coeff_one, apply_ite] using h

@[simp]
theorem unitization_lambda_inl (n : ℕ) (a : R) :
    (Λ.unitization N).lambda n (inl a) = inl (Λ.lambda n a) := by
  simpa [N.lambda_apply_zero] using Λ.unitization_lambda_inl_add_inr N n a 0

/-- For `n ≥ 1`, the operation `λⁿ` of the unitization restricts to that of `I`. -/
@[simp]
theorem unitization_lambda_inr {n : ℕ} (hn : n ≠ 0) (x : I) :
    (Λ.unitization N).lambda n (x : Unitization R I) = (N.lambda n x : Unitization R I) := by
  ext
  · simp [hn]
  · rw [snd_unitization_lambda, sum_eq_single (0, n)] <;> simp +contextual [Λ.lambda_apply_zero]

/-- The structure on the unitization is the only pre-λ structure restricting to that of `R` and
given on `I` by the operations of `I`. -/
theorem eq_unitization {Λ₀ : PreLambdaStructure (Unitization R I)}
    (hinl : ∀ n a, Λ₀.lambda n (inl a) = inl (Λ.lambda n a))
    (hinr : ∀ n, n ≠ 0 → ∀ x : I, Λ₀.lambda n (x : Unitization R I) = (N.lambda n x)) :
    Λ₀ = Λ.unitization N := by
  refine ext_of_closure addSubgroupClosure_range_inl_union_range_inr ?_
  rintro _ (⟨a, rfl⟩ | ⟨x, rfl⟩) <;> ext1 n
  · simp [hinl]
  · rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp [hinr n hn, Λ.unitization_lambda_inr N hn]

/-- The projection `R ⊕ I → R`, as a morphism of pre-λ structures. -/
def unitizationFst : PreLambdaHom (Λ.unitization N) Λ where
  __ := (fstHom R I : Unitization R I →+* R)
  map_lambda' := Λ.fst_unitization_lambda N

@[simp]
theorem unitizationFst_apply (x : Unitization R I) : Λ.unitizationFst N x = x.fst :=
  (rfl)

/-- The inclusion `R → R ⊕ I`, as a morphism of pre-λ structures. -/
def unitizationInl : PreLambdaHom Λ (Λ.unitization N) where
  __ := inlRingHom R I
  map_lambda' n a := (Λ.unitization_lambda_inl N n a).symm

@[simp]
theorem unitizationInl_apply (a : R) : Λ.unitizationInl N a = inl a :=
  (rfl)

@[simp]
theorem unitizationFst_comp_unitizationInl :
    (Λ.unitizationFst N).comp (Λ.unitizationInl N) = PreLambdaHom.id Λ :=
  PreLambdaHom.ext fun a => by simp

/-- The kernel of the projection `R ⊕ I → R` is `I`. It is a λ-ideal by
`TauCeti.PreLambdaHom.isLambdaIdeal_ker`. -/
theorem mem_ker_unitizationFst {x : Unitization R I} :
    x ∈ RingHom.ker (Λ.unitizationFst N : Unitization R I →+* R) ↔ ∃ y : I, inr y = x := by
  rw [RingHom.mem_ker, RingHom.coe_coe, unitizationFst_apply]
  exact ⟨fun h => ⟨x.snd, inr_snd_of_fst_eq_zero h⟩, by rintro ⟨y, rfl⟩; simp⟩

variable {Λ N} {Λ' : PreLambdaStructure S}

/-- **Morphisms out of the unitization.** A morphism `f : R → S` of pre-λ structures and a nonunital
ring homomorphism `g : I → S`, semilinear along `f` and commuting with every `λⁿ` for `n ≥ 1`,
induce the morphism `a + x ↦ f a + g x`. For instance `f` can be an augmentation of `R` and `g` a
compatible rank map on `I`. -/
def unitizationLift (f : PreLambdaHom Λ Λ') (g : I →ₙ+* S)
    (hsmul : ∀ (a : R) (x : I), g (a • x) = f a * g x)
    (hg : ∀ n, n ≠ 0 → ∀ x, g (N.lambda n x) = Λ'.lambda n (g x)) :
    PreLambdaHom (Λ.unitization N) Λ' :=
  letI := (f : R →+* S).toAlgebra
  have hg_smul (a : R) (x : I) : g (a • x) = a • g x := by
    rw [hsmul, Algebra.smul_def, RingHom.algebraMap_toAlgebra, RingHom.coe_coe]
  let φ : Unitization R I →ₐ[R] S := Unitization.lift { g with map_smul' := hg_smul }
  have hinl (a : R) : φ (inl a) = f a := by simp [φ, RingHom.algebraMap_toAlgebra]
  have hinr (x : I) : φ x = g x := by simp [φ]
  PreLambdaHom.ofClosure (φ : Unitization R I →+* S)
    addSubgroupClosure_range_inl_union_range_inr <| by
      rintro _ (⟨a, rfl⟩ | ⟨x, rfl⟩) <;> ext1 n
      · simp [hinl]
      · rcases eq_or_ne n 0 with rfl | hn
        · simp
        · simp [hinr, Λ.unitization_lambda_inr N hn, hg n hn]

@[simp]
theorem unitizationLift_apply (f : PreLambdaHom Λ Λ') (g : I →ₙ+* S)
    (hsmul : ∀ (a : R) (x : I), g (a • x) = f a * g x)
    (hg : ∀ n, n ≠ 0 → ∀ x, g (N.lambda n x) = Λ'.lambda n (g x)) (x : Unitization R I) :
    unitizationLift f g hsmul hg x = f x.fst + g x.snd := by
  simp [unitizationLift, RingHom.algebraMap_toAlgebra]

@[simp]
theorem unitizationLift_comp_unitizationInl (f : PreLambdaHom Λ Λ') (g : I →ₙ+* S)
    (hsmul : ∀ (a : R) (x : I), g (a • x) = f a * g x)
    (hg : ∀ n, n ≠ 0 → ∀ x, g (N.lambda n x) = Λ'.lambda n (g x)) :
    (unitizationLift f g hsmul hg).comp (Λ.unitizationInl N) = f :=
  PreLambdaHom.ext fun a => by simp

/-- A morphism out of the unitization is determined by its restrictions to `R` and to `I`. -/
@[ext 1100]
theorem unitization_hom_ext {φ ψ : PreLambdaHom (Λ.unitization N) Λ'}
    (hinl : φ.comp (Λ.unitizationInl N) = ψ.comp (Λ.unitizationInl N))
    (hinr : ∀ x : I, φ (x : Unitization R I) = ψ x) : φ = ψ := by
  ext x
  have h (a : R) : φ (inl a) = ψ (inl a) := by simpa using DFunLike.congr_fun hinl a
  rw [← inl_fst_add_inr_snd_eq x, map_add, map_add, h, hinr]

end PreLambdaStructure

/-! ### Morphisms -/

/-- A morphism of nonunital pre-λ algebras over `R`: an `R`-linear multiplicative map commuting with
every `λⁿ`. -/
structure NonUnitalPreLambdaHom (R : Type*) {I J : Type*} [CommRing R] [NonUnitalCommRing I]
    [Module R I] [NonUnitalCommRing J] [Module R J] (N : NonUnitalPreLambdaStructure I)
    (N' : NonUnitalPreLambdaStructure J) extends I →ₙₐ[R] J where
  map_lambda' (n : ℕ) (x : I) : toFun (N.lambda n x) = N'.lambda n (toFun x)

namespace NonUnitalPreLambdaHom

variable {N : NonUnitalPreLambdaStructure I} {N' : NonUnitalPreLambdaStructure J}
  {N'' : NonUnitalPreLambdaStructure K}

instance : FunLike (NonUnitalPreLambdaHom R N N') I J where
  coe f := f.toNonUnitalAlgHom
  coe_injective f g h := by
    obtain ⟨f, _⟩ := f
    obtain ⟨g, _⟩ := g
    congr
    exact DFunLike.coe_injective h

instance : NonUnitalAlgHomClass (NonUnitalPreLambdaHom R N N') R I J where
  map_add f := map_add f.toNonUnitalAlgHom
  map_zero f := map_zero f.toNonUnitalAlgHom
  map_mul f := map_mul f.toNonUnitalAlgHom
  map_smulₛₗ f := map_smul f.toNonUnitalAlgHom

@[simp]
theorem coe_toNonUnitalAlgHom (f : NonUnitalPreLambdaHom R N N') : ⇑f.toNonUnitalAlgHom = f :=
  (rfl)

@[simp]
theorem coe_mk (f : I →ₙₐ[R] J) (h) : ⇑(⟨f, h⟩ : NonUnitalPreLambdaHom R N N') = f :=
  (rfl)

@[ext]
theorem ext {f g : NonUnitalPreLambdaHom R N N'} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext _ _ h

@[simp]
theorem map_lambda (f : NonUnitalPreLambdaHom R N N') (n : ℕ) (x : I) :
    f (N.lambda n x) = N'.lambda n (f x) :=
  f.map_lambda' n x

variable (R N) in
/-- The identity morphism. -/
protected def id : NonUnitalPreLambdaHom R N N where
  __ := NonUnitalAlgHom.id R I
  map_lambda' _ _ := rfl

@[simp]
theorem coe_id : ⇑(NonUnitalPreLambdaHom.id R N) = id :=
  (rfl)

/-- The composite of two morphisms. -/
def comp (g : NonUnitalPreLambdaHom R N' N'') (f : NonUnitalPreLambdaHom R N N') :
    NonUnitalPreLambdaHom R N N'' where
  __ := g.toNonUnitalAlgHom.comp f.toNonUnitalAlgHom
  map_lambda' n x := by simp

@[simp]
theorem coe_comp (g : NonUnitalPreLambdaHom R N' N'') (f : NonUnitalPreLambdaHom R N N') :
    ⇑(g.comp f) = g ∘ f :=
  (rfl)

variable [IsScalarTower R I I] [SMulCommClass R I I] [IsScalarTower R J J] [SMulCommClass R J J]
variable (Λ : PreLambdaStructure R)

/-- The morphism of unitizations `a + x ↦ a + f x` induced by a morphism `f`. -/
def unitizationMap (f : NonUnitalPreLambdaHom R N N') :
    PreLambdaHom (Λ.unitization N) (Λ.unitization N') where
  __ := (Unitization.map f.toNonUnitalAlgHom : Unitization R I →+* Unitization R J)
  map_lambda' n x := Unitization.ext (by simp) (by simp [PreLambdaStructure.snd_unitization_lambda])

@[simp]
theorem coe_unitizationMap (f : NonUnitalPreLambdaHom R N N') :
    ⇑(f.unitizationMap Λ) = Unitization.map f.toNonUnitalAlgHom :=
  (rfl)

@[simp]
theorem unitizationMap_id :
    (NonUnitalPreLambdaHom.id R N).unitizationMap Λ = PreLambdaHom.id (Λ.unitization N) :=
  PreLambdaHom.ext fun x => by ext <;> simp

theorem unitizationMap_comp [IsScalarTower R K K] [SMulCommClass R K K]
    (g : NonUnitalPreLambdaHom R N' N'') (f : NonUnitalPreLambdaHom R N N') :
    (g.comp f).unitizationMap Λ = (g.unitizationMap Λ).comp (f.unitizationMap Λ) :=
  PreLambdaHom.ext fun x => by ext <;> simp

end NonUnitalPreLambdaHom

/-! ### Adams operations -/

namespace NonUnitalPreLambdaStructure

variable (N : NonUnitalPreLambdaStructure I)

/-- The `n`th **Adams operation** of a nonunital pre-λ ring `I`: the Newton polynomial of index `n`
in the λ-operations, which has no constant term. It is defined in the unitization of `I` over `ℤ`,
and computes the Adams operations of every unitization
(`TauCeti.PreLambdaStructure.unitization_adams`). -/
def adams (n : ℕ) : I →+ I :=
  (sndHom ℤ ℤ I).toAddMonoidHom.comp
    ((((PreLambdaStructure.binomial ℤ).unitization N).adams n).comp
      (inrHom ℤ ℤ I).toAddMonoidHom)

end NonUnitalPreLambdaStructure

namespace PreLambdaStructure

variable [IsScalarTower R I I] [SMulCommClass R I I]
variable (Λ : PreLambdaStructure R) (N : NonUnitalPreLambdaStructure I)

@[simp]
theorem unitization_adams_inl (n : ℕ) (a : R) :
    (Λ.unitization N).adams n (inl a) = inl (Λ.adams n a) := by
  rw [← unitizationInl_apply, ← unitizationInl_apply, PreLambdaHom.map_adams]

@[simp]
theorem unitization_adams_inr (n : ℕ) (x : I) :
    (Λ.unitization N).adams n (x : Unitization R I) = (N.adams n x : Unitization R I) := by
  -- both sides are the Newton polynomial in the `λʳ x`, computed over `ℤ` and over `R`
  have h : (Λ.unitization N).adams n (x : Unitization R I) =
      mapScalars ℤ R I (((binomial ℤ).unitization N).adams n (x : Unitization ℤ I)) := by
    have hφ := MvPolynomial.comp_aeval_apply_int (mapScalars ℤ R I).toRingHom
      (fun r => ((binomial ℤ).unitization N).lambda (r + 1) x) (lambdaAdamsPoly n)
    rw [adams_eq_aeval_lambdaAdamsPoly, adams_eq_aeval_lambdaAdamsPoly]
    simpa [unitization_lambda_inr, Function.comp_def] using hφ.symm
  have hfst : (((binomial ℤ).unitization N).adams n (x : Unitization ℤ I)).fst = 0 := by
    rw [← unitizationFst_apply (binomial ℤ) N, PreLambdaHom.map_adams, unitizationFst_apply,
      fst_inr, map_zero]
  rw [h, ← inr_snd_of_fst_eq_zero hfst, mapScalars_inr]
  -- `N.adams n x` is by definition the `I`-component of the Adams operation over `ℤ`
  rfl

/-- The Adams operations on the unitization are componentwise: `ψⁿ (a + x) = ψⁿ a + ψⁿ x`. -/
theorem unitization_adams (n : ℕ) (x : Unitization R I) :
    (Λ.unitization N).adams n x = inl (Λ.adams n x.fst) + inr (N.adams n x.snd) := by
  conv_lhs => rw [← inl_fst_add_inr_snd_eq x]
  rw [map_add, unitization_adams_inl, unitization_adams_inr]

end PreLambdaStructure

namespace NonUnitalPreLambdaStructure

variable (N : NonUnitalPreLambdaStructure I)

@[simp]
theorem adams_zero : N.adams 0 = 0 := by
  ext x
  exact inr_injective (R := ℤ) (by
    simp [← (PreLambdaStructure.binomial ℤ).unitization_adams_inr N])

@[simp]
theorem adams_one : N.adams 1 = AddMonoidHom.id I := by
  ext x
  exact inr_injective (R := ℤ) (by
    simp [← (PreLambdaStructure.binomial ℤ).unitization_adams_inr N])

/-- Morphisms of nonunital pre-λ algebras commute with Adams operations. -/
@[simp]
theorem _root_.TauCeti.NonUnitalPreLambdaHom.map_adams {N : NonUnitalPreLambdaStructure I}
    {N' : NonUnitalPreLambdaStructure J} (f : NonUnitalPreLambdaHom R N N') (n : ℕ) (x : I) :
    f (N.adams n x) = N'.adams n (f x) := by
  let g : NonUnitalPreLambdaHom ℤ N N' :=
    { toFun := f
      map_smul' := map_zsmul f
      map_zero' := map_zero f
      map_add' := map_add f
      map_mul' := map_mul f
      map_lambda' := f.map_lambda }
  have h := (g.unitizationMap (PreLambdaStructure.binomial ℤ)).map_adams n (x : Unitization ℤ I)
  simp only [NonUnitalPreLambdaHom.coe_unitizationMap, map_inr,
    PreLambdaStructure.unitization_adams_inr] at h
  exact inr_injective h

/-! ### Nonunital λ-algebras -/

variable [IsScalarTower R I I] [SMulCommClass R I I] (Λ : PreLambdaStructure R)

/-- A nonunital pre-λ structure on an `R`-algebra `I` makes `I` a **nonunital λ-algebra** over the
λ-ring `R` if the unitization `R ⊕ I` is a special λ-ring. Then `R` is special as well
(`TauCeti.NonUnitalPreLambdaStructure.IsSpecialOver.isSpecial`). -/
def IsSpecialOver : Prop :=
  (Λ.unitization N).IsSpecial

variable {N Λ}

theorem isSpecialOver_iff_unitization : N.IsSpecialOver Λ ↔ (Λ.unitization N).IsSpecial :=
  Iff.rfl

/-- The base of a nonunital λ-algebra is special. -/
theorem IsSpecialOver.isSpecial (h : N.IsSpecialOver Λ) : Λ.IsSpecial :=
  (isSpecialOver_iff_unitization.1 h).of_surjective (Λ.unitizationFst N) fun a => ⟨inl a, by simp⟩

/-- The zero ring is a nonunital λ-algebra over every special λ-ring. -/
theorem isSpecialOver_iff_of_subsingleton [Subsingleton I] : N.IsSpecialOver Λ ↔ Λ.IsSpecial :=
  ⟨IsSpecialOver.isSpecial, fun h => isSpecialOver_iff_unitization.2 <|
    h.of_injective (Λ.unitizationFst N) fun _ _ hxy =>
      Unitization.ext (by simpa using hxy) (Subsingleton.elim _ _)⟩

/-- **The identities of a nonunital λ-algebra**: `I` is a nonunital λ-algebra over `R` exactly when
`R` is special, the operations on `a • x` and on `x * y` are the universal products, and those on
`λᵐ x` are the universal iterations. Here `λ_t` is the total operation of the unitization. -/
theorem isSpecialOver_iff_totalSeries : N.IsSpecialOver Λ ↔ Λ.IsSpecial ∧
    (∀ (a : R) (x : I), (Λ.unitization N).totalSeries (inr (a • x)) =
      ((Λ.unitization N).totalSeries (inl a)).lambdaProduct
        ((Λ.unitization N).totalSeries (inr x))) ∧
    (∀ x y : I, (Λ.unitization N).totalSeries (inr (x * y)) =
      ((Λ.unitization N).totalSeries (inr x)).lambdaProduct
        ((Λ.unitization N).totalSeries (inr y))) ∧
    ∀ m, m ≠ 0 → ∀ x : I, (Λ.unitization N).totalSeries (inr (N.lambda m x)) =
      ((Λ.unitization N).totalSeries (inr x)).lambdaIteration m := by
  refine ⟨fun h => ⟨h.isSpecial, fun a x => ?_, fun x y => ?_, fun m hm x => ?_⟩,
    fun ⟨hΛ, hsmul, hmul, hlam⟩ => ?_⟩
  · rw [← inl_mul_inr, (isSpecialOver_iff_unitization.1 h).totalSeries_mul]
  · rw [inr_mul, (isSpecialOver_iff_unitization.1 h).totalSeries_mul]
  · rw [← Λ.unitization_lambda_inr N hm, (isSpecialOver_iff_unitization.1 h).totalSeries_lambda]
  have hinl (a : R) : (Λ.unitization N).totalSeries (inl a) =
      PowerSeries.map (inlRingHom R I) (Λ.totalSeries a) :=
    ((Λ.unitizationInl N).map_totalSeries a).symm
  refine isSpecialOver_iff_unitization.2 <| PreLambdaStructure.isSpecial_of_closure_of_totalSeries
    addSubgroupClosure_range_inl_union_range_inr ?_ ?_
  · rintro _ (⟨a, rfl⟩ | ⟨x, rfl⟩) _ (⟨b, rfl⟩ | ⟨y, rfl⟩)
    · rw [← inl_mul, hinl, hinl, hinl, hΛ.totalSeries_mul, map_lambdaProduct]
    · rw [inl_mul_inr, hsmul]
    · rw [inr_mul_inl, hsmul, lambdaProduct_comm]
    · rw [← inr_mul, hmul]
  · rintro _ (⟨a, rfl⟩ | ⟨x, rfl⟩) m
    · rw [Λ.unitization_lambda_inl, hinl, hinl, hΛ.totalSeries_lambda, map_lambdaIteration]
    · rcases eq_or_ne m 0 with rfl | hm
      · rw [PreLambdaStructure.lambda_zero, lambdaIteration_zero, ← inl_one, hinl,
          hΛ.isLine_one.totalSeries_eq]
        simp
      · rw [Λ.unitization_lambda_inr N hm, hlam m hm]

/-- The Adams operations of a nonunital λ-algebra are multiplicative: `ψⁿ (x y) = ψⁿ x ψⁿ y`. -/
theorem IsSpecialOver.adams_mul (h : N.IsSpecialOver Λ) (n : ℕ) (x y : I) :
    N.adams n (x * y) = N.adams n x * N.adams n y :=
  inr_injective (R := R) <| by
    simpa [← inr_mul] using
      (isSpecialOver_iff_unitization.1 h).adams_mul n (x : Unitization R I) y

/-- The Adams operations of a nonunital λ-algebra over `R` are semilinear along those of `R`:
`ψⁿ (a • x) = ψⁿ a • ψⁿ x`. -/
theorem IsSpecialOver.adams_smul (h : N.IsSpecialOver Λ) (n : ℕ) (a : R) (x : I) :
    N.adams n (a • x) = Λ.adams n a • N.adams n x :=
  inr_injective (R := R) <| by
    simpa [inl_mul_inr, -inr_smul] using
      (isSpecialOver_iff_unitization.1 h).adams_mul n (inl a) (x : Unitization R I)

/-- **Composition of Adams operations** in a nonunital λ-algebra: `ψⁿ (ψᵐ x) = ψⁿᵐ x`. -/
theorem IsSpecialOver.adams_adams (h : N.IsSpecialOver Λ) (n m : ℕ) (x : I) :
    N.adams n (N.adams m x) = N.adams (n * m) x :=
  inr_injective (R := R) <| by
    simpa using (isSpecialOver_iff_unitization.1 h).adams_adams n m (x : Unitization R I)

/-- **Restriction of scalars**: a nonunital λ-algebra over `S` is one over every special λ-ring `R`
with a morphism `R → S`. -/
theorem IsSpecialOver.restrictScalars [Algebra R S] [Module S I] [IsScalarTower S I I]
    [SMulCommClass S I I] [IsScalarTower R S I] {Λ' : PreLambdaStructure S}
    (h : N.IsSpecialOver Λ') (hΛ : Λ.IsSpecial)
    (hmap : ∀ n a, algebraMap R S (Λ.lambda n a) = Λ'.lambda n (algebraMap R S a)) :
    N.IsSpecialOver Λ := by
  let g : PreLambdaHom (Λ.unitization N) (Λ'.unitization N) :=
    { __ := (mapScalars R S I : Unitization R I →+* Unitization S I)
      map_lambda' := fun n x => Unitization.ext (by simp [hmap])
        (by simp [PreLambdaStructure.snd_unitization_lambda, ← hmap]) }
  refine isSpecialOver_iff_unitization.2 <| (PreLambdaStructure.isSpecial_prod_iff.2
    ⟨hΛ, isSpecialOver_iff_unitization.1 h⟩).of_injective
      ((Λ.unitizationFst N).prod g) fun x y hxy => ?_
  rw [PreLambdaHom.prod_apply, PreLambdaHom.prod_apply, Prod.mk.injEq] at hxy
  exact eq_of_fst_eq_of_mapScalars_eq hxy.1 hxy.2

end NonUnitalPreLambdaStructure

end TauCeti
