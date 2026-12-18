/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Kaehler.DeRham.LieDerivative
import Mathlib.RingTheory.Kaehler.TensorProduct
import TauCeti.LinearAlgebra.CliffordAlgebra.Contraction
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction

/-!
# Pullback discrepancy homotopy for algebraic de Rham Lie derivatives

Let `k → R → S → T` be a tower of commutative rings (or more generally `f : S →ₐ[R] T` an
`R`-algebra homomorphism), and let `P : Derivation.couple k R S` and `Q : Derivation.couple k R T`
be compatible lifts of the same base derivation (`P.val.2 = Q.val.2`).

Arbitrary lifts `P` and `Q` need not intertwine along `S → T`; their discrepancy
`Δ(s) = algebraMap S T (P.val.1 s) - Q.val.1 (algebraMap S T s)` is an `R`-derivation `S → T`.
Extending `Δ.liftKaehlerDifferential` to a `T`-linear functional on `T ⊗[S] Ω[S⁄R]`, contracting
on `ExteriorAlgebra T (T ⊗[S] Ω[S⁄R])`, and pushing forward along
`ExteriorAlgebra.map (KaehlerDifferential.mapBaseChange R S T)` produces an `R`-linear degree-`-1`
twisted derivation `pullbackContract Δ : ExteriorAlgebra S Ω[S⁄R] →ₗ[R] ExteriorAlgebra T Ω[T⁄R]`
satisfying the pullback discrepancy homotopy:

```
map f (L_P x) - L_Q (map f x) = d_T (K x) + K (d_S x).
```

## Main definitions

* `TauCeti.KaehlerDeRham.pullbackContract`: degree-`-1` contraction operator
  `ExteriorAlgebra S Ω[S⁄R] →ₗ[R] ExteriorAlgebra T Ω[T⁄R]` associated to an `R`-derivation
  `Δ : Derivation R S T`.
* `Derivation.Compatible.pullbackDiscrepancy`: the `R`-derivation
  `s ↦ algebraMap S T (P.val.1 s) - Q.val.1 (algebraMap S T s)` for two lifts of the same base
  derivation.

## Main results

* `TauCeti.KaehlerDeRham.pullbackContract_algebraMap`: `pullbackContract` vanishes on functions.
* `TauCeti.KaehlerDeRham.pullbackContract_ι_D`: `pullbackContract` sends `d s` to `Δ s`.
* `TauCeti.KaehlerDeRham.pullbackContract_mul`: twisted Leibniz rule for `pullbackContract`.
* `Derivation.map_deRhamLieDeriv_sub_eq_extDeriv_pullbackContract_add`: the pullback discrepancy
  homotopy along `IsScalarTower.toAlgHom R S T`.
* `Derivation.exists_pullback_homotopy_of_algHom`: existence of the pullback discrepancy homotopy
  for an arbitrary `R`-algebra homomorphism `f : S →ₐ[R] T`.
-/

public section

open CliffordAlgebra TensorProduct TauCeti.KaehlerDeRham
open scoped KaehlerDifferential

namespace TauCeti.KaehlerDeRham

section PullbackContract

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
  [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T]

private noncomputable def baseChangeExterior :
    ExteriorAlgebra S Ω[S⁄R] →ₐ[R] ExteriorAlgebra T (T ⊗[S] Ω[S⁄R]) :=
  letI : Algebra S (ExteriorAlgebra T (T ⊗[S] Ω[S⁄R])) :=
    Algebra.compHom (ExteriorAlgebra T (T ⊗[S] Ω[S⁄R])) (algebraMap S T)
  let g : Ω[S⁄R] →ₗ[S] ExteriorAlgebra T (T ⊗[S] Ω[S⁄R]) :=
    { toFun := fun ω ↦ ExteriorAlgebra.ι T ((1 : T) ⊗ₜ[S] ω)
      map_add' := fun ω₁ ω₂ ↦ by rw [tmul_add, map_add]
      map_smul' := fun s ω ↦ by
        change ExteriorAlgebra.ι T ((1 : T) ⊗ₜ[S] (s • ω)) =
          algebraMap S T s • ExteriorAlgebra.ι T ((1 : T) ⊗ₜ[S] ω)
        rw [← LinearMap.map_smul, smul_tmul', smul_eq_mul, mul_one, ← smul_tmul,
          Algebra.smul_def, mul_one] }
  let φ := ExteriorAlgebra.lift S ⟨g, fun ω ↦ by simp [g]⟩
  { toRingHom := φ.toRingHom
    commutes' := fun r ↦ by
      change φ (algebraMap S (ExteriorAlgebra S Ω[S⁄R]) (algebraMap R S r)) =
        algebraMap R (ExteriorAlgebra T (T ⊗[S] Ω[S⁄R])) r
      rw [φ.commutes]
      change algebraMap T (ExteriorAlgebra T (T ⊗[S] Ω[S⁄R])) (algebraMap S T (algebraMap R S r)) =
        algebraMap R (ExteriorAlgebra T (T ⊗[S] Ω[S⁄R])) r
      rw [← IsScalarTower.algebraMap_apply R S T, ← IsScalarTower.algebraMap_apply R T] }

private theorem baseChangeExterior_algebraMap (s : S) :
    baseChangeExterior (R := R) (S := S) (T := T)
        (algebraMap S (ExteriorAlgebra S Ω[S⁄R]) s) =
      algebraMap T (ExteriorAlgebra T (T ⊗[S] Ω[S⁄R])) (algebraMap S T s) := by
  let : Algebra S (ExteriorAlgebra T (T ⊗[S] Ω[S⁄R])) :=
    Algebra.compHom (ExteriorAlgebra T (T ⊗[S] Ω[S⁄R])) (algebraMap S T)
  exact AlgHom.commutes (ExteriorAlgebra.lift S _) s

private theorem baseChangeExterior_ι (ω : Ω[S⁄R]) :
    baseChangeExterior (R := R) (S := S) (T := T) (ExteriorAlgebra.ι S ω) =
      ExteriorAlgebra.ι T ((1 : T) ⊗ₜ[S] ω) := by
  let : Algebra S (ExteriorAlgebra T (T ⊗[S] Ω[S⁄R])) :=
    Algebra.compHom (ExteriorAlgebra T (T ⊗[S] Ω[S⁄R])) (algebraMap S T)
  exact ExteriorAlgebra.lift_ι_apply _ _ _ ω

private theorem mapBaseChangeExterior_comp_baseChangeExterior
    (x : ExteriorAlgebra S Ω[S⁄R]) :
    ExteriorAlgebra.map (KaehlerDifferential.mapBaseChange R S T)
        (baseChangeExterior (R := R) (S := S) (T := T) x) =
      TauCeti.KaehlerDeRham.map (IsScalarTower.toAlgHom R S T) x := by
  induction x using TauCeti.KaehlerDeRham.inductionOn with
  | algebraMap s =>
    simp [baseChangeExterior_algebraMap]
  | ι_D s =>
    simp only [baseChangeExterior_ι, ExteriorAlgebra.map_apply_ι,
      KaehlerDifferential.mapBaseChange_tmul, one_smul, TauCeti.KaehlerDeRham.map_ι]
    rw [KaehlerDifferential.map_D, KaehlerDifferential.mapSemilinear_D]
    rfl
  | mul x y ihx ihy =>
    simp [map_mul, ihx, ihy]
  | add x y ihx ihy =>
    simp [map_add, ihx, ihy]

private theorem baseChangeExterior_involute (x : ExteriorAlgebra S Ω[S⁄R]) :
    baseChangeExterior (R := R) (S := S) (T := T)
        (involute (Q := (0 : QuadraticForm S Ω[S⁄R])) x) =
      involute (Q := (0 : QuadraticForm T (T ⊗[S] Ω[S⁄R])))
        (baseChangeExterior (R := R) (S := S) (T := T) x) := by
  induction x using TauCeti.KaehlerDeRham.inductionOn with
  | algebraMap s =>
    have h : (involute (Q := (0 : QuadraticForm S Ω[S⁄R])))
        (algebraMap S (ExteriorAlgebra S Ω[S⁄R]) s) =
        algebraMap S (ExteriorAlgebra S Ω[S⁄R]) s := involute.commutes s
    rw [h]
    simp [baseChangeExterior_algebraMap]
  | ι_D s => simp [baseChangeExterior_ι]
  | mul x y ihx ihy => simp [map_mul, ihx, ihy]
  | add x y ihx ihy => simp [map_add, ihx, ihy]

private theorem mapBaseChangeExterior_involute (y : ExteriorAlgebra T (T ⊗[S] Ω[S⁄R])) :
    ExteriorAlgebra.map (KaehlerDifferential.mapBaseChange R S T)
        (involute (Q := (0 : QuadraticForm T (T ⊗[S] Ω[S⁄R]))) y) =
      involute (Q := (0 : QuadraticForm T Ω[T⁄R]))
        (ExteriorAlgebra.map (KaehlerDifferential.mapBaseChange R S T) y) := by
  induction y using CliffordAlgebra.induction with
  | algebraMap t => simp
  | ι v => simp
  | mul a b iha ihb => simp [map_mul, iha, ihb]
  | add a b iha ihb => simp [map_add, iha, ihb]

/-- Given a tower `R → S → T` and an `R`-derivation `Δ : Derivation R S T`, `pullbackContract Δ`
is the degree-`-1` contraction operator
`ExteriorAlgebra S Ω[S⁄R] →ₗ[R] ExteriorAlgebra T Ω[T⁄R]`. -/
noncomputable def pullbackContract (Δ : Derivation R S T) :
    ExteriorAlgebra S Ω[S⁄R] →ₗ[R] ExteriorAlgebra T Ω[T⁄R] :=
  let φ : Module.Dual T (T ⊗[S] Ω[S⁄R]) := LinearMap.liftBaseChange T Δ.liftKaehlerDifferential
  (ExteriorAlgebra.map (KaehlerDifferential.mapBaseChange R S T)).toLinearMap.restrictScalars R ∘ₗ
    ((contractLeft (Q := (0 : QuadraticForm T (T ⊗[S] Ω[S⁄R]))) φ).restrictScalars R ∘ₗ
      (baseChangeExterior (R := R) (S := S) (T := T)).toLinearMap)

/-- `pullbackContract` vanishes on functions (`0`-forms). -/
@[simp]
theorem pullbackContract_algebraMap (Δ : Derivation R S T) (s : S) :
    pullbackContract Δ (algebraMap S (ExteriorAlgebra S Ω[S⁄R]) s) = 0 := by
  simp [pullbackContract, baseChangeExterior_algebraMap]

/-- `pullbackContract` evaluates an exact one-form `d s` to `Δ s`. -/
@[simp]
theorem pullbackContract_ι_D (Δ : Derivation R S T) (s : S) :
    pullbackContract Δ (ExteriorAlgebra.ι S (KaehlerDifferential.D R S s)) =
      algebraMap T (ExteriorAlgebra T Ω[T⁄R]) (Δ s) := by
  simp [pullbackContract, baseChangeExterior_ι]

/-- **Twisted Leibniz rule for `pullbackContract`**:
`K (x * y) = K x * map f y + involute (map f x) * K y`. -/
theorem pullbackContract_mul (Δ : Derivation R S T) (x y : ExteriorAlgebra S Ω[S⁄R]) :
    pullbackContract Δ (x * y) =
      pullbackContract Δ x * TauCeti.KaehlerDeRham.map (IsScalarTower.toAlgHom R S T) y +
        involute (Q := (0 : QuadraticForm T Ω[T⁄R]))
            (TauCeti.KaehlerDeRham.map (IsScalarTower.toAlgHom R S T) x) *
          pullbackContract Δ y := by
  simp only [pullbackContract, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    LinearMap.coe_restrictScalars, map_mul, contractLeft_mul, map_add,
    mapBaseChangeExterior_comp_baseChangeExterior, mapBaseChangeExterior_involute]

end PullbackContract

end TauCeti.KaehlerDeRham

namespace Derivation

section PullbackHomotopy

variable {k R S T : Type*} [CommRing k] [CommRing R] [CommRing S] [CommRing T]
  [Algebra k R] [Algebra k S] [Algebra R S] [IsScalarTower k R S]
  [Algebra k T] [Algebra R T] [Algebra S T] [IsScalarTower R S T] [IsScalarTower k R T]

/-- For a tower `k → R → S → T` and compatible lifts `P : Derivation.couple k R S`,
`Q : Derivation.couple k R T` of the same base derivation (`P.val.2 = Q.val.2`), the discrepancy
`s ↦ algebraMap S T (P.val.1 s) - Q.val.1 (algebraMap S T s)` is an `R`-derivation `S → T`. -/
def Compatible.pullbackDiscrepancy (P : Derivation.couple k R S)
    (Q : Derivation.couple k R T) (h : P.val.2 = Q.val.2) :
    Derivation R S T where
  toFun s := algebraMap S T (P.val.1 s) - Q.val.1 (algebraMap S T s)
  map_add' s₁ s₂ := by
    simp only [map_add]
    abel
  map_smul' r s := by
    simp only [RingHom.id_apply, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply R S T,
      P.val.1.leibniz, Q.val.1.leibniz, map_add, Algebra.algebraMap_self]
    have hP : P.val.1 (algebraMap R S r) = algebraMap R S (P.val.2 r) := Compatible.apply P r
    have hQ : Q.val.1 (algebraMap R T r) = algebraMap R T (Q.val.2 r) := Compatible.apply Q r
    rw [hP, hQ, ← IsScalarTower.algebraMap_apply R S T, h]
    ring
  map_one_eq_zero' := by simp
  leibniz' s₁ s₂ := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, P.val.1.leibniz, Q.val.1.leibniz, map_add,
      smul_eq_mul, Algebra.smul_def]
    ring

/-- Evaluation of `Compatible.pullbackDiscrepancy` on `s : S`. -/
@[simp]
theorem Compatible.pullbackDiscrepancy_apply (P : Derivation.couple k R S)
    (Q : Derivation.couple k R T) (h : P.val.2 = Q.val.2) (s : S) :
    Compatible.pullbackDiscrepancy P Q h s =
      algebraMap S T (P.val.1 s) - Q.val.1 (algebraMap S T s) :=
  (rfl)

/-- **Pullback discrepancy homotopy**: for a tower `k → R → S → T` and compatible lifts
`P : Derivation.couple k R S`, `Q : Derivation.couple k R T` of the same base derivation
(`P.val.2 = Q.val.2`),
`map (toAlgHom R S T) (L_P x) - L_Q (map (toAlgHom R S T) x) = d_T (K x) + K (d_S x)`
on `ExteriorAlgebra S Ω[S⁄R]`, where `K = pullbackContract (pullbackDiscrepancy P Q h)`. -/
theorem map_deRhamLieDeriv_sub_eq_extDeriv_pullbackContract_add
    (P : Derivation.couple k R S) (Q : Derivation.couple k R T) (h : P.val.2 = Q.val.2)
    (x : ExteriorAlgebra S Ω[S⁄R]) :
    TauCeti.KaehlerDeRham.map (IsScalarTower.toAlgHom R S T)
        (P.val.1.deRhamLieDeriv (Compatible.D_apply_algebraMap_eq_zero P) x) -
      Q.val.1.deRhamLieDeriv (Compatible.D_apply_algebraMap_eq_zero Q)
        (TauCeti.KaehlerDeRham.map (IsScalarTower.toAlgHom R S T) x) =
    extDeriv R T (pullbackContract (Compatible.pullbackDiscrepancy P Q h) x) +
      pullbackContract (Compatible.pullbackDiscrepancy P Q h) (extDeriv R S x) := by
  set f := IsScalarTower.toAlgHom R S T
  set K := pullbackContract (Compatible.pullbackDiscrepancy P Q h)
  induction x using TauCeti.KaehlerDeRham.inductionOn with
  | algebraMap s =>
    simp [f, K, map_sub]
  | ι_D s =>
    simp only [f, K, deRhamLieDeriv_ι, TauCeti.KaehlerDeRham.map_ι, pullbackContract_ι_D,
      extDeriv_algebraMap, extDeriv_ι_D, map_zero, add_zero,
      Compatible.pullbackDiscrepancy_apply, map_sub]
    rw [kaehlerLieDeriv_D, KaehlerDifferential.mapSemilinear_D, KaehlerDifferential.mapSemilinear_D,
      kaehlerLieDeriv_D]
    rfl
  | mul x y ihx ihy =>
    have hKmul : ∀ a b,
        K (a * b) =
          K a * TauCeti.KaehlerDeRham.map f b +
            involute (Q := (0 : QuadraticForm T Ω[T⁄R])) (TauCeti.KaehlerDeRham.map f a) * K b :=
      pullbackContract_mul _
    simp only [deRhamLieDeriv_mul, map_add, map_mul, hKmul, extDeriv_mul, extDeriv_involute]
    have hmapd : ∀ z,
        TauCeti.KaehlerDeRham.map f (extDeriv R S z) =
          extDeriv R T (TauCeti.KaehlerDeRham.map f z) :=
      fun z ↦ ((TauCeti.KaehlerDeRham.map f).map_d z).symm
    have hinv :
        TauCeti.KaehlerDeRham.map f (involute (Q := (0 : QuadraticForm S Ω[S⁄R])) x) =
          involute (Q := (0 : QuadraticForm T Ω[T⁄R])) (TauCeti.KaehlerDeRham.map f x) := by
      rw [← mapBaseChangeExterior_comp_baseChangeExterior, baseChangeExterior_involute,
        mapBaseChangeExterior_involute, mapBaseChangeExterior_comp_baseChangeExterior]
    rw [hinv, hmapd x, hmapd y]
    have h1 :
        TauCeti.KaehlerDeRham.map f
            (P.val.1.deRhamLieDeriv (Compatible.D_apply_algebraMap_eq_zero P) x) *
          TauCeti.KaehlerDeRham.map f y -
          Q.val.1.deRhamLieDeriv (Compatible.D_apply_algebraMap_eq_zero Q)
            (TauCeti.KaehlerDeRham.map f x) *
          TauCeti.KaehlerDeRham.map f y =
        (extDeriv R T (K x) + K (extDeriv R S x)) * TauCeti.KaehlerDeRham.map f y := by
      rw [← sub_mul, ihx]
    have h2 :
        TauCeti.KaehlerDeRham.map f x *
          TauCeti.KaehlerDeRham.map f
            (P.val.1.deRhamLieDeriv (Compatible.D_apply_algebraMap_eq_zero P) y) -
          TauCeti.KaehlerDeRham.map f x *
          Q.val.1.deRhamLieDeriv (Compatible.D_apply_algebraMap_eq_zero Q)
            (TauCeti.KaehlerDeRham.map f y) =
        TauCeti.KaehlerDeRham.map f x * (extDeriv R T (K y) + K (extDeriv R S y)) := by
      rw [← mul_sub, ihy]
    have hadd :
        (TauCeti.KaehlerDeRham.map f
            (P.val.1.deRhamLieDeriv (Compatible.D_apply_algebraMap_eq_zero P) x) *
          TauCeti.KaehlerDeRham.map f y +
          TauCeti.KaehlerDeRham.map f x *
          TauCeti.KaehlerDeRham.map f
            (P.val.1.deRhamLieDeriv (Compatible.D_apply_algebraMap_eq_zero P) y)) -
        (Q.val.1.deRhamLieDeriv (Compatible.D_apply_algebraMap_eq_zero Q)
            (TauCeti.KaehlerDeRham.map f x) *
          TauCeti.KaehlerDeRham.map f y +
          TauCeti.KaehlerDeRham.map f x *
          Q.val.1.deRhamLieDeriv (Compatible.D_apply_algebraMap_eq_zero Q)
            (TauCeti.KaehlerDeRham.map f y)) =
        (extDeriv R T (K x) + K (extDeriv R S x)) * TauCeti.KaehlerDeRham.map f y +
          TauCeti.KaehlerDeRham.map f x * (extDeriv R T (K y) + K (extDeriv R S y)) := by
      rw [← h1, ← h2]
      abel
    rw [hadd]
    have hKinv :
        involute (Q := (0 : QuadraticForm T Ω[T⁄R])) (K x) =
          -K (involute (Q := (0 : QuadraticForm S Ω[S⁄R])) x) := by
      change involute (Q := (0 : QuadraticForm T Ω[T⁄R]))
          (ExteriorAlgebra.map (KaehlerDifferential.mapBaseChange R S T)
            (contractLeft (Q := (0 : QuadraticForm T (T ⊗[S] Ω[S⁄R]))) _
              (baseChangeExterior (R := R) (S := S) (T := T) x))) =
        -(ExteriorAlgebra.map (KaehlerDifferential.mapBaseChange R S T)
          (contractLeft (Q := (0 : QuadraticForm T (T ⊗[S] Ω[S⁄R]))) _
            (baseChangeExterior (R := R) (S := S) (T := T)
              (involute (Q := (0 : QuadraticForm S Ω[S⁄R])) x))))
      rw [baseChangeExterior_involute, ← mapBaseChangeExterior_involute,
        involute_contractLeft, map_neg]
    simp only [hKinv, add_mul, mul_add, neg_mul, involute_involute]
    abel
  | add x y ihx ihy =>
    simp only [map_add]
    rw [← sub_add_sub_comm, ihx, ihy]
    abel

end PullbackHomotopy

section AlgHom

variable {k R S T : Type*} [CommRing k] [CommRing R] [CommRing S] [CommRing T]
  [Algebra k R] [Algebra k S] [Algebra R S] [IsScalarTower k R S]
  [Algebra k T] [Algebra R T] [IsScalarTower k R T]

/-- For an arbitrary `R`-algebra homomorphism `f : S →ₐ[R] T` and compatible lifts `P, Q` of the
same base derivation (`P.val.2 = Q.val.2`), there exists an `R`-linear homotopy
`K : ExteriorAlgebra S Ω[S⁄R] →ₗ[R] ExteriorAlgebra T Ω[T⁄R]` such that
`map f (L_P x) - L_Q (map f x) = d_T (K x) + K (d_S x)` for all `x`. -/
theorem exists_pullback_homotopy_of_algHom (f : S →ₐ[R] T) (P : Derivation.couple k R S)
    (Q : Derivation.couple k R T) (h : P.val.2 = Q.val.2) :
    ∃ K : ExteriorAlgebra S Ω[S⁄R] →ₗ[R] ExteriorAlgebra T Ω[T⁄R],
      ∀ x : ExteriorAlgebra S Ω[S⁄R],
        TauCeti.KaehlerDeRham.map f
            (P.val.1.deRhamLieDeriv (Compatible.D_apply_algebraMap_eq_zero P) x) -
          Q.val.1.deRhamLieDeriv (Compatible.D_apply_algebraMap_eq_zero Q)
            (TauCeti.KaehlerDeRham.map f x) =
        extDeriv R T (K x) + K (extDeriv R S x) := by
  let _ : Algebra S T := f.toRingHom.toAlgebra
  have _ : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq fun r ↦ (f.commutes r).symm
  have hf : IsScalarTower.toAlgHom R S T = f := AlgHom.ext fun _ ↦ rfl
  refine ⟨pullbackContract (Compatible.pullbackDiscrepancy P Q h), fun x ↦ ?_⟩
  simpa only [hf] using map_deRhamLieDeriv_sub_eq_extDeriv_pullbackContract_add P Q h x

end AlgHom

end Derivation
