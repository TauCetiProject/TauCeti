/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Derivation.Lie
public import TauCeti.RingTheory.Kaehler.DeRham.LieDerivative
import Mathlib.LinearAlgebra.ExteriorAlgebra.BaseChange
import Mathlib.RingTheory.Kaehler.TensorProduct
import TauCeti.LinearAlgebra.CliffordAlgebra.Contraction
import TauCeti.LinearAlgebra.CliffordAlgebra.Functoriality

/-!
# Pullback discrepancy homotopy for algebraic de Rham Lie derivatives

Let `R → S → T` be a tower of commutative rings (or more generally `f : S →ₐ[R] T` an `R`-algebra
homomorphism), and let `δS : Derivation k S S` and `δT : Derivation k T T` be `k`-derivations
satisfying the Kähler lift conditions over `R` whose discrepancy
`s ↦ algebraMap S T (δS s) - δT (algebraMap S T s)` agrees with an `R`-derivation
`Δ : Derivation R S T` (for instance, `Derivation.Compatible.pullbackDiscrepancy P Q h` for two
compatible lifts `P : Derivation.couple k R S` and `Q : Derivation.couple k R T` of the same base
derivation).

Extending `Δ.liftKaehlerDifferential` to a `T`-linear functional on `T ⊗[S] Ω[S⁄R]`, contracting
on `ExteriorAlgebra T (T ⊗[S] Ω[S⁄R])`, and pushing forward along
`ExteriorAlgebra.map (KaehlerDifferential.mapBaseChange R S T)` produces an `R`-linear degree-`-1`
twisted derivation `Δ.pullbackContract : ExteriorAlgebra S Ω[S⁄R] →ₗ[R] ExteriorAlgebra T Ω[T⁄R]`
satisfying the Katz–Oda pullback discrepancy homotopy:

```
map f (L_{δS} x) - L_{δT} (map f x) = d_T (K x) + K (d_S x).
```

## Main definitions

* `Derivation.pullbackContract`: degree-`-1` contraction operator
  `ExteriorAlgebra S Ω[S⁄R] →ₗ[R] ExteriorAlgebra T Ω[T⁄R]` associated to an `R`-derivation
  `Δ : Derivation R S T`.
* `Derivation.pullbackContractOfAlgHom`: explicit contraction homotopy associated to an arbitrary
  `R`-algebra homomorphism `f : S →ₐ[R] T` and compatible lifts `P, Q` of the same base derivation.

## Main results

* `TauCeti.KaehlerDeRham.map_involute`: `KaehlerDeRham.map f` commutes with
  `CliffordAlgebra.involute`.
* `Derivation.pullbackContract_algebraMap`: `Δ.pullbackContract` vanishes on functions.
* `Derivation.pullbackContract_ι_D`: `Δ.pullbackContract` sends `d s` to `Δ s`.
* `Derivation.pullbackContract_involute`: `Δ.pullbackContract` anticommutes with `involute`.
* `Derivation.pullbackContract_mul`: twisted Leibniz rule for `Δ.pullbackContract`.
* `Derivation.map_deRhamLieDeriv_sub_eq_extDeriv_pullbackContract_add`: general pullback
  discrepancy homotopy for plain derivations with discrepancy `Δ`.
* `Derivation.Compatible.map_deRhamLieDeriv_sub_eq_extDeriv_pullbackContract_add`: specialization
  to compatible lifts `P, Q` of the same base derivation along `IsScalarTower.toAlgHom R S T`.
* `Derivation.map_deRhamLieDeriv_sub_of_algHom`: explicit pullback discrepancy homotopy for an
  arbitrary `R`-algebra homomorphism `f : S →ₐ[R] T`.

## References

* N. M. Katz and T. Oda, *On the differentiation of de Rham cohomology classes with respect to
  parameters*, J. Math. Kyoto Univ. **8** (1968), 199–213, §3.
* N. M. Katz, *Algebraic solutions of differential equations (`p`-curvature and the Hodge
  filtration)*, Invent. Math. **18** (1972), 1–118, (3.4.1.2)–(3.4.2.3).
-/

public section

open CliffordAlgebra TensorProduct TauCeti.KaehlerDeRham
open scoped KaehlerDifferential

namespace TauCeti.KaehlerDeRham

/-- `TauCeti.KaehlerDeRham.map f` commutes with `CliffordAlgebra.involute`. -/
@[simp]
theorem map_involute {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] (f : S →ₐ[R] T) (x : ExteriorAlgebra S Ω[S⁄R]) :
    TauCeti.KaehlerDeRham.map f (involute (Q := (0 : QuadraticForm S Ω[S⁄R])) x) =
      involute (Q := (0 : QuadraticForm T Ω[T⁄R])) (TauCeti.KaehlerDeRham.map f x) := by
  induction x using TauCeti.KaehlerDeRham.inductionOn with
  | algebraMap s =>
    have h : (involute (Q := (0 : QuadraticForm S Ω[S⁄R])))
        (algebraMap S (ExteriorAlgebra S Ω[S⁄R]) s) =
        algebraMap S (ExteriorAlgebra S Ω[S⁄R]) s := involute.commutes s
    rw [h]
    simp
  | ι_D s => simp
  | mul x y ihx ihy => simp [map_mul, ihx, ihy]
  | add x y ihx ihy => simp [map_add, ihx, ihy]

end TauCeti.KaehlerDeRham

namespace Derivation

section PullbackContract

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
  [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T]

private noncomputable def baseChangeExterior :
    ExteriorAlgebra S Ω[S⁄R] →ₐ[R] ExteriorAlgebra T (T ⊗[S] Ω[S⁄R]) :=
  ((ExteriorAlgebra.baseChangeEquiv S Ω[S⁄R] T).toAlgHom.restrictScalars R).comp
    ((Algebra.TensorProduct.includeRight (R := S) (A := T) (B := ExteriorAlgebra S Ω[S⁄R]))
      |>.restrictScalars R)

private theorem baseChangeExterior_algebraMap (s : S) :
    baseChangeExterior (R := R) (S := S) (T := T)
        (algebraMap S (ExteriorAlgebra S Ω[S⁄R]) s) =
      algebraMap T (ExteriorAlgebra T (T ⊗[S] Ω[S⁄R])) (algebraMap S T s) := by
  change ExteriorAlgebra.baseChangeEquiv S Ω[S⁄R] T
      ((1 : T) ⊗ₜ[S] algebraMap S (ExteriorAlgebra S Ω[S⁄R]) s) = _
  rw [Algebra.algebraMap_eq_smul_one, tmul_smul, smul_tmul', Algebra.smul_def, mul_one,
    ← Algebra.TensorProduct.algebraMap_apply, IsScalarTower.algebraMap_apply S T,
    AlgEquiv.commutes]

private theorem baseChangeExterior_ι (ω : Ω[S⁄R]) :
    baseChangeExterior (R := R) (S := S) (T := T) (ExteriorAlgebra.ι S ω) =
      ExteriorAlgebra.ι T ((1 : T) ⊗ₜ[S] ω) :=
  ExteriorAlgebra.baseChangeEquiv_apply S Ω[S⁄R] T 1 ω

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

/-- Given a tower `R → S → T` and an `R`-derivation `Δ : Derivation R S T`, `Δ.pullbackContract`
is the degree-`-1` contraction operator
`ExteriorAlgebra S Ω[S⁄R] →ₗ[R] ExteriorAlgebra T Ω[T⁄R]`. -/
noncomputable def pullbackContract (Δ : Derivation R S T) :
    ExteriorAlgebra S Ω[S⁄R] →ₗ[R] ExteriorAlgebra T Ω[T⁄R] :=
  let φ : Module.Dual T (T ⊗[S] Ω[S⁄R]) := LinearMap.liftBaseChange T Δ.liftKaehlerDifferential
  (ExteriorAlgebra.map (KaehlerDifferential.mapBaseChange R S T)).toLinearMap.restrictScalars R ∘ₗ
    ((contractLeft (Q := (0 : QuadraticForm T (T ⊗[S] Ω[S⁄R]))) φ).restrictScalars R ∘ₗ
      (baseChangeExterior (R := R) (S := S) (T := T)).toLinearMap)

/-- `Δ.pullbackContract` vanishes on functions (`0`-forms). -/
@[simp]
theorem pullbackContract_algebraMap (Δ : Derivation R S T) (s : S) :
    Δ.pullbackContract (algebraMap S (ExteriorAlgebra S Ω[S⁄R]) s) = 0 := by
  simp [pullbackContract, baseChangeExterior_algebraMap]

/-- `Δ.pullbackContract` evaluates an exact one-form `d s` to `Δ s`. -/
@[simp]
theorem pullbackContract_ι_D (Δ : Derivation R S T) (s : S) :
    Δ.pullbackContract (ExteriorAlgebra.ι S (KaehlerDifferential.D R S s)) =
      algebraMap T (ExteriorAlgebra T Ω[T⁄R]) (Δ s) := by
  simp [pullbackContract, baseChangeExterior_ι]

/-- `Δ.pullbackContract` anticommutes with `CliffordAlgebra.involute`. -/
theorem pullbackContract_involute (Δ : Derivation R S T) (x : ExteriorAlgebra S Ω[S⁄R]) :
    involute (Q := (0 : QuadraticForm T Ω[T⁄R])) (Δ.pullbackContract x) =
      -Δ.pullbackContract (involute (Q := (0 : QuadraticForm S Ω[S⁄R])) x) := by
  simp only [pullbackContract, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    LinearMap.coe_restrictScalars, baseChangeExterior_involute, ← ExteriorAlgebra.map_involute,
    involute_contractLeft, map_neg]

/-- **Twisted Leibniz rule for `Δ.pullbackContract`**:
`K (x * y) = K x * map f y + involute (map f x) * K y`. -/
theorem pullbackContract_mul (Δ : Derivation R S T) (x y : ExteriorAlgebra S Ω[S⁄R]) :
    Δ.pullbackContract (x * y) =
      Δ.pullbackContract x * TauCeti.KaehlerDeRham.map (IsScalarTower.toAlgHom R S T) y +
        involute (Q := (0 : QuadraticForm T Ω[T⁄R]))
            (TauCeti.KaehlerDeRham.map (IsScalarTower.toAlgHom R S T) x) *
          Δ.pullbackContract y := by
  simp only [pullbackContract, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    LinearMap.coe_restrictScalars, map_mul, contractLeft_mul, map_add,
    mapBaseChangeExterior_comp_baseChangeExterior, ExteriorAlgebra.map_involute]

end PullbackContract

section PullbackHomotopy

variable {k R S T : Type*} [CommRing k] [CommRing R] [CommRing S] [CommRing T]
  [Algebra k S] [Algebra R S]
  [Algebra k T] [Algebra R T] [Algebra S T] [IsScalarTower R S T]

/-- **Pullback discrepancy homotopy** ([KO68, §3], [Kat72, (3.4.1.2)–(3.4.2.3)]): for a tower
`R → S → T`, `k`-derivations `δS : Derivation k S S` and `δT : Derivation k T T` satisfying the
Kähler lift conditions over `R`, and an `R`-derivation `Δ : Derivation R S T` equal to their
discrepancy `s ↦ algebraMap S T (δS s) - δT (algebraMap S T s)`,
`map (toAlgHom R S T) (L_{δS} x) - L_{δT} (map (toAlgHom R S T) x) = d_T (K x) + K (d_S x)`
on `ExteriorAlgebra S Ω[S⁄R]`, where `K = Δ.pullbackContract`. -/
theorem map_deRhamLieDeriv_sub_eq_extDeriv_pullbackContract_add
    {δS : Derivation k S S} {δT : Derivation k T T}
    (hS : ∀ r : R, KaehlerDifferential.D R S (δS (algebraMap R S r)) = 0)
    (hT : ∀ r : R, KaehlerDifferential.D R T (δT (algebraMap R T r)) = 0)
    (Δ : Derivation R S T) (hΔ : ∀ s : S, Δ s = algebraMap S T (δS s) - δT (algebraMap S T s))
    (x : ExteriorAlgebra S Ω[S⁄R]) :
    TauCeti.KaehlerDeRham.map (IsScalarTower.toAlgHom R S T) (δS.deRhamLieDeriv hS x) -
      δT.deRhamLieDeriv hT (TauCeti.KaehlerDeRham.map (IsScalarTower.toAlgHom R S T) x) =
    extDeriv R T (Δ.pullbackContract x) + Δ.pullbackContract (extDeriv R S x) := by
  set f := IsScalarTower.toAlgHom R S T
  induction x using TauCeti.KaehlerDeRham.inductionOn with
  | algebraMap s =>
    simp [f, hΔ, map_sub]
  | ι_D s =>
    simp only [f, deRhamLieDeriv_ι, TauCeti.KaehlerDeRham.map_ι, pullbackContract_ι_D,
      extDeriv_algebraMap, extDeriv_ι_D, map_zero, add_zero, hΔ, map_sub]
    rw [kaehlerLieDeriv_D, KaehlerDifferential.mapSemilinear_D, KaehlerDifferential.mapSemilinear_D,
      kaehlerLieDeriv_D]
    rfl
  | mul x y ihx ihy =>
    simp only [deRhamLieDeriv_mul, map_add, map_mul, pullbackContract_mul, extDeriv_mul,
      extDeriv_involute, TauCeti.KaehlerDeRham.map_involute, pullbackContract_involute]
    have hmapd : ∀ z,
        TauCeti.KaehlerDeRham.map f (extDeriv R S z) =
          extDeriv R T (TauCeti.KaehlerDeRham.map f z) :=
      fun z ↦ ((TauCeti.KaehlerDeRham.map f).map_d z).symm
    rw [hmapd x, hmapd y]
    have h1 :
        TauCeti.KaehlerDeRham.map f (δS.deRhamLieDeriv hS x) * TauCeti.KaehlerDeRham.map f y -
          δT.deRhamLieDeriv hT (TauCeti.KaehlerDeRham.map f x) * TauCeti.KaehlerDeRham.map f y =
        (extDeriv R T (Δ.pullbackContract x) + Δ.pullbackContract (extDeriv R S x)) *
          TauCeti.KaehlerDeRham.map f y := by
      rw [← sub_mul, ihx]
    have h2 :
        TauCeti.KaehlerDeRham.map f x * TauCeti.KaehlerDeRham.map f (δS.deRhamLieDeriv hS y) -
          TauCeti.KaehlerDeRham.map f x * δT.deRhamLieDeriv hT (TauCeti.KaehlerDeRham.map f y) =
        TauCeti.KaehlerDeRham.map f x *
          (extDeriv R T (Δ.pullbackContract y) + Δ.pullbackContract (extDeriv R S y)) := by
      rw [← mul_sub, ihy]
    have hadd :
        (TauCeti.KaehlerDeRham.map f (δS.deRhamLieDeriv hS x) * TauCeti.KaehlerDeRham.map f y +
          TauCeti.KaehlerDeRham.map f x * TauCeti.KaehlerDeRham.map f (δS.deRhamLieDeriv hS y)) -
        (δT.deRhamLieDeriv hT (TauCeti.KaehlerDeRham.map f x) * TauCeti.KaehlerDeRham.map f y +
          TauCeti.KaehlerDeRham.map f x * δT.deRhamLieDeriv hT (TauCeti.KaehlerDeRham.map f y)) =
        (extDeriv R T (Δ.pullbackContract x) + Δ.pullbackContract (extDeriv R S x)) *
            TauCeti.KaehlerDeRham.map f y +
          TauCeti.KaehlerDeRham.map f x *
            (extDeriv R T (Δ.pullbackContract y) + Δ.pullbackContract (extDeriv R S y)) := by
      rw [← h1, ← h2]
      abel
    rw [hadd]
    simp only [add_mul, mul_add, neg_mul, involute_involute]
    abel
  | add x y ihx ihy =>
    simp only [map_add]
    rw [← sub_add_sub_comm, ihx, ihy]
    abel

end PullbackHomotopy

section Compatible

variable {k R S T : Type*} [CommRing k] [CommRing R] [CommRing S] [CommRing T]
  [Algebra k R] [Algebra k S] [Algebra R S] [IsScalarTower k R S]
  [Algebra k T] [Algebra R T] [Algebra S T] [IsScalarTower R S T] [IsScalarTower k R T]

/-- Pullback discrepancy homotopy for compatible lifts `P : Derivation.couple k R S` and
`Q : Derivation.couple k R T` of the same base derivation (`P.val.2 = Q.val.2`). -/
theorem Compatible.map_deRhamLieDeriv_sub_eq_extDeriv_pullbackContract_add
    (P : Derivation.couple k R S) (Q : Derivation.couple k R T) (h : P.val.2 = Q.val.2)
    (x : ExteriorAlgebra S Ω[S⁄R]) :
    TauCeti.KaehlerDeRham.map (IsScalarTower.toAlgHom R S T)
        (P.val.1.deRhamLieDeriv (Compatible.D_apply_algebraMap_eq_zero P) x) -
      Q.val.1.deRhamLieDeriv (Compatible.D_apply_algebraMap_eq_zero Q)
        (TauCeti.KaehlerDeRham.map (IsScalarTower.toAlgHom R S T) x) =
    extDeriv R T ((Compatible.pullbackDiscrepancy P Q h).pullbackContract x) +
      (Compatible.pullbackDiscrepancy P Q h).pullbackContract (extDeriv R S x) :=
  Derivation.map_deRhamLieDeriv_sub_eq_extDeriv_pullbackContract_add
    (Compatible.D_apply_algebraMap_eq_zero P) (Compatible.D_apply_algebraMap_eq_zero Q)
    (Compatible.pullbackDiscrepancy P Q h) (Compatible.pullbackDiscrepancy_apply P Q h) x

end Compatible

section AlgHom

variable {k R S T : Type*} [CommRing k] [CommRing R] [CommRing S] [CommRing T]
  [Algebra k R] [Algebra k S] [Algebra R S] [IsScalarTower k R S]
  [Algebra k T] [Algebra R T] [IsScalarTower k R T]

/-- Explicit contraction homotopy associated to an arbitrary `R`-algebra homomorphism
`f : S →ₐ[R] T` and compatible lifts `P, Q` of the same base derivation (`P.val.2 = Q.val.2`). -/
noncomputable def pullbackContractOfAlgHom (f : S →ₐ[R] T) (P : Derivation.couple k R S)
    (Q : Derivation.couple k R T) (h : P.val.2 = Q.val.2) :
    ExteriorAlgebra S Ω[S⁄R] →ₗ[R] ExteriorAlgebra T Ω[T⁄R] :=
  let _ : Algebra S T := f.toRingHom.toAlgebra
  have _ : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq fun r ↦ (f.commutes r).symm
  (Compatible.pullbackDiscrepancy P Q h).pullbackContract

/-- For an arbitrary `R`-algebra homomorphism `f : S →ₐ[R] T` and compatible lifts `P, Q` of the
same base derivation (`P.val.2 = Q.val.2`), `pullbackContractOfAlgHom f P Q h` satisfies the
pullback discrepancy homotopy
`map f (L_P x) - L_Q (map f x) = d_T (K x) + K (d_S x)`. -/
theorem map_deRhamLieDeriv_sub_of_algHom (f : S →ₐ[R] T) (P : Derivation.couple k R S)
    (Q : Derivation.couple k R T) (h : P.val.2 = Q.val.2) (x : ExteriorAlgebra S Ω[S⁄R]) :
    TauCeti.KaehlerDeRham.map f
        (P.val.1.deRhamLieDeriv (Compatible.D_apply_algebraMap_eq_zero P) x) -
      Q.val.1.deRhamLieDeriv (Compatible.D_apply_algebraMap_eq_zero Q)
        (TauCeti.KaehlerDeRham.map f x) =
    extDeriv R T (pullbackContractOfAlgHom f P Q h x) +
      pullbackContractOfAlgHom f P Q h (extDeriv R S x) := by
  let _ : Algebra S T := f.toRingHom.toAlgebra
  have _ : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq fun r ↦ (f.commutes r).symm
  have hf : IsScalarTower.toAlgHom R S T = f := AlgHom.ext fun _ ↦ rfl
  dsimp only [pullbackContractOfAlgHom]
  simpa only [hf] using
    Compatible.map_deRhamLieDeriv_sub_eq_extDeriv_pullbackContract_add P Q h x

end AlgHom

end Derivation
