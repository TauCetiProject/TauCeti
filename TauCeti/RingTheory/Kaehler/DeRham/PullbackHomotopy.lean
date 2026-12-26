/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Kaehler.TensorProduct
public import TauCeti.LinearAlgebra.ExteriorAlgebra.BaseChange
public import TauCeti.RingTheory.Derivation.Lie
public import TauCeti.RingTheory.Kaehler.DeRham.LieDerivative
import TauCeti.Algebra.Algebra.Hom
import TauCeti.Algebra.Algebra.Tower
import TauCeti.LinearAlgebra.CliffordAlgebra.Contraction
import TauCeti.LinearAlgebra.CliffordAlgebra.Functoriality
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
import TauCeti.LinearAlgebra.ExteriorPower.Basic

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
  `Δ : Derivation R S T`, sending `0`-forms to `0` and `1`-forms `ι S ω` to
  `Δ.liftKaehlerDifferential ω`.
* `AlgHom.pullbackContract`: explicit contraction homotopy associated to an arbitrary `R`-algebra
  homomorphism `f : S →ₐ[R] T` and compatible lifts `P, Q` of the same base derivation.

## Main results

* `TauCeti.KaehlerDeRham.map_mapBaseChange_baseChangeHom`: factors `TauCeti.KaehlerDeRham.map`
  through `ExteriorAlgebra.baseChangeHom` and `KaehlerDifferential.mapBaseChange`.
* `Derivation.pullbackContract_algebraMap`, `Derivation.pullbackContract_ι`,
  `Derivation.pullbackContract_ι_D`, `Derivation.involute_pullbackContract`,
  `Derivation.pullbackContract_mul`: characteristic evaluation, parity, and twisted Leibniz rules
  for `Δ.pullbackContract`.
* `Derivation.pullbackContract_smul`, `Derivation.pullbackContract_mem_exteriorPower`:
  semilinearity along `S → T`, and the degree shift `Ω^{n+1} → Ω^n`.
* `Derivation.pullbackContract_zero`, `Derivation.pullbackContract_add`,
  `Derivation.pullbackContract_neg`, `Derivation.pullbackContract_sub`,
  `Derivation.pullbackContract_smul_derivation`: `T`-linearity in `Δ`.
* `Derivation.pullbackContract_eq_contractLeft`: for `T = S`, `Δ.pullbackContract` is the interior
  product with `Δ.liftKaehlerDifferential`.
* `Derivation.map_pullbackContract`, `Derivation.pullbackContract_map`: functoriality of
  `Δ.pullbackContract` along `TauCeti.KaehlerDeRham.map`, in the target and in the source.
* `Derivation.map_deRhamLieDeriv_sub_eq_extDeriv_pullbackContract_add`: general pullback
  discrepancy homotopy for plain derivations with discrepancy `Δ`.
* `Derivation.Compatible.map_deRhamLieDeriv_sub_eq_extDeriv_pullbackContract_add`: specialization
  to compatible lifts `P, Q` of the same base derivation along `IsScalarTower.toAlgHom R S T`.
* `AlgHom.pullbackContract_toAlgHom`: identifies `(IsScalarTower.toAlgHom R S T).pullbackContract`
  with `(Derivation.Compatible.pullbackDiscrepancy P Q h).pullbackContract`.
* `AlgHom.pullbackContract_algebraMap`, `AlgHom.pullbackContract_ι_D`,
  `AlgHom.involute_pullbackContract`, `AlgHom.pullbackContract_mul`,
  `AlgHom.pullbackContract_smul`, `AlgHom.pullbackContract_mem_exteriorPower`,
  `AlgHom.pullbackContract_id`, `AlgHom.pullbackContract_comp`,
  `AlgHom.map_deRhamLieDeriv_sub_eq_extDeriv_pullbackContract_add`: evaluation API, parity,
  semilinearity, degree shift, identity and composition laws, and explicit pullback discrepancy
  homotopy for an arbitrary `R`-algebra homomorphism `f : S →ₐ[R] T`.

## References

* N. M. Katz and T. Oda, *On the differentiation of de Rham cohomology classes with respect to
  parameters*, J. Math. Kyoto Univ. **8** (1968), 199–213, §3.
* N. M. Katz, *Algebraic solutions of differential equations (`p`-curvature and the Hodge
  filtration)*, Invent. Math. **18** (1972), 1–118, (3.4.1.2)–(3.4.2.3).
-/

public section

open CliffordAlgebra TensorProduct TauCeti.KaehlerDeRham
open scoped KaehlerDifferential

namespace Derivation

section PullbackContract

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
  [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T]

/-- For a tower `R → S → T`, pushing forward along `KaehlerDifferential.mapBaseChange R S T`
after `ExteriorAlgebra.baseChangeHom S T Ω[S⁄R]` equals
`TauCeti.KaehlerDeRham.map (IsScalarTower.toAlgHom R S T)`. -/
theorem _root_.TauCeti.KaehlerDeRham.map_mapBaseChange_baseChangeHom
    (x : ExteriorAlgebra S Ω[S⁄R]) :
    ExteriorAlgebra.map (KaehlerDifferential.mapBaseChange R S T)
        (ExteriorAlgebra.baseChangeHom S T Ω[S⁄R] x) =
      TauCeti.KaehlerDeRham.map (IsScalarTower.toAlgHom R S T) x := by
  induction x using TauCeti.KaehlerDeRham.inductionOn with
  | algebraMap s =>
    rw [ExteriorAlgebra.baseChangeHom_algebraMap]
    simp
  | ι_D s =>
    simp only [ExteriorAlgebra.baseChangeHom_ι, ExteriorAlgebra.map_apply_ι,
      KaehlerDifferential.mapBaseChange_tmul, one_smul, TauCeti.KaehlerDeRham.map_ι,
      KaehlerDifferential.map_D, KaehlerDifferential.mapSemilinear_D,
      IsScalarTower.coe_toAlgHom']
  | mul x y ihx ihy => simp [map_mul, ihx, ihy]
  | add x y ihx ihy => simp [map_add, ihx, ihy]

/-- Given a tower `R → S → T` and an `R`-derivation `Δ : Derivation R S T`, `Δ.pullbackContract`
is the `R`-linear degree-`-1` contraction operator
`ExteriorAlgebra S Ω[S⁄R] →ₗ[R] ExteriorAlgebra T Ω[T⁄R]` obtained by extending
`Δ.liftKaehlerDifferential` to `T ⊗[S] Ω[S⁄R]`, contracting on `ExteriorAlgebra T (T ⊗[S] Ω[S⁄R])`,
and pushing forward along `KaehlerDifferential.mapBaseChange R S T`. It vanishes on `0`-forms,
maps `ι S ω` to `Δ.liftKaehlerDifferential ω`, and obeys the twisted Leibniz rule with
`TauCeti.KaehlerDeRham.map (IsScalarTower.toAlgHom R S T)`. -/
noncomputable def pullbackContract (Δ : Derivation R S T) :
    ExteriorAlgebra S Ω[S⁄R] →ₗ[R] ExteriorAlgebra T Ω[T⁄R] :=
  let φ : Module.Dual T (T ⊗[S] Ω[S⁄R]) := LinearMap.liftBaseChange T Δ.liftKaehlerDifferential
  (ExteriorAlgebra.map (KaehlerDifferential.mapBaseChange R S T)).toLinearMap.restrictScalars R ∘ₗ
    ((contractLeft (Q := (0 : QuadraticForm T (T ⊗[S] Ω[S⁄R]))) φ).restrictScalars R ∘ₗ
      ((ExteriorAlgebra.baseChangeHom S T Ω[S⁄R]).restrictScalars R).toLinearMap)

private theorem pullbackContract_apply (Δ : Derivation R S T) (x : ExteriorAlgebra S Ω[S⁄R]) :
    Δ.pullbackContract x =
      ExteriorAlgebra.map (KaehlerDifferential.mapBaseChange R S T)
        (contractLeft (Q := (0 : QuadraticForm T (T ⊗[S] Ω[S⁄R])))
          (LinearMap.liftBaseChange T Δ.liftKaehlerDifferential)
          (ExteriorAlgebra.baseChangeHom S T Ω[S⁄R] x)) :=
  rfl

/-- `Δ.pullbackContract` vanishes on functions (`0`-forms). -/
@[simp]
theorem pullbackContract_algebraMap (Δ : Derivation R S T) (s : S) :
    Δ.pullbackContract (algebraMap S (ExteriorAlgebra S Ω[S⁄R]) s) = 0 := by
  rw [pullbackContract_apply, ExteriorAlgebra.baseChangeHom_algebraMap,
    contractLeft_algebraMap, map_zero]

/-- `Δ.pullbackContract` evaluates a one-form `ι S ω` to `Δ.liftKaehlerDifferential ω`. -/
@[simp]
theorem pullbackContract_ι (Δ : Derivation R S T) (ω : Ω[S⁄R]) :
    Δ.pullbackContract (ExteriorAlgebra.ι S ω) =
      algebraMap T (ExteriorAlgebra T Ω[T⁄R]) (Δ.liftKaehlerDifferential ω) := by
  rw [pullbackContract_apply]
  simp

/-- `Δ.pullbackContract` evaluates an exact one-form `d s` to `Δ s`. -/
theorem pullbackContract_ι_D (Δ : Derivation R S T) (s : S) :
    Δ.pullbackContract (ExteriorAlgebra.ι S (KaehlerDifferential.D R S s)) =
      algebraMap T (ExteriorAlgebra T Ω[T⁄R]) (Δ s) := by
  simp

/-- `Δ.pullbackContract` anticommutes with `CliffordAlgebra.involute`. -/
@[simp]
theorem involute_pullbackContract (Δ : Derivation R S T) (x : ExteriorAlgebra S Ω[S⁄R]) :
    involute (Q := (0 : QuadraticForm T Ω[T⁄R])) (Δ.pullbackContract x) =
      -Δ.pullbackContract (involute (Q := (0 : QuadraticForm S Ω[S⁄R])) x) := by
  rw [pullbackContract_apply, pullbackContract_apply, ExteriorAlgebra.baseChangeHom_involute,
    ← ExteriorAlgebra.map_involute, involute_contractLeft, map_neg]

/-- **Twisted Leibniz rule for `Δ.pullbackContract`**:
`K (x * y) = K x * map f y + involute (map f x) * K y`. -/
theorem pullbackContract_mul (Δ : Derivation R S T) (x y : ExteriorAlgebra S Ω[S⁄R]) :
    Δ.pullbackContract (x * y) =
      Δ.pullbackContract x * TauCeti.KaehlerDeRham.map (IsScalarTower.toAlgHom R S T) y +
        involute (Q := (0 : QuadraticForm T Ω[T⁄R]))
            (TauCeti.KaehlerDeRham.map (IsScalarTower.toAlgHom R S T) x) *
          Δ.pullbackContract y := by
  simp only [pullbackContract_apply, map_mul, contractLeft_mul, map_add,
    TauCeti.KaehlerDeRham.map_mapBaseChange_baseChangeHom, ExteriorAlgebra.map_involute]

/-- `Δ.pullbackContract` is semilinear along `S → T`. -/
@[simp]
theorem pullbackContract_smul (Δ : Derivation R S T) (s : S) (x : ExteriorAlgebra S Ω[S⁄R]) :
    Δ.pullbackContract (s • x) = algebraMap S T s • Δ.pullbackContract x := by
  rw [Algebra.smul_def, pullbackContract_mul, pullbackContract_algebraMap, zero_mul, zero_add,
    TauCeti.KaehlerDeRham.map_algebraMap, AlgHom.commutes, IsScalarTower.coe_toAlgHom',
    ← Algebra.smul_def]

/-- `Δ.pullbackContract` lowers the exterior degree by one. -/
theorem pullbackContract_mem_exteriorPower (Δ : Derivation R S T) {n : ℕ}
    {x : ExteriorAlgebra S Ω[S⁄R]} (hx : x ∈ ⋀[S]^(n + 1) Ω[S⁄R]) :
    Δ.pullbackContract x ∈ ⋀[T]^n Ω[T⁄R] := by
  rw [pullbackContract_apply]
  exact LinearMap.exteriorAlgebra_map_mem_exteriorPower _
    (TauCeti.ExteriorAlgebra.contractLeft_mem_exteriorPower _
      (ExteriorAlgebra.baseChangeHom_mem_exteriorPower T hx))

/-- The zero derivation has zero contraction operator. -/
@[simp]
theorem pullbackContract_zero : (0 : Derivation R S T).pullbackContract = 0 := by
  ext x
  induction x using TauCeti.KaehlerDeRham.inductionOn with
  | algebraMap s => simp
  | ι_D s => rw [pullbackContract_ι_D]; simp
  | mul x y ihx ihy => simp_all [pullbackContract_mul]
  | add x y ihx ihy => rw [map_add, ihx, ihy, map_add]

/-- `pullbackContract` is additive in the derivation. -/
theorem pullbackContract_add (Δ₁ Δ₂ : Derivation R S T) :
    (Δ₁ + Δ₂).pullbackContract = Δ₁.pullbackContract + Δ₂.pullbackContract := by
  ext x
  rw [LinearMap.add_apply]
  induction x using TauCeti.KaehlerDeRham.inductionOn with
  | algebraMap s => simp
  | ι_D s => simp only [pullbackContract_ι_D, _root_.add_apply, map_add]
  | mul x y ihx ihy =>
    simp only [pullbackContract_mul, ihx, ihy, add_mul, mul_add]
    abel
  | add x y ihx ihy =>
    simp only [map_add, ihx, ihy]
    abel

/-- `pullbackContract` is `T`-linear in the derivation. -/
theorem pullbackContract_smul_derivation (t : T) (Δ : Derivation R S T)
    (x : ExteriorAlgebra S Ω[S⁄R]) :
    (t • Δ).pullbackContract x = t • Δ.pullbackContract x := by
  induction x using TauCeti.KaehlerDeRham.inductionOn with
  | algebraMap s => simp
  | ι_D s =>
    simp only [pullbackContract_ι_D, _root_.smul_apply, smul_eq_mul, map_mul, Algebra.smul_def]
  | mul x y ihx ihy =>
    simp only [pullbackContract_mul, ihx, ihy, smul_add, smul_mul_assoc, mul_smul_comm]
  | add x y ihx ihy => simp only [map_add, ihx, ihy, smul_add]

/-- `pullbackContract` respects negation of the derivation. -/
theorem pullbackContract_neg (Δ : Derivation R S T) :
    (-Δ).pullbackContract = -Δ.pullbackContract :=
  eq_neg_of_add_eq_zero_left <| by
    rw [← pullbackContract_add, neg_add_cancel, pullbackContract_zero]

/-- `pullbackContract` respects subtraction of derivations. -/
theorem pullbackContract_sub (Δ₁ Δ₂ : Derivation R S T) :
    (Δ₁ - Δ₂).pullbackContract = Δ₁.pullbackContract - Δ₂.pullbackContract := by
  rw [sub_eq_add_neg, pullbackContract_add, pullbackContract_neg, ← sub_eq_add_neg]

/-- For a derivation of `S` into itself, `Δ.pullbackContract` is the interior product with
`Δ.liftKaehlerDifferential`. -/
theorem pullbackContract_eq_contractLeft (Δ : Derivation R S S) (x : ExteriorAlgebra S Ω[S⁄R]) :
    Δ.pullbackContract x =
      contractLeft (Q := (0 : QuadraticForm S Ω[S⁄R])) Δ.liftKaehlerDifferential x := by
  have hid (y : ExteriorAlgebra S Ω[S⁄R]) :
      TauCeti.KaehlerDeRham.map (IsScalarTower.toAlgHom R S S) y = y := by
    rw [TauCeti.IsScalarTower.toAlgHom_self, TauCeti.KaehlerDeRham.map_id,
      TauCeti.DGAlgHom.id_apply]
  induction x using TauCeti.KaehlerDeRham.inductionOn with
  | algebraMap s => rw [pullbackContract_algebraMap, contractLeft_algebraMap]
  | ι_D s => simp
  | mul x y ihx ihy => rw [pullbackContract_mul, contractLeft_mul, hid, hid, ihx, ihy]
  | add x y ihx ihy => rw [map_add, map_add, ihx, ihy]

end PullbackContract

section Functoriality

variable {R S T U : Type*} [CommRing R] [CommRing S] [CommRing T] [CommRing U]
  [Algebra R S] [Algebra R T] [Algebra R U] [Algebra S T] [Algebra S U] [Algebra T U]
  [IsScalarTower R S T] [IsScalarTower R S U] [IsScalarTower R T U] [IsScalarTower S T U]

/-- **Functoriality in the target.** For a tower `R → S → T → U`, pushing the contraction with
`Δ : Derivation R S T` forward along `T → U` gives the contraction with the composite derivation
`s ↦ algebraMap T U (Δ s)`. -/
theorem map_pullbackContract (Δ : Derivation R S T) (Δ' : Derivation R S U)
    (h : ∀ s, Δ' s = algebraMap T U (Δ s)) (x : ExteriorAlgebra S Ω[S⁄R]) :
    TauCeti.KaehlerDeRham.map (IsScalarTower.toAlgHom R T U) (Δ.pullbackContract x) =
      Δ'.pullbackContract x := by
  induction x using TauCeti.KaehlerDeRham.inductionOn with
  | algebraMap s => rw [pullbackContract_algebraMap, pullbackContract_algebraMap, map_zero]
  | ι_D s =>
    rw [pullbackContract_ι_D, pullbackContract_ι_D, TauCeti.KaehlerDeRham.map_algebraMap, h,
      IsScalarTower.coe_toAlgHom']
  | mul x y ihx ihy =>
    simp only [pullbackContract_mul, map_add, map_mul, TauCeti.KaehlerDeRham.map_involute,
      TauCeti.KaehlerDeRham.map_toAlgHom_map_toAlgHom, ihx, ihy]
  | add x y ihx ihy => simp only [map_add, ihx, ihy]

/-- **Functoriality in the source.** For a tower `R → S → T → U`, pulling the contraction with
`Δ : Derivation R T U` back along `S → T` gives the contraction with the restricted derivation
`s ↦ Δ (algebraMap S T s)`. -/
theorem pullbackContract_map (Δ : Derivation R T U) (Δ' : Derivation R S U)
    (h : ∀ s, Δ' s = Δ (algebraMap S T s)) (x : ExteriorAlgebra S Ω[S⁄R]) :
    Δ.pullbackContract (TauCeti.KaehlerDeRham.map (IsScalarTower.toAlgHom R S T) x) =
      Δ'.pullbackContract x := by
  induction x using TauCeti.KaehlerDeRham.inductionOn with
  | algebraMap s =>
    rw [TauCeti.KaehlerDeRham.map_algebraMap, pullbackContract_algebraMap,
      pullbackContract_algebraMap]
  | ι_D s =>
    rw [TauCeti.KaehlerDeRham.map_ι, KaehlerDifferential.mapSemilinear_D, pullbackContract_ι_D,
      pullbackContract_ι_D, h, IsScalarTower.coe_toAlgHom']
  | mul x y ihx ihy =>
    simp only [pullbackContract_mul, map_mul, TauCeti.KaehlerDeRham.map_toAlgHom_map_toAlgHom,
      ihx, ihy]
  | add x y ihx ihy => simp only [map_add, ihx, ihy]

end Functoriality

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
      extDeriv_algebraMap, extDeriv_ι_D, map_zero, add_zero, hΔ, map_sub,
      kaehlerLieDeriv_D, KaehlerDifferential.mapSemilinear_D, IsScalarTower.coe_toAlgHom']
  | mul x y ihx ihy =>
    have hx := sub_eq_iff_eq_add.mp ihx
    have hy := sub_eq_iff_eq_add.mp ihy
    have hmapd : ∀ z,
        TauCeti.KaehlerDeRham.map (IsScalarTower.toAlgHom R S T) (extDeriv R S z) =
          extDeriv R T (TauCeti.KaehlerDeRham.map (IsScalarTower.toAlgHom R S T) z) :=
      fun z ↦ ((TauCeti.KaehlerDeRham.map (IsScalarTower.toAlgHom R S T)).map_d z).symm
    simp only [f, deRhamLieDeriv_mul, map_add, map_mul, pullbackContract_mul, extDeriv_mul,
      extDeriv_involute, TauCeti.KaehlerDeRham.map_involute, involute_pullbackContract,
      hx, hy, hmapd, add_mul, mul_add, neg_mul, involute_involute]
    abel
  | add x y ihx ihy =>
    have hx := sub_eq_iff_eq_add.mp ihx
    have hy := sub_eq_iff_eq_add.mp ihy
    simp only [map_add, hx, hy]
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

end Derivation

namespace AlgHom

section PullbackHomotopy

variable {k R S T : Type*} [CommRing k] [CommRing R] [CommRing S] [CommRing T]
  [Algebra k R] [Algebra k S] [Algebra R S] [IsScalarTower k R S]
  [Algebra k T] [Algebra R T] [IsScalarTower k R T]

/-- Explicit contraction homotopy `f.pullbackContract P Q h` associated to an arbitrary `R`-algebra
homomorphism `f : S →ₐ[R] T` and compatible lifts `P, Q` of the same base derivation
(`P.val.2 = Q.val.2`). It vanishes on `0`-forms, sends `d s` to `f (P.val.1 s) - Q.val.1 (f s)`,
and satisfies the pullback discrepancy homotopy with `TauCeti.KaehlerDeRham.map f`. -/
noncomputable def pullbackContract (f : S →ₐ[R] T) (P : Derivation.couple k R S)
    (Q : Derivation.couple k R T) (h : P.val.2 = Q.val.2) :
    ExteriorAlgebra S Ω[S⁄R] →ₗ[R] ExteriorAlgebra T Ω[T⁄R] :=
  let _ : Algebra S T := f.toRingHom.toAlgebra
  have _ : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq fun r ↦ (f.commutes r).symm
  (Derivation.Compatible.pullbackDiscrepancy P Q h).pullbackContract

-- For any tower `R → S → T` whose algebra map `S → T` is `f`, the `Algebra S T` instance is
-- `f.toRingHom.toAlgebra`, and `f.pullbackContract P Q h` is the tower operator.
private theorem pullbackContract_eq (f : S →ₐ[R] T) [inst : Algebra S T] [IsScalarTower R S T]
    (hf : ∀ s, algebraMap S T s = f s) (P : Derivation.couple k R S)
    (Q : Derivation.couple k R T) (h : P.val.2 = Q.val.2) :
    f.pullbackContract P Q h =
      (Derivation.Compatible.pullbackDiscrepancy P Q h).pullbackContract := by
  obtain rfl : inst = f.toRingHom.toAlgebra := Algebra.algebra_ext _ _ hf
  rfl

/-- In a tower `R → S → T`, `(IsScalarTower.toAlgHom R S T).pullbackContract P Q h` agrees with
the tower operator `(Derivation.Compatible.pullbackDiscrepancy P Q h).pullbackContract`. -/
@[simp]
theorem pullbackContract_toAlgHom [Algebra S T] [IsScalarTower R S T]
    (P : Derivation.couple k R S) (Q : Derivation.couple k R T) (h : P.val.2 = Q.val.2) :
    (IsScalarTower.toAlgHom R S T).pullbackContract P Q h =
      (Derivation.Compatible.pullbackDiscrepancy P Q h).pullbackContract :=
  pullbackContract_eq (IsScalarTower.toAlgHom R S T) (fun _ ↦ by simp) P Q h

/-- `f.pullbackContract P Q h` vanishes on functions (`0`-forms). -/
@[simp]
theorem pullbackContract_algebraMap (f : S →ₐ[R] T) (P : Derivation.couple k R S)
    (Q : Derivation.couple k R T) (h : P.val.2 = Q.val.2) (s : S) :
    f.pullbackContract P Q h (algebraMap S (ExteriorAlgebra S Ω[S⁄R]) s) = 0 := by
  induction f using toAlgHom_induction
  rw [pullbackContract_toAlgHom]
  exact Derivation.pullbackContract_algebraMap (Derivation.Compatible.pullbackDiscrepancy P Q h) s

/-- `f.pullbackContract P Q h` evaluates an exact one-form `d s` to
`f (P.val.1 s) - Q.val.1 (f s)`. -/
@[simp]
theorem pullbackContract_ι_D (f : S →ₐ[R] T) (P : Derivation.couple k R S)
    (Q : Derivation.couple k R T) (h : P.val.2 = Q.val.2) (s : S) :
    f.pullbackContract P Q h (ExteriorAlgebra.ι S (KaehlerDifferential.D R S s)) =
      algebraMap T (ExteriorAlgebra T Ω[T⁄R]) (f (P.val.1 s) - Q.val.1 (f s)) := by
  induction f using toAlgHom_induction
  rw [pullbackContract_toAlgHom, Derivation.pullbackContract_ι_D,
    Derivation.Compatible.pullbackDiscrepancy_apply, IsScalarTower.coe_toAlgHom']

/-- `f.pullbackContract P Q h` anticommutes with `CliffordAlgebra.involute`. -/
@[simp]
theorem involute_pullbackContract (f : S →ₐ[R] T) (P : Derivation.couple k R S)
    (Q : Derivation.couple k R T) (h : P.val.2 = Q.val.2) (x : ExteriorAlgebra S Ω[S⁄R]) :
    involute (Q := (0 : QuadraticForm T Ω[T⁄R])) (f.pullbackContract P Q h x) =
      -f.pullbackContract P Q h (involute (Q := (0 : QuadraticForm S Ω[S⁄R])) x) := by
  induction f using toAlgHom_induction
  rw [pullbackContract_toAlgHom]
  exact Derivation.involute_pullbackContract (Derivation.Compatible.pullbackDiscrepancy P Q h) x

/-- Twisted Leibniz rule for `f.pullbackContract P Q h` along `TauCeti.KaehlerDeRham.map f`. -/
theorem pullbackContract_mul (f : S →ₐ[R] T) (P : Derivation.couple k R S)
    (Q : Derivation.couple k R T) (h : P.val.2 = Q.val.2) (x y : ExteriorAlgebra S Ω[S⁄R]) :
    f.pullbackContract P Q h (x * y) =
      f.pullbackContract P Q h x * TauCeti.KaehlerDeRham.map f y +
        involute (Q := (0 : QuadraticForm T Ω[T⁄R])) (TauCeti.KaehlerDeRham.map f x) *
          f.pullbackContract P Q h y := by
  induction f using toAlgHom_induction
  rw [pullbackContract_toAlgHom]
  exact Derivation.pullbackContract_mul (Derivation.Compatible.pullbackDiscrepancy P Q h) x y

/-- `f.pullbackContract P Q h` is `f`-semilinear. -/
@[simp]
theorem pullbackContract_smul (f : S →ₐ[R] T) (P : Derivation.couple k R S)
    (Q : Derivation.couple k R T) (h : P.val.2 = Q.val.2) (s : S) (x : ExteriorAlgebra S Ω[S⁄R]) :
    f.pullbackContract P Q h (s • x) = f s • f.pullbackContract P Q h x := by
  induction f using toAlgHom_induction
  rw [pullbackContract_toAlgHom]
  exact Derivation.pullbackContract_smul (Derivation.Compatible.pullbackDiscrepancy P Q h) s x

/-- `f.pullbackContract P Q h` lowers the exterior degree by one. -/
theorem pullbackContract_mem_exteriorPower (f : S →ₐ[R] T) (P : Derivation.couple k R S)
    (Q : Derivation.couple k R T) (h : P.val.2 = Q.val.2) {n : ℕ}
    {x : ExteriorAlgebra S Ω[S⁄R]} (hx : x ∈ ⋀[S]^(n + 1) Ω[S⁄R]) :
    f.pullbackContract P Q h x ∈ ⋀[T]^n Ω[T⁄R] := by
  induction f using toAlgHom_induction
  rw [pullbackContract_toAlgHom]
  exact Derivation.pullbackContract_mem_exteriorPower _ hx

/-- For the identity `R`-algebra homomorphism, `pullbackContract` is the interior product with
`(Compatible.subRelative P Q h).liftKaehlerDifferential`. -/
@[simp]
theorem pullbackContract_id (P Q : Derivation.couple k R S) (h : P.val.2 = Q.val.2)
    (x : ExteriorAlgebra S Ω[S⁄R]) :
    (AlgHom.id R S).pullbackContract P Q h x =
      contractLeft (Q := (0 : QuadraticForm S Ω[S⁄R]))
        (Derivation.Compatible.subRelative P Q h).liftKaehlerDifferential x := by
  rw [← TauCeti.IsScalarTower.toAlgHom_self R S, pullbackContract_toAlgHom,
    Derivation.Compatible.pullbackDiscrepancy_self, Derivation.pullbackContract_eq_contractLeft]

/-- Composition law for `AlgHom.pullbackContract`: for `f : S →ₐ[R] T` and `g : T →ₐ[R] U` with
compatible lifts `P, Q, W` of the same base derivation,
`(g.comp f).pullbackContract P W (h.trans h') x =
  map g (f.pullbackContract P Q h x) + g.pullbackContract Q W h' (map f x)`. -/
theorem pullbackContract_comp {U : Type*} [CommRing U] [Algebra k U] [Algebra R U]
    [IsScalarTower k R U] (f : S →ₐ[R] T) (g : T →ₐ[R] U)
    (P : Derivation.couple k R S) (Q : Derivation.couple k R T) (W : Derivation.couple k R U)
    (h : P.val.2 = Q.val.2) (h' : Q.val.2 = W.val.2) (x : ExteriorAlgebra S Ω[S⁄R]) :
    (g.comp f).pullbackContract P W (h.trans h') x =
      TauCeti.KaehlerDeRham.map g (f.pullbackContract P Q h x) +
        g.pullbackContract Q W h' (TauCeti.KaehlerDeRham.map f x) := by
  induction x using TauCeti.KaehlerDeRham.inductionOn with
  | algebraMap s => simp
  | ι_D s =>
    simp only [pullbackContract_ι_D, TauCeti.KaehlerDeRham.map_algebraMap,
      TauCeti.KaehlerDeRham.map_ι, KaehlerDifferential.mapSemilinear_D, AlgHom.comp_apply,
      ← map_add]
    congr 1
    rw [map_sub, sub_add_sub_cancel]
  | mul x y ihx ihy =>
    simp only [pullbackContract_mul, map_add, map_mul, TauCeti.KaehlerDeRham.map_involute,
      TauCeti.KaehlerDeRham.map_comp, TauCeti.DGAlgHom.comp_apply, ihx, ihy, add_mul, mul_add]
    abel
  | add x y ihx ihy =>
    simp only [map_add, ihx, ihy]
    abel

/-- For an arbitrary `R`-algebra homomorphism `f : S →ₐ[R] T` and compatible lifts `P, Q` of the
same base derivation (`P.val.2 = Q.val.2`), `f.pullbackContract P Q h` satisfies the pullback
discrepancy homotopy `map f (L_P x) - L_Q (map f x) = d_T (K x) + K (d_S x)`. -/
theorem map_deRhamLieDeriv_sub_eq_extDeriv_pullbackContract_add (f : S →ₐ[R] T)
    (P : Derivation.couple k R S) (Q : Derivation.couple k R T) (h : P.val.2 = Q.val.2)
    (x : ExteriorAlgebra S Ω[S⁄R]) :
    TauCeti.KaehlerDeRham.map f
        (P.val.1.deRhamLieDeriv (Derivation.Compatible.D_apply_algebraMap_eq_zero P) x) -
      Q.val.1.deRhamLieDeriv (Derivation.Compatible.D_apply_algebraMap_eq_zero Q)
        (TauCeti.KaehlerDeRham.map f x) =
    extDeriv R T (f.pullbackContract P Q h x) +
      f.pullbackContract P Q h (extDeriv R S x) := by
  induction f using toAlgHom_induction
  rw [pullbackContract_toAlgHom]
  exact
    Derivation.Compatible.map_deRhamLieDeriv_sub_eq_extDeriv_pullbackContract_add P Q h x

end PullbackHomotopy

end AlgHom
