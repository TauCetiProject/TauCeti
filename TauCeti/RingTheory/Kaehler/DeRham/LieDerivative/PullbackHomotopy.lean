/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Derivation.Lie
public import TauCeti.RingTheory.Kaehler.DeRham.LieDerivative.Basic
public import TauCeti.LinearAlgebra.ExteriorAlgebra.Semilinear.Contraction
import TauCeti.Algebra.Algebra.Hom
import TauCeti.Algebra.Module.LinearMap.Semilinear.Tower
import TauCeti.Algebra.Algebra.Tower
import TauCeti.LinearAlgebra.ExteriorAlgebra.Semilinear.Cocycle

/-!
# Pullback discrepancy homotopy for algebraic de Rham Lie derivatives

Let `R → S → T` be a tower of commutative rings (or more generally `f : S →ₐ[R] T` an `R`-algebra
homomorphism), and let `δS : Derivation kS S S` and `δT : Derivation kT T T` be derivations
satisfying the source lift condition over `R` whose discrepancy
`s ↦ algebraMap S T (δS s) - δT (algebraMap S T s)` agrees with an `R`-derivation
`Δ : Derivation R S T` (such as `Derivation.pullbackDiscrepancy δS δT h`, or
`Derivation.Compatible.pullbackDiscrepancy P Q h` for two compatible lifts
`P : Derivation.couple k R S` and `Q : Derivation.couple k R T` of the same base derivation).

The semilinear contraction `ExteriorAlgebra.semilinearContraction` along
`ω ↦ (Δ.liftKaehlerDifferential ω, KaehlerDifferential.mapSemilinear f ω)` is an `R`-linear
degree-`-1` twisted derivation
`Δ.pullbackContract : ExteriorAlgebra S Ω[S⁄R] →ₗ[R] ExteriorAlgebra T Ω[T⁄R]` satisfying the
Katz–Oda pullback discrepancy homotopy:

```
map f (L_{δS} x) - L_{δT} (map f x) = d_T (K x) + K (d_S x).
```

## Main definitions

* `Derivation.pullbackPair`: the semilinear map
  `ω ↦ (Δ.liftKaehlerDifferential ω, KaehlerDifferential.mapSemilinear f ω)`.
* `Derivation.pullbackContract`: degree-`-1` contraction operator
  `ExteriorAlgebra S Ω[S⁄R] →ₗ[R] ExteriorAlgebra T Ω[T⁄R]` associated to an `R`-derivation
  `Δ : Derivation R S T`, sending `0`-forms to `0` and `1`-forms `ι S ω` to
  `Δ.liftKaehlerDifferential ω`.
* `AlgHom.pullbackContract`: explicit contraction homotopy associated to an arbitrary `R`-algebra
  homomorphism `f : S →ₐ[R] T` and derivations agreeing on the image of `R`.

## Main results

* `Derivation.pullbackContract_apply`: `Δ.pullbackContract` is the semilinear contraction along
  `Δ.pullbackPair`.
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
* `Derivation.pullbackContract_eq_map_add`: the contraction along `S → T → U` is the sum of the two
  contractions along `S → T` and `T → U`, transported by `TauCeti.KaehlerDeRham.map`;
  `Derivation.map_pullbackContract` and `Derivation.pullbackContract_map` are the cases in which one
  of the two vanishes.
* `Derivation.map_deRhamLieDeriv_sub_eq_extDeriv_pullbackContract_add`: general pullback
  discrepancy homotopy for plain derivations with discrepancy `Δ`.
* `Derivation.Compatible.map_deRhamLieDeriv_sub_eq_extDeriv_pullbackContract_add`: specialization
  to compatible lifts `P, Q` of the same base derivation along `IsScalarTower.toAlgHom R S T`.
* `AlgHom.pullbackContract_toAlgHom`: identifies `(IsScalarTower.toAlgHom R S T).pullbackContract`
  with `(Derivation.pullbackDiscrepancy δS δT h).pullbackContract`.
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

open CliffordAlgebra TauCeti.KaehlerDeRham
open scoped KaehlerDifferential

namespace Derivation

section PullbackContract

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
  [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T]

/-- For a tower `R → S → T` and `Δ : Derivation R S T`, the semilinear map
`ω ↦ (Δ.liftKaehlerDifferential ω, KaehlerDifferential.mapSemilinear (toAlgHom R S T) ω)` along
which `Δ.pullbackContract` contracts. -/
noncomputable def pullbackPair (Δ : Derivation R S T) :
    Ω[S⁄R] →ₛₗ[(IsScalarTower.toAlgHom R S T).toRingHom] T × Ω[T⁄R] where
  toFun ω := (Δ.liftKaehlerDifferential ω,
    KaehlerDifferential.mapSemilinear (IsScalarTower.toAlgHom R S T) ω)
  map_add' x y := Prod.ext (map_add _ x y) (map_add _ x y)
  map_smul' s ω := Prod.ext (by simp [Algebra.smul_def]) (map_smulₛₗ _ s ω)

/-- Evaluation of `Δ.pullbackPair`. -/
@[simp]
theorem pullbackPair_apply (Δ : Derivation R S T) (ω : Ω[S⁄R]) :
    Δ.pullbackPair ω = (Δ.liftKaehlerDifferential ω,
      KaehlerDifferential.mapSemilinear (IsScalarTower.toAlgHom R S T) ω) :=
  (rfl)

/-- The second component of `Δ.pullbackPair` induces the pullback of differential forms. -/
private theorem semilinearMap_snd_pullbackPair (Δ : Derivation R S T)
    (x : ExteriorAlgebra S Ω[S⁄R]) :
    ExteriorAlgebra.semilinearMap (LinearMap.snd T T Ω[T⁄R] ∘ₛₗ Δ.pullbackPair) x =
      TauCeti.KaehlerDeRham.map (IsScalarTower.toAlgHom R S T) x := by
  have h : LinearMap.snd T T Ω[T⁄R] ∘ₛₗ Δ.pullbackPair =
      KaehlerDifferential.mapSemilinear (IsScalarTower.toAlgHom R S T) :=
    LinearMap.ext fun ω ↦ congrArg Prod.snd (Δ.pullbackPair_apply ω)
  rw [h, TauCeti.KaehlerDeRham.map_eq_semilinearMap]

/-- Given a tower `R → S → T` and an `R`-derivation `Δ : Derivation R S T`, `Δ.pullbackContract`
is the `R`-linear degree-`-1` contraction operator
`ExteriorAlgebra S Ω[S⁄R] →ₗ[R] ExteriorAlgebra T Ω[T⁄R]` given by
`ExteriorAlgebra.semilinearContraction` along `Δ.pullbackPair`. It vanishes on `0`-forms,
maps `ι S ω` to `Δ.liftKaehlerDifferential ω`, and obeys the twisted Leibniz rule with
`TauCeti.KaehlerDeRham.map (IsScalarTower.toAlgHom R S T)`. -/
noncomputable def pullbackContract (Δ : Derivation R S T) :
    ExteriorAlgebra S Ω[S⁄R] →ₗ[R] ExteriorAlgebra T Ω[T⁄R] :=
  (ExteriorAlgebra.semilinearContraction Δ.pullbackPair).restrictScalarsₛₗ
    (τ := RingHom.id R) fun r ↦ (IsScalarTower.toAlgHom R S T).commutes r

/-- `Δ.pullbackContract` is the semilinear contraction along `Δ.pullbackPair`. -/
theorem pullbackContract_apply (Δ : Derivation R S T) (x : ExteriorAlgebra S Ω[S⁄R]) :
    Δ.pullbackContract x = ExteriorAlgebra.semilinearContraction Δ.pullbackPair x :=
  LinearMap.restrictScalarsₛₗ_apply _ _ x

/-- `Δ.pullbackContract` vanishes on functions (`0`-forms). -/
@[simp]
theorem pullbackContract_algebraMap (Δ : Derivation R S T) (s : S) :
    Δ.pullbackContract (algebraMap S (ExteriorAlgebra S Ω[S⁄R]) s) = 0 := by
  rw [pullbackContract_apply, ExteriorAlgebra.semilinearContraction_algebraMap]

/-- `Δ.pullbackContract` evaluates a one-form `ι S ω` to `Δ.liftKaehlerDifferential ω`. -/
@[simp]
theorem pullbackContract_ι (Δ : Derivation R S T) (ω : Ω[S⁄R]) :
    Δ.pullbackContract (ExteriorAlgebra.ι S ω) =
      algebraMap T (ExteriorAlgebra T Ω[T⁄R]) (Δ.liftKaehlerDifferential ω) := by
  rw [pullbackContract_apply, ExteriorAlgebra.semilinearContraction_ι, pullbackPair_apply]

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
  rw [pullbackContract_apply, pullbackContract_apply,
    ExteriorAlgebra.involute_semilinearContraction]

/-- **Twisted Leibniz rule for `Δ.pullbackContract`**:
`K (x * y) = K x * map f y + involute (map f x) * K y`. -/
theorem pullbackContract_mul (Δ : Derivation R S T) (x y : ExteriorAlgebra S Ω[S⁄R]) :
    Δ.pullbackContract (x * y) =
      Δ.pullbackContract x * TauCeti.KaehlerDeRham.map (IsScalarTower.toAlgHom R S T) y +
        involute (Q := (0 : QuadraticForm T Ω[T⁄R]))
            (TauCeti.KaehlerDeRham.map (IsScalarTower.toAlgHom R S T) x) *
          Δ.pullbackContract y := by
  simp only [pullbackContract_apply, ExteriorAlgebra.semilinearContraction_mul,
    semilinearMap_snd_pullbackPair]
  rw [add_comm]

/-- `Δ.pullbackContract` is semilinear along `S → T`. -/
@[simp]
theorem pullbackContract_smul (Δ : Derivation R S T) (s : S) (x : ExteriorAlgebra S Ω[S⁄R]) :
    Δ.pullbackContract (s • x) = algebraMap S T s • Δ.pullbackContract x := by
  rw [pullbackContract_apply, pullbackContract_apply, map_smulₛₗ]
  simp

/-- `Δ.pullbackContract` lowers the exterior degree by one. -/
theorem pullbackContract_mem_exteriorPower (Δ : Derivation R S T) {n : ℕ}
    {x : ExteriorAlgebra S Ω[S⁄R]} (hx : x ∈ ⋀[S]^(n + 1) Ω[S⁄R]) :
    Δ.pullbackContract x ∈ ⋀[T]^n Ω[T⁄R] := by
  rw [pullbackContract_apply]
  exact ExteriorAlgebra.semilinearContraction_mem_exteriorPower _ hx

/-- The zero derivation has zero contraction operator. -/
@[simp]
theorem pullbackContract_zero : (0 : Derivation R S T).pullbackContract = 0 := by
  ext x
  rw [pullbackContract_apply, LinearMap.zero_apply]
  exact ExteriorAlgebra.semilinearContraction_eq_zero_of_fst_eq_zero _
    (fun ω ↦ by rw [pullbackPair_apply, liftKaehlerDifferential_zero, LinearMap.zero_apply]) x

/-- `pullbackContract` is additive in the derivation. -/
theorem pullbackContract_add (Δ₁ Δ₂ : Derivation R S T) :
    (Δ₁ + Δ₂).pullbackContract = Δ₁.pullbackContract + Δ₂.pullbackContract := by
  ext x
  simp only [LinearMap.add_apply, pullbackContract_apply]
  refine ExteriorAlgebra.semilinearContraction_add (Δ₁ + Δ₂).pullbackPair
    Δ₁.pullbackPair Δ₂.pullbackPair ?_ (fun _ ↦ rfl) (fun _ ↦ rfl) x
  have e : (Δ₁ + Δ₂).liftKaehlerDifferential =
      Δ₁.liftKaehlerDifferential + Δ₂.liftKaehlerDifferential := by ext s; simp
  intro ω
  exact LinearMap.congr_fun e ω

/-- `pullbackContract` is `T`-linear in the derivation. -/
theorem pullbackContract_smul_derivation (t : T) (Δ : Derivation R S T)
    (x : ExteriorAlgebra S Ω[S⁄R]) :
    (t • Δ).pullbackContract x = t • Δ.pullbackContract x := by
  simp only [pullbackContract_apply]
  refine ExteriorAlgebra.semilinearContraction_smul t (t • Δ).pullbackPair
    Δ.pullbackPair ?_ (fun _ ↦ rfl) x
  have e : (t • Δ).liftKaehlerDifferential = t • Δ.liftKaehlerDifferential := by ext s; simp
  intro ω
  exact LinearMap.congr_fun e ω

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
  rw [pullbackContract_apply, ExteriorAlgebra.semilinearContraction_eq_semilinearMap_contractLeft _
    Δ.liftKaehlerDifferential (fun ω ↦ by rw [pullbackPair_apply]; simp),
    semilinearMap_snd_pullbackPair, TauCeti.IsScalarTower.toAlgHom_self,
    TauCeti.KaehlerDeRham.map_id, TauCeti.DGAlgHom.id_apply]

end PullbackContract

section Functoriality

variable {R S T U : Type*} [CommRing R] [CommRing S] [CommRing T] [CommRing U]
  [Algebra R S] [Algebra R T] [Algebra R U] [Algebra S T] [Algebra S U] [Algebra T U]
  [IsScalarTower R S T] [IsScalarTower R S U] [IsScalarTower R T U] [IsScalarTower S T U]

/-- **Composition law.** For a tower `R → S → T → U` and derivations `Δ : Derivation R S T`,
`Δ' : Derivation R T U`, the contraction with the derivation
`s ↦ algebraMap T U (Δ s) + Δ' (algebraMap S T s)` is the sum of the contraction with `Δ` pushed
forward along `T → U` and the contraction with `Δ'` pulled back along `S → T`. -/
theorem pullbackContract_eq_map_add (Δ : Derivation R S T) (Δ' : Derivation R T U)
    (Δ'' : Derivation R S U)
    (h : ∀ s, Δ'' s = algebraMap T U (Δ s) + Δ' (algebraMap S T s))
    (x : ExteriorAlgebra S Ω[S⁄R]) :
    Δ''.pullbackContract x =
      TauCeti.KaehlerDeRham.map (IsScalarTower.toAlgHom R T U) (Δ.pullbackContract x) +
        Δ'.pullbackContract (TauCeti.KaehlerDeRham.map (IsScalarTower.toAlgHom R S T) x) := by
  have : RingHomCompTriple (IsScalarTower.toAlgHom R S T).toRingHom
      (IsScalarTower.toAlgHom R T U).toRingHom (IsScalarTower.toAlgHom R S U).toRingHom :=
    ⟨RingHom.ext fun s ↦ by simp [← IsScalarTower.algebraMap_apply S T U]⟩
  have hpair : Δ''.pullbackPair = Δ'.pullbackPair.pairComp Δ.pullbackPair :=
    LinearMap.ext_on (KaehlerDifferential.span_range_derivation R S) <| by
      rintro _ ⟨s, rfl⟩
      refine Prod.ext ?_ ?_
      · rw [LinearMap.pairComp_apply_fst, pullbackPair_apply, pullbackPair_apply,
          pullbackPair_apply]
        simp only [KaehlerDifferential.mapSemilinear_D, IsScalarTower.coe_toAlgHom']
        simp [h]
      · rw [LinearMap.pairComp_apply_snd, pullbackPair_apply, pullbackPair_apply,
          pullbackPair_apply]
        simp only [KaehlerDifferential.mapSemilinear_D, IsScalarTower.coe_toAlgHom',
          ← IsScalarTower.algebraMap_apply S T U]
  simp only [pullbackContract_apply, hpair, ExteriorAlgebra.semilinearContraction_pairComp,
    semilinearMap_snd_pullbackPair]

/-- **Functoriality in the target.** For a tower `R → S → T → U`, pushing the contraction with
`Δ : Derivation R S T` forward along `T → U` gives the contraction with the composite derivation
`s ↦ algebraMap T U (Δ s)`. -/
theorem map_pullbackContract (Δ : Derivation R S T) (Δ' : Derivation R S U)
    (h : ∀ s, Δ' s = algebraMap T U (Δ s)) (x : ExteriorAlgebra S Ω[S⁄R]) :
    TauCeti.KaehlerDeRham.map (IsScalarTower.toAlgHom R T U) (Δ.pullbackContract x) =
      Δ'.pullbackContract x := by
  simp [pullbackContract_eq_map_add Δ (0 : Derivation R T U) Δ' (by simpa using h)]

/-- **Functoriality in the source.** For a tower `R → S → T → U`, pulling the contraction with
`Δ : Derivation R T U` back along `S → T` gives the contraction with the restricted derivation
`s ↦ Δ (algebraMap S T s)`. -/
theorem pullbackContract_map (Δ : Derivation R T U) (Δ' : Derivation R S U)
    (h : ∀ s, Δ' s = Δ (algebraMap S T s)) (x : ExteriorAlgebra S Ω[S⁄R]) :
    Δ.pullbackContract (TauCeti.KaehlerDeRham.map (IsScalarTower.toAlgHom R S T) x) =
      Δ'.pullbackContract x := by
  simp [pullbackContract_eq_map_add (0 : Derivation R S T) Δ Δ' (by simpa using h)]

end Functoriality

section PullbackHomotopy

variable {kS kT R S T : Type*} [CommRing kS] [CommRing kT] [CommRing R] [CommRing S] [CommRing T]
  [Algebra kS S] [Algebra R S]
  [Algebra kT T] [Algebra R T] [Algebra S T] [IsScalarTower R S T]

omit [Algebra S T] [IsScalarTower R S T] in
/-- Agreement on the base transports the Kähler lift condition to the target. -/
theorem _root_.AlgHom.D_apply_algebraMap_eq_zero_of_commute (f : S →ₐ[R] T)
    {P : Derivation kS S S} {Q : Derivation kT T T}
    (hS : ∀ r : R, KaehlerDifferential.D R S (P (algebraMap R S r)) = 0)
    (h : ∀ r, f (P (algebraMap R S r)) = Q (algebraMap R T r)) (r : R) :
    KaehlerDifferential.D R T (Q (algebraMap R T r)) = 0 := by
  rw [← h, ← KaehlerDifferential.mapSemilinear_D, hS, map_zero]

/-- The discrepancy vanishes on the base, so the target has a Kähler lift. -/
theorem D_apply_algebraMap_eq_zero_of_discrepancy {δS : Derivation kS S S} {δT : Derivation kT T T}
    (hS : ∀ r : R, KaehlerDifferential.D R S (δS (algebraMap R S r)) = 0)
    {Δ : Derivation R S T} (hΔ : ∀ s : S, Δ s = algebraMap S T (δS s) - δT (algebraMap S T s))
    (r : R) : KaehlerDifferential.D R T (δT (algebraMap R T r)) = 0 := by
  refine (IsScalarTower.toAlgHom R S T).D_apply_algebraMap_eq_zero_of_commute
    (Q := δT) hS (fun a ↦ ?_) r
  have e := hΔ (algebraMap R S a)
  rw [Derivation.map_algebraMap, ← IsScalarTower.algebraMap_apply] at e
  exact sub_eq_zero.mp e.symm

/-- **Pullback discrepancy homotopy** ([KO68, §3], [Kat72, (3.4.1.2)–(3.4.2.3)]): for a tower
`R → S → T`, derivations `δS : Derivation kS S S` and `δT : Derivation kT T T` satisfying the
source lift condition over `R`, and an `R`-derivation `Δ : Derivation R S T` equal to their
discrepancy `s ↦ algebraMap S T (δS s) - δT (algebraMap S T s)`,
`map (toAlgHom R S T) (L_{δS} x) - L_{δT} (map (toAlgHom R S T) x) = d_T (K x) + K (d_S x)`
on `ExteriorAlgebra S Ω[S⁄R]`, where `K = Δ.pullbackContract`. -/
theorem map_deRhamLieDeriv_sub_eq_extDeriv_pullbackContract_add
    {δS : Derivation kS S S} {δT : Derivation kT T T}
    (hS : ∀ r : R, KaehlerDifferential.D R S (δS (algebraMap R S r)) = 0)
    (Δ : Derivation R S T) (hΔ : ∀ s : S, Δ s = algebraMap S T (δS s) - δT (algebraMap S T s))
    (x : ExteriorAlgebra S Ω[S⁄R]) :
    TauCeti.KaehlerDeRham.map (IsScalarTower.toAlgHom R S T) (δS.deRhamLieDeriv hS x) -
      δT.deRhamLieDeriv (D_apply_algebraMap_eq_zero_of_discrepancy hS hΔ)
        (TauCeti.KaehlerDeRham.map (IsScalarTower.toAlgHom R S T) x) =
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
    (Compatible.D_apply_algebraMap_eq_zero P)
    (Compatible.pullbackDiscrepancy P Q h) (Compatible.pullbackDiscrepancy_apply P Q h) x

end Compatible

end Derivation

namespace AlgHom

section PullbackHomotopy

variable {kS kT R S T : Type*} [CommRing kS] [CommRing kT] [CommRing R] [CommRing S]
  [CommRing T] [Algebra kS S] [Algebra R S] [Algebra kT T] [Algebra R T]

/-- Contraction by the discrepancy of derivations that agree on the image of `R` along `f`.
The two derivations may be linear over different base rings. -/
noncomputable def pullbackContract (f : S →ₐ[R] T) (P : Derivation kS S S)
    (Q : Derivation kT T T) (h : ∀ r, f (P (algebraMap R S r)) = Q (algebraMap R T r)) :
    ExteriorAlgebra S Ω[S⁄R] →ₗ[R] ExteriorAlgebra T Ω[T⁄R] :=
  let _ : Algebra S T := f.toRingHom.toAlgebra
  have _ : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq fun r ↦ (f.commutes r).symm
  (Derivation.pullbackDiscrepancy P Q h).pullbackContract

private theorem pullbackContract_eq (f : S →ₐ[R] T) [inst : Algebra S T] [IsScalarTower R S T]
    (hf : ∀ s, algebraMap S T s = f s) (P : Derivation kS S S) (Q : Derivation kT T T)
    (h : ∀ r, f (P (algebraMap R S r)) = Q (algebraMap R T r)) :
    f.pullbackContract P Q h =
      (Derivation.pullbackDiscrepancy P Q (R := R)
        fun r ↦ (hf _).trans (h r)).pullbackContract := by
  obtain rfl : inst = f.toRingHom.toAlgebra := Algebra.algebra_ext _ _ hf
  rfl

/-- For the algebra map of a tower the two discrepancy contractions coincide. -/
@[simp]
theorem pullbackContract_toAlgHom [Algebra S T] [IsScalarTower R S T]
    (P : Derivation kS S S) (Q : Derivation kT T T)
    (h : ∀ r, (IsScalarTower.toAlgHom R S T) (P (algebraMap R S r)) = Q (algebraMap R T r)) :
    (IsScalarTower.toAlgHom R S T).pullbackContract P Q h =
      (Derivation.pullbackDiscrepancy P Q h).pullbackContract :=
  pullbackContract_eq (IsScalarTower.toAlgHom R S T) (fun _ ↦ by simp) P Q h

/-- `f.pullbackContract P Q h` vanishes on functions (`0`-forms). -/
@[simp]
theorem pullbackContract_algebraMap (f : S →ₐ[R] T) (P : Derivation kS S S)
    (Q : Derivation kT T T)
    (h : ∀ r, f (P (algebraMap R S r)) = Q (algebraMap R T r)) (s : S) :
    f.pullbackContract P Q h (algebraMap S (ExteriorAlgebra S Ω[S⁄R]) s) = 0 := by
  induction f using toAlgHom_induction
  rw [pullbackContract_toAlgHom]
  exact Derivation.pullbackContract_algebraMap (Derivation.pullbackDiscrepancy P Q h) s

/-- `f.pullbackContract P Q h` evaluates an exact one-form `d s` to
`f (P s) - Q (f s)`. -/
@[simp]
theorem pullbackContract_ι_D (f : S →ₐ[R] T) (P : Derivation kS S S)
    (Q : Derivation kT T T)
    (h : ∀ r, f (P (algebraMap R S r)) = Q (algebraMap R T r)) (s : S) :
    f.pullbackContract P Q h (ExteriorAlgebra.ι S (KaehlerDifferential.D R S s)) =
      algebraMap T (ExteriorAlgebra T Ω[T⁄R]) (f (P s) - Q (f s)) := by
  induction f using toAlgHom_induction
  erw [pullbackContract_toAlgHom, Derivation.pullbackContract_ι_D,
    Derivation.pullbackDiscrepancy_apply (R := R) P Q h]
  rfl

/-- `f.pullbackContract P Q h` anticommutes with `CliffordAlgebra.involute`. -/
@[simp]
theorem involute_pullbackContract (f : S →ₐ[R] T) (P : Derivation kS S S)
    (Q : Derivation kT T T)
    (h : ∀ r, f (P (algebraMap R S r)) = Q (algebraMap R T r)) (x : ExteriorAlgebra S Ω[S⁄R]) :
    involute (Q := (0 : QuadraticForm T Ω[T⁄R])) (f.pullbackContract P Q h x) =
      -f.pullbackContract P Q h (involute (Q := (0 : QuadraticForm S Ω[S⁄R])) x) := by
  induction f using toAlgHom_induction
  rw [pullbackContract_toAlgHom]
  exact Derivation.involute_pullbackContract (Derivation.pullbackDiscrepancy P Q h) x

/-- Twisted Leibniz rule for `f.pullbackContract P Q h` along `TauCeti.KaehlerDeRham.map f`. -/
theorem pullbackContract_mul (f : S →ₐ[R] T) (P : Derivation kS S S)
    (Q : Derivation kT T T)
    (h : ∀ r, f (P (algebraMap R S r)) = Q (algebraMap R T r)) (x y : ExteriorAlgebra S Ω[S⁄R]) :
    f.pullbackContract P Q h (x * y) =
      f.pullbackContract P Q h x * TauCeti.KaehlerDeRham.map f y +
        involute (Q := (0 : QuadraticForm T Ω[T⁄R])) (TauCeti.KaehlerDeRham.map f x) *
          f.pullbackContract P Q h y := by
  induction f using toAlgHom_induction
  rw [pullbackContract_toAlgHom]
  exact Derivation.pullbackContract_mul (Derivation.pullbackDiscrepancy P Q h) x y

/-- `f.pullbackContract P Q h` is `f`-semilinear. -/
@[simp]
theorem pullbackContract_smul (f : S →ₐ[R] T) (P : Derivation kS S S)
    (Q : Derivation kT T T)
    (h : ∀ r, f (P (algebraMap R S r)) = Q (algebraMap R T r))
    (s : S) (x : ExteriorAlgebra S Ω[S⁄R]) :
    f.pullbackContract P Q h (s • x) = f s • f.pullbackContract P Q h x := by
  induction f using toAlgHom_induction
  rw [pullbackContract_toAlgHom]
  exact Derivation.pullbackContract_smul (Derivation.pullbackDiscrepancy P Q h) s x

/-- `f.pullbackContract P Q h` lowers the exterior degree by one. -/
theorem pullbackContract_mem_exteriorPower (f : S →ₐ[R] T) (P : Derivation kS S S)
    (Q : Derivation kT T T)
    (h : ∀ r, f (P (algebraMap R S r)) = Q (algebraMap R T r)) {n : ℕ}
    {x : ExteriorAlgebra S Ω[S⁄R]} (hx : x ∈ ⋀[S]^(n + 1) Ω[S⁄R]) :
    f.pullbackContract P Q h x ∈ ⋀[T]^n Ω[T⁄R] := by
  induction f using toAlgHom_induction
  rw [pullbackContract_toAlgHom]
  exact Derivation.pullbackContract_mem_exteriorPower _ hx

/-- For the identity map, contraction is interior multiplication by the discrepancy. -/
@[simp]
theorem pullbackContract_id [Algebra kT S] (P : Derivation kS S S) (Q : Derivation kT S S)
    (h : ∀ r, P (algebraMap R S r) = Q (algebraMap R S r)) (x : ExteriorAlgebra S Ω[S⁄R]) :
    (AlgHom.id R S).pullbackContract P Q h x =
      contractLeft (Q := (0 : QuadraticForm S Ω[S⁄R]))
        (Derivation.pullbackDiscrepancy P Q (R := R) h).liftKaehlerDifferential x := by
  erw [pullbackContract_eq (AlgHom.id R S) (fun s ↦ by simp),
    Derivation.pullbackContract_eq_contractLeft]

/-- The contraction along a composite is the sum of the two transported contractions. -/
theorem pullbackContract_comp {kU U : Type*} [CommRing kU] [CommRing U] [Algebra kU U]
    [Algebra R U] (f : S →ₐ[R] T) (g : T →ₐ[R] U)
    (P : Derivation kS S S) (Q : Derivation kT T T) (W : Derivation kU U U)
    (h : ∀ r, f (P (algebraMap R S r)) = Q (algebraMap R T r))
    (h' : ∀ r, g (Q (algebraMap R T r)) = W (algebraMap R U r))
    (x : ExteriorAlgebra S Ω[S⁄R]) :
    (g.comp f).pullbackContract P W (fun r ↦ (congrArg g (h r)).trans (h' r)) x =
      TauCeti.KaehlerDeRham.map g (f.pullbackContract P Q h x) +
        g.pullbackContract Q W h' (TauCeti.KaehlerDeRham.map f x) := by
  induction f using toAlgHom_induction
  induction g using toAlgHom_induction
  let _ : Algebra S U := ((algebraMap T U).comp (algebraMap S T)).toAlgebra
  have _ : IsScalarTower S T U := IsScalarTower.of_algebraMap_eq' rfl
  have _ : IsScalarTower R S U := .to₁₂₄ R S T U
  erw [pullbackContract_eq ((IsScalarTower.toAlgHom R T U).comp (IsScalarTower.toAlgHom R S T))
    (fun s ↦ IsScalarTower.algebraMap_apply S T U s),
    pullbackContract_toAlgHom, pullbackContract_toAlgHom]
  refine Derivation.pullbackContract_eq_map_add _ _ _ (fun s ↦ ?_) x
  erw [Derivation.pullbackDiscrepancy_apply (R := R) P W,
    Derivation.pullbackDiscrepancy_apply (R := R) P Q h,
    Derivation.pullbackDiscrepancy_apply (R := R) Q W h']
  rw [map_sub, ← IsScalarTower.algebraMap_apply S T U, ← IsScalarTower.algebraMap_apply S T U]
  abel

/-- Pullback discrepancy homotopy along any algebra homomorphism for derivations
agreeing on the base and satisfying the source Kähler lift condition. -/
theorem map_deRhamLieDeriv_sub_eq_extDeriv_pullbackContract_add (f : S →ₐ[R] T)
    (P : Derivation kS S S) (Q : Derivation kT T T)
    (h : ∀ r, f (P (algebraMap R S r)) = Q (algebraMap R T r))
    (hS : ∀ r : R, KaehlerDifferential.D R S (P (algebraMap R S r)) = 0)
    (x : ExteriorAlgebra S Ω[S⁄R]) :
    TauCeti.KaehlerDeRham.map f (P.deRhamLieDeriv hS x) -
      Q.deRhamLieDeriv (f.D_apply_algebraMap_eq_zero_of_commute (Q := Q) hS h)
        (TauCeti.KaehlerDeRham.map f x) =
    extDeriv R T (f.pullbackContract P Q h x) +
      f.pullbackContract P Q h (extDeriv R S x) := by
  induction f using toAlgHom_induction
  rw [pullbackContract_toAlgHom]
  exact Derivation.map_deRhamLieDeriv_sub_eq_extDeriv_pullbackContract_add hS _
    (Derivation.pullbackDiscrepancy_apply P Q h) x

end PullbackHomotopy

end AlgHom
