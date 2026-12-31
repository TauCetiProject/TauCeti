/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.ExteriorPower.Pairing
public import TauCeti.Algebra.Lie.Derivation.Basic
public import TauCeti.RingTheory.Derivation.Lie
public import TauCeti.RingTheory.Kaehler.DeRham.Basic
public import TauCeti.RingTheory.Kaehler.DualDerivation
public import TauCeti.RingTheory.Kaehler.LieDeriv
import TauCeti.LinearAlgebra.CliffordAlgebra.Contraction
import TauCeti.LinearAlgebra.ExteriorAlgebra.AlgebraMapInv
import TauCeti.LinearAlgebra.ExteriorAlgebra.Derivation.Basic
import TauCeti.LinearAlgebra.ExteriorAlgebra.Semilinear.Contraction
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# Lie derivatives on the algebraic de Rham complex

Let `R` and `S` be commutative rings with `[Algebra R S]`, and let `δ : Derivation k S S` be a
`k`-derivation of `S` over any commutative ring `k` with `[Algebra k S]` (without requiring `δ` to
vanish on `R`, covering lifted base/total derivations in a ring tower `k → R → S` as well as
relative derivations `Derivation R S S`).

Whenever `δ` satisfies the Kähler lift condition `∀ r : R, D R S (δ (algebraMap R S r)) = 0`
(studied in `TauCeti.RingTheory.Kaehler.LieDeriv`), its degree-one Kähler Lie derivative
`δ.kaehlerLieDeriv hδ : Module.End k Ω[S⁄R]` extends to an even `k`-linear algebra derivation
`δ.deRhamLieDeriv hδ : Module.End k (ExteriorAlgebra S Ω[S⁄R])` of the algebraic de Rham complex:

* `δ.deRhamLieDeriv hδ` extends `δ` on `S`, acts through `δ.kaehlerLieDeriv hδ` on `1`-forms, and
  satisfies the even Leibniz rule `L (x * y) = L x * y + x * L y`;
* `δ.deRhamLieDeriv hδ` preserves each exterior power `⋀[S]^n Ω[S⁄R]` and each integer degree
  `TauCeti.ExteriorAlgebra.restrictScalarsIntegerGrading R S Ω[S⁄R] p`;
* `δ.deRhamLieDeriv hδ` commutes with `TauCeti.KaehlerDeRham.extDeriv R S`
  (`Derivation.extDeriv_deRhamLieDeriv`) and is uniquely determined as a `k`-linear derivation of
  `ExteriorAlgebra S Ω[S⁄R]` by its action on `S` and commutation with `extDeriv R S` on `S`
  (`Derivation.deRhamLieDeriv_unique`);
* `Derivation.deRhamLieDeriv_commutator_sub_eq_extDeriv_contractLeft_add` gives a homotopy
  between the commutator of two Lie derivatives and the action of a lift of the bracket.
  If the bracket vanishes on base scalars, the commutator takes closed forms to exact forms
  (`Derivation.deRhamLieDeriv_commutator_mem_range_extDeriv`);
* `deRhamLieDeriv` respects linearity in the derivation, naturality along `R`-algebra homomorphisms
  (`Derivation.map_deRhamLieDeriv`), and commutators (`Derivation.deRhamLieDeriv_commutator`), so
  commuting derivations of `S` lift to commuting derivations of `ExteriorAlgebra S Ω[S⁄R]`
  (`Derivation.commute_deRhamLieDeriv_of_lie_eq_zero`).

## Main definitions

* `Derivation.deRhamLieDeriv`: Lie derivative on `ExteriorAlgebra S Ω[S⁄R]` along a `k`-derivation
  `δ : Derivation k S S` satisfying `∀ r : R, D R S (δ (algebraMap R S r)) = 0`.

## Main results

* `Derivation.deRhamLieDeriv_prod_ι_D`: products of eigenforms from a family of coordinates.
* `Derivation.deRhamLieDeriv_pow_succ_mem_range` and
  `Derivation.deRhamLieDeriv_pow_sub_one_mem_range`: positive powers send cycles to boundaries.
* `Derivation.deRhamLieDeriv_mul`, `Derivation.deRhamLieDeriv_smul`: even Leibniz rule and
  `S`-scalar Leibniz rule.
* `Derivation.extDeriv_deRhamLieDeriv`: `extDeriv R S` commutes with `δ.deRhamLieDeriv hδ`.
* `Derivation.deRhamLieDeriv_unique`: uniqueness of `δ.deRhamLieDeriv hδ` as a `k`-derivation of
  `ExteriorAlgebra S Ω[S⁄R]` extending `δ` on `S` and commuting with `extDeriv R S` on `S`.
* `Derivation.deRhamLieDeriv_eq_extDeriv_contractLeft_add`: the Cartan homotopy formula
  `L_δ = d ∘ ι_δ + ι_δ ∘ d` for an `R`-derivation `δ`, where `ι_δ` is contraction with the
  `S`-linear form on `Ω[S⁄R]` that `δ` induces.
* `Derivation.deRhamLieDeriv_smul_derivation`: the Lie derivative along `s • δ` is
  `s L_δ + ds ∧ ι_δ`.
* `Derivation.deRhamLieDeriv_sub_deRhamLieDeriv_eq_extDeriv_contractLeft_add_of_sub_eq`: the
  difference of two lifts, `L_P - L_Q = d ∘ ι_ε + ι_ε ∘ d` for `k`-derivations `P` and `Q` whose
  difference is an `R`-derivation `ε`;
  `Derivation.deRhamLieDeriv_sub_deRhamLieDeriv_mem_range_extDeriv`: hence
  `L_P x - L_Q x` is exact for every closed form `x`, and
  `Derivation.deRhamLieDeriv_eq_extDeriv_contractLeft_of_sub_eq`: if moreover `L_Q x = 0`, then
  `L_P x = d (ι_ε x)`.
* `Derivation.deRhamLieDeriv_congr`, `Derivation.deRhamLieDeriv_zero`,
  `Derivation.deRhamLieDeriv_add`, `Derivation.deRhamLieDeriv_neg`,
  `Derivation.deRhamLieDeriv_sub`, `Derivation.deRhamLieDeriv_sum`,
  `Derivation.smul_deRhamLieDeriv`: congruence and linearity in the derivation.
* `Derivation.deRhamLieDeriv_map_of_tower`: project the absolute Cartan formula to compute
  the relative Lie derivative, even when contraction itself does not descend.
* `Derivation.map_deRhamLieDeriv`: naturality with `TauCeti.KaehlerDeRham.map`.
* `Derivation.map_contractLeft`: naturality of contraction with `TauCeti.KaehlerDeRham.map`
  along an `R`-algebra homomorphism intertwining two `R`-derivations.
* `Derivation.deRhamLieDeriv_commutator`: `(⁅δ₁, δ₂⁆).deRhamLieDeriv` is the commutator of
  `δ₁.deRhamLieDeriv` and `δ₂.deRhamLieDeriv`.
* `Derivation.commute_deRhamLieDeriv_of_lie_eq_zero`: commuting derivations of `S` lift to
  commuting Lie derivatives on `ExteriorAlgebra S Ω[S⁄R]`.
* `Derivation.deRhamLieDeriv_pPow`: in exponential characteristic `p`, the Lie derivative along
  `δ.pPow p` is the `p`-th power of the Lie derivative along `δ`.
* `Derivation.evalForm D E`: the `S`-linear form on `ExteriorAlgebra S Ω[S⁄R]` evaluating a
  `2`-form on two `R`-derivations `D` and `E`.
* `Derivation.evalForm_ι_mul_ι` and `Derivation.pairingDual_ιMulti_two_eq_evalForm`: the value
  `α D * β E - β D * α E` of `α ∧ β` on `D` and `E`, and the pairing with the wedge of the linear
  forms induced by `D` and `E` as the restriction of `D.evalForm E` to `2`-forms.
* `Derivation.evalForm_extDeriv_ι`: the exterior derivative of a `1`-form `ω` takes the value
  `D (ω E) - E (ω D) - ω ⁅D, E⁆` on two `R`-derivations `D` and `E`.
* `Module.Basis.dualDerivation_repr_comm`: the coefficients of a closed `1`-form `∑ ωᵢ dsᵢ` satisfy
  `∂ᵢ ωⱼ = ∂ⱼ ωᵢ`.
* `Derivation.deRhamLieDeriv_eq_of_apply_eq`: two derivations of `S`, over possibly different base
  rings `k` and `k'`, that satisfy the Kähler lift condition and have the same underlying function
  induce the same de Rham Lie derivative.
* `Derivation.deRhamLieDeriv_sub_deRhamLieDeriv_eq_extDeriv_contractLeft_add`: change-of-lift
  Cartan homotopy `L_{δ₁} - L_{δ₂} = d ∘ ι_{δ₁ - δ₂} + ι_{δ₁ - δ₂} ∘ d` for two Kähler-lift
  derivations agreeing on `algebraMap R S` (and the `Derivation.couple` specialization
  `Derivation.Compatible.deRhamLieDeriv_sub_deRhamLieDeriv_eq_extDeriv_contractLeft_add`).
* `Derivation.deRhamLieDeriv_sub_deRhamLieDeriv_eq_extDeriv_contractLeft_of_extDeriv_eq_zero`: on
  a closed relative form, changing the lift changes the Lie derivative by an exact form (and the
  `Derivation.couple` specialization
  `Compatible.deRhamLieDeriv_sub_deRhamLieDeriv_eq_extDeriv_contractLeft_of_extDeriv_eq_zero`).
* `Derivation.algebraMap_smul_deRhamLieDeriv`: scaling a derivation by `algebraMap R S r` scales
  its de Rham Lie derivative on `ExteriorAlgebra S Ω[S⁄R]` by `r : R`.

* `Derivation.deRhamLieDeriv_contractLeft_sub_eq_of_sub_eq`: `[L_P, ι_ε] = ι_η` for a
  `k`-derivation `P` with the Kähler lift condition and an `R`-derivation `ε` whose commutator is
  an `R`-derivation `η`; `Derivation.deRhamLieDeriv_contractLeft_commutator`: hence
  `[L_δ, ι_ε] = ι_[δ,ε]` for `R`-derivations `δ` and `ε`.

## Implementation notes

`Derivation.deRhamLieDeriv` assumes only `[CommRing k]` and `[Algebra k S]` (alongside
`[CommRing R]` and `[Algebra R S]`), without requiring `[Algebra k R]` or `[IsScalarTower k R S]`:
`Ω[S⁄R]` and `ExteriorAlgebra S Ω[S⁄R]` inherit `Module k` and `[IsScalarTower k S _]` directly
from `[Algebra k S]`. The extension from `(δ, δ.kaehlerLieDeriv hδ)` to `ExteriorAlgebra S Ω[S⁄R]`
is obtained from `ExteriorAlgebra.liftTwistedDerivation` with untwisted endomorphism
`σ = AlgHom.id S _`.

## References

* N. Bourbaki, *Algebra*, Chapter III, §10.
* I. M. Anderson, *The Variational Bicomplex*, Chapter 1.
* N. M. Katz, *Algebraic solutions of differential equations (`p`-curvature and the Hodge
  filtration)*, Invent. Math. **18** (1972), 1--118, (3.4.1.2)--(3.4.2.3).
* N. M. Katz and T. Oda, *On the differentiation of de Rham cohomology classes with respect to
  parameters*, J. Math. Kyoto Univ. **8** (1968), 199--213, §3.
-/

public section

open CliffordAlgebra TauCeti.KaehlerDeRham

namespace Derivation

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k R S : Type*} [CommRing k] [CommRing R] [CommRing S] [Algebra k S] [Algebra R S]

/-- **Lie derivative on the algebraic de Rham complex**: for a `k`-derivation `δ : Derivation k S S`
satisfying `∀ r : R, D R S (δ (algebraMap R S r)) = 0`, `δ.deRhamLieDeriv hδ` is the `k`-linear
derivation of `ExteriorAlgebra S Ω[S⁄R]` extending `δ` in degree zero and `δ.kaehlerLieDeriv hδ` in
degree one. -/
noncomputable def deRhamLieDeriv (δ : Derivation k S S)
    (hδ : ∀ r : R, KaehlerDifferential.D R S (δ (algebraMap R S r)) = 0) :
    Module.End k (ExteriorAlgebra S Ω[S⁄R]) :=
  ExteriorAlgebra.liftTwistedDerivation
    (AlgHom.id S (ExteriorAlgebra S Ω[S⁄R]))
    ((Algebra.linearMap S (ExteriorAlgebra S Ω[S⁄R])).compDer δ)
    (fun s ω ↦ by simpa using Algebra.commutes (δ s) (ExteriorAlgebra.ι S ω))
    (((ExteriorAlgebra.ι S).restrictScalars k).comp (δ.kaehlerLieDeriv hδ))
    (fun s ω ↦ by simp [Algebra.smul_def])
    (fun ω ↦ by simp)

/-- On degree-zero elements `algebraMap S _ s`, `δ.deRhamLieDeriv hδ` acts by `δ`. -/
@[simp]
theorem deRhamLieDeriv_algebraMap (δ : Derivation k S S)
    (hδ : ∀ r : R, KaehlerDifferential.D R S (δ (algebraMap R S r)) = 0) (s : S) :
    δ.deRhamLieDeriv hδ (algebraMap S (ExteriorAlgebra S Ω[S⁄R]) s) =
      algebraMap S (ExteriorAlgebra S Ω[S⁄R]) (δ s) := by
  simp [deRhamLieDeriv]

/-- `δ.deRhamLieDeriv hδ` annihilates `1`. -/
@[simp]
theorem deRhamLieDeriv_one (δ : Derivation k S S)
    (hδ : ∀ r : R, KaehlerDifferential.D R S (δ (algebraMap R S r)) = 0) :
    δ.deRhamLieDeriv hδ 1 = 0 := by
  simp [deRhamLieDeriv]

/-- On `1`-forms `ι ω`, `δ.deRhamLieDeriv hδ` acts through `δ.kaehlerLieDeriv hδ`. -/
@[simp]
theorem deRhamLieDeriv_ι (δ : Derivation k S S)
    (hδ : ∀ r : R, KaehlerDifferential.D R S (δ (algebraMap R S r)) = 0) (ω : Ω[S⁄R]) :
    δ.deRhamLieDeriv hδ (ExteriorAlgebra.ι S ω) =
      ExteriorAlgebra.ι S (δ.kaehlerLieDeriv hδ ω) := by
  simp [deRhamLieDeriv]

/-- **Even Leibniz rule** for `δ.deRhamLieDeriv hδ` on exterior products. -/
@[simp]
theorem deRhamLieDeriv_mul (δ : Derivation k S S)
    (hδ : ∀ r : R, KaehlerDifferential.D R S (δ (algebraMap R S r)) = 0)
    (x y : ExteriorAlgebra S Ω[S⁄R]) :
    δ.deRhamLieDeriv hδ (x * y) =
      δ.deRhamLieDeriv hδ x * y + x * δ.deRhamLieDeriv hδ y :=
  ExteriorAlgebra.liftTwistedDerivation_mul _ _ _ _ _ _ x y

/-- `δ.deRhamLieDeriv hδ` belongs to the Lie algebra of `k`-derivations of
`ExteriorAlgebra S Ω[S⁄R]`. -/
theorem deRhamLieDeriv_mem_derivationLieAlgebra (δ : Derivation k S S)
    (hδ : ∀ r : R, KaehlerDifferential.D R S (δ (algebraMap R S r)) = 0) :
    δ.deRhamLieDeriv hδ ∈ TauCeti.derivationLieAlgebra k (ExteriorAlgebra S Ω[S⁄R]) :=
  TauCeti.mem_derivationLieAlgebra.mpr (δ.deRhamLieDeriv_mul hδ)

/-- Scalar multiplication by `s : S` obeys `L_δ (s • x) = δ s • x + s • L_δ x`. -/
@[simp]
theorem deRhamLieDeriv_smul (δ : Derivation k S S)
    (hδ : ∀ r : R, KaehlerDifferential.D R S (δ (algebraMap R S r)) = 0)
    (s : S) (x : ExteriorAlgebra S Ω[S⁄R]) :
    δ.deRhamLieDeriv hδ (s • x) = δ s • x + s • δ.deRhamLieDeriv hδ x := by
  simp [deRhamLieDeriv, ← Algebra.smul_def]

/-- `δ.deRhamLieDeriv hδ` preserves each exterior power `⋀[S]^n Ω[S⁄R]`. -/
theorem deRhamLieDeriv_mem_exteriorPower (δ : Derivation k S S)
    (hδ : ∀ r : R, KaehlerDifferential.D R S (δ (algebraMap R S r)) = 0)
    {n : ℕ} {x : ExteriorAlgebra S Ω[S⁄R]} (hx : x ∈ ⋀[S]^n Ω[S⁄R]) :
    δ.deRhamLieDeriv hδ x ∈ ⋀[S]^n Ω[S⁄R] :=
  ExteriorAlgebra.liftTwistedDerivation_mem_exteriorPower _ _ _ _ _ _ (r := 0)
    (fun ω ↦ by simp)
    (fun s ↦ by
      rw [_root_.ExteriorAlgebra.exteriorPower, pow_zero]
      exact Submodule.algebraMap_mem (δ s))
    (fun ω ↦ by simp)
    hx

/-- `δ.deRhamLieDeriv hδ` preserves each homogeneous piece of the integer grading. -/
theorem deRhamLieDeriv_mem_grading (δ : Derivation k S S)
    (hδ : ∀ r : R, KaehlerDifferential.D R S (δ (algebraMap R S r)) = 0)
    {p : ℤ} {x : ExteriorAlgebra S Ω[S⁄R]}
    (hx : x ∈ TauCeti.ExteriorAlgebra.restrictScalarsIntegerGrading R S Ω[S⁄R] p) :
    δ.deRhamLieDeriv hδ x ∈ TauCeti.ExteriorAlgebra.restrictScalarsIntegerGrading R S Ω[S⁄R] p := by
  simpa [deRhamLieDeriv] using (TauCeti.ExteriorAlgebra.mem_restrictScalarsIntegerGrading_iff
      (S := R) (R := S) (M := Ω[S⁄R])).mpr <|
    ExteriorAlgebra.liftTwistedDerivation_mem_integerGrading _ _ _ _ _ _ (r := 0)
      (fun ω ↦ by simpa using TauCeti.ExteriorAlgebra.ι_mem_integerGrading_one ω)
      (fun s ↦ by
        simpa using TauCeti.ExteriorAlgebra.algebraMap_mem_restrictScalarsIntegerGrading_zero
          (S := R) (M := Ω[S⁄R]) (δ s))
      (fun ω ↦ by
        simpa using TauCeti.ExteriorAlgebra.ι_mem_integerGrading_one (δ.kaehlerLieDeriv hδ ω))
      (TauCeti.ExteriorAlgebra.mem_restrictScalarsIntegerGrading_iff.mp hx)

/-- `δ.deRhamLieDeriv hδ` commutes with the grade involution on `ExteriorAlgebra S Ω[S⁄R]`. -/
theorem deRhamLieDeriv_involute (δ : Derivation k S S)
    (hδ : ∀ r : R, KaehlerDifferential.D R S (δ (algebraMap R S r)) = 0)
    (x : ExteriorAlgebra S Ω[S⁄R]) :
    δ.deRhamLieDeriv hδ (involute (Q := (0 : QuadraticForm S Ω[S⁄R])) x) =
      involute (Q := (0 : QuadraticForm S Ω[S⁄R])) (δ.deRhamLieDeriv hδ x) := by
  simpa using ExteriorAlgebra.map_involute_of_map_mem_integerGrading (δ.deRhamLieDeriv hδ)
    0 (fun hx ↦ by
      simpa using δ.deRhamLieDeriv_mem_grading hδ
        (TauCeti.ExteriorAlgebra.mem_restrictScalarsIntegerGrading_iff.mpr hx)) x

/-- **The exterior derivative commutes with the Lie derivative** on `ExteriorAlgebra S Ω[S⁄R]`. -/
theorem extDeriv_deRhamLieDeriv (δ : Derivation k S S)
    (hδ : ∀ r : R, KaehlerDifferential.D R S (δ (algebraMap R S r)) = 0)
    (x : ExteriorAlgebra S Ω[S⁄R]) :
    extDeriv R S (δ.deRhamLieDeriv hδ x) = δ.deRhamLieDeriv hδ (extDeriv R S x) := by
  induction x using TauCeti.KaehlerDeRham.inductionOn with
  | algebraMap s => simp
  | ι_D s => simp
  | mul x y ihx ihy =>
    simp only [deRhamLieDeriv_mul, extDeriv_mul, map_add, ihx, ihy, deRhamLieDeriv_involute]
    abel
  | add x y ihx ihy => simp [ihx, ihy]

/-- **Uniqueness of the Lie derivative on the algebraic de Rham complex**: `δ.deRhamLieDeriv hδ`
is the unique `k`-linear algebra derivation of `ExteriorAlgebra S Ω[S⁄R]` that extends `δ` on `S`
and commutes with `extDeriv R S` on `S`. -/
theorem deRhamLieDeriv_unique (δ : Derivation k S S)
    (hδ : ∀ r : R, KaehlerDifferential.D R S (δ (algebraMap R S r)) = 0)
    {L : Module.End k (ExteriorAlgebra S Ω[S⁄R])}
    (hder : L ∈ TauCeti.derivationLieAlgebra k (ExteriorAlgebra S Ω[S⁄R]))
    (halg : ∀ s : S,
      L (algebraMap S (ExteriorAlgebra S Ω[S⁄R]) s) =
        algebraMap S (ExteriorAlgebra S Ω[S⁄R]) (δ s))
    (hcomm : ∀ s : S,
      extDeriv R S (L (algebraMap S (ExteriorAlgebra S Ω[S⁄R]) s)) =
        L (extDeriv R S (algebraMap S (ExteriorAlgebra S Ω[S⁄R]) s))) :
    L = δ.deRhamLieDeriv hδ := by
  have hleib := TauCeti.mem_derivationLieAlgebra.mp hder
  refine LinearMap.ext fun x ↦ ?_
  induction x using TauCeti.KaehlerDeRham.inductionOn with
  | algebraMap s => rw [halg, deRhamLieDeriv_algebraMap]
  | ι_D s =>
    rw [← extDeriv_algebraMap, ← hcomm, halg]
    simp
  | mul x y ihx ihy => rw [hleib, deRhamLieDeriv_mul, ihx, ihy]
  | add x y ihx ihy => rw [map_add, map_add, ihx, ihy]

/-- **The Cartan homotopy formula.** For an `R`-derivation `δ` of `S`, the Lie derivative along `δ`
is `d ∘ ι_δ + ι_δ ∘ d`, where `ι_δ` is contraction with the `S`-linear form
`δ.liftKaehlerDifferential` on `Ω[S⁄R]` induced by `δ`. In particular `L_δ` is null-homotopic on
the de Rham complex. -/
theorem deRhamLieDeriv_eq_extDeriv_contractLeft_add (δ : Derivation R S S)
    (hδ : ∀ r : R, KaehlerDifferential.D R S (δ (algebraMap R S r)) = 0)
    (x : ExteriorAlgebra S Ω[S⁄R]) :
    δ.deRhamLieDeriv hδ x =
      extDeriv R S (contractLeft (Q := (0 : QuadraticForm S Ω[S⁄R]))
          δ.liftKaehlerDifferential x) +
        contractLeft (Q := (0 : QuadraticForm S Ω[S⁄R])) δ.liftKaehlerDifferential
          (extDeriv R S x) := by
  let κ := (contractLeft (Q := (0 : QuadraticForm S Ω[S⁄R]))
    δ.liftKaehlerDifferential).restrictScalars R
  refine LinearMap.congr_fun (δ.deRhamLieDeriv_unique hδ
    (L := extDeriv R S ∘ₗ κ + κ ∘ₗ extDeriv R S)
    (TauCeti.mem_derivationLieAlgebra.mpr fun x y ↦ ?_) (fun s ↦ ?_) (fun s ↦ ?_)).symm x
  · -- `d` and `ι_δ` are both derivations twisted by the grade involution, so their
    -- anticommutator is an untwisted derivation.
    simp only [κ, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      contractLeft_mul, extDeriv_mul, map_add, involute_contractLeft, extDeriv_involute,
      involute_involute, neg_mul, mul_add, add_mul]
    abel
  · simp [κ]
  · simp [κ]

/-- **Scaling a vector field.** The Lie derivative along `s • δ` is `s` times the
Lie derivative along `δ`, plus exterior multiplication by `ds` after contraction by `δ`. -/
theorem deRhamLieDeriv_smul_derivation (δ : Derivation R S S) (s : S)
    (x : ExteriorAlgebra S Ω[S⁄R]) :
    (s • δ).deRhamLieDeriv (fun r ↦ by simp) x =
      s • δ.deRhamLieDeriv (fun r ↦ by simp) x +
        ExteriorAlgebra.ι S (KaehlerDifferential.D R S s) *
          contractLeft (Q := (0 : QuadraticForm S Ω[S⁄R])) δ.liftKaehlerDifferential x := by
  have hLift : (s • δ).liftKaehlerDifferential = s • δ.liftKaehlerDifferential := by
    apply Derivation.liftKaehlerDifferential_unique
    ext t
    simp
  rw [deRhamLieDeriv_eq_extDeriv_contractLeft_add,
    deRhamLieDeriv_eq_extDeriv_contractLeft_add]
  rw [hLift, (contractLeft (Q := (0 : QuadraticForm S Ω[S⁄R]))).map_smul,
    LinearMap.smul_apply, LinearMap.smul_apply, extDeriv_smul, smul_add]
  abel

/-- `deRhamLieDeriv` depends only on the derivation, not on the lift-condition proof. -/
theorem deRhamLieDeriv_congr {δ₁ δ₂ : Derivation k S S}
    (h₁ : ∀ r : R, KaehlerDifferential.D R S (δ₁ (algebraMap R S r)) = 0)
    (h₂ : ∀ r : R, KaehlerDifferential.D R S (δ₂ (algebraMap R S r)) = 0)
    (h : δ₁ = δ₂) :
    δ₁.deRhamLieDeriv h₁ = δ₂.deRhamLieDeriv h₂ := by
  subst h
  rfl

/-- `deRhamLieDeriv` maps the zero derivation to zero. -/
@[simp]
theorem deRhamLieDeriv_zero
    (h₀ : ∀ r : R, KaehlerDifferential.D R S ((0 : Derivation k S S) (algebraMap R S r)) = 0) :
    (0 : Derivation k S S).deRhamLieDeriv h₀ = 0 :=
  ((0 : Derivation k S S).deRhamLieDeriv_unique h₀ (Submodule.zero_mem _)
    (fun _ ↦ by simp) (fun _ ↦ by simp)).symm

/-- `deRhamLieDeriv` is additive in the derivation `δ`. -/
theorem deRhamLieDeriv_add {δ₁ δ₂ : Derivation k S S}
    (h₁ : ∀ r : R, KaehlerDifferential.D R S (δ₁ (algebraMap R S r)) = 0)
    (h₂ : ∀ r : R, KaehlerDifferential.D R S (δ₂ (algebraMap R S r)) = 0) :
    (δ₁ + δ₂).deRhamLieDeriv (D_add_algebraMap_eq_zero h₁ h₂) =
      δ₁.deRhamLieDeriv h₁ + δ₂.deRhamLieDeriv h₂ := by
  symm
  refine deRhamLieDeriv_unique (δ₁ + δ₂) _
    (Submodule.add_mem _ (δ₁.deRhamLieDeriv_mem_derivationLieAlgebra h₁)
      (δ₂.deRhamLieDeriv_mem_derivationLieAlgebra h₂))
    (fun s ↦ by simp)
    fun s ↦ by simp

/-- `deRhamLieDeriv` respects negation of the derivation `δ`. -/
theorem deRhamLieDeriv_neg {δ : Derivation k S S}
    (hδ : ∀ r : R, KaehlerDifferential.D R S (δ (algebraMap R S r)) = 0) :
    (-δ).deRhamLieDeriv (D_neg_algebraMap_eq_zero hδ) = -δ.deRhamLieDeriv hδ := by
  symm
  refine deRhamLieDeriv_unique (-δ) _
    (Submodule.neg_mem _ (δ.deRhamLieDeriv_mem_derivationLieAlgebra hδ))
    (fun s ↦ by simp)
    fun s ↦ by simp

/-- `deRhamLieDeriv` respects subtraction of derivations. -/
theorem deRhamLieDeriv_sub {δ₁ δ₂ : Derivation k S S}
    (h₁ : ∀ r : R, KaehlerDifferential.D R S (δ₁ (algebraMap R S r)) = 0)
    (h₂ : ∀ r : R, KaehlerDifferential.D R S (δ₂ (algebraMap R S r)) = 0) :
    (δ₁ - δ₂).deRhamLieDeriv (D_sub_algebraMap_eq_zero h₁ h₂) =
      δ₁.deRhamLieDeriv h₁ - δ₂.deRhamLieDeriv h₂ := by
  rw [deRhamLieDeriv_congr _ (D_add_algebraMap_eq_zero h₁ (D_neg_algebraMap_eq_zero h₂))
    (sub_eq_add_neg δ₁ δ₂), deRhamLieDeriv_add h₁ (D_neg_algebraMap_eq_zero h₂),
    deRhamLieDeriv_neg h₂, ← sub_eq_add_neg]

/-- `deRhamLieDeriv` respects finite sums of derivations. -/
theorem deRhamLieDeriv_sum {ι : Type*} (t : Finset ι) (δ : ι → Derivation k S S)
    (hδ : ∀ i ∈ t, ∀ r : R, KaehlerDifferential.D R S (δ i (algebraMap R S r)) = 0) :
    (∑ i ∈ t, δ i).deRhamLieDeriv (D_sum_algebraMap_eq_zero t δ hδ) =
      ∑ i ∈ t.attach, (δ i.val).deRhamLieDeriv (hδ i.val i.property) := by
  symm
  refine deRhamLieDeriv_unique (∑ i ∈ t, δ i) _
    (Submodule.sum_mem _ fun i _ ↦
      (δ i.val).deRhamLieDeriv_mem_derivationLieAlgebra (hδ i.val i.property))
    (fun s ↦ by simp [Finset.sum_attach t (fun i ↦ algebraMap S _ (δ i s))])
    fun s ↦ by simp [map_sum]

/-- In a scalar tower `k → R → S`, `deRhamLieDeriv` is `k`-linear in the derivation `δ`. -/
theorem smul_deRhamLieDeriv [Algebra k R] [IsScalarTower k R S] (c : k) {δ : Derivation k S S}
    (hδ : ∀ r : R, KaehlerDifferential.D R S (δ (algebraMap R S r)) = 0) :
    (c • δ).deRhamLieDeriv (D_smul_algebraMap_eq_zero c hδ) = c • δ.deRhamLieDeriv hδ := by
  symm
  refine deRhamLieDeriv_unique (c • δ) _
    (Submodule.smul_mem _ c (δ.deRhamLieDeriv_mem_derivationLieAlgebra hδ))
    (fun s ↦ ?_) fun s ↦ ?_
  · rw [LinearMap.smul_apply, deRhamLieDeriv_algebraMap, _root_.smul_apply,
      Algebra.algebraMap_eq_smul_one, ← smul_assoc, ← Algebra.algebraMap_eq_smul_one]
  · simp only [LinearMap.smul_apply]
    rw [← IsScalarTower.algebraMap_smul R c, LinearMap.map_smul, extDeriv_deRhamLieDeriv,
      IsScalarTower.algebraMap_smul]

/-- **Naturality of `deRhamLieDeriv` along an `R`-algebra homomorphism**: if `f : A →ₐ[R] B`
intertwines derivations `δA` and `δB`, then `TauCeti.KaehlerDeRham.map f` intertwines their
de Rham Lie derivatives. -/
theorem map_deRhamLieDeriv {kA kB R A B : Type*}
    [CommRing kA] [CommRing kB] [CommRing R] [CommRing A] [CommRing B]
    [Algebra kA A] [Algebra kB B] [Algebra R A] [Algebra R B]
    (f : A →ₐ[R] B) {δA : Derivation kA A A} {δB : Derivation kB B B}
    (hA : ∀ r : R, KaehlerDifferential.D R A (δA (algebraMap R A r)) = 0)
    (hB : ∀ r : R, KaehlerDifferential.D R B (δB (algebraMap R B r)) = 0)
    (hf : ∀ a : A, f (δA a) = δB (f a)) (x : ExteriorAlgebra A Ω[A⁄R]) :
    TauCeti.KaehlerDeRham.map f (δA.deRhamLieDeriv hA x) =
      δB.deRhamLieDeriv hB (TauCeti.KaehlerDeRham.map f x) := by
  induction x using TauCeti.KaehlerDeRham.inductionOn with
  | algebraMap a => simp [hf]
  | ι_D a =>
    simp only [deRhamLieDeriv_ι, kaehlerLieDeriv_D, map_ι, KaehlerDifferential.mapSemilinear_D, hf]
  | mul x y ihx ihy => simp [ihx, ihy]
  | add x y ihx ihy => simp [ihx, ihy]

/-- Compute the relative action of a lift by projecting the absolute Cartan formula.
The derivation need only send the base to relative constants. -/
theorem deRhamLieDeriv_map_of_tower {k R S : Type*} [CommRing k] [CommRing R] [CommRing S]
    [Algebra k R] [Algebra k S] [Algebra R S] [IsScalarTower k R S]
    (P : Derivation k S S) (hP : ∀ r : R, KaehlerDifferential.D R S (P (algebraMap R S r)) = 0)
    (x : ExteriorAlgebra S Ω[S⁄k]) :
    P.deRhamLieDeriv hP (ExteriorAlgebra.map (KaehlerDifferential.map k R S S) x) =
      ExteriorAlgebra.map (KaehlerDifferential.map k R S S)
        (extDeriv k S (contractLeft (Q := (0 : QuadraticForm S Ω[S⁄k]))
          P.liftKaehlerDifferential x) +
        contractLeft (Q := (0 : QuadraticForm S Ω[S⁄k])) P.liftKaehlerDifferential
          (extDeriv k S x)) := by
  rw [← P.deRhamLieDeriv_eq_extDeriv_contractLeft_add (D_apply_algebraMap_eq_zero P)]
  induction x using TauCeti.KaehlerDeRham.inductionOn with
  | algebraMap a => simp
  | ι_D a => simp [KaehlerDifferential.map_D]
  | mul x y hx hy => simp [hx, hy]
  | add x y hx hy => simp [hx, hy]

/-- **The difference of two lifts.** Let `P` and `Q` be `k`-derivations of `S` whose difference is
an `R`-derivation `ε`, for instance two lifts of the same derivation of `R` in a tower
`k → R → S`. Then `L_P - L_Q = d ∘ ι_ε + ι_ε ∘ d` on the algebraic de Rham complex, where `ι_ε` is
contraction with the `S`-linear form `ε.liftKaehlerDifferential` on `Ω[S⁄R]` induced by `ε`. -/
theorem deRhamLieDeriv_sub_deRhamLieDeriv_eq_extDeriv_contractLeft_add_of_sub_eq
    {P Q : Derivation k S S} {ε : Derivation R S S}
    (hP : ∀ r : R, KaehlerDifferential.D R S (P (algebraMap R S r)) = 0)
    (hε : ∀ s, P s - Q s = ε s) (x : ExteriorAlgebra S Ω[S⁄R]) :
    P.deRhamLieDeriv hP x - Q.deRhamLieDeriv (D_algebraMap_eq_zero_of_sub_eq hP hε) x =
      extDeriv R S (contractLeft (Q := (0 : QuadraticForm S Ω[S⁄R])) ε.liftKaehlerDifferential x) +
        contractLeft (Q := (0 : QuadraticForm S Ω[S⁄R])) ε.liftKaehlerDifferential
          (extDeriv R S x) := by
  have h := map_deRhamLieDeriv (AlgHom.id R S) (D_apply_algebraMap_eq_zero ε)
    (D_sub_algebraMap_eq_zero hP (D_algebraMap_eq_zero_of_sub_eq hP hε))
    (fun s ↦ by simp [sub_apply, hε]) x
  simp only [TauCeti.KaehlerDeRham.map_id, TauCeti.DGAlgHom.id_apply] at h
  rw [← LinearMap.sub_apply, ← deRhamLieDeriv_sub, ← h,
    deRhamLieDeriv_eq_extDeriv_contractLeft_add]

/-- If the difference of two `k`-derivations `P` and `Q` of `S` is an `R`-derivation `ε`, then for
a closed form `x` the difference `L_P x - L_Q x` is exact (it is `d (ι_ε x)`). Together with
`Derivation.extDeriv_deRhamLieDeriv`, this says that `L_P` and `L_Q` induce the same map on de Rham
cohomology. -/
theorem deRhamLieDeriv_sub_deRhamLieDeriv_mem_range_extDeriv {P Q : Derivation k S S}
    {ε : Derivation R S S} (hP : ∀ r : R, KaehlerDifferential.D R S (P (algebraMap R S r)) = 0)
    (hε : ∀ s, P s - Q s = ε s) {x : ExteriorAlgebra S Ω[S⁄R]} (hx : extDeriv R S x = 0) :
    P.deRhamLieDeriv hP x - Q.deRhamLieDeriv (D_algebraMap_eq_zero_of_sub_eq hP hε) x ∈
      LinearMap.range (extDeriv R S) := by
  rw [deRhamLieDeriv_sub_deRhamLieDeriv_eq_extDeriv_contractLeft_add_of_sub_eq hP hε, hx,
    map_zero, add_zero]
  exact LinearMap.mem_range_self _ _

/-- If two derivations `P` and `Q` of `S` differ by the `R`-derivation `ε`, then
`L_P x = d (ι_ε x)` for every closed form `x` with `L_Q x = 0`. -/
theorem deRhamLieDeriv_eq_extDeriv_contractLeft_of_sub_eq {P Q : Derivation k S S}
    {ε : Derivation R S S} (hP : ∀ r : R, KaehlerDifferential.D R S (P (algebraMap R S r)) = 0)
    (hε : ∀ s, P s - Q s = ε s) {x : ExteriorAlgebra S Ω[S⁄R]} (hx : extDeriv R S x = 0)
    (hQx : Q.deRhamLieDeriv (D_algebraMap_eq_zero_of_sub_eq hP hε) x = 0) :
    P.deRhamLieDeriv hP x =
      extDeriv R S (contractLeft (Q := (0 : QuadraticForm S Ω[S⁄R]))
        ε.liftKaehlerDifferential x) := by
  have h := deRhamLieDeriv_sub_deRhamLieDeriv_eq_extDeriv_contractLeft_add_of_sub_eq hP hε x
  rwa [hQx, hx, map_zero, sub_zero, add_zero] at h

/-- **Lie bracket preservation (`L_{⁅δ₁, δ₂⁆} = [L_{δ₁}, L_{δ₂}]`)**: the Lie derivative of a
commutator of `k`-derivations of `S` is the commutator of their Lie derivatives on
`ExteriorAlgebra S Ω[S⁄R]`. -/
theorem deRhamLieDeriv_commutator {δ₁ δ₂ : Derivation k S S}
    (h₁ : ∀ r : R, KaehlerDifferential.D R S (δ₁ (algebraMap R S r)) = 0)
    (h₂ : ∀ r : R, KaehlerDifferential.D R S (δ₂ (algebraMap R S r)) = 0) :
    (⁅δ₁, δ₂⁆).deRhamLieDeriv (D_commutator_algebraMap_eq_zero h₁ h₂) =
      (δ₁.deRhamLieDeriv h₁).comp (δ₂.deRhamLieDeriv h₂) -
        (δ₂.deRhamLieDeriv h₂).comp (δ₁.deRhamLieDeriv h₁) := by
  let L₁ : TauCeti.derivationLieAlgebra k (ExteriorAlgebra S Ω[S⁄R]) :=
    ⟨δ₁.deRhamLieDeriv h₁, δ₁.deRhamLieDeriv_mem_derivationLieAlgebra h₁⟩
  let L₂ : TauCeti.derivationLieAlgebra k (ExteriorAlgebra S Ω[S⁄R]) :=
    ⟨δ₂.deRhamLieDeriv h₂, δ₂.deRhamLieDeriv_mem_derivationLieAlgebra h₂⟩
  have hbr : (⁅L₁, L₂⁆ : TauCeti.derivationLieAlgebra k (ExteriorAlgebra S Ω[S⁄R])).val =
      (δ₁.deRhamLieDeriv h₁).comp (δ₂.deRhamLieDeriv h₂) -
        (δ₂.deRhamLieDeriv h₂).comp (δ₁.deRhamLieDeriv h₁) :=
    LinearMap.ext fun _ ↦ by
      simp [LieSubalgebra.coe_bracket, Ring.lie_def, _root_.mul_apply_eq_comp, L₁, L₂]
  rw [← hbr]
  symm
  refine deRhamLieDeriv_unique ⁅δ₁, δ₂⁆ _ ⁅L₁, L₂⁆.property (fun s ↦ ?_) (fun s ↦ ?_)
  · simp [hbr, Derivation.commutator_apply]
  · simp [hbr]

/-- **The `p`-th power identity `(L_δ)^p = L_{δ^p}`.** In exponential characteristic `p`, the
Lie derivative on `ExteriorAlgebra S Ω[S⁄R]` along the `p`-th power `δ.pPow p` of `δ` is the
`p`-th power of the Lie derivative along `δ` (Katz, (3.4.2.3)). Here `δ` need not vanish on `R`,
so this also covers the relative Lie derivative of a compatible pair of derivations. -/
theorem deRhamLieDeriv_pPow (p : ℕ) [ExpChar S p] (δ : Derivation k S S)
    (hδ : ∀ r : R, KaehlerDifferential.D R S (δ (algebraMap R S r)) = 0) :
    (δ.pPow p).deRhamLieDeriv (D_pPow_algebraMap_eq_zero p hδ) = δ.deRhamLieDeriv hδ ^ p := by
  symm
  refine deRhamLieDeriv_unique _ _ ?_ (fun s ↦ ?_) (fun s ↦ ?_)
  · rcases expChar_is_prime_or_one S p with hp | rfl
    · have : CharP S p := (expChar_prime_iff S hp).mp ‹ExpChar S p›
      have : Fact p.Prime := ⟨hp⟩
      exact TauCeti.derivationLieAlgebra.pow_mem_of_nsmul_eq_zero
        ⟨_, δ.deRhamLieDeriv_mem_derivationLieAlgebra hδ⟩
        (Module.nsmul_eq_zero_of_natCast_eq_zero (CharP.cast_eq_zero S p))
    · rw [pow_one]
      exact δ.deRhamLieDeriv_mem_derivationLieAlgebra hδ
  · rw [pow_apply_eq_iterate, pPow_apply]
    exact (Function.Semiconj.iterate_right
      (fun s ↦ (δ.deRhamLieDeriv_algebraMap hδ s).symm) p s).symm
  · rw [pow_apply_eq_iterate, pow_apply_eq_iterate]
    exact Function.Semiconj.iterate_right (δ.extDeriv_deRhamLieDeriv hδ) p _

/-- **Commuting derivations lift to commuting Lie derivatives** on the algebraic de Rham complex. -/
theorem commute_deRhamLieDeriv_of_lie_eq_zero {δ₁ δ₂ : Derivation k S S}
    (h₁ : ∀ r : R, KaehlerDifferential.D R S (δ₁ (algebraMap R S r)) = 0)
    (h₂ : ∀ r : R, KaehlerDifferential.D R S (δ₂ (algebraMap R S r)) = 0)
    (hcomm : ⁅δ₁, δ₂⁆ = 0) :
    Function.Commute (δ₁.deRhamLieDeriv h₁) (δ₂.deRhamLieDeriv h₂) := by
  intro x
  have h := LinearMap.congr_fun (deRhamLieDeriv_commutator h₁ h₂) x
  rw [deRhamLieDeriv_congr _ (fun _ ↦ by simp) hcomm] at h
  simp only [deRhamLieDeriv_zero, LinearMap.zero_apply, LinearMap.sub_apply,
    LinearMap.comp_apply] at h
  exact sub_eq_zero.mp h.symm

/-- **Evaluation of a form on two derivations.** The `S`-linear form on `ExteriorAlgebra S Ω[S⁄R]`
that contracts with the `S`-linear form `D.liftKaehlerDifferential` induced by `D`, then with
`E.liftKaehlerDifferential`, and takes the constant term. On `α ∧ β` it is
`α D * β E - β D * α E`, the value of the `2`-form `α ∧ β` on `D` and `E`. -/
noncomputable def evalForm (D E : Derivation R S S) : ExteriorAlgebra S Ω[S⁄R] →ₗ[S] S :=
  ExteriorAlgebra.algebraMapInv.toLinearMap ∘ₗ
    contractLeft (Q := (0 : QuadraticForm S Ω[S⁄R])) E.liftKaehlerDifferential ∘ₗ
      contractLeft (Q := (0 : QuadraticForm S Ω[S⁄R])) D.liftKaehlerDifferential

/-- `D.evalForm E` contracts with `D`, then with `E`, and takes the constant term. -/
theorem evalForm_apply (D E : Derivation R S S) (x : ExteriorAlgebra S Ω[S⁄R]) :
    D.evalForm E x = ExteriorAlgebra.algebraMapInv
      (contractLeft E.liftKaehlerDifferential (contractLeft D.liftKaehlerDifferential x)) :=
  (rfl)

/-- **The value of `α ∧ β` on two derivations.** `D.evalForm E` takes the `2`-form `α ∧ β` to
`α D * β E - β D * α E`. -/
@[simp]
theorem evalForm_ι_mul_ι (D E : Derivation R S S) (α β : Ω[S⁄R]) :
    D.evalForm E (ExteriorAlgebra.ι S α * ExteriorAlgebra.ι S β) =
      D.liftKaehlerDifferential α * E.liftKaehlerDifferential β -
        D.liftKaehlerDifferential β * E.liftKaehlerDifferential α :=
  ExteriorAlgebra.algebraMapInv_contractLeft_contractLeft_ι_mul_ι _ _ α β

/-- **Pairing with `D ∧ E` evaluates `2`-forms on `D` and `E`.** The pairing
`exteriorPower.pairingDual` with the wedge of the linear forms induced by `D` and `E` is the
restriction of `D.evalForm E` to `⋀² Ω[S⁄R]`. -/
theorem pairingDual_ιMulti_two_eq_evalForm (D E : Derivation R S S) :
    exteriorPower.pairingDual S Ω[S⁄R] 2
        (exteriorPower.ιMulti S 2 ![D.liftKaehlerDifferential, E.liftKaehlerDifferential]) =
      D.evalForm E ∘ₗ (⋀[S]^2 Ω[S⁄R]).subtype :=
  LinearMap.ext fun x ↦ exteriorPower.pairingDual_ιMulti_two_apply _ _ x

/-- **The exterior derivative of a `1`-form on two derivations.** For `R`-derivations `D` and `E` of
`S` and a `1`-form `ω`, evaluating `dω` on `D` and `E` gives `D (ω E) - E (ω D) - ω ⁅D, E⁆`, where
`ω D` is the value at `ω` of the `S`-linear form `D.liftKaehlerDifferential` on `Ω[S⁄R]` that `D`
induces. -/
theorem evalForm_extDeriv_ι (D E : Derivation R S S) (ω : Ω[S⁄R]) :
    D.evalForm E (extDeriv R S (ExteriorAlgebra.ι S ω)) =
      D (E.liftKaehlerDifferential ω) - E (D.liftKaehlerDifferential ω) -
        ⁅D, E⁆.liftKaehlerDifferential ω := by
  rw [evalForm_apply]
  induction ω using KaehlerDifferential.inductionOn with
  | D s => simp [Derivation.commutator_apply]
  | smul s ω ih =>
    simp only [LinearMap.map_smul, extDeriv_smul, map_add, AlgHom.map_smul_of_tower,
      ExteriorAlgebra.algebraMapInv_contractLeft_contractLeft_ι_mul_ι, ih, smul_eq_mul,
      Derivation.liftKaehlerDifferential_comp_D, Derivation.leibniz]
    ring
  | add ω ω' ih ih' =>
    simp only [map_add, ih, ih']
    ring

/-- **Cross-derivatives of a closed `1`-form.** If `b` is the basis `ds_i` of exact differentials
and the `1`-form `ω = ∑ ω_i ds_i` is closed, then `∂_i ω_j = ∂_j ω_i`. -/
theorem _root_.Module.Basis.dualDerivation_repr_comm {ι : Type*} {b : Module.Basis ι S Ω[S⁄R]}
    {s : ι → S} (hs : ∀ i, KaehlerDifferential.D R S (s i) = b i) {ω : Ω[S⁄R]}
    (hω : extDeriv R S (ExteriorAlgebra.ι S ω) = 0) (i j : ι) :
    b.dualDerivation i (b.repr ω j) = b.dualDerivation j (b.repr ω i) := by
  have h := (b.dualDerivation i).evalForm_extDeriv_ι (b.dualDerivation j) ω
  simp only [hω, map_zero, b.lie_dualDerivation_eq_zero hs, liftKaehlerDifferential_zero,
    LinearMap.zero_apply, sub_zero, b.liftKaehlerDifferential_dualDerivation, b.coord_apply] at h
  exact sub_eq_zero.mp h.symm

/-- **Cartan commutator for a lift.** Let `P` be a `k`-derivation of `S` that satisfies the Kähler
lift condition, for instance a lift of a derivation of `R`, and let `ε` be an `R`-derivation of `S`.
If the commutator of `P` and `ε` is an `R`-derivation `η`, then the commutator of the Lie derivative
along `P` and contraction along `ε` is contraction along `η`. -/
theorem deRhamLieDeriv_contractLeft_sub_eq_of_sub_eq {P : Derivation k S S}
    {ε η : Derivation R S S}
    (hP : ∀ r : R, KaehlerDifferential.D R S (P (algebraMap R S r)) = 0)
    (hη : ∀ s, P (ε s) - ε (P s) = η s) (x : ExteriorAlgebra S Ω[S⁄R]) :
    P.deRhamLieDeriv hP
        (contractLeft (Q := (0 : QuadraticForm S Ω[S⁄R])) ε.liftKaehlerDifferential x) -
      contractLeft (Q := (0 : QuadraticForm S Ω[S⁄R])) ε.liftKaehlerDifferential
        (P.deRhamLieDeriv hP x) =
      contractLeft (Q := (0 : QuadraticForm S Ω[S⁄R])) η.liftKaehlerDifferential x := by
  induction x using TauCeti.KaehlerDeRham.inductionOn with
  | algebraMap s => simp
  | ι_D s => simp [← hη]
  | mul x y ihx ihy =>
    simp only [contractLeft_mul, deRhamLieDeriv_mul, map_add, deRhamLieDeriv_involute]
    rw [← ihx, ← ihy, sub_mul, mul_sub]
    abel
  | add x y ihx ihy =>
    simp only [map_add]
    rw [← ihx, ← ihy]
    abel

/-- **Cartan commutator.** The commutator of the Lie derivative along `δ` and contraction
along `ε` is contraction along the commutator `⁅δ, ε⁆`. -/
theorem deRhamLieDeriv_contractLeft_commutator (δ ε : Derivation R S S)
    (x : ExteriorAlgebra S Ω[S⁄R]) :
    δ.deRhamLieDeriv (fun r ↦ by simp)
        (contractLeft (Q := (0 : QuadraticForm S Ω[S⁄R])) ε.liftKaehlerDifferential x) -
      contractLeft (Q := (0 : QuadraticForm S Ω[S⁄R])) ε.liftKaehlerDifferential
        (δ.deRhamLieDeriv (fun r ↦ by simp) x) =
      contractLeft (Q := (0 : QuadraticForm S Ω[S⁄R]))
        (⁅δ, ε⁆).liftKaehlerDifferential x :=
  deRhamLieDeriv_contractLeft_sub_eq_of_sub_eq _ (fun s ↦ (commutator_apply s).symm) x

/-- **Naturality of left contraction on relative de Rham forms**: if `f : A →ₐ[R] B` intertwines
relative derivations `δA : Derivation R A A` and `δB : Derivation R B B`, then
`TauCeti.KaehlerDeRham.map f` intertwines contraction with `δA.liftKaehlerDifferential` and
`δB.liftKaehlerDifferential`. -/
theorem map_contractLeft {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B)
    {δA : Derivation R A A} {δB : Derivation R B B} (hf : ∀ a : A, f (δA a) = δB (f a))
    (x : ExteriorAlgebra A Ω[A⁄R]) :
    TauCeti.KaehlerDeRham.map f
        (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm A Ω[A⁄R]))
          δA.liftKaehlerDifferential x) =
      CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm B Ω[B⁄R]))
        δB.liftKaehlerDifferential (TauCeti.KaehlerDeRham.map f x) := by
  rw [TauCeti.KaehlerDeRham.map_eq_semilinearMap, TauCeti.KaehlerDeRham.map_eq_semilinearMap]
  refine ExteriorAlgebra.semilinearMap_contractLeft (KaehlerDifferential.mapSemilinear f)
    (fun ω ↦ ?_) x
  induction ω using KaehlerDifferential.inductionOn with
  | D a =>
    rw [KaehlerDifferential.mapSemilinear_D, liftKaehlerDifferential_comp_D,
      liftKaehlerDifferential_comp_D, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hf a]
  | smul a ω ih =>
    rw [KaehlerDifferential.mapSemilinear_smul, LinearMap.map_smul, LinearMap.map_smul,
      smul_eq_mul, smul_eq_mul, ih, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul]
  | add ω₁ ω₂ ih₁ ih₂ =>
    rw [map_add, map_add, map_add, map_add, ih₁, ih₂]

/-- Scaling a derivation by `algebraMap R S r` (for `r : R`) scales its de Rham Lie derivative on
`ExteriorAlgebra S Ω[S⁄R]` by `r`. Unlike `smul_deRhamLieDeriv`, this scales by the base ring `R`
rather than `k`. -/
theorem algebraMap_smul_deRhamLieDeriv (r : R) {δ : Derivation k S S}
    (hδ : ∀ x : R, KaehlerDifferential.D R S (δ (algebraMap R S x)) = 0)
    (x : ExteriorAlgebra S Ω[S⁄R]) :
    (algebraMap R S r • δ).deRhamLieDeriv (D_algebraMap_smul_algebraMap_eq_zero r hδ) x =
      r • δ.deRhamLieDeriv hδ x := by
  let L : Module.End k (ExteriorAlgebra S Ω[S⁄R]) :=
    algebraMap R S r • δ.deRhamLieDeriv hδ
  have hL : L ∈ TauCeti.derivationLieAlgebra k (ExteriorAlgebra S Ω[S⁄R]) :=
    TauCeti.mem_derivationLieAlgebra.mpr fun y z ↦ by
      simp only [L, LinearMap.smul_apply, deRhamLieDeriv_mul, smul_add,
        smul_mul_assoc, mul_smul_comm]
  have huniq := deRhamLieDeriv_unique (algebraMap R S r • δ)
    (D_algebraMap_smul_algebraMap_eq_zero r hδ) hL
    (fun s ↦ by
      simp only [L, LinearMap.smul_apply, deRhamLieDeriv_algebraMap, _root_.smul_apply,
        smul_eq_mul, map_mul, Algebra.smul_def])
    (fun s ↦ by
      simp only [L, LinearMap.smul_apply, algebraMap_smul S r, LinearMap.map_smul,
        extDeriv_deRhamLieDeriv])
  simpa only [L, LinearMap.smul_apply, algebraMap_smul S r] using LinearMap.congr_fun huniq.symm x

/-- Two derivations of `S` over arbitrary base rings `k` and `k'` that agree as functions
`S → S` and satisfy the Kähler lift condition induce the same de Rham Lie derivative on
`ExteriorAlgebra S Ω[S⁄R]`. -/
theorem deRhamLieDeriv_eq_of_apply_eq {k' : Type*} [CommRing k'] [Algebra k' S]
    {δ : Derivation k S S} {ε : Derivation k' S S}
    (hδ : ∀ r : R, KaehlerDifferential.D R S (δ (algebraMap R S r)) = 0)
    (hε : ∀ r : R, KaehlerDifferential.D R S (ε (algebraMap R S r)) = 0)
    (h : ∀ s : S, δ s = ε s) (x : ExteriorAlgebra S Ω[S⁄R]) :
    δ.deRhamLieDeriv hδ x = ε.deRhamLieDeriv hε x := by
  -- `map_deRhamLieDeriv` along `AlgHom.id R S` compares `δ` (over `k`) with `ε` (over `k'`),
  -- and `map_id` erases the identity map.
  have hmap := map_deRhamLieDeriv (AlgHom.id R S) hδ hε (fun s ↦ by simpa using h s) x
  simpa only [TauCeti.KaehlerDeRham.map_id, TauCeti.DGAlgHom.id_apply] using hmap

/-- **Change of lift on relative de Rham forms**: if `δ₁, δ₂ : Derivation k S S` agree on
`algebraMap R S` and `δ₁`, hence also `δ₂`, satisfies the Kähler lift condition, then
`L_{δ₁} - L_{δ₂} = d ∘ ι_V + ι_V ∘ d` on `ExteriorAlgebra S Ω[S⁄R]`, where `V` is the relative
`R`-derivation `Derivation.subRelative δ₁ δ₂ h`. -/
theorem deRhamLieDeriv_sub_deRhamLieDeriv_eq_extDeriv_contractLeft_add
    {δ₁ δ₂ : Derivation k S S}
    (hδ₁ : ∀ r : R, KaehlerDifferential.D R S (δ₁ (algebraMap R S r)) = 0)
    (h : ∀ r : R, δ₁ (algebraMap R S r) = δ₂ (algebraMap R S r))
    (x : ExteriorAlgebra S Ω[S⁄R]) :
    δ₁.deRhamLieDeriv hδ₁ x - δ₂.deRhamLieDeriv (fun r ↦ h r ▸ hδ₁ r) x =
      extDeriv R S (contractLeft (Q := (0 : QuadraticForm S Ω[S⁄R]))
        (subRelative δ₁ δ₂ h).liftKaehlerDifferential x) +
        contractLeft (Q := (0 : QuadraticForm S Ω[S⁄R]))
          (subRelative δ₁ δ₂ h).liftKaehlerDifferential (extDeriv R S x) := by
  have hδ₂ (r : R) : KaehlerDifferential.D R S (δ₂ (algebraMap R S r)) = 0 := h r ▸ hδ₁ r
  calc δ₁.deRhamLieDeriv hδ₁ x - δ₂.deRhamLieDeriv hδ₂ x
      = (δ₁ - δ₂).deRhamLieDeriv (D_sub_algebraMap_eq_zero hδ₁ hδ₂) x := by
          rw [deRhamLieDeriv_sub hδ₁ hδ₂, LinearMap.sub_apply]
    _ = (subRelative δ₁ δ₂ h).deRhamLieDeriv
          (subRelative δ₁ δ₂ h).D_apply_algebraMap_eq_zero x :=
          deRhamLieDeriv_eq_of_apply_eq _ _ (fun s ↦ by simp) x
    _ = extDeriv R S (contractLeft (Q := (0 : QuadraticForm S Ω[S⁄R]))
          (subRelative δ₁ δ₂ h).liftKaehlerDifferential x) +
          contractLeft (Q := (0 : QuadraticForm S Ω[S⁄R]))
            (subRelative δ₁ δ₂ h).liftKaehlerDifferential (extDeriv R S x) :=
          (subRelative δ₁ δ₂ h).deRhamLieDeriv_eq_extDeriv_contractLeft_add
            (subRelative δ₁ δ₂ h).D_apply_algebraMap_eq_zero x

/-- If `T` agrees with the bracket of `P` and `Q` on base scalars, contraction with their
vertical difference `⁅P, Q⁆ - T` gives a homotopy from the commutator of Lie derivatives
to the Lie derivative along `T`. -/
theorem deRhamLieDeriv_commutator_sub_eq_extDeriv_contractLeft_add
    {P Q T : Derivation k S S}
    (hP : ∀ r : R, KaehlerDifferential.D R S (P (algebraMap R S r)) = 0)
    (hQ : ∀ r : R, KaehlerDifferential.D R S (Q (algebraMap R S r)) = 0)
    (h : ∀ r : R, ⁅P, Q⁆ (algebraMap R S r) = T (algebraMap R S r))
    (x : ExteriorAlgebra S Ω[S⁄R]) :
    P.deRhamLieDeriv hP (Q.deRhamLieDeriv hQ x) - Q.deRhamLieDeriv hQ (P.deRhamLieDeriv hP x) -
        T.deRhamLieDeriv (fun r ↦ h r ▸ D_commutator_algebraMap_eq_zero hP hQ r) x =
      extDeriv R S (contractLeft (Q := (0 : QuadraticForm S Ω[S⁄R]))
        (subRelative ⁅P, Q⁆ T h).liftKaehlerDifferential x) +
        contractLeft (Q := (0 : QuadraticForm S Ω[S⁄R]))
          (subRelative ⁅P, Q⁆ T h).liftKaehlerDifferential (extDeriv R S x) := by
  simpa only [deRhamLieDeriv_commutator hP hQ, LinearMap.sub_apply, LinearMap.comp_apply] using
    deRhamLieDeriv_sub_deRhamLieDeriv_eq_extDeriv_contractLeft_add
      (D_commutator_algebraMap_eq_zero hP hQ) h x

/-- Lifts of commuting base derivations need not commute. Their Lie derivatives commute
modulo exact forms on every closed relative form. -/
theorem deRhamLieDeriv_commutator_mem_range_extDeriv {P Q : Derivation k S S}
    (hP : ∀ r : R, KaehlerDifferential.D R S (P (algebraMap R S r)) = 0)
    (hQ : ∀ r : R, KaehlerDifferential.D R S (Q (algebraMap R S r)) = 0)
    (h : ∀ r : R, ⁅P, Q⁆ (algebraMap R S r) = 0)
    {x : ExteriorAlgebra S Ω[S⁄R]} (hx : extDeriv R S x = 0) :
    P.deRhamLieDeriv hP (Q.deRhamLieDeriv hQ x) - Q.deRhamLieDeriv hQ (P.deRhamLieDeriv hP x) ∈
      LinearMap.range (extDeriv R S) := by
  have he := deRhamLieDeriv_commutator_sub_eq_extDeriv_contractLeft_add (T := 0) hP hQ h x
  rw [deRhamLieDeriv_zero, LinearMap.zero_apply, sub_zero, hx, map_zero, add_zero] at he
  exact ⟨_, he.symm⟩

/-- On a closed relative form (`extDeriv R S x = 0`), two derivations agreeing on
`algebraMap R S`, one and hence both satisfying the Kähler lift condition, have Lie derivatives
differing by an exact form:
`L_{δ₁} x - L_{δ₂} x = d(ι_V x)`. -/
theorem deRhamLieDeriv_sub_deRhamLieDeriv_eq_extDeriv_contractLeft_of_extDeriv_eq_zero
    {δ₁ δ₂ : Derivation k S S}
    (hδ₁ : ∀ r : R, KaehlerDifferential.D R S (δ₁ (algebraMap R S r)) = 0)
    (h : ∀ r : R, δ₁ (algebraMap R S r) = δ₂ (algebraMap R S r))
    {x : ExteriorAlgebra S Ω[S⁄R]} (hx : extDeriv R S x = 0) :
    δ₁.deRhamLieDeriv hδ₁ x - δ₂.deRhamLieDeriv (fun r ↦ h r ▸ hδ₁ r) x =
      extDeriv R S (contractLeft (Q := (0 : QuadraticForm S Ω[S⁄R]))
        (subRelative δ₁ δ₂ h).liftKaehlerDifferential x) := by
  rw [deRhamLieDeriv_sub_deRhamLieDeriv_eq_extDeriv_contractLeft_add hδ₁ h x, hx, map_zero,
    add_zero]

/-- A derivation scaling a family by base scalars acts on products of the differentials
by the sum of those weights. -/
theorem deRhamLieDeriv_prod_ι_D {ι : Type*} {E : Derivation R S S} {c : ι → R} {s : ι → S}
    (hE : ∀ j, E (s j) = c j • s j) (l : List ι) :
    E.deRhamLieDeriv E.D_apply_algebraMap_eq_zero
        ((l.map fun j ↦ ExteriorAlgebra.ι S (KaehlerDifferential.D R S (s j))).prod) =
      (l.map c).sum •
        (l.map fun j ↦ ExteriorAlgebra.ι S (KaehlerDifferential.D R S (s j))).prod := by
  induction l with
  | nil => simp
  | cons j l ih =>
    rw [List.map_cons, List.prod_cons, deRhamLieDeriv_mul, ih,
      Derivation.deRhamLieDeriv_ι, Derivation.kaehlerLieDeriv_D, hE, Derivation.map_smul,
      LinearMap.map_smul_of_tower, smul_mul_assoc, mul_smul_comm, List.map_cons, List.sum_cons,
      add_smul]

/-- By the Cartan homotopy formula, any positive power of the de Rham Lie derivative along an
`R`-derivation sends a closed form to an exact form. -/
theorem deRhamLieDeriv_pow_succ_mem_range (D : Derivation R S S) (n : ℕ)
    {z : ExteriorAlgebra S Ω[S⁄R]} (hz : extDeriv R S z = 0) :
    (D.deRhamLieDeriv D.D_apply_algebraMap_eq_zero ^ (n + 1)) z ∈
      LinearMap.range (extDeriv R S) := by
  refine ⟨(D.deRhamLieDeriv D.D_apply_algebraMap_eq_zero ^ n)
    (contractLeft D.liftKaehlerDifferential z), ?_⟩
  have hc := Function.Commute.iterate_right
    (D.extDeriv_deRhamLieDeriv D.D_apply_algebraMap_eq_zero) n
  rw [pow_succ, _root_.mul_apply_eq_comp, pow_apply_eq_iterate, hc,
    pow_apply_eq_iterate,
    Derivation.deRhamLieDeriv_eq_extDeriv_contractLeft_add, hz, map_zero, add_zero]

/-- For a prime `p`, the `(p - 1)`-st power of the de Rham Lie derivative along an `R`-derivation
sends a closed form to an exact form. -/
theorem deRhamLieDeriv_pow_sub_one_mem_range (D : Derivation R S S) {p : ℕ} [Fact p.Prime]
    {z : ExteriorAlgebra S Ω[S⁄R]} (hz : extDeriv R S z = 0) :
    (D.deRhamLieDeriv D.D_apply_algebraMap_eq_zero ^ (p - 1)) z ∈
      LinearMap.range (extDeriv R S) := by
  obtain ⟨n, hn⟩ : ∃ n, p - 1 = n + 1 :=
    ⟨p - 2, by have := (Fact.out : p.Prime).two_le; omega⟩
  rw [hn]
  exact deRhamLieDeriv_pow_succ_mem_range D n hz

section Compatible

variable [Algebra k R] [IsScalarTower k R S]

/-- **Change of lift on relative de Rham forms for compatible pairs**: for a ring tower
`k → R → S`, if `P, Q : Derivation.couple k R S` lift the same base derivation on `R`, then
`L_P - L_Q = d ∘ ι_{P - Q} + ι_{P - Q} ∘ d` on `ExteriorAlgebra S Ω[S⁄R]`, where `ι_{P - Q}` is
contraction with the relative derivation `Compatible.subRelative P Q h`. -/
theorem Compatible.deRhamLieDeriv_sub_deRhamLieDeriv_eq_extDeriv_contractLeft_add
    (P Q : Derivation.couple k R S) (h : P.val.2 = Q.val.2) (x : ExteriorAlgebra S Ω[S⁄R]) :
    P.val.1.deRhamLieDeriv (Compatible.D_apply_algebraMap_eq_zero P) x -
      Q.val.1.deRhamLieDeriv (Compatible.D_apply_algebraMap_eq_zero Q) x =
    extDeriv R S (contractLeft (Q := (0 : QuadraticForm S Ω[S⁄R]))
        (Compatible.subRelative P Q h).liftKaehlerDifferential x) +
      contractLeft (Q := (0 : QuadraticForm S Ω[S⁄R]))
        (Compatible.subRelative P Q h).liftKaehlerDifferential (extDeriv R S x) := by
  rw [Compatible.subRelative_eq]
  exact Derivation.deRhamLieDeriv_sub_deRhamLieDeriv_eq_extDeriv_contractLeft_add
    (Compatible.D_apply_algebraMap_eq_zero P) (Compatible.apply_algebraMap_eq P Q h) x

/-- On a closed relative form (`extDeriv R S x = 0`), changing the lift of a base derivation
changes the Lie derivative by an exact form: `L_P x - L_Q x = d(ι_{P - Q} x)`. -/
theorem Compatible.deRhamLieDeriv_sub_deRhamLieDeriv_eq_extDeriv_contractLeft_of_extDeriv_eq_zero
    (P Q : Derivation.couple k R S) (h : P.val.2 = Q.val.2) {x : ExteriorAlgebra S Ω[S⁄R]}
    (hx : extDeriv R S x = 0) :
    P.val.1.deRhamLieDeriv (Compatible.D_apply_algebraMap_eq_zero P) x -
      Q.val.1.deRhamLieDeriv (Compatible.D_apply_algebraMap_eq_zero Q) x =
    extDeriv R S (contractLeft (Q := (0 : QuadraticForm S Ω[S⁄R]))
        (Compatible.subRelative P Q h).liftKaehlerDifferential x) := by
  rw [Compatible.deRhamLieDeriv_sub_deRhamLieDeriv_eq_extDeriv_contractLeft_add P Q h x, hx,
    map_zero, add_zero]

end Compatible

end Derivation
