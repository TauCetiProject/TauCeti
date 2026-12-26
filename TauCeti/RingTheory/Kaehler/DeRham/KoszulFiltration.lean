/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExteriorAlgebra.KoszulFiltration
public import TauCeti.RingTheory.DeRham.KoszulFiltration
public import TauCeti.Algebra.Homology.DG.Algebra.Cohomology
public import TauCeti.LinearAlgebra.Quotient.Subquotient
public import TauCeti.RingTheory.Kaehler.DeRham.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.Functoriality
import TauCeti.LinearAlgebra.ExteriorPower.KoszulFiltration

/-!
# The Koszul filtration on algebraic de Rham complexes

For a tower of commutative rings `k → R → S`, taking `M = Ω[S⁄k]` and
`N = (KaehlerDifferential.mapBaseChange k R S).range` in `Submodule.koszulFiltration`
yields the **de Rham Koszul filtration** `TauCeti.KaehlerDeRham.koszulFiltration k R S p` on
`ExteriorAlgebra S Ω[S⁄k]`.

Its degree-`n` piece is the Koszul filtration `TauCeti.DeRham.koszulFiltration k R S n p` of the
`n`-forms `⋀[S]^n Ω[S⁄k]` (`koszulFiltration_inf_exteriorPower_eq_map`). So the results on graded
pieces and on the differential proved there apply to it. In particular, it is stable under the
exterior differential `extDeriv k S`, hence is a decreasing filtration by DG-ideals.

We also prove that `koszulFiltration k R S 1` is the kernel of the canonical restriction
`ExteriorAlgebra.map (KaehlerDifferential.map k R S S)`, and construct the Katz–Oda `K^0/K^2`
short exact sequence of `k`-cochain complexes
`0 → K^1/K^2 → K^0/K^2 → Ω^•_{S/R} → 0`
together with its `k`-linear connecting homomorphism `TauCeti.KaehlerDeRham.katzOdaConnecting`
from `H(Ω^•_{S/R})` to `H(K^1/K^2)`.

## Main definitions

* `TauCeti.KaehlerDeRham.koszulFiltration`: the Koszul filtration on `ExteriorAlgebra S Ω[S⁄k]`
  induced by `KaehlerDifferential.mapBaseChange k R S` for a tower `k → R → S`.

## Main results

* `TauCeti.KaehlerDeRham.koszulFiltration_def`: definitional unfolding of the de Rham Koszul
  filtration.
* `TauCeti.KaehlerDeRham.koszulFiltration_zero`, `koszulFiltration_antitone`,
  `mul_mem_koszulFiltration_left`, `mul_mem_koszulFiltration_right`, `koszulFiltration_mul`,
  `mem_koszulFiltration_iff`: basic decreasing-ideal and degreewise membership API.
* `TauCeti.KaehlerDeRham.koszulFiltration_inf_exteriorPower_eq_map`: comparison with
  `TauCeti.DeRham.koszulFiltration`.
* `TauCeti.KaehlerDeRham.ι_D_algebraMap_mem_koszulFiltration_one`: every pullback differential
  `ι S (D k S (algebraMap R S r))` lies in `koszulFiltration k R S 1`.
* `TauCeti.KaehlerDeRham.extDeriv_mem_koszulFiltration`: `extDeriv k S` preserves the de Rham
  Koszul filtration `K^p Ω^•_{S/k}`.
* `TauCeti.KaehlerDeRham.koszulFiltration_one_eq_ker`: `K^1 Ω^•_{S/k}` is the kernel of
  `ExteriorAlgebra.map (KaehlerDifferential.map k R S S)`.
* `TauCeti.KaehlerDeRham.koszulGrOneToQuotientTwo`,
  `TauCeti.KaehlerDeRham.koszulQuotientTwoToRelDeRham`,
  `TauCeti.KaehlerDeRham.range_koszulGrOneToQuotientTwo_eq_ker`: the Katz–Oda short exact sequence
  `0 → K^1/K^2 → K^0/K^2 → Ω^•_{S/R} → 0` of `k`-cochain complexes.
* `TauCeti.KaehlerDeRham.katzOdaConnecting`, `TauCeti.KaehlerDeRham.katzOdaConnecting_mk`: the
  connecting homomorphism `H(Ω^•_{S/R}) →ₗ[k] H(K^1/K^2)` of the `K^0/K^2` extension.

## References

* N. M. Katz and T. Oda, *On the differentiation of de Rham cohomology classes with respect to
  parameters*, J. Math. Kyoto Univ. **8** (1968), 199–213, §2.
* N. M. Katz, *Algebraic solutions of differential equations (`p`-curvature and the Hodge
  filtration)*, Invent. Math. **18** (1972), 1–118, §1.
* Stacks Project, Tag 0FMK.
-/

public section

open TensorProduct
open scoped KaehlerDifferential

namespace TauCeti.KaehlerDeRham

section DeRhamKoszul

variable (k R S : Type*) [CommRing k] [CommRing R] [CommRing S]
  [Algebra k R] [Algebra k S] [Algebra R S] [IsScalarTower k R S]

/-- The **de Rham Koszul filtration** `K^p Ω^•_{S/k}` for a tower `k → R → S`, defined as the
exterior Koszul filtration associated to the image of `KaehlerDifferential.mapBaseChange k R S`. It
is a filtration of the whole exterior algebra; its degree-`n` piece is
`TauCeti.DeRham.koszulFiltration k R S n p` (`koszulFiltration_inf_exteriorPower_eq_map`). -/
noncomputable def koszulFiltration : ℕ → Submodule S (ExteriorAlgebra S Ω[S⁄k]) :=
  Submodule.koszulFiltration
    (LinearMap.range (KaehlerDifferential.mapBaseChange k R S))

/-- Unfolding `TauCeti.KaehlerDeRham.koszulFiltration` as a general exterior Koszul filtration. -/
theorem koszulFiltration_def (p : ℕ) :
    koszulFiltration k R S p =
      Submodule.koszulFiltration
        (LinearMap.range (KaehlerDifferential.mapBaseChange k R S)) p :=
  (rfl)

/-- Step `0` of the de Rham Koszul filtration is the whole exterior algebra. -/
@[simp]
theorem koszulFiltration_zero : koszulFiltration k R S 0 = ⊤ :=
  Submodule.koszulFiltration_zero _

/-- The de Rham Koszul filtration is decreasing. -/
theorem koszulFiltration_antitone : Antitone (koszulFiltration k R S) :=
  Submodule.koszulFiltration_antitone _

/-- Each step of the de Rham Koszul filtration is closed under left multiplication. -/
theorem mul_mem_koszulFiltration_left {p : ℕ} {x y : ExteriorAlgebra S Ω[S⁄k]}
    (hy : y ∈ koszulFiltration k R S p) : x * y ∈ koszulFiltration k R S p :=
  Submodule.mul_mem_koszulFiltration_left hy

/-- Each step of the de Rham Koszul filtration is closed under right multiplication. -/
theorem mul_mem_koszulFiltration_right {p : ℕ} {x y : ExteriorAlgebra S Ω[S⁄k]}
    (hx : x ∈ koszulFiltration k R S p) : x * y ∈ koszulFiltration k R S p :=
  Submodule.mul_mem_koszulFiltration_right hx

/-- The de Rham Koszul filtration is multiplicative: `K^p · K^q = K^{p + q}`. -/
theorem koszulFiltration_mul (p q : ℕ) :
    koszulFiltration k R S p * koszulFiltration k R S q = koszulFiltration k R S (p + q) :=
  Submodule.koszulFiltration_mul _ p q

/-- Membership in `koszulFiltration k R S p` is equivalent to membership of every degree-`n`
component in `DeRham.koszulFiltration k R S n p`. -/
theorem mem_koszulFiltration_iff {p : ℕ} {x : ExteriorAlgebra S Ω[S⁄k]} :
    x ∈ koszulFiltration k R S p ↔
      ∀ n, homogeneousProj (fun j ↦ ⋀[S]^j Ω[S⁄k]) n x ∈ DeRham.koszulFiltration k R S n p :=
  Submodule.mem_koszulFiltration_iff

/-- **The degree pieces of the de Rham Koszul filtration.** The intersection of
`koszulFiltration k R S p` with the `n`-forms is the Koszul filtration
`TauCeti.DeRham.koszulFiltration k R S n p` of `⋀[S]^n Ω[S⁄k]`, viewed in the exterior algebra. -/
theorem koszulFiltration_inf_exteriorPower_eq_map (n p : ℕ) :
    koszulFiltration k R S p ⊓ ⋀[S]^n Ω[S⁄k] =
      (DeRham.koszulFiltration k R S n p).map (⋀[S]^n Ω[S⁄k]).subtype := by
  rw [koszulFiltration_def, Submodule.koszulFiltration_inf_exteriorPower_eq_map]

/-- Every pullback differential `ι S (D k S (algebraMap R S r))` lies in
`koszulFiltration k R S 1`. -/
theorem ι_D_algebraMap_mem_koszulFiltration_one (r : R) :
    ExteriorAlgebra.ι S (KaehlerDifferential.D k S (algebraMap R S r)) ∈
      koszulFiltration k R S 1 := by
  rw [koszulFiltration_def]
  refine Submodule.ι_mem_koszulFiltration_one
    ⟨(1 : S) ⊗ₜ[R] KaehlerDifferential.D k R r, ?_⟩
  rw [KaehlerDifferential.mapBaseChange_tmul, one_smul, KaehlerDifferential.map_D]

/-- **Differential stability of the Koszul filtration**: for every `p : ℕ`, the exterior
differential `extDeriv k S` maps `koszulFiltration k R S p` into itself. In each exterior degree
this is `TauCeti.DeRham.d_mem_koszulFiltration`. -/
theorem extDeriv_mem_koszulFiltration {p : ℕ} {x : ExteriorAlgebra S Ω[S⁄k]}
    (hx : x ∈ koszulFiltration k R S p) :
    extDeriv k S x ∈ koszulFiltration k R S p := by
  rw [koszulFiltration_def, Submodule.koszulFiltration_eq_iSup_inf_exteriorPower] at hx
  refine Submodule.iSup_induction _ (motive := fun y ↦ extDeriv k S y ∈ koszulFiltration k R S p)
    hx (fun n y hy ↦ ?_) (by rw [map_zero]; exact Submodule.zero_mem _)
    (fun _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
  rw [← koszulFiltration_def, koszulFiltration_inf_exteriorPower_eq_map] at hy
  obtain ⟨ω, hω, rfl⟩ := hy
  rw [Submodule.subtype_apply, ← DeRham.coe_d]
  exact ((koszulFiltration_inf_exteriorPower_eq_map k R S (n + 1) p).ge
    (Submodule.mem_map_of_mem (DeRham.d_mem_koszulFiltration k R S hω))).1

/-- `koszulFiltration k R S 1` is the kernel of the restriction map
`ExteriorAlgebra.map (KaehlerDifferential.map k R S S) : Ω^•_{S/k} →ₐ[S] Ω^•_{S/R}`. -/
theorem koszulFiltration_one_eq_ker :
    koszulFiltration k R S 1 =
      LinearMap.ker (ExteriorAlgebra.map (KaehlerDifferential.map k R S S)).toLinearMap := by
  rw [koszulFiltration_def, KaehlerDifferential.range_mapBaseChange,
    Submodule.koszulFiltration_ker_one (KaehlerDifferential.map_surjective k R S)]

/-! ### The Katz–Oda `K^0/K^2` extension and connecting homomorphism -/

/-- The restriction map `Ω^•_{S/k} → Ω^•_{S/R}` commutes with the exterior differentials. -/
theorem map_extDeriv_eq_extDeriv_map (x : ExteriorAlgebra S Ω[S⁄k]) :
    ExteriorAlgebra.map (KaehlerDifferential.map k R S S) (extDeriv k S x) =
      extDeriv R S (ExteriorAlgebra.map (KaehlerDifferential.map k R S S) x) := by
  induction x using KaehlerDeRham.inductionOn with
  | algebraMap s =>
    rw [extDeriv_algebraMap, ExteriorAlgebra.map_apply_ι, KaehlerDifferential.map_D,
      Algebra.algebraMap_self, RingHom.id_apply, AlgHom.commutes, extDeriv_algebraMap]
  | ι_D s =>
    rw [extDeriv_ι_D, map_zero, ExteriorAlgebra.map_apply_ι, KaehlerDifferential.map_D,
      extDeriv_ι_D]
  | mul x y ihx ihy =>
    rw [extDeriv_mul, map_add, map_mul, map_mul, ihx, ihy, ExteriorAlgebra.map_involute,
      map_mul, extDeriv_mul]
  | add x y ihx ihy => rw [map_add, map_add, map_add, map_add, ihx, ihy]

/-- The restriction map `ExteriorAlgebra.map (KaehlerDifferential.map k R S S)` is surjective. -/
theorem exteriorAlgebra_map_kaehlerDifferential_map_surjective :
    Function.Surjective (ExteriorAlgebra.map (KaehlerDifferential.map k R S S)) := by
  intro y
  induction y using KaehlerDeRham.inductionOn with
  | algebraMap s => exact ⟨algebraMap S _ s, AlgHom.commutes _ s⟩
  | ι_D s =>
    exact ⟨ExteriorAlgebra.ι S (KaehlerDifferential.D k S s), by
      rw [ExteriorAlgebra.map_apply_ι, KaehlerDifferential.map_D, Algebra.algebraMap_self,
        RingHom.id_apply]⟩
  | mul x y hx hy =>
    obtain ⟨x', rfl⟩ := hx
    obtain ⟨y', rfl⟩ := hy
    exact ⟨x' * y', map_mul _ x' y'⟩
  | add x y hx hy =>
    obtain ⟨x', rfl⟩ := hx
    obtain ⟨y', rfl⟩ := hy
    exact ⟨x' + y', map_add _ x' y'⟩

/-- The `k`-linear exterior differential induced on `Ω^•_{S/k} / K^p Ω^•_{S/k}`. -/
noncomputable def koszulQuotientExtDeriv (p : ℕ) :
    (ExteriorAlgebra S Ω[S⁄k] ⧸ (koszulFiltration k R S p).restrictScalars k) →ₗ[k]
      (ExteriorAlgebra S Ω[S⁄k] ⧸ (koszulFiltration k R S p).restrictScalars k) :=
  Submodule.mapQ _ _ (extDeriv k S) fun _ hx ↦ extDeriv_mem_koszulFiltration k R S hx

@[simp]
theorem koszulQuotientExtDeriv_mk (p : ℕ) (x : ExteriorAlgebra S Ω[S⁄k]) :
    koszulQuotientExtDeriv k R S p (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (extDeriv k S x) := by
  rfl

@[simp]
theorem koszulQuotientExtDeriv_comp_self (p : ℕ) :
    (koszulQuotientExtDeriv k R S p).comp (koszulQuotientExtDeriv k R S p) = 0 := by
  ext x
  simp [extDeriv_extDeriv]

/-- The `k`-linear exterior differential induced on the Koszul graded piece
`K^p Ω^•_{S/k} / K^{p+1} Ω^•_{S/k}`. -/
noncomputable def koszulGrExtDeriv (p : ℕ) :
    ((koszulFiltration k R S p).restrictScalars k).Subquotient
        ((koszulFiltration k R S (p + 1)).restrictScalars k) →ₗ[k]
      ((koszulFiltration k R S p).restrictScalars k).Subquotient
        ((koszulFiltration k R S (p + 1)).restrictScalars k) :=
  Submodule.Subquotient.map (extDeriv k S)
    (fun _ hx ↦ extDeriv_mem_koszulFiltration k R S hx)
    (fun _ hx ↦ extDeriv_mem_koszulFiltration k R S hx)

@[simp]
theorem koszulGrExtDeriv_mk (p : ℕ) (x : (koszulFiltration k R S p).restrictScalars k) :
    koszulGrExtDeriv k R S p (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨extDeriv k S x, extDeriv_mem_koszulFiltration k R S x.property⟩ := by
  exact Submodule.Subquotient.map_mk _ _ _ x

@[simp]
theorem koszulGrExtDeriv_comp_self (p : ℕ) :
    (koszulGrExtDeriv k R S p).comp (koszulGrExtDeriv k R S p) = 0 := by
  ext x
  simp [extDeriv_extDeriv]

/-- The canonical inclusion `K^1/K^2 → K^0/K^2` in the Katz–Oda extension. -/
noncomputable def koszulGrOneToQuotientTwo :
    ((koszulFiltration k R S 1).restrictScalars k).Subquotient
        ((koszulFiltration k R S 2).restrictScalars k) →ₗ[k]
      (ExteriorAlgebra S Ω[S⁄k] ⧸ (koszulFiltration k R S 2).restrictScalars k) :=
  Submodule.mapQ _ _ ((koszulFiltration k R S 1).restrictScalars k).subtype fun _ hx ↦ hx

@[simp]
theorem koszulGrOneToQuotientTwo_mk (x : (koszulFiltration k R S 1).restrictScalars k) :
    koszulGrOneToQuotientTwo k R S (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (x : ExteriorAlgebra S Ω[S⁄k]) := by
  rfl

/-- `K^1/K^2 → K^0/K^2` is injective. -/
theorem koszulGrOneToQuotientTwo_injective :
    Function.Injective (koszulGrOneToQuotientTwo k R S) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro q hq
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [LinearMap.mem_ker, koszulGrOneToQuotientTwo_mk, Submodule.Quotient.mk_eq_zero] at hq
  exact (Submodule.Quotient.mk_eq_zero _).mpr hq

/-- `K^1/K^2 → K^0/K^2` is a chain map for the induced exterior differentials. -/
theorem koszulGrOneToQuotientTwo_comm_extDeriv :
    (koszulQuotientExtDeriv k R S 2).comp (koszulGrOneToQuotientTwo k R S) =
      (koszulGrOneToQuotientTwo k R S).comp (koszulGrExtDeriv k R S 1) := by
  ext x
  simp

/-- The canonical surjection `K^0/K^2 → Ω^•_{S/R}` induced by restriction of differentials
(since `K^2 ≤ K^1 = ker`). -/
noncomputable def koszulQuotientTwoToRelDeRham :
    (ExteriorAlgebra S Ω[S⁄k] ⧸ (koszulFiltration k R S 2).restrictScalars k) →ₗ[k]
      ExteriorAlgebra S Ω[S⁄R] :=
  Submodule.liftQ _
    ((ExteriorAlgebra.map (KaehlerDifferential.map k R S S)).toLinearMap.restrictScalars k)
    fun x hx ↦ by
      have h1 : x ∈ koszulFiltration k R S 1 := koszulFiltration_antitone k R S (by omega) hx
      rw [koszulFiltration_one_eq_ker] at h1
      exact h1

@[simp]
theorem koszulQuotientTwoToRelDeRham_mk (x : ExteriorAlgebra S Ω[S⁄k]) :
    koszulQuotientTwoToRelDeRham k R S (Submodule.Quotient.mk x) =
      ExteriorAlgebra.map (KaehlerDifferential.map k R S S) x := by
  rfl

/-- `K^0/K^2 → Ω^•_{S/R}` is surjective. -/
theorem koszulQuotientTwoToRelDeRham_surjective :
    Function.Surjective (koszulQuotientTwoToRelDeRham k R S) := fun y ↦ by
  obtain ⟨x, rfl⟩ := exteriorAlgebra_map_kaehlerDifferential_map_surjective k R S y
  exact ⟨Submodule.Quotient.mk x, rfl⟩

/-- `K^0/K^2 → Ω^•_{S/R}` is a chain map for the exterior differentials. -/
theorem koszulQuotientTwoToRelDeRham_comm_extDeriv :
    ((extDeriv R S).restrictScalars k).comp (koszulQuotientTwoToRelDeRham k R S) =
      (koszulQuotientTwoToRelDeRham k R S).comp (koszulQuotientExtDeriv k R S 2) := by
  ext x
  exact (map_extDeriv_eq_extDeriv_map k R S x).symm

/-- **Exactness of the Katz–Oda `K^0/K^2` sequence**: `0 → K^1/K^2 → K^0/K^2 → Ω^•_{S/R} → 0` is
exact in the middle. -/
theorem range_koszulGrOneToQuotientTwo_eq_ker :
    LinearMap.range (koszulGrOneToQuotientTwo k R S) =
      LinearMap.ker (koszulQuotientTwoToRelDeRham k R S) := by
  ext q
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [LinearMap.mem_ker, koszulQuotientTwoToRelDeRham_mk]
  constructor
  · rintro ⟨r, hr⟩
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ r
    rw [koszulGrOneToQuotientTwo_mk, Submodule.Quotient.eq] at hr
    have hx : x ∈ koszulFiltration k R S 1 := by
      have hsub : y.val - x ∈ koszulFiltration k R S 1 :=
        koszulFiltration_antitone k R S (by omega) hr
      simpa using Submodule.sub_mem _ y.property hsub
    rw [koszulFiltration_one_eq_ker] at hx
    exact hx
  · intro hx
    have hx1 : x ∈ koszulFiltration k R S 1 := by
      rw [koszulFiltration_one_eq_ker]
      exact hx
    exact ⟨Submodule.Quotient.mk ⟨x, hx1⟩, rfl⟩

/-- The `k`-linear cohomology of `K^1/K^2` with respect to `koszulGrExtDeriv k R S 1`. -/
abbrev KoszulGrOneCohomology :=
  LinearMap.ker (koszulGrExtDeriv k R S 1) ⧸
    (LinearMap.range (koszulGrExtDeriv k R S 1)).comap
      (LinearMap.ker (koszulGrExtDeriv k R S 1)).subtype

/-- Lifting a closed relative form `ω ∈ Ω^•_{S/R}` to `ω' ∈ Ω^•_{S/k}` gives
`d ω' ∈ K^1 Ω^•_{S/k}`. -/
theorem extDeriv_mem_koszulFiltration_one_of_map_eq {ω : ExteriorAlgebra S Ω[S⁄R]}
    (hω : extDeriv R S ω = 0) {ω' : ExteriorAlgebra S Ω[S⁄k]}
    (hmap : ExteriorAlgebra.map (KaehlerDifferential.map k R S S) ω' = ω) :
    extDeriv k S ω' ∈ koszulFiltration k R S 1 := by
  rw [koszulFiltration_one_eq_ker, LinearMap.mem_ker, AlgHom.toLinearMap_apply,
    map_extDeriv_eq_extDeriv_map, hmap, hω]

private noncomputable def katzOdaConnectingClass (z : (isDGAlgebra R S).cycles)
    (ω' : ExteriorAlgebra S Ω[S⁄k])
    (hmap : ExteriorAlgebra.map (KaehlerDifferential.map k R S S) ω' = z.val) :
    KoszulGrOneCohomology k R S :=
  Submodule.Quotient.mk
    ⟨Submodule.Quotient.mk ⟨extDeriv k S ω',
      extDeriv_mem_koszulFiltration_one_of_map_eq k R S
        ((IsDGAlgebra.mem_cycles _).mp z.property) hmap⟩, by
      rw [LinearMap.mem_ker, koszulGrExtDeriv_mk, Submodule.Quotient.mk_eq_zero]
      simp [extDeriv_extDeriv]⟩

private theorem katzOdaConnectingClass_eq (z : (isDGAlgebra R S).cycles)
    (ω₁ ω₂ : ExteriorAlgebra S Ω[S⁄k])
    (h₁ : ExteriorAlgebra.map (KaehlerDifferential.map k R S S) ω₁ = z.val)
    (h₂ : ExteriorAlgebra.map (KaehlerDifferential.map k R S S) ω₂ = z.val) :
    katzOdaConnectingClass k R S z ω₁ h₁ = katzOdaConnectingClass k R S z ω₂ h₂ := by
  rw [katzOdaConnectingClass, katzOdaConnectingClass, Submodule.Quotient.eq, Submodule.mem_comap,
    Submodule.subtype_apply]
  have hdiff : ω₁ - ω₂ ∈ koszulFiltration k R S 1 := by
    rw [koszulFiltration_one_eq_ker, LinearMap.mem_ker, AlgHom.toLinearMap_apply, map_sub,
      h₁, h₂, sub_self]
  refine ⟨Submodule.Quotient.mk ⟨ω₁ - ω₂, hdiff⟩, ?_⟩
  rw [koszulGrExtDeriv_mk]
  exact (Submodule.Quotient.eq _).mpr (by simp [map_sub])

private noncomputable def katzOdaConnectingOnCycles :
    (isDGAlgebra R S).cycles →ₗ[k] KoszulGrOneCohomology k R S where
  toFun z := katzOdaConnectingClass k R S z
    (exteriorAlgebra_map_kaehlerDifferential_map_surjective k R S z.val).choose
    (exteriorAlgebra_map_kaehlerDifferential_map_surjective k R S z.val).choose_spec
  map_add' z₁ z₂ := by
    obtain ⟨ω₁, h₁⟩ := exteriorAlgebra_map_kaehlerDifferential_map_surjective k R S z₁.val
    obtain ⟨ω₂, h₂⟩ := exteriorAlgebra_map_kaehlerDifferential_map_surjective k R S z₂.val
    rw [katzOdaConnectingClass_eq k R S (z₁ + z₂) _ (ω₁ + ω₂) _ (by simp [map_add, h₁, h₂]),
      katzOdaConnectingClass_eq k R S z₁ _ ω₁ _ h₁,
      katzOdaConnectingClass_eq k R S z₂ _ ω₂ _ h₂,
      katzOdaConnectingClass, katzOdaConnectingClass, katzOdaConnectingClass,
      ← Submodule.Quotient.mk_add]
    congr 1
    apply Subtype.ext
    exact (Submodule.Quotient.eq _).mpr (by simp [map_add])
  map_smul' c z := by
    obtain ⟨ω, h⟩ := exteriorAlgebra_map_kaehlerDifferential_map_surjective k R S z.val
    rw [RingHom.id_apply,
      katzOdaConnectingClass_eq k R S (c • z) _ (c • ω) _
        (by
          rw [← algebraMap_smul S c ω, Algebra.smul_def, map_mul, AlgHom.commutes, h,
            ← Algebra.smul_def, algebraMap_smul]
          rfl),
      katzOdaConnectingClass_eq k R S z _ ω _ h,
      katzOdaConnectingClass, katzOdaConnectingClass, ← Submodule.Quotient.mk_smul]
    congr 1
    apply Subtype.ext
    exact (Submodule.Quotient.eq _).mpr (by simp)

private theorem katzOdaConnectingOnCycles_eq_zero_of_mem_range
    {z : (isDGAlgebra R S).cycles}
    (hz : (z : ExteriorAlgebra S Ω[S⁄R]) ∈ LinearMap.range (extDeriv R S)) :
    katzOdaConnectingOnCycles k R S z = 0 := by
  obtain ⟨α, hα⟩ := hz
  obtain ⟨α', hα'⟩ := exteriorAlgebra_map_kaehlerDifferential_map_surjective k R S α
  have hmap : ExteriorAlgebra.map (KaehlerDifferential.map k R S S) (extDeriv k S α') =
      z.val := by
    rw [map_extDeriv_eq_extDeriv_map, hα', hα]
  dsimp only [katzOdaConnectingOnCycles, LinearMap.coe_mk, AddHom.coe_mk]
  rw [katzOdaConnectingClass_eq k R S z _ (extDeriv k S α') _ hmap, katzOdaConnectingClass,
    Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.subtype_apply]
  refine ⟨0, ?_⟩
  rw [map_zero, eq_comm]
  exact (Submodule.Quotient.mk_eq_zero _).mpr <| by
    rw [Submodule.mem_comap, Submodule.subtype_apply]; dsimp only; rw [extDeriv_extDeriv]
    exact Submodule.zero_mem _

/-- **The Katz–Oda connecting homomorphism** `H(Ω^•_{S/R}) →ₗ[k] H(K^1/K^2)` of the `K^0/K^2`
short exact sequence `0 → K^1/K^2 → K^0/K^2 → Ω^•_{S/R} → 0` ([KO68, §2]; [Kat72, §1]). -/
noncomputable def katzOdaConnecting :
    (isDGAlgebra R S).Cohomology →ₗ[k] KoszulGrOneCohomology k R S where
  toAddHom := (QuotientAddGroup.lift (isDGAlgebra R S).boundaries.asIdeal.toAddSubgroup
    (katzOdaConnectingOnCycles k R S).toAddMonoidHom fun _ hz ↦
      katzOdaConnectingOnCycles_eq_zero_of_mem_range k R S
        ((IsDGAlgebra.mem_boundaries _).mp hz)).toAddHom
  map_smul' c x := by
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact (katzOdaConnectingOnCycles k R S).map_smul c z

/-- Evaluation of `katzOdaConnecting k R S` on the cohomology class of a relative cycle `z` using
any lift `ω' ∈ Ω^•_{S/k}` of `z`. -/
theorem katzOdaConnecting_mk (z : (isDGAlgebra R S).cycles) (ω' : ExteriorAlgebra S Ω[S⁄k])
    (hmap : ExteriorAlgebra.map (KaehlerDifferential.map k R S S) ω' = z.val) :
    katzOdaConnecting k R S (Ideal.Quotient.mk (isDGAlgebra R S).boundaries.asIdeal z) =
      Submodule.Quotient.mk
        ⟨Submodule.Quotient.mk ⟨extDeriv k S ω',
          extDeriv_mem_koszulFiltration_one_of_map_eq k R S
            ((IsDGAlgebra.mem_cycles _).mp z.property) hmap⟩, by
          rw [LinearMap.mem_ker, koszulGrExtDeriv_mk, Submodule.Quotient.mk_eq_zero]
          simp [extDeriv_extDeriv]⟩ := by
  exact katzOdaConnectingClass_eq k R S z _ ω'
    (exteriorAlgebra_map_kaehlerDifferential_map_surjective k R S z.val).choose_spec hmap

end DeRhamKoszul

end TauCeti.KaehlerDeRham
