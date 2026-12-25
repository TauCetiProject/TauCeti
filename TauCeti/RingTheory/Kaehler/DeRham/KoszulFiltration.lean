/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExteriorAlgebra.KoszulFiltration
public import TauCeti.RingTheory.DeRham.KoszulFiltration
public import TauCeti.RingTheory.Kaehler.DeRham.Basic
import TauCeti.LinearAlgebra.ExteriorPower.KoszulFiltration

/-!
# The Koszul filtration on algebraic de Rham complexes

For a tower of commutative rings `k → R → S`, taking `M = Ω[S⁄k]` and
`N = (KaehlerDifferential.mapBaseChange k R S).range` in `TauCeti.ExteriorAlgebra.koszulFiltration`
yields the **de Rham Koszul filtration** `TauCeti.KaehlerDeRham.koszulFiltration k R S p` on
`ExteriorAlgebra S Ω[S⁄k]`.

Its degree-`n` piece is the Koszul filtration `TauCeti.DeRham.koszulFiltration k R S n p` of the
`n`-forms `⋀[S]^n Ω[S⁄k]` (`koszulFiltration_inf_exteriorPower_eq_map`). So the results on graded
pieces and on the differential proved there apply to it. In particular, it is stable under the
exterior differential `extDeriv k S`, hence is a decreasing filtration by DG-ideals.

We also prove that `koszulFiltration k R S 1` is the kernel of the canonical restriction
`ExteriorAlgebra.map (KaehlerDifferential.map k R S S)`.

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
  TauCeti.ExteriorAlgebra.koszulFiltration
    (LinearMap.range (KaehlerDifferential.mapBaseChange k R S))

/-- Unfolding `TauCeti.KaehlerDeRham.koszulFiltration` as a general exterior Koszul filtration. -/
theorem koszulFiltration_def (p : ℕ) :
    koszulFiltration k R S p =
      TauCeti.ExteriorAlgebra.koszulFiltration
        (LinearMap.range (KaehlerDifferential.mapBaseChange k R S)) p :=
  (rfl)

/-- Step `0` of the de Rham Koszul filtration is the whole exterior algebra. -/
@[simp]
theorem koszulFiltration_zero : koszulFiltration k R S 0 = ⊤ :=
  TauCeti.ExteriorAlgebra.koszulFiltration_zero _

/-- The de Rham Koszul filtration is decreasing. -/
theorem koszulFiltration_antitone : Antitone (koszulFiltration k R S) :=
  TauCeti.ExteriorAlgebra.koszulFiltration_antitone _

/-- Each step of the de Rham Koszul filtration is closed under left multiplication. -/
theorem mul_mem_koszulFiltration_left {p : ℕ} {x y : ExteriorAlgebra S Ω[S⁄k]}
    (hy : y ∈ koszulFiltration k R S p) : x * y ∈ koszulFiltration k R S p :=
  TauCeti.ExteriorAlgebra.mul_mem_koszulFiltration_left hy

/-- Each step of the de Rham Koszul filtration is closed under right multiplication. -/
theorem mul_mem_koszulFiltration_right {p : ℕ} {x y : ExteriorAlgebra S Ω[S⁄k]}
    (hx : x ∈ koszulFiltration k R S p) : x * y ∈ koszulFiltration k R S p :=
  TauCeti.ExteriorAlgebra.mul_mem_koszulFiltration_right hx

/-- The de Rham Koszul filtration is multiplicative: `K^p · K^q = K^{p + q}`. -/
theorem koszulFiltration_mul (p q : ℕ) :
    koszulFiltration k R S p * koszulFiltration k R S q = koszulFiltration k R S (p + q) :=
  TauCeti.ExteriorAlgebra.koszulFiltration_mul _ p q

/-- Membership in `koszulFiltration k R S p` is equivalent to membership of every degree-`n`
component in `DeRham.koszulFiltration k R S n p`. -/
theorem mem_koszulFiltration_iff {p : ℕ} {x : ExteriorAlgebra S Ω[S⁄k]} :
    x ∈ koszulFiltration k R S p ↔
      ∀ n, homogeneousProj (fun j ↦ ⋀[S]^j Ω[S⁄k]) n x ∈ DeRham.koszulFiltration k R S n p :=
  TauCeti.ExteriorAlgebra.mem_koszulFiltration_iff

/-- **The degree pieces of the de Rham Koszul filtration.** The intersection of
`koszulFiltration k R S p` with the `n`-forms is the Koszul filtration
`TauCeti.DeRham.koszulFiltration k R S n p` of `⋀[S]^n Ω[S⁄k]`, viewed in the exterior algebra. -/
theorem koszulFiltration_inf_exteriorPower_eq_map (n p : ℕ) :
    koszulFiltration k R S p ⊓ ⋀[S]^n Ω[S⁄k] =
      (DeRham.koszulFiltration k R S n p).map (⋀[S]^n Ω[S⁄k]).subtype := by
  rw [koszulFiltration_def, ExteriorAlgebra.koszulFiltration_inf_exteriorPower_eq_map]

/-- Every pullback differential `ι S (D k S (algebraMap R S r))` lies in
`koszulFiltration k R S 1`. -/
theorem ι_D_algebraMap_mem_koszulFiltration_one (r : R) :
    ExteriorAlgebra.ι S (KaehlerDifferential.D k S (algebraMap R S r)) ∈
      koszulFiltration k R S 1 := by
  rw [koszulFiltration_def]
  refine TauCeti.ExteriorAlgebra.ι_mem_koszulFiltration_one
    ⟨(1 : S) ⊗ₜ[R] KaehlerDifferential.D k R r, ?_⟩
  rw [KaehlerDifferential.mapBaseChange_tmul, one_smul, KaehlerDifferential.map_D]

/-- **Differential stability of the Koszul filtration**: for every `p : ℕ`, the exterior
differential `extDeriv k S` maps `koszulFiltration k R S p` into itself. In each exterior degree
this is `TauCeti.DeRham.d_mem_koszulFiltration`. -/
theorem extDeriv_mem_koszulFiltration {p : ℕ} {x : ExteriorAlgebra S Ω[S⁄k]}
    (hx : x ∈ koszulFiltration k R S p) :
    extDeriv k S x ∈ koszulFiltration k R S p := by
  rw [koszulFiltration_def, ExteriorAlgebra.koszulFiltration_eq_iSup_inf_exteriorPower] at hx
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
    ExteriorAlgebra.koszulFiltration_ker_one (KaehlerDifferential.map_surjective k R S)]

end DeRhamKoszul

end TauCeti.KaehlerDeRham
