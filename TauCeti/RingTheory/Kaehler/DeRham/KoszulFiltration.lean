/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExteriorAlgebra.KoszulFiltration
public import TauCeti.RingTheory.DeRham.KoszulFiltration
public import TauCeti.Algebra.Homology.DG.Algebra.Cohomology
public import TauCeti.Algebra.Homology.SquareZero
public import TauCeti.LinearAlgebra.Quotient.Subquotient
public import TauCeti.RingTheory.Kaehler.DeRham.Basic
import TauCeti.Algebra.Homology.DG.Module.Right.Homology
import TauCeti.Algebra.Homology.DG.Module.Right.Regular
import TauCeti.Algebra.Homology.SquareZero.Bockstein.Basic
import TauCeti.LinearAlgebra.ExteriorPower.KoszulFiltration
import TauCeti.LinearAlgebra.LinearMap.ScalarTower

/-!
# The Koszul filtration on algebraic de Rham complexes

For a tower of commutative rings `k → R → S`, taking `M = Ω[S⁄k]` and
`N = (KaehlerDifferential.mapBaseChange k R S).range` in `Submodule.koszulFiltration`
yields the **de Rham Koszul filtration** `TauCeti.KaehlerDeRham.koszulFiltration k R S p` on
`ExteriorAlgebra S Ω[S⁄k]`.

Its degree-`n` piece is the Koszul filtration `TauCeti.DeRham.koszulFiltration k R S n p` of the
`n`-forms `⋀[S]^n Ω[S⁄k]` (`Submodule.koszulFiltration_inf_exteriorPower_eq_map`). The results on
pieces and on the differential proved there apply to it. In particular, it is stable under the
exterior differential `extDeriv k S`, hence is a decreasing filtration by DG-ideals.

We also prove that `koszulFiltration k R S 1` is the kernel of the canonical restriction
`ExteriorAlgebra.map (KaehlerDifferential.map k R S S)`, and construct the Katz–Oda `K^0/K^2`
short exact sequence of `k`-cochain complexes
`0 → K^1/K^2 → K^0/K^2 → Ω^•_{S/R} → 0`
together with its `k`-linear connecting homomorphism `TauCeti.KaehlerDeRham.katzOdaConnecting`
from `H(Ω^•_{S/R})` to `H(K^1/K^2)`. The two maps of the sequence are `S`-linear. The differential
of a graded piece `K^p/K^{p+1}` is even `R`-linear, since `dr ∧ K^p ⊆ K^{p+1}` for `r` in `R`, so
`H(K^1/K^2)` is an `R`-module.

## Main definitions

* `TauCeti.KaehlerDeRham.koszulFiltration`: the Koszul filtration on `ExteriorAlgebra S Ω[S⁄k]`
  induced by `KaehlerDifferential.mapBaseChange k R S` for a tower `k → R → S`.

## Main results

* `Submodule.koszulFiltration_zero`, `Submodule.koszulFiltration_antitone`,
  `Submodule.mul_mem_koszulFiltration_left`, `Submodule.mul_mem_koszulFiltration_right`,
  `Submodule.koszulFiltration_mul`, `Submodule.mem_koszulFiltration_iff`: the general filtration
  API applies to the de Rham filtration.
* `Submodule.koszulFiltration_inf_exteriorPower_eq_map`: comparison with
  `TauCeti.DeRham.koszulFiltration`.
* `TauCeti.KaehlerDeRham.ι_D_algebraMap_mem_koszulFiltration_one`: every pullback differential
  `ι S (D k S (algebraMap R S r))` lies in `koszulFiltration k R S 1`.
* `TauCeti.KaehlerDeRham.extDeriv_mem_koszulFiltration`: `extDeriv k S` preserves the de Rham
  Koszul filtration `K^p Ω^•_{S/k}`.
* `TauCeti.KaehlerDeRham.koszulFiltration_one_eq_ker`: `K^1 Ω^•_{S/k}` is the kernel of
  `ExteriorAlgebra.map (KaehlerDifferential.map k R S S)`.
* `TauCeti.KaehlerDeRham.koszulGrExtDeriv`: the `R`-linear differential of `K^p/K^{p+1}`.
* `TauCeti.KaehlerDeRham.koszulGrOneToQuotientTwo`,
  `TauCeti.KaehlerDeRham.koszulQuotientTwoToRelDeRham`,
  `TauCeti.KaehlerDeRham.range_koszulGrOneToQuotientTwo_eq_ker`: the Katz–Oda short exact sequence
  `0 → K^1/K^2 → K^0/K^2 → Ω^•_{S/R} → 0` of `k`-cochain complexes.
* `TauCeti.KaehlerDeRham.katzOdaConnecting`, `TauCeti.KaehlerDeRham.katzOdaConnecting_mk`: the
  connecting homomorphism `H(Ω^•_{S/R}) →ₗ[k] H(K^1/K^2)` of the `K^0/K^2` extension. It is the
  connecting map `LinearMap.homologyδ` of this sequence of differential modules.
* `TauCeti.KaehlerDeRham.exact_koszulQuotientTwoHomologyMap_katzOdaConnecting`,
  `TauCeti.KaehlerDeRham.exact_katzOdaConnecting_koszulGrOneHomologyMap`: exactness of
  `H(K^0/K^2) → H(Ω^•_{S/R}) → H(K^1/K^2) → H(K^0/K^2)`, with the two outer maps
  `TauCeti.KaehlerDeRham.koszulQuotientTwoHomologyMap` and
  `TauCeti.KaehlerDeRham.koszulGrOneHomologyMap`.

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
`TauCeti.DeRham.koszulFiltration k R S n p`
(`Submodule.koszulFiltration_inf_exteriorPower_eq_map`). -/
noncomputable abbrev koszulFiltration : ℕ → Submodule S (ExteriorAlgebra S Ω[S⁄k]) :=
  Submodule.koszulFiltration
    (LinearMap.range (KaehlerDifferential.mapBaseChange k R S))

/-- Every pullback differential `ι S (D k S (algebraMap R S r))` lies in
`koszulFiltration k R S 1`. -/
theorem ι_D_algebraMap_mem_koszulFiltration_one (r : R) :
    ExteriorAlgebra.ι S (KaehlerDifferential.D k S (algebraMap R S r)) ∈
      koszulFiltration k R S 1 := by
  refine Submodule.ι_mem_koszulFiltration_one
    ⟨(1 : S) ⊗ₜ[R] KaehlerDifferential.D k R r, ?_⟩
  rw [KaehlerDifferential.mapBaseChange_tmul, one_smul, KaehlerDifferential.map_D]

/-- **Differential stability of the Koszul filtration**: for every `p : ℕ`, the exterior
differential `extDeriv k S` maps `koszulFiltration k R S p` into itself. In each exterior degree
this is `TauCeti.DeRham.d_mem_koszulFiltration`. -/
theorem extDeriv_mem_koszulFiltration {p : ℕ} {x : ExteriorAlgebra S Ω[S⁄k]}
    (hx : x ∈ koszulFiltration k R S p) :
    extDeriv k S x ∈ koszulFiltration k R S p := by
  rw [koszulFiltration, Submodule.koszulFiltration_eq_iSup_inf_exteriorPower] at hx
  refine Submodule.iSup_induction _ (motive := fun y ↦ extDeriv k S y ∈ koszulFiltration k R S p)
    hx (fun n y hy ↦ ?_) (by rw [map_zero]; exact Submodule.zero_mem _)
    (fun _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
  rw [Submodule.koszulFiltration_inf_exteriorPower_eq_map] at hy
  obtain ⟨ω, hω, rfl⟩ := hy
  rw [Submodule.subtype_apply, ← DeRham.coe_d]
  exact ((Submodule.koszulFiltration_inf_exteriorPower_eq_map
    (LinearMap.range (KaehlerDifferential.mapBaseChange k R S)) (n + 1) p).ge
    (Submodule.mem_map_of_mem (DeRham.d_mem_koszulFiltration k R S hω))).1

/-- `koszulFiltration k R S 1` is the kernel of the restriction map
`ExteriorAlgebra.map (KaehlerDifferential.map k R S S) : Ω^•_{S/k} →ₐ[S] Ω^•_{S/R}`. -/
theorem koszulFiltration_one_eq_ker :
    koszulFiltration k R S 1 =
      LinearMap.ker (ExteriorAlgebra.map (KaehlerDifferential.map k R S S)).toLinearMap := by
  rw [koszulFiltration, KaehlerDifferential.range_mapBaseChange,
    Submodule.koszulFiltration_ker_one (KaehlerDifferential.map_surjective k R S)]

/-! ### The Katz–Oda `K^0/K^2` extension and connecting homomorphism -/

/-- The `k`-linear exterior differential induced on `Ω^•_{S/k} / K^p Ω^•_{S/k}`. -/
noncomputable def koszulQuotientExtDeriv (p : ℕ) :
    (ExteriorAlgebra S Ω[S⁄k] ⧸ koszulFiltration k R S p) →ₗ[k]
      (ExteriorAlgebra S Ω[S⁄k] ⧸ koszulFiltration k R S p) :=
  (extDeriv k S).mapQOfTower fun _ hx ↦ extDeriv_mem_koszulFiltration k R S hx

@[simp]
theorem koszulQuotientExtDeriv_mk (p : ℕ) (x : ExteriorAlgebra S Ω[S⁄k]) :
    koszulQuotientExtDeriv k R S p (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (extDeriv k S x) :=
  LinearMap.mapQOfTower_mk _ _ x

/-- The induced differential on `Ω^•_{S/k} / K^p Ω^•_{S/k}` squares to zero. -/
@[simp]
theorem koszulQuotientExtDeriv_koszulQuotientExtDeriv (p : ℕ)
    (x : ExteriorAlgebra S Ω[S⁄k] ⧸ koszulFiltration k R S p) :
    koszulQuotientExtDeriv k R S p (koszulQuotientExtDeriv k R S p x) = 0 := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  simp [extDeriv_extDeriv]

@[simp]
theorem koszulQuotientExtDeriv_comp_self (p : ℕ) :
    (koszulQuotientExtDeriv k R S p).comp (koszulQuotientExtDeriv k R S p) = 0 :=
  LinearMap.ext (koszulQuotientExtDeriv_koszulQuotientExtDeriv k R S p)

/-- The exterior derivative of a form in `K^p`, as a class in `K^p / K^{p+1}`. It is `R`-linear
because `d (r • x) = dr ∧ x + r • dx` and `dr ∧ x ∈ K^{p+1}`. -/
private noncomputable def extDerivToKoszulGr (p : ℕ) :
    koszulFiltration k R S p →ₗ[R]
      (koszulFiltration k R S p).Subquotient (koszulFiltration k R S (p + 1)) where
  toFun x := Submodule.Quotient.mk
    ⟨extDeriv k S x, extDeriv_mem_koszulFiltration k R S x.property⟩
  map_add' x y := by
    rw [← Submodule.Quotient.mk_add]
    exact congrArg _ (Subtype.ext (map_add (extDeriv k S) (x : ExteriorAlgebra S Ω[S⁄k]) y))
  map_smul' r x := by
    rw [RingHom.id_apply, ← Submodule.Quotient.mk_smul, Submodule.Subquotient.mk_eq_mk_iff]
    have hr : ExteriorAlgebra.ι S (KaehlerDifferential.D k S (algebraMap R S r)) * x ∈
        koszulFiltration k R S (p + 1) := by
      rw [add_comm]
      apply (Submodule.koszulFiltration_mul
        (LinearMap.range (KaehlerDifferential.mapBaseChange k R S)) 1 p).le
      exact Submodule.mul_mem_mul (ι_D_algebraMap_mem_koszulFiltration_one k R S r) x.property
    simpa only [Submodule.coe_smul_of_tower, ← algebraMap_smul S r, extDeriv_smul,
      add_sub_cancel_right] using hr

/-- The `R`-linear exterior differential induced on the Koszul graded piece
`K^p Ω^•_{S/k} / K^{p+1} Ω^•_{S/k}`. -/
noncomputable def koszulGrExtDeriv (p : ℕ) :
    (koszulFiltration k R S p).Subquotient (koszulFiltration k R S (p + 1)) →ₗ[R]
      (koszulFiltration k R S p).Subquotient (koszulFiltration k R S (p + 1)) :=
  Submodule.liftQ
      (((koszulFiltration k R S (p + 1)).comap (koszulFiltration k R S p).subtype).restrictScalars
        R)
      (extDerivToKoszulGr k R S p)
      (fun _ hx ↦ LinearMap.mem_ker.mpr ((Submodule.Subquotient.mk_eq_zero_iff _).mpr
        (extDeriv_mem_koszulFiltration k R S hx))) ∘ₗ
    (Submodule.Quotient.restrictScalarsEquiv R _).symm.toLinearMap

@[simp]
theorem koszulGrExtDeriv_mk (p : ℕ) (x : koszulFiltration k R S p) :
    koszulGrExtDeriv k R S p (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk
        ⟨extDeriv k S x, extDeriv_mem_koszulFiltration k R S x.property⟩ := by
  rw [koszulGrExtDeriv, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    Submodule.Quotient.restrictScalarsEquiv_symm_mk, Submodule.liftQ_apply]
  -- The class of `d x` is the value of `extDerivToKoszulGr` by definition.
  rfl

/-- The induced differential on `K^p Ω^•_{S/k} / K^{p+1} Ω^•_{S/k}` squares to zero. -/
@[simp]
theorem koszulGrExtDeriv_koszulGrExtDeriv (p : ℕ)
    (x : (koszulFiltration k R S p).Subquotient (koszulFiltration k R S (p + 1))) :
    koszulGrExtDeriv k R S p (koszulGrExtDeriv k R S p x) = 0 := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  simp [extDeriv_extDeriv]

@[simp]
theorem koszulGrExtDeriv_comp_self (p : ℕ) :
    (koszulGrExtDeriv k R S p).comp (koszulGrExtDeriv k R S p) = 0 :=
  LinearMap.ext (koszulGrExtDeriv_koszulGrExtDeriv k R S p)

/-- The canonical inclusion `K^1/K^2 → K^0/K^2` in the Katz–Oda extension. -/
noncomputable def koszulGrOneToQuotientTwo :
    (koszulFiltration k R S 1).Subquotient (koszulFiltration k R S 2) →ₗ[S]
      (ExteriorAlgebra S Ω[S⁄k] ⧸ koszulFiltration k R S 2) :=
  Submodule.mapQ _ _ (koszulFiltration k R S 1).subtype le_rfl

@[simp]
theorem koszulGrOneToQuotientTwo_mk (x : koszulFiltration k R S 1) :
    koszulGrOneToQuotientTwo k R S (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (x : ExteriorAlgebra S Ω[S⁄k]) :=
  Submodule.mapQ_apply _ _ _ x

/-- `K^1/K^2 → K^0/K^2` is injective. -/
theorem koszulGrOneToQuotientTwo_injective :
    Function.Injective (koszulGrOneToQuotientTwo k R S) := by
  rw [← LinearMap.ker_eq_bot, koszulGrOneToQuotientTwo, Submodule.ker_mapQ, Submodule.mkQ_map_self]

/-- `K^1/K^2 → K^0/K^2` is a chain map for the induced exterior differentials. -/
theorem koszulGrOneToQuotientTwo_comm_extDeriv :
    (koszulQuotientExtDeriv k R S 2).comp ((koszulGrOneToQuotientTwo k R S).restrictScalars k) =
      ((koszulGrOneToQuotientTwo k R S).restrictScalars k).comp
        ((koszulGrExtDeriv k R S 1).restrictScalars k) := by
  refine LinearMap.ext fun x ↦ ?_
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  simp

/-- The canonical surjection `K^0/K^2 → Ω^•_{S/R}` induced by restriction of differentials
(since `K^2 ≤ K^1 = ker`). -/
noncomputable def koszulQuotientTwoToRelDeRham :
    (ExteriorAlgebra S Ω[S⁄k] ⧸ koszulFiltration k R S 2) →ₗ[S] ExteriorAlgebra S Ω[S⁄R] :=
  Submodule.liftQ _ (ExteriorAlgebra.map (KaehlerDifferential.map k R S S)).toLinearMap
    ((Submodule.koszulFiltration_antitone
      (LinearMap.range (KaehlerDifferential.mapBaseChange k R S)) one_le_two).trans
      (koszulFiltration_one_eq_ker k R S).le)

@[simp]
theorem koszulQuotientTwoToRelDeRham_mk (x : ExteriorAlgebra S Ω[S⁄k]) :
    koszulQuotientTwoToRelDeRham k R S (Submodule.Quotient.mk x) =
      ExteriorAlgebra.map (KaehlerDifferential.map k R S S) x :=
  Submodule.liftQ_apply _ _ x

/-- `K^0/K^2 → Ω^•_{S/R}` is surjective. -/
theorem koszulQuotientTwoToRelDeRham_surjective :
    Function.Surjective (koszulQuotientTwoToRelDeRham k R S) := fun y ↦ by
  obtain ⟨x, rfl⟩ :=
    ExteriorAlgebra.map_surjective_iff.mpr (KaehlerDifferential.map_surjective k R S) y
  exact ⟨Submodule.Quotient.mk x, koszulQuotientTwoToRelDeRham_mk k R S x⟩

/-- `K^0/K^2 → Ω^•_{S/R}` is a chain map for the exterior differentials. -/
theorem koszulQuotientTwoToRelDeRham_comm_extDeriv :
    ((extDeriv R S).restrictScalars k).comp
        ((koszulQuotientTwoToRelDeRham k R S).restrictScalars k) =
      ((koszulQuotientTwoToRelDeRham k R S).restrictScalars k).comp
        (koszulQuotientExtDeriv k R S 2) := by
  refine LinearMap.ext fun x ↦ ?_
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  simp [map_extDeriv_eq_extDeriv_map]

/-- **Exactness of the Katz–Oda `K^0/K^2` sequence**: `0 → K^1/K^2 → K^0/K^2 → Ω^•_{S/R} → 0` is
exact in the middle. -/
theorem range_koszulGrOneToQuotientTwo_eq_ker :
    LinearMap.range (koszulGrOneToQuotientTwo k R S) =
      LinearMap.ker (koszulQuotientTwoToRelDeRham k R S) := by
  rw [koszulGrOneToQuotientTwo, koszulQuotientTwoToRelDeRham, Submodule.range_mapQ,
    Submodule.range_subtype, Submodule.ker_liftQ, koszulFiltration_one_eq_ker]

/-- Lifting a closed relative form `ω ∈ Ω^•_{S/R}` to `ω' ∈ Ω^•_{S/k}` gives
`d ω' ∈ K^1 Ω^•_{S/k}`. -/
theorem extDeriv_mem_koszulFiltration_one_of_map_eq {ω : ExteriorAlgebra S Ω[S⁄R]}
    (hω : extDeriv R S ω = 0) {ω' : ExteriorAlgebra S Ω[S⁄k]}
    (hmap : ExteriorAlgebra.map (KaehlerDifferential.map k R S S) ω' = ω) :
    extDeriv k S ω' ∈ koszulFiltration k R S 1 := by
  rw [koszulFiltration_one_eq_ker, LinearMap.mem_ker, AlgHom.toLinearMap_apply,
    map_extDeriv_eq_extDeriv_map, hmap, hω]

/-- The connecting map of `0 → K^1/K^2 → K^0/K^2 → Ω^•_{S/R} → 0` on the homology of the exterior
differential, over `k` throughout. -/
private noncomputable def katzOdaδ :
    ((extDeriv R S).restrictScalars k).homology
        (by rw [← LinearMap.restrictScalars_comp, extDeriv_comp_extDeriv,
          LinearMap.restrictScalars_zero]) →+
      ((koszulGrExtDeriv k R S 1).restrictScalars k).homology
        (by rw [← LinearMap.restrictScalars_comp, koszulGrExtDeriv_comp_self,
          LinearMap.restrictScalars_zero]) :=
  LinearMap.homologyδ (f := (koszulGrOneToQuotientTwo k R S).restrictScalars k)
    (π := (koszulQuotientTwoToRelDeRham k R S).restrictScalars k) _
    (koszulQuotientExtDeriv_comp_self k R S 2) _
    (koszulGrOneToQuotientTwo_comm_extDeriv k R S).symm
    (koszulGrOneToQuotientTwo_injective k R S) (koszulQuotientTwoToRelDeRham_surjective k R S)
    (LinearMap.exact_iff (f := koszulGrOneToQuotientTwo k R S)
      (g := koszulQuotientTwoToRelDeRham k R S) |>.mpr
        (range_koszulGrOneToQuotientTwo_eq_ker k R S).symm)
    (koszulQuotientTwoToRelDeRham_comm_extDeriv k R S).symm

private theorem katzOdaδ_smul (c : k) (x) : katzOdaδ k R S (c • x) = c • katzOdaδ k R S x := by
  unfold katzOdaδ
  exact LinearMap.homologyδ_smul _ _ _ _ _ _ _ _ c x

private theorem katzOdaδ_homologyπ {ω : ExteriorAlgebra S Ω[S⁄k]}
    (hω : extDeriv R S (ExteriorAlgebra.map (KaehlerDifferential.map k R S S) ω) = 0) :
    katzOdaδ k R S (LinearMap.homologyπ _ _
        ⟨ExteriorAlgebra.map (KaehlerDifferential.map k R S S) ω, hω⟩) =
      LinearMap.homologyπ _ _ ⟨Submodule.Quotient.mk ⟨extDeriv k S ω,
        extDeriv_mem_koszulFiltration_one_of_map_eq k R S hω rfl⟩,
        by simp [extDeriv_extDeriv]⟩ := by
  unfold katzOdaδ
  exact LinearMap.homologyδ_homologyπ (b := Submodule.Quotient.mk ω) _ _ _ _ _ _ _ _
    (by simp) hω _

/-- The cohomology of `Ω^•_{S/R}` as the homology of its exterior differential over `k`. -/
private noncomputable def relCohomologyEquiv :
    (isDGAlgebra R S).Cohomology ≃ₗ[k] ((extDeriv R S).restrictScalars k).homology
      (by rw [← LinearMap.restrictScalars_comp, extDeriv_comp_extDeriv,
        LinearMap.restrictScalars_zero]) :=
  (((isDGAlgebra R S).cohomologyEquivRegular.trans
      (isDGAlgebra R S).isDGRightModule.cohomologyEquivHomology).restrictScalars k).trans
    ((extDeriv R S).homologyRestrictScalarsEquiv k extDeriv_comp_extDeriv).symm

private theorem relCohomologyEquiv_mk (z : (isDGAlgebra R S).cycles) :
    relCohomologyEquiv k R S (Ideal.Quotient.mk (isDGAlgebra R S).boundaries.asIdeal z) =
      Submodule.Quotient.mk ⟨z.val, LinearMap.mem_ker.mpr
        ((IsDGAlgebra.mem_cycles (isDGAlgebra R S)).mp z.property)⟩ := by
  simp only [relCohomologyEquiv, LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply,
    IsDGAlgebra.cohomologyEquivRegular_mk, IsDGRightModule.cohomologyEquivHomology_mk,
    LinearMap.homologyRestrictScalarsEquiv_symm_mk]

/-- **The Katz–Oda connecting homomorphism** `H(Ω^•_{S/R}) →ₗ[k] H(K^1/K^2)` of the `K^0/K^2`
short exact sequence `0 → K^1/K^2 → K^0/K^2 → Ω^•_{S/R} → 0` ([KO68, §2]; [Kat72, §1]). Its target
is an `R`-module, since the differential of `K^1/K^2` is `R`-linear. -/
noncomputable def katzOdaConnecting :
    (isDGAlgebra R S).Cohomology →ₗ[k]
      (koszulGrExtDeriv k R S 1).homology (koszulGrExtDeriv_comp_self k R S 1) :=
  ((koszulGrExtDeriv k R S 1).homologyRestrictScalarsEquiv k
      (koszulGrExtDeriv_comp_self k R S 1)).toLinearMap ∘ₗ
    IsLinearMap.mk' (katzOdaδ k R S) ⟨map_add _, katzOdaδ_smul k R S⟩ ∘ₗ
    (relCohomologyEquiv k R S).toLinearMap

private theorem katzOdaConnecting_apply (x : (isDGAlgebra R S).Cohomology) :
    katzOdaConnecting k R S x =
      (koszulGrExtDeriv k R S 1).homologyRestrictScalarsEquiv k (koszulGrExtDeriv_comp_self k R S 1)
        (katzOdaδ k R S (relCohomologyEquiv k R S x)) := by
  simp only [katzOdaConnecting, LinearMap.comp_apply, IsLinearMap.mk'_apply,
    LinearEquiv.coe_toLinearMap]

/-- Evaluation of `katzOdaConnecting k R S` on the cohomology class of a relative cycle `z` using
any lift `ω' ∈ Ω^•_{S/k}` of `z`. -/
theorem katzOdaConnecting_mk (z : (isDGAlgebra R S).cycles) (ω' : ExteriorAlgebra S Ω[S⁄k])
    (hmap : ExteriorAlgebra.map (KaehlerDifferential.map k R S S) ω' = z.val) :
    katzOdaConnecting k R S (Ideal.Quotient.mk (isDGAlgebra R S).boundaries.asIdeal z) =
      (koszulGrExtDeriv k R S 1).homologyπ (koszulGrExtDeriv_comp_self k R S 1)
        ⟨Submodule.Quotient.mk ⟨extDeriv k S ω',
          extDeriv_mem_koszulFiltration_one_of_map_eq k R S
            ((IsDGAlgebra.mem_cycles _).mp z.property) hmap⟩, by
          rw [LinearMap.mem_ker, koszulGrExtDeriv_mk, Submodule.Quotient.mk_eq_zero]
          simp [extDeriv_extDeriv]⟩ := by
  obtain ⟨z, hz⟩ := z
  obtain rfl : ExteriorAlgebra.map (KaehlerDifferential.map k R S S) ω' = z := hmap
  have h := katzOdaδ_homologyπ k R S ((IsDGAlgebra.mem_cycles _).mp hz)
  simp only [LinearMap.homologyπ_apply] at h ⊢
  rw [katzOdaConnecting_apply, relCohomologyEquiv_mk]
  refine (congrArg _ h).trans ?_
  exact LinearMap.homologyRestrictScalarsEquiv_mk k _ _ _

/-- The map `H(K^1/K^2) →ₗ[k] H(K^0/K^2)` induced by `koszulGrOneToQuotientTwo`. -/
noncomputable def koszulGrOneHomologyMap :
    (koszulGrExtDeriv k R S 1).homology (koszulGrExtDeriv_comp_self k R S 1) →ₗ[k]
      (koszulQuotientExtDeriv k R S 2).homology (koszulQuotientExtDeriv_comp_self k R S 2) :=
  LinearMap.homologyMap ((koszulGrOneToQuotientTwo k R S).restrictScalars k)
      (by rw [← LinearMap.restrictScalars_comp, koszulGrExtDeriv_comp_self,
        LinearMap.restrictScalars_zero])
      (koszulQuotientExtDeriv_comp_self k R S 2)
      (koszulGrOneToQuotientTwo_comm_extDeriv k R S).symm ∘ₗ
    ((koszulGrExtDeriv k R S 1).homologyRestrictScalarsEquiv k
      (koszulGrExtDeriv_comp_self k R S 1)).symm.toLinearMap

/-- `koszulGrOneHomologyMap` sends the class of a cycle `x` to the class of its image in
`K^0/K^2`. -/
@[simp]
theorem koszulGrOneHomologyMap_mk (x : LinearMap.ker (koszulGrExtDeriv k R S 1)) :
    koszulGrOneHomologyMap k R S (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨koszulGrOneToQuotientTwo k R S x.val, by
        have h := LinearMap.congr_fun (koszulGrOneToQuotientTwo_comm_extDeriv k R S) x.val
        simpa [LinearMap.mem_ker.mp x.property] using h⟩ := by
  rw [koszulGrOneHomologyMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearMap.homologyRestrictScalarsEquiv_symm_mk, LinearMap.homologyMap_mk]
  rfl

/-- The map `H(K^0/K^2) →ₗ[k] H(Ω^•_{S/R})` induced by `koszulQuotientTwoToRelDeRham`. -/
noncomputable def koszulQuotientTwoHomologyMap :
    (koszulQuotientExtDeriv k R S 2).homology (koszulQuotientExtDeriv_comp_self k R S 2) →ₗ[k]
      (isDGAlgebra R S).Cohomology :=
  (relCohomologyEquiv k R S).symm.toLinearMap ∘ₗ
    LinearMap.homologyMap ((koszulQuotientTwoToRelDeRham k R S).restrictScalars k)
      (koszulQuotientExtDeriv_comp_self k R S 2)
      (by rw [← LinearMap.restrictScalars_comp, extDeriv_comp_extDeriv,
        LinearMap.restrictScalars_zero])
      (koszulQuotientTwoToRelDeRham_comm_extDeriv k R S).symm

/-- `koszulQuotientTwoHomologyMap` sends the class of a cycle `x` of `K^0/K^2` to the cohomology
class of its image in `Ω^•_{S/R}`. -/
@[simp]
theorem koszulQuotientTwoHomologyMap_mk (x : LinearMap.ker (koszulQuotientExtDeriv k R S 2)) :
    koszulQuotientTwoHomologyMap k R S (Submodule.Quotient.mk x) =
      Ideal.Quotient.mk (isDGAlgebra R S).boundaries.asIdeal
        ⟨koszulQuotientTwoToRelDeRham k R S x.val, (IsDGAlgebra.mem_cycles _).mpr <| by
          have h := LinearMap.congr_fun (koszulQuotientTwoToRelDeRham_comm_extDeriv k R S) x.val
          simpa [LinearMap.mem_ker.mp x.property] using h⟩ := by
  rw [koszulQuotientTwoHomologyMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearMap.homologyMap_mk, LinearEquiv.symm_apply_eq, relCohomologyEquiv_mk]
  rfl

/-- **Exactness of the Katz–Oda sequence at `H(Ω^•_{S/R})`**: a relative class is killed by the
connecting homomorphism exactly when it lifts to `H(K^0/K^2)`. -/
theorem exact_koszulQuotientTwoHomologyMap_katzOdaConnecting :
    Function.Exact (koszulQuotientTwoHomologyMap k R S) (katzOdaConnecting k R S) := by
  have h : Function.Exact (LinearMap.homologyMap _ _ _ _) (katzOdaδ k R S) :=
    LinearMap.exact_homologyMap_homologyδ _ _ _ _ _ _ _ _
  intro x
  rw [katzOdaConnecting_apply, LinearEquiv.map_eq_zero_iff, h]
  exact exists_congr fun y ↦ (relCohomologyEquiv k R S).symm_apply_eq.symm

/-- **Exactness of the Katz–Oda sequence at `H(K^1/K^2)`**: the image of the connecting
homomorphism is the kernel of `H(K^1/K^2) → H(K^0/K^2)`. -/
theorem exact_katzOdaConnecting_koszulGrOneHomologyMap :
    Function.Exact (katzOdaConnecting k R S) (koszulGrOneHomologyMap k R S) := by
  have h : Function.Exact (katzOdaδ k R S) (LinearMap.homologyMap _ _ _ _) :=
    LinearMap.exact_homologyδ_homologyMap _ _ _ _ _ _ _ _
  intro y
  rw [koszulGrOneHomologyMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, h]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨(relCohomologyEquiv k R S).symm x, ?_⟩
    rw [katzOdaConnecting_apply, LinearEquiv.apply_symm_apply, hx, LinearEquiv.apply_symm_apply]
  · rintro ⟨x, rfl⟩
    exact ⟨relCohomologyEquiv k R S x, by
      rw [katzOdaConnecting_apply, LinearEquiv.symm_apply_apply]⟩

end DeRhamKoszul

end TauCeti.KaehlerDeRham
