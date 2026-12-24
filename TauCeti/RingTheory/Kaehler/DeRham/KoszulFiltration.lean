/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExteriorAlgebra.KoszulFiltration
public import TauCeti.RingTheory.Kaehler.DeRham.Basic

/-!
# The Koszul filtration on algebraic de Rham complexes

For a tower of commutative rings `k → R → S`, taking `M = Ω[S⁄k]` and
`N = (KaehlerDifferential.mapBaseChange k R S).range` in `TauCeti.ExteriorAlgebra.koszulFiltration`
yields the **de Rham Koszul filtration** `TauCeti.KaehlerDeRham.koszulFiltration k R S p` on
`ExteriorAlgebra S Ω[S⁄k]`.

We prove that it is stable under the exterior differential `extDeriv k S` (hence a decreasing
filtration by DG-ideals), and that `koszulFiltration k R S 1` is contained in the kernel of the
canonical restriction `ExteriorAlgebra.map (KaehlerDifferential.map k R S S)`.

## Main definitions

* `TauCeti.KaehlerDeRham.koszulFiltration`: the Koszul filtration on `ExteriorAlgebra S Ω[S⁄k]`
  induced by `KaehlerDifferential.mapBaseChange k R S` for a tower `k → R → S`.

## Main results

* `TauCeti.KaehlerDeRham.koszulFiltration_def`: definitional unfolding of the de Rham Koszul
  filtration.
* `TauCeti.KaehlerDeRham.ι_D_algebraMap_mem_koszulFiltration_one`: every pullback differential
  `ι S (D k S (algebraMap R S r))` lies in `koszulFiltration k R S 1`.
* `TauCeti.KaehlerDeRham.extDeriv_ι_mem_koszulFiltration_one`: `extDeriv k S` sends degree-one
  generators in the image of `mapBaseChange k R S` into `koszulFiltration k R S 1`.
* `TauCeti.KaehlerDeRham.extDeriv_mem_koszulFiltration`: `extDeriv k S` preserves the de Rham
  Koszul filtration `K^p Ω^•_{S/k}`.
* `TauCeti.KaehlerDeRham.exteriorAlgebraMap_eq_zero_of_mem_koszulFiltration_one`:
  `K^1 Ω^•_{S/k}` maps to `0` under `ExteriorAlgebra.map (KaehlerDifferential.map k R S S)`.

## References

* N. M. Katz and T. Oda, *On the differentiation of de Rham cohomology classes with respect to
  parameters*, J. Math. Kyoto Univ. **8** (1968), 199–213, §2.
* N. M. Katz, *Algebraic solutions of differential equations (`p`-curvature and the Hodge
  filtration)*, Invent. Math. **18** (1972), 1–118, §1.
* Stacks Project, Tag 0FMK.
-/

public section

open CliffordAlgebra TensorProduct
open scoped KaehlerDifferential

namespace TauCeti.KaehlerDeRham

section DeRhamKoszul

variable (k R S : Type*) [CommRing k] [CommRing R] [CommRing S]
  [Algebra k R] [Algebra k S] [Algebra R S] [IsScalarTower k R S]

/-- The **de Rham Koszul filtration** `K^p Ω^•_{S/k}` for a tower `k → R → S`, defined as the
exterior Koszul filtration associated to the image of `KaehlerDifferential.mapBaseChange k R S`. -/
noncomputable def koszulFiltration : ℕ → Submodule S (ExteriorAlgebra S Ω[S⁄k]) :=
  TauCeti.ExteriorAlgebra.koszulFiltration
    (LinearMap.range (KaehlerDifferential.mapBaseChange k R S))

/-- Unfolding `TauCeti.KaehlerDeRham.koszulFiltration` as a general exterior Koszul filtration. -/
theorem koszulFiltration_def (p : ℕ) :
    koszulFiltration k R S p =
      TauCeti.ExteriorAlgebra.koszulFiltration
        (LinearMap.range (KaehlerDifferential.mapBaseChange k R S)) p :=
  (rfl)

/-- Every pullback differential `ι S (D k S (algebraMap R S r))` lies in
`koszulFiltration k R S 1`. -/
theorem ι_D_algebraMap_mem_koszulFiltration_one (r : R) :
    ExteriorAlgebra.ι S (KaehlerDifferential.D k S (algebraMap R S r)) ∈
      koszulFiltration k R S 1 := by
  rw [koszulFiltration_def]
  refine TauCeti.ExteriorAlgebra.ι_mem_koszulFiltration_one
    ⟨(1 : S) ⊗ₜ[R] KaehlerDifferential.D k R r, ?_⟩
  rw [KaehlerDifferential.mapBaseChange_tmul, one_smul, KaehlerDifferential.map_D]

private theorem extDeriv_ι_smul_mem_koszulFiltration_one {ω : Ω[S⁄k]}
    (hω : ω ∈ LinearMap.range (KaehlerDifferential.mapBaseChange k R S)) (s : S)
    (hd : extDeriv k S (ExteriorAlgebra.ι S ω) ∈
      TauCeti.ExteriorAlgebra.koszulFiltration
        (LinearMap.range (KaehlerDifferential.mapBaseChange k R S)) 1) :
    extDeriv k S (ExteriorAlgebra.ι S (s • ω)) ∈
      TauCeti.ExteriorAlgebra.koszulFiltration
        (LinearMap.range (KaehlerDifferential.mapBaseChange k R S)) 1 := by
  rw [_root_.map_smul, extDeriv_smul]
  exact Submodule.add_mem _
    (TauCeti.ExteriorAlgebra.mul_mem_koszulFiltration_left
      (TauCeti.ExteriorAlgebra.ι_mem_koszulFiltration_one hω))
    (Submodule.smul_mem _ s hd)

/-- `extDeriv k S` sends every degree-one generator in the image of `mapBaseChange k R S`
into `koszulFiltration k R S 1`. -/
theorem extDeriv_ι_mem_koszulFiltration_one {ω : Ω[S⁄k]}
    (hω : ω ∈ LinearMap.range (KaehlerDifferential.mapBaseChange k R S)) :
    extDeriv k S (ExteriorAlgebra.ι S ω) ∈ koszulFiltration k R S 1 := by
  rw [koszulFiltration_def]
  rcases hω with ⟨t, rfl⟩
  induction t using TensorProduct.inductionOn with
  | tmul s η =>
    rw [TensorProduct.tmul_eq_smul_one_tmul, _root_.map_smul]
    refine extDeriv_ι_smul_mem_koszulFiltration_one k R S ⟨(1 : S) ⊗ₜ[R] η, rfl⟩ s ?_
    have hη : η ∈ Submodule.span R (Set.range (KaehlerDifferential.D k R)) := by
      rw [KaehlerDifferential.span_range_derivation]
      trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hη
    · rintro _ ⟨r, rfl⟩
      rw [KaehlerDifferential.mapBaseChange_tmul, one_smul, KaehlerDifferential.map_D,
        extDeriv_ι_D]
      exact Submodule.zero_mem _
    · simp only [tmul_zero, map_zero, Submodule.zero_mem]
    · intro η₁ η₂ _ _ ih₁ ih₂
      rw [tmul_add, map_add, map_add, map_add]
      exact Submodule.add_mem _ ih₁ ih₂
    · intro r η₁ _ ih₁
      have hsmul : (1 : S) ⊗ₜ[R] (r • η₁) = algebraMap R S r • ((1 : S) ⊗ₜ[R] η₁) := by
        rw [algebraMap_smul, tmul_smul]
      rw [hsmul, _root_.map_smul]
      exact extDeriv_ι_smul_mem_koszulFiltration_one k R S ⟨(1 : S) ⊗ₜ[R] η₁, rfl⟩
        (algebraMap R S r) ih₁
  | add t₁ t₂ ih₁ ih₂ =>
    rw [map_add, map_add, map_add]
    exact Submodule.add_mem _ ih₁ ih₂

/-- **Differential stability of the Koszul filtration**: for every `p : ℕ`, the exterior
differential `extDeriv k S` maps `koszulFiltration k R S p` into itself. -/
theorem extDeriv_mem_koszulFiltration {p : ℕ} {x : ExteriorAlgebra S Ω[S⁄k]}
    (hx : x ∈ koszulFiltration k R S p) :
    extDeriv k S x ∈ koszulFiltration k R S p := by
  rw [koszulFiltration_def] at hx ⊢
  induction p generalizing x with
  | zero =>
    rw [TauCeti.ExteriorAlgebra.koszulFiltration_zero]
    exact Submodule.mem_top
  | succ p ih =>
    suffices h : x ∈ TauCeti.ExteriorAlgebra.koszulFiltration
        (LinearMap.range (KaehlerDifferential.mapBaseChange k R S)) (p + 1) ∧
        extDeriv k S x ∈ TauCeti.ExteriorAlgebra.koszulFiltration
          (LinearMap.range (KaehlerDifferential.mapBaseChange k R S)) (p + 1) from h.2
    refine TauCeti.ExteriorAlgebra.koszulFiltration_succ_induction (fun ω hω b hb ↦ ?_)
      ⟨Submodule.zero_mem _, by simp⟩
      (fun _ _ ha hb ↦ ⟨Submodule.add_mem _ ha.1 hb.1, by
        rw [map_add]; exact Submodule.add_mem _ ha.2 hb.2⟩)
      (fun s u hu ↦ ⟨Submodule.smul_mem _ s hu.1, by
        rw [extDeriv_smul]
        exact Submodule.add_mem _
          (TauCeti.ExteriorAlgebra.mul_mem_koszulFiltration_left hu.1)
          (Submodule.smul_mem _ s hu.2)⟩) hx
    refine ⟨TauCeti.ExteriorAlgebra.ι_mul_mem_koszulFiltration_succ hω hb, ?_⟩
    rw [extDeriv_mul, involute_ι, neg_mul]
    have hdω := (koszulFiltration_def k R S 1) ▸ extDeriv_ι_mem_koszulFiltration_one k R S hω
    have hmul := TauCeti.ExteriorAlgebra.mul_mem_koszulFiltration_add hdω hb
    rw [Nat.add_comm] at hmul
    exact Submodule.add_mem _ hmul
      (Submodule.neg_mem _ (TauCeti.ExteriorAlgebra.ι_mul_mem_koszulFiltration_succ hω (ih hb)))

/-- Every element of `koszulFiltration k R S 1` lies in the kernel of the restriction map
`ExteriorAlgebra.map (KaehlerDifferential.map k R S S) : Ω^•_{S/k} →ₐ[S] Ω^•_{S/R}`. -/
theorem exteriorAlgebraMap_eq_zero_of_mem_koszulFiltration_one
    {x : ExteriorAlgebra S Ω[S⁄k]} (hx : x ∈ koszulFiltration k R S 1) :
    ExteriorAlgebra.map (KaehlerDifferential.map k R S S) x = 0 := by
  rw [koszulFiltration_def] at hx
  exact TauCeti.ExteriorAlgebra.map_eq_zero_of_mem_koszulFiltration_one
    (le_of_eq (KaehlerDifferential.exact_mapBaseChange_map k R S).linearMap_ker_eq.symm) hx

end DeRhamKoszul

end TauCeti.KaehlerDeRham
