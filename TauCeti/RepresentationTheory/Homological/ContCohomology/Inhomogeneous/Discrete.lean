/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inhomogeneous.Comparison
public import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologyComparison

import TauCeti.Data.Fin.Basic

/-!
# Continuous inhomogeneous cochains with discrete coefficients in low degrees

Let `G` be a topological group and `M` a discrete `G`-module with continuous action. Two cochain
models of its continuous cohomology are in use. The complex
`TopRep.continuousInhomogeneousCochains` of continuous functions `C(Gⁿ, M)`, whose cohomology is
identified with Mathlib's continuous cohomology by dehomogenization over a locally compact group,
is the one in which explicit descent data are written. The explicit low-degree complex
`M → C¹(G, M) → C²(G, M)` of `TauCeti.ContCohomology`, with differentials `d0`, `d1`, `d2`, carries
the explicit groups `H1` and `H2` and their comparisons `cochainEquiv0`, `cochainEquiv1` and
`cochainEquiv2` with Mathlib's homogeneous cochains. This file shows that the two models agree in
degrees `0`, `1` and `2`, so that a cocycle of the inhomogeneous complex can be read in the explicit
model and conversely.

The degree-`n` coordinates `finCochainEquiv0`, `finCochainEquiv1` and `finCochainEquiv2` identify
`M`, `C¹(G, M)` and `C²(G, M)` with `C(G⁰, M)`, `C(G¹, M)` and `C(G², M)`, reading a function of
`n` group elements as a function of an `n`-tuple. Their evaluation lemmas are restated, as
`finCochainEquiv0_apply_ofDiscreteModule`, `finCochainEquiv1_apply_ofDiscreteModule` and
`finCochainEquiv2_apply_ofDiscreteModule`, for cochains valued in the carrier of
`ofDiscreteModule R G M`, which is only semireducibly `M`. Through them:

* the inhomogeneous differential is `d0`, `d1` and `d2`, so the cocycles of the inhomogeneous
  complex in degrees `0`, `1`, `2` are `H0`, `Z1` and `Z2`, and its coboundaries in degrees `1`
  and `2` are `B1` and `B2`; these hold over any ring of scalars `R`;
* dehomogenization (`TopRep.homogeneousCochainsLinearEquiv`) undoes `cochainEquiv0`,
  `cochainEquiv1` and `cochainEquiv2`;
* the identification `TopRep.continuousInhomogeneousCochainsHomologyIso` of cohomology sends the
  class of a `1`- or `2`-cocycle to its class in the explicit `H1` or `H2`, as compared with
  continuous cohomology by `explicitH1AddEquivContinuousCohomology` and
  `explicitH2AddEquivContinuousCohomology`.

The comparisons with the homogeneous cochains are stated over `ℤ`, the scalars of the explicit
model, and need `G` locally compact, as dehomogenization does.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Chapter I §2.
-/

public section

open CategoryTheory TopRep

universe u

namespace TauCeti

namespace ContCohomology

section Coordinates

variable (G : Type*) [TopologicalSpace G]
  (M : Type*) [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]

/-- Degree-zero cochains: an element `m` is the constant function on the one-point space `G⁰`. -/
def finCochainEquiv0 : M ≃+ C(Fin 0 → G, M) where
  toFun m := ContinuousMap.const _ m
  invFun f := f Fin.elim0
  left_inv _ := (rfl)
  right_inv f := by
    ext g
    rw [ContinuousMap.const_apply, Subsingleton.elim g Fin.elim0]
  map_add' _ _ := (rfl)

/-- `finCochainEquiv0` sends `m` to the constant function with value `m`. -/
@[simp]
theorem finCochainEquiv0_apply (m : M) (g : Fin 0 → G) : finCochainEquiv0 G M m g = m := (rfl)

/-- The inverse of `finCochainEquiv0` evaluates at the empty tuple. -/
@[simp]
theorem finCochainEquiv0_symm_apply (f : C(Fin 0 → G, M)) :
    (finCochainEquiv0 G M).symm f = f Fin.elim0 := (rfl)

/-- Degree-one cochains: a continuous `c : G → M` is the continuous function `g ↦ c (g 0)` on
`G¹ = Fin 1 → G`. -/
def finCochainEquiv1 : C1 G M ≃+ C(Fin 1 → G, M) where
  toFun c := ⟨fun g ↦ c.val (g 0), (mem_C1_iff.mp c.property).comp (continuous_apply 0)⟩
  invFun f := ⟨fun g ↦ f fun _ ↦ g, mem_C1_iff.mpr (by fun_prop)⟩
  left_inv _ := (rfl)
  right_inv f := by
    ext g
    exact congrArg f (funext fun i ↦ congrArg g (Subsingleton.elim 0 i))
  map_add' _ _ := (rfl)

/-- `finCochainEquiv1` sends `c` to `g ↦ c (g 0)`. -/
@[simp]
theorem finCochainEquiv1_apply (c : C1 G M) (g : Fin 1 → G) :
    finCochainEquiv1 G M c g = c.val (g 0) := (rfl)

/-- The inverse of `finCochainEquiv1` evaluates at constant `1`-tuples. -/
@[simp]
theorem finCochainEquiv1_symm_apply (f : C(Fin 1 → G, M)) (g : G) :
    ((finCochainEquiv1 G M).symm f).val g = f fun _ ↦ g := (rfl)

/-- Degree-two cochains: a continuous `c : G × G → M` is the continuous function
`g ↦ c (g 0, g 1)` on `G² = Fin 2 → G`. -/
def finCochainEquiv2 : C2 G M ≃+ C(Fin 2 → G, M) where
  toFun c := ⟨fun g ↦ c.val (g 0, g 1),
    (mem_C2_iff.mp c.property).comp ((continuous_apply 0).prodMk (continuous_apply 1))⟩
  invFun f := ⟨fun p ↦ f ![p.1, p.2], mem_C2_iff.mpr (by fun_prop)⟩
  left_inv _ := (rfl)
  right_inv f := by
    ext g
    exact congrArg f (by ext i; fin_cases i <;> rfl)
  map_add' _ _ := (rfl)

/-- `finCochainEquiv2` sends `c` to `g ↦ c (g 0, g 1)`. -/
@[simp]
theorem finCochainEquiv2_apply (c : C2 G M) (g : Fin 2 → G) :
    finCochainEquiv2 G M c g = c.val (g 0, g 1) := (rfl)

/-- The inverse of `finCochainEquiv2` evaluates at the pair `![g, h]`. -/
@[simp]
theorem finCochainEquiv2_symm_apply (f : C(Fin 2 → G, M)) (p : G × G) :
    ((finCochainEquiv2 G M).symm f).val p = f ![p.1, p.2] := (rfl)

end Coordinates

section OfDiscreteModule

variable {R : Type*} [Ring R] [TopologicalSpace R]
  (G M : Type*) [Monoid G] [TopologicalSpace G]
  [AddCommGroup M] [Module R M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction G M] [SMulCommClass G R M] [ContinuousSMul R M]

-- The cochains of `continuousInhomogeneousCochains (ofDiscreteModule R G M)` take values in the
-- bundled carrier `(ofDiscreteModule R G M).V`, which is only semireducibly `M`, so
-- `finCochainEquiv0_apply`, `finCochainEquiv1_apply` and `finCochainEquiv2_apply` do not fire on
-- them; the following restate them for that carrier.
/-- `finCochainEquiv0_apply` for cochains valued in the carrier of `ofDiscreteModule R G M`. -/
@[simp]
theorem finCochainEquiv0_apply_ofDiscreteModule (m : M) (g : Fin 0 → G) :
    DFunLike.coe (F := C(Fin 0 → G, (ofDiscreteModule R G M).V)) (finCochainEquiv0 G M m) g =
      m := (rfl)

/-- `finCochainEquiv1_apply` for cochains valued in the carrier of `ofDiscreteModule R G M`. -/
@[simp]
theorem finCochainEquiv1_apply_ofDiscreteModule (c : C1 G M) (g : Fin 1 → G) :
    DFunLike.coe (F := C(Fin 1 → G, (ofDiscreteModule R G M).V)) (finCochainEquiv1 G M c) g =
      c.val (g 0) := (rfl)

/-- `finCochainEquiv2_apply` for cochains valued in the carrier of `ofDiscreteModule R G M`. -/
@[simp]
theorem finCochainEquiv2_apply_ofDiscreteModule (c : C2 G M) (g : Fin 2 → G) :
    DFunLike.coe (F := C(Fin 2 → G, (ofDiscreteModule R G M).V)) (finCochainEquiv2 G M c) g =
      c.val (g 0, g 1) := (rfl)

end OfDiscreteModule

section Differentials

variable {R : Type*} [Ring R] [TopologicalSpace R]
  (G M : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup M] [Module R M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction G M] [SMulCommClass G R M] [ContinuousSMul R M] [ContinuousSMul G M]

/-- In degree zero the inhomogeneous differential is `d0`, `m ↦ (g ↦ g • m - m)`. -/
theorem continuousInhomogeneousCochains_d_zero_finCochainEquiv0 (m : M) :
    ((continuousInhomogeneousCochains (ofDiscreteModule R G M)
      (continuous_ofDiscreteModule_ρ G M)).d 0 1).hom (finCochainEquiv0 G M m) =
      finCochainEquiv1 G M ⟨d0 G M m, mem_C1_iff.mpr (continuous_d0_apply m)⟩ := by
  ext g
  refine (continuousInhomogeneousCochains_d_zero_apply (X := ofDiscreteModule R G M) _ _ g).trans ?_
  simp only [finCochainEquiv0_apply_ofDiscreteModule, ofDiscreteModule_ρ_apply_apply,
    finCochainEquiv1_apply_ofDiscreteModule, d0_apply]
  -- The left side is formed with the operations of the carrier `(ofDiscreteModule R G M).V`, which
  -- `abel` identifies with those of `M`.
  abel

/-- In degree one the inhomogeneous differential is `d1`,
`c ↦ ((g, h) ↦ g • c h - c (g * h) + c g)`. -/
theorem continuousInhomogeneousCochains_d_one_finCochainEquiv1 (c : C1 G M) :
    ((continuousInhomogeneousCochains (ofDiscreteModule R G M)
      (continuous_ofDiscreteModule_ρ G M)).d 1 2).hom (finCochainEquiv1 G M c) =
      finCochainEquiv2 G M ⟨d1 G M c.val,
        mem_C2_iff.mpr (continuous_d1_apply (mem_C1_iff.mp c.property))⟩ := by
  ext g
  refine (continuousInhomogeneousCochains_d_one_apply (X := ofDiscreteModule R G M) _ _ g).trans ?_
  simp only [finCochainEquiv1_apply_ofDiscreteModule, ofDiscreteModule_ρ_apply_apply,
    finCochainEquiv2_apply_ofDiscreteModule, d1_apply]
  abel

/-- In degree two the inhomogeneous differential is `d2`, read at `(g 0, g 1, g 2)`. -/
theorem continuousInhomogeneousCochains_d_two_finCochainEquiv2_apply (c : C2 G M)
    (g : Fin 3 → G) :
    ((continuousInhomogeneousCochains (ofDiscreteModule R G M)
      (continuous_ofDiscreteModule_ρ G M)).d 2 3).hom (finCochainEquiv2 G M c) g =
      d2 G M c.val (g 0, g 1, g 2) := by
  refine (continuousInhomogeneousCochains_d_apply (X := ofDiscreteModule R G M) _ 2 _ g).trans ?_
  rw [Fin.sum_univ_three, d2_apply]
  have h₀ : Fin.contractNth 0 (· * ·) g = ![g 0 * g 1, g 2] := by
    ext i; fin_cases i <;> simp [Fin.contractNth]
  have h₁ : Fin.contractNth 1 (· * ·) g = ![g 0, g 1 * g 2] := by
    ext i; fin_cases i <;> simp [Fin.contractNth]
  have h₂ : Fin.contractNth 2 (· * ·) g = ![g 0, g 1] := by
    ext i; fin_cases i <;> simp [Fin.contractNth]
  have h₃ : Fin.tail g = ![g 1, g 2] := by
    ext i; fin_cases i <;> rfl
  simp only [h₀, h₁, h₂, h₃, finCochainEquiv2_apply_ofDiscreteModule,
    ofDiscreteModule_ρ_apply_apply, Fin.val_zero, Fin.val_one, Fin.val_two, zero_add, pow_one]
  abel

/-- A degree-zero cochain is a cocycle exactly when it is `G`-invariant. -/
theorem continuousInhomogeneousCochains_d_zero_finCochainEquiv0_eq_zero_iff (m : M) :
    ((continuousInhomogeneousCochains (ofDiscreteModule R G M)
      (continuous_ofDiscreteModule_ρ G M)).d 0 1).hom (finCochainEquiv0 G M m) = 0 ↔
      m ∈ H0 G M := by
  rw [continuousInhomogeneousCochains_d_zero_finCochainEquiv0, ← ker_d0, AddMonoidHom.mem_ker]
  exact (finCochainEquiv1 G M).map_eq_zero_iff.trans (AddSubgroup.mk_eq_zero _)

/-- A degree-one cochain is a cocycle of the inhomogeneous complex exactly when it is a continuous
`1`-cocycle. -/
theorem continuousInhomogeneousCochains_d_one_finCochainEquiv1_eq_zero_iff (c : C1 G M) :
    ((continuousInhomogeneousCochains (ofDiscreteModule R G M)
      (continuous_ofDiscreteModule_ρ G M)).d 1 2).hom (finCochainEquiv1 G M c) = 0 ↔
      c.val ∈ Z1 G M := by
  rw [continuousInhomogeneousCochains_d_one_finCochainEquiv1, mem_Z1_iff,
    and_iff_right (mem_C1_iff.mp c.property), ← d1_apply_eq_zero_iff]
  exact (finCochainEquiv2 G M).map_eq_zero_iff.trans (AddSubgroup.mk_eq_zero _)

/-- A degree-two cochain is a cocycle of the inhomogeneous complex exactly when it is a continuous
`2`-cocycle. -/
theorem continuousInhomogeneousCochains_d_two_finCochainEquiv2_eq_zero_iff (c : C2 G M) :
    ((continuousInhomogeneousCochains (ofDiscreteModule R G M)
      (continuous_ofDiscreteModule_ρ G M)).d 2 3).hom (finCochainEquiv2 G M c) = 0 ↔
      c.val ∈ Z2 G M := by
  rw [mem_Z2_iff, and_iff_right (mem_C2_iff.mp c.property), ← d2_apply_eq_zero_iff, funext_iff]
  refine ⟨fun h ⟨g₀, g₁, g₂⟩ ↦ ?_, fun h ↦ ContinuousMap.ext fun g ↦ ?_⟩
  · exact (continuousInhomogeneousCochains_d_two_finCochainEquiv2_apply G M c
      ![g₀, g₁, g₂]).symm.trans (DFunLike.congr_fun h ![g₀, g₁, g₂])
  · exact (continuousInhomogeneousCochains_d_two_finCochainEquiv2_apply G M c g).trans
      (h (g 0, g 1, g 2))

/-- A degree-one cochain is a coboundary of the inhomogeneous complex exactly when it lies in
`B1`. -/
theorem finCochainEquiv1_mem_range_continuousInhomogeneousCochains_d_zero_iff (c : C1 G M) :
    finCochainEquiv1 G M c ∈ LinearMap.range ((continuousInhomogeneousCochains
      (ofDiscreteModule R G M) (continuous_ofDiscreteModule_ρ G M)).d 0 1).hom ↔
      c.val ∈ B1 G M := by
  rw [← range_d0]
  refine ⟨fun ⟨f, hf⟩ ↦ ⟨(finCochainEquiv0 G M).symm f, ?_⟩, fun ⟨m, hm⟩ ↦
    ⟨finCochainEquiv0 G M m, ?_⟩⟩
  · rw [← (finCochainEquiv0 G M).apply_symm_apply f,
      continuousInhomogeneousCochains_d_zero_finCochainEquiv0] at hf
    exact congrArg Subtype.val ((finCochainEquiv1 G M).injective hf)
  · rw [continuousInhomogeneousCochains_d_zero_finCochainEquiv0]
    exact congrArg (finCochainEquiv1 G M) (Subtype.ext hm)

/-- A degree-two cochain is a coboundary of the inhomogeneous complex exactly when it lies in
`B2`, the `d1`-image of the continuous `1`-cochains. -/
theorem finCochainEquiv2_mem_range_continuousInhomogeneousCochains_d_one_iff (c : C2 G M) :
    finCochainEquiv2 G M c ∈ LinearMap.range ((continuousInhomogeneousCochains
      (ofDiscreteModule R G M) (continuous_ofDiscreteModule_ρ G M)).d 1 2).hom ↔
      c.val ∈ B2 G M := by
  rw [mem_B2_iff]
  refine ⟨fun ⟨f, hf⟩ ↦ ⟨((finCochainEquiv1 G M).symm f).val,
    mem_C1_iff.mp ((finCochainEquiv1 G M).symm f).property, ?_⟩,
    fun ⟨b, hb, hbc⟩ ↦ ⟨finCochainEquiv1 G M ⟨b, mem_C1_iff.mpr hb⟩, ?_⟩⟩
  · rw [← (finCochainEquiv1 G M).apply_symm_apply f,
      continuousInhomogeneousCochains_d_one_finCochainEquiv1] at hf
    exact congrArg Subtype.val ((finCochainEquiv2 G M).injective hf)
  · rw [continuousInhomogeneousCochains_d_one_finCochainEquiv1]
    exact congrArg (finCochainEquiv2 G M) (Subtype.ext hbc)

end Differentials

section Comparison

variable (G M : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G]
  [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction G M] [ContinuousSMul G M]

/-- Dehomogenization sends the homogeneous `0`-cochain `g ↦ g • m` to the constant `m`. -/
theorem homogeneousCochainsLinearEquiv_cochainEquiv0 (m : M) :
    homogeneousCochainsLinearEquiv (ofDiscreteModule ℤ G M) (continuous_ofDiscreteModule_ρ G M) 0
      (cochainEquiv0 G M m) = finCochainEquiv0 G M m := by
  ext g
  refine (homogeneousCochainsLinearEquiv_apply _ _ _ g).trans ?_
  rw [resolutionEval_succ_apply, resolutionEval_zero_apply, Fin.partialProd_zero,
    finCochainEquiv0_apply_ofDiscreteModule]
  exact (cochainEquiv0_apply G M m 1).trans (one_smul G m)

/-- Dehomogenization sends the homogeneous form of a continuous `1`-cochain `c` back to `c`. -/
theorem homogeneousCochainsLinearEquiv_cochainEquiv1 (c : C1 G M) :
    homogeneousCochainsLinearEquiv (ofDiscreteModule ℤ G M) (continuous_ofDiscreteModule_ρ G M) 1
      (cochainEquiv1 G M c) = finCochainEquiv1 G M c := by
  ext g
  refine (homogeneousCochainsLinearEquiv_apply _ _ _ g).trans ?_
  rw [resolutionEval_succ_apply, resolutionEval_succ_apply, resolutionEval_zero_apply]
  refine (cochainEquiv1_apply G M c _ _).trans ?_
  simp only [Fin.tail, Fin.partialProd_zero, Fin.succ_zero_eq_one, Fin.partialProd_one,
    homogeneous1_apply, inv_one, one_mul, one_smul, finCochainEquiv1_apply_ofDiscreteModule]
  -- The sides differ only in the index type, `Fin (0 + 1)` against `Fin 1`, of `0`.
  with_reducible rfl

/-- Dehomogenization sends the homogeneous form of a continuous `2`-cochain `c` back to `c`. -/
theorem homogeneousCochainsLinearEquiv_cochainEquiv2 (c : C2 G M) :
    homogeneousCochainsLinearEquiv (ofDiscreteModule ℤ G M) (continuous_ofDiscreteModule_ρ G M) 2
      (cochainEquiv2 G M c) = finCochainEquiv2 G M c := by
  ext g
  refine (homogeneousCochainsLinearEquiv_apply _ _ _ g).trans ?_
  rw [resolutionEval_succ_apply, resolutionEval_succ_apply, resolutionEval_succ_apply,
    resolutionEval_zero_apply]
  refine (cochainEquiv2_apply G M c _ _ _).trans ?_
  have h₂ : Fin.partialProd g 2 = g 0 * g 1 := by
    simpa [Fin.partialProd_one] using Fin.partialProd_succ g 1
  simp only [Fin.tail, Fin.partialProd_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    Fin.partialProd_one, h₂, homogeneous2_apply, inv_one, one_mul, one_smul, inv_mul_cancel_left,
    finCochainEquiv2_apply_ofDiscreteModule]
  -- The sides differ only in the index types, `Fin (1 + 1)` against `Fin 2`, of `0` and `1`.
  with_reducible rfl

/-- **Degree-one classes.** A cocycle of the inhomogeneous complex with underlying cochain the
continuous `1`-cocycle `c` has, under the identification of cohomology, the class of `c` in the
explicit `H¹`. -/
theorem continuousInhomogeneousCochainsHomologyIso_hom_homologyπ_one (c : Z1 G M)
    (z : (continuousInhomogeneousCochains (ofDiscreteModule ℤ G M)
      (continuous_ofDiscreteModule_ρ G M)).cycles 1)
    (hz : ((continuousInhomogeneousCochains (ofDiscreteModule ℤ G M)
      (continuous_ofDiscreteModule_ρ G M)).iCycles 1).hom z =
        finCochainEquiv1 G M ⟨c.val, Z1_le_C1 G M c.property⟩) :
    (continuousInhomogeneousCochainsHomologyIso (ofDiscreteModule ℤ G M)
      (continuous_ofDiscreteModule_ρ G M) 1).hom
      (((continuousInhomogeneousCochains (ofDiscreteModule ℤ G M)
        (continuous_ofDiscreteModule_ρ G M)).homologyπ 1).hom z) =
      explicitH1AddEquivContinuousCohomology G M c := by
  refine (continuousInhomogeneousCochainsHomologyIso_hom_homologyπ _ 1 z (cocycleEquiv1 G M c)
    ?_).trans (explicitH1AddEquivContinuousCohomology_apply G M c).symm
  refine hz.trans ((homogeneousCochainsLinearEquiv_cochainEquiv1 G M _).symm.trans ?_)
  exact congrArg _ (iCycles_cocycleEquiv1 G M c).symm

/-- **Degree-two classes.** A cocycle of the inhomogeneous complex with underlying cochain the
continuous `2`-cocycle `c` has, under the identification of cohomology, the class of `c` in the
explicit `H²`. -/
theorem continuousInhomogeneousCochainsHomologyIso_hom_homologyπ_two (c : Z2 G M)
    (z : (continuousInhomogeneousCochains (ofDiscreteModule ℤ G M)
      (continuous_ofDiscreteModule_ρ G M)).cycles 2)
    (hz : ((continuousInhomogeneousCochains (ofDiscreteModule ℤ G M)
      (continuous_ofDiscreteModule_ρ G M)).iCycles 2).hom z =
        finCochainEquiv2 G M ⟨c.val, Z2_le_C2 G M c.property⟩) :
    (continuousInhomogeneousCochainsHomologyIso (ofDiscreteModule ℤ G M)
      (continuous_ofDiscreteModule_ρ G M) 2).hom
      (((continuousInhomogeneousCochains (ofDiscreteModule ℤ G M)
        (continuous_ofDiscreteModule_ρ G M)).homologyπ 2).hom z) =
      explicitH2AddEquivContinuousCohomology G M c := by
  refine (continuousInhomogeneousCochainsHomologyIso_hom_homologyπ _ 2 z (cocycleEquiv2 G M c)
    ?_).trans (explicitH2AddEquivContinuousCohomology_apply G M c).symm
  refine hz.trans ((homogeneousCochainsLinearEquiv_cochainEquiv2 G M _).symm.trans ?_)
  exact congrArg _ (iCycles_cocycleEquiv2 G M c).symm

end Comparison

end ContCohomology

end TauCeti
