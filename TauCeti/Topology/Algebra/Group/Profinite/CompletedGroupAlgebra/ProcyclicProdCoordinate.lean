/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPowerSeries.Rename
public import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.ContinuousLift
public import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.PowerSeries
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.Product
import TauCeti.RingTheory.MvPowerSeries.Compact
import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.Prod

/-!
# Two-variable coordinates for products of procyclic pro-`p` groups

For a product of two infinite procyclic pro-`p` groups, `powerSeriesCoordinateProd`
identifies the completed group algebra over `ℤ_[p]` with `ℤ_[p]⟦X₀,X₁⟧`, sending each
variable to its factor generator minus one. This gives power-series coordinates for
calculations in the rank-two Iwasawa algebra. The uniqueness principle
`completedGroupAlgebra.algHom_ext_of_continuous_prod` tests continuous maps on topological
generating sets, here the two factor generators.

## References

* J. Johnson-Leung and G. Kings, *On the equivariant main conjecture for imaginary quadratic
  fields*, §4.1, p. 19; K. Kato, *P-adic Hodge theory and values of zeta functions of modular
  forms*, §15.1, p. 250.
* L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., Theorem 7.1, for the
  one-variable coordinate `powerSeriesCoordinate`.
-/

public section

open scoped MvPowerSeries.WithPiTopology

namespace TauCeti.completedGroupAlgebra

/-- The factor generators embedded in the product, in variable order. -/
def prodGenerator {G H : Type*} [One G] [One H] (a : G) (b : H) : Fin 2 → G × H := ![(a, 1), (1, b)]

/-- The first embedded generator is in the left factor. -/
@[simp] theorem prodGenerator_zero {G H : Type*} [One G] [One H] (a : G) (b : H) :
    prodGenerator a b 0 = (a, 1) := by simp [prodGenerator]

/-- The second embedded generator is in the right factor. -/
@[simp] theorem prodGenerator_one {G H : Type*} [One G] [One H] (a : G) (b : H) :
    prodGenerator a b 1 = (1, b) := by simp [prodGenerator]

variable {p : ℕ} [Fact p.Prime]
variable {G H : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [Infinite G]
  [CommGroup H] [TopologicalSpace H] [IsTopologicalGroup H]
  [CompactSpace H] [TotallyDisconnectedSpace H] [Infinite H]

variable (hG : IsProP p G) (hH : IsProP p H) {a : G} {b : H}
  (ha : (Subgroup.closure {a}).topologicalClosure = ⊤)
  (hb : (Subgroup.closure {b}).topologicalClosure = ⊤)

/-- The continuous map from a factor into the power series in variable `i`. -/
private noncomputable def factorSeriesMap (i : Fin 2) :
    {τ : G →* MvPowerSeries (Fin 2) ℤ_[p] // Continuous τ ∧ τ a = 1 + MvPowerSeries.X i} := by
  let e := powerSeriesCoordinate hG ha
  let r := MvPowerSeries.rename (R := ℤ_[p]) (fun _ : Unit ↦ i)
  refine ⟨r.toMonoidHom.comp (e.symm.toMonoidHom.comp (of ℤ_[p] G)),
    (MvPowerSeries.continuous_rename _).comp
      ((continuous_powerSeriesCoordinate_symm hG ha).comp (continuous_of _ _)), ?_⟩
  have he : e.symm (of ℤ_[p] G a) = 1 + PowerSeries.X := powerSeriesCoordinate_symm_of hG ha
  have hi : r (e.symm (of ℤ_[p] G a)) = 1 + MvPowerSeries.X i := by
    simp only [he, r, map_add, map_one, PowerSeries.X_apply, MvPowerSeries.rename_X]
  exact hi

/-- The continuous algebra map sending each embedded generator to one plus its variable. -/
private noncomputable def prodCoordinateInverse :
    {g : completedGroupAlgebra ℤ_[p] (G × H) →ₐ[ℤ_[p]] MvPowerSeries (Fin 2) ℤ_[p] //
      Continuous g ∧ ∀ i, g (of ℤ_[p] _ (prodGenerator a b i)) = 1 + MvPowerSeries.X i} := by
  let l := factorSeriesMap hG ha 0
  let r := factorSeriesMap hH hb 1
  let σ := l.val.coprod r.val
  have hσ : Continuous σ :=
    (l.property.1.comp continuous_fst).mul (r.property.1.comp continuous_snd)
  let hc := isCompactModule_mvPowerSeries ℤ_[p] (Fin 2)
  refine ⟨continuousLift hc σ hσ, continuous_continuousLift hc σ hσ, fun i ↦ ?_⟩
  rw [continuousLift_of]
  fin_cases i <;> simp [σ, l.property.2, r.property.2]

/-- The algebra equivalence between the two-variable series and the product group algebra,
continuous in both directions and sending each variable to its embedded generator minus one. -/
private noncomputable def prodCoordinate :
    {e : MvPowerSeries (Fin 2) ℤ_[p] ≃ₐ[ℤ_[p]] completedGroupAlgebra ℤ_[p] (G × H) //
      Continuous e ∧ Continuous e.symm ∧
        ∀ i, e (MvPowerSeries.X i) = of ℤ_[p] _ (prodGenerator a b i) - 1} := by
  let A := completedGroupAlgebra ℤ_[p] (G × H)
  let S := MvPowerSeries (Fin 2) ℤ_[p]
  haveI : IsLinearTopology A A := (IsCompactModule.self (R := A)).isLinearTopology
  let x (i : Fin 2) : A := of ℤ_[p] _ (prodGenerator a b i) - 1
  have hx : MvPowerSeries.HasEval x :=
    ⟨fun i ↦ isTopologicallyNilpotent_of_sub_one (hG.prod hH) _, by
       rw [Filter.cofinite_eq_bot]
       exact Filter.tendsto_bot⟩
  let f := MvPowerSeries.aeval (R := ℤ_[p]) hx
  have hf : Continuous f := MvPowerSeries.continuous_aeval hx
  have hfX (i : Fin 2) : f (MvPowerSeries.X i) = x i :=
    (congrFun (MvPowerSeries.coe_aeval hx) _).trans (MvPowerSeries.eval₂_X _ _ i)
  let g := prodCoordinateInverse hG hH ha hb
  have hleft : g.val.comp f = AlgHom.id ℤ_[p] S := by
    have he (i : Fin 2) : (g.val.comp f) (MvPowerSeries.X i) = MvPowerSeries.X i := by
      simp only [AlgHom.comp_apply, hfX, x, map_sub, g.property.2, map_one, add_sub_cancel_left]
    have h₁ := MvPowerSeries.aeval_unique (ε := g.val.comp f) (g.property.1.comp hf)
    have h₂ := MvPowerSeries.aeval_unique (ε := AlgHom.id ℤ_[p] S) continuous_id
    rw [← h₁, ← h₂]
    congr 1
    exact funext he
  have hright : f.comp g.val = AlgHom.id ℤ_[p] A := by
    have he (i : Fin 2) : (f.comp g.val) (of ℤ_[p] _ (prodGenerator a b i)) =
        (AlgHom.id ℤ_[p] A) (of ℤ_[p] _ (prodGenerator a b i)) := by
      simp [g.property.2, hfX, x, add_comm]
    exact algHom_ext_of_continuous_prod ha hb (hf.comp g.property.1) continuous_id
      (Set.eqOn_singleton.mpr (by simpa only [prodGenerator_zero] using he 0))
      (Set.eqOn_singleton.mpr (by simpa only [prodGenerator_one] using he 1))
  exact ⟨AlgEquiv.ofAlgHom f g.val hright hleft, hf, g.property.1, hfX⟩

/-- The power series coordinate on a product of two infinite procyclic pro-`p` groups. -/
noncomputable def powerSeriesCoordinateProd :
    MvPowerSeries (Fin 2) ℤ_[p] ≃ₐ[ℤ_[p]] completedGroupAlgebra ℤ_[p] (G × H) :=
  (prodCoordinate hG hH ha hb).val

/-- The two-variable coordinate is continuous for the coefficient topology. -/
@[fun_prop]
theorem continuous_powerSeriesCoordinateProd : Continuous (powerSeriesCoordinateProd hG hH ha hb) :=
  (prodCoordinate hG hH ha hb).property.1

/-- The inverse two-variable coordinate is continuous for the coefficient topology. -/
@[fun_prop]
theorem continuous_powerSeriesCoordinateProd_symm :
    Continuous (powerSeriesCoordinateProd hG hH ha hb).symm :=
  (prodCoordinate hG hH ha hb).property.2.1

/-- A variable maps to its embedded generator minus one. -/
theorem powerSeriesCoordinateProd_X (i : Fin 2) :
    powerSeriesCoordinateProd hG hH ha hb (MvPowerSeries.X i) =
      of ℤ_[p] _ (prodGenerator a b i) - 1 :=
  (prodCoordinate hG hH ha hb).property.2.2 i

/-- One plus a variable maps to the corresponding group element. -/
@[simp] theorem powerSeriesCoordinateProd_one_add_X (i : Fin 2) :
    powerSeriesCoordinateProd hG hH ha hb (1 + MvPowerSeries.X i) =
      of ℤ_[p] _ (prodGenerator a b i) := by
  rw [map_add, map_one, powerSeriesCoordinateProd_X, add_comm, sub_add_cancel]

/-- An embedded generator maps back to one plus its corresponding variable. -/
theorem powerSeriesCoordinateProd_symm_of (i : Fin 2) :
    (powerSeriesCoordinateProd hG hH ha hb).symm (of ℤ_[p] _ (prodGenerator a b i)) =
      1 + MvPowerSeries.X i :=
  (AlgEquiv.symm_apply_eq _).mpr (powerSeriesCoordinateProd_one_add_X hG hH ha hb i).symm

/-- The variable for the left factor maps to its generator minus one. -/
@[simp] theorem powerSeriesCoordinateProd_X_0 :
    powerSeriesCoordinateProd hG hH ha hb (MvPowerSeries.X 0) =
      of ℤ_[p] _ (a, 1) - 1 := by
  simpa only [prodGenerator_zero] using powerSeriesCoordinateProd_X hG hH ha hb 0

/-- The left generator maps back to one plus its variable. -/
@[simp] theorem powerSeriesCoordinateProd_symm_of_left :
    (powerSeriesCoordinateProd hG hH ha hb).symm (of ℤ_[p] _ (a, 1)) =
      1 + MvPowerSeries.X 0 := by
  simpa only [prodGenerator_zero] using
    powerSeriesCoordinateProd_symm_of hG hH ha hb 0

/-- The variable for the right factor maps to its generator minus one. -/
@[simp] theorem powerSeriesCoordinateProd_X_1 :
    powerSeriesCoordinateProd hG hH ha hb (MvPowerSeries.X 1) =
      of ℤ_[p] _ (1, b) - 1 := by
  simpa only [prodGenerator_one] using powerSeriesCoordinateProd_X hG hH ha hb 1

/-- The right generator maps back to one plus its variable. -/
@[simp] theorem powerSeriesCoordinateProd_symm_of_right :
    (powerSeriesCoordinateProd hG hH ha hb).symm (of ℤ_[p] _ (1, b)) =
      1 + MvPowerSeries.X 1 := by
  simpa only [prodGenerator_one] using
    powerSeriesCoordinateProd_symm_of hG hH ha hb 1

end TauCeti.completedGroupAlgebra
