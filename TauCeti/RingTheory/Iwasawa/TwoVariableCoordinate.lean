/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPowerSeries.Rename
public import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.ContinuousLift
public import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.PowerSeries
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.Product

/-!
# The two-variable cyclotomic Iwasawa algebra

The one-variable `powerSeriesCoordinate` and the universal property `continuousLift`
give `completedCoordinateEquivProd` for two copies of the cyclotomic direction.
-/

public section

open scoped MvPowerSeries.WithPiTopology
open TauCeti.completedGroupAlgebra

namespace TauCeti.Iwasawa

variable (p : ℕ) [Fact p.Prime]

/-- Continuous algebra maps from the completed group algebra of two cyclotomic directions
are determined by their values on the two coordinate generators. -/
theorem completedGroupAlgebra_prod_ext {B : Type*} [Semiring B] [Algebra ℤ_[p] B]
    [TopologicalSpace B] [T2Space B]
    {f g : completedGroupAlgebra ℤ_[p] (Multiplicative ℤ_[p] × Multiplicative ℤ_[p]) →ₐ[ℤ_[p]] B}
    (hf : Continuous f) (hg : Continuous g)
    (h : ∀ i : Fin 2, f (of ℤ_[p] _ (![(Multiplicative.ofAdd 1, 1),
      (1, Multiplicative.ofAdd 1)] i)) = g (of ℤ_[p] _ (![(Multiplicative.ofAdd 1, 1),
      (1, Multiplicative.ofAdd 1)] i))) : f = g := by
  apply algHom_ext_of_continuous hf hg
  let G := Multiplicative ℤ_[p]
  let γ : Fin 2 → G × G := ![(Multiplicative.ofAdd 1, 1), (1, Multiplicative.ofAdd 1)]
  let j : ℕ × ℕ → G × G := fun n ↦
    (Multiplicative.ofAdd (n.1 : ℤ_[p]), Multiplicative.ofAdd (n.2 : ℤ_[p]))
  have hj : DenseRange j := PadicInt.denseRange_natCast.prodMap PadicInt.denseRange_natCast
  have hcont : Continuous (of ℤ_[p] (G × G)) := continuous_of _ _
  refine congrFun (hj.equalizer (hf.comp hcont) (hg.comp hcont) ?_)
  funext n
  have hn : j n = γ 0 ^ n.1 * γ 1 ^ n.2 := by
    have hpw (k : ℕ) : Multiplicative.ofAdd (k : ℤ_[p]) = Multiplicative.ofAdd 1 ^ k := by
      induction k with
      | zero => simp
      | succ k ih => rw [Nat.cast_succ, pow_succ, ← ih]; rfl
    exact Prod.ext (by simp [j, γ, hpw]) (by simp [j, γ, hpw])
  have heq : f (of ℤ_[p] (G × G) (j n)) = g (of ℤ_[p] (G × G) (j n)) := by
    -- Expand both images into powers of the two generators before applying h.
    rw [hn, map_mul, map_pow, map_pow, map_mul, map_pow, map_pow, map_mul, map_pow, map_pow,
      h 0, h 1]
  exact heq

/-- Bundle the inverse map with the continuity and generator formula needed to prove
the two inverse identities. -/
private noncomputable def prodCoordinateInverse :
    {g : completedGroupAlgebra ℤ_[p] (Multiplicative ℤ_[p] × Multiplicative ℤ_[p]) →ₐ[ℤ_[p]]
      MvPowerSeries (Fin 2) ℤ_[p] // Continuous g ∧ ∀ i : Fin 2,
        g (of ℤ_[p] _ (![(Multiplicative.ofAdd 1, 1),
          (1, Multiplicative.ofAdd 1)] i)) = 1 + MvPowerSeries.X i} := by
  classical
  let G := Multiplicative ℤ_[p]
  let S := MvPowerSeries (Fin 2) ℤ_[p]
  let A := completedGroupAlgebra ℤ_[p] (G × G)
  let e := powerSeriesCoordinate (isProP_multiplicative_padicInt p)
    (topologicallyGenerates_ofAdd_one_padicInt p)
  let τ (i : Fin 2) : G →* S :=
    (MvPowerSeries.rename (R := ℤ_[p]) (fun _ : Unit ↦ i)).toMonoidHom.comp
      (e.symm.toMonoidHom.comp (of ℤ_[p] G))
  have hτ (i : Fin 2) : Continuous (τ i) := by
    have hr : Continuous (MvPowerSeries.rename (R := ℤ_[p]) (fun _ : Unit ↦ i)) := by
      refine continuous_pi fun d ↦ ?_
      simpa only [← MvPowerSeries.coeff_apply, MvPowerSeries.coeff_rename] using
        (continuous_finsetSum _ fun j _ ↦ MvPowerSeries.WithPiTopology.continuous_coeff ℤ_[p] j)
    exact hr.comp ((continuous_powerSeriesCoordinate_symm _ _).comp (continuous_of _ _))
  have hτgen (i : Fin 2) : τ i (Multiplicative.ofAdd 1) = 1 + MvPowerSeries.X i := by
    -- Expose the composed maps to use the one-variable generator formula.
    change (MvPowerSeries.rename (fun _ : Unit ↦ i)) (e.symm (of ℤ_[p] G _)) = _
    rw [powerSeriesCoordinate_symm_of, PowerSeries.X_apply, map_add, map_one,
      MvPowerSeries.rename_X]
  let σ : G × G →* S := (τ 0).coprod (τ 1)
  have hσ : Continuous σ := (hτ 0 |>.comp continuous_fst).mul (hτ 1 |>.comp continuous_snd)
  have hc : IsCompactModule ℤ_[p] S :=
    ⟨inferInstance, inferInstance, inferInstanceAs (CompactSpace ((_ →₀ ℕ) → ℤ_[p])),
      inferInstanceAs (TotallyDisconnectedSpace ((_ →₀ ℕ) → ℤ_[p]))⟩
  let g : A →ₐ[ℤ_[p]] S := continuousLift hc σ hσ
  refine ⟨g, continuous_continuousLift hc σ hσ, fun i ↦ ?_⟩
  rw [continuousLift_of]
  fin_cases i <;> simp [σ, hτgen]

/-- Construct the coordinate equivalence together with its variable formula, so the
public API can expose the equivalence without the construction subtype. -/
private noncomputable def prodCoordinate :
    {e : MvPowerSeries (Fin 2) ℤ_[p] ≃ₐ[ℤ_[p]]
      completedGroupAlgebra ℤ_[p] (Multiplicative ℤ_[p] × Multiplicative ℤ_[p]) //
      ∀ i : Fin 2, e (MvPowerSeries.X i) = of ℤ_[p] _ (![(Multiplicative.ofAdd 1, 1),
        (1, Multiplicative.ofAdd 1)] i) - 1} := by
  classical
  let G := Multiplicative ℤ_[p]
  let S := MvPowerSeries (Fin 2) ℤ_[p]
  let A := completedGroupAlgebra ℤ_[p] (G × G)
  haveI : IsLinearTopology A A := (IsCompactModule.self (R := A)).isLinearTopology
  let γ : Fin 2 → G × G := ![(Multiplicative.ofAdd 1, 1), (1, Multiplicative.ofAdd 1)]
  let b : Fin 2 → A := fun i ↦ of ℤ_[p] (G × G) (γ i) - 1
  have hb : MvPowerSeries.HasEval b := by
    refine ⟨fun i ↦ isTopologicallyNilpotent_of_sub_one
      ((isProP_multiplicative_padicInt p).prod (isProP_multiplicative_padicInt p)) _, ?_⟩
    rw [Filter.cofinite_eq_bot]
    exact Filter.tendsto_bot
  let f : S →ₐ[ℤ_[p]] A := MvPowerSeries.aeval hb
  have hf : Continuous f := MvPowerSeries.continuous_aeval hb
  have hfX (i : Fin 2) : f (MvPowerSeries.X i) = b i := by
    have he : f (MvPowerSeries.X i) =
        MvPowerSeries.eval₂ (algebraMap ℤ_[p] A) b (MvPowerSeries.X i) :=
      congrFun (MvPowerSeries.coe_aeval hb) _
    exact he.trans (MvPowerSeries.eval₂_X _ _ i)
  let g := (prodCoordinateInverse p).val
  have hg : Continuous g := (prodCoordinateInverse p).property.1
  have hgγ (i : Fin 2) : g (of ℤ_[p] (G × G) (γ i)) = 1 + MvPowerSeries.X i :=
    (prodCoordinateInverse p).property.2 i
  have hleft : g.comp f = AlgHom.id ℤ_[p] S := by
    have hX (i : Fin 2) : (g.comp f) (MvPowerSeries.X i) = MvPowerSeries.X i := by
      have hbX : g (b i) = MvPowerSeries.X i := by
        rw [map_sub, hgγ, map_one, add_sub_cancel_left]
      exact (congrArg g (hfX i)).trans hbX
    have h₁ := MvPowerSeries.aeval_unique (ε := g.comp f) (hg.comp hf)
    have h₂ := MvPowerSeries.aeval_unique (ε := AlgHom.id ℤ_[p] S) continuous_id
    rw [← h₁, ← h₂]
    congr 1
    exact funext hX
  have hright : f.comp g = AlgHom.id ℤ_[p] A := by
    refine completedGroupAlgebra_prod_ext p (hf.comp hg) continuous_id fun i ↦ ?_
    -- Transport the generator formula and cancel the scalar terms.
    rw [AlgHom.comp_apply, hgγ, map_add, map_one, hfX, add_comm, sub_add_cancel,
      AlgHom.id_apply]
  exact ⟨AlgEquiv.ofAlgHom f g hright hleft, hfX⟩

/-- The two-variable power series coordinate on the completed group algebra of
`Multiplicative ℤ_[p] × Multiplicative ℤ_[p]`, with each variable corresponding to
the group element for its factor minus one. -/
noncomputable def completedCoordinateEquivProd :
    MvPowerSeries (Fin 2) ℤ_[p] ≃ₐ[ℤ_[p]]
      completedGroupAlgebra ℤ_[p] (Multiplicative ℤ_[p] × Multiplicative ℤ_[p]) :=
  (prodCoordinate p).val

/-- Each variable maps to its coordinate generator minus one under
`completedCoordinateEquivProd`. -/
@[simp]
theorem completedCoordinateEquivProd_apply_X (i : Fin 2) :
    completedCoordinateEquivProd p (MvPowerSeries.X i) =
      of ℤ_[p] _ (![(Multiplicative.ofAdd 1, 1), (1, Multiplicative.ofAdd 1)] i) - 1 :=
  (prodCoordinate p).property i

/-- The inverse of `completedCoordinateEquivProd` sends each generator minus one
to the corresponding variable. -/
@[simp]
theorem completedCoordinateEquivProd_symm_apply_sub_one (i : Fin 2) :
    (completedCoordinateEquivProd p).symm
      (of ℤ_[p] _ (![(Multiplicative.ofAdd 1, 1), (1, Multiplicative.ofAdd 1)] i) - 1) =
        MvPowerSeries.X i := by
  rw [← completedCoordinateEquivProd_apply_X, AlgEquiv.symm_apply_apply]

end TauCeti.Iwasawa
