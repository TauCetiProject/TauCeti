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

/-!
# Two-variable coordinates on completed group algebras

For a product of two infinite procyclic pro-`p` groups, `completedCoordinateEquivProd`
identifies the completed group algebra over `ℤ_[p]` with `ℤ_[p]⟦X₀,X₁⟧`, sending each
variable to its factor generator minus one. This gives power-series coordinates for
calculations in the rank-two Iwasawa algebra. The uniqueness principle
`completedGroupAlgebra.algHom_ext_of_continuous_prod` tests continuous maps on the two generators.

## References

* J. Johnson-Leung and G. Kings, *On the equivariant main conjecture for imaginary quadratic
  fields*, §4.1, p. 19; K. Kato, *P-adic Hodge theory and values of zeta functions of modular
  forms*, §15.1, p. 250.
* L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., Theorem 7.1, for the
  one-variable coordinate `powerSeriesCoordinate`.
-/

public section

open scoped MvPowerSeries.WithPiTopology
open TauCeti.completedGroupAlgebra

/-- Power series over the p-adic integers form a compact module in the coefficient topology. -/
theorem MvPowerSeries.isCompactModule_padicInt (p : ℕ) [Fact p.Prime] (σ : Type*) :
    TauCeti.IsCompactModule ℤ_[p] (MvPowerSeries σ ℤ_[p]) :=
  ⟨inferInstance, inferInstance, Pi.compactSpace, Pi.totallyDisconnectedSpace⟩

namespace TauCeti.completedGroupAlgebra

/-- Continuous maps out of a product completed group algebra agree if they agree on the
two factor generators, provided each generates a dense subgroup of its factor. -/
theorem algHom_ext_of_continuous_prod {R G H B : Type*} [CommRing R] [TopologicalSpace R]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [Semiring B] [Algebra R B] [TopologicalSpace B] [T2Space B]
    {a : G} {b : H} (ha : (Subgroup.closure {a}).topologicalClosure = ⊤)
    (hb : (Subgroup.closure {b}).topologicalClosure = ⊤)
    {f g : completedGroupAlgebra R (G × H) →ₐ[R] B} (hf : Continuous f) (hg : Continuous g)
    (hl : f (of R _ (a, 1)) = g (of R _ (a, 1)))
    (hr : f (of R _ (1, b)) = g (of R _ (1, b))) : f = g := by
  apply algHom_ext_of_continuous hf hg
  let F := f.toMonoidHom.comp (of R (G × H))
  let K := g.toMonoidHom.comp (of R (G × H))
  have hF : Continuous F := hf.comp (continuous_of _ _)
  have hK : Continuous K := hg.comp (continuous_of _ _)
  have el : F.comp (MonoidHom.inl G H) = K.comp (MonoidHom.inl G H) :=
    MonoidHom.eq_of_eqOn_of_topologicalClosure_closure_eq_top ha
      (hF.comp (continuous_id.prodMk continuous_const))
      (hK.comp (continuous_id.prodMk continuous_const)) (Set.eqOn_singleton.mpr hl)
  have er : F.comp (MonoidHom.inr G H) = K.comp (MonoidHom.inr G H) :=
    MonoidHom.eq_of_eqOn_of_topologicalClosure_closure_eq_top hb
      (hF.comp (continuous_const.prodMk continuous_id))
      (hK.comp (continuous_const.prodMk continuous_id)) (Set.eqOn_singleton.mpr hr)
  intro x
  have hx : MonoidHom.inl G H x.1 * MonoidHom.inr G H x.2 = x := by simp
  have e₁ : F (MonoidHom.inl G H x.1) = K (MonoidHom.inl G H x.1) :=
    DFunLike.congr_fun el x.1
  have e₂ : F (MonoidHom.inr G H x.2) = K (MonoidHom.inr G H x.2) :=
    DFunLike.congr_fun er x.2
  calc F x = F (MonoidHom.inl G H x.1) * F (MonoidHom.inr G H x.2) := by rw [← map_mul, hx]
    _ = K x := by rw [e₁, e₂, ← map_mul, hx]

end TauCeti.completedGroupAlgebra

namespace TauCeti.Iwasawa

/-- The factor generators embedded in the product, in variable order. -/
def prodGenerator {G H : Type*} [One G] [One H] (a : G) (b : H) : Fin 2 → G × H := ![(a, 1), (1, b)]

/-- The first embedded generator is in the left factor. -/
@[simp] theorem prodGenerator_zero {G H : Type*} [One G] [One H] (a : G) (b : H) :
    prodGenerator a b 0 = (a, 1) := by
  simp [prodGenerator]

/-- The second embedded generator is in the right factor. -/
@[simp] theorem prodGenerator_one {G H : Type*} [One G] [One H] (a : G) (b : H) :
    prodGenerator a b 1 = (1, b) := by
  simp [prodGenerator]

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
  let hc := MvPowerSeries.isCompactModule_padicInt p (Fin 2)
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
      (by simpa only [prodGenerator_zero] using he 0)
      (by simpa only [prodGenerator_one] using he 1)
  exact ⟨AlgEquiv.ofAlgHom f g.val hright hleft, hf, g.property.1, hfX⟩

/-- The power series coordinate on a product of two infinite procyclic pro-`p` groups. -/
noncomputable def completedCoordinateEquivProd :
    MvPowerSeries (Fin 2) ℤ_[p] ≃ₐ[ℤ_[p]] completedGroupAlgebra ℤ_[p] (G × H) :=
  (prodCoordinate hG hH ha hb).val

/-- The two-variable coordinate is continuous for the coefficient topology. -/
@[fun_prop]
theorem continuous_completedCoordinateEquivProd :
    Continuous (completedCoordinateEquivProd hG hH ha hb) :=
  (prodCoordinate hG hH ha hb).property.1

/-- The inverse two-variable coordinate is continuous for the coefficient topology. -/
@[fun_prop]
theorem continuous_completedCoordinateEquivProd_symm :
    Continuous (completedCoordinateEquivProd hG hH ha hb).symm :=
  (prodCoordinate hG hH ha hb).property.2.1

/-- A variable maps to its embedded generator minus one. -/
@[simp] theorem completedCoordinateEquivProd_apply_X (i : Fin 2) :
    completedCoordinateEquivProd hG hH ha hb (MvPowerSeries.X i) =
      of ℤ_[p] _ (prodGenerator a b i) - 1 :=
  (prodCoordinate hG hH ha hb).property.2.2 i

/-- One plus a variable maps to the corresponding group element. -/
@[simp] theorem completedCoordinateEquivProd_one_add_X (i : Fin 2) :
    completedCoordinateEquivProd hG hH ha hb (1 + MvPowerSeries.X i) =
      of ℤ_[p] _ (prodGenerator a b i) := by
  rw [map_add, map_one, completedCoordinateEquivProd_apply_X, add_comm, sub_add_cancel]

/-- An embedded generator maps back to one plus its corresponding variable. -/
@[simp↓] theorem completedCoordinateEquivProd_symm_of (i : Fin 2) :
    (completedCoordinateEquivProd hG hH ha hb).symm (of ℤ_[p] _ (prodGenerator a b i)) =
      1 + MvPowerSeries.X i :=
  (AlgEquiv.symm_apply_eq _).mpr (completedCoordinateEquivProd_one_add_X hG hH ha hb i).symm

end TauCeti.Iwasawa
