/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MonoidAlgebra.MvPowerSeries
public import TauCeti.RingTheory.MvPowerSeries.BaseChange
public import TauCeti.RingTheory.MvPowerSeries.Rename
public import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.BaseChange
public import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.ContinuousLift
public import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.PowerSeries
public import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.Prod.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.Product
import TauCeti.Algebra.MonoidAlgebra.Basic
import TauCeti.RingTheory.MvPowerSeries.Compact

/-!
# Two-variable coordinates for products of procyclic pro-`p` groups

For a product of two infinite procyclic pro-`p` groups, `powerSeriesCoordinateProd`
identifies the completed group algebra over `ℤ_[p]` with `ℤ_[p]⟦X₀,X₁⟧`, sending each
variable to its factor generator minus one. This gives power-series coordinates for
calculations in the rank-two Iwasawa algebra. The uniqueness principle
`completedGroupAlgebra.algHom_ext_of_continuous_prod` tests continuous maps on topological
generating sets, here the two factor generators.

The coordinate has a counterpart over any commutative `ℤ_p`-algebra `O` that is finite and free
as a `ℤ_p`-module, such as the ring of integers of a finite extension of `ℚ_p`.
`powerSeriesCoordinateProdBaseChange` identifies `O⟦X₀,X₁⟧` with `O[[G × H]]`: it is the
coordinate over `ℤ_p` tensored with `O`, read through the identifications
`O ⊗ ℤ_p⟦X₀,X₁⟧ ≅ O⟦X₀,X₁⟧` (`MvPowerSeries.baseChangeEquiv`) and `O ⊗ ℤ_p[[G × H]] ≅ O[[G × H]]`
(`completedGroupAlgebra.baseChangeEquiv`), which hold because `O` is finite and free. Over
`O = ℤ_p` it is `powerSeriesCoordinateProd` (`powerSeriesCoordinateProdBaseChange_self`).

Adding a finite discrete factor `C` gives `prodPowerSeriesCoordinateProd`, which identifies
`O[[C × (G × H)]]` with the two-variable power-series ring `O[C]⟦X₀,X₁⟧` over the group ring
`O[C]`, sending each variable to its embedded factor generator minus one and each `c ∈ C` to
`(c, 1)`. It is the composite of `O[C]⟦X₀,X₁⟧ ≅ O⟦X₀,X₁⟧[C]`
(`MonoidAlgebra.mvPowerSeriesAlgEquiv`, `C` finite), the coordinate
`powerSeriesCoordinateProdBaseChange` applied to the coefficients, and
`O[[G × H]][C] ≅ O[[C × (G × H)]]` (`completedGroupAlgebra.monoidAlgebraProdEquiv`). A profinite
abelian group with finite torsion subgroup `Δ` and a complement `Γ ≅ ℤ_p²`, such as the Galois
group of the ray class field `K(p^∞𝔣)` of an imaginary quadratic field `K`, is topologically
isomorphic to `Δ × (ℤ_p × ℤ_p)`; transported along such an isomorphism, the coordinate presents
its Iwasawa algebra as `O[Δ]⟦S,T⟧`, a power-series ring in two variables over a finite group ring.
For a domain `O`, that algebra is a domain exactly when `Δ` is trivial
(`isDomain_prod_iff_subsingleton`).

## Main definitions

* `TauCeti.completedGroupAlgebra.powerSeriesCoordinateProd hG hH ha hb`: the isomorphism
  `ℤ_p⟦X₀,X₁⟧ ≃ₐ[ℤ_p] ℤ_p[[G × H]]`.
* `TauCeti.completedGroupAlgebra.powerSeriesCoordinateProdBaseChange O hG hH ha hb`: the
  isomorphism `O⟦X₀,X₁⟧ ≃ₐ[O] O[[G × H]]` for `O` finite and free over `ℤ_p`, with
  `powerSeriesCoordinateProdBaseChange_map` as its value on the series with coefficients in `ℤ_p`.
* `TauCeti.completedGroupAlgebra.prodPowerSeriesCoordinateProd O C hG hH ha hb`: the isomorphism
  `O[C]⟦X₀,X₁⟧ ≃ₐ[O] O[[C × (G × H)]]` for a finite discrete group `C`, with
  `prodPowerSeriesCoordinateProd_X`, `prodPowerSeriesCoordinateProd_C_single` and
  `prodPowerSeriesCoordinateProd_map_singleOneRingHom` as its values on the variables, on the
  group ring and on the series with coefficients in `O`.

## Main results

* `TauCeti.completedGroupAlgebra.isDomain_prod_iff_subsingleton`: for a domain `O`,
  `O[[C × (G × H)]]` is a domain exactly when the finite group `C` is trivial.

## References

* A. A. Burungale and Y. Tian, *A rank zero p-converse to a theorem of Gross–Zagier, Kolyvagin
  and Rubin*, §2.1.1, p. 3.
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

section Procyclic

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
@[simp] theorem powerSeriesCoordinateProd_X (i : Fin 2) :
    powerSeriesCoordinateProd hG hH ha hb (MvPowerSeries.X i) =
      of ℤ_[p] _ (prodGenerator a b i) - 1 :=
  (prodCoordinate hG hH ha hb).property.2.2 i

/-- One plus a variable maps to the corresponding group element. -/
@[simp] theorem powerSeriesCoordinateProd_one_add_X (i : Fin 2) :
    powerSeriesCoordinateProd hG hH ha hb (1 + MvPowerSeries.X i) =
      of ℤ_[p] _ (prodGenerator a b i) := by
  rw [map_add, map_one, powerSeriesCoordinateProd_X, add_comm, sub_add_cancel]

/-- An embedded generator maps back to one plus its corresponding variable. -/
@[simp] theorem powerSeriesCoordinateProd_symm_of (i : Fin 2) :
    (powerSeriesCoordinateProd hG hH ha hb).symm (of ℤ_[p] _ (prodGenerator a b i)) =
      1 + MvPowerSeries.X i :=
  (AlgEquiv.symm_apply_eq _).mpr (powerSeriesCoordinateProd_one_add_X hG hH ha hb i).symm

/-- The left generator maps back to one plus its variable. -/
@[simp] theorem powerSeriesCoordinateProd_symm_of_left :
    (powerSeriesCoordinateProd hG hH ha hb).symm (of ℤ_[p] _ (a, 1)) =
      1 + MvPowerSeries.X 0 := by
  simpa only [prodGenerator_zero] using
    powerSeriesCoordinateProd_symm_of hG hH ha hb 0

/-- The right generator maps back to one plus its variable. -/
@[simp] theorem powerSeriesCoordinateProd_symm_of_right :
    (powerSeriesCoordinateProd hG hH ha hb).symm (of ℤ_[p] _ (1, b)) =
      1 + MvPowerSeries.X 1 := by
  simpa only [prodGenerator_one] using
    powerSeriesCoordinateProd_symm_of hG hH ha hb 1

end Procyclic

section BaseChange

variable {p : ℕ} [Fact p.Prime] (O : Type*) [CommRing O] [Algebra ℤ_[p] O]
  [Module.Free ℤ_[p] O] [Module.Finite ℤ_[p] O]
  {G H : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [Infinite G]
  [CommGroup H] [TopologicalSpace H] [IsTopologicalGroup H]
  [CompactSpace H] [TotallyDisconnectedSpace H] [Infinite H]
  (hG : IsProP p G) (hH : IsProP p H) {a : G} {b : H}
  (ha : (Subgroup.closure {a}).topologicalClosure = ⊤)
  (hb : (Subgroup.closure {b}).topologicalClosure = ⊤)

/-- **The two-variable coordinate over a finite free `ℤ_p`-algebra.** For a commutative
`ℤ_p`-algebra `O` that is finite and free as a `ℤ_p`-module, such as the ring of integers of a
finite extension of `ℚ_p`, the coordinate `powerSeriesCoordinateProd` extends to an isomorphism
`O⟦X₀,X₁⟧ ≃ₐ[O] O[[G × H]]` sending each variable to its embedded generator minus one. It is the
composite of `O⟦X₀,X₁⟧ ≅ O ⊗ ℤ_p⟦X₀,X₁⟧` (`MvPowerSeries.baseChangeEquiv`), the coordinate over
`ℤ_p` on the second factor, and `O ⊗ ℤ_p[[G × H]] ≅ O[[G × H]]`
(`completedGroupAlgebra.baseChangeEquiv`). -/
noncomputable def powerSeriesCoordinateProdBaseChange :
    MvPowerSeries (Fin 2) O ≃ₐ[O] completedGroupAlgebra O (G × H) :=
  (MvPowerSeries.baseChangeEquiv (Fin 2) ℤ_[p] O).symm.trans
    ((Algebra.TensorProduct.congr AlgEquiv.refl (powerSeriesCoordinateProd hG hH ha hb)).trans
      (baseChangeEquiv ℤ_[p] O (G × H)))

/-- The coordinate over `O` moves to `O ⊗ ℤ_p⟦X₀,X₁⟧`, applies the coordinate over `ℤ_p` to the
second factor, and identifies `O ⊗ ℤ_p[[G × H]]` with `O[[G × H]]`. -/
theorem powerSeriesCoordinateProdBaseChange_def :
    powerSeriesCoordinateProdBaseChange O hG hH ha hb =
      (MvPowerSeries.baseChangeEquiv (Fin 2) ℤ_[p] O).symm.trans
        ((Algebra.TensorProduct.congr AlgEquiv.refl (powerSeriesCoordinateProd hG hH ha hb)).trans
          (baseChangeEquiv ℤ_[p] O (G × H))) :=
  (rfl)

/-- On series with coefficients from `ℤ_p`, the coordinate over `O` is the coordinate over `ℤ_p`
followed by extension of the coefficients. Since these series span `O⟦X₀,X₁⟧` over `O`, this
determines the `O`-algebra map. -/
@[simp]
theorem powerSeriesCoordinateProdBaseChange_map (φ : MvPowerSeries (Fin 2) ℤ_[p]) :
    powerSeriesCoordinateProdBaseChange O hG hH ha hb (MvPowerSeries.map (algebraMap ℤ_[p] O) φ) =
      mapRingHom (G × H) (algebraMap ℤ_[p] O) (powerSeriesCoordinateProd hG hH ha hb φ) := by
  simp [powerSeriesCoordinateProdBaseChange]

/-- Over `O = ℤ_p` the coordinate is `powerSeriesCoordinateProd`. -/
theorem powerSeriesCoordinateProdBaseChange_self :
    powerSeriesCoordinateProdBaseChange ℤ_[p] hG hH ha hb = powerSeriesCoordinateProd hG hH ha hb :=
  AlgEquiv.ext fun φ ↦ by
    simpa [Algebra.algebraMap_self, MvPowerSeries.map_id, mapRingHom_id] using
      powerSeriesCoordinateProdBaseChange_map ℤ_[p] hG hH ha hb φ

/-- A variable maps to its embedded generator minus one. -/
@[simp] theorem powerSeriesCoordinateProdBaseChange_X (i : Fin 2) :
    powerSeriesCoordinateProdBaseChange O hG hH ha hb (MvPowerSeries.X i) =
      of O _ (prodGenerator a b i) - 1 := by
  rw [← MvPowerSeries.map_X (algebraMap ℤ_[p] O), powerSeriesCoordinateProdBaseChange_map,
    powerSeriesCoordinateProd_X, map_sub, mapRingHom_of, map_one]

/-- One plus a variable maps to the corresponding group element. -/
@[simp] theorem powerSeriesCoordinateProdBaseChange_one_add_X (i : Fin 2) :
    powerSeriesCoordinateProdBaseChange O hG hH ha hb (1 + MvPowerSeries.X i) =
      of O _ (prodGenerator a b i) := by
  rw [map_add, map_one, powerSeriesCoordinateProdBaseChange_X, add_sub_cancel]

/-- An embedded generator maps back to one plus its corresponding variable. -/
@[simp] theorem powerSeriesCoordinateProdBaseChange_symm_of (i : Fin 2) :
    (powerSeriesCoordinateProdBaseChange O hG hH ha hb).symm (of O _ (prodGenerator a b i)) =
      1 + MvPowerSeries.X i :=
  (AlgEquiv.symm_apply_eq _).mpr
    (powerSeriesCoordinateProdBaseChange_one_add_X O hG hH ha hb i).symm

/-- The left generator maps back to one plus its variable. -/
@[simp] theorem powerSeriesCoordinateProdBaseChange_symm_of_left :
    (powerSeriesCoordinateProdBaseChange O hG hH ha hb).symm (of O _ (a, 1)) =
      1 + MvPowerSeries.X 0 := by
  simpa only [prodGenerator_zero] using powerSeriesCoordinateProdBaseChange_symm_of O hG hH ha hb 0

/-- The right generator maps back to one plus its variable. -/
@[simp] theorem powerSeriesCoordinateProdBaseChange_symm_of_right :
    (powerSeriesCoordinateProdBaseChange O hG hH ha hb).symm (of O _ (1, b)) =
      1 + MvPowerSeries.X 1 := by
  simpa only [prodGenerator_one] using powerSeriesCoordinateProdBaseChange_symm_of O hG hH ha hb 1

end BaseChange

section FiniteFactor

variable {p : ℕ} [Fact p.Prime] (O : Type*) [CommRing O] [Algebra ℤ_[p] O]
  [Module.Free ℤ_[p] O] [Module.Finite ℤ_[p] O]
  (C : Type*) [Group C] [TopologicalSpace C] [DiscreteTopology C]
  [Finite C] {G H : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [Infinite G]
  [CommGroup H] [TopologicalSpace H] [IsTopologicalGroup H]
  [CompactSpace H] [TotallyDisconnectedSpace H] [Infinite H]
  (hG : IsProP p G) (hH : IsProP p H) {a : G} {b : H}
  (ha : (Subgroup.closure {a}).topologicalClosure = ⊤)
  (hb : (Subgroup.closure {b}).topologicalClosure = ⊤)

/-- **The power-series coordinate of `O[[C × (G × H)]]`.** For a finite discrete group `C`,
topological generators `a`, `b` of two infinite commutative pro-`p` groups `G`, `H` (so that
`G × H ≅ ℤ_p²`), and a commutative `ℤ_p`-algebra `O` that is finite and free as a `ℤ_p`-module,
the completed group algebra `O[[C × (G × H)]]` is the two-variable power-series ring over the
group ring `O[C]`. The variable `X i` goes to the embedded generator `(1, prodGenerator a b i)`
minus one, and the group element `c` goes to `(c, 1)`. The coordinate depends on `a` and `b`. -/
noncomputable def prodPowerSeriesCoordinateProd :
    MvPowerSeries (Fin 2) (MonoidAlgebra O C) ≃ₐ[O] completedGroupAlgebra O (C × (G × H)) :=
  (MonoidAlgebra.mvPowerSeriesAlgEquiv O O C (Fin 2)).symm.trans
    ((MonoidAlgebra.mapAlgEquiv O C (powerSeriesCoordinateProdBaseChange O hG hH ha hb)).trans
      (monoidAlgebraProdEquiv O C (G × H)))

/-- The coordinate collects coefficient series, applies the two-variable coordinate to each
coefficient, and identifies the resulting group algebra with the completed product. -/
theorem prodPowerSeriesCoordinateProd_def :
    prodPowerSeriesCoordinateProd O C hG hH ha hb =
      (MonoidAlgebra.mvPowerSeriesAlgEquiv O O C (Fin 2)).symm.trans
        ((MonoidAlgebra.mapAlgEquiv O C (powerSeriesCoordinateProdBaseChange O hG hH ha hb)).trans
          (monoidAlgebraProdEquiv O C (G × H))) :=
  (rfl)

/-- A series with coefficients in `O`, read in `O[C]⟦X₀,X₁⟧`, goes to the image of its
two-variable coordinate along the inclusion `G × H → C × (G × H)` of the second factor. -/
theorem prodPowerSeriesCoordinateProd_map_singleOneRingHom (φ : MvPowerSeries (Fin 2) O) :
    prodPowerSeriesCoordinateProd O C hG hH ha hb
        (MvPowerSeries.map (MonoidAlgebra.singleOneRingHom : O →+* MonoidAlgebra O C) φ) =
      map O (MonoidHom.inr C (G × H)) (continuous_inr C (G × H))
        (powerSeriesCoordinateProdBaseChange O hG hH ha hb φ) := by
  simp [prodPowerSeriesCoordinateProd_def]

/-- A variable maps to its embedded generator `(1, prodGenerator a b i)` minus one. -/
@[simp]
theorem prodPowerSeriesCoordinateProd_X (i : Fin 2) :
    prodPowerSeriesCoordinateProd O C hG hH ha hb (MvPowerSeries.X i) =
      of O (C × (G × H)) (1, prodGenerator a b i) - 1 := by
  rw [← MvPowerSeries.map_X (MonoidAlgebra.singleOneRingHom : O →+* MonoidAlgebra O C),
    prodPowerSeriesCoordinateProd_map_singleOneRingHom, powerSeriesCoordinateProdBaseChange_X,
    map_sub, map_of, map_one, MonoidHom.inr_apply]

/-- One plus a variable maps to the corresponding embedded generator. -/
@[simp]
theorem prodPowerSeriesCoordinateProd_one_add_X (i : Fin 2) :
    prodPowerSeriesCoordinateProd O C hG hH ha hb (1 + MvPowerSeries.X i) =
      of O (C × (G × H)) (1, prodGenerator a b i) := by
  rw [map_add, map_one, prodPowerSeriesCoordinateProd_X, add_sub_cancel]

/-- The coordinate sends the constant `a' · c` of the group ring to `a'` times the group element
`(c, 1)`. -/
@[simp]
theorem prodPowerSeriesCoordinateProd_C_single (c : C) (a' : O) :
    prodPowerSeriesCoordinateProd O C hG hH ha hb (MvPowerSeries.C (MonoidAlgebra.single c a')) =
      algebraMap O (completedGroupAlgebra O (C × (G × H))) a' * of O (C × (G × H)) (c, 1) := by
  simp [prodPowerSeriesCoordinateProd_def, MvPowerSeries.c_eq_algebraMap,
    monoidAlgebraProdHom_single]

/-- The coordinate sends the group element `c` of the group ring to the group element `(c, 1)`. -/
theorem prodPowerSeriesCoordinateProd_C_single_one (c : C) :
    prodPowerSeriesCoordinateProd O C hG hH ha hb (MvPowerSeries.C (MonoidAlgebra.single c 1)) =
      of O (C × (G × H)) (c, 1) := by
  rw [prodPowerSeriesCoordinateProd_C_single, map_one, one_mul]

/-- The inverse coordinate sends the group element `(c, 1)` to the group element `c` of the
group ring. -/
@[simp]
theorem prodPowerSeriesCoordinateProd_symm_of_inl (c : C) :
    (prodPowerSeriesCoordinateProd O C hG hH ha hb).symm (of O (C × (G × H)) (c, 1)) =
      MvPowerSeries.C (MonoidAlgebra.single c 1) :=
  (prodPowerSeriesCoordinateProd O C hG hH ha hb).symm_apply_eq.mpr
    (prodPowerSeriesCoordinateProd_C_single_one O C hG hH ha hb c).symm

/-- The inverse coordinate sends the embedded generator `(1, prodGenerator a b i)` to one plus
its variable. -/
@[simp]
theorem prodPowerSeriesCoordinateProd_symm_of_inr (i : Fin 2) :
    (prodPowerSeriesCoordinateProd O C hG hH ha hb).symm
        (of O (C × (G × H)) (1, prodGenerator a b i)) =
      1 + MvPowerSeries.X i :=
  (prodPowerSeriesCoordinateProd O C hG hH ha hb).symm_apply_eq.mpr
    (prodPowerSeriesCoordinateProd_one_add_X O C hG hH ha hb i).symm

/-- The inverse coordinate sends the generator `(1, (a, 1))` of the first `ℤ_p`-factor to one plus
the first variable. -/
@[simp]
theorem prodPowerSeriesCoordinateProd_symm_of_inr_left :
    (prodPowerSeriesCoordinateProd O C hG hH ha hb).symm (of O (C × (G × H)) (1, (a, 1))) =
      1 + MvPowerSeries.X 0 := by
  simpa only [prodGenerator_zero] using
    prodPowerSeriesCoordinateProd_symm_of_inr O C hG hH ha hb 0

/-- The inverse coordinate sends the generator `(1, (1, b))` of the second `ℤ_p`-factor to one
plus the second variable. -/
@[simp]
theorem prodPowerSeriesCoordinateProd_symm_of_inr_right :
    (prodPowerSeriesCoordinateProd O C hG hH ha hb).symm (of O (C × (G × H)) (1, (1, b))) =
      1 + MvPowerSeries.X 1 := by
  simpa only [prodGenerator_one] using
    prodPowerSeriesCoordinateProd_symm_of_inr O C hG hH ha hb 1

include hG hH ha hb in
/-- **`O[[C × (G × H)]]` is a domain exactly when `C` is trivial**, for a domain `O` finite and
free over `ℤ_p`. Through the coordinate it is `O[C]⟦X₀,X₁⟧`, which is a domain exactly when
`O[C]` is; a nontrivial finite group `C` has an element `c ≠ 1` of finite order, and `c - 1` is a
zero divisor of `O[C]`. -/
theorem isDomain_prod_iff_subsingleton [IsDomain O] :
    IsDomain (completedGroupAlgebra O (C × (G × H))) ↔ Subsingleton C := by
  let e := prodPowerSeriesCoordinateProd O C hG hH ha hb
  constructor
  · intro _
    -- `O[C]` embeds into the domain as the constant series.
    let f : MonoidAlgebra O C →+* completedGroupAlgebra O (C × (G × H)) :=
      (e : MvPowerSeries (Fin 2) (MonoidAlgebra O C) →+* _).comp MvPowerSeries.C
    have hf : Function.Injective f := e.injective.comp MvPowerSeries.C_injective
    have : IsDomain (MonoidAlgebra O C) := hf.isDomain f
    exact subsingleton_of_forall_eq 1 fun c ↦
      eq_one_of_isOfFinOrder_of_noZeroDivisors O (isOfFinOrder_of_finite c)
  · intro _
    have : IsDomain (MonoidAlgebra O C) :=
      (MonoidAlgebra.uniqueAlgEquiv O C).injective.isDomain
        (MonoidAlgebra.uniqueAlgEquiv O C (A := O))
    have : IsDomain (MvPowerSeries (Fin 2) (MonoidAlgebra O C)) := NoZeroDivisors.to_isDomain _
    exact e.symm.injective.isDomain e.symm

end FiniteFactor

end TauCeti.completedGroupAlgebra
