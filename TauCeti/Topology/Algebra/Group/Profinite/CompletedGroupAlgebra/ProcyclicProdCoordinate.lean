/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MonoidAlgebra.MvPowerSeries
public import TauCeti.RingTheory.MvPowerSeries.Rename
public import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.ContinuousLift
public import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.PowerSeries
public import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.Prod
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

Adding a finite discrete factor `C` gives `prodPowerSeriesCoordinateProd`, which identifies
`ℤ_p[[C × (G × H)]]` with the two-variable power-series ring `ℤ_p[C]⟦X₀,X₁⟧` over the group ring
`ℤ_p[C]`, sending each variable to its embedded factor generator minus one and each `c ∈ C` to
`(c, 1)`. It is the composite of `ℤ_p[C]⟦X₀,X₁⟧ ≅ ℤ_p⟦X₀,X₁⟧[C]`
(`MonoidAlgebra.mvPowerSeriesAlgEquiv`, `C` finite), the coordinate `powerSeriesCoordinateProd`
applied to the coefficients, and `ℤ_p[[G × H]][C] ≅ ℤ_p[[C × (G × H)]]`
(`completedGroupAlgebra.monoidAlgebraProdEquiv`). A profinite abelian group with finite torsion
subgroup `Δ` and a complement `Γ ≅ ℤ_p²`, such as the Galois group of the ray class field
`K(p^∞𝔣)` of an imaginary quadratic field `K`, is topologically isomorphic to `Δ × (ℤ_p × ℤ_p)`;
transported along such an isomorphism, the coordinate presents its Iwasawa algebra as
`ℤ_p[Δ]⟦S,T⟧`, a power-series ring in two variables over a finite group ring. In particular that
algebra is a domain exactly when `Δ` is trivial (`isDomain_prod_iff_subsingleton`).

## Main definitions

* `TauCeti.completedGroupAlgebra.powerSeriesCoordinateProd hG hH ha hb`: the isomorphism
  `ℤ_p⟦X₀,X₁⟧ ≃ₐ[ℤ_p] ℤ_p[[G × H]]`.
* `TauCeti.completedGroupAlgebra.prodPowerSeriesCoordinateProd C hG hH ha hb`: the isomorphism
  `ℤ_p[C]⟦X₀,X₁⟧ ≃ₐ[ℤ_p] ℤ_p[[C × (G × H)]]` for a finite discrete group `C`, with
  `prodPowerSeriesCoordinateProd_X`, `prodPowerSeriesCoordinateProd_C_single` and
  `prodPowerSeriesCoordinateProd_map_singleOneRingHom` as its values on the variables, on the
  group ring and on the series with coefficients in `ℤ_p`.

## Main results

* `TauCeti.completedGroupAlgebra.isDomain_prod_iff_subsingleton`: `ℤ_p[[C × (G × H)]]`
  is a domain exactly when the finite group `C` is trivial.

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

section FiniteFactor

variable {p : ℕ} [Fact p.Prime] (C : Type*) [Group C] [TopologicalSpace C] [DiscreteTopology C]
  [Finite C] {G H : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [Infinite G]
  [CommGroup H] [TopologicalSpace H] [IsTopologicalGroup H]
  [CompactSpace H] [TotallyDisconnectedSpace H] [Infinite H]
  (hG : IsProP p G) (hH : IsProP p H) {a : G} {b : H}
  (ha : (Subgroup.closure {a}).topologicalClosure = ⊤)
  (hb : (Subgroup.closure {b}).topologicalClosure = ⊤)

/-- **The power-series coordinate of `ℤ_p[[C × (G × H)]]`.** For a finite discrete group `C` and
topological generators `a`, `b` of two infinite commutative pro-`p` groups `G`, `H` (so that
`G × H ≅ ℤ_p²`), the completed group algebra of `C × (G × H)` is the two-variable power-series
ring over the group ring `ℤ_p[C]`. The variable `X i` goes to the embedded generator
`(1, prodGenerator a b i)` minus one, and the group element `c` goes to `(c, 1)`. The coordinate
depends on `a` and `b`. -/
noncomputable def prodPowerSeriesCoordinateProd :
    MvPowerSeries (Fin 2) (MonoidAlgebra ℤ_[p] C) ≃ₐ[ℤ_[p]]
      completedGroupAlgebra ℤ_[p] (C × (G × H)) :=
  (MonoidAlgebra.mvPowerSeriesAlgEquiv ℤ_[p] ℤ_[p] C (Fin 2)).symm.trans
    ((MonoidAlgebra.mapAlgEquiv ℤ_[p] C (powerSeriesCoordinateProd hG hH ha hb)).trans
      (monoidAlgebraProdEquiv ℤ_[p] C (G × H)))

/-- The coordinate collects coefficient series, applies the two-variable coordinate to each
coefficient, and identifies the resulting group algebra with the completed product. -/
theorem prodPowerSeriesCoordinateProd_def :
    prodPowerSeriesCoordinateProd C hG hH ha hb =
      (MonoidAlgebra.mvPowerSeriesAlgEquiv ℤ_[p] ℤ_[p] C (Fin 2)).symm.trans
        ((MonoidAlgebra.mapAlgEquiv ℤ_[p] C (powerSeriesCoordinateProd hG hH ha hb)).trans
          (monoidAlgebraProdEquiv ℤ_[p] C (G × H))) :=
  (rfl)

/-- A series with coefficients in `ℤ_p`, read in `ℤ_p[C]⟦X₀,X₁⟧`, goes to the image of its
two-variable coordinate along the inclusion `G × H → C × (G × H)` of the second factor. -/
theorem prodPowerSeriesCoordinateProd_map_singleOneRingHom (φ : MvPowerSeries (Fin 2) ℤ_[p]) :
    prodPowerSeriesCoordinateProd C hG hH ha hb
        (MvPowerSeries.map (MonoidAlgebra.singleOneRingHom : ℤ_[p] →+* MonoidAlgebra ℤ_[p] C) φ) =
      map ℤ_[p] (MonoidHom.inr C (G × H)) (continuous_inr C (G × H))
        (powerSeriesCoordinateProd hG hH ha hb φ) := by
  have h : (MonoidAlgebra.mvPowerSeriesAlgEquiv ℤ_[p] ℤ_[p] C (Fin 2)).symm
      (MvPowerSeries.map (MonoidAlgebra.singleOneRingHom : ℤ_[p] →+* MonoidAlgebra ℤ_[p] C) φ) =
        MonoidAlgebra.single 1 φ :=
    AlgEquiv.symm_apply_eq _ |>.mpr <| by
      rw [MonoidAlgebra.coe_mvPowerSeriesAlgEquiv, MonoidAlgebra.toMvPowerSeries_single_one]
  -- `mapAlgEquiv` is `mapAlgHom` on the underlying map, so Mathlib's `mapAlgHom_single` applies.
  have hm : MonoidAlgebra.mapAlgEquiv ℤ_[p] C (powerSeriesCoordinateProd hG hH ha hb)
      (MonoidAlgebra.single 1 φ) =
        MonoidAlgebra.single 1 (powerSeriesCoordinateProd hG hH ha hb φ) :=
    MonoidAlgebra.mapAlgHom_single (powerSeriesCoordinateProd hG hH ha hb).toAlgHom 1 φ
  rw [prodPowerSeriesCoordinateProd_def, AlgEquiv.trans_apply, AlgEquiv.trans_apply, h, hm,
    coe_monoidAlgebraProdEquiv, monoidAlgebraProdHom_single_one]

/-- A variable maps to its embedded generator `(1, prodGenerator a b i)` minus one. -/
@[simp]
theorem prodPowerSeriesCoordinateProd_X (i : Fin 2) :
    prodPowerSeriesCoordinateProd C hG hH ha hb (MvPowerSeries.X i) =
      of ℤ_[p] (C × (G × H)) (1, prodGenerator a b i) - 1 := by
  rw [← MvPowerSeries.map_X (MonoidAlgebra.singleOneRingHom : ℤ_[p] →+* MonoidAlgebra ℤ_[p] C),
    prodPowerSeriesCoordinateProd_map_singleOneRingHom, powerSeriesCoordinateProd_X, map_sub,
    map_of, map_one, MonoidHom.inr_apply]

/-- One plus a variable maps to the corresponding embedded generator. -/
@[simp]
theorem prodPowerSeriesCoordinateProd_one_add_X (i : Fin 2) :
    prodPowerSeriesCoordinateProd C hG hH ha hb (1 + MvPowerSeries.X i) =
      of ℤ_[p] (C × (G × H)) (1, prodGenerator a b i) := by
  rw [map_add, map_one, prodPowerSeriesCoordinateProd_X, add_sub_cancel]

/-- The coordinate sends the constant `a' · c` of the group ring to `a'` times the group element
`(c, 1)`. -/
@[simp]
theorem prodPowerSeriesCoordinateProd_C_single (c : C) (a' : ℤ_[p]) :
    prodPowerSeriesCoordinateProd C hG hH ha hb (MvPowerSeries.C (MonoidAlgebra.single c a')) =
      algebraMap ℤ_[p] (completedGroupAlgebra ℤ_[p] (C × (G × H))) a' *
        of ℤ_[p] (C × (G × H)) (c, 1) := by
  -- `mapAlgEquiv` is `mapAlgHom` on the underlying map, so Mathlib's `mapAlgHom_single` applies.
  have hm : MonoidAlgebra.mapAlgEquiv ℤ_[p] C (powerSeriesCoordinateProd hG hH ha hb)
      (MonoidAlgebra.single c (MvPowerSeries.C a')) =
        MonoidAlgebra.single c (powerSeriesCoordinateProd hG hH ha hb (MvPowerSeries.C a')) :=
    MonoidAlgebra.mapAlgHom_single (powerSeriesCoordinateProd hG hH ha hb).toAlgHom c
      (MvPowerSeries.C a')
  rw [prodPowerSeriesCoordinateProd_def, AlgEquiv.trans_apply, AlgEquiv.trans_apply,
    MonoidAlgebra.mvPowerSeriesAlgEquiv_symm_C_single, hm, MvPowerSeries.c_eq_algebraMap,
    AlgEquiv.commutes, coe_monoidAlgebraProdEquiv, monoidAlgebraProdHom_single, AlgHom.commutes]

/-- The coordinate sends the group element `c` of the group ring to the group element `(c, 1)`. -/
theorem prodPowerSeriesCoordinateProd_C_single_one (c : C) :
    prodPowerSeriesCoordinateProd C hG hH ha hb (MvPowerSeries.C (MonoidAlgebra.single c 1)) =
      of ℤ_[p] (C × (G × H)) (c, 1) := by
  rw [prodPowerSeriesCoordinateProd_C_single, map_one, one_mul]

/-- The inverse coordinate sends the group element `(c, 1)` to the group element `c` of the
group ring. -/
@[simp]
theorem prodPowerSeriesCoordinateProd_symm_of_inl (c : C) :
    (prodPowerSeriesCoordinateProd C hG hH ha hb).symm (of ℤ_[p] (C × (G × H)) (c, 1)) =
      MvPowerSeries.C (MonoidAlgebra.single c 1) :=
  (prodPowerSeriesCoordinateProd C hG hH ha hb).symm_apply_eq.mpr
    (prodPowerSeriesCoordinateProd_C_single_one C hG hH ha hb c).symm

/-- The inverse coordinate sends the embedded generator `(1, prodGenerator a b i)` to one plus
its variable. -/
@[simp]
theorem prodPowerSeriesCoordinateProd_symm_of_inr (i : Fin 2) :
    (prodPowerSeriesCoordinateProd C hG hH ha hb).symm
        (of ℤ_[p] (C × (G × H)) (1, prodGenerator a b i)) =
      1 + MvPowerSeries.X i :=
  (prodPowerSeriesCoordinateProd C hG hH ha hb).symm_apply_eq.mpr
    (prodPowerSeriesCoordinateProd_one_add_X C hG hH ha hb i).symm

/-- The inverse coordinate sends the generator `(1, (a, 1))` of the first `ℤ_p`-factor to one plus
the first variable. -/
@[simp]
theorem prodPowerSeriesCoordinateProd_symm_of_inr_left :
    (prodPowerSeriesCoordinateProd C hG hH ha hb).symm (of ℤ_[p] (C × (G × H)) (1, (a, 1))) =
      1 + MvPowerSeries.X 0 := by
  simpa only [prodGenerator_zero] using prodPowerSeriesCoordinateProd_symm_of_inr C hG hH ha hb 0

/-- The inverse coordinate sends the generator `(1, (1, b))` of the second `ℤ_p`-factor to one
plus the second variable. -/
@[simp]
theorem prodPowerSeriesCoordinateProd_symm_of_inr_right :
    (prodPowerSeriesCoordinateProd C hG hH ha hb).symm (of ℤ_[p] (C × (G × H)) (1, (1, b))) =
      1 + MvPowerSeries.X 1 := by
  simpa only [prodGenerator_one] using prodPowerSeriesCoordinateProd_symm_of_inr C hG hH ha hb 1

include hG hH ha hb in
/-- **`ℤ_p[[C × (G × H)]]` is a domain exactly when `C` is trivial.** Through the coordinate it is
`ℤ_p[C]⟦X₀,X₁⟧`, which is a domain exactly when `ℤ_p[C]` is; a nontrivial finite group `C` has
an element `c ≠ 1` of finite order, and `c - 1` is a zero divisor of `ℤ_p[C]`. -/
theorem isDomain_prod_iff_subsingleton :
    IsDomain (completedGroupAlgebra ℤ_[p] (C × (G × H))) ↔ Subsingleton C := by
  let e := prodPowerSeriesCoordinateProd C hG hH ha hb
  constructor
  · intro _
    -- `ℤ_p[C]` embeds into the domain as the constant series.
    let f : MonoidAlgebra ℤ_[p] C →+* completedGroupAlgebra ℤ_[p] (C × (G × H)) :=
      (e : MvPowerSeries (Fin 2) (MonoidAlgebra ℤ_[p] C) →+* _).comp MvPowerSeries.C
    have hf : Function.Injective f := e.injective.comp MvPowerSeries.C_injective
    have : IsDomain (MonoidAlgebra ℤ_[p] C) := hf.isDomain f
    exact subsingleton_of_forall_eq 1 fun c ↦
      eq_one_of_isOfFinOrder_of_noZeroDivisors ℤ_[p] (isOfFinOrder_of_finite c)
  · intro _
    have : IsDomain (MonoidAlgebra ℤ_[p] C) :=
      (MonoidAlgebra.uniqueAlgEquiv ℤ_[p] C).injective.isDomain
        (MonoidAlgebra.uniqueAlgEquiv ℤ_[p] C (A := ℤ_[p]))
    have : IsDomain (MvPowerSeries (Fin 2) (MonoidAlgebra ℤ_[p] C)) := NoZeroDivisors.to_isDomain _
    exact e.symm.injective.isDomain e.symm

end FiniteFactor

end TauCeti.completedGroupAlgebra
