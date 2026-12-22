/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Giada Franz, The Tau Ceti contributors
-/
module

public import Mathlib.Order.Preorder.Finite
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Instances.AddCircle.Defs
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Closed lifts of loops through coverings

This file gives two criteria for the lift of a loop through a covering map to be closed.

* **Ordered fibres.** A lift of a loop is closed if the initial fiber is finite and a continuous
  height in a linearly ordered space with closed order separates points in each fiber along the
  loop (`IsCoveringMap.apply_one_eq_apply_zero_of_injOn_fiber`). Distinct lifts never meet, so
  their heights keep their order. A strictly monotone self-map of a finite linear order fixes each
  point.
* **Null-homotopic loops.** If a `T`-periodic map `ℝ → B` is a null-homotopic loop
  `ℝ / Tℤ → B`, then every continuous lift of it through a covering map is `T`-periodic
  (`IsCoveringMap.periodic_of_nullhomotopic`). Lift the null-homotopy, read on `ℝ`, starting at the
  given lift: at its end it lifts a constant map, so it is constant, and for each `t` the lifted
  paths through `t` and `t + T` lift the same path and agree at their ends, hence at their starts.

Adapted from Giada Franz's formalization in
[ColdingMinicozziTheory](https://github.com/riccardobrasca/ColdingMinicozziTheory/blob/b30e86b2c963e206ab7ee1435ab5665fe7db0cce/ForTauCeti/Topology/Covering/ClosedLift.lean).

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Proposition 1.30 (the
  homotopy lifting property of covering spaces).
* T. H. Colding and W. P. Minicozzi II, *The space of embedded minimal surfaces of fixed genus
  in a 3-manifold II; Multi-valued graphs in disks*, Ann. of Math. 160 (2004), 69–92,
  proof of Lemma 1.10. The real-valued height is the coordinate normal to the projection plane.
-/

public section

open Set unitInterval

namespace IsCoveringMap

/-- A lift of a loop is closed when its initial fiber is finite and a continuous height in a
linearly ordered space with closed order separates points in each fiber along the loop. -/
theorem apply_one_eq_apply_zero_of_injOn_fiber {E B : Type*} [TopologicalSpace E]
    [TopologicalSpace B] {p : E → B} (hp : IsCoveringMap p) {Γ : C(I, E)}
    (hΓ : p (Γ 1) = p (Γ 0)) (hfin : (p ⁻¹' {p (Γ 0)}).Finite)
    {α : Type*} [LinearOrder α] [TopologicalSpace α] [OrderClosedTopology α]
    {h : E → α} (hh : Continuous h) (hsep : ∀ t, InjOn h (p ⁻¹' {p (Γ t)})) :
    Γ 1 = Γ 0 := by
  let S := p ⁻¹' {p (Γ 0)}
  let γ : C(I, B) := ⟨p ∘ Γ, hp.continuous.comp Γ.continuous⟩
  let L (y : S) := hp.liftPath γ y (mem_singleton_iff.mp y.property).symm
  have hLp (y : S) : p ∘ L y = γ := hp.liftPath_lifts ..
  have hL0 (y : S) : L y 0 = y := hp.liftPath_zero ..
  have hpL (y : S) (t : I) : p (L y t) = p (Γ t) := congrFun (hLp y) t
  let τ (y : S) : S := ⟨L y 1, (hpL y 1).trans hΓ⟩
  let : Finite S := hfin.to_subtype
  let : LinearOrder S := LinearOrder.lift' (fun y : S ↦ h y) (hsep 0).injective
  have hmono : StrictMono τ := by
    intro x y hxy
    -- The order on S is pulled back along h by LinearOrder.lift', so its comparisons unfold.
    change h x < h y at hxy
    -- Unfold the same pulled-back order and τ, whose underlying endpoint is L · 1.
    change h (L x 1) < h (L y 1)
    by_contra! hle
    obtain ⟨t, ht⟩ := intermediate_value_univ₂ (a := 0) (b := 1)
      (hh.comp (L x).continuous) (hh.comp (L y).continuous)
      (by simpa only [Function.comp_apply, hL0] using hxy.le) hle
    have heq := hsep t (hpL x t) (hpL y t) ht
    have hl := hp.eq_of_comp_eq (L x).continuous (L y).continuous
      ((hLp x).trans (hLp y).symm) t heq
    exact hxy.ne (by rw [← hL0 x, ← hL0 y, hl])
  let y₀ : S := ⟨Γ 0, rfl⟩
  have hΓL : Γ = L y₀ := (hp.eq_liftPath_iff' _).mpr ⟨rfl, rfl⟩
  exact (congrArg (fun f : C(I, E) ↦ f 1) hΓL).trans
    (congrArg Subtype.val (hmono.apply_eq (x := y₀)))

/-- **Lifts of null-homotopic loops are closed.** Let `p` be a covering map and `Γ : ℝ → E` a
continuous lift through `p` of a loop `g : ℝ / Tℤ → B`, read on `ℝ`. If `g` is null-homotopic, then
`Γ` is `T`-periodic. -/
theorem periodic_of_nullhomotopic {E B : Type*} [TopologicalSpace E] [TopologicalSpace B]
    {p : E → B} (hp : IsCoveringMap p) {T : ℝ} {g : C(AddCircle T, B)} (hg : g.Nullhomotopic)
    {Γ : ℝ → E} (hΓ : Continuous Γ) (hlift : ∀ t : ℝ, p (Γ t) = g t) :
    Function.Periodic Γ T := by
  obtain ⟨c, ⟨H⟩⟩ := hg
  -- The null-homotopy, read on `ℝ` through the quotient map `ℝ → ℝ / Tℤ`.
  let K : C(I × ℝ, B) := H.toContinuousMap.comp
    ((ContinuousMap.id I).prodMap ⟨((↑) : ℝ → AddCircle T), continuous_quotient_mk'⟩)
  have hK (s : I) (t : ℝ) : K (s, t) = H (s, (t : AddCircle T)) := (rfl)
  let L := hp.liftHomotopy K ⟨Γ, hΓ⟩ fun t ↦ by simp [hK, hlift]
  have hL (s : I) (t : ℝ) : p (L (s, t)) = H (s, (t : AddCircle T)) := by
    rw [← hK]
    exact congrFun (hp.liftHomotopy_lifts K ⟨Γ, hΓ⟩ _) (s, t)
  -- At the end of the null-homotopy the lift lifts a constant map, so it is constant.
  have hend (t : ℝ) : L (1, t) = L (1, 0) :=
    hp.const_of_comp (g := fun t ↦ L (1, t)) (by fun_prop) (fun a a' ↦ by simp [hL]) t 0
  intro t
  -- The lifted paths through `t + T` and `t` lift the same path and agree at their ends.
  have h := hp.eq_of_comp_eq (g₁ := fun s : I ↦ L (s, t + T)) (g₂ := fun s ↦ L (s, t))
    (by fun_prop) (by fun_prop) (funext fun s ↦ by simp [hL]) 1
    ((hend _).trans (hend t).symm)
  have h0 := congrFun h 0
  simpa only [L, hp.liftHomotopy_zero, ContinuousMap.coe_mk] using h0

end IsCoveringMap
