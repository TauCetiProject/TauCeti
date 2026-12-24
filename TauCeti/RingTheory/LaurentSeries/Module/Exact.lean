/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.Module.CoefficientWindow
public import TauCeti.Algebra.Exact.Pi

/-!
# Exactness on Laurent windows and completed lattices

A lift of each coefficient can be chosen to vanish below the original lower bound.
This proves exactness on completed lattices without interchanging an inverse limit
and a tensor product. The lift also gives exactness after allowing arbitrary poles.
-/

public section

open HahnModule

namespace TauCeti.HahnModule

variable {R U V W : Type*} [Ring R] [AddCommGroup U] [Module R U]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  {f : U →ₗ[R] V} {g : V →ₗ[R] W}

/-- A nonempty window detects exactness. An empty one is always exact. -/
theorem exact_latticeQuotientMap_iff (a b : ℤ) :
    Function.Exact (latticeQuotientMap f a b) (latticeQuotientMap g a b) ↔
      (a < b → Function.Exact f g) := by
  rw [← Function.Exact.iff_of_ladder_linearEquiv (piMap_comp_latticeQuotientEquiv f a b)
      (piMap_comp_latticeQuotientEquiv g a b),
    LinearMap.exact_piMap_iff]
  refine ⟨fun h hab ↦ h ⟨a, Finset.mem_Ico.mpr ⟨le_rfl, hab⟩⟩, fun h i ↦ ?_⟩
  obtain ⟨hi, hj⟩ := Finset.mem_Ico.mp i.property
  exact h (hi.trans_lt hj)

/-- A series in the target lattice lifts exactly when each of its coefficients lifts. -/
theorem mem_range_latticeMap_iff (a : ℤ) (y : powerSeriesLattice R V a) :
    y ∈ Set.range (latticeMap f a) ↔
      ∀ k : ℤ, ((of R).symm y.val).coeff k ∈ Set.range f := by
  constructor
  · rintro ⟨x, rfl⟩ k
    rw [latticeMap_apply, LinearMap.coeff_hahnModuleMap]
    exact Set.mem_range_self _
  · intro h
    choose v hv using h
    let c (k : ℤ) := if k < a then 0 else v k
    have hc : BddBelow (Function.support c) :=
      ⟨a, fun k hk ↦ le_of_not_gt fun hka ↦ hk (ite_eq_left hka)⟩
    let x : HahnModule ℤ R U := of R (HahnSeries.ofSuppBddBelow c hc)
    have hx : x ∈ lattice R U a := (mem_lattice_iff R U).mpr fun k hk ↦ by
      simp [x, c, hk]
    refine ⟨⟨x, (mem_powerSeriesLattice R U).mpr hx⟩, Subtype.ext ?_⟩
    rw [latticeMap_apply]
    apply (of R).symm.injective
    ext k
    rw [LinearMap.coeff_hahnModuleMap]
    by_cases hk : k < a
    · rw [(mem_lattice_iff R V).mp ((mem_powerSeriesLattice R V).mp y.property) k hk]
      simp [x, c, hk]
    · simp [x, c, hk, hv]

/-- Passing to a fixed lattice preserves surjections. -/
theorem latticeMap_surjective (hf : Function.Surjective f) (a : ℤ) :
    Function.Surjective (latticeMap f a) :=
  fun y ↦ (mem_range_latticeMap_iff a y).mpr fun _ ↦ hf _

/-- Passing to a fixed lattice preserves injections. -/
theorem latticeMap_injective (hf : Function.Injective f) (a : ℤ) :
    Function.Injective (latticeMap f a) := by
  intro x y he
  apply Subtype.ext
  apply (of R).symm.injective
  ext k
  apply hf
  simpa only [latticeMap_apply, LinearMap.coeff_hahnModuleMap] using
    congrArg (fun z : powerSeriesLattice R V a ↦ ((of R).symm z.val).coeff k) he

/-- A coefficientwise exact sequence remains exact on each completed lattice. -/
theorem exact_latticeMap (h : Function.Exact f g) (a : ℤ) :
    Function.Exact (latticeMap f a) (latticeMap g a) := by
  intro y
  rw [mem_range_latticeMap_iff]
  simp only [← h _, Subtype.ext_iff, latticeMap_apply, Submodule.coe_zero]
  constructor
  · intro he k
    rw [← LinearMap.coeff_hahnModuleMap, he]
    simp
  · intro he
    apply (of R).symm.injective
    ext k
    simp [LinearMap.coeff_hahnModuleMap, he]

/-- Allowing arbitrary pole orders also preserves exact pairs. -/
theorem _root_.LinearMap.exact_hahnModuleMap (h : Function.Exact f g) :
    Function.Exact f.hahnModuleMap g.hahnModuleMap := by
  intro y
  let a := ((of R).symm y).order
  let z : powerSeriesLattice R V a :=
    ⟨y, (mem_powerSeriesLattice R V).mpr (mem_lattice_order R V y)⟩
  constructor
  · intro hy
    have hz : latticeMap g a z = 0 := Subtype.ext (by rw [latticeMap_apply]; exact hy)
    obtain ⟨x, hx⟩ := (exact_latticeMap h a z).mp hz
    exact ⟨x.val, (latticeMap_apply f a x).symm.trans (congrArg Subtype.val hx)⟩
  · rintro ⟨x, rfl⟩
    apply (of R).symm.injective
    ext k
    simp only [LinearMap.coeff_hahnModuleMap]
    rw [(h _).mpr (Set.mem_range_self _)]
    simp

end TauCeti.HahnModule
