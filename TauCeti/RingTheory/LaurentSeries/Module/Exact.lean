/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.Module.CoefficientWindow
public import TauCeti.Algebra.Exact.Pi
import TauCeti.RingTheory.HahnSeries.Map

/-!
# Exactness on Laurent windows and power series lattices

Coefficientwise maps on Laurent series preserve exact pairs (`exact_hahnModuleMap`).
A nonempty window detects exactness of the coefficient sequence. All three constructions
preserve injections, surjections and exact pairs. A series lifts if and only if all
its coefficients lift. Coefficientwise surjections induce open maps
(`isOpenMap_hahnModuleMap`).
-/

public section

open LinearMap

open HahnModule

open TauCeti.HahnModule

namespace LinearMap

variable {R U V W : Type*} [Ring R] [AddCommGroup U] [Module R U]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  {f : U →ₗ[R] V} {g : V →ₗ[R] W}

/-- Allowing arbitrary pole orders preserves injections. -/
theorem hahnModuleMap_injective (hf : Function.Injective f) :
    Function.Injective f.hahnModuleMap := by
  intro x y he
  apply (of R).symm.injective
  ext k
  apply hf
  rw [← coeff_hahnModuleMap, ← coeff_hahnModuleMap, he]

/-- Allowing arbitrary pole orders preserves surjections. -/
theorem hahnModuleMap_surjective (hf : Function.Surjective f) :
    Function.Surjective f.hahnModuleMap := by
  intro y
  obtain ⟨x, hx⟩ := (HahnSeries.exists_map_eq_iff (f := f) (x := (of R).symm y)).mpr
    fun _ ↦ hf _
  exact ⟨of R x, by simp [hahnModuleMap_apply, hx]⟩

/-- Restricting the exponents to a window preserves injections. -/
theorem latticeQuotientMap_injective (hf : Function.Injective f) (a b : ℤ) :
    Function.Injective (latticeQuotientMap f a b) := by
  intro x y he
  apply (latticeQuotientEquiv R U a b).injective
  funext k
  apply hf
  rw [← latticeQuotientEquiv_map, ← latticeQuotientEquiv_map, he]

/-- Restricting the exponents to a window preserves surjections. -/
theorem latticeQuotientMap_surjective (hf : Function.Surjective f) (a b : ℤ) :
    Function.Surjective (latticeQuotientMap f a b) := by
  intro y
  obtain ⟨g, hg⟩ := hf.hasRightInverse
  refine ⟨(latticeQuotientEquiv R U a b).symm (g ∘ latticeQuotientEquiv R V a b y),
    (latticeQuotientEquiv R V a b).injective ?_⟩
  funext k
  rw [latticeQuotientEquiv_map, LinearEquiv.apply_symm_apply, Function.comp_apply, hg _]

/-- The maps on the window `[a,b)` form an exact pair if and only if `a < b` implies
exactness of the original pair. An empty window is always exact. -/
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
theorem mem_range_powerSeriesLatticeMap_iff (a : ℤ) (y : powerSeriesLattice R V a) :
    y ∈ Set.range (powerSeriesLatticeMap f a) ↔
      ∀ k : ℤ, ((of R).symm y.val).coeff k ∈ Set.range f := by
  constructor
  · rintro ⟨x, rfl⟩ k
    rw [powerSeriesLatticeMap_apply, LinearMap.coeff_hahnModuleMap]
    exact Set.mem_range_self _
  · intro h
    obtain ⟨x, he, hx⟩ := HahnSeries.exists_map_eq_and_support_eq h
    have hm : of R x ∈ lattice R U a := by
      refine (mem_lattice_iff R U).mpr fun k hk ↦ ?_
      rw [Equiv.symm_apply_apply]
      by_contra hn
      exact hx.subset hn
        ((mem_lattice_iff R V).mp ((mem_powerSeriesLattice R V).mp y.property) k hk)
    refine ⟨⟨of R x, (mem_powerSeriesLattice R U).mpr hm⟩, Subtype.ext ?_⟩
    rw [powerSeriesLatticeMap_apply, hahnModuleMap_apply]
    simpa using congrArg (of R) he

/-- Passing to a fixed lattice preserves surjections. -/
theorem powerSeriesLatticeMap_surjective (hf : Function.Surjective f) (a : ℤ) :
    Function.Surjective (powerSeriesLatticeMap f a) :=
  fun y ↦ (mem_range_powerSeriesLatticeMap_iff a y).mpr fun _ ↦ hf _

/-- A coefficientwise surjection induces an open map for the lattice topologies. -/
theorem isOpenMap_hahnModuleMap (f : U →ₗ[R] V) (hf : Function.Surjective f) :
    IsOpenMap f.hahnModuleMap := by
  refine IsTopologicalAddGroup.isOpenMap_iff_nhds_zero.mpr
    ((hasBasis_nhds_zero_lattice R U).map _ |>.ge_iff.mpr fun a _ ↦ ?_)
  refine Filter.mem_of_superset (lattice_mem_nhds_zero R _ a) fun y hy ↦ ?_
  obtain ⟨x, hx⟩ := powerSeriesLatticeMap_surjective hf a
    ⟨y, (mem_powerSeriesLattice ..).mpr hy⟩
  exact ⟨x, ((mem_powerSeriesLattice ..).mp x.property), by simpa using congrArg Subtype.val hx⟩

/-- Passing to a fixed lattice preserves injections. -/
theorem powerSeriesLatticeMap_injective (hf : Function.Injective f) (a : ℤ) :
    Function.Injective (powerSeriesLatticeMap f a) := by
  intro x y he
  refine Subtype.ext (hahnModuleMap_injective hf ?_)
  rw [← powerSeriesLatticeMap_apply, ← powerSeriesLatticeMap_apply, he]

/-- A coefficientwise exact sequence remains exact on each power series lattice. -/
theorem exact_powerSeriesLatticeMap (h : Function.Exact f g) (a : ℤ) :
    Function.Exact (powerSeriesLatticeMap f a) (powerSeriesLatticeMap g a) := by
  intro y
  rw [mem_range_powerSeriesLatticeMap_iff]
  simp only [← h _, Subtype.ext_iff, powerSeriesLatticeMap_apply, Submodule.coe_zero]
  rw [← (of R).symm.injective.eq_iff, HahnSeries.ext_iff, funext_iff]
  simp [coeff_hahnModuleMap]

/-- Allowing arbitrary pole orders also preserves exact pairs. -/
theorem exact_hahnModuleMap (h : Function.Exact f g) :
    Function.Exact f.hahnModuleMap g.hahnModuleMap := by
  intro y
  have he := HahnSeries.exact_map h ((of R).symm y)
  rw [hahnModuleMap_apply, ← (of R).symm.injective.eq_iff, Equiv.symm_apply_apply,
    HahnModule.of_symm_zero, he]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨of R x, by simp [hahnModuleMap_apply, hx]⟩,
    fun ⟨x, hx⟩ ↦ ⟨(of R).symm x, by rw [← hx, hahnModuleMap_apply, Equiv.symm_apply_apply]⟩⟩

end LinearMap
