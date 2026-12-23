/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Derivation.CyclicVector
public import TauCeti.RingTheory.LaurentSeries.Differential.Basic
public import TauCeti.RingTheory.LaurentSeries.Module.BasisLattice
import TauCeti.RingTheory.LaurentSeries.HahnModuleDerivative

/-!
# Continuity of connections on the punctured formal disc

Let `∇` be a connection on a finite-dimensional vector space `V` over `k⸨X⸩`, that is, a `k`-linear
operator with `∇ (f • v) = f′ • v + f • ∇ v`. For every `k⟦X⟧`-lattice `L` of `V` there is a
lattice `P` with `∇ P ⊆ L`. This is the continuity of `∇` at zero for the topology in which the
lattices form a basis of neighbourhoods of zero. The field `k` may have any characteristic.

## Main statements

The connection `∇` is written `D` in the statements.

* `TauCeti.IsDifferentialModuleMap.exists_laurentLattice_le_comap`: for the lattice
  `⨁ᵢ Xᵃⁱ k⟦X⟧ eᵢ` attached to a basis `e`, one can take `P = ⨁ᵢ Xᵖ k⟦X⟧ eᵢ` for some `p`.
* `TauCeti.IsDifferentialModuleMap.exists_isFullLattice_le_comap`: the statement for an arbitrary
  lattice.
-/

public section

open HahnSeries LaurentSeries Module Submodule
open scoped Differential PowerSeries

namespace TauCeti.IsDifferentialModuleMap

open LaurentSeries

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k⸨X⸩ V] [Module k⟦X⟧ V]
  [IsScalarTower k⟦X⟧ k⸨X⸩ V] [Module k V] [IsScalarTower k k⟦X⟧ V] {D : V →ₗ[k] V}

/-- A connection maps the lattice `⨁ᵢ Xᵖ k⟦X⟧ eᵢ`, for some `p`, into the lattice
`⨁ᵢ Xᵃⁱ k⟦X⟧ eᵢ`. -/
theorem exists_laurentLattice_le_comap {ι : Type*} [Finite ι]
    (hD : IsDifferentialModuleMap k⸨X⸩ D.toAddMonoidHom) (e : Basis ι k⸨X⸩ V) (a : ι → ℤ) :
    ∃ p : ℤ, (e.laurentLattice fun _ ↦ p).restrictScalars k ≤
      ((e.laurentLattice a).restrictScalars k).comap D := by
  have hleib (f : k⸨X⸩) (v : V) : D (f • v) = f′ • v + f • D v := by
    simpa only [LinearMap.toAddMonoidHom_coe] using hD.leibniz f v
  have := Fintype.ofFinite ι
  obtain ⟨q, hq⟩ := exists_forall_mem_lattice k fun ij : ι × ι ↦ e.repr (D (e ij.1)) ij.2
  obtain ⟨A, hA⟩ := (Set.finite_range a).bddAbove
  have hA (i) : a i ≤ A := hA (Set.mem_range_self i)
  refine ⟨max (A + 1) (A - q), fun x hx ↦ ?_⟩
  rw [restrictScalars_mem, Module.Basis.mem_laurentLattice] at hx
  rw [mem_comap, restrictScalars_mem, Module.Basis.mem_laurentLattice]
  intro j
  rw [← e.sum_repr x, map_sum, map_sum, sum_apply]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  rw [hleib, map_add, add_apply, map_smul, map_smul, smul_apply, smul_apply, smul_eq_mul,
    smul_eq_mul]
  refine Submodule.add_mem _ ?_ ?_
  · classical
    rw [e.repr_self, Finsupp.single_apply, mul_ite, mul_one, mul_zero]
    split_ifs
    · rw [deriv_eq_derivative]
      exact lattice_antitone (by have := hA j; have := le_max_left (A + 1) (A - q); push_cast; lia)
        (iterate_derivative_mem_lattice (hx i) 1)
    · exact Submodule.zero_mem _
  · exact lattice_antitone (by have := hA j; have := le_max_right (A + 1) (A - q); lia)
      (mul_mem_lattice (hx i) (hq (i, j)))

/-- **A connection is continuous**: it maps some lattice into any given lattice. -/
theorem exists_isFullLattice_le_comap (hD : IsDifferentialModuleMap k⸨X⸩ D.toAddMonoidHom)
    (L : Submodule k⟦X⟧ V) [L.IsFullLattice k⸨X⸩] :
    ∃ P : Submodule k⟦X⟧ V, P.IsFullLattice k⸨X⸩ ∧
      P.restrictScalars k ≤ (L.restrictScalars k).comap D := by
  obtain ⟨b, rfl⟩ := IsFullLattice.exists_laurentLattice_zero_eq L
  obtain ⟨p, hp⟩ := hD.exists_laurentLattice_le_comap b 0
  exact ⟨_, inferInstance, hp⟩

end TauCeti.IsDifferentialModuleMap
