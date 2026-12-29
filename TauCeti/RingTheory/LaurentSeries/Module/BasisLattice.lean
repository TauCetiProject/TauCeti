/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Lattice.LengthIndex
public import TauCeti.RingTheory.LaurentSeries.Basic
public import TauCeti.RingTheory.LaurentSeries.Lattice
import TauCeti.Algebra.Module.Submodule.Pointwise
import TauCeti.RingTheory.RegularLocalRing.PowerSeries

/-!
# Lattices in vector spaces over the field of Laurent series

Let `V` be a finite-dimensional vector space over `k⸨X⸩`. Its `k⟦X⟧`-lattices
(`Submodule.IsFullLattice k⸨X⸩`) are `k`-subspaces, of infinite dimension unless `V = 0`, but any
two of them are commensurable over `k`, and `idx(L, Xⁿ L) = n · dim V` for the relative dimension
over `k`.

A basis `b` of `V` and integers `aᵢ` give the lattice `⨁ᵢ Xᵃⁱ k⟦X⟧ bᵢ`, described by a bound on
the order of each coordinate.

## Main definitions

* `Module.Basis.laurentLattice b a`: the lattice `⨁ᵢ Xᵃⁱ k⟦X⟧ bᵢ`.

## Main statements

* `Module.Basis.mem_laurentLattice`: `v` lies in it when its `i`-th coordinate has order at least
  `aᵢ`.
* `Submodule.IsFullLattice.exists_laurentLattice_zero_eq`: every lattice is `⨁ᵢ k⟦X⟧ bᵢ` for some
  basis `b`.
* `Submodule.IsFullLattice.commensurable_restrictScalars`: two lattices are commensurable over `k`.
* `Submodule.lengthIndex_unitX_zpow_smul`: `idx(L, Xⁿ L) = n · dim V` over `k`.
-/

public section

open Module TauCeti.LaurentSeries
open scoped LaurentSeries PowerSeries Pointwise

variable {k V ι : Type*} [Field k] [AddCommGroup V] [Module k⸨X⸩ V] [Module k⟦X⟧ V]
  [IsScalarTower k⟦X⟧ k⸨X⸩ V]

namespace Module.Basis

/-- The `k⟦X⟧`-submodule `⨁ᵢ Xᵃⁱ k⟦X⟧ bᵢ` attached to a basis `b` of a vector space over `k⸨X⸩` and
a family of integers `a`. It is a lattice when the basis is finite. -/
noncomputable def laurentLattice (b : Basis ι k⸨X⸩ V) (a : ι → ℤ) : Submodule k⟦X⟧ V :=
  Submodule.span k⟦X⟧ (Set.range (b.unitsSMul fun i ↦ unitX ^ a i))

/-- A vector lies in `⨁ᵢ Xᵃⁱ k⟦X⟧ bᵢ` exactly when its `i`-th coordinate has order at least `aᵢ`,
for every `i`. -/
@[simp]
theorem mem_laurentLattice {b : Basis ι k⸨X⸩ V} {a : ι → ℤ} {v : V} :
    v ∈ b.laurentLattice a ↔ ∀ i, b.repr v i ∈ lattice k k (a i) := by
  rw [laurentLattice, mem_span_iff_repr_mem]
  refine forall_congr' fun i ↦ ?_
  rw [mem_lattice_iff_exists, repr_unitsSMul]
  simp only [Set.mem_range, LaurentSeries.coe_algebraMap]
  refine exists_congr fun p ↦ ?_
  rw [eq_comm, inv_smul_eq_iff, Units.smul_def, val_unitX_zpow, smul_eq_mul, eq_comm]

/-- For a finite basis `b`, the submodule `⨁ᵢ Xᵃⁱ k⟦X⟧ bᵢ` is a lattice. -/
instance isFullLattice_laurentLattice [Finite ι] (b : Basis ι k⸨X⸩ V) (a : ι → ℤ) :
    (b.laurentLattice a).IsFullLattice k⸨X⸩ :=
  inferInstanceAs ((Submodule.span k⟦X⟧ _).IsFullLattice k⸨X⸩)

/-- Multiplication by `Xⁿ` shifts the bounds of the lattice `⨁ᵢ Xᵃⁱ k⟦X⟧ bᵢ` by `n`. -/
theorem unitX_zpow_smul_laurentLattice (b : Basis ι k⸨X⸩ V) (a : ι → ℤ) (n : ℤ) :
    (unitX ^ n : k⸨X⸩ˣ) • b.laurentLattice a = b.laurentLattice fun i ↦ n + a i := by
  ext v
  have hv : v ∈ (unitX ^ n : k⸨X⸩ˣ) • b.laurentLattice a ↔
      ((unitX ^ n : k⸨X⸩ˣ)⁻¹ : k⸨X⸩ˣ) • v ∈ b.laurentLattice a :=
    Submodule.mem_pointwise_smul_iff_inv_smul_mem
  rw [hv, mem_laurentLattice, mem_laurentLattice]
  refine forall_congr' fun i ↦ ?_
  rw [← zpow_neg, Units.smul_def, val_unitX_zpow, map_smul, smul_apply, smul_eq_mul,
    mem_lattice_iff, mem_lattice_iff]
  simp only [HahnSeries.coeff_single_mul, one_mul, sub_neg_eq_add]
  exact ⟨fun h m hm ↦ by simpa using h (m - n) (by lia), fun h m hm ↦ h (m + n) (by lia)⟩

end Module.Basis

namespace Submodule

/-- Every lattice is `⨁ᵢ k⟦X⟧ bᵢ` for some basis `b`. -/
theorem IsFullLattice.exists_laurentLattice_zero_eq (L : Submodule k⟦X⟧ V)
    [L.IsFullLattice k⸨X⸩] :
    ∃ b : Basis (Fin (finrank k⸨X⸩ V)) k⸨X⸩ V, b.laurentLattice 0 = L := by
  have := IsLattice.free k⸨X⸩ L
  have := IsLattice.finite k⸨X⸩ L
  let b := finBasisOfFinrankEq k⟦X⟧ L (IsFullLattice.finrank_eq k⸨X⸩ L)
  refine ⟨b.extendOfIsFullLattice k⸨X⸩,
    .trans ?_ (Basis.span_range_extendOfIsFullLattice (K := k⸨X⸩) b)⟩
  rw [Basis.laurentLattice]
  congr 2
  ext i
  simp [Basis.unitsSMul_apply]

variable [Module k V] [IsScalarTower k k⟦X⟧ V]

/-- Two `k⟦X⟧`-lattices of a vector space over `k⸨X⸩` are commensurable as `k`-subspaces. -/
theorem IsFullLattice.commensurable_restrictScalars (L M : Submodule k⟦X⟧ V)
    [L.IsFullLattice k⸨X⸩] [M.IsFullLattice k⸨X⸩] :
    (L.restrictScalars k).Commensurable (M.restrictScalars k) :=
  (IsFullLattice.commensurable k⸨X⸩ L M).restrictScalars k

/-- The relative dimension over `k` of a lattice and its multiple by `Xⁿ` is `n · dim V`. -/
theorem lengthIndex_unitX_zpow_smul (L : Submodule k⟦X⟧ V) [L.IsFullLattice k⸨X⸩] (n : ℤ) :
    lengthIndex (L.restrictScalars k) (((unitX ^ n : k⸨X⸩ˣ) • L).restrictScalars k) =
      n * finrank k⸨X⸩ V := by
  rw [lengthIndex_restrictScalars, lengthIndex_smul_right_self,
    TauCeti.PowerSeries.finrank_residueField, ordFrac_eq_exp_order (Units.ne_zero _),
    val_unitX_zpow, HahnSeries.order_single one_ne_zero, WithZero.log_exp]
  simp

end Submodule
