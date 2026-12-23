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
import Mathlib.RingTheory.OrderOfVanishing.Noetherian

/-!
# Lattices in vector spaces over the field of Laurent series

Let `V` be a finite-dimensional vector space over `k⸨X⸩`. Its `k⟦X⟧`-lattices
(`Submodule.IsFullLattice k⸨X⸩`) are infinite-dimensional `k`-subspaces, but any two of them are
commensurable over `k`, and `idx(L, Xⁿ L) = n · dim V` for the relative dimension over `k`.

A basis `b` of `V` and integers `aᵢ` give the lattice `⨁ᵢ Xᵃⁱ k⟦X⟧ bᵢ`, described by a bound on
the order of each coordinate.

## Main definitions

* `Module.Basis.laurentLattice b a`: the lattice `⨁ᵢ Xᵃⁱ k⟦X⟧ bᵢ`.

## Main statements

* `Module.Basis.mem_laurentLattice`: `v` lies in it when its `i`-th coordinate has order at least
  `aᵢ`.
* `TauCeti.LaurentSeries.commensurable_restrictScalars`: two lattices are commensurable over `k`.
* `TauCeti.LaurentSeries.lengthIndex_unitX_zpow_smul`: `idx(L, Xⁿ L) = n · dim V` over `k`.
-/

public section

open Module TauCeti.LaurentSeries
open scoped LaurentSeries PowerSeries Pointwise

variable {k V ι : Type*} [Field k] [AddCommGroup V] [Module k⸨X⸩ V] [Module k⟦X⟧ V]
  [IsScalarTower k⟦X⟧ k⸨X⸩ V]

namespace Module.Basis

/-- The lattice `⨁ᵢ Xᵃⁱ k⟦X⟧ bᵢ` attached to a basis `b` of a vector space over `k⸨X⸩` and a family
of integers `a`. -/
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

namespace TauCeti.LaurentSeries

open IsLocalRing Submodule

/-- The residue field of `k⟦X⟧` is `k`. -/
private theorem bijective_algebraMap_residueField :
    Function.Bijective (algebraMap (ResidueField k) (ResidueField k⟦X⟧)) := by
  refine ⟨RingHom.injective _, fun y ↦ ?_⟩
  obtain ⟨p, rfl⟩ := residue_surjective y
  refine ⟨residue k (PowerSeries.constantCoeff p), ?_⟩
  rw [ResidueField.algebraMap_residue, PowerSeries.algebraMap_eq, ← sub_eq_zero, ← map_sub,
    residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff, PowerSeries.isUnit_iff_constantCoeff]
  simp

variable [Module k V] [IsScalarTower k k⟦X⟧ V]

/-- Two `k⟦X⟧`-lattices of a vector space over `k⸨X⸩` are commensurable as `k`-subspaces. -/
theorem commensurable_restrictScalars (L M : Submodule k⟦X⟧ V) [L.IsFullLattice k⸨X⸩]
    [M.IsFullLattice k⸨X⸩] :
    (L.restrictScalars k).Commensurable (M.restrictScalars k) := by
  have : Module.Finite (ResidueField k) (ResidueField k⟦X⟧) :=
    .of_surjective (Algebra.linearMap _ _) bijective_algebraMap_residueField.2
  exact (IsFullLattice.commensurable k⸨X⸩ L M).restrictScalars k

/-- The relative dimension over `k` of a lattice and its multiple by `Xⁿ` is `n · dim V`. -/
theorem lengthIndex_unitX_zpow_smul (L : Submodule k⟦X⟧ V) [L.IsFullLattice k⸨X⸩] (n : ℤ) :
    lengthIndex (L.restrictScalars k) (((unitX ^ n : k⸨X⸩ˣ) • L).restrictScalars k) =
      n * finrank k⸨X⸩ V := by
  have h₁ : finrank (ResidueField k) (ResidueField k⟦X⟧) = 1 := by
    rw [← finrank_self (ResidueField k)]
    exact (AlgEquiv.ofBijective (Algebra.ofId _ (ResidueField k⟦X⟧))
      bijective_algebraMap_residueField).toLinearEquiv.finrank_eq.symm
  have h₂ : WithZero.log (Ring.ordFrac k⟦X⟧ ((unitX : k⸨X⸩ˣ) : k⸨X⸩)) = 1 := by
    rw [val_unitX, ← PowerSeries.coe_X, ← LaurentSeries.coe_algebraMap,
      Ring.ordFrac_irreducible PowerSeries.irreducible_X, WithZero.log_exp]
  rw [lengthIndex_restrictScalars, lengthIndex_smul_right_self, h₁, Units.val_zpow_eq_zpow_val,
    map_zpow₀, WithZero.log_zpow, h₂]
  simp

end TauCeti.LaurentSeries
