/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
-- `IsLocalRing.ResidueField` and `Module.IsUnimodular` occur in the statements below.
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.LinearAlgebra.Unimodular
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.GroupTheory.Index
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
-- Non-public: the finite counts are the unit and unimodular-vector counts
-- `TauCeti.IsLocalRing.card_residueField_mul_card_units` and
-- `TauCeti.IsLocalRing.card_residueField_pow_mul_card_isUnimodular` of the local ring `R ⧸ P ^ e`,
-- whose residue field is identified with `R ⧸ P` through
-- `TauCeti.residueFieldAlgEquivOfSurjective`.
import TauCeti.RingTheory.LocalRing.Card
import TauCeti.RingTheory.LocalRing.ResidueField.Quotient

/-!
# Units and unimodular vectors of the quotient by a power of a maximal ideal

For a maximal ideal `P` of a commutative ring and `e ≠ 0`, the quotient `R ⧸ P ^ e` is a local
ring (`Ideal.isLocalRing_quotient_pow`) whose nonunits are the residues of `P` and whose residue
field is `R ⧸ P` (`Ideal.card_residueField_quotient_pow`). This file counts its units:
`#(R ⧸ P ^ e)ˣ · #(R ⧸ P) = #(R ⧸ P ^ e) · (#(R ⧸ P) - 1)`, where `#` is `Nat.card`. This is the
local step of Euler's totient for ideals. When `R ⧸ P ^ e` is finite it is the unit count
`TauCeti.IsLocalRing.card_residueField_mul_card_units` of a finite local ring with residue field
`R ⧸ P`; when it is infinite both sides vanish. In the same way the unimodular vectors
`v : ι → R ⧸ P ^ e` with `n` coordinates satisfy
`#{v unimodular} · #(R ⧸ P)ⁿ = #(R ⧸ P ^ e)ⁿ · (#(R ⧸ P)ⁿ - 1)`; for `n = 2` these are the bottom
rows of `GL₂(R ⧸ P ^ e)`, which count the cosets of the congruence level `K₁(P ^ e)`.

## Main results

* `Ideal.isLocalRing_quotient_pow`, `Ideal.card_residueField_quotient_pow`: `R ⧸ P ^ e` is a local
  ring with residue field of size `#(R ⧸ P)`.
* `Ideal.card_units_quotient_pow_mul_card_quotient`: `#(R ⧸ P ^ e)ˣ · #(R ⧸ P) =
  #(R ⧸ P ^ e) · (#(R ⧸ P) - 1)` for a maximal ideal `P` and `e ≠ 0`, with no finiteness
  hypothesis.
* `Ideal.card_isUnimodular_quotient_pow_mul_card_quotient_pow`: the count of unimodular vectors
  over `R ⧸ P ^ e`, again with no finiteness hypothesis.
-/

public section

namespace Ideal

variable {R : Type*} [CommRing R]

/-- For a maximal ideal `P` and `e ≠ 0`, the quotient `R ⧸ P ^ e` is a local ring: its nonunits
are the residues of the elements of `P`, which are closed under addition. -/
theorem isLocalRing_quotient_pow (P : Ideal R) [P.IsMaximal] {e : ℕ} (he : e ≠ 0) :
    IsLocalRing (R ⧸ P ^ e) := by
  have : Nontrivial (R ⧸ P ^ e) := Ideal.Quotient.nontrivial_iff.mpr
    (ne_top_of_le_ne_top (IsMaximal.ne_top inferInstance) (pow_le_self (I := P) he))
  refine .of_nonunits_add fun a b ha hb ↦ ?_
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  simp only [mem_nonunits_iff, ← map_add, Ideal.Quotient.isUnit_mk_pow_iff_notMem P he,
    not_not] at ha hb ⊢
  exact add_mem ha hb

/-- For a maximal ideal `P`, the residue field of the local ring `R ⧸ P ^ e` is `R ⧸ P`, so it
has `#(R ⧸ P)` elements. Here `e ≠ 0`, as `R ⧸ P ^ 0` is the zero ring. -/
theorem card_residueField_quotient_pow (P : Ideal R) [P.IsMaximal] {e : ℕ}
    [IsLocalRing (R ⧸ P ^ e)] :
    Nat.card (IsLocalRing.ResidueField (R ⧸ P ^ e)) = Nat.card (R ⧸ P) := by
  have he : e ≠ 0 := by
    rintro rfl
    exact (Ideal.Quotient.nontrivial_iff (I := P ^ 0)).mp inferInstance (by simp)
  let := Quotient.field P
  exact Nat.card_congr (TauCeti.residueFieldAlgEquivOfSurjective
    (ψ := (Ideal.Quotient.factor (pow_le_self he)).toIntAlgHom)
    (Quotient.factor_surjective (pow_le_self he))).toEquiv

/-- **Units of the quotient by a prime power.** For a maximal ideal `P` of a commutative ring and
`e ≠ 0`, `#(R ⧸ P ^ e)ˣ · #(R ⧸ P) = #(R ⧸ P ^ e) · (#(R ⧸ P) - 1)`, where `#` is `Nat.card`,
which is `0` on infinite types. The units of the local ring `R ⧸ P ^ e` are the residues outside
`P`, so when `R ⧸ P ^ e` is finite they make up `1 - 1 / #(R ⧸ P)` of the quotient. When
`R ⧸ P ^ e` is infinite both sides are `0`. -/
theorem card_units_quotient_pow_mul_card_quotient (P : Ideal R) [P.IsMaximal] {e : ℕ}
    (he : e ≠ 0) :
    Nat.card (R ⧸ P ^ e)ˣ * Nat.card (R ⧸ P) =
      Nat.card (R ⧸ P ^ e) * (Nat.card (R ⧸ P) - 1) := by
  classical
  let f : R ⧸ P ^ e →+* R ⧸ P := Ideal.Quotient.factor (Ideal.pow_le_self he)
  have hunit (x : R ⧸ P ^ e) : IsUnit x ↔ ¬ f x = 0 := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.Quotient.isUnit_mk_pow_iff_notMem P he]
    simp [f, Ideal.Quotient.eq_zero_iff_mem]
  have hA : Nat.card (R ⧸ P ^ e) = Nat.card (R ⧸ P) * Nat.card f.toAddMonoidHom.ker := by
    rw [mul_comm]
    exact (AddSubgroup.card_ker_mul_card_of_surjective (f := f.toAddMonoidHom)
      (Ideal.Quotient.factor_surjective (pow_le_self he))).symm
  obtain hfin | hinf := finite_or_infinite (R ⧸ P ^ e)
  · -- `R ⧸ P ^ e` is a finite local ring with residue field `R ⧸ P`, and its units are counted
    -- by the general local-ring count.
    have := isLocalRing_quotient_pow P he
    rw [mul_comm, ← card_residueField_quotient_pow P (e := e)]
    exact TauCeti.IsLocalRing.card_residueField_mul_card_units _
  -- If `R ⧸ P ^ e` is infinite, then so is `R ⧸ P` or the kernel `P / P ^ e`, and in the latter
  -- case `x ↦ 1 + x` embeds the kernel into the units.
  rw [Nat.card_eq_zero_of_infinite (α := R ⧸ P ^ e), zero_mul, mul_eq_zero]
  obtain h | h := mul_eq_zero.mp (hA.symm.trans Nat.card_eq_zero_of_infinite)
  · exact .inr h
  have : Infinite f.toAddMonoidHom.ker :=
    (Nat.card_eq_zero.mp h).resolve_left (not_isEmpty_of_nonempty _)
  have h1 (x : f.toAddMonoidHom.ker) : IsUnit (1 + (x : R ⧸ P ^ e)) := by
    have hx : f x = 0 := by simpa using AddMonoidHom.mem_ker.mp x.property
    simp [hunit, hx]
  have : Infinite (R ⧸ P ^ e)ˣ := Infinite.of_injective (fun x ↦ (h1 x).unit)
    fun x y hxy ↦ by simpa using congrArg Units.val hxy
  exact .inl Nat.card_eq_zero_of_infinite

/-- **Unimodular vectors modulo a prime power.** For a maximal ideal `P`, `e ≠ 0`, and a finite
index type `ι` with `n` elements,
`#{v : ι → R ⧸ P ^ e | v unimodular} · #(R ⧸ P)ⁿ = #(R ⧸ P ^ e)ⁿ · (#(R ⧸ P)ⁿ - 1)`, where `#` is
`Nat.card`, which is `0` on infinite types. A vector is unimodular exactly when one of its
coordinates lies outside `P`. When `R ⧸ P ^ e` is infinite both sides are `0`. -/
theorem card_isUnimodular_quotient_pow_mul_card_quotient_pow (P : Ideal R) [P.IsMaximal]
    {e : ℕ} (he : e ≠ 0) (ι : Type*) [Fintype ι] :
    Nat.card {v : ι → R ⧸ P ^ e // Module.IsUnimodular (R ⧸ P ^ e) v} *
        Nat.card (R ⧸ P) ^ Fintype.card ι =
      Nat.card (R ⧸ P ^ e) ^ Fintype.card ι * (Nat.card (R ⧸ P) ^ Fintype.card ι - 1) := by
  classical
  have := isLocalRing_quotient_pow P he
  obtain hfin | hinf := finite_or_infinite (R ⧸ P ^ e)
  · rw [mul_comm, ← card_residueField_quotient_pow P (e := e)]
    exact TauCeti.IsLocalRing.card_residueField_pow_mul_card_isUnimodular _ ι
  obtain hι | hι := isEmpty_or_nonempty ι
  · -- With no coordinates, no vector is unimodular, and both sides are `0`.
    have : IsEmpty {v : ι → R ⧸ P ^ e // Module.IsUnimodular (R ⧸ P ^ e) v} :=
      ⟨fun v ↦ by simpa using TauCeti.Module.isUnimodular_iff_exists_isUnit.mp v.property⟩
    simp
  -- Otherwise the right side is `0`, and the left side vanishes by the unit count: either
  -- `R ⧸ P` is infinite, or the units are, and then so are the vectors with a unit coordinate.
  obtain ⟨i⟩ := id hι
  rw [Nat.card_eq_zero_of_infinite (α := R ⧸ P ^ e), zero_pow Fintype.card_ne_zero, zero_mul,
    mul_eq_zero]
  have h := card_units_quotient_pow_mul_card_quotient P he
  rw [Nat.card_eq_zero_of_infinite (α := R ⧸ P ^ e), zero_mul, mul_eq_zero] at h
  obtain h | h := h
  · have : Infinite (R ⧸ P ^ e)ˣ :=
      (Nat.card_eq_zero.mp h).resolve_left (not_isEmpty_of_nonempty _)
    have : Infinite {v : ι → R ⧸ P ^ e // Module.IsUnimodular (R ⧸ P ^ e) v} :=
      Infinite.of_injective
        (fun u : (R ⧸ P ^ e)ˣ ↦ ⟨Pi.single i (u : R ⧸ P ^ e),
          IsUnit.isUnimodular_pi (i := i) (by simp)⟩)
        fun u w huw ↦ Units.ext (by simpa using congrFun (congrArg Subtype.val huw) i)
    exact .inl Nat.card_eq_zero_of_infinite
  · exact .inr (by rw [h, zero_pow Fintype.card_ne_zero])

end Ideal
