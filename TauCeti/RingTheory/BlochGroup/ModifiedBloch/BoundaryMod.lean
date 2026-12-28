/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.BlochGroup.ModifiedBloch.Exterior

/-!
# Symbols with boundary divisible by `n`

Let `F` be a field and `d : ℤ[ℙ¹(F)] → ⋀² Fˣ` the exterior boundary, `d [x] = x ∧ (1 - x)`. The
projective exterior Bloch group `B_old(F)` consists of the classes of the cycles of `d` in the
extended pre-Bloch group. This file defines the larger subgroup
`TauCeti.projExteriorBlochGroupMod F n` of the classes of those `α` whose boundary vanishes modulo
`n`, that is, `d α = n • ω` for some `ω`.

The elements of this subgroup are the symbols on which the finite regulator of order `n` is defined.
It contains `B_old(F)` and the `n`-fold multiples of all symbols, but in general also other classes:
if `d α = n • ω`, the class of `ω` modulo the image of `d` is `n`-torsion, but need not vanish. The
quotient of `⋀² Fˣ` by the image of `d` is `K₂(F)` up to `2`-torsion.

## Main definitions

* `TauCeti.projExteriorBlochGroupMod F n`: the classes in the extended pre-Bloch group of the
  elements of `ℤ[ℙ¹(F)]` with boundary divisible by `n`.

## Main results

* `TauCeti.projExteriorBlochGroup_le_projExteriorBlochGroupMod`,
  `TauCeti.nsmul_mem_projExteriorBlochGroupMod`: it contains `B_old(F)` and the `n`-fold multiples.
* `TauCeti.projExteriorBlochGroupMod_zero`, `TauCeti.projExteriorBlochGroupMod_one`: it is
  `B_old(F)` for `n = 0` and everything for `n = 1`.
* `TauCeti.projExteriorBlochGroupMod_anti`: it shrinks when `n` is replaced by a multiple.
* `TauCeti.map_mem_projExteriorBlochGroupMod`: functoriality in the field.

## References

* F. Calegari, S. Garoufalidis and D. Zagier, *Bloch groups, algebraic K-theory, units, and Nahm's
  conjecture*, Ann. Sci. Éc. Norm. Supér. 56 (2023); arXiv:1712.04887v3, Theorem 1.7 and
  Definition 6.1.
-/

public section

open FreeAddCommGroup OnePoint

namespace TauCeti

variable {F K : Type*} [Field F] [Field K] {m n : ℕ}

variable (F n) in
/-- The subgroup of the extended pre-Bloch group formed by the classes of the elements of `ℤ[ℙ¹(F)]`
whose exterior boundary is divisible by `n` in `⋀² Fˣ`. -/
noncomputable def projExteriorBlochGroupMod : AddSubgroup (extendedPreBloch F) :=
  ((nsmulAddMonoidHom n).range.comap (projExteriorBoundary F)).map (extendedPreBloch.mk F)

theorem mem_projExteriorBlochGroupMod {w : extendedPreBloch F} :
    w ∈ projExteriorBlochGroupMod F n ↔
      ∃ α, (∃ ω, projExteriorBoundary F α = n • ω) ∧ extendedPreBloch.mk F α = w := by
  simp [projExteriorBlochGroupMod, eq_comm]

/-- The class of an element with boundary divisible by `n` lies in
`TauCeti.projExteriorBlochGroupMod F n`. -/
theorem mk_mem_projExteriorBlochGroupMod {α : FreeAddCommGroup (OnePoint F)}
    {ω : ⋀[ℤ]^2 (Additive Fˣ)} (hα : projExteriorBoundary F α = n • ω) :
    extendedPreBloch.mk F α ∈ projExteriorBlochGroupMod F n :=
  mem_projExteriorBlochGroupMod.2 ⟨α, ⟨ω, hα⟩, rfl⟩

/-- For `n = 0` the condition is that the boundary vanishes. -/
@[simp]
theorem projExteriorBlochGroupMod_zero :
    projExteriorBlochGroupMod F 0 = projExteriorBlochGroup F := by
  ext w
  simp [mem_projExteriorBlochGroupMod, mem_projExteriorBlochGroup]

/-- For `n = 1` there is no condition on the boundary. -/
@[simp]
theorem projExteriorBlochGroupMod_one : projExteriorBlochGroupMod F 1 = ⊤ :=
  (AddSubgroup.eq_top_iff' _).2 fun w ↦ by
    obtain ⟨α, rfl⟩ := extendedPreBloch.mk_surjective w
    exact mk_mem_projExteriorBlochGroupMod (one_nsmul _).symm

/-- If the boundary is divisible by `n`, it is divisible by the divisors of `n`. -/
theorem projExteriorBlochGroupMod_anti (h : m ∣ n) :
    projExteriorBlochGroupMod F n ≤ projExteriorBlochGroupMod F m := fun w hw ↦ by
  obtain ⟨α, ⟨ω, hα⟩, rfl⟩ := mem_projExteriorBlochGroupMod.1 hw
  obtain ⟨k, rfl⟩ := h
  exact mk_mem_projExteriorBlochGroupMod (hα.trans (mul_nsmul' _ _ _))

variable (F n) in
/-- The projective exterior Bloch group consists of symbols with boundary zero, so in particular
divisible by `n`. -/
theorem projExteriorBlochGroup_le_projExteriorBlochGroupMod :
    projExteriorBlochGroup F ≤ projExteriorBlochGroupMod F n :=
  projExteriorBlochGroupMod_zero.ge.trans (projExteriorBlochGroupMod_anti (dvd_zero n))

/-- The boundary of an `n`-fold multiple is divisible by `n`. -/
theorem nsmul_mem_projExteriorBlochGroupMod (w : extendedPreBloch F) :
    n • w ∈ projExteriorBlochGroupMod F n := by
  obtain ⟨α, rfl⟩ := extendedPreBloch.mk_surjective w
  rw [← map_nsmul]
  exact mk_mem_projExteriorBlochGroupMod (map_nsmul _ _ _)

/-- A homomorphism of fields preserves the divisibility of the boundary by `n`. -/
theorem map_mem_projExteriorBlochGroupMod (f : F →+* K) {w : extendedPreBloch F}
    (hw : w ∈ projExteriorBlochGroupMod F n) :
    extendedPreBloch.map f w ∈ projExteriorBlochGroupMod K n := by
  obtain ⟨α, ⟨ω, hα⟩, rfl⟩ := mem_projExteriorBlochGroupMod.1 hw
  rw [extendedPreBloch.map_mk]
  exact mk_mem_projExteriorBlochGroupMod (by rw [projExteriorBoundary_map, hα, map_nsmul])

end TauCeti
