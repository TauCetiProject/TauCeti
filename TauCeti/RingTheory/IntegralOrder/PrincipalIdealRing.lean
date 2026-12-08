/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Action.ConjAct
public import TauCeti.RingTheory.IntegralOrder.Maximal
import TauCeti.Algebra.Module.Lattice

/-!
# Orders in a division algebra with a left-principal order

Let `R` be a domain with fraction field `F` and `B` a division `F`-algebra. If some `R`-order `O`
of `B` has only principal left ideals, then every `R`-order of `B` lies in a conjugate `u O u⁻¹`.
Given an order `Λ`, a nonzero `d ∈ R` clearing the denominators of a finite generating set has
`d Λ ⊆ O`, so the left `O`-ideal `I = {x ∈ O : x Λ ⊆ O}` is nonzero, and `I = O g` with `g ≠ 0`.
For `o ∈ Λ` the element `g o` again lies in `I`, so `g o = y g` with `y ∈ O`, that is
`o = g⁻¹ y g`. Hence `Λ ⊆ g⁻¹ O g`. When `O` is moreover maximal, its conjugates are maximal, so
they are exactly the maximal orders of `B`.

The Hurwitz order of `ℍ[ℚ,-1,-1]` is the motivating example.

## Main results

* `TauCeti.IntegralOrder.IsOrder.exists_le_map_of_isPrincipalIdealRing`: if `O` is an order of a
  division algebra whose left ideals are principal, every order lies in a conjugate `u O u⁻¹`.
* `TauCeti.IntegralOrder.isMaximalOrder_iff_exists_eq_map_of_isPrincipalIdealRing`: if moreover
  `O` is maximal, the maximal orders are exactly the conjugates `u O u⁻¹`.

## References

* J. Voight, *Quaternion algebras*, Graduate Texts in Mathematics 288 (2021), Proposition 11.3.7.
-/

public section

namespace TauCeti.IntegralOrder

variable {R F B : Type*} [CommRing R] [Field F] [Algebra R F] [IsFractionRing R F]
  [DivisionRing B] [Algebra F B] [Algebra R B] [IsScalarTower R F B]
  {O : Subalgebra R B} [IsPrincipalIdealRing O]

/-- **Every order lies in a conjugate of a left-principal order.** If `O` is an `R`-order in a
division algebra `B` whose left ideals are all principal, then for every `R`-order `Λ` in `B` there
is a unit `u` with `Λ ⊆ u O u⁻¹`. -/
theorem IsOrder.exists_le_map_of_isPrincipalIdealRing {Λ : Subalgebra R B} (hΛ : IsOrder F Λ)
    (hO : IsOrder F O) :
    ∃ u : Bˣ, Λ ≤ O.map
      ((MulSemiringAction.toAlgEquiv F B (ConjAct.toConjAct u)).restrictScalars R : B →ₐ[R] B) := by
  have : IsDomain R := (IsFractionRing.isDomain_iff_isField (K := F)).2 (Field.toIsField F)
  -- the left `O`-ideal of the `x ∈ O` with `x Λ ⊆ O`
  let I : Ideal O :=
    { carrier := {x | ∀ o ∈ Λ, (x : B) * o ∈ O}
      add_mem' := fun hx hy o ho => by
        simpa [add_mul] using add_mem (hx o ho) (hy o ho)
      zero_mem' := fun o _ => by simp
      smul_mem' := fun c x hx o ho => by
        simpa [mul_assoc] using mul_mem c.property (hx o ho) }
  have hmem {x : O} : x ∈ I ↔ ∀ o ∈ Λ, (x : B) * o ∈ O := Iff.rfl
  -- clearing denominators, some nonzero `d ∈ R` has `d Λ ⊆ O`, so `d ∈ I`
  obtain ⟨d, hd, hdΛ⟩ := Submodule.IsLattice.exists_ne_zero_forall_smul_mem F
    (Subalgebra.toSubmodule O) hO.span_eq_top
    ((Module.Finite.iff_fg (N := Subalgebra.toSubmodule Λ)).1 hΛ.finite)
  have hdI : algebraMap R O d ∈ I := hmem.2 fun o ho => by
    simpa [Algebra.smul_def] using hdΛ o ho
  have hd₀ : algebraMap R B d ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply R F B]
    exact (map_ne_zero _).2 ((map_ne_zero_iff _ (IsFractionRing.injective R F)).2 hd)
  -- `I = O g`
  obtain ⟨g, hg⟩ := (IsPrincipalIdealRing.principal I).principal
  have hgI : g ∈ I := hg ▸ Ideal.mem_span_singleton_self g
  have hg₀ : (g : B) ≠ 0 := by
    rintro hg₀
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 (hg ▸ hdI)
    have : ((algebraMap R O d : O) : B) = algebraMap R B d := rfl
    rw [← this, ← hy, Subalgebra.coe_mul, hg₀, mul_zero] at hd₀
    exact hd₀ rfl
  refine ⟨(Units.mk0 _ hg₀)⁻¹, fun o ho => ?_⟩
  -- `g o ∈ I`, so `g o = y g` for some `y ∈ O`
  obtain ⟨z, hz⟩ : ∃ z : O, (z : B) = g * o := ⟨⟨_, hmem.1 hgI o ho⟩, rfl⟩
  have hzI : z ∈ I := hmem.2 fun o' ho' => by
    simpa [hz, mul_assoc] using hmem.1 hgI _ (Λ.mul_mem ho ho')
  rw [hg] at hzI
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 hzI
  have hy' : (y : B) * g = g * o := by
    rw [← hz, ← hy, Subalgebra.coe_mul]
  refine Subalgebra.mem_map.2 ⟨y, y.property, ?_⟩
  -- conjugating `y` by `g⁻¹` gives `g⁻¹ y g = g⁻¹ g o = o`
  suffices (g : B)⁻¹ * (y * g) = o by
    simpa [ConjAct.units_smul_def, mul_assoc] using this
  rw [hy', inv_mul_cancel_left₀ hg₀]

/-- **Maximal orders are the conjugates of a left-principal maximal order.** If `O` is a maximal
`R`-order in a division algebra `B` whose left ideals are all principal, then an `R`-order of `B` is
maximal exactly when it is `u O u⁻¹` for some unit `u`. -/
theorem isMaximalOrder_iff_exists_eq_map_of_isPrincipalIdealRing (hO : IsMaximalOrder F O)
    {Λ : Subalgebra R B} :
    IsMaximalOrder F Λ ↔ ∃ u : Bˣ, Λ = O.map
      ((MulSemiringAction.toAlgEquiv F B (ConjAct.toConjAct u)).restrictScalars R : B →ₐ[R] B) := by
  have hmax (u : Bˣ) : IsMaximalOrder F (O.map
      ((MulSemiringAction.toAlgEquiv F B (ConjAct.toConjAct u)).restrictScalars R : B →ₐ[R] B)) :=
    (isMaximalOrder_map_iff _).2 hO
  refine ⟨fun h => ?_, fun ⟨u, hu⟩ => hu ▸ hmax u⟩
  obtain ⟨u, hle⟩ := h.isOrder.exists_le_map_of_isPrincipalIdealRing hO.isOrder
  exact ⟨u, h.eq_of_le (hmax u).isOrder hle⟩

end TauCeti.IntegralOrder
