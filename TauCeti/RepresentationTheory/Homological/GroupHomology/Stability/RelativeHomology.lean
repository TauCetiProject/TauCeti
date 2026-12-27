/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.GroupHomology.Relative.Basic
public import TauCeti.RepresentationTheory.Homological.GroupHomology.Stability.CoefficientSystem

/-!
# The relative groups of a coefficient system

For a coefficient system `ρ` over a ring `R`, the stabilization `GL_n(R) ⟶ GL_(n+1)(R)`,
`g ↦ diag(g, 1)`, together with the structure map `F_n : ρ_n → ρ_(n+1)`, defines the relative
group homology

`Rel_m^n(ρ) = H_m(GL_(n+1)(R), GL_n(R); ρ_(n+1), ρ_n)`,

`TauCeti.GLCoefficientSystem.relativeHomology ρ n m` (van der Kallen 1980, §5, with the
relative groups of 3.8). It sits in the long exact sequence of relative group homology
(`TauCeti.relativeGroupHomology.exact_map_ι` and its siblings), whose first map is the
stabilization map `H_m(GL_n(R); ρ_n) ⟶ H_m(GL_(n+1)(R); ρ_(n+1))` on homology. Homological
stability with twisted coefficients is the vanishing of `Rel_m^n(ρ)` for `n` large compared with
`m`; through the long exact sequence this makes the stabilization maps onto
(`TauCeti.relativeGroupHomology.epi_map_of_isZero`) and injective
(`TauCeti.relativeGroupHomology.mono_map_of_isZero`).

Group homology with integral coefficients needs the groups `GL_n(R)` and the modules `ρ_n` to live
in `Type`, the universe of `ℤ`, so the rings and coefficient systems here do too.

In degree `0` the relative groups of a constant system vanish, since its structure maps are the
identity (`TauCeti.GLCoefficientSystem.isZero_relativeHomology_const_zero`).

## Main definitions

* `TauCeti.GLCoefficientSystem.relativeHomology`: the relative groups `Rel_m^n(ρ)`.

## Main results

* `TauCeti.GLCoefficientSystem.isZero_relativeHomology_zero_of_surjective`: `Rel_0^n(ρ)` vanishes
  when the structure map `F_n` is onto.
* `TauCeti.GLCoefficientSystem.isZero_relativeHomology_const_zero`: `Rel_0^n` of a constant system
  vanishes.

## References

* W. van der Kallen, *Homology stability for linear groups*, Invent. Math. 60 (1980), 269–295,
  3.8–3.10 and §5.
-/

public section

open CategoryTheory Limits

namespace TauCeti.GLCoefficientSystem

variable {R : Type} [Ring R] (ρ : GLCoefficientSystem.{0, 0} R)

/-- The **relative groups** `Rel_m^n(ρ) = H_m(GL_(n+1)(R), GL_n(R); ρ_(n+1), ρ_n)` of a
coefficient system `ρ`: the relative group homology of the stabilization `g ↦ diag(g, 1)` together
with the structure map `F_n : ρ_n → ρ_(n+1)`. -/
noncomputable abbrev relativeHomology (n m : ℕ) : ModuleCat ℤ :=
  relativeGroupHomology (stabilizeGL R (Nat.le_succ n)) (ρ.mapHom n) m

/-- If the structure map `F_n : ρ_n → ρ_(n+1)` is onto, then `Rel_0^n(ρ)` vanishes. -/
theorem isZero_relativeHomology_zero_of_surjective {n : ℕ}
    (h : Function.Surjective (ρ.map n)) : IsZero (ρ.relativeHomology n 0) :=
  relativeGroupHomology.isZero_zero_of_surjective _ _ fun y => by
    obtain ⟨x, rfl⟩ := h y
    exact ⟨x, mapHom_hom_apply ρ n x⟩

/-- The relative groups `Rel_0^n` of a constant coefficient system vanish: the stabilization map
`H_0(GL_n(R); A) ⟶ H_0(GL_(n+1)(R); A)` is the identity of `A`. -/
theorem isZero_relativeHomology_const_zero (A : Type) [AddCommGroup A] (n : ℕ) :
    IsZero ((const R A).relativeHomology n 0) :=
  isZero_relativeHomology_zero_of_surjective _ fun x => ⟨x, const_map_apply A n x⟩

end TauCeti.GLCoefficientSystem
