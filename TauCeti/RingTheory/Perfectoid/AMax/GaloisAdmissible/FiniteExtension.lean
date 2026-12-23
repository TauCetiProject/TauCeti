/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.RestrictScalars
public import TauCeti.RingTheory.Perfectoid.AMax.GaloisAdmissible.Basic

/-!
# Potential `B_max`-admissibility over one finite extension

Let `ρ` be an `R`-linear representation of `Γ` on `V`, read in `Gal(ℚ_ℓᵃˡᵍ/ℚ_ℓ)` through `j`, where
`R` is a commutative `ℤ_ℓ`-algebra. Potential `B_max`-admissibility
(`TauCeti.GaloisRep.IsPotentiallyMaxAdmissible`) asks that the elements of `B_max ⊗ V` fixed near
`1` span; for a general `V` the neighbourhoods need not have a common member. If `V` is finitely
generated over `R`, for example finite-dimensional over `ℚ_ℓᵃˡᵍ`, they do: the periods are stable
under `R`, so the finitely many periods that generate the images of the generators of `V` suffice.

## Main definitions

* `TauCeti.GaloisRep.coeffEnd ℓ V`: the action of `R` on `B_max ⊗ V` through `V`.

## Main results

* `TauCeti.GaloisRep.isPotentiallyMaxAdmissible_iff_exists_finiteDimensional`: if `V` is finitely
  generated over `R`, then `ρ` is potentially `B_max`-admissible if and only if it is
  `B_max`-admissible over one finite extension of `ℚ_ℓ`.

## References

`coeffEnd` is adapted from `New.Period.coeffEnd` in
`src/Lib/PadicHodge/Crystalline/Basic.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
-/

public section

noncomputable section

namespace TauCeti.GaloisRep

open Perfectoid TensorProduct Topology Filter

attribute [local instance] tiltWittAlgebra

variable {ℓ : ℕ} [Fact ℓ.Prime] {Γ V : Type*} [Group Γ] [AddCommGroup V] [Module ℤ_[ℓ] V]

section Coefficients

variable {R : Type*} [CommRing R] [Algebra ℤ_[ℓ] R] [Module R V] [IsScalarTower ℤ_[ℓ] R V]

variable (ℓ V) in
/-- The coefficient action of `R` on `B_max ⊗ V`, through `V`. -/
def coeffEnd : R →+* Module.End (BMax ℓ) (BMax ℓ ⊗[ℤ_[ℓ]] V) :=
  (Module.End.baseChangeHom ℤ_[ℓ] (BMax ℓ) V).toRingHom.comp
    (Algebra.lsmul ℤ_[ℓ] ℤ_[ℓ] V).toRingHom

-- Not a `simp` lemma: `BMax ℓ` is reducible, so the discrimination tree key of the left side
-- unfolds it and has more than a million entries.
theorem coeffEnd_tmul (a : R) (b : BMax ℓ) (v : V) :
    coeffEnd ℓ V a (b ⊗ₜ[ℤ_[ℓ]] v) = b ⊗ₜ[ℤ_[ℓ]] (a • v) :=
  (rfl)

/-- The coefficients commute with the operators `f ⊗ ρ g` of an `R`-linear representation `ρ`. -/
theorem map_restrictScalars_coeffEnd (ρ : Representation R Γ V) (f : BMax ℓ →ₗ[ℤ_[ℓ]] BMax ℓ)
    (g : Γ) (a : R) (x : BMax ℓ ⊗[ℤ_[ℓ]] V) :
    TensorProduct.map f (ρ.restrictScalars ℤ_[ℓ] g) (coeffEnd ℓ V a x) =
      coeffEnd ℓ V a (TensorProduct.map f (ρ.restrictScalars ℤ_[ℓ] g) x) := by
  induction x using TensorProduct.inductionOn with
  | tmul b v => simp [coeffEnd_tmul, Representation.restrictScalars_apply]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- **One finite extension.** Let `V` be finitely generated over a ring `R` of scalars commuting
with the action, for example a finite-dimensional representation over `ℚ_ℓᵃˡᵍ`. Then `ρ` is
potentially `B_max`-admissible if and only if, for one finite extension `L` of `ℚ_ℓ` in `ℚ_ℓᵃˡᵍ`,
its restriction to the inverse image of `Gal(ℚ_ℓᵃˡᵍ/L)` is `B_max`-admissible. -/
theorem isPotentiallyMaxAdmissible_iff_exists_finiteDimensional [Module.Finite R V]
    {j : Γ →* (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ)} {ρ : Representation R Γ V} :
    IsPotentiallyMaxAdmissible j (ρ.restrictScalars ℤ_[ℓ]) ↔
      ∃ L : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ), FiniteDimensional ℚ_[ℓ] L ∧
        IsMaxAdmissible (j.comp (L.fixingSubgroup.comap j).subtype)
          ((ρ.restrictScalars ℤ_[ℓ]).comp (L.fixingSubgroup.comap j).subtype) := by
  simp only [isPotentiallyMaxAdmissible_iff_span_eq_top, isMaxAdmissible_iff_span_eq_top]
  constructor
  · intro h
    obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := V)
    have hfin (v : V) := Submodule.mem_span_finite_of_mem_span
      (h ▸ Submodule.mem_top : (1 : BMax ℓ) ⊗ₜ[ℤ_[ℓ]] v ∈ _)
    choose T hT hv using hfin
    have hev : ∀ᶠ g in (𝓝 1).comap j, ∀ v ∈ s, ∀ d ∈ T v,
        TensorProduct.map (frobGal ℓ 0 (j g)).toLinearMap (ρ.restrictScalars ℤ_[ℓ] g) d = d :=
      (eventually_all_finset s).2 fun v _ ↦ (eventually_all_finset (T v)).2 fun d hd ↦
        mem_potentialPeriods_iff.1 (hT v hd)
    obtain ⟨U, hU, hUg⟩ := mem_comap.1 hev
    obtain ⟨L, hL, hLU⟩ := (krullTopology_mem_nhds_one_iff _ _ U).1 hU
    refine ⟨L, hL, ?_⟩
    set I : Set (BMax ℓ ⊗[ℤ_[ℓ]] V) := {x | ∀ g : L.fixingSubgroup.comap j, _}
    have hI (a : R) (x) (hx : x ∈ Submodule.span (BMax ℓ) I) :
        coeffEnd ℓ V a x ∈ Submodule.span (BMax ℓ) I := by
      refine (Submodule.span_le (p := (Submodule.span (BMax ℓ) I).comap (coeffEnd ℓ V a))).2
        (fun y hy ↦ Submodule.subset_span fun g ↦ ?_) hx
      exact (map_restrictScalars_coeffEnd ρ _ g a y).trans (congrArg _ (hy g))
    have h1 (v : V) : (1 : BMax ℓ) ⊗ₜ[ℤ_[ℓ]] v ∈ Submodule.span (BMax ℓ) I := by
      have hvs : v ∈ Submodule.span R (s : Set V) := hs ▸ Submodule.mem_top
      induction hvs using Submodule.span_induction with
      | mem v hvs =>
        have hTI : (T v : Set (BMax ℓ ⊗[ℤ_[ℓ]] V)) ⊆ I := fun d hd g ↦
          hUg (hLU g.property) v hvs d hd
        exact Submodule.span_mono hTI (hv v)
      | zero => rw [TensorProduct.tmul_zero]; exact zero_mem _
      | add v w _ _ hv hw => rw [TensorProduct.tmul_add]; exact add_mem hv hw
      | smul a v _ hv => rw [← coeffEnd_tmul]; exact hI a _ hv
    rw [eq_top_iff]
    rintro x -
    induction x using TensorProduct.inductionOn with
    | tmul b v =>
      have := Submodule.smul_mem _ b (h1 v)
      rwa [TensorProduct.smul_tmul', smul_eq_mul, mul_one] at this
    | add x y hx hy => exact add_mem hx hy
  · rintro ⟨L, hL, h⟩
    refine top_unique (h.ge.trans (Submodule.span_mono fun x hx ↦ ?_))
    refine mem_potentialPeriods_iff.2 (mem_comap.2 ⟨L.fixingSubgroup, ?_, fun g hg ↦ hx ⟨g, hg⟩⟩)
    exact (krullTopology_mem_nhds_one_iff _ _ _).2 ⟨L, hL, subset_rfl⟩

end Coefficients

end TauCeti.GaloisRep
