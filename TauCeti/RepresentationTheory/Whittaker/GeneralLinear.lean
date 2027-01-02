/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LocalField.Basic
public import TauCeti.RepresentationTheory.Whittaker.UpperUnitriangular
import TauCeti.Analysis.Fourier.Archimedean.PontryaginDual
import TauCeti.NumberTheory.LocalField.AddChar.PontryaginDual
import TauCeti.Topology.Algebra.PontryaginDual.Profinite

/-!
# The Whittaker datum of the general linear group

Over a local field `F`, the diagonal torus of `GLₙ₊₁(F)` permutes the generic characters of the
upper-unitriangular group transitively, because the simple roots of `GLₙ₊₁` take all tuples of
values. So `GLₙ₊₁(F)` has exactly one Whittaker datum, and genericity of a representation of
`GLₙ₊₁(F)` does not depend on any choice.

## Main results

* `TauCeti.WhittakerDatum.natCard_generalLinearGroup`: `GLₙ₊₁(F)` has exactly one Whittaker datum
  if `F` is self-dual through a continuous character; the cases of nonarchimedean local fields,
  `ℝ` and `ℂ` are `natCard_generalLinearGroup_localField`, `natCard_generalLinearGroup_real` and
  `natCard_generalLinearGroup_complex`.

## References

* W. T. Gan, B. H. Gross, D. Prasad, *Symplectic local root numbers, central critical L-values,
  and restriction problems in the representation theory of classical groups*, Astérisque 346
  (2012), §9.
-/

public section

open Matrix Topology

namespace TauCeti.WhittakerDatum

open UpperUnitriangularGroup

/-- **`GLₙ₊₁(F)` has exactly one Whittaker datum**, if every continuous unitary character of `F` is
a shift of one nontrivial continuous character `ψ`. -/
theorem natCard_generalLinearGroup {F : Type*} [Field F] [TopologicalSpace F]
    [IsTopologicalRing F] (n : ℕ) {ψ : AddChar F Circle} (hψ : Continuous ψ) (h1 : ψ ≠ 1)
    (hsurj : ∀ χ : AddChar F Circle, Continuous χ → ∃ a, χ = ψ.mulShift a) :
    Nat.card (WhittakerDatum (upperUnitriangularGroup (Fin (n + 1)) F) (simpleRootSubgroup F)) =
      1 := by
  have hid : (MonoidHom.id (GL (Fin (n + 1)) F)).range = ⊤ :=
    MonoidHom.range_eq_top.2 fun g ↦ ⟨g, MonoidHom.id_apply _ g⟩
  have h := Nat.card_congr (equivOfIsInducing (φ := .id (GL (Fin (n + 1)) F)) hψ h1 hsurj .id
    (by simp only [ContinuousMonoidHom.toMonoidHom_id, hid, le_top]))
  simpa only [ContinuousMonoidHom.toMonoidHom_id, hid, Subgroup.simpleRootValues_top,
    ← Subgroup.index_eq_card, Subgroup.index_top, OfHom, Subgroup.comap_id] using h.symm

/-- **`GLₙ₊₁(K)` has exactly one Whittaker datum** for a nonarchimedean local field `K`. -/
theorem natCard_generalLinearGroup_localField (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (n : ℕ) :
    Nat.card (WhittakerDatum (upperUnitriangularGroup (Fin (n + 1)) K) (simpleRootSubgroup K)) =
      1 :=
  let ⟨_, hψ, h1⟩ := AddChar.exists_continuous_ne_one_of_nonarchimedean K
  natCard_generalLinearGroup n hψ h1 fun _ ↦ AddChar.exists_eq_mulShift_of_continuous hψ h1

/-- `GLₙ₊₁(ℝ)` has exactly one Whittaker datum. -/
theorem natCard_generalLinearGroup_real (n : ℕ) :
    Nat.card (WhittakerDatum (upperUnitriangularGroup (Fin (n + 1)) ℝ) (simpleRootSubgroup ℝ)) =
      1 :=
  natCard_generalLinearGroup n Real.continuous_fourierChar Real.fourierChar_ne_one
    fun _ ↦ Real.exists_eq_mulShift_fourierChar

/-- `GLₙ₊₁(ℂ)` has exactly one Whittaker datum. -/
theorem natCard_generalLinearGroup_complex (n : ℕ) :
    Nat.card (WhittakerDatum (upperUnitriangularGroup (Fin (n + 1)) ℂ) (simpleRootSubgroup ℂ)) =
      1 :=
  natCard_generalLinearGroup n continuous_complexTraceChar complexTraceChar_ne_one
    fun _ hχ ↦ (existsUnique_eq_mulShift_complexTraceChar hχ).exists

end TauCeti.WhittakerDatum
