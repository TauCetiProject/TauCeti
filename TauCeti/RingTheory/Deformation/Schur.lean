/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Matrix.Schur
public import TauCeti.RingTheory.Deformation.Lift

/-!
# Schur residual representations: strict and full conjugacy agree

A residual representation `ρbar : G →* GL n k` is *Schur* if its only endomorphisms are the
scalars: every matrix over `k` commuting with all `ρbar g` is a scalar matrix. Together with
Mazur's finiteness condition `Φ_p`, this is the hypothesis under which the deformation functor
`Def_ρbar` of strict classes of lifts is representable.

The main result is that for a Schur residual representation, two lifts that are conjugate by an
arbitrary invertible matrix over the coefficient ring are already conjugate by a matrix reducing to
the identity, so strict classes of lifts are just their `GL n`-conjugacy classes. On the
coefficient ring it only needs that units of `k` lift to units, which holds for every surjection
from a local ring, in particular for every object of the Artinian coefficient category `C_Λ`.
Neither hypothesis can be dropped: the statement fails for the non-Schur trivial representation of
rank two over the dual numbers, and for a Schur representation over the nonlocal ring `ℤ` mapping
onto `𝔽₅`.

## Main results

* `MonoidHom.IsSchur.exists_mem_ker_map_conj_eq`: over a coefficient ring whose units surject onto
  those of `k`, two lifts of a Schur representation that are conjugate are strictly conjugate.
* `TauCeti.Deformation.StrictClass.mk_eq_mk_iff_of_isSchur`: two lifts of a Schur residual
  representation to an object of `C_Λ` have the same strict class exactly when they are conjugate
  by some invertible matrix.

## References

* T. Gee, *Modularity lifting theorems*, Essent. Number Theory 1 (2022), §3.1, Definition 3.4 and
  the remark following it.
* B. Mazur, *Deforming Galois representations*, in *Galois groups over `ℚ`*, MSRI Publ. 16
  (1989), 385–437, §1.1.
-/

public section

open Matrix

universe u v w x

namespace TauCeti.Deformation

variable {Λ : Type u} [CommRing Λ] {k : Type v} [Field k] [Algebra Λ k]
  {n : Type x} [Fintype n] [DecidableEq n] {G : Type w} [Monoid G] [TopologicalSpace G]
  {ρbar : G →* GL n k} {A : ArtinLocalAlg Λ k}

namespace Lift

/-- Two lifts of a Schur residual representation to an object of `C_Λ` that are conjugate by an
invertible matrix are conjugate by an element of the strict kernel. -/
theorem exists_smul_eq_of_isSchur (hρbar : ρbar.IsSchur) {ρ ρ' : Lift ρbar A}
    {a : GL n A.obj.left} (ha : ∀ g, a * ρ g * a⁻¹ = ρ' g) :
    ∃ b : A.strictKernel n, b • ρ = ρ' := by
  obtain ⟨b, hb, hbρ⟩ := hρbar.exists_mem_ker_map_conj_eq (A.augmentation : A.obj.left →+* k)
    (IsLocalRing.surjective_units_map_of_local_ringHom _ A.augmentation_surjective
      (.of_surjective _ A.augmentation_surjective))
    (ρ := ρ.toMonoidHom) (ρ' := ρ'.toMonoidHom) ρ.map_augmentation_apply
    ρ'.map_augmentation_apply ha
  exact ⟨⟨b, ArtinLocalAlg.mem_strictKernel_iff.mpr (MonoidHom.mem_ker.mp hb)⟩,
    ext fun g ↦ by rw [Lift.smul_apply]; exact hbρ g⟩

end Lift

namespace StrictClass

/-- Two lifts of a Schur residual representation to an object of `C_Λ` have the same strict class
exactly when they are conjugate by some invertible matrix, not necessarily one reducing to the
identity. -/
theorem mk_eq_mk_iff_of_isSchur (hρbar : ρbar.IsSchur) {ρ ρ' : Lift ρbar A} :
    mk ρ = mk ρ' ↔ ∃ a : GL n A.obj.left, ∀ g, a * ρ g * a⁻¹ = ρ' g := by
  rw [mk_eq_mk_iff]
  refine ⟨fun ⟨b, hb⟩ ↦ ⟨b, fun g ↦ by rw [← hb, Lift.smul_apply]⟩, fun ⟨a, ha⟩ ↦ ?_⟩
  exact Lift.exists_smul_eq_of_isSchur hρbar ha

end StrictClass

end TauCeti.Deformation
