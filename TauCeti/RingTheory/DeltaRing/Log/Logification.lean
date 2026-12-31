/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Logification
public import TauCeti.RingTheory.DeltaRing.Log.MonoidFrobenius

/-!
# `δ_log`-structures on associated log structures

Let `(A, α : M →* A, δ_log)` be a `δ_log`-ring over a commutative monoid `M`, and let
`αᵃ : Mᵃ →* A` be the associated log structure, where `Mᵃ = M ⊔_{α⁻¹(Aˣ)} Aˣ` is the logification of
`α` (`MonoidHom.Logification`). Then `(A, αᵃ)` carries exactly one `δ_log`-structure for which
`(A, M) → (A, Mᵃ)` is a morphism of `δ_log`-rings (Koshikawa, Proposition 2.14 (1)). Hence
`δ_log`-structures pass from prelog structures to the log structures they generate.

On the image of `Aˣ` the structure is forced to be the unique `δ_log`-structure
`δ_log u = δ u * u⁻¹ ^ p` of the units, since `α m ^ p * δ_log m = δ (α m)` determines `δ_log m`
whenever `α m` is a unit. On the image of `M` it is the given `δ_log`. We glue the two by the
universal property of the pushout `Mᵃ`, applied to the monoid homomorphisms `w_log : M →* W₂(A)`,
`m ↦ (1, δ_log m)`, which encode `δ_log`-structures (Koshikawa, Remark 2.5).

As `αᵃ` is a log structure, the monoid Frobenius `φ_{Mᵃ}` of the logification is defined whenever
`p` lies in the Jacobson radical of `A`; on the image of `m ∈ M` it is `m ^ p` times the image of
the unit `1 + p * δ_log m`.

## Main definitions

* `TauCeti.DeltaLogStructure.logification`: the `δ_log`-structure on the associated log
  structure.
* `TauCeti.DeltaLogStructure.toLogification`: the morphism of `δ_log`-rings `(A, M) → (A, Mᵃ)`.

## Main statements

* `TauCeti.DeltaLogStructure.deltaLog_logification_toLogification` and
  `TauCeti.DeltaLogStructure.deltaLog_logification_unitsToLogification`: the values of the
  structure on the images of `M` and `Aˣ`.
* `TauCeti.DeltaLogStructure.eq_logification`: uniqueness.
* `TauCeti.DeltaLogStructure.monoidFrobenius_logification_toLogification`: the monoid Frobenius
  of the logification on the image of `M`.

## References

* T. Koshikawa, *Logarithmic prismatic cohomology I*, arXiv:2007.14037v3, §2, Proposition 2.14
  and Remark 2.5.
-/

public section

namespace TauCeti

namespace DeltaLogStructure

open DeltaRing TruncatedWittVector

variable {p : ℕ} [Fact p.Prime] {A M : Type*} [CommRing A] [DeltaRing p A] [CommMonoid M]
  {α : M →* A}

/-- The extension of `w_log : M →* W₂(A)` to the logification, glued from `w_log` on `M` and on
`Aˣ`. -/
private noncomputable def wittLogLogification (D : DeltaLogStructure p α) :
    α.Logification →* TruncatedWittVector p 2 A :=
  α.logificationLift D.wittLog (units p A).wittLog fun m u h => by
    ext i
    fin_cases i
    · simp
    · simpa using D.deltaLog_eq_deltaLog_units h

/-- The values of the extension of `w_log` to the logification have zeroth coordinate `1`. -/
private theorem wittLogLogification_coeff_zero (D : DeltaLogStructure p α) (x : α.Logification) :
    (D.wittLogLogification x).coeff 0 = 1 := by
  induction x using MonoidHom.Logification.induction_on with
  | h m u => simp [wittLogLogification]

/-- The extension of `w_log` to the logification satisfies `w (αᵃ x) = [αᵃ x] * w_log x`. -/
private theorem wittSection_eq_teichmuller_mul_wittLogLogification (D : DeltaLogStructure p α)
    (x : α.Logification) :
    wittSection p A (α.logificationHom x) =
      WittVector.truncate 2 (WittVector.teichmuller p (α.logificationHom x)) *
        D.wittLogLogification x := by
  induction x using MonoidHom.Logification.induction_on with
  | h m u =>
    have hu := (units p A).wittSection_eq_teichmuller_mul_wittLog u
    rw [Units.coeHom_apply] at hu
    simp only [wittLogLogification, map_mul, MonoidHom.logificationHom_toLogification,
      MonoidHom.logificationHom_unitsToLogification, MonoidHom.logificationLift_toLogification,
      MonoidHom.logificationLift_unitsToLogification, D.wittSection_eq_teichmuller_mul_wittLog, hu]
    ring

/-- The **`δ_log`-structure on the associated log structure** `αᵃ : M ⊔_{α⁻¹(Aˣ)} Aˣ →* A` of a
`δ_log`-ring `(A, α)` (Koshikawa, Proposition 2.14 (1)). It extends the given `δ_log` on `M`
(`deltaLog_logification_toLogification`) and the unique `δ_log`-structure of `Aˣ`
(`deltaLog_logification_unitsToLogification`), and it is the only `δ_log`-structure on `αᵃ`
extending `δ_log` (`eq_logification`). -/
noncomputable def logification (D : DeltaLogStructure p α) :
    DeltaLogStructure p α.logificationHom :=
  equivWittLog.symm ⟨D.wittLogLogification, D.wittLogLogification_coeff_zero,
    D.wittSection_eq_teichmuller_mul_wittLogLogification⟩

variable (D : DeltaLogStructure p α)

/-- The `δ_log`-structure on the logification extends the given `δ_log` on `M`. -/
@[simp]
theorem deltaLog_logification_toLogification (m : M) :
    D.logification.deltaLog (α.toLogification m) = D.deltaLog m := by
  simp [logification, wittLogLogification]

/-- On the image of `Aˣ`, the `δ_log`-structure on the logification is that of the units,
`δ_log u = δ u * u⁻¹ ^ p`. -/
@[simp]
theorem deltaLog_logification_unitsToLogification (u : Aˣ) :
    D.logification.deltaLog (α.unitsToLogification u) = (units p A).deltaLog u := by
  simp [logification, wittLogLogification]

/-- **Uniqueness of the `δ_log`-structure on the associated log structure** (Koshikawa,
Proposition 2.14 (1)): a `δ_log`-structure on `αᵃ` that extends `δ_log` on `M` is
`D.logification`. -/
theorem eq_logification {E : DeltaLogStructure p α.logificationHom}
    (hE : ∀ m, E.deltaLog (α.toLogification m) = D.deltaLog m) : E = D.logification := by
  ext x
  induction x using MonoidHom.Logification.induction_on with
  | h m u =>
    rw [E.deltaLog_mul, D.logification.deltaLog_mul, hE, deltaLog_logification_toLogification,
      deltaLog_logification_unitsToLogification,
      E.deltaLog_eq_deltaLog_units (MonoidHom.logificationHom_unitsToLogification α u)]

/-- The morphism of `δ_log`-rings `(A, M) → (A, Mᵃ)` from a `δ_log`-ring to the associated log
structure, with the identity of `A` and the structure map `M → Mᵃ`. -/
noncomputable def toLogification : Hom D D.logification where
  ringHom := RingHom.id A
  monoidHom := α.toLogification
  map_delta x := by simp
  apply_monoidHom m := by simp
  deltaLog_monoidHom m := by simp

@[simp]
theorem toLogification_ringHom : D.toLogification.ringHom = RingHom.id A :=
  (rfl)

@[simp]
theorem toLogification_monoidHom : D.toLogification.monoidHom = α.toLogification :=
  (rfl)

/-- The monoid Frobenius of the logification, for `p` in the Jacobson radical of `A`, sends the
image of `m ∈ M` to the image of `m ^ p` times the image of the unit `1 + p * δ_log m`. -/
theorem monoidFrobenius_logification_toLogification (hp : (p : A) ∈ Ring.jacobson A) (m : M) :
    D.logification.monoidFrobenius hp α.unitsMap_logificationHom_bijective (α.toLogification m) =
      α.toLogification (m ^ p) *
        α.unitsToLogification (D.isUnit_correction hp m).unit := by
  have hu := (Group.isUnit (D.isUnit_correction hp m).unit).map α.unitsToLogification
  rw [D.logification.monoidFrobenius_apply_eq_pow_mul hp _ (u := hu.unit) (by simp), map_pow,
    IsUnit.unit_spec]

end DeltaLogStructure

end TauCeti
