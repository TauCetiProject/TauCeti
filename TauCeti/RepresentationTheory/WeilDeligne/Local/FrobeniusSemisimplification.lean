/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.WeilDeligne.FrobeniusSemisimplification.Basic
public import TauCeti.RepresentationTheory.WeilDeligne.Local.Basic
import TauCeti.RepresentationTheory.WeilDeligne.FiniteInertia

/-!
# Frobenius semisimplification of the parameters of a local field

The inertia subgroup of the Weil group `W_K` of a nonarchimedean local field `K` is compact, and the
kernel of the action of a raw Weil–Deligne parameter is open. So every raw parameter of `K` has
finite inertia image, and every finite-dimensional one over a field of characteristic zero has a
Frobenius semisimplification (`TauCeti.WeilDeligneParameter.frobeniusSemisimplification`). On an
element of degree `m`, for instance `Φ ^ m σ` with `Φ` an arithmetic Frobenius lift and `σ` in the
inertia, it acts by `r(Φ ^ m σ) u ^ (-m)`, where `u` is the unipotent factor of `r(Φ)`.

## Main results

* `TauCeti.ClassFieldTheory.isCompact_ker_weilDegree`: the kernel of the degree is compact.
* `TauCeti.LocalWeilDeligneParameter.finite_image_ker`: the inertia image of a raw parameter of a
  local field is finite.
* `TauCeti.LocalWeilDeligneParameter.frobeniusSemisimplification_r`: Deligne's formula for an
  arithmetic Frobenius lift.

## References

* P. Deligne, *Les constantes des équations fonctionnelles des fonctions L*, in *Modular functions
  of one variable II*, Lecture Notes in Math. 349 (1973), §§8.5–8.6, p. 570.
-/

public section

noncomputable section

namespace TauCeti

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- The kernel of the degree of the local Weil group, which is the inertia, is compact. -/
theorem ClassFieldTheory.isCompact_ker_weilDegree :
    IsCompact ((ClassFieldTheory.weilDegree K).ker : Set (ClassFieldTheory.WeilGroup K)) := by
  have : CompactSpace (inertiaSubgroup K) :=
    isCompact_iff_compactSpace.1 (isClosed_inertiaSubgroup K).isCompact
  rw [ClassFieldTheory.ker_weilDegree, ← ClassFieldTheory.range_inertiaToWeil, MonoidHom.coe_range]
  exact isCompact_range (ClassFieldTheory.isOpenEmbedding_inertiaToWeil K).continuous

namespace LocalWeilDeligneParameter

variable {K} {E V : Type*} [Field E] [AddCommGroup V] [Module E V]
  (D : LocalWeilDeligneParameter K E V)

/-- **Every raw parameter of a local field has finite inertia image.** -/
theorem finite_image_ker :
    (D.r '' ((ClassFieldTheory.weilDegree K).ker : Set (ClassFieldTheory.WeilGroup K))).Finite :=
  D.finite_image_ker_of_isCompact (ClassFieldTheory.isCompact_ker_weilDegree K)

/-- **Deligne's formula for a local field.** Let `Φ` be an arithmetic Frobenius lift, that is, an
element of degree one, and let `u` be the unipotent factor of `r(Φ)`. An element `w` of degree `m`
acts on the Frobenius semisimplification by `r(w) u ^ (-m)`. -/
theorem frobeniusSemisimplification_r [CharZero E] [FiniteDimensional E V]
    {Φ : ClassFieldTheory.WeilGroup K}
    (hΦ : ClassFieldTheory.weilDegree K Φ = Multiplicative.ofAdd 1)
    (w : ClassFieldTheory.WeilGroup K) :
    (D.frobeniusSemisimplification D.finite_image_ker).r w =
      D.r w * ((LinearMap.GeneralLinearGroup.unipotentPart (D.r.toHomUnits Φ) ^
          (-(ClassFieldTheory.weilDegree K w).toAdd) : LinearMap.GeneralLinearGroup E V) :
        Module.End E V) := by
  have hgen (x : Multiplicative ℤ) : x = ClassFieldTheory.weilDegree K Φ ^ x.toAdd :=
    Multiplicative.toAdd.injective (by simp [hΦ])
  refine D.frobeniusSemisimplification_r_of_deg_eq_zpow _ ?_ (hgen _)
  refine le_antisymm (fun x _ ↦ Subgroup.mem_zpowers_iff.2 ⟨x.toAdd, (hgen x).symm⟩)
    ((Subgroup.zpowers_le).2 ⟨Φ, rfl⟩)

end LocalWeilDeligneParameter

end TauCeti
