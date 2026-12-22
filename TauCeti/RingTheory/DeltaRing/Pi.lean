/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DeltaRing.Basic

/-!
# Products of families of `δ`-rings

Products of `δ`-rings are computed on the underlying rings (Bhatt and Scholze, *Prisms and
prismatic cohomology*, Remark 2.7). For a family `A i` of `δ`-rings, the product `∀ i, A i`
carries the coordinatewise `δ`-structure, the evaluations are `δ`-maps, and a family of `δ`-maps
into the `A i` is a `δ`-map into the product. The binary case is
`TauCeti.DeltaRing.instDeltaRingProd`.

## Main definitions

* `TauCeti.DeltaRing.instDeltaRingPi`: the coordinatewise `δ`-structure on `∀ i, A i`.

## Main results

* `TauCeti.DeltaRing.pi_delta_apply`, `TauCeti.DeltaRing.pi_frobenius_apply`: `δ` and the
  Frobenius lift of `∀ i, A i` are coordinatewise.
* `TauCeti.DeltaRing.isDeltaMap_evalRingHom`, `TauCeti.DeltaRing.IsDeltaMap.pi`,
  `TauCeti.DeltaRing.isDeltaMap_pi_iff`: the universal property of the product.

## References

* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, Ann. of Math. 196 (2022),
  Remark 2.7.
-/

public section

namespace TauCeti.DeltaRing

variable {p : ℕ} {ι : Type*} {A : ι → Type*} [∀ i, CommRing (A i)] [∀ i, DeltaRing p (A i)]
  {C : Type*} [CommRing C]

/-- The coordinatewise `δ`-structure on the product of a family of `δ`-rings. -/
instance instDeltaRingPi : DeltaRing p (∀ i, A i) where
  delta x i := delta p (x i)
  delta_zero := funext fun _ ↦ delta_zero
  delta_one := funext fun _ ↦ delta_one
  delta_add x y := funext fun i ↦ by simp [delta_add, addCorrection_def, Finset.sum_apply]
  delta_mul x y := funext fun i ↦ by simp [delta_mul]

/-- `δ` on `∀ i, A i` is computed coordinatewise. -/
@[simp]
theorem pi_delta_apply (x : ∀ i, A i) (i : ι) : delta p x i = delta p (x i) :=
  (rfl)

/-- The Frobenius lift of `∀ i, A i` is computed coordinatewise. -/
@[simp]
theorem pi_frobenius_apply [Fact p.Prime] (x : ∀ i, A i) (i : ι) :
    frobenius p (∀ i, A i) x i = frobenius p (A i) (x i) := by
  simp [frobenius_apply]

/-- The evaluation `∀ i, A i → A i` is a `δ`-map. -/
@[simp]
theorem isDeltaMap_evalRingHom (i : ι) : IsDeltaMap p (Pi.evalRingHom A i) :=
  ⟨fun _ ↦ rfl⟩

/-- A family of `δ`-maps `C → A i` is a `δ`-map `C → ∀ i, A i`. -/
theorem IsDeltaMap.pi [DeltaRing p C] {f : ∀ i, C →+* A i} (hf : ∀ i, IsDeltaMap p (f i)) :
    IsDeltaMap p (RingHom.pi f) :=
  ⟨fun x ↦ funext fun i ↦ (hf i).map_delta x⟩

/-- A ring map `C → ∀ i, A i` is a `δ`-map exactly when each of its components is. -/
@[simp]
theorem isDeltaMap_pi_iff [DeltaRing p C] {f : ∀ i, C →+* A i} :
    IsDeltaMap p (RingHom.pi f) ↔ ∀ i, IsDeltaMap p (f i) :=
  ⟨fun h i ↦ (isDeltaMap_evalRingHom i).comp h, IsDeltaMap.pi⟩

end TauCeti.DeltaRing
