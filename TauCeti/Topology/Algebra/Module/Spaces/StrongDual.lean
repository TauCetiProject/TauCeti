/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
public import Mathlib.Topology.Algebra.Module.TransferInstance

/-!
# Dual identifications and strong biduals

Given topological linear isomorphisms `a : StrongDual 𝕜 E ≃L[𝕜] F` and
`b : E ≃L[𝕜] StrongDual 𝕜 F`, `ContinuousLinearEquiv.bidualEquivOfDualEquiv` constructs the
topological linear isomorphism `b.trans (a.symm.arrowCongr (.refl 𝕜 𝕜))` from `E` onto its
strong bidual. When `a` and `b` are compatible with evaluation (`b x (a ℓ) = ℓ x`), this map
agrees with canonical evaluation `ContinuousLinearMap.applyₗ 𝕜 (RingHom.id 𝕜)`; swapping `a`
and `b` via `bidualEquivOfDualEquiv b.symm a.symm` yields the corresponding strong-bidual
equivalence on `F` (`ContinuousLinearEquiv.trans_bidualEquivOfDualEquiv`).

The strong dual of a finite product is the product of the strong duals
(`StrongDual.piEquiv`). Consequently an identification `A` of the strong dual of `V` with
families of functionals on spaces `E i` dualizes to an identification `A.bidualPi` of the strong
bidual of `V` with families of bidual vectors of the `E i`, under which a bidual functional pairs
with a functional as the sum of the pairings of their coordinates
(`ContinuousLinearEquiv.sum_bidualPi_apply`).

## Main declarations

* `ContinuousLinearEquiv.bidualEquivOfDualEquiv`,
  `ContinuousLinearEquiv.bidualEquivOfDualEquiv_eq_trans`: strong-bidual isomorphism on `E` from
  a dual identification `(StrongDual 𝕜 E ≃L[𝕜] F, E ≃L[𝕜] StrongDual 𝕜 F)`, and its
  factorization.
* `ContinuousLinearEquiv.bidualEquivOfDualEquiv_apply_apply`,
  `ContinuousLinearEquiv.toLinearMap_bidualEquivOfDualEquiv`: identification with canonical
  evaluation `ContinuousLinearMap.applyₗ 𝕜 (RingHom.id 𝕜)` when `b x (a ℓ) = ℓ x`.
* `ContinuousLinearEquiv.trans_bidualEquivOfDualEquiv`: compatibility of `a` composed with
  `bidualEquivOfDualEquiv b.symm a.symm` against `b.arrowCongr (.refl 𝕜 𝕜)`.
* `StrongDual.piEquiv`: the strong dual of a finite product is the product of the strong duals.
* `ContinuousLinearEquiv.bidualPi`: coordinates of a strong dual by families of functionals
  induce coordinates of the strong bidual by families of bidual vectors.
-/

public section

namespace StrongDual

section Pi

variable {𝕜 ι : Type*} [NormedField 𝕜] [Fintype ι] [DecidableEq ι]
  {E : ι → Type*} [∀ i, AddCommGroup (E i)] [∀ i, Module 𝕜 (E i)] [∀ i, TopologicalSpace (E i)]

variable (𝕜 E) in
/-- The strong dual of a finite product of topological modules is the product of their strong
duals: a functional corresponds to the family of its restrictions to the factors. -/
noncomputable def piEquiv : StrongDual 𝕜 (∀ i, E i) ≃L[𝕜] ∀ i, StrongDual 𝕜 (E i) :=
  .ofContinuousLinearMap
    (.pi fun i ↦ .precomp 𝕜 (.single 𝕜 E i))
    (∑ i, (ContinuousLinearMap.precomp 𝕜 (.proj i)).comp (.proj i))
    (by
      ext g i x
      simpa using Finset.sum_eq_single (f := fun j ↦ g j (Pi.single i x j)) i
        (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj]) (by simp))
    (by
      ext f x
      simp [← map_sum, Finset.univ_sum_single])

/-- The `i`-th component of a functional on a product is its restriction to the `i`-th factor. -/
@[simp]
theorem piEquiv_apply (f : StrongDual 𝕜 (∀ i, E i)) (i : ι) (x : E i) :
    piEquiv 𝕜 E f i x = f (Pi.single i x) :=
  (rfl)

/-- A family of functionals acts on a product by the sum of the coordinate pairings. -/
@[simp]
theorem piEquiv_symm_apply (g : ∀ i, StrongDual 𝕜 (E i)) (x : ∀ i, E i) :
    (piEquiv 𝕜 E).symm g x = ∑ i, g i (x i) := by
  simp [piEquiv]

end Pi

end StrongDual

namespace ContinuousLinearEquiv

section DualReflexivity

variable {𝕜 E F : Type*} [NormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]

/-- Given topological linear isomorphisms `a : StrongDual 𝕜 E ≃L[𝕜] F` and
`b : E ≃L[𝕜] StrongDual 𝕜 F`, constructs the topological linear isomorphism
`b.trans (a.symm.arrowCongr (.refl 𝕜 𝕜)) : E ≃L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E)`. When
`b x (a ℓ) = ℓ x`, this agrees with canonical evaluation
`ContinuousLinearMap.applyₗ 𝕜 (RingHom.id 𝕜)`. -/
def bidualEquivOfDualEquiv (a : StrongDual 𝕜 E ≃L[𝕜] F) (b : E ≃L[𝕜] StrongDual 𝕜 F) :
    E ≃L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E) :=
  b.trans (a.symm.arrowCongr (ContinuousLinearEquiv.refl 𝕜 𝕜))

@[simp]
theorem bidualEquivOfDualEquiv_apply_apply (a : StrongDual 𝕜 E ≃L[𝕜] F)
    (b : E ≃L[𝕜] StrongDual 𝕜 F) (h : ∀ (x : E) (ℓ : StrongDual 𝕜 E), b x (a ℓ) = ℓ x)
    (x : E) (ℓ : StrongDual 𝕜 E) :
    bidualEquivOfDualEquiv a b x ℓ = ℓ x := by
  simpa [bidualEquivOfDualEquiv] using h x ℓ

@[simp]
theorem toLinearMap_bidualEquivOfDualEquiv
    (a : StrongDual 𝕜 E ≃L[𝕜] F)
    (b : E ≃L[𝕜] StrongDual 𝕜 F) (h : ∀ (x : E) (ℓ : StrongDual 𝕜 E), b x (a ℓ) = ℓ x) :
    letI : ContinuousSMul 𝕜 E := b.continuousSMul
    (bidualEquivOfDualEquiv a b).toLinearMap = ContinuousLinearMap.applyₗ 𝕜 (RingHom.id 𝕜) := by
  let : ContinuousSMul 𝕜 E := b.continuousSMul
  ext x ℓ
  exact bidualEquivOfDualEquiv_apply_apply a b h x ℓ

/-- `bidualEquivOfDualEquiv a b` factors as `b` followed by `a.symm.arrowCongr (.refl 𝕜 𝕜)`. -/
theorem bidualEquivOfDualEquiv_eq_trans (a : StrongDual 𝕜 E ≃L[𝕜] F)
    (b : E ≃L[𝕜] StrongDual 𝕜 F) :
    bidualEquivOfDualEquiv a b =
      b.trans (a.symm.arrowCongr (ContinuousLinearEquiv.refl 𝕜 𝕜)) := by
  rw [bidualEquivOfDualEquiv]

/-- Composing `a : StrongDual 𝕜 E ≃L[𝕜] F` with `bidualEquivOfDualEquiv b.symm a.symm` agrees
with `b.arrowCongr (.refl 𝕜 𝕜)`. -/
theorem trans_bidualEquivOfDualEquiv
    (a : StrongDual 𝕜 E ≃L[𝕜] F) (b : E ≃L[𝕜] StrongDual 𝕜 F) :
    a.trans (bidualEquivOfDualEquiv b.symm a.symm) =
      b.arrowCongr (ContinuousLinearEquiv.refl 𝕜 𝕜) := by
  ext ℓ Ξ
  simp [bidualEquivOfDualEquiv_eq_trans]

end DualReflexivity

section Pi

variable {𝕜 ι V : Type*} [NormedField 𝕜] [Fintype ι] [DecidableEq ι]
  [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V] {E : ι → Type*} [∀ i, AddCommGroup (E i)]
  [∀ i, Module 𝕜 (E i)] [∀ i, TopologicalSpace (E i)]

/-- Coordinates `A` of the dual of `V` by families of functionals on the spaces `E i` induce
coordinates of the bidual of `V` by families of bidual vectors: the `i`-th coordinate of a
bidual functional `Φ` evaluates `Φ` on the functionals whose coordinates vanish off `i`. -/
noncomputable def bidualPi (A : StrongDual 𝕜 V ≃L[𝕜] ∀ i, StrongDual 𝕜 (E i)) :
    StrongDual 𝕜 (StrongDual 𝕜 V) ≃L[𝕜] ∀ i, StrongDual 𝕜 (StrongDual 𝕜 (E i)) :=
  (A.arrowCongr (.refl 𝕜 𝕜)).trans (StrongDual.piEquiv 𝕜 fun i ↦ StrongDual 𝕜 (E i))

/-- A bidual coordinate evaluates the bidual functional on a functional with a single nonzero
coordinate. -/
@[simp]
theorem bidualPi_apply (A : StrongDual 𝕜 V ≃L[𝕜] ∀ i, StrongDual 𝕜 (E i))
    (Φ : StrongDual 𝕜 (StrongDual 𝕜 V)) (i : ι) (f : StrongDual 𝕜 (E i)) :
    A.bidualPi Φ i f = Φ (A.symm (Pi.single i f)) := by
  simp [bidualPi]

/-- A family of bidual vectors acts on a functional through the coordinates of the functional. -/
@[simp]
theorem bidualPi_symm_apply (A : StrongDual 𝕜 V ≃L[𝕜] ∀ i, StrongDual 𝕜 (E i))
    (w : ∀ i, StrongDual 𝕜 (StrongDual 𝕜 (E i))) (L : StrongDual 𝕜 V) :
    A.bidualPi.symm w L = ∑ i, w i (A L i) := by
  simp [bidualPi]

/-- A bidual functional pairs with a functional as the sum of the pairings of their
coordinates. -/
theorem sum_bidualPi_apply (A : StrongDual 𝕜 V ≃L[𝕜] ∀ i, StrongDual 𝕜 (E i))
    (Φ : StrongDual 𝕜 (StrongDual 𝕜 V)) (L : StrongDual 𝕜 V) :
    ∑ i, A.bidualPi Φ i (A L i) = Φ L := by
  rw [← bidualPi_symm_apply, symm_apply_apply]

end Pi

end ContinuousLinearEquiv
