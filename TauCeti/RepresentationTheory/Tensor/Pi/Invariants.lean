/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Invariants
public import TauCeti.RepresentationTheory.Tensor.Pi.External
import TauCeti.Algebra.Group.Subgroup.Pi
import TauCeti.LinearAlgebra.PiTensorProduct.Dual
import TauCeti.LinearAlgebra.PiTensorProduct.Map
import TauCeti.LinearAlgebra.PiTensorProduct.Slot.Basic
import TauCeti.RepresentationTheory.Intertwining
import TauCeti.RepresentationTheory.Invariants

/-!
# Invariants of external tensor products

For a finite family of representations `ρ i` of groups `G i` on vector spaces `V i`, the invariants
of `∏ i, G i` in the external tensor product `⨂ i, V i` are the tensor product of the invariants of
the factors (`Representation.invariants_piExternalTensor`). The vector spaces may be
infinite-dimensional, and nothing is assumed about the groups or the characteristic.

The proof contracts an invariant tensor with linear functionals in all slots but one. The result is
an invariant vector of the remaining factor, and contractions detect whether a tensor lies in the
tensor product of given subspaces (`TauCeti.PiTensorProduct.mem_range_map_subtype_iff`).

## Main results

* `Representation.invariants_piExternalTensor`: the invariants of an external tensor product.
* `Representation.piTensorProductInvariantsEquiv`: the same as a linear equivalence.
* `Representation.invariants_piExternalTensor_ne_bot_iff`: an external tensor product of
  representations over a field has nonzero invariants exactly when each factor does;
  `Representation.invariants_piExternalTensor_eq_bot_iff` is the negation.
* `Representation.Equiv.invariants_comp_piMap_ne_bot_iff`: a representation which is equivalent to
  an external tensor product over a field has a nonzero vector fixed by a product of groups `H i`,
  acting through homomorphisms `H i →* G i`, exactly when each factor has one fixed by `H i`.
* `Representation.Equiv.invariants_comp_subtype_pi_ne_bot_iff`: the same for the product of
  subgroups `H i` of `G i`. For hyperspecial subgroups this is the criterion for spherical
  representations.
-/

public section

noncomputable section

open scoped TensorProduct

variable {ι : Type*} [Finite ι] {k : Type*} [Field k] {V : ι → Type*} [∀ i, AddCommGroup (V i)]
  [∀ i, Module k (V i)]

namespace Representation

open PiTensorProduct TauCeti.PiTensorProduct

variable {G : ι → Type*} [∀ i, Group (G i)] (ρ : ∀ i, Representation k (G i) (V i))

/-- **The invariants of an external tensor product** of a finite family of representations over a
field are the tensor product of the invariants of the factors. -/
theorem invariants_piExternalTensor : (piExternalTensor ρ).invariants =
    LinearMap.range (PiTensorProduct.map fun i ↦ (ρ i).invariants.subtype) := by
  classical
  have := Fintype.ofFinite ι
  refine le_antisymm (fun x hx ↦ ?_) ?_
  · -- The contractions of an invariant tensor are invariant vectors of the factors.
    refine mem_range_map_subtype_iff.2 fun j φ g ↦ ?_
    rw [← contractExcept_map_update, ← piExternalTensor_mulSingle, hx (Pi.mulSingle j g)]
  · rintro _ ⟨y, rfl⟩ g
    rw [piExternalTensor_apply, ← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
    congr 2
    funext i
    ext v
    exact v.property (g i)

/-- **The invariants of an external tensor product**, as a linear equivalence from the tensor
product of the invariants of the factors. -/
def piTensorProductInvariantsEquiv :
    (⨂[k] i, (ρ i).invariants) ≃ₗ[k] (piExternalTensor ρ).invariants :=
  (LinearEquiv.ofInjective (PiTensorProduct.map fun i ↦ (ρ i).invariants.subtype) (by
    choose q hq using fun i ↦ (ρ i).invariants.subtype.exists_leftInverse_of_injective
      (ρ i).invariants.ker_subtype
    exact Function.LeftInverse.injective <|
      TauCeti.PiTensorProduct.map_map_of_leftInverse fun i ↦ LinearMap.congr_fun (hq i))).trans
    (LinearEquiv.ofEq _ _ (invariants_piExternalTensor ρ).symm)

/-- The equivalence is the tensor product of the inclusions of the invariants. -/
@[simp]
theorem coe_piTensorProductInvariantsEquiv (x : ⨂[k] i, (ρ i).invariants) :
    (piTensorProductInvariantsEquiv ρ x : ⨂[k] i, V i) =
      PiTensorProduct.map (fun i ↦ (ρ i).invariants.subtype) x :=
  (rfl)

/-- An external tensor product of a finite family of representations over a field has a nonzero
invariant vector exactly when each factor has one. -/
theorem invariants_piExternalTensor_ne_bot_iff :
    (piExternalTensor ρ).invariants ≠ ⊥ ↔ ∀ i, (ρ i).invariants ≠ ⊥ := by
  simp only [← Submodule.nontrivial_iff_ne_bot, ← PiTensorProduct.nontrivial_iff (R := k),
    (piTensorProductInvariantsEquiv ρ).toEquiv.nontrivial_congr]

/-- An external tensor product of a finite family of representations over a field has no nonzero
invariant vector exactly when some factor has none. -/
@[simp]
theorem invariants_piExternalTensor_eq_bot_iff :
    (piExternalTensor ρ).invariants = ⊥ ↔ ∃ i, (ρ i).invariants = ⊥ := by
  simpa using (invariants_piExternalTensor_ne_bot_iff ρ).not

/-- **Fixed vectors are tested on the tensor factors.** Let `τ` be equivalent to the external tensor
product of a finite family of representations `σ i` of monoids `M i` over a field, and let groups
`G i` act through homomorphisms `φ i : G i →* M i`. Then `τ` has a nonzero vector fixed by
`∏ i, G i` exactly when each `σ i` has a nonzero vector fixed by `G i`. For the inclusions of
subgroups see `Representation.Equiv.invariants_comp_subtype_pi_ne_bot_iff`. -/
theorem Equiv.invariants_comp_piMap_ne_bot_iff {M : ι → Type*} [∀ i, Monoid (M i)] {W : Type*}
    [AddCommGroup W] [Module k W] {τ : Representation k (∀ i, M i) W}
    {σ : ∀ i, Representation k (M i) (V i)} (e : τ.Equiv (Representation.piExternalTensor σ))
    (φ : ∀ i, G i →* M i) :
    invariants (τ.comp (MonoidHom.piMap φ)) ≠ ⊥ ↔ ∀ i, invariants ((σ i).comp (φ i)) ≠ ⊥ := by
  have e' := (e.res (MonoidHom.piMap φ)).invariantsLinearEquiv
  rw [← invariants_piExternalTensor_ne_bot_iff, ← piExternalTensor_comp_piMap,
    ← Submodule.nontrivial_iff_ne_bot, ← Submodule.nontrivial_iff_ne_bot,
    e'.toEquiv.nontrivial_congr]

/-- **Vectors fixed by a product of subgroups are tested on the tensor factors.** Let `τ` be
equivalent to the external tensor product of a finite family of representations `σ i` of groups
`G i` over a field. Then `τ` has a nonzero vector fixed by the product of subgroups `H i` of `G i`
exactly when each `σ i` has a nonzero vector fixed by `H i`. If the `H i` are hyperspecial, this
says that `τ` is spherical exactly when each `σ i` is. -/
theorem Equiv.invariants_comp_subtype_pi_ne_bot_iff {W : Type*} [AddCommGroup W] [Module k W]
    {τ : Representation k (∀ i, G i) W} {σ : ∀ i, Representation k (G i) (V i)}
    (e : τ.Equiv (Representation.piExternalTensor σ)) (H : ∀ i, Subgroup (G i)) :
    invariants (τ.comp (Subgroup.pi Set.univ H).subtype) ≠ ⊥ ↔
      ∀ i, invariants ((σ i).comp (H i).subtype) ≠ ⊥ := by
  have h : (τ.comp (Subgroup.pi Set.univ H).subtype).comp (Subgroup.piEquiv H).symm.toMonoidHom =
      τ.comp (MonoidHom.piMap fun i ↦ (H i).subtype) :=
    MonoidHom.ext fun x ↦ by
      simp only [MonoidHom.comp_apply]
      congr 1
      ext i
      simp
  rw [← e.invariants_comp_piMap_ne_bot_iff, ← h,
    invariants_comp_of_surjective _ (Subgroup.piEquiv H).symm.toMonoidHom
      (Subgroup.piEquiv H).symm.surjective]

end Representation
