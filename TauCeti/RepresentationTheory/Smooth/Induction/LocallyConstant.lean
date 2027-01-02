/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.CompactInduction
public import TauCeti.RepresentationTheory.Smooth.LocallyConstant

/-!
# Smooth induction of a trivial representation

Let `H` be a subgroup of a topological group `G` with `G ⧸ H` compact. The representation induced
from the trivial representation of `H` on `M` consists of the smooth functions `φ : G → M` with
`φ(h g) = φ(g)`. It is the translation representation of `G` on the locally constant functions
`f : G ⧸ H → M`: the function `f` corresponds to `φ(g) = f(g⁻¹ H)`.

## Main definitions

* `TauCeti.locallyConstantRepEquivCoind`: the isomorphism of the locally constant functions on
  `G ⧸ H` with the smooth induction of the trivial representation.
-/

public section

noncomputable section

open Representation

namespace TauCeti

variable {R G M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {H : Subgroup G} [CompactSpace (G ⧸ H)]

variable (R M H) in
/-- **Smooth induction of a trivial representation.** If `G ⧸ H` is compact, then the locally
constant functions `f` on `G ⧸ H` with values in `M` correspond to the smooth functions `φ` on `G`
with `φ(h g) = φ(g)` for `h ∈ H`, by `φ(g) = f(g⁻¹ H)`. -/
def locallyConstantRepEquivCoind :
    Representation.Equiv (W := ((trivial R H M).coind H.subtype).smoothVectors.toSubmodule)
      (locallyConstantRep R G (G ⧸ H) M)
      ((trivial R H M).coind H.subtype).smoothVectors.toRepresentation :=
  .mk
    { toFun f := ⟨⟨fun g ↦ f ((g⁻¹ : G) : G ⧸ H), fun h g ↦ by simp⟩,
        mem_smoothVectors_coind_iff.2 <| Subgroup.isOpen_mono (fun k hk ↦
          mem_rightTranslationStabilizer.2 fun g ↦ by
            simpa using congr($(mem_stabilizer.1 hk) ((g⁻¹ : G) : G ⧸ H)))
          (IsSmooth.isOpen_stabilizer (ρ := locallyConstantRep R G (G ⧸ H) M) f)⟩
      invFun φ := ⟨Quotient.lift (fun g ↦ φ.val.val g⁻¹) fun a b hab ↦ by
          have h := φ.val.property ⟨_, QuotientGroup.leftRel_apply.1 hab⟩ b⁻¹
          simpa using h,
        fun s ↦ QuotientGroup.isOpenQuotientMap_mk.isQuotientMap.isOpen_preimage.1
          (isLocallyConstant_coindV_inv_of_mem_smoothVectors φ.property s)⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      left_inv f := LocallyConstant.ext fun x ↦ by
        induction x using QuotientGroup.induction_on with
        | H g => exact congrArg (fun y : G ↦ f y) (inv_inv g)
      right_inv φ := Subtype.ext <| Subtype.ext <| funext fun g ↦
        congrArg φ.val.val (inv_inv g) }
    fun g ↦ LinearMap.ext fun f ↦ Subtype.ext <| Subtype.ext <| funext fun x ↦ by
      refine (locallyConstantRep_apply (R := R) g f ((x⁻¹ : G) : G ⧸ H)).trans ?_
      exact congrArg f (congrArg QuotientGroup.mk (mul_inv_rev x g).symm)

@[simp]
theorem locallyConstantRepEquivCoind_apply_val_val (f : LocallyConstant (G ⧸ H) M) (g : G) :
    (locallyConstantRepEquivCoind R M H f).val.val g = f ((g⁻¹ : G) : G ⧸ H) :=
  (rfl)

@[simp]
theorem locallyConstantRepEquivCoind_symm_apply_mk
    (φ : ((trivial R H M).coind H.subtype).smoothVectors.toSubmodule) (g : G) :
    (locallyConstantRepEquivCoind R M H).symm φ (g : G ⧸ H) = φ.val.val g⁻¹ :=
  (rfl)

end TauCeti
