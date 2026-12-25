/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Subrepresentation
import TauCeti.LinearAlgebra.LinearMap.Ker

/-!
# The quotient by a subrepresentation

Mathlib's `Subrepresentation.quotient` is the representation a subrepresentation `W'` of `ρ`
induces on the quotient `W ⧸ W'`. The quotient map `Subrepresentation.mkQ` is an intertwining map
from `ρ` onto it, the analogue of `Submodule.mkQ`; it is surjective and, with the inclusion
`Subrepresentation.subtype`, forms the short exact sequence `0 → W' → W → W ⧸ W' → 0`.

## The quotient by a subrepresentation with a complement

When a subrepresentation `ρ₁` has a complementary subrepresentation `ρ₂`, the quotient `W ⧸ ρ₁`
is the representation `ρ₂` carries: `Subrepresentation.quotientEquivOfIsCompl` is this
equivalence of representations. Its linear part is `Submodule.quotientEquivOfIsCompl`, and it is
equivariant because its inverse, the restriction of the quotient map to `ρ₂`, is.

This is the representation-level form of the statement that a subrepresentation with a complement
is a direct summand whose cokernel is the complement. It identifies a top graded piece
`F_0 / F_1` of a filtration of a representation with a complement of `F_1`, as for the harmonic
tensors inside the tensor powers of the orthogonal and symplectic standard representations. It sits
beside `Subrepresentation.equivProdOfIsCompl`, the splitting `ρ ≃ ρ₁ × ρ₂` along the same
complement.

## Main definitions

* `Subrepresentation.mkQ`: the quotient map onto the quotient by a subrepresentation, as an
  intertwining map.
* `Subrepresentation.quotientEquivOfIsCompl`: the quotient by a subrepresentation is equivalent to
  any complementary subrepresentation.
* `Subrepresentation.factor`: the map between the quotients by two nested subrepresentations.
* `Representation.IntertwiningMap.equivOfSurjectiveOfKerEq`: two surjective intertwining maps with
  the same kernel have equivalent targets, by the first isomorphism theorem.
-/

public section

namespace Subrepresentation

variable {A G W : Type*} [Ring A] [Monoid G] [AddCommGroup W] [Module A W]
  {ρ : Representation A G W}

/-- **The quotient map onto the quotient by a subrepresentation**, as an intertwining map from `ρ`
to `ρ'.quotient`: the analogue of `Submodule.mkQ`, which is the linear map underlying it. It is
equivariant because `ρ'.quotient` acts on the class of a vector by the class of its image
(`Subrepresentation.quotient_apply_mk`). -/
def mkQ (ρ' : Subrepresentation ρ) : Representation.IntertwiningMap ρ ρ'.quotient where
  toLinearMap := ρ'.toSubmodule.mkQ
  isIntertwining' g := LinearMap.ext fun w ↦ (ρ'.quotient_apply_mk g w).symm

/-- The linear map underlying the quotient map is the submodule quotient map. -/
@[simp]
lemma toLinearMap_mkQ (ρ' : Subrepresentation ρ) : ρ'.mkQ.toLinearMap = ρ'.toSubmodule.mkQ := by
  rfl

/-- The quotient map sends a vector to its class. -/
@[simp]
lemma coe_mkQ (ρ' : Subrepresentation ρ) : ⇑ρ'.mkQ = ρ'.toSubmodule.mkQ := by rfl

/-- The quotient map onto the quotient by a subrepresentation is surjective. -/
theorem mkQ_surjective (ρ' : Subrepresentation ρ) : Function.Surjective ρ'.mkQ := by
  simpa only [coe_mkQ] using ρ'.toSubmodule.mkQ_surjective

/-- The inclusion of a subrepresentation and the quotient map by it are exact: the kernel of the
quotient map is the subrepresentation. -/
theorem exact_subtype_mkQ (ρ' : Subrepresentation ρ) : Function.Exact ρ'.subtype ρ'.mkQ := by
  rw [coe_subtype, coe_mkQ]
  exact LinearMap.exact_subtype_mkQ ρ'.toSubmodule

/-- **The map between quotients by nested subrepresentations**, sending the class of a vector
modulo `ρ₁` to its class modulo `ρ₂`: the analogue of `Submodule.factor`, which is the linear map
underlying it. -/
def factor {ρ₁ ρ₂ : Subrepresentation ρ} (h : ρ₁.toSubmodule ≤ ρ₂.toSubmodule) :
    Representation.IntertwiningMap ρ₁.quotient ρ₂.quotient where
  toLinearMap := Submodule.factor h
  isIntertwining' g := Submodule.linearMap_qext _ <| LinearMap.ext fun w ↦
    (congrArg (Submodule.factor h) (ρ₁.quotient_apply_mk g w)).trans (ρ₂.quotient_apply_mk g w).symm

/-- The linear map underlying `Subrepresentation.factor` is `Submodule.factor`. -/
@[simp]
lemma toLinearMap_factor {ρ₁ ρ₂ : Subrepresentation ρ} (h : ρ₁.toSubmodule ≤ ρ₂.toSubmodule) :
    (factor h).toLinearMap = Submodule.factor h := by
  rfl

/-- `Subrepresentation.factor` sends the class of a vector to its class. -/
@[simp]
lemma factor_mk {ρ₁ ρ₂ : Subrepresentation ρ} (h : ρ₁.toSubmodule ≤ ρ₂.toSubmodule) (w : W) :
    factor h (Submodule.Quotient.mk w) = Submodule.Quotient.mk w := by
  rfl

/-- The map between quotients by nested subrepresentations is surjective. -/
theorem factor_surjective {ρ₁ ρ₂ : Subrepresentation ρ} (h : ρ₁.toSubmodule ≤ ρ₂.toSubmodule) :
    Function.Surjective (factor h) :=
  Submodule.factor_surjective h

/-- **The quotient by a subrepresentation is equivalent to any complement of it.** If `ρ₁` and
`ρ₂` are complementary subrepresentations of `ρ`, the representation `ρ₁.quotient` on `W ⧸ ρ₁` is
equivalent to the representation `ρ₂` carries. The linear isomorphism is
`Submodule.quotientEquivOfIsCompl`, whose inverse is the quotient map restricted to `ρ₂`. -/
noncomputable def quotientEquivOfIsCompl {ρ₁ ρ₂ : Subrepresentation ρ} (h : IsCompl ρ₁ ρ₂) :
    ρ₁.quotient.Equiv ρ₂.toRepresentation :=
  (Representation.Equiv.mk
    (Submodule.quotientEquivOfIsCompl ρ₁.toSubmodule ρ₂.toSubmodule
      (isCompl_toSubmodule.mpr h)).symm
    fun _ => LinearMap.ext fun _ => rfl).symm

/-- The equivalence is the linear isomorphism `Submodule.quotientEquivOfIsCompl` of the carriers:
it sends the class of a vector to its component along `ρ₂`. -/
@[simp]
theorem quotientEquivOfIsCompl_apply {ρ₁ ρ₂ : Subrepresentation ρ} (h : IsCompl ρ₁ ρ₂)
    (x : W ⧸ ρ₁.toSubmodule) :
    quotientEquivOfIsCompl h x =
      Submodule.quotientEquivOfIsCompl ρ₁.toSubmodule ρ₂.toSubmodule
        (isCompl_toSubmodule.mpr h) x :=
  -- `(rfl)`, not `rfl`: the body of `quotientEquivOfIsCompl` is not `@[expose]`d, so this must not
  -- be inferred `@[defeq]`.
  (rfl)

/-- The inverse of the equivalence sends a vector of `ρ₂` to its class in the quotient. -/
@[simp]
theorem quotientEquivOfIsCompl_symm_apply {ρ₁ ρ₂ : Subrepresentation ρ} (h : IsCompl ρ₁ ρ₂)
    (v : ρ₂.toSubmodule) :
    (quotientEquivOfIsCompl h).symm v = Submodule.Quotient.mk (v : W) :=
  -- `(rfl)`, not `rfl`: the body of `quotientEquivOfIsCompl` is not `@[expose]`d, so this must not
  -- be inferred `@[defeq]`.
  (rfl)

/-- The class of a vector of `ρ₂` goes back to that vector. -/
theorem quotientEquivOfIsCompl_apply_mk_right {ρ₁ ρ₂ : Subrepresentation ρ} (h : IsCompl ρ₁ ρ₂)
    (v : ρ₂.toSubmodule) :
    quotientEquivOfIsCompl h (Submodule.Quotient.mk (v : W)) = v := by
  rw [← quotientEquivOfIsCompl_symm_apply h, Representation.Equiv.apply_symm_apply]

/-- A vector differs from the component along `ρ₂` of its class by a vector of `ρ₁`. -/
theorem sub_quotientEquivOfIsCompl_apply_mk_mem {ρ₁ ρ₂ : Subrepresentation ρ} (h : IsCompl ρ₁ ρ₂)
    (x : W) :
    x - (quotientEquivOfIsCompl h (Submodule.Quotient.mk x) : W) ∈ ρ₁ := by
  rw [← mem_toSubmodule, ← Submodule.Quotient.eq, ← quotientEquivOfIsCompl_symm_apply h,
    Representation.Equiv.symm_apply_apply]

end Subrepresentation

namespace Representation.IntertwiningMap

variable {A G V W W' : Type*} [Ring A] [Monoid G] [AddCommGroup V] [Module A V]
  [AddCommGroup W] [Module A W] [AddCommGroup W'] [Module A W'] {ρ : Representation A G V}
  {σ : Representation A G W} {τ : Representation A G W'}

/-- **Surjective intertwining maps with the same kernel have equivalent targets.** For surjective
`f : ρ → σ` and `g : ρ → τ` with `ker f = ker g`, the map `f v ↦ g v` is an equivalence of
representations: its linear part is `LinearMap.equivOfSurjectiveOfKerEq`, both targets being the
quotient of `ρ` by the common kernel. -/
noncomputable def equivOfSurjectiveOfKerEq (f : ρ.IntertwiningMap σ) (g : ρ.IntertwiningMap τ)
    (hf : Function.Surjective f) (hg : Function.Surjective g) (h : f.ker = g.ker) : σ.Equiv τ :=
  Representation.Equiv.mk (f.toLinearMap.equivOfSurjectiveOfKerEq g.toLinearMap hf hg
      (congrArg Subrepresentation.toSubmodule h)) fun x ↦ LinearMap.ext fun w ↦ by
    obtain ⟨v, rfl⟩ := hf w
    have he (v : V) := LinearMap.equivOfSurjectiveOfKerEq_apply f.toLinearMap g.toLinearMap hf hg
      (congrArg Subrepresentation.toSubmodule h) v
    simp only [IntertwiningMap.toLinearMap_apply] at he
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [← f.isIntertwining, he, he, g.isIntertwining]

/-- The equivalence `equivOfSurjectiveOfKerEq f g hf hg h` sends `f v` to `g v`. -/
@[simp]
theorem equivOfSurjectiveOfKerEq_apply (f : ρ.IntertwiningMap σ) (g : ρ.IntertwiningMap τ)
    (hf : Function.Surjective f) (hg : Function.Surjective g) (h : f.ker = g.ker) (v : V) :
    equivOfSurjectiveOfKerEq f g hf hg h (f v) = g v :=
  -- The underlying linear equivalence is `LinearMap.equivOfSurjectiveOfKerEq`.
  LinearMap.equivOfSurjectiveOfKerEq_apply f.toLinearMap g.toLinearMap hf hg
    (congrArg Subrepresentation.toSubmodule h) v

/-- The inverse of `equivOfSurjectiveOfKerEq f g hf hg h` sends `g v` to `f v`. -/
@[simp]
theorem equivOfSurjectiveOfKerEq_symm_apply (f : ρ.IntertwiningMap σ) (g : ρ.IntertwiningMap τ)
    (hf : Function.Surjective f) (hg : Function.Surjective g) (h : f.ker = g.ker) (v : V) :
    (equivOfSurjectiveOfKerEq f g hf hg h).symm (g v) = f v := by
  rw [← equivOfSurjectiveOfKerEq_apply f g hf hg h v, Equiv.symm_apply_apply]

end Representation.IntertwiningMap
