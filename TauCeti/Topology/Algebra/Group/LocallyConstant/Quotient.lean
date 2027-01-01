/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.LocallyConstant.Basic
public import TauCeti.GroupTheory.QuotientGroup.LiftPeriodic
import TauCeti.Topology.LocallyConstant.Basic
import TauCeti.Topology.LocallyConstant.CompactSupport

/-!
# Locally constant functions on a coset space

Let `H` be a subgroup of a topological group `G`. A locally constant function on `G` which is
invariant under right multiplication by `H` descends to a locally constant function on `G ⧸ H`. The
support of the induced function is the image of the support, so the induced function has compact
support exactly when `f` has compact support modulo `H`.

## Main definitions

* `LocallyConstant.liftQuotient f hf`: the locally constant function on `G ⧸ H` induced by `f`.

## Main results

* `LocallyConstant.support_liftQuotient`: its support is the image of the support of `f`.
* `LocallyConstant.hasCompactSupport_liftQuotient_iff`: it has compact support exactly when the
  image of the support of `f` in `G ⧸ H` is compact.
-/

public section

open Function

namespace LocallyConstant

variable {G M : Type*} [Group G] [TopologicalSpace G] {H : Subgroup G}

/-- The locally constant function on `G ⧸ H` induced by a locally constant function on `G` that is
invariant under right multiplication by `H`. -/
def liftQuotient (f : LocallyConstant G M) (hf : ∀ a, ∀ v ∈ H, f (a * v) = f a) :
    LocallyConstant (G ⧸ H) M :=
  ⟨QuotientGroup.liftPeriodic H f hf,
    (QuotientGroup.isQuotientMap_mk H).isLocallyConstant_comp_iff.1
      (by rw [QuotientGroup.liftPeriodic_comp_mk]; exact f.isLocallyConstant)⟩

@[simp]
theorem liftQuotient_mk (f : LocallyConstant G M) (hf : ∀ a, ∀ v ∈ H, f (a * v) = f a) (g : G) :
    f.liftQuotient hf (g : G ⧸ H) = f g :=
  QuotientGroup.liftPeriodic_mk H f hf g

/-- The function induced by `f` is the only locally constant function on `G ⧸ H` whose pullback to
`G` is `f`. -/
theorem eq_liftQuotient_iff {f : LocallyConstant G M} (hf : ∀ a, ∀ v ∈ H, f (a * v) = f a)
    {F : LocallyConstant (G ⧸ H) M} : F = f.liftQuotient hf ↔ ∀ g : G, F (g : G ⧸ H) = f g := by
  rw [LocallyConstant.ext_iff, QuotientGroup.mk_surjective.forall]
  simp

variable [Zero M]

/-- The support of the function on `G ⧸ H` induced by `f` is the image of the support of `f`. -/
theorem support_liftQuotient (f : LocallyConstant G M) (hf : ∀ a, ∀ v ∈ H, f (a * v) = f a) :
    support (f.liftQuotient hf) = ((↑) : G → G ⧸ H) '' support f := by
  rw [← Set.image_preimage_eq (support (f.liftQuotient hf)) QuotientGroup.mk_surjective]
  congr 1
  ext g
  simp

/-- The induced function on `G ⧸ H` has compact support exactly when `f` has compact support modulo
`H`. -/
theorem hasCompactSupport_liftQuotient_iff (f : LocallyConstant G M)
    (hf : ∀ a, ∀ v ∈ H, f (a * v) = f a) :
    HasCompactSupport (f.liftQuotient hf) ↔ IsCompact (((↑) : G → G ⧸ H) '' support f) := by
  rw [hasCompactSupport_iff_isCompact_support, support_liftQuotient]

end LocallyConstant
