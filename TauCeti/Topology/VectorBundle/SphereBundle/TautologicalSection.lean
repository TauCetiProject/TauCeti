/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.SphereBundle.Basic
import TauCeti.Topology.FiberBundle.Pullback

/-!
# The tautological unit section over the sphere bundle

Let `E → B` be a bundle with normed fibres and `p : S(E) → B` the projection of its unit sphere
bundle. The pullback `p^* E` has a tautological section, whose value at `v ∈ S(E)` is `v` itself, as
a vector of the fibre `E_{p v}`. It is continuous and has norm one, so after pulling back to `S(E)`
the bundle splits off a trivial line.

## Main definitions

* `TauCeti.sphereBundleTautologicalSection`: the tautological section of `p^* E`.

## Main results

* `TauCeti.pullbackLift_sphereBundleTautologicalSection`: its lift to the total space of `E` is the
  inclusion `S(E) → E`.
* `TauCeti.norm_sphereBundleTautologicalSection`: it has norm one.
* `TauCeti.continuous_sphereBundleTautologicalSection`: it is continuous.

## References

* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §9 and §14.
-/

public section

open Bundle

namespace TauCeti

variable {B : Type*} [TopologicalSpace B] (F : Type*) [NormedAddCommGroup F] (E : B → Type*)
  [TopologicalSpace (TotalSpace F E)] [∀ b, NormedAddCommGroup (E b)] [FiberBundle F E]

/-- The tautological section of the pullback of `E` to its unit sphere bundle `S(E)`: its value at
`v` is the vector `v`, in the fibre of `E` over the base point `sphereBundleProj F E v` of `v`. -/
def sphereBundleTautologicalSection (v : sphereBundle F E) :
    ((sphereBundleProj F E : sphereBundle F E → B) *ᵖ E) v :=
  cast (congrArg E (sphereBundleProj_apply F E v).symm) v.val.snd

/-- The lift of the tautological section to the total space of `E` is the inclusion of `S(E)`. -/
@[simp]
theorem pullbackLift_sphereBundleTautologicalSection (v : sphereBundle F E) :
    Bundle.Pullback.lift (sphereBundleProj F E : sphereBundle F E → B)
      (TotalSpace.mk' F v (sphereBundleTautologicalSection F E v)) = v.val :=
  TotalSpace.mk_cast (sphereBundleProj_apply F E v).symm v.val.snd

/-- The tautological section has norm one. -/
@[simp]
theorem norm_sphereBundleTautologicalSection (v : sphereBundle F E) :
    ‖sphereBundleTautologicalSection F E v‖ = 1 :=
  (congrArg (fun w : TotalSpace F E ↦ ‖w.snd‖)
    (pullbackLift_sphereBundleTautologicalSection F E v)).trans (mem_sphereBundle.1 v.property)

/-- The tautological section is continuous. -/
theorem continuous_sphereBundleTautologicalSection :
    Continuous fun v : sphereBundle F E ↦
      TotalSpace.mk' F (E := (sphereBundleProj F E : sphereBundle F E → B) *ᵖ E) v
        (sphereBundleTautologicalSection F E v) :=
  Bundle.Pullback.continuous_iff.2 ⟨continuous_id, continuous_subtypeVal.congr fun v ↦
    (pullbackLift_sphereBundleTautologicalSection F E v).symm⟩

end TauCeti
