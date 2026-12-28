/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Covering.Quotient
public import TauCeti.Topology.Covering.Pullback

/-!
# Base change of quotient covering maps

Let a group `G` act on `E`, let `q : E → Y` be the quotient covering map of the action
(`IsQuotientCoveringMap`), and let `f : X → Y` be continuous. Then `G` acts on the fibre product
`X ×_Y E` through the second factor (`IsQuotientCoveringMap.pullbackMulAction`), and the projection
`X ×_Y E → X` is the quotient covering map of this action (`IsQuotientCoveringMap.pullback_fst`).
In other words, the pullback of a principal `G`-bundle with discrete structure group is again one;
for the underlying covering map this is `IsCoveringMap.pullback_fst`.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 1.3.
-/

public section

open Function Topology

namespace IsQuotientCoveringMap

variable {X Y E G : Type*} [TopologicalSpace Y] [TopologicalSpace E]
  [Group G] [MulAction G E] {f : X → Y} {q : E → Y}

variable (f) in
/-- The action of `G` on the fibre product `X ×_Y E` of a map `f : X → Y` and a quotient covering
map `q : E → Y` for `G`, through the second factor. It is not an instance, since it depends on the
proof that `q` is invariant. -/
abbrev pullbackMulAction (hq : IsQuotientCoveringMap q G) : MulAction G (f.Pullback q) where
  smul g x := ⟨(x.fst, g • x.snd), x.property.trans (hq.map_smul g).symm⟩
  one_smul x := Subtype.ext (Prod.ext rfl (one_smul G x.snd))
  mul_smul g h x := Subtype.ext (Prod.ext rfl (mul_smul g h x.snd))

@[simp]
theorem fst_pullback_smul (hq : IsQuotientCoveringMap q G) (g : G) (x : f.Pullback q) :
    letI := hq.pullbackMulAction f
    (g • x).fst = x.fst :=
  rfl

@[simp]
theorem snd_pullback_smul (hq : IsQuotientCoveringMap q G) (g : G) (x : f.Pullback q) :
    letI := hq.pullbackMulAction f
    (g • x).snd = g • x.snd :=
  rfl

/-- **The base change of a quotient covering map is a quotient covering map**: for a quotient
covering map `q : E → Y` of an action of `G` and a continuous map `f : X → Y`, the projection
`X ×_Y E → X` is the quotient covering map of the action of `G` on the second factor. -/
theorem pullback_fst [TopologicalSpace X] (hq : IsQuotientCoveringMap q G) (hf : Continuous f) :
    letI := hq.pullbackMulAction f
    IsQuotientCoveringMap (Pullback.fst : f.Pullback q → X) G := by
  let := hq.pullbackMulAction f
  have := hq.toContinuousConstSMul
  have hsurj : Surjective (Pullback.fst : f.Pullback q → X) := fun x ↦
    let ⟨e, he⟩ := hq.surjective (f x)
    ⟨⟨(x, e), he.symm⟩, rfl⟩
  refine { toIsQuotientMap := (hq.isCoveringMap.pullback_fst hf).isQuotientMap hsurj
           continuous_const_smul := fun g ↦ ?_
           apply_eq_iff_mem_orbit := fun {x y} ↦ ⟨fun hxy ↦ ?_, ?_⟩
           disjoint := fun x ↦ ?_ }
  · exact (Pullback.continuous_fst.prodMk (Pullback.continuous_snd.const_smul g)).subtype_mk _
  · obtain ⟨g, hg⟩ := hq.apply_eq_iff_mem_orbit.1
      (x.property.symm.trans ((congrArg f hxy).trans y.property))
    exact ⟨g, Subtype.ext (Prod.ext hxy.symm hg)⟩
  · rintro ⟨g, rfl⟩
    exact hq.fst_pullback_smul g y
  · -- The preimage of a sheet of `q` is a sheet of the projection.
    obtain ⟨U, hU, hdisj⟩ := hq.disjoint x.snd
    refine ⟨Pullback.snd ⁻¹' U, Pullback.continuous_snd.continuousAt.preimage_mem_nhds hU, ?_⟩
    rintro g ⟨_, ⟨z, hz, rfl⟩, hz'⟩
    exact hdisj g ⟨_, ⟨z.snd, hz, rfl⟩, hz'⟩

end IsQuotientCoveringMap
