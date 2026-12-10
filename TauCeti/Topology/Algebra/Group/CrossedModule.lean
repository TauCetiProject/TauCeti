/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import TauCeti.Algebra.Group.CrossedModule.Equivariant
public import TauCeti.Topology.Algebra.Group.Exact

/-!
# Continuous homomorphisms attached to crossed modules with discrete source

For a crossed module `∂ : T → H` whose source `T` is discrete, the boundary is continuous for any
topology on `H`. This file bundles it as a continuous homomorphism `T →ₜ* H`, together with its
equivariance for a compatible action of a topological group `G`, in the form taken by the maps
induced on continuous nonabelian cohomology (`TauCeti.NonabelianH1.map`). A map `p : H → Q` that
is exact after the bundled boundary kills the boundary (`Function.MulExact.apply_boundary_eq_one`),
which is the form in which the projection of a short exact sequence `1 → T → H → Q → 1` is used.
When moreover the boundary is a topological embedding, two continuous maps to `H` with the same
image in `Q` differ by the boundary of a continuous map to `T`
(`Function.MulExact.exists_continuous_eq_boundary_mul`).
It is shared by the continuous cohomology of crossed modules in each degree.

In the same way, the source component `f.left : T →* T'` of a morphism of crossed modules `f`
with discrete source is bundled as a continuous homomorphism `T →ₜ* T'`, together with its
equivariance along a continuous homomorphism `ψ : G' →ₜ* G`, for the maps induced on the
cohomology of crossed modules.

## Main definitions

* `TauCeti.CrossedModule.continuousBoundary`: the boundary of a crossed module with discrete
  source, as a continuous homomorphism.
* `TauCeti.CrossedModule.Hom.continuousLeft`: the homomorphism on the sources of a morphism of
  crossed modules with discrete source, as a continuous homomorphism, with its equivariance
  `TauCeti.CrossedModule.Hom.continuousLeft_smul`.
-/

public section

namespace TauCeti

namespace CrossedModule

variable {G T H : Type*} [Group T] [TopologicalSpace T] [DiscreteTopology T] [Group H]
  [TopologicalSpace H] (M : CrossedModule T H)

/-- The boundary of a crossed module with discrete source, as a continuous homomorphism. -/
def continuousBoundary : T →ₜ* H :=
  { M.boundary with continuous_toFun := continuous_of_discreteTopology }

@[simp]
theorem continuousBoundary_apply (t : T) : M.continuousBoundary t = M.boundary t :=
  (rfl)

/-- A map out of `H` whose kernel is the image of the boundary kills the boundary. -/
theorem _root_.Function.MulExact.apply_boundary_eq_one {Q : Type*} [One Q] {p : H → Q}
    (h : Function.MulExact M.continuousBoundary p) (t : T) : p (M.boundary t) = 1 :=
  h.apply_apply_eq_one t

variable {M} in
/-- **Continuous lifts along the boundary**: if the boundary is a topological embedding onto the
kernel of `p`, two continuous maps `b, b'` to `H` with the same image under `p` satisfy
`b' x = ∂ (m x) * b x` for a continuous map `m` to `T`. -/
theorem _root_.Function.MulExact.exists_continuous_eq_boundary_mul [IsTopologicalGroup H]
    {Q F X : Type*} [MulOneClass Q] [FunLike F H Q] [MonoidHomClass F H Q] [TopologicalSpace X]
    {p : F} (h : Function.MulExact M.continuousBoundary p)
    (hi : Topology.IsEmbedding M.continuousBoundary) {b b' : X → H} (hb : Continuous b)
    (hb' : Continuous b') (hbb' : ∀ x, p (b' x) = p (b x)) :
    ∃ m : X → T, Continuous m ∧ ∀ x, b' x = M.boundary (m x) * b x :=
  h.exists_continuous_eq_mul (i := M.continuousBoundary.toMonoidHom)
    (q := MonoidHom.ofClass p) hi hb hb' hbb'

variable {M} in
/-- **Continuous lifts of kernel-valued maps along the boundary**: if the boundary is a
topological embedding onto the kernel of `p`, a continuous map `b` to `H` killed by `p` is
`x ↦ ∂ (m x)` for a continuous map `m` to `T`. -/
theorem _root_.Function.MulExact.exists_continuous_eq_boundary [IsTopologicalGroup H]
    {Q F X : Type*} [MulOneClass Q] [FunLike F H Q] [MonoidHomClass F H Q] [TopologicalSpace X]
    {p : F} (h : Function.MulExact M.continuousBoundary p)
    (hi : Topology.IsEmbedding M.continuousBoundary) {b : X → H} (hb : Continuous b)
    (hpb : ∀ x, p (b x) = 1) : ∃ m : X → T, Continuous m ∧ ∀ x, b x = M.boundary (m x) := by
  obtain ⟨m, hm, hbm⟩ := h.exists_continuous_eq_boundary_mul hi (b := fun _ ↦ 1)
    (b' := b) continuous_const hb fun x ↦ by rw [hpb, map_one]
  exact ⟨m, hm, fun x ↦ by rw [hbm, mul_one]⟩

/-- The equivariance of the boundary, stated as the compatibility of the pair
`(ContinuousMonoidHom.id G, M.continuousBoundary)` taken by `TauCeti.NonabelianH1.map`. -/
theorem continuousBoundary_smul [Group G] [TopologicalSpace G] [MulDistribMulAction G T]
    [MulDistribMulAction G H] [M.IsEquivariant G] (g : G) (t : T) :
    M.continuousBoundary (ContinuousMonoidHom.id G g • t) = g • M.continuousBoundary t :=
  IsEquivariant.boundary_smul g t

variable {T' H' : Type*} [Group T'] [TopologicalSpace T'] [Group H'] {M}
  {M' : CrossedModule T' H'}

omit [TopologicalSpace H] in
/-- The homomorphism on the sources of a morphism of crossed modules with discrete source, as a
continuous homomorphism. -/
def Hom.continuousLeft (f : M.Hom M') : T →ₜ* T' :=
  { f.left with continuous_toFun := continuous_of_discreteTopology }

omit [TopologicalSpace H] in
@[simp]
theorem Hom.continuousLeft_apply (f : M.Hom M') (t : T) : f.continuousLeft t = f.left t :=
  (rfl)

omit [TopologicalSpace H] in
/-- The equivariance of `f.left` along a continuous homomorphism `ψ : G' →ₜ* G`, stated for
`f.continuousLeft` in the form taken by `TauCeti.NonabelianH1.map`. -/
theorem Hom.continuousLeft_smul {G' : Type*} [Group G] [TopologicalSpace G] [Group G']
    [TopologicalSpace G'] [MulDistribMulAction G T] [MulDistribMulAction G' T'] {ψ : G' →ₜ* G}
    (f : M.Hom M') (hl : ∀ (g : G') (t : T), f.left (ψ g • t) = g • f.left t) (g : G') (t : T) :
    f.continuousLeft (ψ g • t) = g • f.continuousLeft t :=
  hl g t

end CrossedModule

end TauCeti
