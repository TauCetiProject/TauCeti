/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.GroupCohomologyIso.Pullback
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Product.Basic
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.H1Cup
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Functoriality

/-!
# Pullback of continuous cup products

For any abstract group mapping into a topological monoid, the pullback of
a continuous cup product with a continuous biadditive pairing is the tensor
product cup followed by the induced coefficient map.
-/

public noncomputable section

universe u v w s t

namespace TauCeti.ContCohomology

open CategoryTheory MonoidalCategory
open scoped TensorProduct

variable {G : Type u} [Monoid G] [TopologicalSpace G] [ContinuousMul G]
  {M : Type v} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [ContinuousSMul G M]
  {N : Type w} [AddCommGroup N] [TopologicalSpace N] [IsTopologicalAddGroup N]
  [DistribMulAction G N] [ContinuousSMul G N]
  {P : Type s} [AddCommGroup P] [TopologicalSpace P] [IsTopologicalAddGroup P]
  [DistribMulAction G P] [ContinuousSMul G P]
  {k H : Type t} [CommRing k] [Group H] {A B C : Rep k H}
  (f : H →* G) (p : M →+ A) (q : N →+ B) (r : P →+ C)
  (hp : ∀ h m, p (f h • m) = A.ρ h (p m))
  (hq : ∀ h n, q (f h • n) = B.ρ h (q n))
  (hr : ∀ h z, r (f h • z) = C.ρ h (r z))
  (μ : M →+ N →+ P) (hμ : Continuous fun z : M × N ↦ μ z.1 z.2)
  (he : ∀ (g : G) (m : M) (n : N), μ (g • m) (g • n) = g • μ m n)
  (π : A ⊗ B ⟶ C) (hπ : ∀ m n, r (μ m n) = π.hom (p m ⊗ₜ[k] q n))

open _root_.groupCohomology in
include hπ in
theorem pullbackH2_explicitCup11 (x : H1 G M) (y : H1 G N) :
    pullbackH2 f r hr (explicitCup11 G M N P μ hμ he x y) =
      groupCohomology.map (MonoidHom.id H) (A := A ⊗ B) π 2
        (H1Cup (pullbackH1 f p hp x) (pullbackH1 f q hq y)) := by
  induction x using QuotientAddGroup.induction_on with
  | _ a =>
    induction y using QuotientAddGroup.induction_on with
    | _ b =>
      rw [explicitCup11_mk, pullbackH2_mk, pullbackH1_mk, pullbackH1_mk,
        H1Cup_π, H2π_comp_map_apply]
      apply congrArg (H2π C)
      apply Subtype.ext
      funext ⟨g, h⟩
      refine (pullbackZ2_apply f r hr _ (g, h)).trans ?_
      change r (μ (a.val (f g)) (f g • b.val (f h))) =
        π.hom (cocycles₁.cup (pullbackZ1 f p hp a) (pullbackZ1 f q hq b) (g, h))
      rw [cocycles₁.cup_apply, hπ, hq, pullbackZ1_apply, pullbackZ1_apply]

end TauCeti.ContCohomology
