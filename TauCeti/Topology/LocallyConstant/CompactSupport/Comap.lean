/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.LocallyConstant.CompactSupport
public import TauCeti.Topology.Sets.CompactOpens
import TauCeti.Topology.Algebra.Support

/-!
# Pulling back locally constant functions with compact support

Let `f : X → Y` be a cocompact map, a continuous map along which preimages of compact closed sets
are compact, for instance a proper continuous map or a homeomorphism. The pullback `g ∘ f` of a
locally constant function `g : Y → M` with compact support is again locally constant with compact
support, so pullback is an `R`-linear map `C_c^∞(Y, M) → C_c^∞(X, M)`
(`LocallyConstant.compactlySupported.comapₗ R M f`), contravariantly functorial in `f`. It sends
the indicator `1_K • m` of a compact open set to the indicator of the preimage `f⁻¹(K)`.

Pullback of test functions is the transpose of the pushforward of distributions along a proper
map (`TauCeti.CompactOpensAddContent.pushforward`): a distribution `L` on `X` pushes forward to
`g ↦ L(g ∘ f)` on `Y`.

## Main definitions

* `LocallyConstant.compactlySupported.comapₗ R M f`: pullback `g ↦ g ∘ f` along a cocompact map,
  as an `R`-linear map `C_c^∞(Y, M) → C_c^∞(X, M)`.

## Main results

* `LocallyConstant.compactlySupported.comapₗ_id`, `LocallyConstant.compactlySupported.comapₗ_comp`:
  functoriality.
* `LocallyConstant.compactlySupported.comapₗ_compactOpenIndicator`: the pullback of `1_K • m` is
  `1_{f⁻¹(K)} • m`.
-/

public section

open TopologicalSpace

namespace LocallyConstant

variable {R X Y Z M : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [Semiring R] [AddCommMonoid M] [Module R M]

variable (R M) in
/-- **Pullback of test functions** along a cocompact map `f : X → Y`: the `R`-linear map
`C_c^∞(Y, M) → C_c^∞(X, M)`, `g ↦ g ∘ f`. -/
noncomputable def compactlySupported.comapₗ (f : CocompactMap X Y) :
    compactlySupported R Y M →ₗ[R] compactlySupported R X M :=
  (LocallyConstant.comapₗ R f.toContinuousMap).restrict fun _ hg =>
    mem_compactlySupported.2 ((mem_compactlySupported.1 hg).comp_cocompactMap f)

@[simp]
theorem compactlySupported.comapₗ_apply (f : CocompactMap X Y) (g : compactlySupported R Y M)
    (x : X) :
    (compactlySupported.comapₗ R M f g : LocallyConstant X M) x = (g : LocallyConstant Y M) (f x) :=
  (rfl)

@[simp]
theorem compactlySupported.comapₗ_id :
    compactlySupported.comapₗ R M (CocompactMap.id X) = LinearMap.id :=
  LinearMap.ext fun _ => compactlySupported.ext fun _ => rfl

theorem compactlySupported.comapₗ_comp (g : CocompactMap Y Z) (f : CocompactMap X Y) :
    compactlySupported.comapₗ R M (g.comp f) =
      compactlySupported.comapₗ R M f ∘ₗ compactlySupported.comapₗ R M g :=
  LinearMap.ext fun _ => compactlySupported.ext fun _ => rfl

/-- The pullback of the indicator `1_K • m` of a compact open set `K` along a cocompact map `f` is
the indicator `1_{f⁻¹(K)} • m` of its preimage. -/
@[simp]
theorem compactlySupported.comapₗ_compactOpenIndicator [T2Space X] [T2Space Y]
    (f : CocompactMap X Y) (K : CompactOpens Y) (m : M) :
    compactlySupported.comapₗ R M f
        ⟨compactOpenIndicator K m, compactOpenIndicator_mem_compactlySupported K m⟩ =
      ⟨compactOpenIndicator (CompactOpens.comap f K) m,
        compactOpenIndicator_mem_compactlySupported _ m⟩ := by
  ext x
  by_cases hx : f x ∈ K
  · simp [compactOpenIndicator_of_mem hx, compactOpenIndicator_of_mem (CompactOpens.mem_comap.2 hx)]
  · simp [compactOpenIndicator_of_notMem hx,
      compactOpenIndicator_of_notMem (mt CompactOpens.mem_comap.1 hx)]

end LocallyConstant
