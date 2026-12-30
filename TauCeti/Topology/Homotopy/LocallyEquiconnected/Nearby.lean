/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Basic
public import TauCeti.Topology.Homotopy.LocallyEquiconnected.Basic
import TauCeti.Topology.Compactness.Compact

/-!
# Nearby maps into a locally equiconnected space are homotopic

Let `X` be a locally equiconnected space, with an equiconnecting map `c` on a neighbourhood `W` of
the diagonal. Two maps `f, g : Z → X` with `(f z, g z) ∈ W` for all `z` are homotopic through the
connecting paths `t ↦ c (f z, g z) t` (`TauCeti.IsEquiconnecting.homotopic`). If `Z` is compact and
maps `u i : Z → X` converge uniformly to `u₀`, then they are eventually `W`-close to `u₀`, hence
homotopic to it (`TauCeti.eventually_homotopic_of_tendsto`). Uniform convergence is expressed
without a uniform structure on `X`, as the convergence of `u i z'` to `u₀ z` as `i` tends to
a filter `l` and `z'` to `z`.

## References

* J. Dugundji, *Locally equiconnected spaces and absolute neighborhood retracts*, Fund. Math. 57
  (1965), 187–193.
-/

public section

open Filter Set Topology

namespace TauCeti

variable {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]

/-- Maps whose values are pairwise joined by the paths of an equiconnecting map are homotopic. -/
theorem IsEquiconnecting.homotopic {W : Set (X × X)} {l : X × X → unitInterval → X}
    (h : IsEquiconnecting W l) {f g : C(Z, X)} (hW : ∀ z, (f z, g z) ∈ W) : f.Homotopic g :=
  ⟨{ toFun := fun p ↦ l (f p.2, g p.2) p.1
     continuous_toFun := h.continuous_comp (by fun_prop) (by fun_prop) (by fun_prop) fun p ↦ hW p.2
     map_zero_left := fun z ↦ h.apply_zero _ (hW z)
     map_one_left := fun z ↦ h.apply_one _ (hW z) }⟩

/-- **Nearby maps are homotopic.** Let `Z` be compact and let maps `u i : Z → X` into a locally
equiconnected space converge to `u₀` as `i` tends to `l`, uniformly: `u i z'` tends to `u₀ z` as
`i → l` and `z' → z`. Then `u i` is homotopic to `u₀` for all `i` near `l`. -/
theorem eventually_homotopic_of_tendsto [CompactSpace Z] [LocallyEquiconnectedSpace X] {ι : Type*}
    {l : Filter ι} {u : ι → C(Z, X)} {u₀ : C(Z, X)}
    (hu : ∀ z, Tendsto (fun q : ι × Z ↦ u q.1 q.2) (l ×ˢ 𝓝 z) (𝓝 (u₀ z))) :
    ∀ᶠ i in l, u₀.Homotopic (u i) := by
  obtain ⟨W, c, hc⟩ := LocallyEquiconnectedSpace.exists_isEquiconnecting (X := X)
  have h : ∀ᶠ i in l, ∀ z ∈ univ, (u₀ z, u i z) ∈ W :=
    isCompact_univ.eventually_forall_of_forall_eventually_prod fun z _ ↦
      (((u₀.continuous.tendsto z).comp tendsto_snd).prodMk_nhds (hu z)).eventually
        (hc.isOpen.mem_nhds (hc.mk_self_mem _))
  exact h.mono fun i hi ↦ hc.homotopic fun z ↦ hi z (mem_univ z)

end TauCeti
