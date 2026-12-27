/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.CentralRestriction
public import TauCeti.Topology.Algebra.GroupExtension.TopologicalExtension

import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.InnerConjugation
import TauCeti.Topology.Algebra.GroupExtension.DifferenceCocycle

/-!
# Classes with a central restriction do not depend on the extension

Let `1 → N → W → Γ → 1` and `1 → M → W' → Γ → 1` be topological extensions. Suppose that `W`
induces the given action of `Γ` on `N`. Let `A` be a group on which both groups act through `Γ`.
An isomorphism `W' ≃ W` over `Γ` gives a bijection
`H¹(N → W, Z → A) ≃ H¹(M → W', Z → A)`. If `H¹(Γ, N)` is trivial, this bijection is independent
of the isomorphism with a fixed restriction to `M`. Any two such isomorphisms differ by
conjugation by an element of `N`.

In Kaletha's theory of rigid inner twists `Γ` is the absolute Galois group of a local field of
characteristic zero and `N` is the profinite group `u`. There `H¹(Γ, u) = 1`, so the bijection
between the sets for isomorphic extensions is independent of the chosen isomorphism.

## Main results

* `TauCeti.NonabelianH1.map_eq_map_of_topologicalExtension`: when `H¹(Γ, N)` is trivial, maps over
  `Γ` that agree on the source kernel induce the same map on `H¹` for a coefficient map invariant
  under `N` and compatible with the first map.
* `TauCeti.NonabelianH1.centralRestrictionCongr_eq_of_topologicalExtension`: when `H¹(Γ, N)` is
  trivial and `N` acts trivially on `A`, the bijection is independent of the compatible
  isomorphism over `Γ` with fixed restriction to the source kernel.

## References

* T. Kaletha, *Rigid inner forms of real and p-adic groups*, §3.2.
-/

public section

namespace TauCeti.NonabelianH1

section Extension

variable {M N W W' Γ A A' : Type*} [Group M] [TopologicalSpace M] [Group N] [TopologicalSpace N]
  [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
  [Group W'] [TopologicalSpace W'] [Group Γ] [TopologicalSpace Γ]
  [MulDistribMulAction Γ N] [Subsingleton (NonabelianH1 Γ N)] [Group A] [TopologicalSpace A]
  [MulDistribMulAction W A] {T : TopologicalExtension N W Γ} {T' : TopologicalExtension M W' Γ}

/-- Let `e, e' : W' → W` be maps of topological extensions over `Γ` that agree on the source kernel.
Suppose `W` induces the given action on `N` and `H¹(Γ, N)` is trivial. If `φ` is invariant under
`N` and compatible with `e`, then it is compatible with `e'` and both pairs induce the same map
on `H¹`. -/
theorem map_eq_map_of_topologicalExtension [Group A'] [TopologicalSpace A']
    [MulDistribMulAction W' A'] (hact : T.InducesAction) {φ : A →ₜ* A'}
    (hA : ∀ (n : N) (a : A), φ (T.inl n • a) = φ a)
    {e e' : W' →ₜ* W} (hl : ∀ m, e (T'.inl m) = e' (T'.inl m))
    (hr : ∀ w, T.rightHom (e w) = T'.rightHom w) (hr' : ∀ w, T.rightHom (e' w) = T'.rightHom w)
    (h : ∀ (w : W') (a : A), φ (e w • a) = w • φ a) :
    map e' φ (fun w a ↦
      (T.toGroupExtension.apply_smul_eq_of_rightHom_eq φ hA
        ((hr' w).trans (hr w).symm) a).trans (h w a)) = map e φ h := by
  obtain ⟨n, hn⟩ := TopologicalExtension.exists_forall_eq_conj
    (T := T') (T' := T) (e := e) (e' := e') hact hl hr hr'
  exact map_eq_map_of_conj (ψ := e) (ψ' := e') (φ := φ) (φ' := φ) h (T.inl n) hn
    fun a ↦ (hA n a).symm

/-- **Independence of the extension.** If `H¹(Γ, N)` is trivial and `N` acts trivially on `A`, then
the bijection `H¹(N → W, Z → A) ≃ H¹(M → W', Z → A)` is the same for all isomorphisms `W' ≃ W` of
topological extensions over `Γ` with the same restriction to the source kernel. -/
theorem centralRestrictionCongr_eq_of_topologicalExtension [MulDistribMulAction W' A]
    (hact : T.InducesAction) (hA : ∀ (n : N) (a : A), T.inl n • a = a) {e e' : W' ≃ₜ* W}
    (hl : ∀ m, e (T'.inl m) = e' (T'.inl m))
    (hr : ∀ w, T.rightHom (e w) = T'.rightHom w) (hr' : ∀ w, T.rightHom (e' w) = T'.rightHom w)
    (he : ∀ (w : W') (a : A), e w • a = w • a) (Z : Subgroup A) :
    centralRestrictionCongr e' (fun w a ↦
      (T.toGroupExtension.apply_smul_eq_of_rightHom_eq (id : A → A) hA
        ((hr' w).trans (hr w).symm) a).trans (he w a))
      (fun w ↦ T.toGroupExtension.mem_range_inl_iff_of_rightHom_eq T'.toGroupExtension (hr' w)) Z =
      centralRestrictionCongr e he (fun w ↦
        T.toGroupExtension.mem_range_inl_iff_of_rightHom_eq T'.toGroupExtension (hr w)) Z := by
  apply Equiv.ext
  intro c
  apply Subtype.ext
  rw [coe_centralRestrictionCongr_apply, coe_centralRestrictionCongr_apply]
  exact congrFun (map_eq_map_of_topologicalExtension (T := T) (T' := T')
    (e := e.toContinuousMonoidHom) (e' := e'.toContinuousMonoidHom) (φ := .id A)
    hact hA hl hr hr' he) c.val

end Extension

end TauCeti.NonabelianH1
