/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.CentralRestriction
public import TauCeti.Topology.Algebra.GroupExtension.TopologicalExtension

import TauCeti.Topology.Algebra.GroupExtension.DifferenceCocycle

/-!
# Classes with a central restriction do not depend on the extension

Let `1 → N → W → Γ → 1` and `1 → M → W' → Γ → 1` be topological extensions. Suppose that `W`
is a topological group and induces the given action of `Γ` on `N`.
Let `A` be a group on which both groups act through `Γ`.
An isomorphism `W' ≃ W` over `Γ` gives a bijection
`H¹(N → W, Z → A) ≃ H¹(M → W', Z → A)`. If `H¹(Γ, N)` is trivial, this bijection is independent
of the isomorphism with a fixed restriction to `M`. Any two such isomorphisms differ by
conjugation by an element of `N`.

In Kaletha's theory of rigid inner twists `Γ` is the absolute Galois group of a local field of
characteristic zero and `N` is the profinite group `u`. There `H¹(Γ, u) = 1`, so the bijection
between the sets for isomorphic extensions is independent of the chosen isomorphism.

## Main results

* `TauCeti.NonabelianH1.centralRestrictionCongr_eq_of_topologicalExtension`: when `W` is a
  topological group, `H¹(Γ, N)` is trivial and `N` acts trivially on `A`, the bijection is
  independent of the compatible isomorphism over `Γ` with fixed restriction to the source kernel.

## References

* T. Kaletha, *Rigid inner forms of real and p-adic groups*, §3.2.
-/

public section

namespace TauCeti.NonabelianH1

section Extension

variable {M N W W' Γ A : Type*} [Group M] [TopologicalSpace M] [Group N] [TopologicalSpace N]
  [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
  [Group W'] [TopologicalSpace W'] [Group Γ] [TopologicalSpace Γ]
  [MulDistribMulAction Γ N] [Subsingleton (NonabelianH1 Γ N)] [Group A] [TopologicalSpace A]
  [MulDistribMulAction W A] {T : TopologicalExtension N W Γ} {T' : TopologicalExtension M W' Γ}

/-- **Independence of the extension.** Suppose that `W` is a topological group inducing the
given action of `Γ` on `N`. Suppose that `H¹(Γ, N)` is trivial, that `N` acts trivially on `A`,
and that one isomorphism `W' ≃ W` of topological extensions over `Γ` preserves the actions on `A`.
Every such isomorphism over `Γ` with the same restriction to the source kernel then preserves
the actions on `A` and gives the same bijection `H¹(N → W, Z → A) ≃ H¹(M → W', Z → A)`. -/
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
