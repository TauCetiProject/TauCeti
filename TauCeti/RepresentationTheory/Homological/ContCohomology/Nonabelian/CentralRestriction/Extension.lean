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

Let `1 → N → W → Γ → 1` and `1 → N → W' → Γ → 1` be topological extensions, and let `A` be a
topological group on which both groups act through `Γ`. An isomorphism `W' ≃ W` of extensions gives
a bijection `H¹(N → W, Z → A) ≃ H¹(N → W', Z → A)`. When `H¹(Γ, N)` is trivial, this bijection does
not depend on the isomorphism: two isomorphisms differ by the conjugation with an element of `N`,
and inner automorphisms act trivially on `H¹`.

In Kaletha's theory of rigid inner twists `Γ` is the absolute Galois group of a local field of
characteristic zero and `N` is the profinite group `u`. There `H¹(Γ, u) = 1`, so the set depends
only on the isomorphism class of `W`.

## Main definitions

* `TauCeti.NonabelianH1.centralRestrictionCongr`: the bijection of the sets `H¹(N → W, Z → A)` of an
  isomorphism of topological groups.

## Main results

* `TauCeti.NonabelianH1.map_eq_map_of_topologicalExtension`: maps of extensions that agree on `N`
  induce the same map on `H¹`.
* `TauCeti.NonabelianH1.centralRestrictionCongr_eq_of_topologicalExtension`: the bijection does not
  depend on the isomorphism of extensions.

## References

* T. Kaletha, *Rigid inner forms of real and p-adic groups*, §3.2.
-/

public section

namespace TauCeti.NonabelianH1

section Congr

variable {W W' A : Type*} [Group W] [TopologicalSpace W] [Group W'] [TopologicalSpace W']
  [Group A] [TopologicalSpace A] [MulDistribMulAction W A] [MulDistribMulAction W' A]
  {N : Subgroup W} {N' : Subgroup W'}

/-- The bijection `H¹(N → W, Z → A) ≃ H¹(N' → W', Z → A)` of an isomorphism `e : W' ≃ W` of
topological groups that is compatible with the actions on `A` and identifies `N'` with `N`. -/
def centralRestrictionCongr (e : W' ≃ₜ* W) (he : ∀ (w : W') (a : A), e w • a = w • a)
    (hN : ∀ w, e w ∈ N ↔ w ∈ N') (Z : Subgroup A) :
    (centralRestriction N Z : Set (NonabelianH1 W A)) ≃
      (centralRestriction N' Z : Set (NonabelianH1 W' A)) where
  toFun c := ⟨map e.toContinuousMonoidHom (.id A) he c,
    map_mem_centralRestriction _ _ _ (fun w hw ↦ (hN w).2 hw) (fun _ hz ↦ hz) c.property⟩
  invFun c := ⟨map e.symm.toContinuousMonoidHom (.id A)
      (fun w a ↦ show e.symm w • a = w • a by rw [← he, e.apply_symm_apply]) c,
    map_mem_centralRestriction _ _ _ (fun w hw ↦ (hN _).1 (by simpa using hw)) (fun _ hz ↦ hz)
      c.property⟩
  left_inv c := Subtype.ext <|
    map_leftInverse _ _ (show Function.LeftInverse e e.symm from e.apply_symm_apply)
      (fun _ ↦ rfl) c.val
  right_inv c := Subtype.ext <|
    map_leftInverse _ _ (show Function.LeftInverse e.symm e from e.symm_apply_apply)
      (fun _ ↦ rfl) c.val

@[simp]
theorem coe_centralRestrictionCongr_apply (e : W' ≃ₜ* W)
    (he : ∀ (w : W') (a : A), e w • a = w • a) (hN : ∀ w, e w ∈ N ↔ w ∈ N') (Z : Subgroup A)
    (c : (centralRestriction N Z : Set (NonabelianH1 W A))) :
    (centralRestrictionCongr e he hN Z c : NonabelianH1 W' A) =
      map e.toContinuousMonoidHom (.id A) he c :=
  (rfl)

@[simp]
theorem coe_centralRestrictionCongr_symm_apply (e : W' ≃ₜ* W)
    (he : ∀ (w : W') (a : A), e w • a = w • a) (hN : ∀ w, e w ∈ N ↔ w ∈ N') (Z : Subgroup A)
    (c : (centralRestriction N' Z : Set (NonabelianH1 W' A))) :
    ((centralRestrictionCongr e he hN Z).symm c : NonabelianH1 W A) =
      map e.symm.toContinuousMonoidHom (.id A)
        (fun w a ↦ show e.symm w • a = w • a by rw [← he, e.apply_symm_apply]) c :=
  (rfl)

end Congr

section Extension

variable {N W W' Γ A A' : Type*} [Group N] [TopologicalSpace N] [Group W] [TopologicalSpace W]
  [IsTopologicalGroup W] [Group W'] [TopologicalSpace W'] [Group Γ] [TopologicalSpace Γ]
  [MulDistribMulAction Γ N] [Subsingleton (NonabelianH1 Γ N)] [Group A] [TopologicalSpace A]
  [MulDistribMulAction W A] {T : TopologicalExtension N W Γ} {T' : TopologicalExtension N W' Γ}

/-- Let `e, e' : W' → W` be maps of topological extensions of `Γ` by `N` that agree on `N`. If
`H¹(Γ, N)` is trivial and `N` acts trivially on `A`, then `e` and `e'` induce the same map on
`H¹`. -/
theorem map_eq_map_of_topologicalExtension [Group A'] [TopologicalSpace A']
    [MulDistribMulAction W' A'] (hact : T.InducesAction) (hA : ∀ (n : N) (a : A), T.inl n • a = a)
    {e e' : W' →ₜ* W} (hl : ∀ n, e (T'.inl n) = T.inl n) (hl' : ∀ n, e' (T'.inl n) = T.inl n)
    (hr : ∀ w, T.rightHom (e w) = T'.rightHom w) (hr' : ∀ w, T.rightHom (e' w) = T'.rightHom w)
    {φ : A →ₜ* A'} (h : ∀ (w : W') (a : A), φ (e w • a) = w • φ a)
    (h' : ∀ (w : W') (a : A), φ (e' w • a) = w • φ a) :
    map e' φ h' = map e φ h := by
  obtain ⟨n, hn⟩ := TopologicalExtension.exists_forall_eq_conj hact hl hl' hr hr'
  exact map_eq_map_of_conj h h' (T.inl n) hn fun a ↦ by rw [hA]

/-- **Independence of the extension.** If `H¹(Γ, N)` is trivial and `N` acts trivially on `A`, then
the bijection `H¹(N → W, Z → A) ≃ H¹(N → W', Z → A)` is the same for all isomorphisms `W' ≃ W` of
topological extensions of `Γ` by `N`. -/
theorem centralRestrictionCongr_eq_of_topologicalExtension [MulDistribMulAction W' A]
    (hact : T.InducesAction) (hA : ∀ (n : N) (a : A), T.inl n • a = a) {e e' : W' ≃ₜ* W}
    (hl : ∀ n, e (T'.inl n) = T.inl n) (hl' : ∀ n, e' (T'.inl n) = T.inl n)
    (hr : ∀ w, T.rightHom (e w) = T'.rightHom w) (hr' : ∀ w, T.rightHom (e' w) = T'.rightHom w)
    (he : ∀ (w : W') (a : A), e w • a = w • a) (he' : ∀ (w : W') (a : A), e' w • a = w • a)
    (hN : ∀ w, e w ∈ T.inl.range ↔ w ∈ T'.inl.range)
    (hN' : ∀ w, e' w ∈ T.inl.range ↔ w ∈ T'.inl.range) (Z : Subgroup A) :
    centralRestrictionCongr e' he' hN' Z = centralRestrictionCongr e he hN Z :=
  Equiv.ext fun c ↦ Subtype.ext <|
    congrFun (map_eq_map_of_topologicalExtension hact hA hl hl' hr hr' he he') c.val

end Extension

end TauCeti.NonabelianH1
