/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.Basic
public import TauCeti.Topology.Algebra.GroupExtension.TopologicalExtension

import TauCeti.GroupTheory.GroupExtension.FactorSetOfSection
import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.Conjugation

/-!
# The difference cocycle of two maps of topological extensions

Let `1 → M → E → G → 1` and `1 → N → E' → G → 1` be topological extensions. Suppose that
`E'` is a topological group. Let `e, e' : E → E'` be continuous homomorphisms over `G` that
agree on `M`. The quotient
`e' x * (e x)⁻¹` is in `N` and depends only on the image of `x` in `G`. If `E'` conjugates `N` by a
given action of `G`, it is a continuous 1-cocycle of `G` with values in `N`. When `H¹(G, N)` is
trivial, this cocycle is a coboundary, so `e'` and `e` differ by conjugation with an element of `N`.

## Main definitions

* `TauCeti.TopologicalExtension.differenceCocycle`: for maps over `G` that agree on the kernel
  and a target extension inducing the action on `N` with `E'` a topological group, the cocycle
  with value `e' x * (e x)⁻¹` at the image of `x`.

## Main results

* `TauCeti.TopologicalExtension.exists_forall_eq_conj`: under the same hypotheses, if `H¹(G, N)`
  is trivial, the two maps are conjugate by an element of `N`.
* `TauCeti.NonabelianH1.map_eq_map_of_topologicalExtension`: when `H¹(Γ, N)` is trivial, maps over
  `Γ` that agree on the source kernel induce the same map on `H¹` for a coefficient map invariant
  under `N` and compatible with the first map.

## References

* The difference of sections is `TauCeti.GroupExtension.sectionDiff`.
* T. Kaletha, *Rigid inner forms of real and p-adic groups*, §3.2.
-/

public section

namespace TauCeti.TopologicalExtension

open NonabelianH1

variable {M N E E' G : Type*} [Group M] [TopologicalSpace M] [Group N] [TopologicalSpace N]
  [Group E] [TopologicalSpace E] [Group E'] [TopologicalSpace E'] [Group G] [TopologicalSpace G]
  {T : TopologicalExtension M E G} {T' : TopologicalExtension N E' G} {e e' : E →ₜ* E'}

variable [MulDistribMulAction G N]

private noncomputable def sectionDifference
    (hr : ∀ x, T'.rightHom (e x) = T.rightHom x)
    (hr' : ∀ x, T'.rightHom (e' x) = T.rightHom x) : G → N :=
  GroupExtension.sectionDiff
    (T.surjInvRightHom.monoidHomComp e'.toMonoidHom (MonoidHom.ext hr'))
    (T.surjInvRightHom.monoidHomComp e.toMonoidHom (MonoidHom.ext hr))

omit [MulDistribMulAction G N] in
private theorem inl_sectionDifference (he : ∀ m, e (T.inl m) = e' (T.inl m))
    (hr : ∀ x, T'.rightHom (e x) = T.rightHom x)
    (hr' : ∀ x, T'.rightHom (e' x) = T.rightHom x) (x : E) :
    T'.inl (sectionDifference hr hr' (T.rightHom x)) = e' x * (e x)⁻¹ := by
  rw [sectionDifference, GroupExtension.inl_sectionDiff,
    _root_.GroupExtension.Section.monoidHomComp_apply,
    _root_.GroupExtension.Section.monoidHomComp_apply]
  exact T.toGroupExtension.mul_inv_eq_of_rightHom_eq
    (e := e.toMonoidHom) (e' := e'.toMonoidHom) he (T.surjInvRightHom.rightHom_section _)

variable [IsTopologicalGroup E']

/-- The **difference cocycle** of two maps `e, e' : E → E'` of topological extensions over `G`
that agree on the source kernel: its value at the image of `x : E` in `G` is `e' x * (e x)⁻¹`. -/
noncomputable def differenceCocycle (hact : T'.InducesAction) (he : ∀ m, e (T.inl m) = e' (T.inl m))
    (hr : ∀ x, T'.rightHom (e x) = T.rightHom x)
    (hr' : ∀ x, T'.rightHom (e' x) = T.rightHom x) : Cocycle G N :=
  have hd := inl_sectionDifference he hr hr'
  { toFun := sectionDifference hr hr'
    continuous_toFun := by
      rw [T.isQuotientMap_rightHom.continuous_iff, T'.isEmbedding_inl.continuous_iff]
      have h : T'.inl ∘ sectionDifference hr hr' ∘ T.rightHom =
          fun x ↦ e' x * (e x)⁻¹ := funext hd
      rw [h]
      fun_prop
    map_mul' := fun g g' ↦ by
      obtain ⟨x, rfl⟩ := T.rightHom_surjective g
      obtain ⟨y, rfl⟩ := T.rightHom_surjective g'
      apply T'.inl_injective
      rw [← map_mul, hd, map_mul T'.inl, hd, ← hr x, hact.inl_smul, hd, map_mul, map_mul]
      group }

/-- The value of the difference cocycle at the image of `x : E` is `e' x * (e x)⁻¹`. -/
@[simp]
theorem inl_differenceCocycle_rightHom (hact : T'.InducesAction)
    (he : ∀ m, e (T.inl m) = e' (T.inl m))
    (hr : ∀ x, T'.rightHom (e x) = T.rightHom x) (hr' : ∀ x, T'.rightHom (e' x) = T.rightHom x)
    (x : E) :
    T'.inl (differenceCocycle hact he hr hr' (T.rightHom x)) = e' x * (e x)⁻¹ :=
  -- The underlying function of differenceCocycle is sectionDifference.
  inl_sectionDifference he hr hr' x

/-- **Maps of extensions are unique up to conjugation by the kernel.** Suppose that `E'` is a
topological group inducing the given action of `G` on `N`. If `H¹(G, N)` is trivial, then two
continuous homomorphisms `e, e' : E → E'` over `G` that agree on the source kernel differ by
conjugation with an element of `N`. -/
theorem exists_forall_eq_conj [Subsingleton (NonabelianH1 G N)] (hact : T'.InducesAction)
    (he : ∀ m, e (T.inl m) = e' (T.inl m))
    (hr : ∀ x, T'.rightHom (e x) = T.rightHom x) (hr' : ∀ x, T'.rightHom (e' x) = T.rightHom x) :
    ∃ n, ∀ x, e' x = (T'.inl n)⁻¹ * e x * T'.inl n := by
  obtain ⟨n, hn⟩ := mk_eq_one_iff.1
    (Subsingleton.elim (NonabelianH1.mk (differenceCocycle hact he hr hr')) 1)
  refine ⟨n, fun x ↦ ?_⟩
  have h := inl_differenceCocycle_rightHom hact he hr hr' x
  rw [hn, ← hr x, map_mul, map_inv, hact.inl_smul] at h
  rw [← inv_mul_cancel_right (e' x) (e x), ← h]
  group

end TauCeti.TopologicalExtension

namespace TauCeti.NonabelianH1

variable {M N W W' Γ A A' : Type*} [Group M] [TopologicalSpace M] [Group N] [TopologicalSpace N]
  [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
  [Group W'] [TopologicalSpace W'] [Group Γ] [TopologicalSpace Γ]
  [MulDistribMulAction Γ N] [Subsingleton (NonabelianH1 Γ N)] [Group A] [TopologicalSpace A]
  [MulDistribMulAction W A] {T : TopologicalExtension N W Γ} {T' : TopologicalExtension M W' Γ}

/-- Let `e, e' : W' → W` be maps of topological extensions over `Γ` that agree on the source kernel.
Suppose `W` is a topological group inducing the given action on `N` and `H¹(Γ, N)` is trivial.
If `φ` is invariant under `N` and compatible with `e`, then it is compatible with `e'` and both
pairs induce the same map on `H¹`. -/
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
  exact map_eq_map_of_conj (ψ := e) (ψ' := e') (φ := φ) (φ' := φ) h
    (fun w a ↦
      (T.toGroupExtension.apply_smul_eq_of_rightHom_eq φ hA
        ((hr' w).trans (hr w).symm) a).trans (h w a))
    (T.inl n) hn (fun a ↦ (hA n a).symm)

end TauCeti.NonabelianH1
