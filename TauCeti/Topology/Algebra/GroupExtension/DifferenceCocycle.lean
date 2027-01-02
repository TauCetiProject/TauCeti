/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupExtension.IsKerConj
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.Basic
public import TauCeti.Topology.Algebra.GroupExtension.TopologicalExtension

import TauCeti.GroupTheory.GroupExtension.Over
import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.Conjugation

/-!
# The difference cocycle of two maps of topological extensions

Let `1 → M → E → G → 1` and `1 → N → E' → G → 1` be topological extensions. Suppose that
`E'` is a topological group. Let `e, e' : E → E'` be continuous homomorphisms over `G` that
agree on `M`. The quotient
`e' x * (e x)⁻¹` is in `N` and depends only on the image of `x` in `G`. If `E'` conjugates `N` by a
given action of `G`, then `N` is commutative, because it acts on itself through the identity of
`G`, and the quotient is a continuous 1-cocycle of `G` with values in `N`. Its class in
`H¹(G, N)` is trivial exactly when `e'` and `e` differ by conjugation with an element of `N`.

Conversely, each continuous 1-cocycle `z` of `G` with values in `N` twists `e` into the map
`x ↦ T'.inl (z (T.rightHom x)) * e x`, whose difference cocycle with `e` is `z`. So `H¹(G, N)` is
trivial exactly when all maps over `G` that agree with `e` on `M` are conjugate to `e` by an element
of `N`.

## Main definitions

* `TauCeti.TopologicalExtension.differenceCocycle`: for maps over `G` that agree on the kernel
  and a target extension inducing the action on `N` with `E'` a topological group, the cocycle
  with value `e' x * (e x)⁻¹` at the image of `x`.
* `TauCeti.TopologicalExtension.cocycleTwist`: for a map `e` over `G`, a target extension inducing
  the action on `N` and a continuous 1-cocycle `z`, the map over `G` with value
  `T'.inl (z (T.rightHom x)) * e x` at `x`.

## Main results

* `TauCeti.TopologicalExtension.mk_differenceCocycle_eq_one_iff`: under the hypotheses of
  `differenceCocycle`, its class is trivial if and only if the two maps are conjugate by an element
  of `N`.
* `TauCeti.TopologicalExtension.exists_forall_eq_conj`: under the same hypotheses, if `H¹(G, N)`
  is trivial, the two maps are conjugate by an element of `N`.
* `TauCeti.TopologicalExtension.differenceCocycle_cocycleTwist` and
  `TauCeti.TopologicalExtension.cocycleTwist_differenceCocycle`: under the same hypotheses, the
  twist by a cocycle and the difference cocycle are inverse to each other.
* `TauCeti.TopologicalExtension.isHomeomorph_cocycleTwist`: under the hypotheses of `cocycleTwist`,
  if `e` is a homeomorphism, so is its twist.
* `TauCeti.TopologicalExtension.subsingleton_nonabelianH1_iff_forall_isKerConj`: for a map `e` over
  `G` and a topological group `E'` inducing the action on `N`, `H¹(G, N)` is trivial if and only if
  each map over `G` that agrees with `e` on the source kernel is conjugate to `e` by an element of
  `N`.
* `TauCeti.TopologicalExtension.subsingleton_nonabelianH1_iff_forall_equiv_isKerConj`: the same
  criterion for the equivalences of two extensions with the same kernel that are homeomorphisms, if
  one such equivalence exists, and under the same hypotheses on `E'`.
* `TauCeti.NonabelianH1.map_eq_map_of_topologicalExtension`: when `H¹(Γ, N)` is trivial, maps over
  `Γ` that agree on the source kernel induce the same map on `H¹` for a coefficient map invariant
  under `N` and compatible with the first map.

## References

* The difference of sections is `TauCeti.GroupExtension.sectionDiff`.
* The twist without topologies is
  `GroupExtension.InducesAction.exists_hom_of_isMulCocycle₁`.
* The criterion for conjugacy follows the one for equivalences without topologies,
  `GroupExtension.InducesAction.isMulCoboundary₁_equivCocycles_iff`, and its helper
  `GroupExtension.InducesAction.equivCocycles_eq_div_smul_iff`.
* T. Kaletha, *Rigid inner forms of real and p-adic groups*, §3.2.
* T. Kaletha and O. Taïbi, *Global rigid inner forms vs isocrystals*, §3.6.
-/

public section

namespace TauCeti.TopologicalExtension

open NonabelianH1

variable {M N E E' G : Type*} [Group M] [TopologicalSpace M] [Group N] [TopologicalSpace N]
  [Group E] [TopologicalSpace E] [Group E'] [TopologicalSpace E'] [Group G] [TopologicalSpace G]
  {T : TopologicalExtension M E G} {T' : TopologicalExtension N E' G} {e e' : E →ₜ* E'}

variable [MulDistribMulAction G N]

section cocycleTwist

/-- The homomorphism underlying the twist, built from the crossed cocycle of `z`. -/
private def cocycleTwistHom (hact : T'.InducesAction) (hr : ∀ x, T'.rightHom (e x) = T.rightHom x)
    (z : Cocycle G N) : E →* E' :=
  ((z.toCrossedCocycle (α := MulDistribMulAction.toMulAut G N) fun g a ↦ by
    rw [MulDistribMulAction.toMulAut_apply, MulDistribMulAction.toMulEquiv_apply]).comap
      T.rightHom).toMonoidHom T'.inl e.toMonoidHom fun x n ↦ by
        rw [MonoidHom.comp_apply, MulDistribMulAction.toMulAut_apply,
          MulDistribMulAction.toMulEquiv_apply, ContinuousMonoidHom.coe_toMonoidHom,
          MonoidHom.coe_ofClass, ← hr, hact.inl_smul, inv_mul_cancel_right]

private theorem cocycleTwistHom_apply (hact : T'.InducesAction)
    (hr : ∀ x, T'.rightHom (e x) = T.rightHom x) (z : Cocycle G N) (x : E) :
    cocycleTwistHom hact hr z x = T'.inl (z (T.rightHom x)) * e x := by
  rw [cocycleTwistHom, CrossedCocycle.toMonoidHom_apply, CrossedCocycle.comap_apply,
    Cocycle.coe_toCrossedCocycle, ContinuousMonoidHom.coe_toMonoidHom, MonoidHom.coe_ofClass]

variable [ContinuousMul E']

/-- **The twist of a map of topological extensions by a cocycle.** Let `e : E → E'` be a continuous
homomorphism over `G`, where `E'` has a continuous multiplication and induces the given action of
`G` on `N`. For a continuous 1-cocycle `z` of `G` with values in `N`, the twist sends `x : E` to the
product of the value of `z` at the image of `x` in `G` and `e x`. -/
def cocycleTwist (hact : T'.InducesAction) (hr : ∀ x, T'.rightHom (e x) = T.rightHom x)
    (z : Cocycle G N) : E →ₜ* E' where
  toMonoidHom := cocycleTwistHom hact hr z
  continuous_toFun := ((T'.continuous_inl.comp (z.continuous.comp T.continuous_rightHom)).mul
    e.continuous_toFun).congr fun x ↦ (cocycleTwistHom_apply hact hr z x).symm

variable (hact : T'.InducesAction) (hr : ∀ x, T'.rightHom (e x) = T.rightHom x) (z : Cocycle G N)

/-- The twist of `e` by `z` multiplies `e x` by the value of `z` at the image of `x`. -/
theorem cocycleTwist_apply (x : E) :
    cocycleTwist hact hr z x = T'.inl (z (T.rightHom x)) * e x :=
  cocycleTwistHom_apply hact hr z x

/-- A twist agrees with the given map on the source kernel. -/
@[simp]
theorem cocycleTwist_inl (m : M) : cocycleTwist hact hr z (T.inl m) = e (T.inl m) := by
  simp [cocycleTwist_apply]

/-- A twist is a map over `G`. -/
@[simp]
theorem rightHom_cocycleTwist (x : E) :
    T'.rightHom (cocycleTwist hact hr z x) = T.rightHom x := by
  simp [cocycleTwist_apply, hr]

/-- The twist by the trivial cocycle is the given map. -/
@[simp]
theorem cocycleTwist_one : cocycleTwist hact hr 1 = e :=
  ContinuousMonoidHom.ext fun x ↦ by simp [cocycleTwist_apply]

end cocycleTwist

variable [IsTopologicalGroup E']

/-- The **difference cocycle** of two maps `e, e' : E → E'` of topological extensions over `G`
that agree on the source kernel: its value at the image of `x : E` in `G` is `e' x * (e x)⁻¹`. -/
noncomputable def differenceCocycle (hact : T'.InducesAction) (he : ∀ m, e (T.inl m) = e' (T.inl m))
    (hr : ∀ x, T'.rightHom (e x) = T.rightHom x)
    (hr' : ∀ x, T'.rightHom (e' x) = T.rightHom x) : Cocycle G N :=
  let σ := T.surjInvRightHom
  let u := GroupExtension.sectionDiff
    (σ.monoidHomComp e'.toMonoidHom (MonoidHom.ext hr'))
    (σ.monoidHomComp e.toMonoidHom (MonoidHom.ext hr))
  have hd := σ.inl_sectionDiff_monoidHomComp e.toMonoidHom e'.toMonoidHom he
    (MonoidHom.ext hr) (MonoidHom.ext hr')
  { toFun := u
    continuous_toFun := by
      rw [T.isQuotientMap_rightHom.continuous_iff, T'.isEmbedding_inl.continuous_iff]
      have h : T'.inl ∘ u ∘ T.rightHom =
          fun x ↦ e' x * (e x)⁻¹ := funext hd
      rw [h]
      fun_prop
    map_mul' := σ.sectionDiff_monoidHomComp_mul e.toMonoidHom e'.toMonoidHom he
      (MonoidHom.ext hr) (MonoidHom.ext hr') hact }

/-- The value of the difference cocycle at the image of `x : E` is `e' x * (e x)⁻¹`. -/
@[simp]
theorem inl_differenceCocycle_rightHom (hact : T'.InducesAction)
    (he : ∀ m, e (T.inl m) = e' (T.inl m))
    (hr : ∀ x, T'.rightHom (e x) = T.rightHom x) (hr' : ∀ x, T'.rightHom (e' x) = T.rightHom x)
    (x : E) :
    T'.inl (differenceCocycle hact he hr hr' (T.rightHom x)) = e' x * (e x)⁻¹ :=
  T.surjInvRightHom.inl_sectionDiff_monoidHomComp e.toMonoidHom e'.toMonoidHom he
    (MonoidHom.ext hr) (MonoidHom.ext hr') x

/-- The difference cocycle of a map with itself is trivial. -/
@[simp]
theorem differenceCocycle_self (hact : T'.InducesAction)
    (hr : ∀ x, T'.rightHom (e x) = T.rightHom x) :
    differenceCocycle hact (fun _ ↦ rfl) hr hr = 1 := by
  refine Cocycle.ext (T.rightHom_surjective.forall.2 fun x ↦ T'.inl_injective ?_)
  rw [inl_differenceCocycle_rightHom, mul_inv_cancel, Cocycle.one_apply, _root_.map_one]

/-- **The class of the difference cocycle detects conjugacy by the kernel.** Suppose that `E'` is a
topological group inducing the given action of `G` on `N`. For two continuous homomorphisms
`e, e' : E → E'` over `G` that agree on the source kernel, the class of the difference cocycle in
`H¹(G, N)` is trivial if and only if `e'` is conjugate to `e` by an element of `N`. -/
theorem mk_differenceCocycle_eq_one_iff (hact : T'.InducesAction)
    (he : ∀ m, e (T.inl m) = e' (T.inl m))
    (hr : ∀ x, T'.rightHom (e x) = T.rightHom x) (hr' : ∀ x, T'.rightHom (e' x) = T.rightHom x) :
    NonabelianH1.mk (differenceCocycle hact he hr hr') = 1 ↔ T'.IsKerConj e' e := by
  rw [mk_eq_one_iff, GroupExtension.isKerConj_iff, inv_surjective.exists]
  refine exists_congr fun n ↦ ?_
  rw [T.rightHom_surjective.forall]
  refine forall_congr' fun x ↦ ?_
  rw [← T'.inl_injective.eq_iff, inl_differenceCocycle_rightHom, ← hr x, map_mul, hact.inl_smul]
  rw [mul_inv_eq_iff_eq_mul]
  simp [mul_assoc]

/-- **Maps of extensions are unique up to conjugation by the kernel.** Suppose that `E'` is a
topological group inducing the given action of `G` on `N`. If `H¹(G, N)` is trivial, then two
continuous homomorphisms `e, e' : E → E'` over `G` that agree on the source kernel differ by
conjugation with an element of `N`. -/
theorem exists_forall_eq_conj [Subsingleton (NonabelianH1 G N)] (hact : T'.InducesAction)
    (he : ∀ m, e (T.inl m) = e' (T.inl m))
    (hr : ∀ x, T'.rightHom (e x) = T.rightHom x) (hr' : ∀ x, T'.rightHom (e' x) = T.rightHom x) :
    ∃ n, ∀ x, e' x = (T'.inl n)⁻¹ * e x * T'.inl n := by
  obtain ⟨n, hn⟩ := GroupExtension.isKerConj_iff.1
    ((mk_differenceCocycle_eq_one_iff hact he hr hr').1 (Subsingleton.elim _ _))
  exact ⟨n⁻¹, fun x ↦ by simpa using hn x⟩

section cocycleTwist

variable (hact : T'.InducesAction) (hr : ∀ x, T'.rightHom (e x) = T.rightHom x) (z : Cocycle G N)

/-- The difference cocycle of a map and its twist by `z` is `z`. -/
@[simp]
theorem differenceCocycle_cocycleTwist :
    differenceCocycle hact (fun m ↦ (cocycleTwist_inl hact hr z m).symm) hr
      (rightHom_cocycleTwist hact hr z) = z := by
  refine Cocycle.ext (T.rightHom_surjective.forall.2 fun x ↦ T'.inl_injective ?_)
  rw [inl_differenceCocycle_rightHom, cocycleTwist_apply, mul_inv_cancel_right]

/-- Twisting `e` by the difference cocycle of `e` and `e'` gives `e'`. -/
@[simp]
theorem cocycleTwist_differenceCocycle (he : ∀ m, e (T.inl m) = e' (T.inl m))
    (hr' : ∀ x, T'.rightHom (e' x) = T.rightHom x) :
    cocycleTwist hact hr (differenceCocycle hact he hr hr') = e' :=
  ContinuousMonoidHom.ext fun x ↦ by
    rw [cocycleTwist_apply, inl_differenceCocycle_rightHom, inv_mul_cancel_right]

/-- If a map of topological extensions over `G` is a homeomorphism, so is each of its twists by a
continuous 1-cocycle, where the target is a topological group inducing the action. -/
theorem isHomeomorph_cocycleTwist (he : IsHomeomorph e) :
    IsHomeomorph (cocycleTwist hact hr z) := by
  have hz : Continuous fun x ↦ T'.inl (z (T'.rightHom x)) :=
    T'.continuous_inl.comp (z.continuous.comp T'.continuous_rightHom)
  -- The twist is `e` followed by the twist of the identity of `E'`.
  let τ : E' ≃ₜ E' :=
    { toFun := fun x ↦ T'.inl (z (T'.rightHom x)) * x
      invFun := fun x ↦ (T'.inl (z (T'.rightHom x)))⁻¹ * x
      left_inv := fun x ↦ by simp
      right_inv := fun x ↦ by simp
      continuous_toFun := hz.mul continuous_id
      continuous_invFun := hz.inv.mul continuous_id }
  have h : ⇑(cocycleTwist hact hr z) = τ ∘ e :=
    funext fun x ↦ by simp [τ, cocycleTwist_apply, hr]
  rw [h]
  exact τ.isHomeomorph.comp he

end cocycleTwist

/-- **Maps of extensions are unique up to conjugation by the kernel exactly when `H¹` is trivial.**
Let `e : E → E'` be a continuous homomorphism over `G`, where `E'` is a topological group inducing
the given action of `G` on `N`. Then `H¹(G, N)` is trivial if and only if each continuous
homomorphism over `G` that agrees with `e` on the source kernel is conjugate to `e` by an element
of `N`. -/
theorem subsingleton_nonabelianH1_iff_forall_isKerConj (hact : T'.InducesAction)
    (hr : ∀ x, T'.rightHom (e x) = T.rightHom x) :
    Subsingleton (NonabelianH1 G N) ↔ ∀ e' : E →ₜ* E', (∀ m, e (T.inl m) = e' (T.inl m)) →
      (∀ x, T'.rightHom (e' x) = T.rightHom x) → T'.IsKerConj e' e := by
  refine ⟨fun _ e' he hr' ↦ (mk_differenceCocycle_eq_one_iff hact he hr hr').1
    (Subsingleton.elim _ _),
    fun h ↦ subsingleton_of_forall_eq 1 (mk_surjective.forall.2 fun z ↦ ?_)⟩
  rw [← differenceCocycle_cocycleTwist hact hr z, mk_differenceCocycle_eq_one_iff]
  exact h _ (fun m ↦ (cocycleTwist_inl hact hr z m).symm) (rightHom_cocycleTwist hact hr z)

/-- **Equivalences of topological extensions are unique up to conjugation by the kernel exactly when
`H¹` is trivial.** Let `T` and `T'` be topological extensions of `G` by `N`, where the middle group
of `T'` is a topological group inducing the given action of `G` on `N`. Suppose that there is an
equivalence `f₀` from `T` to `T'` that is a homeomorphism. Then `H¹(G, N)` is trivial if and only if
any two such equivalences are conjugate by an element of `N`. -/
theorem subsingleton_nonabelianH1_iff_forall_equiv_isKerConj {T : TopologicalExtension N E G}
    (hact : T'.InducesAction) (f₀ : T.toGroupExtension.Equiv T'.toGroupExtension)
    (hf₀ : IsHomeomorph f₀) :
    Subsingleton (NonabelianH1 G N) ↔ ∀ f g : T.toGroupExtension.Equiv T'.toGroupExtension,
      IsHomeomorph f → IsHomeomorph g → T'.IsKerConj g f := by
  let hom (f : T.toGroupExtension.Equiv T'.toGroupExtension) (hf : IsHomeomorph f) : E →ₜ* E' :=
    ⟨f.toMulEquiv.toMonoidHom, hf.continuous⟩
  constructor
  · intro h f g hf hg
    exact (subsingleton_nonabelianH1_iff_forall_isKerConj (e := hom f hf) hact f.rightHom_map).1 h
      (hom g hg) (fun a ↦ (f.map_inl a).trans (g.map_inl a).symm) g.rightHom_map
  · refine fun h ↦ (subsingleton_nonabelianH1_iff_forall_isKerConj (e := hom f₀ hf₀) hact
      f₀.rightHom_map).2 fun e' he hr' ↦ ?_
    have he' : IsHomeomorph e' := by
      rw [← cocycleTwist_differenceCocycle hact f₀.rightHom_map he hr']
      exact isHomeomorph_cocycleTwist hact _ _ hf₀
    exact h f₀ (.ofMonoidHom e'.toMonoidHom
      (MonoidHom.ext fun a ↦ (he a).symm.trans (f₀.map_inl a)) (MonoidHom.ext hr')) hf₀ he'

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
