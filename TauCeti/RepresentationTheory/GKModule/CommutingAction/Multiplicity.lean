/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.SetTheory.Cardinal.ENat
public import TauCeti.RepresentationTheory.GKModule.CommutingAction.Equivalence
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Multiplicities for commuting actions on `(𝔤, K)`-modules

Let `M` and `N` be `(𝔤, K)`-modules with commuting actions `A` and `B` of a monoid `G`. The linear
maps `N → M` that intertwine the actions of `𝔤`, `K` and `G` form a vector space `B.jointHom A`,
and its dimension is the **multiplicity** of `B` in `A`. When `A` is the space of automorphic forms
on a reductive group, with the action of the finite adelic group, and `B` is irreducible and
admissible, this is the multiplicity of `B` as an automorphic representation.

The multiplicity detects occurrence as a submodule. An irreducible `B` has nonzero multiplicity
exactly when it embeds in `A`, and then it is a subquotient of `A`. The converse can fail when `A`
is not semisimple: a subquotient can have multiplicity zero. The multiplicity is a dimension over
`k`: if it is finite and `B` is irreducible, it is the number of summands in the largest direct sum
of copies of `B` inside `A`, times the dimension of the algebra of joint endomorphisms of `B`. That
algebra can be larger than `k` when `k` is not algebraically closed.

## Main definitions

* `TauCeti.GKModule.CommutingAction.jointHom B A`: the space of joint intertwiners from `B` to `A`.
* `TauCeti.GKModule.CommutingAction.jointHomPostcomp`,
  `TauCeti.GKModule.CommutingAction.jointHomPrecomp`: composition with a fixed joint intertwiner.
* `TauCeti.GKModule.CommutingAction.multiplicity A B`: the dimension of `B.jointHom A` in `ℕ∞`.
* `TauCeti.GKModule.CommutingAction.jointInvariants A`: the vectors killed by `𝔤` and fixed by `K`
  and `G`.

## Main statements

* `TauCeti.GKModule.CommutingAction.multiplicity_le_of_injective`,
  `TauCeti.GKModule.CommutingAction.multiplicity_le_of_surjective`: the multiplicity grows with the
  ambient module, and passing to a quotient of the candidate does not increase it.
* `TauCeti.GKModule.CommutingAction.IsEquivalent.multiplicity_eq_left`,
  `TauCeti.GKModule.CommutingAction.IsEquivalent.multiplicity_eq_right`: the multiplicity depends
  only on the equivalence classes of the two modules.
* `TauCeti.GKModule.CommutingAction.IsIrreducible.multiplicity_ne_zero_iff`: an irreducible action
  has nonzero multiplicity exactly when it embeds in the ambient one.
* `TauCeti.GKModule.CommutingAction.multiplicity_eq_toENat_rank_jointInvariants`: the multiplicity
  of a one-dimensional trivial action is the dimension of the joint invariants.

## References

* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations* (1979),
  §4.6, p. 196.
-/

public section

namespace TauCeti.GKModule.CommutingAction

open Representation

variable {k 𝔤 K : Type*} [Field k] [LieRing 𝔤] [LieAlgebra k 𝔤] [Monoid K]
  {Ad : Representation k K 𝔤} [IsLieAction Ad]
  {V : Type*} [AddCommGroup V] [Module k V] [LieRingModule 𝔤 V] [LieModule k 𝔤 V]
  {W : Type*} [AddCommGroup W] [Module k W] [LieRingModule 𝔤 W] [LieModule k 𝔤 W]
  {D : Type*} [AddCommGroup D] [Module k D] [LieRingModule 𝔤 D] [LieModule k 𝔤 D]
  {X : Type*} [AddCommGroup X] [Module k X] [LieRingModule 𝔤 X] [LieModule k 𝔤 X]
  {M : GKModule Ad V} {N : GKModule Ad W} {P : GKModule Ad D} {Q : GKModule Ad X}
  {G : Type*} [Monoid G]

/-! ### The space of joint intertwiners -/

/-- The space of **joint intertwiners** from `B` to `A`: the morphisms of Lie modules commuting
with the actions of `K` and of `G`. -/
def jointHom (B : CommutingAction N G) (A : CommutingAction M G) : Submodule k (W →ₗ⁅k,𝔤⁆ V) where
  carrier := {f | (∀ (a : K) (w : W), f (N.ρ a w) = M.ρ a (f w)) ∧
    ∀ (g : G) (w : W), f (B.ρ g w) = A.ρ g (f w)}
  add_mem' hf hf' := ⟨fun a w ↦ by simp [hf.1, hf'.1], fun g w ↦ by simp [hf.2, hf'.2]⟩
  zero_mem' := ⟨fun a w ↦ by simp, fun g w ↦ by simp⟩
  smul_mem' c _ hf := ⟨fun a w ↦ by simp [hf.1], fun g w ↦ by simp [hf.2]⟩

variable {A : CommutingAction M G} {B : CommutingAction N G} {C : CommutingAction P G}
  {E : CommutingAction Q G}

theorem mem_jointHom {f : W →ₗ⁅k,𝔤⁆ V} :
    f ∈ B.jointHom A ↔ (∀ (a : K) (w : W), f (N.ρ a w) = M.ρ a (f w)) ∧
      ∀ (g : G) (w : W), f (B.ρ g w) = A.ρ g (f w) :=
  Iff.rfl

/-- A morphism of `(𝔤, K)`-modules is a joint intertwiner exactly when it intertwines the actions
of `G`. -/
@[simp]
theorem toLieModuleHom_mem_jointHom {f : N.Hom M} :
    f.toLieModuleHom ∈ B.jointHom A ↔
      B.ρ.IsIntertwiningMap A.ρ f.toLieModuleHom.toLinearMap := by
  rw [mem_jointHom, isIntertwiningMap_iff]
  simp

namespace jointHom

/-- The morphism of `(𝔤, K)`-modules underlying a joint intertwiner. -/
def toHom (f : B.jointHom A) : N.Hom M where
  toLieModuleHom := f
  map_ρ := f.property.1

@[simp]
theorem toLieModuleHom_toHom (f : B.jointHom A) : (toHom f).toLieModuleHom = f :=
  (rfl)

@[simp]
theorem toHom_apply (f : B.jointHom A) (w : W) : toHom f w = (f : W →ₗ⁅k,𝔤⁆ V) w :=
  (rfl)

theorem isIntertwiningMap_toHom (f : B.jointHom A) :
    B.ρ.IsIntertwiningMap A.ρ (toHom f).toLieModuleHom.toLinearMap :=
  toLieModuleHom_mem_jointHom.1 (by simp)

end jointHom

/-- Composition with a joint intertwiner `q : A → C` of the ambient actions. -/
def jointHomPostcomp (q : M.Hom P)
    (hq : A.ρ.IsIntertwiningMap C.ρ q.toLieModuleHom.toLinearMap) :
    B.jointHom A →ₗ[k] B.jointHom C where
  toFun f := ⟨(q.comp (jointHom.toHom f)).toLieModuleHom,
    toLieModuleHom_mem_jointHom.2 (hq.comp_gkModuleHom (jointHom.isIntertwiningMap_toHom f))⟩
  map_add' f f' := by ext w; simp
  map_smul' c f := by ext w; simp

@[simp]
theorem jointHomPostcomp_apply (q : M.Hom P)
    (hq : A.ρ.IsIntertwiningMap C.ρ q.toLieModuleHom.toLinearMap) (f : B.jointHom A) (w : W) :
    (jointHomPostcomp q hq f : W →ₗ⁅k,𝔤⁆ D) w = q ((f : W →ₗ⁅k,𝔤⁆ V) w) := by
  simp [jointHomPostcomp]

theorem jointHomPostcomp_injective (q : M.Hom P)
    (hq : A.ρ.IsIntertwiningMap C.ρ q.toLieModuleHom.toLinearMap) (hi : Function.Injective q) :
    Function.Injective (jointHomPostcomp (B := B) q hq) := fun f f' h ↦ by
  ext w
  exact hi (by simpa using congr(($h : W →ₗ⁅k,𝔤⁆ D) w))

@[simp]
theorem jointHomPostcomp_id :
    jointHomPostcomp (B := B) (Hom.id M) A.isIntertwiningMap_id = LinearMap.id := by
  ext f w
  simp

theorem jointHomPostcomp_comp (q : P.Hom Q) (f : M.Hom P)
    (hq : C.ρ.IsIntertwiningMap E.ρ q.toLieModuleHom.toLinearMap)
    (hf : A.ρ.IsIntertwiningMap C.ρ f.toLieModuleHom.toLinearMap) :
    jointHomPostcomp (B := B) (q.comp f) (hq.comp_gkModuleHom hf) =
      jointHomPostcomp q hq ∘ₗ jointHomPostcomp f hf := by
  ext g w
  simp

/-- Composition with a joint intertwiner `q : B → C` of the candidates. -/
def jointHomPrecomp (q : N.Hom P)
    (hq : B.ρ.IsIntertwiningMap C.ρ q.toLieModuleHom.toLinearMap) :
    C.jointHom A →ₗ[k] B.jointHom A where
  toFun f := ⟨((jointHom.toHom f).comp q).toLieModuleHom,
    toLieModuleHom_mem_jointHom.2 ((jointHom.isIntertwiningMap_toHom f).comp_gkModuleHom hq)⟩
  map_add' f f' := by ext w; simp
  map_smul' c f := by ext w; simp

@[simp]
theorem jointHomPrecomp_apply (q : N.Hom P)
    (hq : B.ρ.IsIntertwiningMap C.ρ q.toLieModuleHom.toLinearMap) (f : C.jointHom A) (w : W) :
    (jointHomPrecomp q hq f : W →ₗ⁅k,𝔤⁆ V) w = (f : D →ₗ⁅k,𝔤⁆ V) (q w) := by
  simp [jointHomPrecomp]

theorem jointHomPrecomp_injective (q : N.Hom P)
    (hq : B.ρ.IsIntertwiningMap C.ρ q.toLieModuleHom.toLinearMap) (hs : Function.Surjective q) :
    Function.Injective (jointHomPrecomp (A := A) q hq) := fun f f' h ↦ by
  ext d
  obtain ⟨w, rfl⟩ := hs d
  simpa using congr(($h : W →ₗ⁅k,𝔤⁆ V) w)

@[simp]
theorem jointHomPrecomp_id :
    jointHomPrecomp (A := A) (Hom.id N) B.isIntertwiningMap_id = LinearMap.id := by
  ext f w
  simp

theorem jointHomPrecomp_comp (q : P.Hom Q) (f : N.Hom P)
    (hq : C.ρ.IsIntertwiningMap E.ρ q.toLieModuleHom.toLinearMap)
    (hf : B.ρ.IsIntertwiningMap C.ρ f.toLieModuleHom.toLinearMap) :
    jointHomPrecomp (A := A) (q.comp f) (hq.comp_gkModuleHom hf) =
      jointHomPrecomp f hf ∘ₗ jointHomPrecomp q hq := by
  ext g w
  simp

/-- A joint intertwiner out of an irreducible action that vanishes at a nonzero vector is zero. -/
theorem IsIrreducible.jointHom_eq_zero (hB : B.IsIrreducible) (f : B.jointHom A) {w : W}
    (hw : w ≠ 0) (h : (f : W →ₗ⁅k,𝔤⁆ V) w = 0) : f = 0 := by
  have hst : B.IsStable (jointHom.toHom f).ker := B.isStable_iff.2 fun g v hv ↦ by
    rw [Hom.mem_ker, jointHom.toHom_apply] at hv ⊢
    rw [(mem_jointHom.1 f.property).2, hv, map_zero]
  have htop := hB.eq_top (jointHom.toHom f).ker hst fun hbot ↦
    hw (GKSubmodule.mem_bot.1 (hbot ▸ Hom.mem_ker.2 h))
  ext v
  exact (jointHom.toHom_apply f v).symm.trans (Hom.mem_ker.1 (htop ▸ GKSubmodule.mem_top v))

/-- A nonzero joint intertwiner out of an irreducible action is injective. -/
theorem IsIrreducible.injective_of_ne_zero (hB : B.IsIrreducible) {f : B.jointHom A}
    (hf : f ≠ 0) : Function.Injective (f : W →ₗ⁅k,𝔤⁆ V) :=
  (injective_iff_map_eq_zero _).2 fun _ h ↦
    by_contra fun hw ↦ hf (hB.jointHom_eq_zero f hw h)

/-! ### The multiplicity -/

/-- The **multiplicity** of `B` in `A`: the dimension of the space of joint intertwiners from `B`
to `A`, as an element of `ℕ∞`, which is `⊤` when that space is infinite-dimensional. -/
noncomputable def multiplicity (A : CommutingAction M G) (B : CommutingAction N G) : ℕ∞ :=
  (Module.rank k (B.jointHom A)).toENat

theorem multiplicity_def : A.multiplicity B = (Module.rank k (B.jointHom A)).toENat :=
  (rfl)

/-- When the space of joint intertwiners is finite-dimensional, the multiplicity is its
`finrank`. -/
theorem multiplicity_eq_finrank [FiniteDimensional k (B.jointHom A)] :
    A.multiplicity B = Module.finrank k (B.jointHom A) := by
  rw [multiplicity_def, ← Module.finrank_eq_rank, Cardinal.toENat_nat]

/-- The multiplicity is finite exactly when the space of joint intertwiners is
finite-dimensional. -/
theorem multiplicity_lt_top_iff :
    A.multiplicity B < ⊤ ↔ FiniteDimensional k (B.jointHom A) := by
  rw [multiplicity_def, Cardinal.toENat_lt_top, Module.rank_lt_aleph0_iff]

/-- The multiplicity vanishes exactly when every joint intertwiner is zero. -/
theorem multiplicity_eq_zero_iff : A.multiplicity B = 0 ↔ B.jointHom A = ⊥ := by
  rw [multiplicity_def, Cardinal.toENat_eq_zero, Submodule.rank_eq_zero]

/-- Enlarging the ambient module by a joint embedding does not decrease the multiplicity. -/
theorem multiplicity_le_of_injective (q : M.Hom P)
    (hq : A.ρ.IsIntertwiningMap C.ρ q.toLieModuleHom.toLinearMap) (hi : Function.Injective q) :
    A.multiplicity B ≤ C.multiplicity B := by
  simpa [multiplicity_def] using Cardinal.toENat.monotone'
    (LinearMap.lift_rank_le_of_injective _ (jointHomPostcomp_injective (B := B) q hq hi))

/-- A quotient `C` of `B` has at most the multiplicity of `B`. -/
theorem multiplicity_le_of_surjective (q : N.Hom P)
    (hq : B.ρ.IsIntertwiningMap C.ρ q.toLieModuleHom.toLinearMap) (hs : Function.Surjective q) :
    A.multiplicity C ≤ A.multiplicity B := by
  simpa [multiplicity_def] using Cardinal.toENat.monotone'
    (LinearMap.lift_rank_le_of_injective _ (jointHomPrecomp_injective (A := A) q hq hs))

/-- The multiplicity in a stable submodule is at most the multiplicity in the whole module. -/
theorem multiplicity_submodule_le (U : GKSubmodule M) (hU : A.IsStable U) :
    (A.submodule U hU).multiplicity B ≤ A.multiplicity B :=
  multiplicity_le_of_injective U.incl (A.isIntertwiningMap_incl U hU) U.incl_injective

/-- Equivalent ambient modules contain every module with the same multiplicity. -/
theorem IsEquivalent.multiplicity_eq_left (h : A.IsEquivalent C) :
    A.multiplicity B = C.multiplicity B := by
  obtain ⟨q, hq, hb⟩ := isEquivalent_iff.1 h
  obtain ⟨q', hq', hb'⟩ := isEquivalent_iff.1 h.symm
  exact (multiplicity_le_of_injective q hq hb.1).antisymm
    (multiplicity_le_of_injective q' hq' hb'.1)

/-- Equivalent modules have the same multiplicity in every ambient module. -/
theorem IsEquivalent.multiplicity_eq_right (h : B.IsEquivalent C) :
    A.multiplicity B = A.multiplicity C := by
  obtain ⟨q, hq, hb⟩ := isEquivalent_iff.1 h
  obtain ⟨q', hq', hb'⟩ := isEquivalent_iff.1 h.symm
  exact (multiplicity_le_of_surjective q' hq' hb'.2).antisymm
    (multiplicity_le_of_surjective q hq hb.2)

/-- **An irreducible action has nonzero multiplicity exactly when it embeds** in the ambient
action. -/
theorem IsIrreducible.multiplicity_ne_zero_iff (hB : B.IsIrreducible) :
    A.multiplicity B ≠ 0 ↔ ∃ f : N.Hom M,
      B.ρ.IsIntertwiningMap A.ρ f.toLieModuleHom.toLinearMap ∧ Function.Injective f := by
  rw [ne_eq, multiplicity_eq_zero_iff, ← ne_eq, Submodule.ne_bot_iff]
  constructor
  · rintro ⟨f, hf, h0⟩
    let F : B.jointHom A := ⟨f, hf⟩
    exact ⟨jointHom.toHom F, jointHom.isIntertwiningMap_toHom F,
      hB.injective_of_ne_zero (f := F) fun h ↦ h0 (by simpa [F] using congrArg Subtype.val h)⟩
  · rintro ⟨f, hf, hi⟩
    have := hB.nontrivial
    obtain ⟨w, hw⟩ := exists_ne (0 : W)
    refine ⟨f.toLieModuleHom, toLieModuleHom_mem_jointHom.2 hf, fun h ↦ hw (hi ?_)⟩
    simpa using congr($h w)

/-- An irreducible action of nonzero multiplicity is a subquotient of the ambient action. -/
theorem IsIrreducible.isSubquotientOf_of_multiplicity_ne_zero (hB : B.IsIrreducible)
    (h : A.multiplicity B ≠ 0) : B.IsSubquotientOf A :=
  let ⟨f, hf, hi⟩ := hB.multiplicity_ne_zero_iff.1 h
  isSubquotientOf_of_injective f hf hi

/-! ### Trivial actions -/

-- `Representation.invariants` is only defined for groups, while `K` and `G` are monoids here, so
-- this is not written as an intersection with `LieModule.maxTrivSubmodule`.
/-- The **joint invariants** of `A`: the vectors killed by `𝔤` and fixed by `K` and by `G`. -/
def jointInvariants (A : CommutingAction M G) : Submodule k V where
  carrier := {v | (∀ x : 𝔤, ⁅x, v⁆ = 0) ∧ (∀ a : K, M.ρ a v = v) ∧ ∀ g : G, A.ρ g v = v}
  add_mem' hv hv' := ⟨fun x ↦ by simp [hv.1, hv'.1], fun a ↦ by simp [hv.2.1, hv'.2.1],
    fun g ↦ by simp [hv.2.2, hv'.2.2]⟩
  zero_mem' := by simp
  smul_mem' c v hv := ⟨fun x ↦ by simp [hv.1], fun a ↦ by simp [hv.2.1], fun g ↦ by simp [hv.2.2]⟩

@[simp]
theorem mem_jointInvariants {v : V} :
    v ∈ A.jointInvariants ↔
      (∀ x : 𝔤, ⁅x, v⁆ = 0) ∧ (∀ a : K, M.ρ a v = v) ∧ ∀ g : G, A.ρ g v = v :=
  Iff.rfl

/-- When `𝔤`, `K` and `G` act trivially on `B`, the joint intertwiners from `B` to `A` are the
linear maps to the joint invariants of `A`. -/
def jointHomEquivOfIsTrivial (A : CommutingAction M G) (B : CommutingAction N G)
    [LieModule.IsTrivial 𝔤 W] [N.ρ.IsTrivial] [B.ρ.IsTrivial] :
    B.jointHom A ≃ₗ[k] (W →ₗ[k] A.jointInvariants) where
  toFun f := (f : W →ₗ⁅k,𝔤⁆ V).toLinearMap.codRestrict _ fun w ↦ mem_jointInvariants.2
    ⟨fun x ↦ by simp [← LieModuleHom.map_lie, trivial_lie_zero],
      fun a ↦ by simp [← (mem_jointHom.1 f.property).1, isTrivial_apply],
      fun g ↦ by simp [← (mem_jointHom.1 f.property).2, isTrivial_apply]⟩
  invFun f := ⟨{ A.jointInvariants.subtype.comp f with
      map_lie' := fun {x w} ↦ by
        simp [(mem_jointInvariants.1 (f w).property).1, trivial_lie_zero] },
    mem_jointHom.2
      ⟨fun a w ↦ by simp [(mem_jointInvariants.1 (f w).property).2.1, isTrivial_apply],
        fun g w ↦ by simp [(mem_jointInvariants.1 (f w).property).2.2, isTrivial_apply]⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

variable [LieModule.IsTrivial 𝔤 W] [N.ρ.IsTrivial] [B.ρ.IsTrivial]

@[simp]
theorem coe_jointHomEquivOfIsTrivial_apply (f : B.jointHom A) (w : W) :
    (A.jointHomEquivOfIsTrivial B f w : V) = (f : W →ₗ⁅k,𝔤⁆ V) w :=
  (rfl)

@[simp]
theorem jointHomEquivOfIsTrivial_symm_apply (f : W →ₗ[k] A.jointInvariants) (w : W) :
    ((A.jointHomEquivOfIsTrivial B).symm f : W →ₗ⁅k,𝔤⁆ V) w = f w :=
  (rfl)

/-- **The multiplicity of the trivial representation** is the dimension of the joint invariants. -/
theorem multiplicity_eq_toENat_rank_jointInvariants (h : Module.finrank k W = 1) :
    A.multiplicity B = (Module.rank k A.jointInvariants).toENat := by
  have : FiniteDimensional k W := Module.finite_of_finrank_eq_succ h
  let e : W ≃ₗ[k] k := LinearEquiv.ofFinrankEq W k (by simp [h])
  let E := (A.jointHomEquivOfIsTrivial B).trans <|
    (e.arrowCongr (.refl k A.jointInvariants)).trans (LinearMap.ringLmapEquivSelf k k _)
  simpa [multiplicity_def] using congrArg Cardinal.toENat E.lift_rank_eq

end TauCeti.GKModule.CommutingAction
