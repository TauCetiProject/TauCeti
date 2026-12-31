/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.RepresentationTheory.Invariants
public import TauCeti.RepresentationTheory.GKModule.Hom
public import TauCeti.RepresentationTheory.GKModule.Irreducible.Basic
public import TauCeti.RepresentationTheory.GKModule.Trivial
public import TauCeti.RepresentationTheory.Smooth.Basic
import Mathlib.Algebra.Lie.IdealOperations
import TauCeti.Algebra.Algebra.Subalgebra.Lattice

/-!
# Commuting actions on a `(𝔤, K)`-module

The finite adelic group acts on automorphic forms by operators commuting with the
`(𝔤, K)`-action at infinity. Only the `K`-orbits have to span finite-dimensional
spaces. Thus one cannot simply use a `(𝔤, K × G)`-module for this purpose.

A subquotient for the joint action is the target of a surjective equivariant map
from a `G`-stable `(𝔤, K)`-submodule. For an irreducible target a nonzero map suffices.
At each compact open level, admissibility tests the multiplicity of each `K`-type.
The fixed space at that level may itself be infinite-dimensional.

The stable submodules are closed under sums and intersections of arbitrary families, and the
additional action passes to the quotient by a stable submodule.

The occurrence condition is invariant under a bijective joint intertwiner of the
candidate. A joint subquotient of a smooth ambient representation is smooth,
even when the ambient representation fails the compact multiplicity test.

Every monoid acts trivially on a trivial `(𝔤, K)`-module
(`TauCeti.GKModule.CommutingAction.trivial`).

A commuting action can be restricted along a homomorphism
(`TauCeti.GKModule.CommutingAction.comp`). The central elements of `K` that act trivially on `𝔤`
give a commuting action on every `(𝔤, K)`-module
(`TauCeti.GKModule.CommutingAction.centerInfKerAction`), which commutes with all others.

The three actions are given by a family of operators indexed by `𝔤 ⊕ K ⊕ G`
(`TauCeti.GKModule.CommutingAction.operator`). The joint intertwiners are the linear maps commuting
with the operators (`Representation.IsIntertwiningMap.gkModuleHom_apply_operator` and
`TauCeti.GKModule.CommutingAction.homOfMapOperator`). Irreducibility only involves the subspaces
stable under these operators, and occurrence as a joint subquotient only involves these
subspaces and the linear maps commuting with the operators, so results on modules over an
algebra apply to joint actions through the free algebra on `𝔤 ⊕ K ⊕ G`. The stable submodules are
also the submodules over the algebra of endomorphisms that the operators generate
(`TauCeti.GKModule.CommutingAction.submoduleAdjoinOrderIso`).

## References

* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations* (1979),
  §4.6, p. 196, for the definition by occurrence as a subquotient.
-/

public section

namespace TauCeti.GKModule

variable {k 𝔤 K : Type*} [Field k] [LieRing 𝔤] [LieAlgebra k 𝔤] [Monoid K]
  {Ad : Representation k K 𝔤} [Representation.IsLieAction Ad]
  {V : Type*} [AddCommGroup V] [Module k V] [LieRingModule 𝔤 V] [LieModule k 𝔤 V]
  {W : Type*} [AddCommGroup W] [Module k W] [LieRingModule 𝔤 W] [LieModule k 𝔤 W]
  {D : Type*} [AddCommGroup D] [Module k D] [LieRingModule 𝔤 D] [LieModule k 𝔤 D]

/-- A representation of a monoid `G` by endomorphisms of the `(𝔤, K)`-module `M`. -/
structure CommutingAction (M : GKModule Ad V) (G : Type*) [Monoid G] where
  /-- The additional action on the underlying vector space. -/
  ρ : Representation k G V
  /-- The additional action commutes with the Lie algebra action. -/
  map_lie (g : G) (x : 𝔤) (v : V) : ρ g ⁅x, v⁆ = ⁅x, ρ g v⁆
  /-- The additional action commutes with the action of `K`. -/
  map_ρ (g : G) (a : K) (v : V) : ρ g (M.ρ a v) = M.ρ a (ρ g v)

namespace CommutingAction

variable {M : GKModule Ad V} {N : GKModule Ad W} {P : GKModule Ad D} {G : Type*}

section Monoid

variable [Monoid G] (A : CommutingAction M G) (B : CommutingAction N G)

@[ext]
theorem ext {A A' : CommutingAction M G} (h : A.ρ = A'.ρ) : A = A' := by
  cases A
  cases A'
  congr

/-- An element of `G` acts by an endomorphism of the `(𝔤, K)`-module. -/
def toHom (g : G) : M.Hom M where
  toLinearMap := A.ρ g
  map_lie' := A.map_lie g _ _
  map_ρ := A.map_ρ g

@[simp]
theorem toHom_apply (g : G) (v : V) : A.toHom g v = A.ρ g v :=
  (rfl)

@[simp]
theorem toHom_one : A.toHom 1 = Hom.id M :=
  Hom.ext fun v ↦ by simp

@[simp]
theorem toHom_mul (g h : G) : A.toHom (g * h) = (A.toHom g).comp (A.toHom h) :=
  Hom.ext fun v ↦ by simp

/-- The commuting action of a monoid `H` obtained by restriction along `φ : H →* G`. -/
def comp {H : Type*} [Monoid H] (φ : H →* G) : CommutingAction M H where
  ρ := A.ρ.comp φ
  map_lie h := A.map_lie (φ h)
  map_ρ h := A.map_ρ (φ h)

@[simp]
theorem comp_ρ {H : Type*} [Monoid H] (φ : H →* G) : (A.comp φ).ρ = A.ρ.comp φ :=
  (rfl)

@[simp]
theorem comp_id : A.comp (MonoidHom.id G) = A :=
  ext (by simp)

@[simp]
theorem comp_comp {H H' : Type*} [Monoid H] [Monoid H'] (φ : H →* G) (ψ : H' →* H) :
    (A.comp φ).comp ψ = A.comp (φ.comp ψ) :=
  ext (by simp [MonoidHom.comp_assoc])

/-- Actions that commute still commute after one is restricted along a homomorphism. -/
theorem commute_comp {A : CommutingAction M G} {H : Type*} [Monoid H] {C : CommutingAction M H}
    (hC : ∀ h g, Commute (C.ρ h) (A.ρ g)) {H' : Type*} [Monoid H'] (ψ : H' →* H) (h : H')
    (g : G) : Commute ((C.comp ψ).ρ h) (A.ρ g) := by
  simpa using hC (ψ h) g

/-- A `(𝔤, K)`-submodule is stable if the additional action preserves it. -/
def IsStable (U : GKSubmodule M) : Prop :=
  ∀ (g : G) ⦃v : V⦄, v ∈ U → A.ρ g v ∈ U

theorem isStable_iff {U : GKSubmodule M} :
    A.IsStable U ↔ ∀ (g : G) ⦃v : V⦄, v ∈ U → A.ρ g v ∈ U :=
  Iff.rfl

/-- Restrict the commuting action to a stable submodule. -/
def submodule (U : GKSubmodule M) (hU : A.IsStable U) : (M.submodule U).CommutingAction G where
  ρ := A.ρ.subrepresentation U.toLieSubmodule.toSubmodule fun g _ hv ↦ hU g hv
  map_lie g x v := Subtype.ext (A.map_lie g x v)
  map_ρ g a v := by
    apply Subtype.ext
    rw [submodule_ρ_apply_coe]
    exact (congrArg (A.ρ g) (M.submodule_ρ_apply_coe U a v)).trans (A.map_ρ g a v)

@[simp]
theorem submodule_ρ_apply_coe (U : GKSubmodule M) (hU : A.IsStable U) (g : G)
    (v : U.toLieSubmodule) : ((A.submodule U hU).ρ g v : V) = A.ρ g v :=
  (rfl)

variable {A} in
/-- A stable submodule remains stable when the action is restricted along a homomorphism. -/
theorem IsStable.comp {U : GKSubmodule M} (hU : A.IsStable U) {H : Type*} [Monoid H]
    (φ : H →* G) : (A.comp φ).IsStable U :=
  fun h _ hv ↦ by simpa using hU (φ h) hv

/-- Restriction along a homomorphism commutes with passing to a stable submodule. -/
theorem submodule_comp (U : GKSubmodule M) (hU : A.IsStable U) {H : Type*} [Monoid H]
    (φ : H →* G) : (A.comp φ).submodule U (hU.comp φ) = (A.submodule U hU).comp φ :=
  ext (MonoidHom.ext fun h ↦ LinearMap.ext fun v ↦ Subtype.ext (by simp))

/-- The inclusion of a stable submodule intertwines the extra action. -/
theorem isIntertwiningMap_incl (U : GKSubmodule M) (hU : A.IsStable U) :
    (A.submodule U hU).ρ.IsIntertwiningMap A.ρ U.incl.toLieModuleHom.toLinearMap := by
  refine ⟨fun g v ↦ ?_⟩
  rw [LieModuleHom.coe_toLinearMap, Hom.coe_toLieModuleHom, GKSubmodule.coe_incl]
  exact A.submodule_ρ_apply_coe U hU g v

@[simp]
theorem isStable_bot : A.IsStable ⊥ := fun g v hv ↦ by
  rw [GKSubmodule.mem_bot] at hv ⊢
  rw [hv, map_zero]

@[simp]
theorem isStable_top : A.IsStable ⊤ := fun _ _ _ ↦ GKSubmodule.mem_top _

variable {A} in
theorem IsStable.inf {U U' : GKSubmodule M} (hU : A.IsStable U) (hU' : A.IsStable U') :
    A.IsStable (U ⊓ U') := fun g _ hv ↦
  GKSubmodule.mem_inf.2 ((GKSubmodule.mem_inf.1 hv).imp (@hU g _) (@hU' g _))

variable {A} in
theorem IsStable.sup {U U' : GKSubmodule M} (hU : A.IsStable U) (hU' : A.IsStable U') :
    A.IsStable (U ⊔ U') := fun g v hv ↦ by
  obtain ⟨x, hx, y, hy, rfl⟩ := GKSubmodule.mem_sup.1 hv
  rw [map_add]
  exact GKSubmodule.mem_sup.2 ⟨_, hU g hx, _, hU' g hy, rfl⟩

variable {A} in
theorem isStable_sInf {S : Set (GKSubmodule M)} (hS : ∀ U ∈ S, A.IsStable U) :
    A.IsStable (sInf S) := fun g _ hv ↦
  GKSubmodule.mem_sInf.2 fun U hU ↦ hS U hU g (GKSubmodule.mem_sInf.1 hv U hU)

variable {A} in
theorem isStable_iInf {ι : Sort*} {U : ι → GKSubmodule M} (hU : ∀ i, A.IsStable (U i)) :
    A.IsStable (⨅ i, U i) :=
  isStable_sInf (Set.forall_mem_range.2 hU)

variable {A} in
theorem isStable_iSup {ι : Sort*} {U : ι → GKSubmodule M} (hU : ∀ i, A.IsStable (U i)) :
    A.IsStable (⨆ i, U i) := fun g v hv ↦ by
  rw [← GKSubmodule.mem_toLieSubmodule] at hv ⊢
  rw [GKSubmodule.toLieSubmodule_iSup] at hv ⊢
  refine LieSubmodule.iSup_induction _ (motive := fun v ↦ A.ρ g v ∈ ⨆ i, (U i).toLieSubmodule) hv
    (fun i v hv ↦ LieSubmodule.mem_iSup_of_mem i (hU i g hv)) ?_ fun v w hv hw ↦ ?_
  · rw [map_zero]
    exact zero_mem _
  · rw [map_add]
    exact add_mem hv hw

variable {A} in
theorem isStable_sSup {S : Set (GKSubmodule M)} (hS : ∀ U ∈ S, A.IsStable U) :
    A.IsStable (sSup S) := by
  rw [sSup_eq_iSup']
  exact isStable_iSup fun U ↦ hS U U.property

/-- The commuting action on the quotient by a stable submodule. -/
def quotient (U : GKSubmodule M) (hU : A.IsStable U) : (M.quotient U).CommutingAction G where
  ρ := A.ρ.quotient U.toLieSubmodule.toSubmodule fun g _ hv ↦ hU g hv
  map_lie g x v := by
    obtain ⟨v, rfl⟩ := LieSubmodule.Quotient.surjective_mk' _ v
    -- Both sides reduce to the image of the corresponding side of `A.map_lie g x v`: the Lie
    -- quotient and the quotient module of the representation agree only up to unfolding.
    exact congrArg (Submodule.Quotient.mk (p := U.toLieSubmodule.toSubmodule)) (A.map_lie g x v)
  map_ρ g a v := by
    obtain ⟨v, rfl⟩ := LieSubmodule.Quotient.surjective_mk' _ v
    rw [LieSubmodule.Quotient.mk'_apply, M.quotient_ρ_apply_mk]
    -- As above, for the two sides of `A.map_ρ g a v`.
    exact (congrArg (Submodule.Quotient.mk (p := U.toLieSubmodule.toSubmodule))
      (A.map_ρ g a v)).trans (M.quotient_ρ_apply_mk U a (A.ρ g v)).symm

@[simp]
theorem quotient_ρ_apply_mk (U : GKSubmodule M) (hU : A.IsStable U) (g : G) (v : V) :
    (A.quotient U hU).ρ g (LieSubmodule.Quotient.mk v) = LieSubmodule.Quotient.mk (A.ρ g v) :=
  (rfl)

/-- Restriction along a homomorphism commutes with passing to the quotient by a stable submodule. -/
theorem quotient_comp (U : GKSubmodule M) (hU : A.IsStable U) {H : Type*} [Monoid H]
    (φ : H →* G) : (A.comp φ).quotient U (hU.comp φ) = (A.quotient U hU).comp φ := by
  refine ext (MonoidHom.ext fun h ↦ LinearMap.ext fun v ↦ ?_)
  obtain ⟨v, rfl⟩ := LieSubmodule.Quotient.surjective_mk' _ v
  simp

/-- The projection onto the quotient by a stable submodule intertwines the extra action. -/
theorem isIntertwiningMap_mkQ (U : GKSubmodule M) (hU : A.IsStable U) :
    A.ρ.IsIntertwiningMap (A.quotient U hU).ρ U.mkQ.toLieModuleHom.toLinearMap := by
  refine ⟨fun g v ↦ ?_⟩
  simp only [LieModuleHom.coe_toLinearMap, Hom.coe_toLieModuleHom, GKSubmodule.mkQ_apply,
    quotient_ρ_apply_mk]

variable (Ad G) in
/-- The trivial action of `G` on a trivial `(𝔤, K)`-module. -/
def trivial (U : Type*) [AddCommGroup U] [Module k U] :
    (GKModule.trivial Ad U).CommutingAction G where
  ρ := Representation.trivial k G _
  map_lie _ x v := by simp
  map_ρ _ a v := by simp

theorem trivial_ρ (U : Type*) [AddCommGroup U] [Module k U] :
    (trivial Ad G U).ρ = Representation.trivial k G (TrivialLieModule k 𝔤 U) :=
  (rfl)

@[simp]
theorem trivial_ρ_apply (U : Type*) [AddCommGroup U] [Module k U] (g : G)
    (u : TrivialLieModule k 𝔤 U) : (trivial Ad G U).ρ g u = u := by
  rw [trivial_ρ, Representation.trivial_apply]

instance (U : Type*) [AddCommGroup U] [Module k U] : (trivial Ad G U).ρ.IsTrivial := by
  rw [trivial_ρ]
  infer_instance

/-- Irreducibility for the joint action of `𝔤`, `K` and `G`. -/
structure IsIrreducible : Prop where
  /-- An irreducible representation is nonzero. -/
  nontrivial : Nontrivial V
  /-- No proper nonzero submodule is stable under all three actions. -/
  eq_top : ∀ U : GKSubmodule M, A.IsStable U → U ≠ ⊥ → U = ⊤

/-- Irreducibility for `(𝔤, K)` alone suffices for joint irreducibility. -/
theorem isIrreducible (h : M.IsIrreducible) : A.IsIrreducible :=
  ⟨h.nontrivial, fun U _ hU ↦ (h.eq_bot_or_eq_top U).resolve_left hU⟩

/-- `B` occurs as a subquotient of `A` for the three actions simultaneously. -/
def IsSubquotientOf (B : CommutingAction N G) (A : CommutingAction M G) : Prop :=
  ∃ (U : GKSubmodule M) (hU : A.IsStable U) (f : (M.submodule U).Hom N),
    (A.submodule U hU).ρ.IsIntertwiningMap B.ρ f.toLieModuleHom.toLinearMap ∧
      Function.Surjective f

theorem isSubquotientOf_iff :
    B.IsSubquotientOf A ↔
      ∃ (U : GKSubmodule M) (hU : A.IsStable U) (f : (M.submodule U).Hom N),
        (A.submodule U hU).ρ.IsIntertwiningMap B.ρ f.toLieModuleHom.toLinearMap ∧
          Function.Surjective f :=
  Iff.rfl

variable {A B} {C : CommutingAction P G}

theorem isIntertwiningMap_id (A : CommutingAction M G) :
    A.ρ.IsIntertwiningMap A.ρ (Hom.id M).toLieModuleHom.toLinearMap := by
  refine ⟨fun g v ↦ ?_⟩
  simp only [LieModuleHom.coe_toLinearMap, Hom.coe_toLieModuleHom, Hom.id_apply]

/-- A joint intertwiner, as a function on the `(𝔤, K)`-module, commutes with the additional
action. -/
theorem _root_.Representation.IsIntertwiningMap.isIntertwining_gkModuleHom {f : M.Hom N}
    (hf : A.ρ.IsIntertwiningMap B.ρ f.toLieModuleHom.toLinearMap) (g : G) (v : V) :
    f (A.ρ g v) = B.ρ g (f v) := by
  simpa only [LieModuleHom.coe_toLinearMap, Hom.coe_toLieModuleHom] using hf.isIntertwining g v

/-- The zero morphism is a joint intertwiner. -/
theorem isIntertwiningMap_zero (A : CommutingAction M G) (B : CommutingAction N G) :
    A.ρ.IsIntertwiningMap B.ρ (0 : M.Hom N).toLieModuleHom.toLinearMap := by
  refine ⟨fun g v ↦ ?_⟩
  simp

/-- The sum of two joint intertwiners is a joint intertwiner. -/
theorem _root_.Representation.IsIntertwiningMap.add_gkModuleHom {f f' : M.Hom N}
    (hf : A.ρ.IsIntertwiningMap B.ρ f.toLieModuleHom.toLinearMap)
    (hf' : A.ρ.IsIntertwiningMap B.ρ f'.toLieModuleHom.toLinearMap) :
    A.ρ.IsIntertwiningMap B.ρ (f + f').toLieModuleHom.toLinearMap := by
  refine ⟨fun g v ↦ ?_⟩
  simp [hf.isIntertwining_gkModuleHom g v, hf'.isIntertwining_gkModuleHom g v]

/-- The negative of a joint intertwiner is a joint intertwiner. -/
theorem _root_.Representation.IsIntertwiningMap.neg_gkModuleHom {f : M.Hom N}
    (hf : A.ρ.IsIntertwiningMap B.ρ f.toLieModuleHom.toLinearMap) :
    A.ρ.IsIntertwiningMap B.ρ (-f).toLieModuleHom.toLinearMap := by
  refine ⟨fun g v ↦ ?_⟩
  simp [hf.isIntertwining_gkModuleHom g v]

/-- The difference of two joint intertwiners is a joint intertwiner. -/
theorem _root_.Representation.IsIntertwiningMap.sub_gkModuleHom {f f' : M.Hom N}
    (hf : A.ρ.IsIntertwiningMap B.ρ f.toLieModuleHom.toLinearMap)
    (hf' : A.ρ.IsIntertwiningMap B.ρ f'.toLieModuleHom.toLinearMap) :
    A.ρ.IsIntertwiningMap B.ρ (f - f').toLieModuleHom.toLinearMap := by
  refine ⟨fun g v ↦ ?_⟩
  simp [hf.isIntertwining_gkModuleHom g v, hf'.isIntertwining_gkModuleHom g v]

/-- A scalar multiple of a joint intertwiner is a joint intertwiner. -/
theorem _root_.Representation.IsIntertwiningMap.smul_gkModuleHom {f : M.Hom N}
    (hf : A.ρ.IsIntertwiningMap B.ρ f.toLieModuleHom.toLinearMap) (c : k) :
    A.ρ.IsIntertwiningMap B.ρ (c • f).toLieModuleHom.toLinearMap := by
  refine ⟨fun g v ↦ ?_⟩
  simp [hf.isIntertwining_gkModuleHom g v]

/-- A finite sum of joint intertwiners is a joint intertwiner. -/
theorem _root_.Representation.IsIntertwiningMap.sum_gkModuleHom {ι : Type*} {s : Finset ι}
    {f : ι → M.Hom N}
    (hf : ∀ i ∈ s, A.ρ.IsIntertwiningMap B.ρ (f i).toLieModuleHom.toLinearMap) :
    A.ρ.IsIntertwiningMap B.ρ (∑ i ∈ s, f i).toLieModuleHom.toLinearMap := by
  refine ⟨fun g v ↦ ?_⟩
  simp [Finset.sum_congr rfl fun i hi ↦ (hf i hi).isIntertwining_gkModuleHom g v]

/-- If two actions on a `(𝔤, K)`-module commute, the operators of one are joint endomorphisms for
the other. -/
theorem isIntertwiningMap_toHom {H : Type*} [Monoid H] (C : CommutingAction M H) {h : H}
    (hC : ∀ g, Commute (C.ρ h) (A.ρ g)) :
    A.ρ.IsIntertwiningMap A.ρ (C.toHom h).toLieModuleHom.toLinearMap := by
  refine ⟨fun g v ↦ ?_⟩
  simp only [LieModuleHom.coe_toLinearMap, Hom.coe_toLieModuleHom, toHom_apply]
  simpa using LinearMap.congr_fun (hC g).eq v

/-- The composition of joint intertwiners is a joint intertwiner. -/
theorem _root_.Representation.IsIntertwiningMap.comp_gkModuleHom {q : N.Hom P} {f : M.Hom N}
    (hq : B.ρ.IsIntertwiningMap C.ρ q.toLieModuleHom.toLinearMap)
    (hf : A.ρ.IsIntertwiningMap B.ρ f.toLieModuleHom.toLinearMap) :
    A.ρ.IsIntertwiningMap C.ρ (q.comp f).toLieModuleHom.toLinearMap := by
  refine ⟨fun g v ↦ ?_⟩
  rw [LieModuleHom.coe_toLinearMap, Hom.coe_toLieModuleHom, Hom.comp_apply, Hom.comp_apply,
    hf.isIntertwining_gkModuleHom, hq.isIntertwining_gkModuleHom]

/-- A joint intertwiner with image in a stable submodule intertwines the restricted action. -/
theorem _root_.Representation.IsIntertwiningMap.codRestrict_gkModuleHom {f : M.Hom N}
    (hf : A.ρ.IsIntertwiningMap B.ρ f.toLieModuleHom.toLinearMap)
    {U : GKSubmodule N} (hU : B.IsStable U) (h : ∀ v, f v ∈ U) :
    A.ρ.IsIntertwiningMap (B.submodule U hU).ρ (f.codRestrict U h).toLieModuleHom.toLinearMap := by
  refine ⟨fun g v ↦ ?_⟩
  apply Subtype.ext
  simp only [LieModuleHom.coe_toLinearMap, Hom.coe_toLieModuleHom,
    submodule_ρ_apply_coe, Hom.codRestrict_apply_coe]
  exact hf.isIntertwining_gkModuleHom g v

/-- The image of a joint intertwiner is stable under the additional action. -/
theorem _root_.Representation.IsIntertwiningMap.isStable_range {f : M.Hom N}
    (hf : A.ρ.IsIntertwiningMap B.ρ f.toLieModuleHom.toLinearMap) :
    B.IsStable f.range := by
  intro g w hw
  have h : Function.Semiconj f (A.ρ g) (B.ρ g) := hf.isIntertwining_gkModuleHom g
  exact Hom.mem_range.mpr (h.mapsTo_range (Hom.mem_range.mp hw))

/-- A joint intertwiner stays one when its codomain is restricted to its range. -/
theorem _root_.Representation.IsIntertwiningMap.rangeRestrict_gkModuleHom {f : M.Hom N}
    (hf : A.ρ.IsIntertwiningMap B.ρ f.toLieModuleHom.toLinearMap) :
    A.ρ.IsIntertwiningMap (B.submodule f.range hf.isStable_range).ρ
      f.rangeRestrict.toLieModuleHom.toLinearMap := by
  refine ⟨fun g v ↦ Subtype.ext ?_⟩
  simp only [LieModuleHom.coe_toLinearMap, Hom.coe_toLieModuleHom,
    submodule_ρ_apply_coe, Hom.rangeRestrict_apply_coe]
  exact hf.isIntertwining_gkModuleHom g v

/-- The inverse image of a stable submodule under a joint intertwiner is stable. -/
theorem _root_.Representation.IsIntertwiningMap.isStable_comap {f : M.Hom N}
    (hf : A.ρ.IsIntertwiningMap B.ρ f.toLieModuleHom.toLinearMap)
    {U : GKSubmodule N} (hU : B.IsStable U) : A.IsStable (U.comap f) := by
  intro g v hv
  rw [GKSubmodule.mem_comap, hf.isIntertwining_gkModuleHom]
  exact hU g (GKSubmodule.mem_comap.mp hv)

/-- The kernel of a joint intertwiner is stable under the additional action. -/
theorem _root_.Representation.IsIntertwiningMap.isStable_ker {f : M.Hom N}
    (hf : A.ρ.IsIntertwiningMap B.ρ f.toLieModuleHom.toLinearMap) : A.IsStable f.ker := by
  intro g v hv
  rw [Hom.mem_ker] at hv ⊢
  rw [hf.isIntertwining_gkModuleHom, hv, map_zero]

/-- Subtracting a scalar from a joint endomorphism gives a joint endomorphism. -/
theorem _root_.Representation.IsIntertwiningMap.sub_smul_id_gkModuleHom {f : M.Hom M}
    (hf : A.ρ.IsIntertwiningMap A.ρ f.toLieModuleHom.toLinearMap) (c : k) :
    A.ρ.IsIntertwiningMap A.ρ (f - c • Hom.id M).toLieModuleHom.toLinearMap :=
  hf.sub_gkModuleHom (A.isIntertwiningMap_id.smul_gkModuleHom c)

/-- The eigenspaces of a joint endomorphism are stable under the additional action. -/
theorem _root_.Representation.IsIntertwiningMap.isStable_eigenspace {f : M.Hom M}
    (hf : A.ρ.IsIntertwiningMap A.ρ f.toLieModuleHom.toLinearMap) (c : k) :
    A.IsStable (f.eigenspace c) := by
  intro g v hv
  rw [Hom.mem_eigenspace, hf.isIntertwining_gkModuleHom, Hom.mem_eigenspace.mp hv, map_smul]

/-- A joint intertwiner that factors through a surjective joint intertwiner has a factor which
is a joint intertwiner. -/
theorem _root_.Representation.IsIntertwiningMap.liftOfSurjective_gkModuleHom {q : M.Hom P}
    {f : M.Hom N} (hq : A.ρ.IsIntertwiningMap C.ρ q.toLieModuleHom.toLinearMap)
    (hf : A.ρ.IsIntertwiningMap B.ρ f.toLieModuleHom.toLinearMap)
    (hs : Function.Surjective q) (h : q.ker ≤ f.ker) :
    C.ρ.IsIntertwiningMap B.ρ (q.liftOfSurjective hs f h).toLieModuleHom.toLinearMap := by
  refine ⟨fun g w ↦ ?_⟩
  obtain ⟨v, rfl⟩ := hs w
  rw [LieModuleHom.coe_toLinearMap, Hom.coe_toLieModuleHom, ← hq.isIntertwining_gkModuleHom,
    Hom.liftOfSurjective_apply, Hom.liftOfSurjective_apply]
  exact hf.isIntertwining_gkModuleHom g v

/-- Any nonzero joint intertwiner to an irreducible target is surjective. -/
theorem IsIrreducible.surjective_of_exists_ne_zero (hB : B.IsIrreducible) {f : M.Hom N}
    (hf : A.ρ.IsIntertwiningMap B.ρ f.toLieModuleHom.toLinearMap)
    (hne : ∃ v, f v ≠ 0) : Function.Surjective f := by
  apply Hom.range_eq_top_iff.mp
  apply hB.eq_top _ hf.isStable_range
  obtain ⟨v, hv⟩ := hne
  have hm : f v ∈ f.range := Hom.mem_range.mpr ⟨v, rfl⟩
  intro h
  rw [h, GKSubmodule.mem_bot] at hm
  exact hv hm

/-- To detect an irreducible subquotient it suffices to find a nonzero joint
intertwiner from a stable submodule. -/
theorem isSubquotientOf_iff_exists_ne_zero (hB : B.IsIrreducible) :
    B.IsSubquotientOf A ↔
      ∃ (U : GKSubmodule M) (hU : A.IsStable U) (f : (M.submodule U).Hom N),
        (A.submodule U hU).ρ.IsIntertwiningMap B.ρ f.toLieModuleHom.toLinearMap ∧
          ∃ v, f v ≠ 0 := by
  constructor
  · rintro ⟨U, hU, f, hf, hs⟩
    have : Nontrivial W := hB.nontrivial
    obtain ⟨w, hw⟩ := exists_ne (0 : W)
    obtain ⟨v, rfl⟩ := hs w
    exact ⟨U, hU, f, hf, v, hw⟩
  · rintro ⟨U, hU, f, hf, hn⟩
    exact ⟨U, hU, f, hf, hB.surjective_of_exists_ne_zero hf hn⟩

/-- A quotient of a subquotient is still a subquotient. -/
theorem IsSubquotientOf.of_surjective (h : B.IsSubquotientOf A) (q : N.Hom P)
    (hq : B.ρ.IsIntertwiningMap C.ρ q.toLieModuleHom.toLinearMap) (hs : Function.Surjective q) :
    C.IsSubquotientOf A := by
  obtain ⟨U, hU, f, hf, hf'⟩ := h
  refine ⟨U, hU, q.comp f, hq.comp_gkModuleHom hf, ?_⟩
  rw [Hom.coe_comp]
  exact hs.comp hf'

/-- An element of `G` acting on the ambient module by a scalar acts on every joint subquotient by
the same scalar. -/
theorem IsSubquotientOf.apply_eq_smul (h : B.IsSubquotientOf A) {g : G} {c : k}
    (hc : ∀ v, A.ρ g v = c • v) (w : W) : B.ρ g w = c • w := by
  obtain ⟨U, hU, f, hf, hs⟩ := h
  obtain ⟨v, rfl⟩ := hs w
  rw [← hf.isIntertwining_gkModuleHom, ← map_smul]
  congr 1
  exact Subtype.ext (by rw [submodule_ρ_apply_coe, hc, LieSubmodule.coe_smul])

/-- Occurrence as a joint subquotient is preserved by restriction along a homomorphism `H →* G`. -/
theorem IsSubquotientOf.comp (h : B.IsSubquotientOf A) {H : Type*} [Monoid H] (φ : H →* G) :
    (B.comp φ).IsSubquotientOf (A.comp φ) := by
  obtain ⟨U, hU, f, hf, hs⟩ := h
  refine ⟨U, hU.comp φ, f, ?_, hs⟩
  rw [submodule_comp]
  exact ⟨fun h v ↦ by simpa using hf.isIntertwining (φ h) v⟩

/-- An irreducible joint action stays irreducible on a nonzero quotient. -/
theorem IsIrreducible.of_surjective [Nontrivial D] (hB : B.IsIrreducible)
    (q : N.Hom P) (hq : B.ρ.IsIntertwiningMap C.ρ q.toLieModuleHom.toLinearMap)
    (hs : Function.Surjective q) : C.IsIrreducible := by
  refine ⟨inferInstance, fun U hu hn ↦ ?_⟩
  let T := U.comap q
  have ht : B.IsStable T := hq.isStable_comap hu
  have hr : q.toLieModuleHom.range = ⊤ := (LieModuleHom.range_eq_top q.toLieModuleHom).mpr hs
  have him : T.toLieSubmodule.map q.toLieModuleHom = U.toLieSubmodule := by
    rw [GKSubmodule.toLieSubmodule_comap]
    exact LieSubmodule.map_comap_eq U.toLieSubmodule q.toLieModuleHom (by rw [hr]; exact le_top)
  have hne : T ≠ ⊥ := by
    intro he
    apply hn
    apply GKSubmodule.toLieSubmodule_injective
    rw [← him, he, GKSubmodule.toLieSubmodule_bot, LieSubmodule.map_bot,
      GKSubmodule.toLieSubmodule_bot]
  apply GKSubmodule.toLieSubmodule_injective
  rw [← him, hB.eq_top T ht hne, GKSubmodule.toLieSubmodule_top, LieModuleHom.map_top,
    hr, GKSubmodule.toLieSubmodule_top]

/-- The inverse of a bijective joint intertwiner commutes with the three actions. -/
theorem isIntertwiningMap_inverse (q : N.Hom P)
    (hq : B.ρ.IsIntertwiningMap C.ρ q.toLieModuleHom.toLinearMap)
    (hb : Function.Bijective q) :
    C.ρ.IsIntertwiningMap B.ρ (q.inverse hb).toLieModuleHom.toLinearMap := by
  refine ⟨fun g ↦ ?_⟩
  rw [LieModuleHom.coe_toLinearMap, Hom.coe_toLieModuleHom]
  exact Function.Semiconj.inverse_left (hq.isIntertwining_gkModuleHom g)
    (q.inverse_apply_apply hb) (q.apply_inverse_apply hb)

/-- Changing the candidate by a bijective joint intertwiner preserves occurrence. -/
theorem isSubquotientOf_iff_of_bijective (q : N.Hom P)
    (hq : B.ρ.IsIntertwiningMap C.ρ q.toLieModuleHom.toLinearMap)
    (hb : Function.Bijective q) : B.IsSubquotientOf A ↔ C.IsSubquotientOf A := by
  exact ⟨fun h ↦ h.of_surjective q hq hb.2, fun h ↦
    h.of_surjective (q.inverse hb) (isIntertwiningMap_inverse q hq hb) (q.inverse_bijective hb).2⟩

/-- A joint embedding exhibits its source as a subquotient of its target. -/
theorem isSubquotientOf_of_injective (q : N.Hom P)
    (hq : B.ρ.IsIntertwiningMap C.ρ q.toLieModuleHom.toLinearMap)
    (hi : Function.Injective q) : B.IsSubquotientOf C := by
  have hb := Hom.rangeRestrict_bijective hi
  exact ⟨_, hq.isStable_range, q.rangeRestrict.inverse hb,
    isIntertwiningMap_inverse _ hq.rangeRestrict_gkModuleHom hb,
    (q.rangeRestrict.inverse_bijective hb).2⟩

/-- Every stable submodule occurs as a joint subquotient. -/
theorem isSubquotientOf_submodule (A : CommutingAction M G) (U : GKSubmodule M)
    (hU : A.IsStable U) : (A.submodule U hU).IsSubquotientOf A :=
  isSubquotientOf_of_injective U.incl (A.isIntertwiningMap_incl U hU) U.incl_injective

/-- Every joint action is a subquotient of itself. -/
@[simp]
theorem IsSubquotientOf.refl (A : CommutingAction M G) : A.IsSubquotientOf A := by
  refine isSubquotientOf_of_injective (Hom.id M) A.isIntertwiningMap_id ?_
  rw [Hom.coe_id]
  exact Function.injective_id

/-- Enlarging the ambient module by a joint embedding preserves occurrence. -/
theorem IsSubquotientOf.of_injective (h : B.IsSubquotientOf A) (q : M.Hom P)
    (hq : A.ρ.IsIntertwiningMap C.ρ q.toLieModuleHom.toLinearMap)
    (hi : Function.Injective q) : B.IsSubquotientOf C := by
  obtain ⟨U, hU, f, hf, hs⟩ := h
  have he := isSubquotientOf_of_injective (q.comp U.incl)
    (hq.comp_gkModuleHom (A.isIntertwiningMap_incl U hU))
    (by rw [Hom.coe_comp]; exact hi.comp U.incl_injective)
  exact he.of_surjective f hf hs

/-- Every quotient by a stable submodule occurs as a joint subquotient. -/
theorem isSubquotientOf_quotient (A : CommutingAction M G) (U : GKSubmodule M)
    (hU : A.IsStable U) : (A.quotient U hU).IsSubquotientOf A :=
  (IsSubquotientOf.refl A).of_surjective U.mkQ (A.isIntertwiningMap_mkQ U hU) U.mkQ_surjective

/-- Occurrence in a stable submodule passes to a larger one. -/
theorem IsSubquotientOf.of_le {U U' : GKSubmodule M} {hU : A.IsStable U}
    (h : B.IsSubquotientOf (A.submodule U hU)) (hU' : A.IsStable U') (hle : U ≤ U') :
    B.IsSubquotientOf (A.submodule U' hU') := by
  have hm (v : U.toLieSubmodule) : U.incl v ∈ U' := by
    rw [GKSubmodule.coe_incl]
    exact hle v.property
  refine h.of_injective (U.incl.codRestrict U' hm)
    ((A.isIntertwiningMap_incl U hU).codRestrict_gkModuleHom hU' hm) fun v w hvw ↦ ?_
  simpa only [Hom.codRestrict_apply_coe, GKSubmodule.coe_incl, SetLike.coe_eq_coe]
    using congrArg Subtype.val hvw

/-- Subquotients of subquotients are subquotients. -/
theorem IsSubquotientOf.trans (h : B.IsSubquotientOf A) (h' : A.IsSubquotientOf C) :
    B.IsSubquotientOf C := by
  obtain ⟨U, hU, f, hf, sf⟩ := h
  obtain ⟨T, hT, q, hq, sq⟩ := h'
  have hpre : (A.submodule U hU).IsSubquotientOf (C.submodule T hT) := by
    let r := q.comp (U.comap q).incl
    have hr (v : (U.comap q).toLieSubmodule) : r v ∈ U := by
      simp only [r, Hom.comp_apply, GKSubmodule.coe_incl]
      exact GKSubmodule.mem_comap.mp v.property
    have hs := hq.isStable_comap hU
    have hi := (C.submodule T hT).isIntertwiningMap_incl (U.comap q) hs
    refine ⟨_, hs, r.codRestrict U hr, (hq.comp_gkModuleHom hi).codRestrict_gkModuleHom hU hr, ?_⟩
    intro u
    obtain ⟨t, ht⟩ := sq u.val
    have ht' : t ∈ U.comap q := GKSubmodule.mem_comap.mpr (ht.symm ▸ u.property)
    refine ⟨⟨t, ht'⟩, Subtype.ext ?_⟩
    simpa only [Hom.codRestrict_apply_coe, r, Hom.comp_apply, GKSubmodule.coe_incl] using ht
  exact (hpre.of_injective T.incl (C.isIntertwiningMap_incl T hT)
    T.incl_injective).of_surjective f hf sf

/-! ### The operators of a joint action -/

/-- The operators of a joint action, indexed by the disjoint union of `𝔤`, `K` and `G`. A joint
submodule is a subspace stable under these operators, and a joint intertwiner is a linear map
commuting with them. -/
def operator (A : CommutingAction M G) : 𝔤 ⊕ K ⊕ G → Module.End k V :=
  Sum.elim (LieModule.toEnd k 𝔤 V) (Sum.elim M.ρ A.ρ)

@[simp]
theorem operator_inl (A : CommutingAction M G) (x : 𝔤) :
    A.operator (.inl x) = LieModule.toEnd k 𝔤 V x :=
  (rfl)

@[simp]
theorem operator_inr_inl (A : CommutingAction M G) (g : K) :
    A.operator (.inr (.inl g)) = M.ρ g :=
  (rfl)

@[simp]
theorem operator_inr_inr (A : CommutingAction M G) (g : G) :
    A.operator (.inr (.inr g)) = A.ρ g :=
  (rfl)

/-- For commutative `𝔤` and `G` and commuting operators of `K`, with `K` acting trivially on `𝔤`,
the operators of the joint action commute. -/
theorem commute_operator [IsLieAbelian 𝔤] [Ad.IsTrivial] [IsMulCommutative G]
    (A : CommutingAction M G) (hK : ∀ a b, Commute (M.ρ a) (M.ρ b)) (i j : 𝔤 ⊕ K ⊕ G) :
    Commute (A.operator i) (A.operator j) := by
  refine LinearMap.ext fun v ↦ ?_
  obtain x | a | g := i <;> obtain y | b | h := j
  · simp [leibniz_lie x y v, trivial_lie_zero]
  · simp [M.map_lie, Representation.isTrivial_apply]
  · simp [A.map_lie]
  · simp [M.map_lie, Representation.isTrivial_apply]
  · simpa using LinearMap.congr_fun (hK a b).eq v
  · simp [A.map_ρ]
  · simp [A.map_lie]
  · simp [A.map_ρ]
  · simp [← map_mul, mul_comm' g h]

/-- The operators of the joint action on a stable submodule are the restrictions of the operators
on the ambient module. -/
@[simp]
theorem submodule_operator_apply_coe (A : CommutingAction M G) (U : GKSubmodule M)
    (hU : A.IsStable U) (i : 𝔤 ⊕ K ⊕ G) (v : U.toLieSubmodule) :
    ((A.submodule U hU).operator i v : V) = A.operator i v := by
  obtain x | g | g := i <;> simp

/-- A joint intertwiner commutes with the operators of the joint actions. -/
theorem _root_.Representation.IsIntertwiningMap.gkModuleHom_apply_operator {f : M.Hom N}
    (hf : A.ρ.IsIntertwiningMap B.ρ f.toLieModuleHom.toLinearMap) (i : 𝔤 ⊕ K ⊕ G) (v : V) :
    f (A.operator i v) = B.operator i (f v) := by
  obtain x | g | g := i
  · simp
  · simp
  · simpa using hf.isIntertwining g v

/-- The morphism of `(𝔤, K)`-modules given by a linear map commuting with the operators of the
joint actions. It is a joint intertwiner by `isIntertwiningMap_homOfMapOperator`. -/
def homOfMapOperator (A : CommutingAction M G) (B : CommutingAction N G) (f : V →ₗ[k] W)
    (hf : ∀ i v, f (A.operator i v) = B.operator i (f v)) : M.Hom N where
  toLieModuleHom := { f with map_lie' := fun {x v} ↦ by simpa using hf (.inl x) v }
  map_ρ g v := by simpa using hf (.inr (.inl g)) v

@[simp]
theorem coe_homOfMapOperator (f : V →ₗ[k] W)
    (hf : ∀ i v, f (A.operator i v) = B.operator i (f v)) : ⇑(A.homOfMapOperator B f hf) = f :=
  (rfl)

/-- A linear map commuting with the operators of the joint actions is a joint intertwiner. -/
theorem isIntertwiningMap_homOfMapOperator (f : V →ₗ[k] W)
    (hf : ∀ i v, f (A.operator i v) = B.operator i (f v)) :
    A.ρ.IsIntertwiningMap B.ρ (A.homOfMapOperator B f hf).toLieModuleHom.toLinearMap :=
  ⟨fun g v ↦ by simpa using hf (.inr (.inr g)) v⟩

/-- The operators of a joint action preserve every stable `(𝔤, K)`-submodule. -/
theorem IsStable.operator_mem {A : CommutingAction M G} {U : GKSubmodule M} (hU : A.IsStable U)
    (i : 𝔤 ⊕ K ⊕ G) {v : V} (hv : v ∈ U) : A.operator i v ∈ U := by
  obtain x | g | g := i
  · simpa using U.toLieSubmodule.lie_mem hv
  · simpa using U.apply_mem g hv
  · simpa using hU g hv

/-- The `(𝔤, K)`-submodule given by a subspace stable under the operators of a joint action. -/
def gkSubmoduleOfOperatorMem (A : CommutingAction M G) (U : Submodule k V)
    (hU : ∀ i, ∀ v ∈ U, A.operator i v ∈ U) : GKSubmodule M where
  toLieSubmodule := { U with lie_mem := fun {x v} hv ↦ by simpa using hU (.inl x) v hv }
  apply_mem g v hv := by simpa using hU (.inr (.inl g)) v hv

@[simp]
theorem mem_gkSubmoduleOfOperatorMem {A : CommutingAction M G} {U : Submodule k V}
    {hU : ∀ i, ∀ v ∈ U, A.operator i v ∈ U} {v : V} :
    v ∈ A.gkSubmoduleOfOperatorMem U hU ↔ v ∈ U :=
  Iff.rfl

theorem isStable_gkSubmoduleOfOperatorMem (A : CommutingAction M G) (U : Submodule k V)
    (hU : ∀ i, ∀ v ∈ U, A.operator i v ∈ U) : A.IsStable (A.gkSubmoduleOfOperatorMem U hU) :=
  fun g v hv ↦ by simpa using hU (.inr (.inr g)) v hv

/-- **The stable submodules of a joint action** are the submodules over the algebra of endomorphisms
generated by its operators, with the same elements. -/
def submoduleAdjoinOrderIso (A : CommutingAction M G) :
    Submodule (Algebra.adjoin k (Set.range A.operator)) V ≃o
      {U : GKSubmodule M // A.IsStable U} where
  toFun X := ⟨A.gkSubmoduleOfOperatorMem (X.restrictScalars k) fun i _ hv ↦
    X.smul_mem ⟨A.operator i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ hv,
    A.isStable_gkSubmoduleOfOperatorMem _ _⟩
  invFun U :=
    { U.val.toLieSubmodule.toSubmodule with
      smul_mem' := fun r _ hv ↦
        U.val.toLieSubmodule.toSubmodule.smul_mem_of_mem_adjoin
          (Set.forall_mem_range.2 fun i _ hu ↦ U.property.operator_mem i hu) r.property hv }
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

@[simp]
theorem mem_submoduleAdjoinOrderIso {X : Submodule (Algebra.adjoin k (Set.range A.operator)) V}
    {v : V} : v ∈ (A.submoduleAdjoinOrderIso X : GKSubmodule M) ↔ v ∈ X :=
  Iff.rfl

@[simp]
theorem mem_submoduleAdjoinOrderIso_symm {U : {U : GKSubmodule M // A.IsStable U}} {v : V} :
    v ∈ A.submoduleAdjoinOrderIso.symm U ↔ v ∈ (U : GKSubmodule M) :=
  Iff.rfl

/-- Irreducibility in terms of the operators of the joint action. -/
theorem isIrreducible_iff_operator : A.IsIrreducible ↔ Nontrivial V ∧
    ∀ U : Submodule k V, (∀ i, ∀ v ∈ U, A.operator i v ∈ U) → U ≠ ⊥ → U = ⊤ := by
  refine ⟨fun h ↦ ⟨h.nontrivial, fun U hU hne ↦ ?_⟩, fun h ↦ ⟨h.1, fun U hU hne ↦ ?_⟩⟩
  · have := h.eq_top _ (A.isStable_gkSubmoduleOfOperatorMem U hU) fun h0 ↦ hne <|
      (Submodule.eq_bot_iff U).2 fun v hv ↦
        GKSubmodule.mem_bot.1 (h0 ▸ mem_gkSubmoduleOfOperatorMem.2 hv)
    exact eq_top_iff.2 fun v _ ↦ mem_gkSubmoduleOfOperatorMem.1 (this ▸ GKSubmodule.mem_top v)
  · have := h.2 U.toLieSubmodule.toSubmodule (fun i v hv ↦ hU.operator_mem i hv) fun h0 ↦ hne <|
      GKSubmodule.ext fun v ↦ by
        rw [GKSubmodule.mem_bot, ← Submodule.mem_bot k, ← h0, LieSubmodule.mem_toSubmodule,
          GKSubmodule.mem_toLieSubmodule]
    refine GKSubmodule.toLieSubmodule_injective (LieSubmodule.toSubmodule_injective ?_)
    rw [this, GKSubmodule.toLieSubmodule_top, LieSubmodule.top_toSubmodule]

/-- A stable submodule is irreducible exactly when it is minimal among the nonzero stable
submodules. -/
theorem isIrreducible_submodule_iff {U : GKSubmodule M} (hU : A.IsStable U) :
    (A.submodule U hU).IsIrreducible ↔
      U ≠ ⊥ ∧ ∀ T : GKSubmodule M, A.IsStable T → T ≤ U → T ≠ ⊥ → T = U := by
  refine ⟨fun h ↦ ⟨?_, fun T hT hle hne ↦ le_antisymm hle fun v hv ↦ ?_⟩, fun ⟨hne, h⟩ ↦ ⟨?_, ?_⟩⟩
  · have := h.nontrivial
    obtain ⟨v, hv⟩ := exists_ne (0 : U.toLieSubmodule)
    exact fun h0 ↦ hv (Subtype.ext (GKSubmodule.eq_bot_iff.1 h0 v v.property))
  · have ht := h.eq_top _ ((A.isIntertwiningMap_incl U hU).isStable_comap hT) fun h0 ↦
      hne <| GKSubmodule.eq_bot_iff.2 fun t ht ↦ by
        have ht' : (⟨t, hle ht⟩ : U.toLieSubmodule) ∈ T.comap U.incl := by
          rwa [GKSubmodule.mem_comap, GKSubmodule.coe_incl]
        exact Subtype.ext_iff.1 (GKSubmodule.eq_bot_iff.1 h0 _ ht')
    have hv' := GKSubmodule.mem_comap.1 (ht ▸ GKSubmodule.mem_top (⟨v, hv⟩ : U.toLieSubmodule))
    rwa [GKSubmodule.coe_incl] at hv'
  · obtain ⟨v, hv, hv0⟩ : ∃ v ∈ U, v ≠ 0 := by simpa [GKSubmodule.eq_bot_iff] using hne
    exact ⟨⟨v, hv⟩, 0, fun h ↦ hv0 (Subtype.ext_iff.1 h)⟩
  · intro S hS hS0
    have hmem {u : U.toLieSubmodule} : (u : V) ∈ (U.incl.comp S.incl).range ↔ u ∈ S := by
      rw [Hom.mem_range]
      refine ⟨fun ⟨s, hs⟩ ↦ ?_, fun hu ↦ ⟨⟨u, hu⟩, by simp⟩⟩
      rw [Hom.comp_apply, GKSubmodule.coe_incl, GKSubmodule.coe_incl] at hs
      exact Subtype.ext hs ▸ s.property
    have hr := h (U.incl.comp S.incl).range ((A.isIntertwiningMap_incl U hU).comp_gkModuleHom
      ((A.submodule U hU).isIntertwiningMap_incl S hS)).isStable_range
      (fun v hv ↦ by obtain ⟨s, rfl⟩ := Hom.mem_range.1 hv; simp) fun h0 ↦ hS0 <|
        GKSubmodule.ext fun s ↦ by
          rw [← hmem, h0, GKSubmodule.mem_bot, GKSubmodule.mem_bot, ZeroMemClass.coe_eq_zero]
    exact GKSubmodule.ext fun u ↦ iff_of_true
      (hmem.1 (hr.symm ▸ u.property)) (GKSubmodule.mem_top u)

/-- Occurrence as a joint subquotient in terms of the operators of the joint actions. -/
theorem isSubquotientOf_iff_operator : B.IsSubquotientOf A ↔
    ∃ (U : Submodule k V) (hU : ∀ i, ∀ v ∈ U, A.operator i v ∈ U) (f : U →ₗ[k] W),
      (∀ i (u : U), f ⟨A.operator i u, hU i u u.property⟩ = B.operator i (f u)) ∧
        Function.Surjective f := by
  constructor
  · rintro ⟨U, hU, f, hf, hs⟩
    exact ⟨U.toLieSubmodule.toSubmodule, fun i v hv ↦ hU.operator_mem i hv,
      f.toLieModuleHom.toLinearMap, fun i u ↦
        (congrArg f (Subtype.ext (A.submodule_operator_apply_coe U hU i u).symm)).trans
          (hf.gkModuleHom_apply_operator i u), hs⟩
  · rintro ⟨U, hU, f, hf, hs⟩
    -- The submodule `U'` has the same elements as `U`, so `f` is also a linear map on `U'`.
    let U' := A.gkSubmoduleOfOperatorMem U hU
    have hU' : A.IsStable U' := A.isStable_gkSubmoduleOfOperatorMem U hU
    let f' : U'.toLieSubmodule →ₗ[k] W := f
    have hf' (i) (u : U'.toLieSubmodule) :
        f' ((A.submodule U' hU').operator i u) = B.operator i (f' u) :=
      (congrArg f (Subtype.ext (A.submodule_operator_apply_coe U' hU' i u))).trans (hf i u)
    exact ⟨U', hU', homOfMapOperator _ B f' hf', isIntertwiningMap_homOfMapOperator f' hf', hs⟩

end Monoid

section Group

variable [Group G] (A : CommutingAction M G) (B : CommutingAction N G)

/-- An element of `H` mapping into the centre of `G` acts by an operator commuting with `G`. -/
theorem commute_comp_of_mem_center {H : Type*} [Monoid H] {φ : H →* G} {h : H}
    (hh : φ h ∈ Subgroup.center G) (g : G) : Commute ((A.comp φ).ρ h) (A.ρ g) := by
  rw [comp_ρ, MonoidHom.comp_apply]
  exact ((commute_iff_eq _ _).mpr (Subgroup.mem_center_iff.mp hh g).symm).map A.ρ

/-- The vectors fixed by the additional action of a subgroup `J` form a `(𝔤, K)`-submodule. -/
noncomputable def invariants (J : Subgroup G) : GKSubmodule M where
  toLieSubmodule :=
    { toSubmodule := Representation.invariants (A.ρ.comp J.subtype)
      lie_mem := by
        intro x v hv g
        have h := (Representation.mem_invariants (A.ρ.comp J.subtype) v).mp hv g
        exact (A.map_lie g.val x v).trans (congrArg (fun w ↦ ⁅x, w⁆) h) }
  apply_mem := by
    intro a v hv g
    have h := (Representation.mem_invariants (A.ρ.comp J.subtype) v).mp hv g
    exact (A.map_ρ g.val a v).trans (congrArg (M.ρ a) h)

@[simp]
theorem mem_invariants {J : Subgroup G} {v : V} :
    v ∈ A.invariants J ↔ ∀ g : J, A.ρ g.val v = v :=
  (Iff.rfl)

variable {B} {C : CommutingAction P G}

/-- Restriction of a joint intertwiner to the `J`-fixed vectors. -/
noncomputable def invariantsMap (q : N.Hom P)
    (hq : B.ρ.IsIntertwiningMap C.ρ q.toLieModuleHom.toLinearMap)
    (J : Subgroup G) : (N.submodule (B.invariants J)).Hom (P.submodule (C.invariants J)) :=
  (q.comp (B.invariants J).incl).codRestrict (C.invariants J) fun v ↦ by
    rw [Hom.comp_apply, GKSubmodule.coe_incl]
    exact C.mem_invariants.mpr fun g ↦ (hq.isIntertwining_gkModuleHom g.val v.val).symm.trans
      (congrArg q (B.mem_invariants.mp v.property g))

@[simp]
theorem invariantsMap_apply_coe (q : N.Hom P)
    (hq : B.ρ.IsIntertwiningMap C.ρ q.toLieModuleHom.toLinearMap)
    (J : Subgroup G) (v : (B.invariants J).toLieSubmodule) :
    (invariantsMap q hq J v : D) = q v := by
  rw [invariantsMap, Hom.codRestrict_apply_coe, Hom.comp_apply, GKSubmodule.coe_incl]

/-- An injective joint intertwiner is injective at every subgroup level. -/
theorem invariantsMap_injective (q : N.Hom P)
    (hq : B.ρ.IsIntertwiningMap C.ρ q.toLieModuleHom.toLinearMap)
    (J : Subgroup G) (hi : Function.Injective q) :
    Function.Injective (invariantsMap q hq J) := by
  refine fun x y h ↦ Subtype.ext (hi ?_)
  simpa only [invariantsMap_apply_coe] using congrArg Subtype.val h

@[simp]
theorem invariantsMap_id (J : Subgroup G) :
    invariantsMap (Hom.id M) A.isIntertwiningMap_id J =
      Hom.id (M.submodule (A.invariants J)) := by
  refine Hom.ext fun v ↦ Subtype.ext ?_
  simp only [invariantsMap_apply_coe, Hom.id_apply]

variable {A} in
theorem invariantsMap_comp (q : N.Hom P) (f : M.Hom N)
    (hq : B.ρ.IsIntertwiningMap C.ρ q.toLieModuleHom.toLinearMap)
    (hf : A.ρ.IsIntertwiningMap B.ρ f.toLieModuleHom.toLinearMap)
    (J : Subgroup G) :
    invariantsMap (q.comp f) (hq.comp_gkModuleHom hf) J =
      (invariantsMap q hq J).comp (invariantsMap f hf J) := by
  refine Hom.ext fun v ↦ Subtype.ext ?_
  simp only [Hom.comp_apply, invariantsMap_apply_coe]

variable [TopologicalSpace G]

/-- The additional representation is smooth, and each `K`-type has finite multiplicity
on the vectors fixed by any compact open subgroup of `G`. -/
structure IsAdmissible : Prop where
  /-- Every vector has an open stabilizer for the additional action. -/
  isSmooth : A.ρ.IsSmooth
  /-- At each compact open level all the compact multiplicities are finite. -/
  hasFiniteMultiplicities_invariants : ∀ J : OpenSubgroup G, IsCompact (J : Set G) →
    (M.submodule (A.invariants J.toSubgroup)).ρ.HasFiniteMultiplicities

/-- A finite-dimensional module is admissible for every smooth commuting action. -/
theorem isAdmissible_of_finiteDimensional [FiniteDimensional k V] [A.ρ.IsSmooth] :
    A.IsAdmissible :=
  ⟨inferInstance, fun _ _ ↦ Representation.hasFiniteMultiplicities_of_finiteDimensional _⟩

/-- An irreducible admissible subquotient for all three actions. -/
structure IsIrreducibleAdmissibleSubquotientOf
    (B : CommutingAction N G) (A : CommutingAction M G) : Prop where
  /-- Irreducibility of the candidate for the joint action. -/
  isIrreducible : B.IsIrreducible
  /-- Admissibility of the candidate. -/
  isAdmissible : B.IsAdmissible
  /-- Occurrence as a quotient of a joint submodule of the ambient representation. -/
  isSubquotientOf : B.IsSubquotientOf A

variable {A}

/-- Smoothness of the additional action passes to a joint subquotient. -/
theorem IsSubquotientOf.isSmooth [SeparatelyContinuousMul G] [A.ρ.IsSmooth]
    (h : B.IsSubquotientOf A) : B.ρ.IsSmooth := by
  obtain ⟨U, hU, f, hf, hs⟩ := h
  have : (A.submodule U hU).ρ.IsSmooth :=
    inferInstanceAs (A.ρ.subrepresentation U.toLieSubmodule.toSubmodule
      (fun g _ hv ↦ hU g hv)).IsSmooth
  exact Representation.IsSmooth.of_surjective
    (f.toLieModuleHom.toLinearMap.intertwiningMap_of_isIntertwiningMap
      (A.submodule U hU).ρ B.ρ hf.isIntertwining) hs

/-- A subrepresentation for all three actions inherits admissibility. -/
theorem IsAdmissible.of_injective (hC : C.IsAdmissible) (q : N.Hom P)
    (hq : B.ρ.IsIntertwiningMap C.ρ q.toLieModuleHom.toLinearMap)
    (hi : Function.Injective q) : B.IsAdmissible := by
  have : C.ρ.IsSmooth := hC.isSmooth
  let t := q.toLieModuleHom.toLinearMap.intertwiningMap_of_isIntertwiningMap B.ρ C.ρ
    hq.isIntertwining
  refine ⟨Representation.IsSmooth.of_injective t hi, fun J hJ ↦ ?_⟩
  apply (hC.hasFiniteMultiplicities_invariants J hJ).of_injective
    (invariantsMap q hq J.toSubgroup).toIntertwiningMap
  rw [Hom.coe_toIntertwiningMap]
  exact invariantsMap_injective q hq _ hi

/-- Being an irreducible admissible subquotient depends only on the joint
isomorphism class of the candidate. -/
theorem isIrreducibleAdmissibleSubquotientOf_iff_of_bijective (q : N.Hom P)
    (hq : B.ρ.IsIntertwiningMap C.ρ q.toLieModuleHom.toLinearMap)
    (hb : Function.Bijective q) :
    B.IsIrreducibleAdmissibleSubquotientOf A ↔ C.IsIrreducibleAdmissibleSubquotientOf A := by
  have ht := isIntertwiningMap_inverse q hq hb
  have ht' := q.inverse_bijective hb
  constructor
  · rintro ⟨hi, ha, ho⟩
    have : Nontrivial W := hi.nontrivial
    have : Nontrivial D := hb.1.nontrivial
    exact ⟨hi.of_surjective q hq hb.2, ha.of_injective (q.inverse hb) ht ht'.1,
      ho.of_surjective q hq hb.2⟩
  · rintro ⟨hi, ha, ho⟩
    have : Nontrivial D := hi.nontrivial
    have : Nontrivial W := ht'.1.nontrivial
    exact ⟨hi.of_surjective (q.inverse hb) ht ht'.2, ha.of_injective q hq hb.1,
      ho.of_surjective (q.inverse hb) ht ht'.2⟩

end Group

section CenterInfKer

variable {K : Type*} [Group K] {Ad : Representation k K 𝔤} [Representation.IsLieAction Ad]

/-- The commuting action on a `(𝔤, K)`-module of the central elements of `K` that act trivially on
`𝔤`. For `K = O(n)` in `GL n ℝ` it contains the action of `-1`. -/
def centerInfKerAction (M : GKModule Ad V) :
    CommutingAction M (Subgroup.center K ⊓ Ad.ker : Subgroup K) where
  ρ := M.ρ.comp (Subgroup.subtype _)
  map_lie a x v := by
    have ha : Ad a = 1 := MonoidHom.mem_ker.mp (Subgroup.mem_inf.mp a.property).2
    simp [M.map_lie, ha]
  map_ρ a b v := by
    have ha : Commute (a : K) b := (commute_iff_eq _ _).mpr
      (Subgroup.mem_center_iff.mp (Subgroup.mem_inf.mp a.property).1 b).symm
    simpa using LinearMap.congr_fun (ha.map M.ρ).eq v

@[simp]
theorem centerInfKerAction_ρ (M : GKModule Ad V) :
    (centerInfKerAction M).ρ = M.ρ.comp (Subgroup.center K ⊓ Ad.ker).subtype :=
  (rfl)

/-- The central elements of `K` that act trivially on `𝔤` commute with every commuting action. -/
theorem commute_centerInfKerAction {M : GKModule Ad V} [Monoid G] (A : CommutingAction M G)
    (a : (Subgroup.center K ⊓ Ad.ker : Subgroup K)) (g : G) :
    Commute ((centerInfKerAction M).ρ a) (A.ρ g) :=
  (commute_iff_eq _ _).mpr (LinearMap.ext fun v ↦ by simp [A.map_ρ])

/-- Every `(𝔤, K)`-submodule is stable under the central elements of `K` that act trivially on
`𝔤`. -/
theorem isStable_centerInfKerAction {M : GKModule Ad V} (U : GKSubmodule M) :
    (centerInfKerAction M).IsStable U :=
  fun a _ hv ↦ by simpa using U.apply_mem a hv

/-- The action of `centerInfKerAction` on a `(𝔤, K)`-submodule is that of the submodule itself. -/
@[simp]
theorem submodule_centerInfKerAction {M : GKModule Ad V} (U : GKSubmodule M) :
    (centerInfKerAction M).submodule U (isStable_centerInfKerAction U) =
      centerInfKerAction (M.submodule U) :=
  ext (MonoidHom.ext fun a ↦ LinearMap.ext fun v ↦ Subtype.ext (by simp))

/-- Every morphism of `(𝔤, K)`-modules commutes with the central elements of `K` that act trivially
on `𝔤`. -/
theorem isIntertwiningMap_centerInfKerAction {M : GKModule Ad V} {N : GKModule Ad W}
    (f : M.Hom N) : (centerInfKerAction M).ρ.IsIntertwiningMap (centerInfKerAction N).ρ
      f.toLieModuleHom.toLinearMap :=
  ⟨fun a v ↦ by simp⟩

/-- A joint subquotient is also a subquotient for the central elements of `K` that act trivially on
`𝔤`. -/
theorem IsSubquotientOf.centerInfKerAction {M : GKModule Ad V} {N : GKModule Ad W} [Monoid G]
    {A : CommutingAction M G} {B : CommutingAction N G} (h : B.IsSubquotientOf A) :
    (centerInfKerAction N).IsSubquotientOf (centerInfKerAction M) := by
  obtain ⟨U, -, f, -, hs⟩ := h
  refine ⟨U, isStable_centerInfKerAction U, f, ?_, hs⟩
  rw [submodule_centerInfKerAction]
  exact isIntertwiningMap_centerInfKerAction f

end CenterInfKer

end CommutingAction

end TauCeti.GKModule
