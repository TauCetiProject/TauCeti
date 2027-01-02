/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Weights.Basic
public import TauCeti.RepresentationTheory.GKModule.CommutingAction.Equivalence
public import TauCeti.RepresentationTheory.GKModule.CommutingAction.Multiplicity
public import TauCeti.RepresentationTheory.GKModule.InfinitesimalCharacter
public import TauCeti.RepresentationTheory.GKModule.Twist.Trivial
public import TauCeti.RepresentationTheory.LinearCharacter.Eigenspace
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Exists
import TauCeti.RepresentationTheory.Charpoly
import TauCeti.RepresentationTheory.ScalarAction

/-!
# One-dimensional modules for a `(𝔤, K)`-module with a commuting group action

Let `G` be a group acting on `(𝔤, K)`-modules by commuting operators. In the theory of automorphic
forms `G` is the group of finite adelic points. A character `χ` of the pair `(𝔤, K)` and a character
`ω` of `G` define a joint module of dimension one, on which `𝔤` and `K` act through `χ` and `G`
through `ω`. For the characters `χ` and `ω` that come from a Hecke character, or from its composite
with the determinant or with a reduced norm, this is the corresponding one-dimensional automorphic
representation.

This file describes how the module of `χ` and `ω` occurs in a joint module `A`. The intertwiners to
`A` are the joint eigenvectors of `A` for `χ` and `ω`, so the multiplicity is the dimension of the
joint eigenspace. A nonzero joint eigenvector makes the module a subquotient of `A`. The converse
fails in general, but it holds when `𝔤`, `K` and `G` are commutative and act locally finitely and
`K` acts trivially on `𝔤`, as for the automorphic forms on a torus. Over an algebraically closed
field these modules are then all the irreducible subquotients.

## Main definitions

* `TauCeti.GKModule.CommutingAction.ofCharacter χ ω`: the one-dimensional joint module.
* `TauCeti.GKModule.jointEigenspace σ ρ χ ω`: the vectors of a Lie module with actions `σ` of `K`
  and `ρ` of `G` on which `𝔤` and `K` act through `χ` and `G` acts through `ω`.
* `TauCeti.GKModule.CommutingAction.jointHomOfCharacterEquiv`: the joint intertwiners from the
  one-dimensional module to `A` are the vectors of the joint eigenspace.

## Main statements

* `TauCeti.GKModule.apply_mem_jointEigenspace`, `TauCeti.GKModule.apply_mem_jointEigenspace_iff`:
  equivariant maps preserve joint eigenvectors, and injective ones reflect them.
* `TauCeti.GKModule.CommutingAction.multiplicity_ofCharacter`: the multiplicity of the
  one-dimensional module is the dimension of the joint eigenspace.
* `TauCeti.GKModule.CommutingAction.exists_jointEigenspace_eq_top`: groups `K` and `G` act on a line
  through characters, and `TauCeti.GKModule.CommutingAction.isEquivalent_ofCharacter_iff`
  identifies the line with the module of these characters.
* `TauCeti.GKModule.CommutingAction.isSubquotientOf_ofCharacter_iff`: for commuting locally finite
  actions, with `K` acting trivially on `𝔤`, the one-dimensional module is a subquotient of `A`
  exactly when the joint eigenspace is nonzero.
* `TauCeti.GKModule.CommutingAction.IsIrreducible.finrank_eq_one_of_isSubquotientOf`: for such
  actions, again with `K` acting trivially on `𝔤`, over an algebraically closed field, every
  irreducible subquotient is a line.

## References

* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*,
  Proc. Sympos. Pure Math. 33, Part 1 (1979), §4.6.
-/


public section

noncomputable section

namespace TauCeti.GKModule

open _root_.LieAlgebra Module LieCharacterTwist
open _root_.Representation _root_.TauCeti.UniversalEnvelopingAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] isLieAbelian_of_commRing

/-! ### Joint eigenspaces -/

section JointEigenspace

variable {k 𝔤 K G : Type*} [Field k] [LieRing 𝔤] [LieAlgebra k 𝔤] [Monoid K] [Monoid G]
  {Ad : Representation k K 𝔤}
  {V : Type*} [AddCommGroup V] [Module k V] [LieRingModule 𝔤 V] [LieModule k 𝔤 V]
  {W : Type*} [AddCommGroup W] [Module k W] [LieRingModule 𝔤 W] [LieModule k 𝔤 W]

/-- The vectors of a Lie module with actions `σ` of `K` and `ρ` of `G` on which `𝔤` and `K` act
through the character `χ` of the pair and `G` acts through the character `ω`: the intersection of
the weight space of `𝔤` and the eigenspaces of `K` and `G`. -/
def jointEigenspace (σ : Representation k K V) (ρ : Representation k G V) (χ : PairCharacter Ad)
    (ω : G →* kˣ) : Submodule k V :=
  (LieModule.weightSpace V χ.toLieCharacter).toSubmodule ⊓ σ.charEigenspace χ.toMonoidHom ⊓
    ρ.charEigenspace ω

theorem jointEigenspace_def (σ : Representation k K V) (ρ : Representation k G V)
    (χ : PairCharacter Ad) (ω : G →* kˣ) :
    jointEigenspace σ ρ χ ω = (LieModule.weightSpace V χ.toLieCharacter).toSubmodule ⊓
      σ.charEigenspace χ.toMonoidHom ⊓ ρ.charEigenspace ω :=
  (rfl)

variable {σ : Representation k K V} {ρ : Representation k G V} {σ' : Representation k K W}
  {ρ' : Representation k G W} {χ ψ : PairCharacter Ad} {ω η : G →* kˣ}

@[simp]
theorem mem_jointEigenspace {v : V} : v ∈ jointEigenspace σ ρ χ ω ↔
    (∀ x : 𝔤, ⁅x, v⁆ = χ.toLieCharacter x • v) ∧
      (∀ a : K, σ a v = (χ.toMonoidHom a : k) • v) ∧ ∀ g : G, ρ g v = (ω g : k) • v := by
  simp [jointEigenspace_def, LieModule.mem_weightSpace, and_assoc]

/-- A nonzero joint eigenvector determines the characters. -/
theorem eq_and_eq_of_mem_jointEigenspace {v : V} (hv0 : v ≠ 0) (hv : v ∈ jointEigenspace σ ρ χ ω)
    (hv' : v ∈ jointEigenspace σ ρ ψ η) : χ = ψ ∧ ω = η := by
  rw [mem_jointEigenspace] at hv hv'
  exact ⟨PairCharacter.ext_of_smul_eq hv0 (fun x ↦ (hv.1 x).symm.trans (hv'.1 x))
      fun a ↦ (hv.2.1 a).symm.trans (hv'.2.1 a),
    MonoidHom.ext fun g ↦ Units.ext
      (smul_left_injective k hv0 ((hv.2.2 g).symm.trans (hv'.2.2 g)))⟩

/-- Equivariant maps preserve joint eigenspaces. -/
theorem apply_mem_jointEigenspace {f : V →ₗ⁅k,𝔤⁆ W} (hσ : σ.IsIntertwiningMap σ' f.toLinearMap)
    (hρ : ρ.IsIntertwiningMap ρ' f.toLinearMap) {v : V} (hv : v ∈ jointEigenspace σ ρ χ ω) :
    f v ∈ jointEigenspace σ' ρ' χ ω := by
  simp only [jointEigenspace_def, Submodule.mem_inf, LieSubmodule.mem_toSubmodule,
    LieModule.mem_weightSpace] at hv ⊢
  obtain ⟨⟨h𝔤, hK⟩, hG⟩ := hv
  refine ⟨⟨fun x ↦ ?_, ?_⟩, ?_⟩
  · rw [← LieModuleHom.map_lie, h𝔤, map_smul]
  · simpa using (f.toLinearMap.intertwiningMap_of_isIntertwiningMap σ σ'
      hσ.isIntertwining).apply_mem_charEigenspace _ hK
  · simpa using (f.toLinearMap.intertwiningMap_of_isIntertwiningMap ρ ρ'
      hρ.isIntertwining).apply_mem_charEigenspace _ hG

/-- Injective equivariant maps preserve and reflect joint eigenvectors. -/
theorem apply_mem_jointEigenspace_iff {f : V →ₗ⁅k,𝔤⁆ W} (hf : Function.Injective f)
    (hσ : σ.IsIntertwiningMap σ' f.toLinearMap) (hρ : ρ.IsIntertwiningMap ρ' f.toLinearMap)
    {v : V} : f v ∈ jointEigenspace σ' ρ' χ ω ↔ v ∈ jointEigenspace σ ρ χ ω := by
  refine ⟨fun h ↦ ?_, apply_mem_jointEigenspace hσ hρ⟩
  have hσ' (a v) : f (σ a v) = σ' a (f v) := by simpa using hσ.isIntertwining a v
  have hρ' (g v) : f (ρ g v) = ρ' g (f v) := by simpa using hρ.isIntertwining g v
  simpa only [mem_jointEigenspace, ← LieModuleHom.map_lie, ← hσ', ← hρ', ← map_smul,
    hf.eq_iff] using h

end JointEigenspace

namespace CommutingAction

variable {k 𝔤 K : Type*} [Field k] [LieRing 𝔤] [LieAlgebra k 𝔤] [Monoid K]
  {Ad : Representation k K 𝔤} [IsLieAction Ad]
  {V : Type*} [AddCommGroup V] [Module k V] [LieRingModule 𝔤 V] [LieModule k 𝔤 V]
  {W : Type*} [AddCommGroup W] [Module k W] [LieRingModule 𝔤 W] [LieModule k 𝔤 W]
  {M : GKModule Ad V} {N : GKModule Ad W}

section Monoid

variable {G : Type*} [Monoid G]

/-- **The one-dimensional joint module** of a character `χ` of the pair `(𝔤, K)` and a character
`ω` of `G`: the twist of the trivial line by `χ` and `ω`. -/
def ofCharacter (χ : PairCharacter Ad) (ω : G →* kˣ) :
    ((GKModule.trivial Ad k).twist χ).CommutingAction G :=
  (trivial Ad G k).twist χ ω

theorem ofCharacter_def (χ : PairCharacter Ad) (ω : G →* kˣ) :
    ofCharacter χ ω = (trivial Ad G k).twist χ ω :=
  (rfl)

variable {A : CommutingAction M G} {B : CommutingAction N G} {χ : PairCharacter Ad}
  {ω : G →* kˣ}

/-- `G` acts on the one-dimensional module of `χ` and `ω` through `ω`. -/
@[simp]
theorem ofCharacter_ρ_apply (g : G)
    (w : LieCharacterTwist χ.toLieCharacter (TrivialLieModule k 𝔤 k)) :
    (ofCharacter χ ω).ρ g w = (ω g : k) • w :=
  ofTwist_injective (by rw [ofCharacter_def, ofTwist_twist_ρ]; simp)

/-- The joint eigenspace of the trivial characters is the space of joint invariants. -/
@[simp]
theorem jointEigenspace_one :
    jointEigenspace M.ρ A.ρ (1 : PairCharacter Ad) 1 = A.jointInvariants :=
  Submodule.ext fun v ↦ by simp

/-- Every vector of the one-dimensional module of `χ` and `ω` is a joint eigenvector. -/
@[simp]
theorem jointEigenspace_ofCharacter :
    jointEigenspace ((GKModule.trivial Ad k).twist χ).ρ (ofCharacter χ ω).ρ χ ω = ⊤ :=
  eq_top_iff.2 fun w _ ↦ mem_jointEigenspace.2
    ⟨fun x ↦ lie_trivial_twist x w, fun a ↦ trivial_twist_ρ_apply a w,
      fun g ↦ ofCharacter_ρ_apply g w⟩

/-- The one-dimensional joint module is irreducible. -/
theorem isIrreducible_ofCharacter : (ofCharacter χ ω).IsIrreducible :=
  isIrreducible _ (isIrreducible_of_finrank_eq_one (finrank_trivial_twist χ))

/-- **Evaluation at the generator** identifies the joint intertwiners from the one-dimensional
module of `χ` and `ω` to `A` with the joint eigenspace of `A`. -/
def jointHomOfCharacterEquiv (A : CommutingAction M G) (χ : PairCharacter Ad) (ω : G →* kˣ) :
    (ofCharacter χ ω).jointHom A ≃ₗ[k] jointEigenspace M.ρ A.ρ χ ω where
  toFun f := ⟨jointHom.toHom f ((trivialTwistCoord χ).symm 1),
    apply_mem_jointEigenspace ⟨(jointHom.toHom f).map_ρ⟩ (jointHom.isIntertwiningMap_toHom f)
      (by simp only [jointEigenspace_ofCharacter, Submodule.mem_top])⟩
  map_add' f g := Subtype.ext (by simp)
  map_smul' c f := Subtype.ext (by simp)
  invFun v :=
    have hv := mem_jointEigenspace.1 v.property
    ⟨{ toLinearMap := (LinearMap.toSpanSingleton k V v).comp (trivialTwistCoord χ).toLinearMap
       map_lie' := fun {x w} ↦ by simp [hv.1, smul_smul, mul_comm] },
      mem_jointHom.2 ⟨fun a w ↦ by simp [hv.2.1, smul_smul, mul_comm],
        fun g w ↦ by simp [hv.2.2, smul_smul, mul_comm]⟩⟩
  left_inv f := by
    refine Subtype.ext (LieModuleHom.ext fun w ↦ ?_)
    obtain ⟨c, rfl⟩ := (trivialTwistCoord χ).symm.surjective w
    have : (trivialTwistCoord χ).symm c = c • (trivialTwistCoord χ).symm 1 := by
      rw [← map_smul, smul_eq_mul, mul_one]
    rw [this]
    simp
  right_inv v := Subtype.ext (by simp)

/-- The joint eigenvector of an intertwiner is its value at the generator. -/
@[simp]
theorem coe_jointHomOfCharacterEquiv_apply (f : (ofCharacter χ ω).jointHom A) :
    (jointHomOfCharacterEquiv A χ ω f : V) = jointHom.toHom f ((trivialTwistCoord χ).symm 1) :=
  (rfl)

/-- The intertwiner of a joint eigenvector `v` sends the vector with coordinate `c` to `c • v`. -/
@[simp]
theorem jointHomOfCharacterEquiv_symm_apply (v : jointEigenspace M.ρ A.ρ χ ω)
    (w : LieCharacterTwist χ.toLieCharacter (TrivialLieModule k 𝔤 k)) :
    ((jointHomOfCharacterEquiv A χ ω).symm v : _ →ₗ⁅k,𝔤⁆ V) w = trivialTwistCoord χ w • (v : V) :=
  (rfl)

/-- **The multiplicity of a one-dimensional joint module** is the dimension of the joint
eigenspace. -/
theorem multiplicity_ofCharacter :
    A.multiplicity (ofCharacter χ ω) = (Module.rank k (jointEigenspace M.ρ A.ρ χ ω)).toENat := by
  simpa [multiplicity_def] using
    congrArg Cardinal.toENat (jointHomOfCharacterEquiv A χ ω).lift_rank_eq

/-- A nonzero joint eigenvector exhibits the one-dimensional module as a joint subquotient. -/
theorem isSubquotientOf_ofCharacter (h : jointEigenspace M.ρ A.ρ χ ω ≠ ⊥) :
    (ofCharacter χ ω).IsSubquotientOf A := by
  refine isIrreducible_ofCharacter.isSubquotientOf_of_multiplicity_ne_zero ?_
  rw [Ne, multiplicity_eq_zero_iff, ← Submodule.subsingleton_iff_eq_bot,
    (jointHomOfCharacterEquiv A χ ω).toEquiv.subsingleton_congr]
  rwa [Submodule.subsingleton_iff_eq_bot]

/-- Twisting the one-dimensional module of `χ` and `ω` multiplies the characters. -/
theorem isEquivalent_twist_ofCharacter (ψ : PairCharacter Ad) (η : G →* kˣ) :
    ((ofCharacter χ ω).twist ψ η).IsEquivalent (ofCharacter (ψ * χ) (η * ω)) := by
  simpa only [ofCharacter_def] using (trivial Ad G k).isEquivalent_twist_mul χ ψ ω η

/-- **Recognition of the one-dimensional joint modules.** A joint action on a line is equivalent to
the module of `χ` and `ω` exactly when `𝔤`, `K` and `G` act through these characters. -/
theorem isEquivalent_ofCharacter_iff (h : finrank k V = 1) :
    (ofCharacter χ ω).IsEquivalent A ↔ jointEigenspace M.ρ A.ρ χ ω = ⊤ := by
  rw [isEquivalent_iff]
  constructor
  · rintro ⟨q, hq, hb⟩
    refine eq_top_iff.2 fun v _ ↦ ?_
    obtain ⟨w, rfl⟩ := hb.2 v
    exact apply_mem_jointEigenspace ⟨q.map_ρ⟩ hq
      (by simp only [jointEigenspace_ofCharacter, Submodule.mem_top])
  · intro htop
    have : Nontrivial V := Module.nontrivial_of_finrank_eq_succ h
    have : FiniteDimensional k V := Module.finite_of_finrank_eq_succ h
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    let f := (jointHomOfCharacterEquiv A χ ω).symm ⟨v, htop ▸ Submodule.mem_top⟩
    have hf : f ≠ 0 := by simpa [f, Subtype.ext_iff] using hv
    have hi : Function.Injective (jointHom.toHom f) := fun x y h ↦
      isIrreducible_ofCharacter.injective_of_ne_zero hf (by simpa using h)
    have : FiniteDimensional k (LieCharacterTwist χ.toLieCharacter (TrivialLieModule k 𝔤 k)) :=
      Module.finite_of_finrank_eq_succ (finrank_trivial_twist χ)
    exact ⟨jointHom.toHom f, jointHom.isIntertwiningMap_toHom f, hi,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := (jointHom.toHom f).toLieModuleHom.toLinearMap)
        ((finrank_trivial_twist χ).trans h.symm)).1 hi⟩

/-- The one-dimensional joint modules of two pairs of characters are equivalent exactly when the
characters are equal. -/
@[simp]
theorem isEquivalent_ofCharacter_ofCharacter_iff {χ' : PairCharacter Ad} {ω' : G →* kˣ} :
    (ofCharacter χ ω).IsEquivalent (ofCharacter χ' ω') ↔ χ = χ' ∧ ω = ω' := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩; exact .refl _⟩
  have hd := finrank_trivial_twist χ'
  have := Module.nontrivial_of_finrank_eq_succ hd
  obtain ⟨v, hv⟩ := exists_ne (0 : LieCharacterTwist χ'.toLieCharacter (TrivialLieModule k 𝔤 k))
  exact eq_and_eq_of_mem_jointEigenspace hv
    ((isEquivalent_ofCharacter_iff hd).1 h ▸ Submodule.mem_top)
    (jointEigenspace_ofCharacter.ge Submodule.mem_top)

/-! ### Commuting actions -/

/-- If `𝔤` is commutative, `K` acts trivially on it and `G` acts locally finitely, then a vector
finite under the centre of `U(𝔤)` lies in a finite-dimensional subspace stable under the joint
action. -/
theorem exists_finiteDimensional_forall_operator_mem [IsLieAbelian 𝔤] [Ad.IsTrivial]
    (A : CommutingAction M G) {v : V} (hv : IsCenterFinite k 𝔤 v) (hG : ∀ w, A.ρ.IsGFinite w) :
    ∃ S : Submodule k V, FiniteDimensional k S ∧ v ∈ S ∧ ∀ i, ∀ w ∈ S, A.operator i w ∈ S := by
  obtain ⟨S₁, _, hvS, h𝔤, hK⟩ := M.exists_finiteDimensional_lie_mem_ρ_mem hv
  obtain ⟨S₂, hS₂, h₁₂, h₂⟩ := exists_finiteDimensional_subrepresentation_ge (ρ := A.ρ) S₁
    fun w _ ↦ hG w
  refine ⟨S₂.toSubmodule, hS₂, h₁₂ hvS, fun i w hw ↦ ?_⟩
  obtain x | a | g := i
  · exact h₂ _ (fun g ↦ LinearMap.ext fun w ↦ by simp [A.map_lie])
      (fun w hw ↦ by simpa using h𝔤 x w hw) hw
  · exact h₂ _ (fun g ↦ LinearMap.ext fun w ↦ by simp [A.map_ρ])
      (fun w hw ↦ by simpa using hK a w hw) hw
  · simpa using S₂.apply_mem_toSubmodule g hw

/-- **One-dimensional subquotients come from joint eigenvectors**, for commuting actions. Let the
actions of `𝔤`, `K` and `G` be commutative, with `K` acting trivially on `𝔤`, let every vector be
finite under the centre of `U(𝔤)` and let `G` act locally finitely. Then the one-dimensional module
of `χ` and `ω` is a joint subquotient of `A` exactly when `A` has a nonzero joint eigenvector for
`χ` and `ω`. -/
theorem isSubquotientOf_ofCharacter_iff
    [IsLieAbelian 𝔤] [Ad.IsTrivial] [IsMulCommutative G] (hK : ∀ a b, Commute (M.ρ a) (M.ρ b))
    (h𝔤 : ∀ v : V, IsCenterFinite k 𝔤 v) (hG : ∀ v, A.ρ.IsGFinite v) :
    (ofCharacter χ ω).IsSubquotientOf A ↔ jointEigenspace M.ρ A.ρ χ ω ≠ ⊥ := by
  refine ⟨fun h ↦ ?_, isSubquotientOf_ofCharacter⟩
  obtain ⟨U, hU, f, hf, hs⟩ := isSubquotientOf_iff_operator.1 h
  have := (isIrreducible_ofCharacter (χ := χ) (ω := ω)).nontrivial
  obtain ⟨w, hw⟩ := exists_ne (0 : LieCharacterTwist χ.toLieCharacter (TrivialLieModule k 𝔤 k))
  obtain ⟨u, rfl⟩ := hs w
  -- The scalar by which each operator acts on the line.
  let η : 𝔤 ⊕ K ⊕ G → k :=
    Sum.elim χ.toLieCharacter (Sum.elim (fun a ↦ χ.toMonoidHom a) fun g ↦ ω g)
  have hη (i) (w) : (ofCharacter χ ω).operator i w = η i • w := by
    obtain x | a | g := i <;> simp [η]
  obtain ⟨S, _, huS, hS⟩ := A.exists_finiteDimensional_forall_operator_mem (h𝔤 u) hG
  have : FiniteDimensional k U.subtype.ker := by rw [U.ker_subtype]; infer_instance
  obtain ⟨y, -, hy0, hy⟩ := exists_mem_ne_zero_forall_apply_eq_smul_of_linearMap
    (S := S.comap U.subtype) (f := fun i ↦ (A.operator i).restrict (hU i))
    (fun i x hx ↦ hS i x hx)
    (fun i j x _ ↦ Subtype.ext (LinearMap.congr_fun (A.commute_operator hK i j).eq x)) (η := η)
    (L := f) ⟨u, huS, hw⟩ fun i x _ ↦ (hf i x).trans (hη i _)
  have hy' (i) : A.operator i y = η i • (y : V) := congrArg Subtype.val (hy i)
  refine (Submodule.ne_bot_iff _).2 ⟨y, mem_jointEigenspace.2
    ⟨fun x ↦ ?_, fun a ↦ ?_, fun g ↦ ?_⟩, fun h ↦ hy0 (Subtype.ext h)⟩
  exacts [by simpa [η] using hy' (.inl x), by simpa [η] using hy' (.inr (.inl a)),
    by simpa [η] using hy' (.inr (.inr g))]

/-- **Irreducible subquotients of commuting locally finite actions are lines**, over an
algebraically closed field. Neither admissibility nor a topology on `G` is needed. -/
theorem IsIrreducible.finrank_eq_one_of_isSubquotientOf [IsAlgClosed k]
    [IsLieAbelian 𝔤] [Ad.IsTrivial] [IsMulCommutative G] (hB : B.IsIrreducible)
    (h : B.IsSubquotientOf A) (hK : ∀ a b, Commute (M.ρ a) (M.ρ b))
    (h𝔤 : ∀ v : V, IsCenterFinite k 𝔤 v) (hG : ∀ v, A.ρ.IsGFinite v) : finrank k W = 1 := by
  obtain ⟨U, hU, f, hf, hs⟩ := isSubquotientOf_iff_operator.1 h
  obtain ⟨_, htop⟩ := isIrreducible_iff_operator.1 hB
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  obtain ⟨u, rfl⟩ := hs w
  -- The image of a finite-dimensional stable subspace is stable and nonzero, so it is all of `W`.
  obtain ⟨S, _, huS, hS⟩ := A.exists_finiteDimensional_forall_operator_mem (h𝔤 u) hG
  have : FiniteDimensional k U.subtype.ker := by rw [U.ker_subtype]; infer_instance
  have hW : (S.comap U.subtype).map f = ⊤ := by
    refine htop _ ?_ ((Submodule.ne_bot_iff _).2 ⟨f u, ⟨u, huS, rfl⟩, hw⟩)
    rintro i _ ⟨x, hx, rfl⟩
    exact ⟨_, hS i x hx, hf i x⟩
  have : FiniteDimensional k W := Module.finite_def.2 <| hW ▸
    (Module.Finite.iff_fg.1 inferInstance : (S.comap U.subtype).FG).map f
  -- A joint eigenvector spans a stable line.
  have hcomm (i j) : Commute (B.operator i) (B.operator j) := LinearMap.ext fun w ↦ by
    obtain ⟨x, rfl⟩ := hs w
    simp only [mul_apply_eq_comp, ← hf]
    exact congrArg f (Subtype.ext (LinearMap.congr_fun (A.commute_operator hK i j).eq x))
  obtain ⟨η, v, hv, hη⟩ := exists_jointEigenvector_of_pairwise_commute_of_isAlgClosed
    B.operator fun i j _ ↦ hcomm i j
  rw [← finrank_span_singleton (K := k) hv, htop (k ∙ v) (fun i ↦ ?_) (by simpa using hv),
    finrank_top]
  exact (Submodule.span_singleton_le_iff_mem v ((k ∙ v).comap (B.operator i))).2
    (Submodule.mem_span_singleton.2 ⟨_, (Module.End.mem_eigenspace_iff.1 (hη i)).symm⟩)

end Monoid

section Group

variable {G : Type*} [Group G]

/-- **Every joint action of groups on a line is given by characters.** -/
theorem exists_jointEigenspace_eq_top {K : Type*} [Group K] {Ad : Representation k K 𝔤}
    [IsLieAction Ad] {M : GKModule Ad V} (A : CommutingAction M G) (h : finrank k V = 1) :
    ∃ (χ : PairCharacter Ad) (ω : G →* kˣ), jointEigenspace M.ρ A.ρ χ ω = ⊤ := by
  have : Nontrivial V := Module.nontrivial_of_finrank_eq_succ h
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have : FiniteDimensional k V := Module.finite_of_finrank_eq_succ h
  have hμ := M.ρ.apply_eq_detChar_smul_of_finrank_le_one h.le
  have hω := A.ρ.apply_eq_detChar_smul_of_finrank_le_one h.le
  let e := LinearEquiv.smul_id_of_finrank_eq_one h
  let c : 𝔤 →ₗ[k] k := e.symm.toLinearMap ∘ₗ (LieModule.toEnd k 𝔤 V).toLinearMap
  have hc (x : 𝔤) (v : V) : ⁅x, v⁆ = c x • v := by
    have h := LinearMap.congr_fun (e.apply_symm_apply (LieModule.toEnd k 𝔤 V x)) v
    rw [LinearEquiv.smul_id_of_finrank_eq_one_apply, LinearMap.smul_apply, LinearMap.id_apply,
      LieModule.toEnd_apply_apply] at h
    simpa [c] using h.symm
  have hinj {a b : k} (hab : a • v = b • v) : a = b := smul_left_injective k hv hab
  refine ⟨⟨{ c with map_lie' := fun {x y} ↦ hinj ?_ }, M.ρ.detChar, fun a x ↦ ?_⟩,
    A.ρ.detChar, eq_top_iff.2 fun w _ ↦
      mem_jointEigenspace.2 ⟨fun x ↦ hc x w, fun a ↦ hμ a w, fun g ↦ hω g w⟩⟩
  · simpa [trivial_lie_zero, hc, smul_smul, mul_comm] using leibniz_lie x y v
  · have h : ((M.ρ.detChar a : k) * c (Ad a x)) • v = ((M.ρ.detChar a : k) * c x) • v := by
      simpa [hc, hμ, smul_smul, mul_comm] using (M.map_lie a x v).symm
    exact mul_left_cancel₀ (M.ρ.detChar a).ne_zero (hinj h)

variable [TopologicalSpace G] {χ : PairCharacter Ad} {ω : G →* kˣ}

/-- **The one-dimensional joint module of a smooth character is admissible**, and conversely. -/
@[simp]
theorem isAdmissible_ofCharacter_iff : (ofCharacter χ ω).IsAdmissible ↔ IsSmoothCharacter ω := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have := h.isSmooth
    have := (isIrreducible_ofCharacter (χ := χ) (ω := ω)).nontrivial
    exact isSmoothCharacter_of_forall_apply_eq_smul (ofCharacter_ρ_apply (χ := χ) (ω := ω))
  · have : FiniteDimensional k (LieCharacterTwist χ.toLieCharacter (TrivialLieModule k 𝔤 k)) :=
      Module.finite_of_finrank_eq_succ (finrank_trivial_twist χ)
    have : (ofCharacter χ ω).ρ.IsSmooth := ⟨fun v ↦ by
      obtain rfl | hv := eq_or_ne v 0
      · simp [stabilizer_zero]
      · rw [← ker_eq_stabilizer_of_forall_apply_eq_smul ofCharacter_ρ_apply hv]
        exact isSmoothCharacter_iff.1 h⟩
    exact isAdmissible_of_finiteDimensional _

end Group

end CommutingAction

end TauCeti.GKModule
