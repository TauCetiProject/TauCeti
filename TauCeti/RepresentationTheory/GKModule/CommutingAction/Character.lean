/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.UniversalEnveloping.InfinitesimalCharacter.CenterFinite
public import TauCeti.RepresentationTheory.GKModule.CommutingAction.Multiplicity
public import TauCeti.RepresentationTheory.GKModule.CommutingAction.Twist
public import TauCeti.RepresentationTheory.GKModule.Trivial
import TauCeti.Algebra.Lie.UniversalEnveloping.Abelian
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
fails in general, but it holds when `𝔤`, `K` and `G` are commutative and act locally finitely, as
for the automorphic forms on a torus. Over an algebraically closed field these modules are then all
the irreducible subquotients.

## Main definitions

* `TauCeti.GKModule.CommutingAction.ofCharacter χ ω`: the one-dimensional joint module.
* `TauCeti.GKModule.CommutingAction.jointEigenspace A χ ω`: the vectors of `A` on which `𝔤` and `K`
  act through `χ` and `G` acts through `ω`.
* `TauCeti.GKModule.CommutingAction.jointHomOfCharacterEquiv`: the joint intertwiners from the
  one-dimensional module to `A` are the vectors of the joint eigenspace.

## Main statements

* `TauCeti.GKModule.CommutingAction.multiplicity_ofCharacter`: the multiplicity of the
  one-dimensional module is the dimension of the joint eigenspace.
* `TauCeti.GKModule.CommutingAction.exists_jointEigenspace_eq_top`: groups `K` and `G` act on a line
  through characters, and `TauCeti.GKModule.CommutingAction.exists_bijective_ofCharacter_iff`
  identifies the line with the module of these characters.
* `TauCeti.GKModule.CommutingAction.isSubquotientOf_ofCharacter_iff`: for commuting locally finite
  actions, the one-dimensional module is a subquotient of `A` exactly when the joint eigenspace is
  nonzero.
* `TauCeti.GKModule.CommutingAction.IsIrreducible.finrank_eq_one_of_isSubquotientOf`: for such
  actions over an algebraically closed field, every irreducible subquotient is a line.

## References

* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*,
  Proc. Sympos. Pure Math. 33, Part 1 (1979), §4.6.
-/


public section

noncomputable section

namespace TauCeti.GKModule.CommutingAction

open _root_.LieAlgebra Module LieCharacterTwist
open _root_.Representation _root_.TauCeti.UniversalEnvelopingAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] isLieAbelian_of_commRing

variable {k 𝔤 K : Type*} [Field k] [LieRing 𝔤] [LieAlgebra k 𝔤] [Monoid K]
  {Ad : Representation k K 𝔤} [IsLieAction Ad]
  {V : Type*} [AddCommGroup V] [Module k V] [LieRingModule 𝔤 V] [LieModule k 𝔤 V]
  {W : Type*} [AddCommGroup W] [Module k W] [LieRingModule 𝔤 W] [LieModule k 𝔤 W]
  {M : GKModule Ad V} {N : GKModule Ad W}

section Monoid

variable {G : Type*} [Monoid G]

variable (Ad G) in
/-- The trivial action of `G` on a trivial `(𝔤, K)`-module. -/
def trivial (U : Type*) [AddCommGroup U] [Module k U] :
    (GKModule.trivial Ad U).CommutingAction G where
  ρ := Representation.trivial k G _
  map_lie _ x v := by simp
  map_ρ _ a v := by simp

@[simp]
theorem trivial_ρ_apply (U : Type*) [AddCommGroup U] [Module k U] (g : G)
    (u : TrivialLieModule k 𝔤 U) : (trivial Ad G U).ρ g u = u := by
  simp [trivial]

/-- **The one-dimensional joint module** of a character `χ` of the pair `(𝔤, K)` and a character
`ω` of `G`: the twist of the trivial line by `χ` and `ω`. -/
def ofCharacter (χ : PairCharacter Ad) (ω : G →* kˣ) :
    ((GKModule.trivial Ad k).twist χ).CommutingAction G :=
  (trivial Ad G k).twist χ ω

/-- The vectors on which `𝔤` and `K` act through the character `χ` of the pair and `G` acts through
the character `ω`. -/
def jointEigenspace (A : CommutingAction M G) (χ : PairCharacter Ad) (ω : G →* kˣ) :
    Submodule k V where
  carrier := {v | (∀ x : 𝔤, ⁅x, v⁆ = χ.toLieCharacter x • v) ∧
    (∀ a : K, M.ρ a v = (χ.toMonoidHom a : k) • v) ∧ ∀ g : G, A.ρ g v = (ω g : k) • v}
  add_mem' hv hw := ⟨fun x ↦ by simp [hv.1, hw.1], fun a ↦ by simp [hv.2.1, hw.2.1],
    fun g ↦ by simp [hv.2.2, hw.2.2]⟩
  zero_mem' := by simp
  smul_mem' c v hv := ⟨fun x ↦ by simp [hv.1, smul_comm c], fun a ↦ by simp [hv.2.1, smul_comm c],
    fun g ↦ by simp [hv.2.2, smul_comm c]⟩

variable {A : CommutingAction M G} {B : CommutingAction N G} {χ ψ : PairCharacter Ad}
  {ω η : G →* kˣ}

omit [IsLieAction Ad] in
/-- The Lie algebra acts on the one-dimensional module of `χ` through `χ`. -/
@[simp]
theorem lie_ofCharacter (x : 𝔤)
    (w : LieCharacterTwist χ.toLieCharacter (TrivialLieModule k 𝔤 k)) :
    ⁅x, w⁆ = χ.toLieCharacter x • w :=
  ofTwist_injective (by simp [trivial_lie_zero])

/-- `K` acts on the one-dimensional module of `χ` through `χ`. -/
@[simp]
theorem trivial_twist_ρ_apply (a : K)
    (w : LieCharacterTwist χ.toLieCharacter (TrivialLieModule k 𝔤 k)) :
    ((GKModule.trivial Ad k).twist χ).ρ a w = (χ.toMonoidHom a : k) • w :=
  ofTwist_injective (by simp)

/-- `G` acts on the one-dimensional module of `χ` and `ω` through `ω`. -/
@[simp]
theorem ofCharacter_ρ_apply (g : G)
    (w : LieCharacterTwist χ.toLieCharacter (TrivialLieModule k 𝔤 k)) :
    (ofCharacter χ ω).ρ g w = (ω g : k) • w :=
  ofTwist_injective (by rw [ofCharacter, ofTwist_twist_ρ]; simp)

@[simp]
theorem mem_jointEigenspace {v : V} : v ∈ A.jointEigenspace χ ω ↔
    (∀ x : 𝔤, ⁅x, v⁆ = χ.toLieCharacter x • v) ∧
      (∀ a : K, M.ρ a v = (χ.toMonoidHom a : k) • v) ∧ ∀ g : G, A.ρ g v = (ω g : k) • v :=
  Iff.rfl

/-- The joint eigenspace of the trivial characters is the space of joint invariants. -/
@[simp]
theorem jointEigenspace_one : A.jointEigenspace 1 1 = A.jointInvariants :=
  Submodule.ext fun v ↦ by simp

/-- Joint intertwiners preserve joint eigenspaces. -/
theorem map_mem_jointEigenspace {f : M.Hom N}
    (hf : A.ρ.IsIntertwiningMap B.ρ f.toLieModuleHom.toLinearMap) {v : V}
    (hv : v ∈ A.jointEigenspace χ ω) : f v ∈ B.jointEigenspace χ ω := by
  refine ⟨fun x ↦ ?_, fun a ↦ ?_, fun g ↦ ?_⟩
  · rw [← Hom.map_lie, hv.1, map_smul]
  · rw [← Hom.map_ρ_apply, hv.2.1, map_smul]
  · have h := hf.isIntertwining g v
    simp only [LieModuleHom.coe_toLinearMap, Hom.coe_toLieModuleHom] at h
    rw [← h, hv.2.2, map_smul]

/-- A nonzero joint eigenvector determines the characters. -/
theorem eq_and_eq_of_mem_jointEigenspace {v : V} (hv0 : v ≠ 0) (hv : v ∈ A.jointEigenspace χ ω)
    (hv' : v ∈ A.jointEigenspace ψ η) : χ = ψ ∧ ω = η := by
  have h {c d : k} (hcd : c • v = d • v) : c = d := smul_left_injective k hv0 hcd
  exact ⟨PairCharacter.ext (LieHom.ext fun x ↦ h ((hv.1 x).symm.trans (hv'.1 x)))
      (MonoidHom.ext fun a ↦ Units.ext (h ((hv.2.1 a).symm.trans (hv'.2.1 a)))),
    MonoidHom.ext fun g ↦ Units.ext (h ((hv.2.2 g).symm.trans (hv'.2.2 g)))⟩

/-- Every vector of the one-dimensional module of `χ` and `ω` is a joint eigenvector. -/
@[simp]
theorem jointEigenspace_ofCharacter : (ofCharacter χ ω).jointEigenspace χ ω = ⊤ :=
  eq_top_iff.2 fun w _ ↦
    ⟨fun x ↦ lie_ofCharacter x w, fun a ↦ trivial_twist_ρ_apply a w, fun g ↦ ofCharacter_ρ_apply g w⟩

omit [IsLieAction Ad] in
variable (χ) in
/-- The module of `χ` and `ω` has dimension one. -/
theorem finrank_ofCharacter :
    finrank k (LieCharacterTwist χ.toLieCharacter (TrivialLieModule k 𝔤 k)) = 1 := by
  rw [(LieCharacterTwist.linearEquiv χ.toLieCharacter _).finrank_eq,
    (TrivialLieModule.equiv k 𝔤 k).finrank_eq, finrank_self]

/-- The one-dimensional joint module is irreducible. -/
theorem isIrreducible_ofCharacter : (ofCharacter χ ω).IsIrreducible :=
  isIrreducible _ (isIrreducible_of_finrank_eq_one (finrank_ofCharacter χ))

variable (χ) in
/-- The coordinate on the one-dimensional module of `χ`. -/
def ofCharacterCoord :
    LieCharacterTwist χ.toLieCharacter (TrivialLieModule k 𝔤 k) ≃ₗ[k] k :=
  (LieCharacterTwist.linearEquiv χ.toLieCharacter _).trans (TrivialLieModule.equiv k 𝔤 k)

omit [IsLieAction Ad] in
@[simp]
theorem ofCharacterCoord_apply (w : LieCharacterTwist χ.toLieCharacter (TrivialLieModule k 𝔤 k)) :
    ofCharacterCoord χ w = TrivialLieModule.equiv k 𝔤 k (ofTwist w) := by
  simp [ofCharacterCoord]

omit [IsLieAction Ad] in
@[simp]
theorem ofCharacterCoord_symm_apply (c : k) :
    (ofCharacterCoord χ).symm c =
      toTwist χ.toLieCharacter ((TrivialLieModule.equiv k 𝔤 k).symm c) := by
  simp [ofCharacterCoord]

/-- **Evaluation at the generator** identifies the joint intertwiners from the one-dimensional
module of `χ` and `ω` to `A` with the joint eigenspace of `A`. -/
def jointHomOfCharacterEquiv (A : CommutingAction M G) (χ : PairCharacter Ad) (ω : G →* kˣ) :
    (ofCharacter χ ω).jointHom A ≃ₗ[k] A.jointEigenspace χ ω where
  toFun f := ⟨jointHom.toHom f ((ofCharacterCoord χ).symm 1),
    map_mem_jointEigenspace (jointHom.isIntertwiningMap_toHom f)
      (by simp only [jointEigenspace_ofCharacter, Submodule.mem_top])⟩
  map_add' f g := Subtype.ext (by simp)
  map_smul' c f := Subtype.ext (by simp)
  invFun v :=
    have hv := mem_jointEigenspace.1 v.property
    ⟨{ toLinearMap := (LinearMap.toSpanSingleton k V v).comp (ofCharacterCoord χ).toLinearMap
       map_lie' := fun {x w} ↦ by simp [hv.1, smul_smul, mul_comm] },
      mem_jointHom.2 ⟨fun a w ↦ by simp [hv.2.1, smul_smul, mul_comm],
        fun g w ↦ by simp [hv.2.2, smul_smul, mul_comm]⟩⟩
  left_inv f := by
    refine Subtype.ext (LieModuleHom.ext fun w ↦ ?_)
    obtain ⟨c, rfl⟩ := (ofCharacterCoord χ).symm.surjective w
    have : (ofCharacterCoord χ).symm c = c • (ofCharacterCoord χ).symm 1 := by
      rw [← map_smul, smul_eq_mul, mul_one]
    rw [this]
    simp
  right_inv v := Subtype.ext (by simp)

/-- The joint eigenvector of an intertwiner is its value at the generator. -/
@[simp]
theorem coe_jointHomOfCharacterEquiv_apply (f : (ofCharacter χ ω).jointHom A) :
    (jointHomOfCharacterEquiv A χ ω f : V) = jointHom.toHom f ((ofCharacterCoord χ).symm 1) :=
  (rfl)

/-- The intertwiner of a joint eigenvector `v` sends the vector with coordinate `c` to `c • v`. -/
@[simp]
theorem jointHomOfCharacterEquiv_symm_apply (v : A.jointEigenspace χ ω)
    (w : LieCharacterTwist χ.toLieCharacter (TrivialLieModule k 𝔤 k)) :
    ((jointHomOfCharacterEquiv A χ ω).symm v : _ →ₗ⁅k,𝔤⁆ V) w = ofCharacterCoord χ w • (v : V) :=
  (rfl)

/-- **The multiplicity of a one-dimensional joint module** is the dimension of the joint
eigenspace. -/
theorem multiplicity_ofCharacter :
    A.multiplicity (ofCharacter χ ω) = (Module.rank k (A.jointEigenspace χ ω)).toENat := by
  simpa [multiplicity_def] using
    congrArg Cardinal.toENat (jointHomOfCharacterEquiv A χ ω).lift_rank_eq

/-- A nonzero joint eigenvector exhibits the one-dimensional module as a joint subquotient. -/
theorem isSubquotientOf_ofCharacter (h : A.jointEigenspace χ ω ≠ ⊥) :
    (ofCharacter χ ω).IsSubquotientOf A := by
  refine isIrreducible_ofCharacter.isSubquotientOf_of_multiplicity_ne_zero ?_
  rw [Ne, multiplicity_eq_zero_iff, ← Submodule.subsingleton_iff_eq_bot,
    (jointHomOfCharacterEquiv A χ ω).toEquiv.subsingleton_congr]
  rwa [Submodule.subsingleton_iff_eq_bot]

/-- **Recognition of the one-dimensional joint modules.** A joint action on a line is isomorphic to
the module of `χ` and `ω` exactly when `𝔤`, `K` and `G` act through these characters. -/
theorem exists_bijective_ofCharacter_iff (h : finrank k V = 1) :
    (∃ q : ((GKModule.trivial Ad k).twist χ).Hom M,
      (ofCharacter χ ω).ρ.IsIntertwiningMap A.ρ q.toLieModuleHom.toLinearMap ∧
        Function.Bijective q) ↔ A.jointEigenspace χ ω = ⊤ := by
  constructor
  · rintro ⟨q, hq, hb⟩
    refine eq_top_iff.2 fun v _ ↦ ?_
    obtain ⟨w, rfl⟩ := hb.2 v
    exact map_mem_jointEigenspace hq (by simp only [jointEigenspace_ofCharacter, Submodule.mem_top])
  · intro htop
    have : Nontrivial V := Module.nontrivial_of_finrank_eq_succ h
    have : FiniteDimensional k V := Module.finite_of_finrank_eq_succ h
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    let f := (jointHomOfCharacterEquiv A χ ω).symm ⟨v, htop ▸ Submodule.mem_top⟩
    have hf : f ≠ 0 := by simpa [f, Subtype.ext_iff] using hv
    have hi : Function.Injective (jointHom.toHom f) := fun x y h ↦
      isIrreducible_ofCharacter.injective_of_ne_zero hf (by simpa using h)
    have : FiniteDimensional k (LieCharacterTwist χ.toLieCharacter (TrivialLieModule k 𝔤 k)) :=
      Module.finite_of_finrank_eq_succ (finrank_ofCharacter χ)
    exact ⟨jointHom.toHom f, jointHom.isIntertwiningMap_toHom f, hi,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := (jointHom.toHom f).toLieModuleHom.toLinearMap)
        ((finrank_ofCharacter χ).trans h.symm)).1 hi⟩

/-! ### Commuting actions -/

/-- For commutative `𝔤` and `G` and commuting operators of `K`, with `K` acting trivially on `𝔤`,
the operators of the joint action commute. -/
theorem commute_operator [IsLieAbelian 𝔤] [Ad.IsTrivial] [IsMulCommutative G]
    (A : CommutingAction M G) (hK : ∀ a b, Commute (M.ρ a) (M.ρ b)) (i j : 𝔤 ⊕ K ⊕ G) :
    Commute (A.operator i) (A.operator j) := by
  refine LinearMap.ext fun v ↦ ?_
  obtain x | a | g := i <;> obtain y | b | h := j
  · simp [leibniz_lie x y v, trivial_lie_zero]
  · simp [M.map_lie, isTrivial_apply]
  · simp [A.map_lie]
  · simp [M.map_lie, isTrivial_apply]
  · simpa using LinearMap.congr_fun (hK a b).eq v
  · simp [A.map_ρ]
  · simp [A.map_lie]
  · simp [A.map_ρ]
  · simp [← map_mul, mul_comm' g h]

omit [Monoid G] in
/-- If `𝔤` is commutative and `K` acts trivially on it, then a vector finite under the centre of
`U(𝔤)` lies in a finite-dimensional subspace stable under `𝔤` and `K`. -/
theorem exists_finiteDimensional_lie_mem_ρ_mem [IsLieAbelian 𝔤] [Ad.IsTrivial] (M : GKModule Ad V)
    {v : V} (hv : IsCenterFinite k 𝔤 v) :
    ∃ S : Submodule k V, FiniteDimensional k S ∧ v ∈ S ∧ (∀ x : 𝔤, ∀ w ∈ S, ⁅x, w⁆ ∈ S) ∧
      ∀ a, ∀ w ∈ S, M.ρ a w ∈ S := by
  -- `U(𝔤)` is its own centre, so `U(𝔤) v` is finite-dimensional. Enlarge it for `K`.
  let S₁ := LinearMap.range ((centralAction k 𝔤 V).toLinearMap.flip v)
  have : FiniteDimensional k S₁ := Module.Finite.iff_fg.2 (isCenterFinite_iff_fg_range.1 hv)
  have h₁ (x : 𝔤) : S₁ ≤ S₁.comap (LieModule.toEnd k 𝔤 V x) := by
    rintro _ ⟨z, rfl⟩
    exact ⟨⟨_root_.UniversalEnvelopingAlgebra.ι k x,
      Subalgebra.mem_center_iff.2 fun u ↦ mul_comm _ _⟩ * z, by simp [centralAction_apply]⟩
  obtain ⟨S₂, hS₂, h₁₂, h₂⟩ := exists_finiteDimensional_subrepresentation_ge (ρ := M.ρ) S₁
    fun w _ ↦ M.isGFinite w
  have hK (x : 𝔤) (a : K) : Commute (LieModule.toEnd k 𝔤 V x) (M.ρ a) :=
    LinearMap.ext fun w ↦ by simp [M.map_lie, isTrivial_apply]
  exact ⟨S₂.toSubmodule, hS₂, h₁₂ ⟨1, by simp⟩, fun x _ hw ↦ h₂ _ (hK x) (h₁ x) hw,
    fun a _ hw ↦ S₂.apply_mem_toSubmodule a hw⟩

/-- If `𝔤` is commutative, `K` acts trivially on it and `G` acts locally finitely, then a vector
finite under the centre of `U(𝔤)` lies in a finite-dimensional subspace stable under the joint
action. -/
theorem exists_finiteDimensional_forall_operator_mem [IsLieAbelian 𝔤] [Ad.IsTrivial]
    (A : CommutingAction M G) {v : V} (hv : IsCenterFinite k 𝔤 v) (hG : ∀ w, A.ρ.IsGFinite w) :
    ∃ S : Submodule k V, FiniteDimensional k S ∧ v ∈ S ∧ ∀ i, ∀ w ∈ S, A.operator i w ∈ S := by
  obtain ⟨S₁, _, hvS, h𝔤, hK⟩ := exists_finiteDimensional_lie_mem_ρ_mem M hv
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
    (ofCharacter χ ω).IsSubquotientOf A ↔ A.jointEigenspace χ ω ≠ ⊥ := by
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
  rw [← finrank_span_singleton (K := k) hv, htop (k ∙ v) (fun i x hx ↦ ?_) (by simpa using hv),
    finrank_top]
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
  rw [map_smul, Module.End.mem_eigenspace_iff.1 (hη i)]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v))

end Monoid

section Group

variable {G : Type*} [Group G]

/-- **Every joint action of groups on a line is given by characters.** -/
theorem exists_jointEigenspace_eq_top {K : Type*} [Group K] {Ad : Representation k K 𝔤}
    [IsLieAction Ad] {M : GKModule Ad V} (A : CommutingAction M G) (h : finrank k V = 1) :
    ∃ (χ : PairCharacter Ad) (ω : G →* kˣ), A.jointEigenspace χ ω = ⊤ := by
  have : Nontrivial V := Module.nontrivial_of_finrank_eq_succ h
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have : FiniteDimensional k V := Module.finite_of_finrank_eq_succ h
  have hμ := M.ρ.apply_eq_detChar_smul_of_finrank_le_one h.le
  have hω := A.ρ.apply_eq_detChar_smul_of_finrank_le_one h.le
  let e := LinearEquiv.smul_id_of_finrank_eq_one h
  let c : 𝔤 →ₗ[k] k := e.symm.toLinearMap ∘ₗ (LieModule.toEnd k 𝔤 V).toLinearMap
  have hc (x : 𝔤) (v : V) : ⁅x, v⁆ = c x • v :=
    (LinearMap.congr_fun (e.apply_symm_apply (LieModule.toEnd k 𝔤 V x)) v).symm
  have hinj {a b : k} (hab : a • v = b • v) : a = b := smul_left_injective k hv hab
  refine ⟨⟨{ c with map_lie' := fun {x y} ↦ hinj ?_ }, M.ρ.detChar, fun a x ↦ ?_⟩,
    A.ρ.detChar, eq_top_iff.2 fun w _ ↦ ⟨fun x ↦ hc x w, fun a ↦ hμ a w, fun g ↦ hω g w⟩⟩
  · simpa [trivial_lie_zero, hc, smul_smul, mul_comm] using leibniz_lie x y v
  · have h := M.map_lie a x v
    rw [hc, hc, map_smul, hμ, smul_comm, ← Units.smul_def, ← Units.smul_def] at h
    exact (hinj (smul_left_cancel _ (h.trans (smul_comm _ _ _)))).symm

variable [TopologicalSpace G] {χ : PairCharacter Ad} {ω : G →* kˣ}

/-- **The one-dimensional joint module of a smooth character is admissible**, and conversely. -/
@[simp]
theorem isAdmissible_ofCharacter_iff : (ofCharacter χ ω).IsAdmissible ↔ IsSmoothCharacter ω := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have := h.isSmooth
    have := (isIrreducible_ofCharacter (χ := χ) (ω := ω)).nontrivial
    exact isSmoothCharacter_of_forall_apply_eq_smul (ofCharacter_ρ_apply (χ := χ) (ω := ω))
  · have : FiniteDimensional k (LieCharacterTwist χ.toLieCharacter (TrivialLieModule k 𝔤 k)) :=
      Module.finite_of_finrank_eq_succ (finrank_ofCharacter χ)
    have : (ofCharacter χ ω).ρ.IsSmooth := ⟨fun v ↦ by
      obtain rfl | hv := eq_or_ne v 0
      · simp [stabilizer_zero]
      · rw [← ker_eq_stabilizer_of_forall_apply_eq_smul ofCharacter_ρ_apply hv]
        exact isSmoothCharacter_iff.1 h⟩
    exact isAdmissible_of_finiteDimensional _

end Group

end TauCeti.GKModule.CommutingAction
