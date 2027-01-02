/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.Faithful.Basic
public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.LocalMap.Frobenius
public import TauCeti.RepresentationTheory.Langlands.LGroup.Coefficients.Basic
public import TauCeti.RepresentationTheory.Langlands.LGroup.HomSemisimple
public import TauCeti.Topology.Algebra.Module.FGContinuous.Compacts
import TauCeti.Algebra.AlgebraicGroup.CondensedFamily
import TauCeti.Algebra.AlgebraicGroup.Representation.SemisimplePoint.ConjugacyDescent
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.PointAction
import TauCeti.Algebra.Group.Conj
import TauCeti.RepresentationTheory.Charpoly
import TauCeti.RepresentationTheory.Langlands.LGroup.ConjugacyDescent

/-!
# Compatible global parameters over a function field

Let `F` be a function field over a finite field `𝔽`, let `E/F` be a normal extension, usually an
algebraic closure, in which the algebraic closure of `𝔽` is infinite, and let `W_F` be the Weil
group of `F` with its Weil topology. Let a finite group `Q` act on an affine group `G` over a
commutative ring `k`, usually a field, and let `η : W_F → Q` be a continuous homomorphism. Let `K`
be a field over `k`. In the application `k` is an algebraic closure of `ℚ`, `K` is an algebraic
closure of `ℚ_ℓ` with a fixed embedding of `k`, `G` is the dual group of a reductive group over `F`,
and `G ⋊ Q` is a finite form of its L-group.

Let `S` be a set of places of `F`, and let `s P` be a conjugacy class of `G(k) ⋊ Q` for each place
`P`. In the application `s P` is, for `P` outside `S`, the Satake class of the local component at
`P` of an irreducible discrete automorphic representation `π` which is unramified outside `S`. A
homomorphism `φ : W_F → G(K) ⋊ Q` is a *compatible global parameter* for the family `s`
(`TauCeti.Langlands.IsCompatibleParameter`) if

* it lies over `η`, it is continuous, and it is semisimple;
* it is unramified outside `S`, that is, trivial on the inertia elements at the places outside `S`;
* for every place `P` outside `S` the value `φ(Frob_P)` at the geometric Frobenius `Frob_P` is
  semisimple, and its conjugacy class in `G(K) ⋊ Q` is the image of `s P`.

If `k` is a field, the classes `s P` at the places outside `S` are then semisimple too
(`TauCeti.Langlands.IsCompatibleParameter.isSemisimplePoint_of_mk_eq`).

Here *continuous* means that each function on `G` gives a function on `W_F` which, on compact
subsets, is continuous with a finite coefficient model over a topological ring `R`, such as `ℤ_ℓ`
or `ℚ_ℓ`. The finite group `Q` is meant to be discrete, as it is in the application. The definition
allows any topology on `Q`, but invariance under conjugation and the continuity of `τ ∘ φ` below are
proved for discrete `Q` only.

The classes are those of the whole group `G(K) ⋊ Q`, because the element `Frob_P` is only defined up
to conjugation in `W_F` and inertia, and conjugation by a value of `φ` need not be conjugation by an
element of `G(K)`. The values of `s` at the places in `S` play no role.

The condition compares classes over `k` with classes over `K`, so it can only be stated for classes
that are defined over `k`. If `k` and `K` are algebraically closed, then
`TauCeti.Langlands.exists_isCompatibleParameter_iff` says when a continuous semisimple `φ` over `η`
which is unramified outside `S` is compatible with some family: the elements `φ(Frob_P)` must be
semisimple, and their eigenvalues on one faithful representation of `G ⋊ Q` must lie in `k`.

If `k` is algebraically closed and `G` is of finite type, then a family with which `φ` is compatible
is unique outside `S` (`TauCeti.Langlands.IsCompatibleParameter.eqOn`). In the other direction the
family determines the class of `φ` at each Frobenius element outside `S`
(`TauCeti.Langlands.IsCompatibleParameter.isConj_apply`); this file makes no statement about the
global conjugacy class of `φ`.

## The local systems

An algebraic representation `τ` of `G ⋊ Q` on a finite-dimensional space `V` gives the
representation `τ ∘ φ` of `W_F` on `K ⊗ V`, which is
`TauCeti.Langlands.LGroup.algebraicComp φ V`. For a compatible parameter it is semisimple (by
definition) and unramified outside `S`, and if `Q` is discrete it is continuous. The characteristic
polynomial of `Frob_P` on it is that of `τ(s P)`, with coefficients in `k`.

In the application, with `S` finite, `E` an algebraic closure of `F` and `ℓ` invertible in `F`, such
a representation corresponds to a lisse Weil sheaf on the complement of `S` in the curve of `F`.
This is only motivation: the file works with the representation of `W_F` and constructs no
sheaf.

## Main definitions

* `TauCeti.Langlands.IsCompatibleParameter`: compatible global parameters.

## Main results

* `TauCeti.Langlands.IsCompatibleParameter.of_exists_hasLocalDegree`: it suffices to test one
  Frobenius element at each place outside `S`.
* `TauCeti.Langlands.IsCompatibleParameter.eqOn`: the parameter determines the classes outside `S`,
  if `k` is algebraically closed and `G` is of finite type.
* `TauCeti.Langlands.IsCompatibleParameter.isConj_apply`: the classes determine the parameter
  locally at the Frobenius elements outside `S`.
* `TauCeti.Langlands.IsCompatibleParameter.isSemisimplePoint_of_mk_eq`: the classes outside `S` are
  semisimple, if `k` is a field.
* `TauCeti.Langlands.IsCompatibleParameter.conj`, `TauCeti.Langlands.IsCompatibleParameter.map`:
  conjugation by `G(K)`, for discrete `Q`, and functoriality in `G` and `Q`.
* `TauCeti.Langlands.IsCompatibleParameter.fgContinuousOnCompacts_algebraicComp`,
  `TauCeti.Langlands.IsCompatibleParameter.algebraicComp_apply_eq_one`: the representations
  `τ ∘ φ` are continuous, for discrete `Q`, and unramified outside `S`.
* `TauCeti.Langlands.IsCompatibleParameter.charpoly_algebraicComp`: the characteristic
  polynomials of Frobenius elements.
* `TauCeti.Langlands.exists_isCompatibleParameter_iff`: the criterion for the existence of a
  compatible family of classes over `k`, if `k` and `K` are algebraically closed.

## References

* D. Ciubotaru, M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300, §9.1, Definition 9.4 and Conjecture 9.5.
* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), §0.
-/

public section

noncomputable section

open CategoryTheory SemidirectProduct WithConv TauCeti.CommHopfAlgCat TauCeti.HopfAlgebra
open TauCeti.Langlands.LGroup
open scoped TensorProduct

namespace TauCeti.Langlands

universe u

-- The Weil topology on `WeilGroup 𝔽 F E` is defined if the algebraic closure of `𝔽` in `E` is
-- infinite.
variable {𝔽 F E : Type*} [Field 𝔽] [Fintype 𝔽] [Field F] [Algebra 𝔽 F] [Field E] [Algebra F E]
  [Algebra 𝔽 E] [Normal F E] [Infinite (algebraicClosure 𝔽 E)]
  [∀ P : Place 𝔽 F, Finite P.ResidueField]
  {Q : Type u} [Group Q] [Finite Q] [TopologicalSpace Q] {K : Type u} [Field K]

section CommRing

variable {k : Type u} [CommRing k] {H : _root_.CommHopfAlgCat.{u} k} {ρ : Q →* Aut H} [Algebra k K]

/-- A homomorphism `φ : W_F → G(K) ⋊ Q` from the Weil group of a function field is a **compatible
global parameter**, outside the set `S` of places, for a family `s` of conjugacy classes of
`G(k) ⋊ Q`, if it is a continuous semisimple homomorphism over `η` which is unramified outside `S`,
and if for every place `P` outside `S` the element `φ(Frob_P)` is semisimple and its class is the
image of `s P` in `G(K) ⋊ Q`. Continuity is with a finite coefficient model over the topological
ring `R`. -/
structure IsCompatibleParameter (R : Type*) [CommSemiring R] [TopologicalSpace R] [Algebra R K]
    (η : WeilGroup 𝔽 F E →ₜ* Q) (S : Set (Place 𝔽 F)) (s : Place 𝔽 F → ConjClasses (LGroup ρ k))
    (φ : WeilGroup 𝔽 F E →* LGroup ρ K) : Prop where
  /-- The homomorphism lies over `η`. -/
  right_apply (w : WeilGroup 𝔽 F E) : (φ w).right = η w
  /-- The homomorphism is continuous: each function on `G` gives a function on the Weil group which
  on compact subsets is continuous with a finite coefficient model over `R`. -/
  fgContinuousOnCompacts_left (a : H) : FGContinuousOnCompacts R fun w ↦ (φ w).left.ofConv a
  /-- The homomorphism is semisimple. -/
  isSemisimpleHom : IsSemisimpleHom φ
  /-- The homomorphism is unramified outside `S`. -/
  apply_eq_one {P : Place 𝔽 F} (hP : P ∉ S) {i : WeilGroup 𝔽 F E}
    (hi : WeilGroup.HasLocalDegree P i 1) : φ i = 1
  /-- The values at the Frobenius elements outside `S` are semisimple. -/
  isSemisimplePoint_apply {P : Place 𝔽 F} (hP : P ∉ S) {Φ : WeilGroup 𝔽 F E}
    (hΦ : WeilGroup.HasLocalDegree P Φ (.ofAdd 1)) :
    IsSemisimplePoint (ConstantGroup.semidirectPoint ρ K (φ Φ))
  /-- Outside `S` the image in `K` of the given class is the class of Frobenius. -/
  map_eq_mk {P : Place 𝔽 F} (hP : P ∉ S) {Φ : WeilGroup 𝔽 F E}
    (hΦ : WeilGroup.HasLocalDegree P Φ (.ofAdd 1)) :
    (s P).map (mapValue ρ (Algebra.ofId k K)) = ConjClasses.mk (φ Φ)

namespace IsCompatibleParameter

variable {R : Type*} [CommSemiring R] [TopologicalSpace R] [Algebra R K]
  {η : WeilGroup 𝔽 F E →ₜ* Q} {S : Set (Place 𝔽 F)} {s s' : Place 𝔽 F → ConjClasses (LGroup ρ k)}
  {φ φ' : WeilGroup 𝔽 F E →* LGroup ρ K}

/-! ### One Frobenius element at each place -/

/-- **It suffices to test one Frobenius element at each place** outside `S`, for a continuous
semisimple homomorphism over `η` which is unramified outside `S`. -/
theorem of_exists_hasLocalDegree (hη : ∀ w, (φ w).right = η w)
    (hcont : ∀ a : H, FGContinuousOnCompacts R fun w ↦ (φ w).left.ofConv a)
    (hss : IsSemisimpleHom φ) (hunr : ∀ P ∉ S, ∀ i, WeilGroup.HasLocalDegree P i 1 → φ i = 1)
    (h : ∀ P ∉ S, ∃ Φ, WeilGroup.HasLocalDegree P Φ (.ofAdd 1) ∧
      IsSemisimplePoint (ConstantGroup.semidirectPoint ρ K (φ Φ)) ∧
        (s P).map (mapValue ρ (Algebra.ofId k K)) = ConjClasses.mk (φ Φ)) :
    IsCompatibleParameter R η S s φ where
  right_apply := hη
  fgContinuousOnCompacts_left := hcont
  isSemisimpleHom := hss
  apply_eq_one hP _ hi := hunr _ hP _ hi
  isSemisimplePoint_apply {P} hP Φ hΦ := by
    obtain ⟨Φ', hΦ', hs, -⟩ := h P hP
    exact (isSemisimplePoint_iff_of_isConj ((ConstantGroup.semidirectPoint ρ K).map_isConj
      (hΦ.isConj_apply (hunr P hP) hΦ'))).1 hs
  map_eq_mk {P} hP Φ hΦ := by
    obtain ⟨Φ', hΦ', -, hm⟩ := h P hP
    exact hm.trans (ConjClasses.mk_eq_mk_iff_isConj.2 (hΦ.isConj_apply (hunr P hP) hΦ'))

/-! ### Dependence on the data -/

/-- Enlarging the set of places at which nothing is required. -/
theorem mono (h : IsCompatibleParameter R η S s φ) {S' : Set (Place 𝔽 F)} (hS : S ⊆ S') :
    IsCompatibleParameter R η S' s φ where
  right_apply := h.right_apply
  fgContinuousOnCompacts_left := h.fgContinuousOnCompacts_left
  isSemisimpleHom := h.isSemisimpleHom
  apply_eq_one hP := h.apply_eq_one (mt (@hS _) hP)
  isSemisimplePoint_apply hP := h.isSemisimplePoint_apply (mt (@hS _) hP)
  map_eq_mk hP := h.map_eq_mk (mt (@hS _) hP)

/-- Only the classes at the places outside `S` matter. -/
theorem congr (h : IsCompatibleParameter R η S s φ) (hs : Set.EqOn s s' Sᶜ) :
    IsCompatibleParameter R η S s' φ where
  right_apply := h.right_apply
  fgContinuousOnCompacts_left := h.fgContinuousOnCompacts_left
  isSemisimpleHom := h.isSemisimpleHom
  apply_eq_one := h.apply_eq_one
  isSemisimplePoint_apply := h.isSemisimplePoint_apply
  map_eq_mk hP _ hΦ := hs hP ▸ h.map_eq_mk hP hΦ

/-- **The classes determine a parameter locally at the Frobenius elements outside `S`**: two
parameters which are compatible with the same family have conjugate values there. The conjugating
element can depend on the place. -/
theorem isConj_apply (h : IsCompatibleParameter R η S s φ)
    (h' : IsCompatibleParameter R η S s φ') {P : Place 𝔽 F} (hP : P ∉ S) {Φ Φ' : WeilGroup 𝔽 F E}
    (hΦ : WeilGroup.HasLocalDegree P Φ (.ofAdd 1))
    (hΦ' : WeilGroup.HasLocalDegree P Φ' (.ofAdd 1)) : IsConj (φ Φ) (φ' Φ') :=
  ConjClasses.mk_eq_mk_iff_isConj.1 ((h.map_eq_mk hP hΦ).symm.trans (h'.map_eq_mk hP hΦ'))

/-- A representative over `k` of the class at a place outside `S` becomes conjugate over `K` to the
value of the parameter at Frobenius. -/
theorem isConj_mapValue (h : IsCompatibleParameter R η S s φ) {P : Place 𝔽 F} (hP : P ∉ S)
    {x : LGroup ρ k} (hx : ConjClasses.mk x = s P) {Φ : WeilGroup 𝔽 F E}
    (hΦ : WeilGroup.HasLocalDegree P Φ (.ofAdd 1)) :
    IsConj (mapValue ρ (Algebra.ofId k K) x) (φ Φ) := by
  rw [← ConjClasses.mk_eq_mk_iff_isConj, ← h.map_eq_mk hP hΦ, ← hx, ConjClasses.map_mk]

/-! ### Conjugation -/

/-- **Conjugation by a point of `G` over `K`** preserves compatible parameters, if `Q` is
discrete. -/
theorem conj [DiscreteTopology Q] (h : IsCompatibleParameter R η S s φ)
    (g : WithConv (H →ₐ[k] K)) :
    IsCompatibleParameter R η S s
      ((MulAut.conj (inl g : LGroup ρ K) : LGroup ρ K →* LGroup ρ K).comp φ) where
  right_apply w := by simp [h.right_apply]
  fgContinuousOnCompacts_left a := by
    have hη : IsLocallyConstant η := (IsLocallyConstant.iff_continuous _).2 η.continuous_toFun
    have hw (w : WeilGroup 𝔽 F E) :
        ((MulAut.conj (inl g : LGroup ρ K) : LGroup ρ K →* LGroup ρ K).comp φ w).left =
          g * (φ w).left * (pointsAction ρ K (η w) g)⁻¹ := by
      simp [SemidirectProduct.mul_left, h.right_apply]
    simp only [hw]
    exact hη.fgContinuousOnCompacts_apply
      (F := fun q w ↦ (g * (φ w).left * (pointsAction ρ K q g)⁻¹).ofConv a)
      fun q ↦ fgContinuousOnCompacts_const_mul_mul_const_apply h.fgContinuousOnCompacts_left _ _ a
  isSemisimpleHom := (isSemisimpleHom_conj_iff _).2 h.isSemisimpleHom
  apply_eq_one hP _ hi := by simp [h.apply_eq_one hP hi]
  isSemisimplePoint_apply hP Φ hΦ :=
    (isSemisimplePoint_iff_of_isConj ((ConstantGroup.semidirectPoint ρ K).map_isConj
      (isConj_iff.2 ⟨inl g, by simp⟩))).1
      (h.isSemisimplePoint_apply hP hΦ)
  map_eq_mk hP Φ hΦ := (h.map_eq_mk hP hΦ).trans <|
    ConjClasses.mk_eq_mk_iff_isConj.2 (isConj_iff.2 ⟨inl g, by simp⟩)

/-! ### Functoriality -/

/-- **Functoriality.** Let `f : G → G'` be a homomorphism that is equivariant along a homomorphism
`θ : Q → Q'` of finite groups. The homomorphism of L-groups given by `f` and `θ` sends compatible
parameters over `η` to compatible parameters over `θ ∘ η`, for the images of the classes. With
`θ` the identity this is functoriality in `G`, and with `f` the identity it is the change of the
finite form of the L-group. -/
theorem map {H' : _root_.CommHopfAlgCat.{u} k} {Q' : Type u} [Group Q'] [Finite Q']
    [TopologicalSpace Q'] {ρ' : Q' →* Aut H'} {f : H' ⟶ H} {θ : Q →* Q'}
    {η' : WeilGroup 𝔽 F E →ₜ* Q'} (h : IsCompatibleParameter R η S s φ)
    (hη : ∀ w, η' w = θ (η w)) (hf : ∀ q, (ρ' (θ q)).asIso.hom ≫ f = f ≫ (ρ q).asIso.hom) :
    IsCompatibleParameter R η' S (fun P ↦ (s P).map (LGroup.map f θ hf k))
      ((LGroup.map f θ hf K).comp φ) where
  right_apply w := by simp [h.right_apply, hη]
  fgContinuousOnCompacts_left a := by simpa using h.fgContinuousOnCompacts_left (f.hom a)
  isSemisimpleHom := h.isSemisimpleHom.map hf
  apply_eq_one hP _ hi := by rw [MonoidHom.comp_apply, h.apply_eq_one hP hi, map_one]
  isSemisimplePoint_apply hP _ hΦ := by
    rw [MonoidHom.comp_apply, ← mapDomain_restrictActing_comp_mapNormal_semidirectPoint_eq_map]
    exact (h.isSemisimplePoint_apply hP hΦ).mapDomain _
  map_eq_mk {P} hP Φ hΦ := by
    obtain ⟨y, hy⟩ := ConjClasses.exists_rep (s P)
    have := (LGroup.map f θ hf K).map_isConj (h.isConj_mapValue hP hy hΦ)
    rw [← mapValue_map] at this
    simp only [← hy, ConjClasses.map_mk, MonoidHom.comp_apply]
    exact ConjClasses.mk_eq_mk_iff_isConj.2 this

/-! ### The local systems -/

section LocalSystem

variable (V : Type*) [AddCommMonoid V] [Module k V]
  [Comodule k (ConstantGroup.action ρ).coordinateHopfAlgebra V]

/-- **The representation `τ ∘ φ` is unramified outside `S`.** -/
theorem algebraicComp_apply_eq_one (h : IsCompatibleParameter R η S s φ) {P : Place 𝔽 F}
    (hP : P ∉ S) {i : WeilGroup 𝔽 F E} (hi : WeilGroup.HasLocalDegree P i 1) :
    algebraicComp φ V i = 1 := by
  rw [algebraicComp_apply, h.apply_eq_one hP hi, map_one]

section Continuity

-- The actions of `k` and `R` on a commutative algebra over both of them commute.
attribute [local instance] SMulCommClass.of_commMonoid

/-- **The representation `τ ∘ φ` is continuous if `Q` is discrete**: the orbit map of each vector
is, on compact subsets, continuous with a finite coefficient model over `R`. -/
theorem fgContinuousOnCompacts_algebraicComp [DiscreteTopology Q]
    (h : IsCompatibleParameter R η S s φ) (v : K ⊗[k] V) :
    FGContinuousOnCompacts R fun w ↦ algebraicComp φ V w v :=
  LGroup.fgContinuousOnCompacts_algebraicComp
    (by simpa only [h.right_apply] using
      (IsLocallyConstant.iff_continuous η).2 (map_continuous η)) h.fgContinuousOnCompacts_left v

end Continuity

/-- **The characteristic polynomial of Frobenius on `τ ∘ φ`** at a place outside `S` is that of
`τ(x)`, for an element `x` of the class at this place. So its coefficients come from `k`. -/
theorem charpoly_algebraicComp [Module.Free k V] [Module.Finite k V]
    (h : IsCompatibleParameter R η S s φ) {P : Place 𝔽 F} (hP : P ∉ S) {x : LGroup ρ k}
    (hx : ConjClasses.mk x = s P) {Φ : WeilGroup 𝔽 F E}
    (hΦ : WeilGroup.HasLocalDegree P Φ (.ofAdd 1)) :
    (algebraicComp φ V Φ).charpoly =
      (representation ρ k V x).charpoly.map (algebraMap k K) := by
  obtain ⟨c, hc⟩ := isConj_iff.1 (h.isConj_mapValue hP hx hΦ)
  -- Conjugation by `c` does not change the characteristic polynomial.
  have hconj : (algebraicComp φ V Φ).charpoly =
      (representation ρ K V (mapValue ρ (Algebra.ofId k K) x)).charpoly := by
    rw [algebraicComp_apply, ← hc, Representation.charpoly_apply_conj]
  rw [hconj]
  -- The characteristic polynomial commutes with the change of coefficients from `k` to `K`.
  simpa only [representation_apply, Comodule.pointsRepresentation_apply,
    ← mapValue_semidirectPoint, AlgHom.mapValue_apply, Algebra.toRingHom_ofId] using
    Comodule.charpoly_endOfPoint_comp (M := V) (ConstantGroup.semidirectPoint ρ k x).ofConv
      (Algebra.ofId k K)

end LocalSystem

end IsCompatibleParameter

end CommRing

/-! ### Classes over a field -/

section Field

variable {k : Type u} [Field k] {H : _root_.CommHopfAlgCat.{u} k} {ρ : Q →* Aut H} [Algebra k K]

namespace IsCompatibleParameter

variable {R : Type*} [CommSemiring R] [TopologicalSpace R] [Algebra R K]
  {η : WeilGroup 𝔽 F E →ₜ* Q} {S : Set (Place 𝔽 F)} {s s' : Place 𝔽 F → ConjClasses (LGroup ρ k)}
  {φ : WeilGroup 𝔽 F E →* LGroup ρ K}

/-- **A parameter determines the classes outside `S`**, if `k` is algebraically closed and `G` is of
finite type. -/
theorem eqOn [IsAlgClosed k] [Algebra.FiniteType k H] (h : IsCompatibleParameter R η S s φ)
    (h' : IsCompatibleParameter R η S s' φ) : Set.EqOn s s' Sᶜ := fun P hP ↦ by
  obtain ⟨Φ, hΦ⟩ := WeilGroup.exists_hasLocalDegree E P (.ofAdd 1)
  exact conjClasses_map_mapValue_ofId_injective K
    ((h.map_eq_mk hP hΦ).trans (h'.map_eq_mk hP hΦ).symm)

/-- **The classes outside `S` are semisimple.** -/
theorem isSemisimplePoint_of_mk_eq (h : IsCompatibleParameter R η S s φ) {P : Place 𝔽 F}
    (hP : P ∉ S) {x : LGroup ρ k} (hx : ConjClasses.mk x = s P) :
    IsSemisimplePoint (ConstantGroup.semidirectPoint ρ k x) := by
  obtain ⟨Φ, hΦ⟩ := WeilGroup.exists_hasLocalDegree E P (.ofAdd 1)
  refine .of_mapValue (Algebra.ofId k K) ?_
  rw [mapValue_semidirectPoint,
    isSemisimplePoint_iff_of_isConj
      ((ConstantGroup.semidirectPoint ρ K).map_isConj (h.isConj_mapValue hP hx hΦ))]
  exact h.isSemisimplePoint_apply hP hΦ

/-- The eigenvalues of Frobenius on `τ ∘ φ` at a place outside `S` lie in `k`, if `k` is
algebraically closed. For `k` an algebraic closure of `ℚ` this says that they are algebraic
numbers. -/
theorem mem_range_algebraMap_of_hasEigenvalue [IsAlgClosed k] (V : Type*) [AddCommGroup V]
    [Module k V] [Comodule k (ConstantGroup.action ρ).coordinateHopfAlgebra V]
    (h : IsCompatibleParameter R η S s φ) {P : Place 𝔽 F} (hP : P ∉ S) {Φ : WeilGroup 𝔽 F E}
    (hΦ : WeilGroup.HasLocalDegree P Φ (.ofAdd 1)) {μ : K}
    (hμ : Module.End.HasEigenvalue (algebraicComp φ V Φ) μ) : μ ∈ (algebraMap k K).range := by
  obtain ⟨x, hx⟩ := ConjClasses.exists_rep (s P)
  rw [algebraicComp_apply_eq_endOfPoint] at hμ
  refine mem_range_algebraMap_of_hasEigenvalue_endOfPoint
    (y := ConstantGroup.semidirectPoint ρ k x) ?_ hμ
  rw [mapValue_semidirectPoint]
  exact MonoidHom.map_isConj _ (h.isConj_mapValue hP hx hΦ)

end IsCompatibleParameter

/-! ### Existence -/

/-- **The criterion for compatibility with some family of classes over `k`.** Let `k` and `K` be
algebraically closed, and let `V` be a faithful representation of `G ⋊ Q`. A continuous semisimple
homomorphism `φ : W_F → G(K) ⋊ Q` over `η` which is unramified outside `S` is a compatible parameter
for some family of classes over `k` exactly when its values at the Frobenius elements outside `S`
are semisimple and have their eigenvalues on `V` in `k`. -/
theorem exists_isCompatibleParameter_iff [IsAlgClosed k] [IsAlgClosed K] {R : Type*}
    [CommSemiring R] [TopologicalSpace R] [Algebra R K] {η : WeilGroup 𝔽 F E →ₜ* Q}
    {S : Set (Place 𝔽 F)} {φ : WeilGroup 𝔽 F E →* LGroup ρ K} {V : Type u} [AddCommGroup V]
    [Module k V]
    [Comodule k (ConstantGroup.action ρ).coordinateHopfAlgebra V]
    (hV : Comodule.IsFaithful (k := k) (H := (ConstantGroup.action ρ).coordinateHopfAlgebra)
      (V := V))
    (hη : ∀ w, (φ w).right = η w)
    (hcont : ∀ a : H, FGContinuousOnCompacts R fun w ↦ (φ w).left.ofConv a)
    (hss : IsSemisimpleHom φ)
    (hunr : ∀ P ∉ S, ∀ i, WeilGroup.HasLocalDegree P i 1 → φ i = 1) :
    (∃ s, IsCompatibleParameter R η S s φ) ↔
      ∀ P ∉ S, ∀ Φ, WeilGroup.HasLocalDegree P Φ (.ofAdd 1) →
        IsSemisimplePoint (ConstantGroup.semidirectPoint ρ K (φ Φ)) ∧
          ∀ μ, Module.End.HasEigenvalue (algebraicComp φ V Φ) μ →
            μ ∈ (algebraMap k K).range := by
  refine ⟨fun ⟨s, h⟩ P hP Φ hΦ ↦ ⟨h.isSemisimplePoint_apply hP hΦ, fun μ hμ ↦
    h.mem_range_algebraMap_of_hasEigenvalue V hP hΦ hμ⟩, fun h ↦ ?_⟩
  have hc (P : Place 𝔽 F) (hP : P ∉ S) : ∃ c : ConjClasses (LGroup ρ k),
      ∃ Φ, WeilGroup.HasLocalDegree P Φ (.ofAdd 1) ∧
        IsSemisimplePoint (ConstantGroup.semidirectPoint ρ K (φ Φ)) ∧
          c.map (mapValue ρ (Algebra.ofId k K)) = ConjClasses.mk (φ Φ) := by
    obtain ⟨Φ, hΦ⟩ := WeilGroup.exists_hasLocalDegree E P (.ofAdd 1)
    obtain ⟨hs, hμ⟩ := h P hP Φ hΦ
    simp only [algebraicComp_apply_eq_endOfPoint] at hμ
    rw [← toFiniteForm_id] at hμ
    obtain ⟨c, hc, -⟩ := existsUnique_conjClasses_map_eq_of_isSemisimplePoint_toFiniteForm _ hV
      (by rwa [toFiniteForm_id]) hμ
    exact ⟨c, Φ, hΦ, hs, hc⟩
  choose! s hs using hc
  exact ⟨s, .of_exists_hasLocalDegree hη hcont hss hunr hs⟩

end Field

end TauCeti.Langlands
