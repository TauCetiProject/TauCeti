/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Place.Completion.LocalField
public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.LocalMap.Topology
public import TauCeti.RepresentationTheory.Langlands.ArthurHom.FGContinuous
public import TauCeti.RepresentationTheory.Langlands.ArthurHom.Unramified
import TauCeti.GroupTheory.SemidirectProduct

/-!
# Weak global Arthur homomorphisms of a function field

Let `F` be a function field over a finite field `𝔽`, let `E/F` be a normal extension, usually an
algebraic closure, and let `W_F` be the Weil group of `F` with its Weil topology. Let a discrete
group `Q` act on an affine group `G` over a field `k` through a finite group of automorphisms, and
let `η : W_F → Q` be a continuous homomorphism. In the application `k` is an algebraic closure of
`ℚ_ℓ`, the group `G` is the dual group of a reductive group over `F` which splits over a finite
Galois extension of `F`, the group `Q` is the Galois group of this extension and `G(k) ⋊ Q` is the
finite form of the L-group.

A *weak global Arthur homomorphism* (`TauCeti.Langlands.WeakGlobalArthurHom`) is a homomorphism
`ψ : W_F × SL₂(k) → G(k) ⋊ Q` over `η`, algebraic on `SL₂`, which is

* continuous with a finite coefficient model on `W_F`, that is, FG-continuous over a topological
  ring `R` such as `ℚ_ℓ` (`TauCeti.Langlands.ArthurLHom.IsFGContinuous`);
* unramified outside a given set `S` of places, which is finite in the application;
* Frobenius-semisimple at the places outside `S`.

*Weak* means that no boundedness is required; this is a condition at an embedding of `k` in `ℂ`.
At a place in `S` nothing is required. The restriction of `ψ` to the local Weil group can have its
own monodromy there, which has nothing to do with the factor `SL₂`.

## The Satake evaluation

Let `P` be a place outside `S` and let `v` be a square root of the number `q_P` of elements of its
residue field. The *Satake evaluation* of `ψ` at `P` is the class of `ψ(Frob_P, diag(v, v⁻¹))` under
conjugation by `G(k)`, for a lift `Frob_P` of the geometric Frobenius. It is the class
`(ψ.atPlace j).satakeClass v`, where `j : E → (F_P)ᵃˡᵍ` is an embedding, that is, a place of `E`
above `P`. It is a semisimple class in the component of `Frob_P`, it does not depend on the lift of
Frobenius, and it descends to conjugacy classes of weak global Arthur homomorphisms. Another
embedding `j` replaces it by its conjugate by a value of `ψ` on `W_F`. This element need not lie in
`G(k)`, so the class itself can change, as `Frob_P` does; it does not change if `η` is trivial, as
for a split group.

## Main definitions

* `TauCeti.Langlands.ArthurLHom.atPlace`: the localization at a place.
* `TauCeti.Langlands.WeakGlobalArthurHom`: weak global Arthur homomorphisms, with the action of
  `G(k)` by conjugation.
* `TauCeti.Langlands.WeakGlobalArthurClass`: conjugacy classes of weak global Arthur homomorphisms,
  with the orbit `TauCeti.Langlands.WeakGlobalArthurClass.nilpotentOrbit` of `N_ψ`.
* `TauCeti.Langlands.WeakGlobalArthurClass.satakeClass`: the Satake evaluation.

## Main results

* `TauCeti.Langlands.ArthurLHom.exists_satakeClass_atPlace_eq`,
  `TauCeti.Langlands.ArthurLHom.satakeClass_atPlace_eq_of_forall_eq_one`: the dependence of the
  Satake evaluation on the embedding.
* `TauCeti.Langlands.WeakGlobalArthurClass.isSemisimple_satakeClass`,
  `TauCeti.Langlands.WeakGlobalArthurClass.right_satakeClass`: the Satake evaluation is a semisimple
  class in the component of Frobenius.

## References

* D. Ciubotaru, M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300, §1.2.
* J. Arthur, *Unipotent automorphic representations: conjectures*, Astérisque 171–172 (1989), §4.
-/

public section

noncomputable section

open CategoryTheory SemidirectProduct TauCeti.ClassFieldTheory Matrix.SpecialLinearGroup WithConv
open scoped MatrixGroups PlaceCompletionExtension

namespace TauCeti.Langlands

universe u

variable {𝔽 F E : Type*} [Field 𝔽] [Fintype 𝔽] [Field F] [Algebra 𝔽 F] [Field E] [Algebra F E]
  [Algebra 𝔽 E] [Normal F E] [Infinite (algebraicClosure 𝔽 E)]

/-! ### Localization at a place -/

namespace ArthurLHom

section CommRing

variable {k : Type u} [CommRing k] {H : _root_.CommHopfAlgCat.{u} k} {Q : Type*} [Group Q]
  {ρ : Q →* Aut H} {η : TauCeti.WeilGroup 𝔽 F E →* Q}

/-- **The localization at a place `P`** of an Arthur homomorphism of `W_F`, for an embedding `j` of
`E` in an algebraic closure of the completion at `P`. -/
def atPlace (ψ : ArthurLHom ρ η) {P : Place 𝔽 F} [Finite P.ResidueField]
    (j : E →ₐ[F] AlgebraicClosure P.Completion) :
    ArthurLHom ρ
      (η.comp (continuousLocalWeilMap 𝔽 j : ClassFieldTheory.WeilGroup P.Completion →* _)) :=
  ψ.comp (continuousLocalWeilMap 𝔽 j : ClassFieldTheory.WeilGroup P.Completion →* _)

variable (ψ : ArthurLHom ρ η) {P : Place 𝔽 F} [Finite P.ResidueField]
  (j j' : E →ₐ[F] AlgebraicClosure P.Completion)

/-- The restriction to the local Weil group of the localization. -/
@[simp]
theorem weil_atPlace_apply (w : ClassFieldTheory.WeilGroup P.Completion) :
    (ψ.atPlace j).weil w = ψ.weil (continuousLocalWeilMap 𝔽 j w) := by
  simp [atPlace]

/-- Localization does not change the restriction to `SL₂`. -/
@[simp]
theorem sl2_atPlace : (ψ.atPlace j).sl2 = ψ.sl2 := by
  simp [atPlace]

/-- The values of the localization. -/
@[simp]
theorem toMonoidHom_atPlace_apply (x : ClassFieldTheory.WeilGroup P.Completion × SL(2, k)) :
    (ψ.atPlace j).toMonoidHom x = ψ.toMonoidHom (continuousLocalWeilMap 𝔽 j x.1, x.2) := by
  simp [atPlace]

/-- Localization commutes with conjugation. -/
@[simp]
theorem smul_atPlace (g : WithConv (H →ₐ[k] k)) : (g • ψ).atPlace j = g • ψ.atPlace j :=
  ψ.smul_comp _ g

/-- Localization does not change the nilpotent element. -/
@[simp]
theorem nilpotent_atPlace : (ψ.atPlace j).nilpotent = ψ.nilpotent :=
  ψ.nilpotent_comp _

/-- Whether the localization at `P` is unramified does not depend on the embedding. -/
theorem isUnramified_atPlace_iff :
    (ψ.atPlace j).IsUnramified ↔ (ψ.atPlace j').IsUnramified := by
  suffices ∀ j j' : E →ₐ[F] AlgebraicClosure P.Completion,
      (ψ.atPlace j).IsUnramified → (ψ.atPlace j').IsUnramified from ⟨this j j', this j' j⟩
  intro j j' h
  obtain ⟨u, g, hu⟩ := exists_continuousLocalWeilMap_eq_conj (k := 𝔽) j j'
  refine isUnramified_iff.2 fun σ ↦ ?_
  rw [weil_atPlace_apply, hu, weilConj_inertiaToWeil, map_mul, map_mul, map_inv,
    conj_eq_one_iff, ← weil_atPlace_apply]
  exact isUnramified_iff.1 h _

variable {ψ j} in
/-- **The Satake evaluation for another embedding.** The Satake evaluations at `P` for the
embeddings `j` and `j'` have representatives which are conjugate by a value of `ψ` on `W_F`. The
conjugating element does not depend on `v`. -/
theorem exists_satakeClass_atPlace_eq (h : (ψ.atPlace j).IsUnramified) :
    ∃ u : TauCeti.WeilGroup 𝔽 F E, ∀ v : kˣ, ∃ x : LGroup ρ k,
      (ψ.atPlace j).satakeClass v = InlConjClasses.mk x ∧
        (ψ.atPlace j').satakeClass v = InlConjClasses.mk (ψ.weil u * x * (ψ.weil u)⁻¹) := by
  obtain ⟨u, g, hu⟩ := exists_continuousLocalWeilMap_eq_conj (k := 𝔽) j j'
  obtain ⟨Φ, hΦ⟩ := surjective_weilDegree P.Completion (.ofAdd (-1))
  refine ⟨u, fun v ↦ ⟨_, h.satakeClass_eq_mk ((weilDegree_weilConj g Φ).trans hΦ) v, ?_⟩⟩
  rw [((ψ.isUnramified_atPlace_iff j j').1 h).satakeClass_eq_mk hΦ, toMonoidHom_atPlace_apply, hu,
    toMonoidHom_conj_apply, toMonoidHom_atPlace_apply]

variable {ψ j} in
/-- If `W_F` acts trivially, as for a split group, then the Satake evaluation at `P` does not depend
on the embedding. -/
theorem satakeClass_atPlace_eq_of_forall_eq_one (h : (ψ.atPlace j).IsUnramified)
    (hη : ∀ w, η w = 1) (v : kˣ) : (ψ.atPlace j').satakeClass v = (ψ.atPlace j).satakeClass v := by
  obtain ⟨u, hu⟩ := exists_satakeClass_atPlace_eq j' h
  obtain ⟨x, hx, hx'⟩ := hu v
  rw [hx, hx', ← SemidirectProduct.inl_left_of_right_eq_one ((ψ.right_weil u).trans (hη u)),
    InlConjClasses.mk_conj_inl]

end CommRing

section Field

variable {k : Type u} [Field k] {H : _root_.CommHopfAlgCat.{u} k} {Q : Type*} [Group Q]
  {ρ : Q →* Aut H} [Finite ρ.range] {η : TauCeti.WeilGroup 𝔽 F E →* Q}
  (ψ : ArthurLHom ρ η) {P : Place 𝔽 F} [Finite P.ResidueField]
  (j j' : E →ₐ[F] AlgebraicClosure P.Completion)

/-- Whether the localization at `P` is Frobenius-semisimple does not depend on the embedding. -/
theorem isFrobeniusSemisimple_atPlace_iff :
    (ψ.atPlace j).IsFrobeniusSemisimple ↔ (ψ.atPlace j').IsFrobeniusSemisimple := by
  suffices ∀ j j' : E →ₐ[F] AlgebraicClosure P.Completion,
      (ψ.atPlace j).IsFrobeniusSemisimple → (ψ.atPlace j').IsFrobeniusSemisimple from
    ⟨this j j', this j' j⟩
  intro j j' h
  obtain ⟨u, g, hu⟩ := exists_continuousLocalWeilMap_eq_conj (k := 𝔽) j j'
  refine isFrobeniusSemisimple_iff.2 fun Φ hΦ ↦ ?_
  rw [weil_atPlace_apply, hu, map_mul, map_mul, map_inv, LGroup.isSemisimple_conj_iff,
    ← weil_atPlace_apply]
  exact isFrobeniusSemisimple_iff.1 h _ ((weilDegree_weilConj g Φ).trans hΦ)

end Field

end ArthurLHom

/-! ### Weak global Arthur homomorphisms -/

variable {k : Type u} [Field k] {H : _root_.CommHopfAlgCat.{u} k} {Q : Type*} [Group Q]
  [TopologicalSpace Q] [∀ P : Place 𝔽 F, Finite P.ResidueField]

/-- A **weak global Arthur homomorphism** over `η : W_F → Q`, for a function field `F`: a
homomorphism `W_F × SL₂(k) → G(k) ⋊ Q` over `η`, algebraic on `SL₂`, which on `W_F` is FG-continuous
over `R`, unramified outside `S` and Frobenius-semisimple outside `S`. No boundedness is required.
-/
structure WeakGlobalArthurHom (R : Type*) [CommRing R] [TopologicalSpace R] [Algebra R k]
    (ρ : Q →* Aut H) [Finite ρ.range] (η : TauCeti.WeilGroup 𝔽 F E →ₜ* Q) (S : Set (Place 𝔽 F))
    extends ArthurLHom ρ (η : TauCeti.WeilGroup 𝔽 F E →* Q) where
  /-- The restriction to the Weil group is continuous with a finite coefficient model. -/
  isFGContinuous : toArthurLHom.IsFGContinuous R
  /-- The restriction to the Weil group is unramified outside `S`. -/
  isUnramified : ∀ P ∉ S, ∀ j : E →ₐ[F] AlgebraicClosure P.Completion,
    (toArthurLHom.atPlace j).IsUnramified
  /-- The values at Frobenius elements outside `S` are semisimple. -/
  isFrobeniusSemisimple : ∀ P ∉ S, ∀ j : E →ₐ[F] AlgebraicClosure P.Completion,
    (toArthurLHom.atPlace j).IsFrobeniusSemisimple

namespace WeakGlobalArthurHom

variable {R : Type*} [CommRing R] [TopologicalSpace R] [Algebra R k]
  {ρ : Q →* Aut H} [Finite ρ.range] {η : TauCeti.WeilGroup 𝔽 F E →ₜ* Q} {S : Set (Place 𝔽 F)}

/-- A weak global Arthur homomorphism is determined by the underlying Arthur homomorphism. -/
theorem toArthurLHom_injective :
    Function.Injective (toArthurLHom : WeakGlobalArthurHom R ρ η S → _) := by
  rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h
  congr

/-- A weak global Arthur homomorphism is determined by its restrictions to `W_F` and `SL₂`. -/
@[ext]
theorem ext {ψ ψ' : WeakGlobalArthurHom R ρ η S} (hw : ψ.weil = ψ'.weil) (hs : ψ.sl2 = ψ'.sl2) :
    ψ = ψ' :=
  toArthurLHom_injective (ArthurLHom.ext hw hs)

/-- Enlarging the set of places at which ramification is allowed. -/
def mono {S' : Set (Place 𝔽 F)} (hS : S ⊆ S') (ψ : WeakGlobalArthurHom R ρ η S) :
    WeakGlobalArthurHom R ρ η S' where
  toArthurLHom := ψ.toArthurLHom
  isFGContinuous := ψ.isFGContinuous
  isUnramified P hP := ψ.isUnramified P (mt (@hS P) hP)
  isFrobeniusSemisimple P hP := ψ.isFrobeniusSemisimple P (mt (@hS P) hP)

/-- Enlarging `S` does not change the underlying Arthur homomorphism. -/
@[simp]
theorem toArthurLHom_mono {S' : Set (Place 𝔽 F)} (hS : S ⊆ S') (ψ : WeakGlobalArthurHom R ρ η S) :
    (ψ.mono hS).toArthurLHom = ψ.toArthurLHom :=
  (rfl)

/-! ### Conjugation -/

section Conj

variable [IsTopologicalRing R] [DiscreteTopology Q]

/-- The points of `G` conjugate weak global Arthur homomorphisms. -/
instance : SMul (WithConv (H →ₐ[k] k)) (WeakGlobalArthurHom R ρ η S) where
  smul g ψ :=
    { toArthurLHom := g • ψ.toArthurLHom
      isFGContinuous := ψ.isFGContinuous.smul g
      isUnramified := fun P hP j ↦ by simpa using ψ.isUnramified P hP j
      isFrobeniusSemisimple := fun P hP j ↦ by simpa using ψ.isFrobeniusSemisimple P hP j }

/-- Conjugation acts on the underlying Arthur homomorphism. -/
@[simp]
theorem toArthurLHom_smul (g : WithConv (H →ₐ[k] k)) (ψ : WeakGlobalArthurHom R ρ η S) :
    (g • ψ).toArthurLHom = g • ψ.toArthurLHom :=
  (rfl)

/-- The points of `G` act on weak global Arthur homomorphisms by conjugation. -/
instance : MulAction (WithConv (H →ₐ[k] k)) (WeakGlobalArthurHom R ρ η S) :=
  toArthurLHom_injective.mulAction _ toArthurLHom_smul

end Conj

end WeakGlobalArthurHom

/-! ### Conjugacy classes -/

variable (R : Type*) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [Algebra R k]
  [DiscreteTopology Q] (ρ : Q →* Aut H) [Finite ρ.range] (η : TauCeti.WeilGroup 𝔽 F E →ₜ* Q)
  (S : Set (Place 𝔽 F))

/-- **Conjugacy classes of weak global Arthur homomorphisms** under the points of `G`. -/
abbrev WeakGlobalArthurClass : Type _ :=
  MulAction.orbitRel.Quotient (WithConv (H →ₐ[k] k)) (WeakGlobalArthurHom R ρ η S)

namespace WeakGlobalArthurClass

variable {R ρ η S}

/-- The orbit of the nilpotent element `N_ψ` in the Lie algebra of `G` under the adjoint action. -/
def nilpotentOrbit :
    WeakGlobalArthurClass R ρ η S → Set (Derivation k H (Bialgebra.CounitAlgebra k H k)) :=
  MulAction.orbitRelQuotientLift (fun ψ ↦ ψ.nilpotentOrbit) fun g ψ ↦ by
    rw [WeakGlobalArthurHom.toArthurLHom_smul, ArthurLHom.nilpotentOrbit_smul]

/-- The nilpotent orbit of the class of `ψ`. -/
@[simp]
theorem nilpotentOrbit_mk (ψ : WeakGlobalArthurHom R ρ η S) :
    nilpotentOrbit (Quotient.mk _ ψ) = ψ.nilpotentOrbit :=
  MulAction.orbitRelQuotientLift_mk _

variable {P : Place 𝔽 F} (j : E →ₐ[F] AlgebraicClosure P.Completion) (v : kˣ)

/-- **The Satake evaluation** of a class of weak global Arthur homomorphisms at a place `P`: the
class of `ψ(Frob_P, diag(v, v⁻¹))` under conjugation by `G(k)`. In the application `v` is a square
root of the number of elements of the residue field. It is meaningful for `P` outside `S`. -/
def satakeClass : WeakGlobalArthurClass R ρ η S → LGroup.ConjClass ρ k :=
  MulAction.orbitRelQuotientLift (fun ψ ↦ (ψ.toArthurLHom.atPlace j).satakeClass v) fun g ψ ↦ by
    rw [WeakGlobalArthurHom.toArthurLHom_smul, ArthurLHom.smul_atPlace,
      ArthurLHom.satakeClass_smul]

/-- The Satake evaluation of the class of `ψ`. -/
@[simp]
theorem satakeClass_mk (ψ : WeakGlobalArthurHom R ρ η S) :
    satakeClass j v (Quotient.mk _ ψ) = (ψ.toArthurLHom.atPlace j).satakeClass v :=
  MulAction.orbitRelQuotientLift_mk _

variable (hP : P ∉ S) (c : WeakGlobalArthurClass R ρ η S)
include hP

/-- **The Satake evaluation at a place outside `S` is a semisimple class.** -/
theorem isSemisimple_satakeClass : (c.satakeClass j v).IsSemisimple := by
  induction c using Quotient.inductionOn with
  | h ψ =>
    rw [satakeClass_mk]
    exact ((ψ.isUnramified P hP j).isSemisimple_satakeClass_iff v).2
      (ψ.isFrobeniusSemisimple P hP j)

/-- **The Satake evaluation at a place outside `S` lies in the component of Frobenius**, for every
lift `Φ` of the geometric Frobenius. -/
theorem right_satakeClass {Φ : ClassFieldTheory.WeilGroup P.Completion}
    (hΦ : weilDegree P.Completion Φ = .ofAdd (-1)) :
    (c.satakeClass j v).right = η (continuousLocalWeilMap 𝔽 j Φ) := by
  induction c using Quotient.inductionOn with
  | h ψ =>
    rw [satakeClass_mk, (ψ.isUnramified P hP j).right_satakeClass hΦ]
    simp

end WeakGlobalArthurClass

end TauCeti.Langlands
