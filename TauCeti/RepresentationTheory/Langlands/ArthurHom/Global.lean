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

* FG-continuous on `W_F` over a given topological ring `R`
  (`TauCeti.Langlands.LArthurHom.IsFGContinuous`);
* unramified outside a given set `S` of places, which is finite in the application;
* Frobenius-semisimple at the places outside `S`.

In the application `R = ℚ_ℓ`. For a field `R` over which `k` is algebraic, FG-continuity expresses
continuity with a finite coefficient model: if `G` has a model of finite type over `R`, then the
`G(k)`-coordinates of the values of `ψ` on `W_F` are points of this model over one finite extension
of `R` (`TauCeti.Langlands.LArthurHom.IsFGContinuous.exists_finiteDimensional`).

*Weak* means that no boundedness is required; this is a condition at an embedding of `k` in `ℂ`.
At a place in `S` neither of the last two conditions is required. The restriction of `ψ` to the
local Weil group can have its own monodromy there, which has nothing to do with the factor `SL₂`.

## The Satake evaluation

Let `P` be a place outside `S` and let `v` be a square root of the number `q_P` of elements of its
residue field. The *Satake evaluation* of `ψ` at `P` is the class of `ψ(Frob_P, diag(v, v⁻¹))` under
conjugation by `G(k)`, for a lift `Frob_P` of the geometric Frobenius. It is the class
`(ψ.atPlace j).satakeClass v`, where `j : E → (F_P)ᵃˡᵍ` is an embedding over `F`, which determines a
place of `E` above `P`. It is a semisimple class in the component of `Frob_P`, it does not depend on
the lift of Frobenius, and it descends to conjugacy classes of weak global Arthur homomorphisms.
Another embedding `j` replaces it by its conjugate by a value of `ψ` on `W_F`. This element need not
lie in `G(k)`, so the class itself can change, as `Frob_P` does; it does not change if `η` is
trivial. For a split group one can arrange this by taking `Q` trivial.

## Main definitions

* `TauCeti.Langlands.LArthurHom.atPlace`: the localization at a place.
* `TauCeti.Langlands.WeakGlobalArthurHom`: weak global Arthur homomorphisms, with the action of
  `G(k)` by conjugation.
* `TauCeti.Langlands.WeakGlobalArthurClass`: conjugacy classes of weak global Arthur homomorphisms,
  with the orbit `TauCeti.Langlands.WeakGlobalArthurClass.nilpotentOrbit` of `N_ψ`.
* `TauCeti.Langlands.WeakGlobalArthurClass.satakeClass`: the Satake evaluation.
* `TauCeti.Langlands.WeakGlobalArthurClass.mono`: enlarging the set `S`.

## Main results

* `TauCeti.Langlands.LArthurHom.exists_weil_atPlace_eq_conj`: the dependence of the localization on
  the embedding.
* `TauCeti.Langlands.LArthurHom.exists_satakeClass_atPlace_eq`,
  `TauCeti.Langlands.LArthurHom.satakeClass_atPlace_eq_of_forall_eq_one`: the dependence of the
  Satake evaluation on the embedding.
* `TauCeti.Langlands.WeakGlobalArthurClass.isSemisimple_satakeClass`,
  `TauCeti.Langlands.WeakGlobalArthurClass.right_satakeClass`: the Satake evaluation is a semisimple
  class in the component of Frobenius.
* `TauCeti.Langlands.WeakGlobalArthurClass.satakeClass_inv`,
  `TauCeti.Langlands.WeakGlobalArthurClass.satakeClass_eq_of_forall_eq_one`: the Satake evaluation
  is the same for `v` and `v⁻¹`, and for all embeddings if `η` is trivial.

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

namespace LArthurHom

section CommRing

variable {k : Type u} [CommRing k] {H : _root_.CommHopfAlgCat.{u} k} {Q : Type*} [Group Q]
  {ρ : Q →* Aut H} {η : TauCeti.WeilGroup 𝔽 F E →* Q}

/-- **The localization at a place `P`** of an Arthur homomorphism of `W_F`, for an embedding `j` of
`E` in an algebraic closure of the completion at `P`. -/
def atPlace (ψ : LArthurHom ρ η) {P : Place 𝔽 F} [Finite P.ResidueField]
    (j : E →ₐ[F] AlgebraicClosure P.Completion) :
    LArthurHom ρ
      (η.comp (continuousLocalWeilMap 𝔽 j : ClassFieldTheory.WeilGroup P.Completion →* _)) :=
  ψ.comp (continuousLocalWeilMap 𝔽 j : ClassFieldTheory.WeilGroup P.Completion →* _)

variable (ψ : LArthurHom ρ η) {P : Place 𝔽 F} [Finite P.ResidueField]
  (j j' : E →ₐ[F] AlgebraicClosure P.Completion)

/-- The localization is the restriction along the local Weil map. -/
theorem atPlace_def : ψ.atPlace j =
    ψ.comp (continuousLocalWeilMap 𝔽 j : ClassFieldTheory.WeilGroup P.Completion →* _) :=
  (rfl)

variable {ψ} in
/-- The localization of an FG-continuous Arthur homomorphism is FG-continuous. -/
theorem IsFGContinuous.atPlace {R : Type*} [CommRing R] [TopologicalSpace R] [Algebra R k]
    (hψ : ψ.IsFGContinuous R) : (ψ.atPlace j).IsFGContinuous R := by
  rw [atPlace_def]
  exact hψ.comp (continuousLocalWeilMap 𝔽 j).continuous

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
theorem smul_atPlace (g : WithConv (H →ₐ[k] k)) : (g • ψ).atPlace j = g • ψ.atPlace j := by
  rw [atPlace_def, atPlace_def, smul_comp]

/-- The localization of an Arthur homomorphism trivial on `SL₂`. -/
@[simp]
theorem ofWeil_atPlace (φ : TauCeti.WeilGroup 𝔽 F E →* LGroup ρ k) (hφ : ∀ w, (φ w).right = η w) :
    (ofWeil φ hφ).atPlace j =
      ofWeil (φ.comp (continuousLocalWeilMap 𝔽 j : ClassFieldTheory.WeilGroup P.Completion →* _))
        fun w ↦ hφ (continuousLocalWeilMap 𝔽 j w) := by
  rw [atPlace_def, ofWeil_comp]

/-- The localization of the Arthur homomorphism given by `s : SL₂ → G`. -/
@[simp]
theorem ofSl2_atPlace (s : H ⟶ SpecialLinear.coordinateHopfAlgebra k 2)
    (hs : ∀ (w : TauCeti.WeilGroup 𝔽 F E) (x : SL(2, k)),
      Commute (inr (η w)) (LGroup.algebraicHom ρ s x)) :
    (ofSl2 s hs).atPlace j =
      ofSl2
        (η := η.comp (continuousLocalWeilMap 𝔽 j : ClassFieldTheory.WeilGroup P.Completion →* _))
        s fun w ↦ hs (continuousLocalWeilMap 𝔽 j w) := by
  rw [atPlace_def, ofSl2_comp]

/-- Localization does not change the nilpotent element. -/
@[simp]
theorem nilpotent_atPlace : (ψ.atPlace j).nilpotent = ψ.nilpotent := by
  rw [atPlace_def, nilpotent_comp]

/-- Localization does not change the nilpotent orbit. -/
@[simp]
theorem nilpotentOrbit_atPlace : (ψ.atPlace j).nilpotentOrbit = ψ.nilpotentOrbit := by
  rw [atPlace_def, nilpotentOrbit_comp]

/-- **The localization for another embedding.** The localizations at `P` for the embeddings `j` and
`j'` differ by conjugation by a value of `ψ` on `W_F` and by an element of the absolute Galois group
of the completion. -/
theorem exists_weil_atPlace_eq_conj :
    ∃ (u : TauCeti.WeilGroup 𝔽 F E) (g : Field.absoluteGaloisGroup P.Completion), ∀ w,
      (ψ.atPlace j').weil w =
        ψ.weil u * (ψ.atPlace j).weil (weilConj P.Completion g w) * (ψ.weil u)⁻¹ := by
  obtain ⟨u, g, hu⟩ := exists_continuousLocalWeilMap_eq_conj (k := 𝔽) j j'
  exact ⟨u, g, fun w ↦ by simp only [weil_atPlace_apply, hu, map_mul, map_inv]⟩

/-- Whether the localization at `P` is unramified does not depend on the embedding. -/
theorem isUnramified_atPlace_iff :
    (ψ.atPlace j).IsUnramified ↔ (ψ.atPlace j').IsUnramified := by
  obtain ⟨u, g, hu⟩ := ψ.exists_weil_atPlace_eq_conj j j'
  simp only [isUnramified_iff, hu, weilConj_inertiaToWeil, conj_eq_one_iff]
  exact (MulAut.conjNormal g).toEquiv.forall_congr_right.symm

variable {ψ j} in
/-- **The Satake evaluation for another embedding.** The Satake evaluations at `P` for the
embeddings `j` and `j'` have representatives which are conjugate by a value of `ψ` on `W_F`. The
conjugating element does not depend on `v`. -/
theorem exists_satakeClass_atPlace_eq (h : (ψ.atPlace j).IsUnramified) :
    ∃ u : TauCeti.WeilGroup 𝔽 F E, ∀ v : kˣ, ∃ x : LGroup ρ k,
      (ψ.atPlace j).satakeClass v = InlConjClasses.mk x ∧
        (ψ.atPlace j').satakeClass v = InlConjClasses.mk (ψ.weil u * x * (ψ.weil u)⁻¹) := by
  obtain ⟨u, g, hu⟩ := ψ.exists_weil_atPlace_eq_conj j j'
  obtain ⟨Φ, hΦ⟩ := surjective_weilDegree P.Completion (.ofAdd (-1))
  refine ⟨u, fun v ↦ ⟨_, h.satakeClass_eq_mk ((weilDegree_weilConj g Φ).trans hΦ) v, ?_⟩⟩
  rw [((ψ.isUnramified_atPlace_iff j j').1 h).satakeClass_eq_mk hΦ]
  simp only [toMonoidHom_apply, hu, sl2_atPlace, mul_assoc,
    (ψ.commute_weil_algebraicHom u _).inv_left.eq]

variable {ψ j} in
/-- If `η` is trivial, as one can arrange for a split group by taking `Q` trivial, then the Satake
evaluation at `P` does not depend on the embedding. -/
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
  (ψ : LArthurHom ρ η) {P : Place 𝔽 F} [Finite P.ResidueField]
  (j j' : E →ₐ[F] AlgebraicClosure P.Completion)

/-- Whether the localization at `P` is Frobenius-semisimple does not depend on the embedding. -/
theorem isFrobeniusSemisimple_atPlace_iff :
    (ψ.atPlace j).IsFrobeniusSemisimple ↔ (ψ.atPlace j').IsFrobeniusSemisimple := by
  obtain ⟨u, g, hu⟩ := ψ.exists_weil_atPlace_eq_conj j j'
  simp only [isFrobeniusSemisimple_iff, hu, LGroup.isSemisimple_conj_iff]
  exact ((weilConj P.Completion g).toEquiv.forall_congr fun Φ ↦ by simp).symm

end Field

end LArthurHom

/-! ### Weak global Arthur homomorphisms -/

variable {k : Type u} [Field k] {H : _root_.CommHopfAlgCat.{u} k} {Q : Type*} [Group Q]
  [TopologicalSpace Q] [∀ P : Place 𝔽 F, Finite P.ResidueField]

/-- A **weak global Arthur homomorphism** over `η : W_F → Q`, for a function field `F`: a
homomorphism `W_F × SL₂(k) → G(k) ⋊ Q` over `η`, algebraic on `SL₂`, which on `W_F` is FG-continuous
over `R`, unramified outside `S` and Frobenius-semisimple outside `S`. No boundedness is required.
-/
structure WeakGlobalArthurHom (R : Type*) [CommRing R] [TopologicalSpace R] [Algebra R k]
    (ρ : Q →* Aut H) [Finite ρ.range] (η : TauCeti.WeilGroup 𝔽 F E →ₜ* Q) (S : Set (Place 𝔽 F))
    extends LArthurHom ρ (η : TauCeti.WeilGroup 𝔽 F E →* Q) where
  /-- The restriction to the Weil group is FG-continuous over `R`. For a field `R` over which `k` is
  algebraic, this expresses continuity with a finite coefficient model. -/
  isFGContinuous : toLArthurHom.IsFGContinuous R
  /-- The restriction to the Weil group is unramified outside `S`. -/
  isUnramified : ∀ P ∉ S, ∀ j : E →ₐ[F] AlgebraicClosure P.Completion,
    (toLArthurHom.atPlace j).IsUnramified
  /-- The values at Frobenius elements outside `S` are semisimple. -/
  isFrobeniusSemisimple : ∀ P ∉ S, ∀ j : E →ₐ[F] AlgebraicClosure P.Completion,
    (toLArthurHom.atPlace j).IsFrobeniusSemisimple

namespace WeakGlobalArthurHom

variable {R : Type*} [CommRing R] [TopologicalSpace R] [Algebra R k]
  {ρ : Q →* Aut H} [Finite ρ.range] {η : TauCeti.WeilGroup 𝔽 F E →ₜ* Q} {S : Set (Place 𝔽 F)}

/-- A weak global Arthur homomorphism is determined by the underlying Arthur homomorphism. -/
theorem toLArthurHom_injective :
    Function.Injective (toLArthurHom : WeakGlobalArthurHom R ρ η S → _) := by
  rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h
  congr

/-- A weak global Arthur homomorphism is determined by its restrictions to `W_F` and `SL₂`. -/
@[ext]
theorem ext {ψ ψ' : WeakGlobalArthurHom R ρ η S} (hw : ψ.weil = ψ'.weil) (hs : ψ.sl2 = ψ'.sl2) :
    ψ = ψ' :=
  toLArthurHom_injective (LArthurHom.ext hw hs)

/-- Enlarging the set of places at which ramification is allowed. -/
def mono {S' : Set (Place 𝔽 F)} (hS : S ⊆ S') (ψ : WeakGlobalArthurHom R ρ η S) :
    WeakGlobalArthurHom R ρ η S' where
  toLArthurHom := ψ.toLArthurHom
  isFGContinuous := ψ.isFGContinuous
  isUnramified P hP := ψ.isUnramified P (mt (@hS P) hP)
  isFrobeniusSemisimple P hP := ψ.isFrobeniusSemisimple P (mt (@hS P) hP)

/-- Enlarging `S` does not change the underlying Arthur homomorphism. -/
@[simp]
theorem toLArthurHom_mono {S' : Set (Place 𝔽 F)} (hS : S ⊆ S') (ψ : WeakGlobalArthurHom R ρ η S) :
    (ψ.mono hS).toLArthurHom = ψ.toLArthurHom :=
  (rfl)

/-! ### Conjugation -/

section Conj

variable [IsTopologicalRing R] [DiscreteTopology Q]

/-- The points of `G` conjugate weak global Arthur homomorphisms. -/
instance : SMul (WithConv (H →ₐ[k] k)) (WeakGlobalArthurHom R ρ η S) where
  smul g ψ :=
    { toLArthurHom := g • ψ.toLArthurHom
      isFGContinuous := ψ.isFGContinuous.smul g
      isUnramified := fun P hP j ↦ by simpa using ψ.isUnramified P hP j
      isFrobeniusSemisimple := fun P hP j ↦ by simpa using ψ.isFrobeniusSemisimple P hP j }

/-- Conjugation acts on the underlying Arthur homomorphism. -/
@[simp]
theorem toLArthurHom_smul (g : WithConv (H →ₐ[k] k)) (ψ : WeakGlobalArthurHom R ρ η S) :
    (g • ψ).toLArthurHom = g • ψ.toLArthurHom :=
  (rfl)

/-- The points of `G` act on weak global Arthur homomorphisms by conjugation. -/
instance : MulAction (WithConv (H →ₐ[k] k)) (WeakGlobalArthurHom R ρ η S) :=
  toLArthurHom_injective.mulAction _ toLArthurHom_smul

/-- Enlarging `S` commutes with conjugation. -/
@[simp]
theorem smul_mono {S' : Set (Place 𝔽 F)} (hS : S ⊆ S') (g : WithConv (H →ₐ[k] k))
    (ψ : WeakGlobalArthurHom R ρ η S) : (g • ψ).mono hS = g • ψ.mono hS :=
  toLArthurHom_injective (by simp)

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
    rw [WeakGlobalArthurHom.toLArthurHom_smul, LArthurHom.nilpotentOrbit_smul]

/-- The nilpotent orbit of the class of `ψ`. -/
@[simp]
theorem nilpotentOrbit_mk (ψ : WeakGlobalArthurHom R ρ η S) :
    nilpotentOrbit (Quotient.mk _ ψ) = ψ.nilpotentOrbit :=
  MulAction.orbitRelQuotientLift_mk _

/-- Enlarging the set of places at which ramification is allowed, on conjugacy classes. -/
def mono {S' : Set (Place 𝔽 F)} (hS : S ⊆ S') :
    WeakGlobalArthurClass R ρ η S → WeakGlobalArthurClass R ρ η S' :=
  MulAction.orbitRelQuotientLift (fun ψ ↦ Quotient.mk _ (ψ.mono hS)) fun g ψ ↦ by
    rw [WeakGlobalArthurHom.smul_mono]
    exact Quotient.sound (MulAction.orbitRel_apply.2 (MulAction.mem_orbit _ g))

/-- Enlarging `S` on the class of `ψ`. -/
@[simp]
theorem mono_mk {S' : Set (Place 𝔽 F)} (hS : S ⊆ S') (ψ : WeakGlobalArthurHom R ρ η S) :
    mono hS (Quotient.mk _ ψ) = Quotient.mk _ (ψ.mono hS) :=
  MulAction.orbitRelQuotientLift_mk _

/-- Enlarging `S` does not change the nilpotent orbit. -/
@[simp]
theorem nilpotentOrbit_mono {S' : Set (Place 𝔽 F)} (hS : S ⊆ S')
    (c : WeakGlobalArthurClass R ρ η S) : (c.mono hS).nilpotentOrbit = c.nilpotentOrbit := by
  induction c using Quotient.inductionOn with
  | h ψ => simp

variable {P : Place 𝔽 F} (j : E →ₐ[F] AlgebraicClosure P.Completion) (v : kˣ)

/-- **The Satake evaluation** of a class of weak global Arthur homomorphisms at a place `P`, for an
embedding `j` of `E` in an algebraic closure of the completion at `P`: the class of
`ψ(Frob_P, diag(v, v⁻¹))` under conjugation by `G(k)`. In the application `v` is a square root of
the number of elements of the residue field. The evaluation is meaningful for `P` outside `S`. Then
another embedding conjugates a representative by a value of `ψ` on `W_F`
(`TauCeti.Langlands.LArthurHom.exists_satakeClass_atPlace_eq`), and if `η` is trivial the class does
not depend on `j` (`TauCeti.Langlands.WeakGlobalArthurClass.satakeClass_eq_of_forall_eq_one`). -/
def satakeClass : WeakGlobalArthurClass R ρ η S → LGroup.ConjClass ρ k :=
  MulAction.orbitRelQuotientLift (fun ψ ↦ (ψ.toLArthurHom.atPlace j).satakeClass v) fun g ψ ↦ by
    rw [WeakGlobalArthurHom.toLArthurHom_smul, LArthurHom.smul_atPlace,
      LArthurHom.satakeClass_smul]

/-- The Satake evaluation of the class of `ψ` is that of the localization of `ψ`. -/
@[simp]
theorem satakeClass_mk (ψ : WeakGlobalArthurHom R ρ η S) :
    satakeClass j v (Quotient.mk _ ψ) = (ψ.toLArthurHom.atPlace j).satakeClass v :=
  MulAction.orbitRelQuotientLift_mk _

variable (c : WeakGlobalArthurClass R ρ η S)

/-- Enlarging `S` does not change the Satake evaluation. -/
@[simp]
theorem satakeClass_mono {S' : Set (Place 𝔽 F)} (hS : S ⊆ S') :
    (c.mono hS).satakeClass j v = c.satakeClass j v := by
  induction c using Quotient.inductionOn with
  | h ψ => simp

/-- The Satake evaluations for `v` and `v⁻¹` are equal. -/
@[simp]
theorem satakeClass_inv : c.satakeClass j v⁻¹ = c.satakeClass j v := by
  induction c using Quotient.inductionOn with
  | h ψ => simp

variable (hP : P ∉ S)
include hP

/-- If `η` is trivial, as one can arrange for a split group by taking `Q` trivial, then the Satake
evaluation at a place outside `S` does not depend on the embedding. -/
theorem satakeClass_eq_of_forall_eq_one (j' : E →ₐ[F] AlgebraicClosure P.Completion)
    (hη : ∀ w, η w = 1) : c.satakeClass j' v = c.satakeClass j v := by
  induction c using Quotient.inductionOn with
  | h ψ =>
    rw [satakeClass_mk, satakeClass_mk]
    exact LArthurHom.satakeClass_atPlace_eq_of_forall_eq_one j' (ψ.isUnramified P hP j) hη v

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
