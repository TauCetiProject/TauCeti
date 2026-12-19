/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Basic
public import TauCeti.Topology.Sheaves.Flasque.ConstantSheaf
import TauCeti.CategoryTheory.Sites.ConstantSheaf
import TauCeti.Topology.Sheaves.SheafCondition.Sites

/-!
# Constant sections over the intersections of Čech tuples

Let `U : ι → Opens X` be an indexed family of opens of a topological space `X`. In degree `n`, the
Čech complex of a presheaf `P` for `U` (`CategoryTheory.cechComplexFunctor`) has one factor
`P(U (i 0) × ⋯ × U (i n))` for every ordered tuple `i : Fin (n + 1) → ι`, repetitions included,
where the categorical product of opens is their intersection. For the constant sheaf `A_X` with
value `A`, the sections of locally constant `A`-valued functions, each factor receives the
*constant section* map

`A ⟶ A_X(U (i 0) × ⋯ × U (i n))`

(`TauCeti.Topology.cechTupleConstantSection`): the unit of the adjunction between the constant
sheaf functor and global sections (`CategoryTheory.constantSheafAdj`), followed by restriction
from `X` to the tuple intersection. It is the canonical map from `A` to the sheafification of the
constant presheaf (`TauCeti.Topology.cechTupleConstantSection_eq`), so it commutes with every
restriction map between tuple intersections, such as the face maps of the Čech complex and the
maps induced by refinements (`TauCeti.Topology.cechTupleConstantSection_comp_map`, elementwise
`TauCeti.Topology.cechTupleConstantSection_map_apply`).

When the tuple intersection is preconnected, a locally constant function on it is constant, so the
constant section map is a bijection exactly when the intersection is nonempty, for `A` with two
distinct elements (`TauCeti.Topology.cechTupleConstantSection_bijective_iff`). Over the empty
intersection the sections form a single point: the zero module for sheaves of modules.

**Coordinates.** For a module `A` over a ring `R`, such as `ℤ` or `ℝ` over itself, these maps
assemble into the *coordinate* description of the Čech complex of the constant sheaf of modules
`A_X`. A function `c` from ordered `(n + 1)`-tuples of indices to `A` gives the Čech cochain whose
factor at a tuple `a` is the constant section `c a`
(`TauCeti.Topology.cechConstantCochain`). Since constant sections commute with restriction, the
native alternating-coface differential becomes the familiar formula

`(δ c) k = ∑ m, (-1) ^ m • c (k ∘ m.succAbove)`, for instance `(δ c) (i, j) = c j - c i`,

at every tuple `k`, repeated indices and empty intersections included
(`TauCeti.Topology.cechComplexFunctor_obj_d_cechConstantCochain`). A coordinate function gives
the zero cochain exactly when it vanishes on the tuples with nonempty intersection
(`TauCeti.Topology.cechConstantCochain_eq_zero_iff`), since the constant section over an empty
intersection lands in the zero module; so two coordinate functions give the same cochain exactly
when they agree there (`TauCeti.Topology.cechConstantCochain_eq_iff`). When every tuple
intersection is preconnected, as for a good cover
(`TauCeti.SmoothGoodCover.isPreconnected_pi_openSet`), every cochain has coordinates
(`TauCeti.Topology.cechConstantCochain_surjective`). So the Čech cochains of degree `n` are exactly
the `A`-valued functions on ordered tuples vanishing on the tuples with empty intersection
(`TauCeti.Topology.cechCoordinateCochains`, `TauCeti.Topology.cechConstantCochainEquiv`), and in
these coordinates the differential is the formula above at the tuples with nonempty intersection
(`TauCeti.Topology.cechConstantCochainEquiv_symm_d_apply`). On a disconnected intersection the
sections are locally constant functions with several values, and these coordinates would not
suffice.

## Main declarations

* `TauCeti.Topology.cechTupleConstantSection`: the constant section map over the intersection of
  a tuple.
* `TauCeti.Topology.cechTupleConstantSection_eq`: it is the sheafification map of the constant
  presheaf.
* `TauCeti.Topology.cechTupleConstantSection_comp_map`: it commutes with restriction; its
  elementwise form is `TauCeti.Topology.cechTupleConstantSection_map_apply`.
* `TauCeti.Topology.cechTupleConstantSection_bijective_iff`: over a preconnected tuple
  intersection it is bijective exactly when the intersection is nonempty.
* `TauCeti.Topology.cechConstantCochain`: the Čech cochain of a constant sheaf of modules with
  prescribed coordinates.
* `TauCeti.Topology.cechComplexFunctor_obj_d_cechConstantCochain`: the Čech differential in these
  coordinates is the alternating sum over the faces of a tuple.
* `TauCeti.Topology.cechComplexMap_f_cechConstantCochain`: a refinement of families acts on these
  coordinates by reindexing tuples.
* `TauCeti.Topology.cechConstantCochain_eq_zero_iff`, `TauCeti.Topology.cechConstantCochain_eq_iff`,
  `TauCeti.Topology.cechConstantCochain_surjective`: the kernel, equality of coordinate cochains,
  and surjectivity for preconnected tuple intersections.
* `TauCeti.Topology.cechConstantCochainEquiv`: for preconnected tuple intersections, the Čech
  cochains are the coordinate functions vanishing on the tuples with empty intersection
  (`TauCeti.Topology.cechCoordinateCochains`).
* `TauCeti.Topology.cechConstantCochainEquiv_symm_d_apply`: the differential in these coordinates.

## References

* R. Bott, L. W. Tu, *Differential Forms in Algebraic Topology*, Springer GTM 82 (1982), §8 and
  §10 (the Čech complex of a good cover with constant coefficients).
* The Stacks Project, tag 01ED (the Čech complex of a presheaf on an ordered-tuple index).
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace

universe u

namespace TauCeti

namespace Topology

section ConstantSection

variable {X : TopCat.{u}} {D : Type*} [Category* D]
  [HasWeakSheafify (Opens.grothendieckTopology X) D]

/-- The constant section map `A ⟶ A_X(U (i 0) × ⋯ × U (i n))` of the constant sheaf `A_X` over the
intersection of the members of a tuple `i` of indices of a family of opens `U`: the unit of the
adjunction between the constant sheaf functor and global sections, followed by restriction from
`X` to the tuple intersection. -/
def cechTupleConstantSection {ι : Type*} (U : ι → Opens X) (A : D) {n : ℕ}
    (i : Fin (n + 1) → ι) :
    A ⟶ ((constantSheaf (Opens.grothendieckTopology X) D).obj A).obj.obj
      (op (∏ᶜ fun j ↦ U (i j))) :=
  (constantSheafAdj (Opens.grothendieckTopology X) D isTerminalTop).unit.app A ≫
    ((constantSheaf (Opens.grothendieckTopology X) D).obj A).obj.map
      (isTerminalTop.from (∏ᶜ fun j ↦ U (i j))).op

/-- The constant section map over a tuple intersection is the sheafification map of the constant
presheaf at that open. -/
theorem cechTupleConstantSection_eq {ι : Type*} (U : ι → Opens X) (A : D) {n : ℕ}
    (i : Fin (n + 1) → ι) :
    cechTupleConstantSection U A i =
      (toSheafify (Opens.grothendieckTopology X) ((Functor.const _).obj A)).app
        (op (∏ᶜ fun j ↦ U (i j))) := by
  rw [cechTupleConstantSection, constantSheafAdj_unit_app, toSheafify_app_const_comp_map]

/-- The constant section maps commute with restriction from one tuple intersection to a smaller
one, for tuples of indices of two possibly different families of opens. This covers the face maps
of a Čech complex and the maps induced by refinements of covers. -/
@[reassoc (attr := simp)]
theorem cechTupleConstantSection_comp_map {ι κ : Type*} (U : ι → Opens X) (V : κ → Opens X)
    (A : D) {m n : ℕ} (i : Fin (m + 1) → ι) (k : Fin (n + 1) → κ)
    (f : op (∏ᶜ fun j ↦ U (i j)) ⟶ op (∏ᶜ fun j ↦ V (k j))) :
    cechTupleConstantSection U A i ≫
        ((constantSheaf (Opens.grothendieckTopology X) D).obj A).obj.map f =
      cechTupleConstantSection V A k := by
  rw [cechTupleConstantSection_eq, cechTupleConstantSection_eq, toSheafify_app_const_comp_map]

variable {FD : D → D → Type*} {CD : D → Type*} [∀ X Y, FunLike (FD X Y) (CD X) (CD Y)]
  [ConcreteCategory D FD]

/-- The elementwise form of `cechTupleConstantSection_comp_map`: restricting the constant section
of `a : A` over one tuple intersection to a smaller one gives the constant section of `a` there. -/
@[simp]
theorem cechTupleConstantSection_map_apply {ι κ : Type*} (U : ι → Opens X) (V : κ → Opens X)
    (A : D) {m n : ℕ} (i : Fin (m + 1) → ι) (k : Fin (n + 1) → κ)
    (f : op (∏ᶜ fun j ↦ U (i j)) ⟶ op (∏ᶜ fun j ↦ V (k j))) (a : ToType A) :
    ((constantSheaf (Opens.grothendieckTopology X) D).obj A).obj.map f
        (cechTupleConstantSection U A i a) =
      cechTupleConstantSection V A k a := by
  rw [← ConcreteCategory.comp_apply, cechTupleConstantSection_comp_map]

variable [(Opens.grothendieckTopology X).WEqualsLocallyBijective D]
  [(Opens.grothendieckTopology X).HasSheafCompose (forget D)]

/-- Over a preconnected tuple intersection, and for `A` with two distinct elements, the constant
section map is bijective exactly when the intersection is nonempty. -/
theorem cechTupleConstantSection_bijective_iff {ι : Type*} (U : ι → Opens X) (A : D)
    [Nontrivial (ToType A)] {n : ℕ} (i : Fin (n + 1) → ι)
    (hU : IsPreconnected ((∏ᶜ fun j ↦ U (i j) : Opens X) : Set X)) :
    Function.Bijective (cechTupleConstantSection U A i) ↔
      ((∏ᶜ fun j ↦ U (i j) : Opens X) : Set X).Nonempty := by
  rw [cechTupleConstantSection_eq]
  exact bijective_toSheafify_app_const_iff A hU

end ConstantSection

/-! ### Coordinates of the Čech cochains of a constant sheaf of modules -/

section Coordinates

open TauCeti.CategoryTheory

variable {X : TopCat.{u}} {R : Type u} [Ring R] {ι : Type u} (U : ι → Opens X)
  (A : ModuleCat.{u} R)

/-- The Čech cochain of the constant sheaf `A_X` of modules for a family of opens `U` with
prescribed coordinates: its factor at a tuple `a` is the constant section `c a` over the
intersection of the members indexed by `a`. -/
def cechConstantCochain (n : ℕ) :
    ((Fin (n + 1) → ι) → A) →ₗ[R] ((cechComplexFunctor U).obj
      ((constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)).obj A).obj).X n :=
  ((Pi.lift fun a : Fin (n + 1) → ι ↦
    (ModuleCat.ofHom (LinearMap.proj a) : ModuleCat.of R ((Fin (n + 1) → ι) → A) ⟶ A) ≫
      cechTupleConstantSection U A a) ≫
    (cechXIso U
      ((constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)).obj A).obj n).inv).hom

/-- The factor at a tuple `a` of the Čech cochain with coordinates `c` is the constant section
`c a`, as a morphism of modules. -/
@[reassoc]
theorem ofHom_cechConstantCochain_comp_cechXIso_hom_π {n : ℕ} (a : Fin (n + 1) → ι) :
    ModuleCat.ofHom (cechConstantCochain U A n) ≫
        (cechXIso U
          ((constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)).obj A).obj
            n).hom ≫ Pi.π _ a =
      ModuleCat.ofHom (LinearMap.proj a) ≫ cechTupleConstantSection U A a := by
  rw [cechConstantCochain, ModuleCat.ofHom_hom, Category.assoc, Iso.inv_hom_id_assoc,
    Pi.lift_comp_π]

/-- The factor at a tuple `a` of the Čech cochain with coordinates `c` is the constant section
`c a`. -/
@[simp]
theorem cechXIso_hom_π_cechConstantCochain {n : ℕ} (c : (Fin (n + 1) → ι) → A)
    (a : Fin (n + 1) → ι) :
    ModuleCat.Hom.hom (Pi.π (C := ModuleCat.{u} R) _ a) ((cechXIso U
      ((constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)).obj A).obj
        n).hom.hom (cechConstantCochain U A n c)) =
      (cechTupleConstantSection U A a).hom (c a) :=
  congr($(ofHom_cechConstantCochain_comp_cechXIso_hom_π U A a).hom c)

/-- The Čech differential of the constant sheaf in coordinates is the alternating sum
`(δ c) k = ∑ m, (-1) ^ m • c (k ∘ m.succAbove)`, at every tuple `k`, repeated indices and empty
intersections included. -/
@[simp]
theorem cechComplexFunctor_obj_d_cechConstantCochain {n : ℕ} (c : (Fin (n + 1) → ι) → A) :
    (((cechComplexFunctor U).obj
        ((constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)).obj A).obj).d n
          (n + 1)).hom (cechConstantCochain U A n c) =
      cechConstantCochain U A (n + 1)
        fun k ↦ ∑ m : Fin (n + 2), (-1 : ℤ) ^ (m : ℕ) • c (k ∘ m.succAbove) := by
  let δ : ((Fin (n + 1) → ι) → A) →ₗ[R] (Fin (n + 2) → ι) → A :=
    LinearMap.pi fun k ↦ ∑ m : Fin (n + 2), (-1 : ℤ) ^ (m : ℕ) • LinearMap.proj (k ∘ m.succAbove)
  have h : ModuleCat.ofHom (cechConstantCochain U A n) ≫
      ((cechComplexFunctor U).obj
        ((constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)).obj A).obj).d n (n + 1) =
      ModuleCat.ofHom δ ≫ ModuleCat.ofHom (cechConstantCochain U A (n + 1)) := by
    rw [← cancel_mono (cechXIso U
      ((constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)).obj A).obj (n + 1)).hom]
    refine Pi.hom_ext _ _ fun k ↦ ?_
    simp only [Category.assoc, cechComplexFunctor_obj_d_comp_cechXIso_hom_π,
      ofHom_cechConstantCochain_comp_cechXIso_hom_π, Preadditive.comp_sum, Preadditive.comp_zsmul,
      ofHom_cechConstantCochain_comp_cechXIso_hom_π_assoc, cechTupleConstantSection_comp_map]
    ext c
    simp [δ]
  have hc := congr($(h).hom c)
  simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply] at hc
  refine hc.trans (congrArg _ (funext fun k ↦ ?_))
  simp [δ]

/-- Refinements act on coordinates by reindexing: the map of Čech complexes of the constant sheaf
induced by a morphism `φ` from a family `V` to the family `U` sends the cochain with coordinates
`c` to the cochain with coordinates `a ↦ c (φ.f ∘ a)`. -/
@[simp]
theorem cechComplexMap_f_cechConstantCochain {κ : Type u} {V : κ → Opens X}
    (φ : FormalCoproduct.mk _ V ⟶ FormalCoproduct.mk _ U) {n : ℕ} (c : (Fin (n + 1) → ι) → A) :
    ((cechComplexMap ((constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)).obj A).obj
        φ).f n).hom (cechConstantCochain U A n c) =
      cechConstantCochain V A n fun a ↦ c (φ.f ∘ a) := by
  refine cechComplexFunctor_obj_X_ext V _ fun a ↦ ?_
  have h := congr($(cechComplexMap_f_comp_cechXIso_hom_π
    ((constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)).obj A).obj φ n a).hom
      (cechConstantCochain U A n c))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
  rw [h, cechXIso_hom_π_cechConstantCochain, cechXIso_hom_π_cechConstantCochain]
  exact congr($(cechTupleConstantSection_comp_map U V A (φ.f ∘ a) a _).hom (c (φ.f ∘ a)))

/-- Over a tuple with empty intersection, any two sections of the constant sheaf agree: they lie in
the zero module. -/
private lemma eq_of_eq_empty {n : ℕ} {a : Fin (n + 1) → ι}
    (ha : ((∏ᶜ fun j ↦ U (a j) : Opens X) : Set X) = ∅)
    (s t : ((constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)).obj A).obj.obj
      (op (∏ᶜ fun j ↦ U (a j)))) :
    s = t :=
  have := TopCat.Sheaf.subsingleton_obj_of_eq_empty
    ((constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)).obj A) ha
  Subsingleton.elim s t

/-- A coordinate cochain gives the zero Čech cochain exactly when it vanishes at every tuple with
nonempty intersection. -/
theorem cechConstantCochain_eq_zero_iff {n : ℕ} {c : (Fin (n + 1) → ι) → A} :
    cechConstantCochain U A n c = 0 ↔
      ∀ a : Fin (n + 1) → ι, ((∏ᶜ fun j ↦ U (a j) : Opens X) : Set X).Nonempty → c a = 0 := by
  refine ⟨fun h a ha ↦ injective_toSheafify_app_const A ha ?_, fun h ↦ ?_⟩
  · have := cechXIso_hom_π_cechConstantCochain U A c a
    rw [h, map_zero, map_zero, cechTupleConstantSection_eq] at this
    rw [← this, map_zero]
  · refine cechComplexFunctor_obj_X_ext U _ fun a ↦ ?_
    rw [cechXIso_hom_π_cechConstantCochain, map_zero, map_zero]
    rcases ((∏ᶜ fun j ↦ U (a j) : Opens X) : Set X).eq_empty_or_nonempty with ha | ha
    · exact eq_of_eq_empty U A ha _ _
    · rw [h a ha, map_zero]

/-- Two coordinate functions give the same Čech cochain exactly when they agree at every tuple with
nonempty intersection. -/
theorem cechConstantCochain_eq_iff {n : ℕ} {c d : (Fin (n + 1) → ι) → A} :
    cechConstantCochain U A n c = cechConstantCochain U A n d ↔
      ∀ a : Fin (n + 1) → ι, ((∏ᶜ fun j ↦ U (a j) : Opens X) : Set X).Nonempty → c a = d a := by
  rw [← sub_eq_zero, ← map_sub, cechConstantCochain_eq_zero_iff]
  simp only [Pi.sub_apply, sub_eq_zero]

/-- When every tuple intersection of the family is preconnected, as for a good cover, every Čech
cochain of the constant sheaf in degree `n` comes from coordinates. -/
theorem cechConstantCochain_surjective {n : ℕ}
    (hU : ∀ a : Fin (n + 1) → ι, IsPreconnected ((∏ᶜ fun j ↦ U (a j) : Opens X) : Set X)) :
    Function.Surjective (cechConstantCochain U A n) := by
  intro x
  have key : ∀ a : Fin (n + 1) → ι, ∃ r : A,
      (cechTupleConstantSection U A a).hom r =
        ModuleCat.Hom.hom (Pi.π (C := ModuleCat.{u} R) _ a) ((cechXIso U
          ((constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)).obj A).obj
            n).hom.hom x) := by
    intro a
    rcases ((∏ᶜ fun j ↦ U (a j) : Opens X) : Set X).eq_empty_or_nonempty with ha | ha
    · exact ⟨0, eq_of_eq_empty U A ha _ _⟩
    · rw [cechTupleConstantSection_eq]
      exact (bijective_toSheafify_app_const A ha (hU a)).2 _
  choose c hc using key
  exact ⟨c, cechComplexFunctor_obj_X_ext U _ fun a ↦
    (cechXIso_hom_π_cechConstantCochain U A c a).trans (hc a)⟩

/-- The `A`-valued functions on ordered `(n + 1)`-tuples of indices that vanish on every tuple whose
intersection is empty: the coordinate form of the degree `n` Čech cochains of the constant sheaf
`A_X` for a family whose tuple intersections are preconnected. -/
def cechCoordinateCochains (n : ℕ) : Submodule R ((Fin (n + 1) → ι) → A) where
  carrier := {c | ∀ a, ((∏ᶜ fun j ↦ U (a j) : Opens X) : Set X) = ∅ → c a = 0}
  add_mem' hc hd a ha := by rw [Pi.add_apply, hc a ha, hd a ha, add_zero]
  zero_mem' _ _ := rfl
  smul_mem' r c hc a ha := by rw [Pi.smul_apply, hc a ha, smul_zero]

/-- A coordinate function lies in `cechCoordinateCochains` when it vanishes on the tuples with
empty intersection. -/
@[simp]
theorem mem_cechCoordinateCochains {n : ℕ} {c : (Fin (n + 1) → ι) → A} :
    c ∈ cechCoordinateCochains U A n ↔
      ∀ a : Fin (n + 1) → ι, ((∏ᶜ fun j ↦ U (a j) : Opens X) : Set X) = ∅ → c a = 0 :=
  Iff.rfl

/-- For a family whose tuple intersections are preconnected, such as a good cover, the degree `n`
Čech cochains of the constant sheaf `A_X` are the `A`-valued functions on ordered tuples vanishing
on the tuples with empty intersection: the factor at a tuple `a` is the constant section `c a`. -/
def cechConstantCochainEquiv {n : ℕ}
    (hU : ∀ a : Fin (n + 1) → ι, IsPreconnected ((∏ᶜ fun j ↦ U (a j) : Opens X) : Set X)) :
    cechCoordinateCochains U A n ≃ₗ[R]
      ((cechComplexFunctor U).obj
        ((constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)).obj A).obj).X n :=
  LinearEquiv.ofBijective ((cechConstantCochain U A n).domRestrict _)
    ⟨fun c d hcd ↦ Subtype.ext <| funext fun a ↦ by
      rcases ((∏ᶜ fun j ↦ U (a j) : Opens X) : Set X).eq_empty_or_nonempty with ha | ha
      · rw [c.property a ha, d.property a ha]
      · exact (cechConstantCochain_eq_iff U A).1 hcd a ha,
    fun x ↦ by
      classical
      obtain ⟨c, rfl⟩ := cechConstantCochain_surjective U A hU x
      refine ⟨⟨fun a ↦ if ((∏ᶜ fun j ↦ U (a j) : Opens X) : Set X).Nonempty then c a else 0,
        fun a ha ↦ by simp [ha]⟩, ?_⟩
      exact (cechConstantCochain_eq_iff U A).2 fun a ha ↦ by simp [ha]⟩

/-- `cechConstantCochainEquiv` sends coordinates to the Čech cochain with these coordinates. -/
@[simp]
theorem cechConstantCochainEquiv_apply {n : ℕ}
    (hU : ∀ a : Fin (n + 1) → ι, IsPreconnected ((∏ᶜ fun j ↦ U (a j) : Opens X) : Set X))
    (c : cechCoordinateCochains U A n) :
    cechConstantCochainEquiv U A hU c = cechConstantCochain U A n c :=
  (rfl)

/-- The coordinate of a Čech cochain of the constant sheaf at a tuple `a` is the value whose
constant section is the factor of the cochain at `a`. -/
theorem cechTupleConstantSection_cechConstantCochainEquiv_symm_apply {n : ℕ}
    (hU : ∀ a : Fin (n + 1) → ι, IsPreconnected ((∏ᶜ fun j ↦ U (a j) : Opens X) : Set X))
    (x : ((cechComplexFunctor U).obj
      ((constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)).obj A).obj).X n)
    (a : Fin (n + 1) → ι) :
    (cechTupleConstantSection U A a).hom
        (((cechConstantCochainEquiv U A hU).symm x : (Fin (n + 1) → ι) → A) a) =
      ModuleCat.Hom.hom (Pi.π (C := ModuleCat.{u} R) _ a) ((cechXIso U
        ((constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)).obj A).obj
          n).hom.hom x) := by
  conv_rhs => rw [← (cechConstantCochainEquiv U A hU).apply_symm_apply x]
  rw [cechConstantCochainEquiv_apply, cechXIso_hom_π_cechConstantCochain]

/-- The coordinates that `cechConstantCochainEquiv` gives to the Čech cochain with coordinates `c`
agree with `c` at every tuple with nonempty intersection. -/
theorem cechConstantCochainEquiv_symm_cechConstantCochain_apply {n : ℕ}
    (hU : ∀ a : Fin (n + 1) → ι, IsPreconnected ((∏ᶜ fun j ↦ U (a j) : Opens X) : Set X))
    (c : (Fin (n + 1) → ι) → A) {k : Fin (n + 1) → ι}
    (hk : ((∏ᶜ fun j ↦ U (k j) : Opens X) : Set X).Nonempty) :
    ((cechConstantCochainEquiv U A hU).symm (cechConstantCochain U A n c) :
      (Fin (n + 1) → ι) → A) k = c k := by
  have h := (cechConstantCochainEquiv U A hU).apply_symm_apply (cechConstantCochain U A n c)
  rw [cechConstantCochainEquiv_apply] at h
  exact (cechConstantCochain_eq_iff U A).1 h k hk

/-- Through the coordinates of `cechConstantCochainEquiv`, the native Čech differential of the
constant sheaf is the alternating sum `(δ c) k = ∑ m, (-1) ^ m • c (k ∘ m.succAbove)` at every tuple
`k` with nonempty intersection, repeated indices included; at the other tuples the coordinates
vanish by definition. -/
theorem cechConstantCochainEquiv_symm_d_apply {n : ℕ}
    (hU : ∀ a : Fin (n + 1) → ι, IsPreconnected ((∏ᶜ fun j ↦ U (a j) : Opens X) : Set X))
    (hU' : ∀ a : Fin (n + 2) → ι, IsPreconnected ((∏ᶜ fun j ↦ U (a j) : Opens X) : Set X))
    (c : cechCoordinateCochains U A n) {k : Fin (n + 2) → ι}
    (hk : ((∏ᶜ fun j ↦ U (k j) : Opens X) : Set X).Nonempty) :
    ((cechConstantCochainEquiv U A hU').symm
        ((((cechComplexFunctor U).obj
          ((constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)).obj A).obj).d
            n (n + 1)).hom
          (cechConstantCochainEquiv U A hU c)) : (Fin (n + 2) → ι) → A) k =
      ∑ m : Fin (n + 2), (-1 : ℤ) ^ (m : ℕ) • (c : (Fin (n + 1) → ι) → A) (k ∘ m.succAbove) := by
  rw [cechConstantCochainEquiv_apply, cechComplexFunctor_obj_d_cechConstantCochain]
  exact cechConstantCochainEquiv_symm_cechConstantCochain_apply U A hU' _ hk

end Coordinates

end Topology

end TauCeti
