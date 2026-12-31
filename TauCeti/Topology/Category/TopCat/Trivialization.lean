/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.FiberBundle.Trivialization
public import TauCeti.Topology.Category.TopCat.Fiber
public import TauCeti.Topology.Category.TopCat.Monoidal
import TauCeti.Topology.FiberBundle.Trivialization

/-!
# Fibre inclusions of trivializations in `TopCat`

For a morphism `p : E ⟶ B` in `TopCat`, a trivialization `t` of `p` with model fibre `F` and a point
`x` of the base set of `t`, `Bundle.Trivialization.fiberInclusion t hx : F ⟶ E` is the inclusion
`f ↦ t⁻¹(x, f)` of the model fibre as the fibre of `p` over `x`: Mathlib's
`Bundle.Trivialization.preimageSingletonHomeomorph` followed by the fibre inclusion
`TopCat.Hom.fiberι`, the first map being the isomorphism `Bundle.Trivialization.fiberIso t hx`
between the fibre of `p` over `x` and `F`. Its composite with `p` is the constant map at `x`.

Over a subset `S` of the base set of `t`, `Bundle.Trivialization.preimageIso t hS : S ⊗ F ≅ p⁻¹ S`
is the homeomorphism `p⁻¹ S ≃ S × F` of `t` as an isomorphism in `TopCat`. It identifies the
restriction of `p` over `S` with the first projection
(`Bundle.Trivialization.preimageIso_hom_comp`), and the fibre inclusion
`TopCat.prodFiberInclusion` of `S × F` at `x` with the fibre inclusion of `t` over `x`
(`Bundle.Trivialization.prodFiberInclusion_comp_preimageIso_hom`).

For the trivial product `B × F → B` itself, `TauCeti.TopCat.fstFiberHomeomorph` identifies the
fibre of the first projection over `b` with `F`, through `(b, f) ↦ f`, with inverse the fibre
inclusion `TopCat.prodFiberInclusion`. The product is trivialized over all of `B` by
`TopCat.fstTrivialization`, whose fibre inclusions are the slices
`TopCat.prodFiberInclusion` (`TopCat.fstTrivialization_fiberInclusion`).
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory TopCat

universe u

namespace Bundle.Trivialization

variable {E B F : TopCat.{u}} {p : E ⟶ B}

/-- The fibre of `p` over a point `x` of the base set of a trivialization `t` of `p` is isomorphic
to the model fibre `F`, through Mathlib's `Bundle.Trivialization.preimageSingletonHomeomorph`. -/
def fiberIso (t : Bundle.Trivialization F p) {x : B} (hx : x ∈ t.baseSet) : p.fiber x ≅ F :=
  isoOfHomeo (t.preimageSingletonHomeomorph hx)

/-- The fibre isomorphism of a trivialization `t` sends a point `y` of the fibre to the second
coordinate of `t y`. -/
@[simp]
theorem fiberIso_hom_apply (t : Bundle.Trivialization F p) {x : B} (hx : x ∈ t.baseSet)
    (y : p.fiber x) : (t.fiberIso hx).hom y = (t y.val).2 :=
  (rfl)

/-- The inverse of the fibre isomorphism of a trivialization `t` over `x` sends `f` to the point
`t⁻¹(x, f)` of the fibre. -/
@[simp]
theorem coe_fiberIso_inv_apply (t : Bundle.Trivialization F p) {x : B} (hx : x ∈ t.baseSet)
    (f : F) : ((t.fiberIso hx).inv f).val = t.toOpenPartialHomeomorph.symm (x, f) :=
  (rfl)

/-- The inclusion `f ↦ t⁻¹(x, f)` of the model fibre `F` into `E` as the fibre of `p` over a point
`x` of the base set of a trivialization `t` of `p`. -/
def fiberInclusion (t : Bundle.Trivialization F p) {x : B} (hx : x ∈ t.baseSet) : F ⟶ E :=
  (t.fiberIso hx).inv ≫ p.fiberι x

/-- The fibre inclusion of a trivialization is the inverse of its fibre isomorphism followed by
the inclusion of the fibre. -/
theorem fiberInclusion_eq (t : Bundle.Trivialization F p) {x : B} (hx : x ∈ t.baseSet) :
    t.fiberInclusion hx = (t.fiberIso hx).inv ≫ p.fiberι x :=
  (rfl)

@[simp]
theorem fiberInclusion_apply (t : Bundle.Trivialization F p) {x : B} (hx : x ∈ t.baseSet) (f : F) :
    t.fiberInclusion hx f = t.toOpenPartialHomeomorph.symm (x, f) := by
  rw [fiberInclusion, ConcreteCategory.comp_apply, Hom.fiberι_apply]
  exact congrArg Subtype.val (t.preimageSingletonHomeomorph_symm_apply hx f)

/-- The fibre inclusion of a trivialization lies over the constant map at `x`. -/
@[reassoc (attr := simp)]
theorem fiberInclusion_comp (t : Bundle.Trivialization F p) {x : B} (hx : x ∈ t.baseSet) :
    t.fiberInclusion hx ≫ p = TopCat.const x := by
  rw [fiberInclusion, Category.assoc, Hom.fiberι_comp]
  ext f
  rw [ConcreteCategory.comp_apply, TopCat.const_apply, TopCat.const_apply]

/-- Over a subset `S` of the base set of a trivialization `t` of `p`, the isomorphism
`S × F ≅ p⁻¹ S` in `TopCat` given by the homeomorphism `p⁻¹ S ≃ S × F` of `t`. -/
def preimageIso (t : Bundle.Trivialization F p) {S : Set B} (hS : S ⊆ t.baseSet) :
    of S ⊗ F ≅ of (p ⁻¹' S) :=
  isoOfHomeo (t.preimageHomeomorph hS).symm

/-- The continuous map underlying `(t.preimageIso hS).hom` is `y ↦ t⁻¹(y.1, y.2)`. This is the
form `simp` uses: a lemma about `(t.preimageIso hS).hom y` itself is not found by `simp`, because
the carrier of `of S ⊗ F` is not reducibly `S × F`. -/
@[simp]
theorem hom_preimageIso_hom (t : Bundle.Trivialization F p) {S : Set B} (hS : S ⊆ t.baseSet) :
    (t.preimageIso hS).hom.hom =
      ⟨fun y ↦ (t.preimageHomeomorph hS).symm (y.1, y.2),
        (t.preimageHomeomorph hS).symm.continuous⟩ :=
  (rfl)

theorem preimageIso_hom_apply (t : Bundle.Trivialization F p) {S : Set B} (hS : S ⊆ t.baseSet)
    (y : ↑(of S ⊗ F)) :
    (t.preimageIso hS).hom y = (t.preimageHomeomorph hS).symm (y.1, y.2) := (rfl)

@[simp]
theorem preimageIso_inv_apply (t : Bundle.Trivialization F p) {S : Set B} (hS : S ⊆ t.baseSet)
    (y : of (p ⁻¹' S)) :
    (t.preimageIso hS).inv y = t.preimageHomeomorph hS y := (rfl)

/-- The isomorphism `S × F ≅ p⁻¹ S` of a trivialization lies over `S`: followed by the restriction
of `p` over `S`, it is the first projection. -/
@[reassoc (attr := simp)]
theorem preimageIso_hom_comp (t : Bundle.Trivialization F p) {S : Set B} (hS : S ⊆ t.baseSet) :
    (t.preimageIso hS).hom ≫ ofHom (p.hom.restrictPreimage S) = fst (of S) F := by
  ext y
  rw [ConcreteCategory.comp_apply, preimageIso_hom_apply]
  -- The restriction of `p` applies `p` to the point `t⁻¹(y.1, y.2)`, and `fst` sends `y` to `y.1`.
  exact t.proj_symm_apply' (hS y.1.property)

/-- Over a subset `S` of the base set of a trivialization `t`, the fibre inclusion
`f ↦ (x, f)` of `S × F`, followed by the isomorphism `S × F ≅ p⁻¹ S` of `t` and the inclusion of
`p⁻¹ S` into `E`, is the fibre inclusion of `t` over `x`. -/
@[reassoc (attr := simp)]
theorem prodFiberInclusion_comp_preimageIso_hom (t : Bundle.Trivialization F p) {S : Set B}
    (hS : S ⊆ t.baseSet) (x : S) :
    prodFiberInclusion (of S) F x ≫ (t.preimageIso hS).hom ≫
        ofHom (ContinuousMap.subtypeVal (p ⁻¹' S)) =
      t.fiberInclusion (hS x.property) := by
  ext f
  simp

end Bundle.Trivialization

namespace TauCeti.TopCat

variable {B F : TopCat.{u}}

/-! ### The fibre of a product projection

The carrier of `B ⊗ F` in `TopCat` is the product `B × F` (Mathlib's `TopCat.prodBinaryFan`), on
which `fst B F` and `snd B F` are the two coordinate projections. The proofs below use this by `rfl`
and through `Prod.ext` at the types `B` and `F`, as Mathlib's `TopCat.tensor_apply` does.
-/

variable (F) in
/-- The fibre of the projection `B × F → B` over `b` is `F`, through `(b, f) ↦ f`, with inverse
the slice `f ↦ (b, f)`. -/
def fstFiberHomeomorph (b : B) : (fst B F).fiber b ≃ₜ F where
  toFun x := snd B F x.val
  invFun f := ⟨TopCat.prodFiberInclusion B F b f,
    ConcreteCategory.congr_hom (TopCat.prodFiberInclusion_fst B F b) f⟩
  left_inv x := Subtype.ext ((TopCat.prodFiberInclusion_apply B F b _).trans
    (Prod.ext (α := B) (β := F) x.property.symm rfl))
  right_inv f := ConcreteCategory.congr_hom (TopCat.prodFiberInclusion_snd B F b) f
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

@[simp]
theorem fstFiberHomeomorph_apply (b : B) (x : (fst B F).fiber b) :
    fstFiberHomeomorph F b x = snd B F x.val :=
  (rfl)

@[simp]
theorem coe_fstFiberHomeomorph_symm_apply (b : B) (f : F) :
    ((fstFiberHomeomorph F b).symm f).val = TopCat.prodFiberInclusion B F b f :=
  (rfl)

end TauCeti.TopCat

namespace TopCat

variable {B F : TopCat.{u}}

/-! ### The trivialization of a product over its first factor -/

variable (B F) in
/-- The product `B × F`, as a bundle over `B`, is trivialized over all of `B` by the identity. -/
def fstTrivialization : Bundle.Trivialization F (fst B F) :=
  (Homeomorph.refl (B × F)).toTrivialization fun _ ↦ rfl

/-- The trivialization of `B × F → B` sends a point to its pair of coordinates. -/
@[simp]
theorem fstTrivialization_apply (x : ↑(B ⊗ F)) :
    B.fstTrivialization F x = (fst B F x, snd B F x) :=
  congrFun (Homeomorph.coe_toTrivialization (Homeomorph.refl (B × F)) fun _ ↦ rfl) x

/-- The inverse of the trivialization of `B × F → B` sends a pair of coordinates to the point of
`B × F` it describes. -/
@[simp]
theorem fstTrivialization_symm_apply (b : B) (f : F) :
    (B.fstTrivialization F).toOpenPartialHomeomorph.symm (b, f) = (b, f) :=
  congrFun ((Homeomorph.refl (B × F)).coe_toTrivialization_symm fun _ ↦ rfl) (b, f)

/-- The trivialization of `B × F → B` is defined over all of `B`. -/
@[simp]
theorem fstTrivialization_baseSet : (B.fstTrivialization F).baseSet = Set.univ :=
  Homeomorph.toTrivialization_baseSet (Homeomorph.refl (B × F)) fun _ ↦ rfl

/-- Every point of `B` lies in the base set of the trivialization of `B × F → B`. -/
theorem mem_baseSet_fstTrivialization (b : B) : b ∈ (B.fstTrivialization F).baseSet :=
  fstTrivialization_baseSet.ge (Set.mem_univ b)

/-- The fibre inclusion over `b` of the trivialization of `B × F → B` is the slice
`f ↦ (b, f)`. -/
@[simp]
theorem fstTrivialization_fiberInclusion (b : B) (hb : b ∈ (B.fstTrivialization F).baseSet) :
    (B.fstTrivialization F).fiberInclusion hb = prodFiberInclusion B F b := by
  refine ConcreteCategory.hom_ext _ _ fun f ↦ ?_
  rw [Bundle.Trivialization.fiberInclusion_apply, prodFiberInclusion_apply]
  exact fstTrivialization_symm_apply b f

/-- The inclusion of the fibre of `B × F → B` over `b` is its identification with `F` followed by
the slice `f ↦ (b, f)`. -/
theorem fiberι_fst_eq (b : B) :
    (fst B F).fiberι b =
      ((B.fstTrivialization F).fiberIso (mem_baseSet_fstTrivialization b)).hom ≫
        prodFiberInclusion B F b := by
  rw [← Iso.inv_comp_eq, ← Bundle.Trivialization.fiberInclusion_eq,
    fstTrivialization_fiberInclusion]

end TopCat
