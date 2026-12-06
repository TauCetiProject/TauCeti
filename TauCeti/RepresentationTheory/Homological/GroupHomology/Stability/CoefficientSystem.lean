/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Rep.Res
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Stable.BlockSum
import TauCeti.LinearAlgebra.ExtendByZero
public import TauCeti.RepresentationTheory.ClassicalGroups.Standard
public import TauCeti.RepresentationTheory.RestrictScalars

/-!
# Coefficient systems for the general linear groups

Homological stability with twisted coefficients compares `H_m(GL_n(R); ρ_n)` with
`H_m(GL_(n+1)(R); ρ_(n+1))` for a sequence of modules `ρ_n` over the groups `GL_n(R)`, linked by
maps along the stabilization `g ↦ diag(g, 1)`. Following Dwyer and van der Kallen, such a sequence
is a *coefficient system*, `TauCeti.GLCoefficientSystem R`: integral representations `ρ_n` of
`GL (Fin n) R` and `ℤ`-linear maps `F_n : ρ_n → ρ_(n+1)` with
`F_n (g • x) = diag(g, 1) • F_n x`. A morphism of coefficient systems is a family of equivariant
maps commuting with the `F_n`.

Van der Kallen's stability theorem with twisted coefficients is about strongly central systems of
finite degree. A system is *central* (`TauCeti.GLCoefficientSystem.IsCentral`) when the image of
`ρ_n` in `ρ_(n+2)` is fixed by the permutation matrix `s_(n+2)` exchanging the last two coordinates,
and *strongly central* (`TauCeti.GLCoefficientSystem.IsStronglyCentral`) when that image is also
fixed by the elementary matrix `e_(n+1,n+2)`, which adds the last coordinate to the one before it.

The degree of a system is measured through its *shift* `Σρ` (`TauCeti.GLCoefficientSystem.shift`):
its term in degree `n` is `ρ_(n+1)` restricted along the lower inclusion `g ↦ diag(1, g)`, with the
maps `F_(n+1)`. The maps `τ_n : ρ_n → ρ_(n+1)`, `x ↦ c_(n+1) • F_n x`, where the permutation matrix
`c_(n+1)` moves each coordinate one step forward cyclically and so conjugates `diag(g, 1)` to
`diag(1, g)`, are `GL_n(R)`-equivariant (`TauCeti.GLCoefficientSystem.toShiftApp`). They form a
morphism of coefficient systems `ρ ⟶ Σρ` exactly when `ρ` is central
(`TauCeti.GLCoefficientSystem.isCentral_iff_map_toShiftApp`), because the two ways of carrying `ρ_n`
into `ρ_(n+2)` differ by `s_(n+2)`; this morphism is `TauCeti.GLCoefficientSystem.toShift`. The
shift of a (strongly) central system is again (strongly) central.

The degree of a system is defined through the cokernel of `τ`. The cokernel
`TauCeti.GLCoefficientSystem.coker` of a morphism `f : ρ ⟶ σ` is the system of quotients
`σ_n ⧸ f(ρ_n)`, with its projection `TauCeti.GLCoefficientSystem.toCoker` and universal property
`TauCeti.GLCoefficientSystem.cokerDesc`; it is (strongly) central when `σ` is.

Two systems serve as the basic examples. The constant system `TauCeti.GLCoefficientSystem.const`
on an abelian group `A`, with trivial actions and identity maps, is strongly central, and its `τ`
is the identity. The standard system `TauCeti.GLCoefficientSystem.standard`, the column vectors
`ρ_n = Rⁿ` with `F_n v = (v; 0)`, is strongly central since the image of `Rⁿ` in `Rⁿ⁺²` lies in
the span of the first `n` coordinates, and its `τ_n` is `v ↦ (0; v)`.

Indices are those of `Fin`: the last two coordinates of `Fin (n + 2)` are
`(Fin.last n).castSucc` and `Fin.last (n + 1)`, the coordinates `n + 1` and `n + 2` in van der
Kallen's numbering from `1`.

## Main definitions

* `TauCeti.GLCoefficientSystem R`: coefficient systems for the groups `GL (Fin n) R`, with their
  category structure.
* `TauCeti.GLCoefficientSystem.mapHom`: the structure map `F_n` as a morphism from `ρ_n` to the
  restriction of `ρ_(n+1)` along the stabilization, the form taken by `groupHomology.map`.
* `TauCeti.GLCoefficientSystem.IsCentral`, `TauCeti.GLCoefficientSystem.IsStronglyCentral`.
* `TauCeti.GLCoefficientSystem.shift`: the shifted system `Σρ`.
* `TauCeti.GLCoefficientSystem.toShiftApp`, `TauCeti.GLCoefficientSystem.toShift`: the maps
  `τ_n : ρ_n → (Σρ)_n` and, for a central system, the morphism `τ : ρ ⟶ Σρ`.
* `TauCeti.GLCoefficientSystem.coker`, `TauCeti.GLCoefficientSystem.toCoker`,
  `TauCeti.GLCoefficientSystem.cokerDesc`: the cokernel of a morphism of coefficient systems, its
  projection and its universal property.
* `TauCeti.GLCoefficientSystem.const`, `TauCeti.GLCoefficientSystem.standard`: the constant and
  the standard systems.
* `TauCeti.standardRep`: the standard representation `TauCeti.stdRep` of `GL (Fin n) R` on column
  vectors, as an integral representation.

## Main results

* `TauCeti.GLCoefficientSystem.mapHom_naturality`: the structure morphisms `mapHom` are natural
  in morphisms of coefficient systems.
* `TauCeti.GLCoefficientSystem.isIso_iff_bijective`: a morphism of coefficient systems is an
  isomorphism exactly when its components are bijective.
* `TauCeti.GLCoefficientSystem.IsStronglyCentral.shift`,
  `TauCeti.GLCoefficientSystem.IsStronglyCentral.coker`: shifts and cokernels of strongly
  central systems are strongly central.
* `TauCeti.GLCoefficientSystem.isCentral_iff_map_toShiftApp`: `ρ` is central if and only if the
  maps `τ_n` commute with the structure maps of `ρ` and `Σρ`.
* `TauCeti.GLCoefficientSystem.isStronglyCentral_const`,
  `TauCeti.GLCoefficientSystem.isStronglyCentral_standard`: the constant and standard systems are
  strongly central.
* `TauCeti.GLCoefficientSystem.isStronglyCentral_of_subsingleton`: a system whose terms are all
  zero is strongly central.
* `TauCeti.GLCoefficientSystem.standard_toShiftApp_hom_apply`: for the standard system,
  `τ_n v = (0; v)`.

## References

* W. G. Dwyer, *Twisted homological stability for general linear groups*, Ann. of Math. (2) 111
  (1980), 239–251.
* W. van der Kallen, *Homology stability for linear groups*, Invent. Math. 60 (1980), 269–295,
  5.2–5.5.
-/

public section

noncomputable section

open CategoryTheory Matrix

namespace TauCeti

universe u w

/-! ## Coefficient systems -/

variable (R : Type u) [Ring R]

/-- A **coefficient system** for the general linear groups of `R`, after Dwyer and van der Kallen:
integral representations `ρ_n` of `GL (Fin n) R` with `ℤ`-linear maps `F_n : ρ_n → ρ_(n+1)` that
are linear along the stabilization, `F_n (g • x) = diag(g, 1) • F_n x`. -/
structure GLCoefficientSystem where
  /-- The representation `ρ_n` of `GL (Fin n) R`. -/
  obj (n : ℕ) : Rep.{w} ℤ (GL (Fin n) R)
  /-- The structure map `F_n : ρ_n → ρ_(n+1)`. -/
  map (n : ℕ) : obj n →ₗ[ℤ] obj (n + 1)
  /-- The structure maps are linear along the stabilization `g ↦ diag(g, 1)`. -/
  map_ρ_apply (n : ℕ) (g : GL (Fin n) R) (x : obj n) :
    map n ((obj n).ρ g x) = (obj (n + 1)).ρ (stabilizeGL R (Nat.le_succ n) g) (map n x)

namespace GLCoefficientSystem

attribute [simp] map_ρ_apply

variable {R} (ρ : GLCoefficientSystem.{u, w} R)

/-- The structure map `F_n` as a morphism from `ρ_n` to the restriction of `ρ_(n+1)` along the
stabilization; this is the coefficient map along which `groupHomology.map` compares
`H_m(GL_n(R); ρ_n)` with `H_m(GL_(n+1)(R); ρ_(n+1))`. -/
def mapHom (n : ℕ) : ρ.obj n ⟶ Rep.res (stabilizeGL R (Nat.le_succ n)) (ρ.obj (n + 1)) :=
  Rep.ofHom ((ρ.map n).intertwiningMap_of_isIntertwiningMap _ _ (ρ.map_ρ_apply n))

/-- The morphism `mapHom` is the structure map. -/
@[simp]
theorem mapHom_hom_apply (n : ℕ) (x : ρ.obj n) : (ρ.mapHom n).hom x = ρ.map n x := (rfl)

/-- A morphism of coefficient systems: equivariant maps `ρ_n ⟶ σ_n` commuting with the structure
maps. -/
@[ext]
structure Hom (ρ σ : GLCoefficientSystem.{u, w} R) where
  /-- The component `ρ_n ⟶ σ_n`. -/
  app (n : ℕ) : ρ.obj n ⟶ σ.obj n
  /-- The components commute with the structure maps. -/
  comm (n : ℕ) (x : ρ.obj n) : σ.map n ((app n).hom x) = (app (n + 1)).hom (ρ.map n x)

attribute [simp] Hom.comm

/-- Coefficient systems form a category, with levelwise identities and composition. -/
instance : Category (GLCoefficientSystem.{u, w} R) where
  Hom := Hom
  id ρ := ⟨fun n ↦ 𝟙 (ρ.obj n), fun _ _ ↦ rfl⟩
  comp f g := ⟨fun n ↦ f.app n ≫ g.app n, fun n x ↦
    (g.comm n _).trans (congrArg (g.app (n + 1)).hom (f.comm n x))⟩

/-- Morphisms of coefficient systems are determined by their components. -/
@[ext]
theorem hom_ext {ρ σ : GLCoefficientSystem.{u, w} R} {f g : ρ ⟶ σ} (h : ∀ n, f.app n = g.app n) :
    f = g :=
  Hom.ext (funext h)

/-- The components of the identity morphism. -/
@[simp]
theorem id_app (n : ℕ) : Hom.app (𝟙 ρ) n = 𝟙 (ρ.obj n) := (rfl)

/-- The components of a composite morphism. -/
@[simp]
theorem comp_app {ρ σ τ : GLCoefficientSystem.{u, w} R} (f : ρ ⟶ σ) (g : σ ⟶ τ) (n : ℕ) :
    (f ≫ g).app n = f.app n ≫ g.app n := (rfl)

/-- The structure morphisms `mapHom` are natural in morphisms of coefficient systems. -/
@[reassoc]
theorem mapHom_naturality {ρ σ : GLCoefficientSystem.{u, w} R} (f : ρ ⟶ σ) (n : ℕ) :
    f.app n ≫ σ.mapHom n =
      ρ.mapHom n ≫ (Rep.resFunctor (stabilizeGL R (Nat.le_succ n))).map (f.app (n + 1)) := by
  ext x
  exact f.comm n x

/-- A morphism of coefficient systems is an isomorphism exactly when each of its components is
bijective. -/
theorem isIso_iff_bijective {ρ σ : GLCoefficientSystem.{u, w} R} (f : ρ ⟶ σ) :
    IsIso f ↔ ∀ n, Function.Bijective (f.app n).hom := by
  refine ⟨fun _ n ↦ ?_, fun hf ↦ ?_⟩
  · refine (ConcreteCategory.isIso_iff_bijective (f.app n)).1 ⟨(inv f).app n, ?_, ?_⟩
    · rw [← comp_app, IsIso.hom_inv_id, id_app]
    · rw [← comp_app, IsIso.inv_hom_id, id_app]
  · have (n : ℕ) : IsIso (f.app n) := (ConcreteCategory.isIso_iff_bijective _).2 (hf n)
    refine ⟨⟨fun n ↦ inv (f.app n), fun n y ↦ (hf (n + 1)).1 ?_⟩, ?_, ?_⟩
    · rw [← f.comm]
      simp
    · ext n x
      simp
    · ext n x
      simp

/-- The components of a split monomorphism of coefficient systems are injective. -/
theorem app_hom_injective_of_isSplitMono {ρ σ : GLCoefficientSystem.{u, w} R} (f : ρ ⟶ σ)
    [IsSplitMono f] (n : ℕ) : Function.Injective (f.app n).hom :=
  Function.LeftInverse.injective (g := ((retraction f).app n).hom) fun x ↦ by
    rw [← Rep.comp_apply, ← comp_app, IsSplitMono.id, id_app, Rep.id_apply]

/-- A coefficient system is **central** when the image of `ρ_n` in `ρ_(n+2)` is fixed by the
permutation matrix `s_(n+2)` exchanging the last two coordinates. -/
structure IsCentral : Prop where
  /-- The image of `ρ_n` in `ρ_(n+2)` is fixed by `s_(n+2)`. -/
  permutationGL_swap_apply_map_map (n : ℕ) (x : ρ.obj n) :
    (ρ.obj (n + 2)).ρ (permutationGL (Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1))))
      (ρ.map (n + 1) (ρ.map n x)) = ρ.map (n + 1) (ρ.map n x)

/-- A coefficient system is **strongly central** when it is central and the image of `ρ_n` in
`ρ_(n+2)` is also fixed by the elementary matrix `e_(n+1,n+2) = 1 + E_(n+1,n+2)`, which adds the
last coordinate to the one before it. -/
structure IsStronglyCentral : Prop extends ρ.IsCentral where
  /-- The image of `ρ_n` in `ρ_(n+2)` is fixed by `e_(n+1,n+2)`. -/
  transvectionUnit_apply_map_map (n : ℕ) (x : ρ.obj n) :
    (ρ.obj (n + 2)).ρ (transvectionUnit (Fin.castSucc_lt_last (Fin.last n)).ne 1)
      (ρ.map (n + 1) (ρ.map n x)) = ρ.map (n + 1) (ρ.map n x)

/-! ### The constant systems -/

variable (R) in
/-- The **constant coefficient system** on an abelian group `A`: the trivial representations on
`A`, with identity maps. -/
@[expose]
def const (A : Type w) [AddCommGroup A] : GLCoefficientSystem.{u, w} R where
  obj n := Rep.trivial ℤ (GL (Fin n) R) A
  map _ := LinearMap.id
  map_ρ_apply _ _ _ := rfl

/-- The structure maps of a constant system are the identity. -/
@[simp]
theorem const_map_apply (A : Type w) [AddCommGroup A] (n : ℕ) (x : A) :
    (const R A).map n x = x := (rfl)

/-- A constant system is strongly central. -/
theorem isStronglyCentral_const (A : Type w) [AddCommGroup A] :
    (const R A).IsStronglyCentral :=
  ⟨⟨fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

variable {ρ} in
/-- A system whose terms are all zero is strongly central. -/
theorem isStronglyCentral_of_subsingleton (h : ∀ n, Subsingleton (ρ.obj n)) :
    ρ.IsStronglyCentral where
  permutationGL_swap_apply_map_map n _ := (h (n + 2)).elim _ _
  transvectionUnit_apply_map_map n _ := (h (n + 2)).elim _ _

/-! ### The shift -/

/-- The **shift** `Σρ` of a coefficient system: its term in degree `n` is `ρ_(n+1)` restricted
along the lower inclusion `g ↦ diag(1, g)` of `GL (Fin n) R` into `GL (Fin (n + 1)) R`, with the
structure maps `F_(n+1)`. -/
@[expose]
def shift : GLCoefficientSystem.{u, w} R where
  obj n := Rep.res ((Fin.succEmb n).extendGL R) (ρ.obj (n + 1))
  map n := ρ.map (n + 1)
  map_ρ_apply n g x := by
    simp only [MonoidHom.comp_apply, map_ρ_apply, stabilizeGL_extendGL_succEmb]

/-- The group `GL (Fin n) R` acts on `(Σρ)_n` through the lower inclusion `g ↦ diag(1, g)`. -/
@[simp]
theorem shift_obj_ρ_apply (n : ℕ) (g : GL (Fin n) R) (x : ρ.shift.obj n) :
    (ρ.shift.obj n).ρ g x = (ρ.obj (n + 1)).ρ ((Fin.succEmb n).extendGL R g) x := (rfl)

/-- The structure maps of the shift are those of `ρ`, one degree up. -/
@[simp]
theorem shift_map_apply (n : ℕ) (x : ρ.shift.obj n) : ρ.shift.map n x = ρ.map (n + 1) x := (rfl)

/-- The map `τ_n : ρ_n → (Σρ)_n`, `x ↦ c_(n+1) • F_n x`, where the cyclic permutation matrix
`c_(n+1)` sends `e_i` to `e_(i+1)` and the last basis vector to the first. It is equivariant
because `c_(n+1)` conjugates `diag(g, 1)` to `diag(1, g)`. -/
def toShiftApp (n : ℕ) : ρ.obj n ⟶ ρ.shift.obj n :=
  Rep.ofHom <| ((ρ.obj (n + 1)).ρ (permutationGL (finRotate (n + 1))) ∘ₗ
      ρ.map n).intertwiningMap_of_isIntertwiningMap _ _ fun g x ↦ by
    simp only [LinearMap.comp_apply, MonoidHom.comp_apply, map_ρ_apply]
    rw [← mul_apply_eq_comp, ← map_mul, permutationGL_finRotate_mul_stabilizeGL, map_mul,
      mul_apply_eq_comp]

/-- The value of `τ_n`. -/
@[simp]
theorem toShiftApp_hom_apply (n : ℕ) (x : ρ.obj n) :
    (ρ.toShiftApp n).hom x = (ρ.obj (n + 1)).ρ (permutationGL (finRotate (n + 1))) (ρ.map n x) :=
  (rfl)

/-- A coefficient system is central exactly when the maps `τ_n` commute with the structure maps
of `ρ` and `Σρ`, that is, when they form a morphism `ρ ⟶ Σρ`. -/
theorem isCentral_iff_map_toShiftApp :
    ρ.IsCentral ↔ ∀ (n : ℕ) (x : ρ.obj n),
      ρ.shift.map n ((ρ.toShiftApp n).hom x) = (ρ.toShiftApp (n + 1)).hom (ρ.map n x) := by
  have key (n : ℕ) (x : ρ.obj n) :
      (ρ.obj (n + 2)).ρ (permutationGL (Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1))))
          (ρ.map (n + 1) (ρ.map n x)) = ρ.map (n + 1) (ρ.map n x) ↔
        ρ.shift.map n ((ρ.toShiftApp n).hom x) = (ρ.toShiftApp (n + 1)).hom (ρ.map n x) := by
    rw [shift_map_apply, toShiftApp_hom_apply, toShiftApp_hom_apply, map_ρ_apply,
      stabilizeGL_permutationGL_finRotate, map_mul, mul_apply_eq_comp]
    exact ((ρ.obj (n + 2)).ρ.apply_bijective _).injective.eq_iff.symm
  exact ⟨fun h n x ↦ (key n x).1 (h.permutationGL_swap_apply_map_map n x),
    fun h ↦ ⟨fun n x ↦ (key n x).2 (h n x)⟩⟩

/-- The morphism `τ : ρ ⟶ Σρ` of a central coefficient system. -/
def toShift (hρ : ρ.IsCentral) : ρ ⟶ ρ.shift :=
  ⟨ρ.toShiftApp, ρ.isCentral_iff_map_toShiftApp.1 hρ⟩

/-- The components of `τ` are the maps `τ_n`. -/
@[simp]
theorem toShift_app (hρ : ρ.IsCentral) (n : ℕ) : (ρ.toShift hρ).app n = ρ.toShiftApp n := (rfl)

/-- The shift of a central system is central: the lower inclusion `g ↦ diag(1, g)` carries the
exchange `s_(n+2)` of the last two coordinates to `s_(n+3)`. -/
theorem IsCentral.shift (hρ : ρ.IsCentral) : ρ.shift.IsCentral where
  permutationGL_swap_apply_map_map n x := by
    rw [shift_obj_ρ_apply, shift_map_apply, shift_map_apply,
      Function.Embedding.extendGL_permutationGL_swap]
    simp only [Fin.coe_succEmb, Fin.succ_castSucc, Fin.succ_last]
    exact hρ.permutationGL_swap_apply_map_map (n + 1) x

/-- The shift of a strongly central system is strongly central: the lower inclusion
`g ↦ diag(1, g)` carries `s_(n+2)` to `s_(n+3)` and `e_(n+1,n+2)` to `e_(n+2,n+3)`. -/
theorem IsStronglyCentral.shift (hρ : ρ.IsStronglyCentral) : ρ.shift.IsStronglyCentral where
  toIsCentral := hρ.toIsCentral.shift
  transvectionUnit_apply_map_map n x := by
    rw [shift_obj_ρ_apply, shift_map_apply, shift_map_apply,
      Function.Embedding.extendGL_transvectionUnit]
    simp only [Fin.coe_succEmb, Fin.succ_castSucc, Fin.succ_last]
    exact hρ.transvectionUnit_apply_map_map (n + 1) x

/-- For a constant system, `τ_n` is the identity. -/
@[simp]
theorem const_toShiftApp_hom_apply (A : Type w) [AddCommGroup A] (n : ℕ) (x : A) :
    ((const R A).toShiftApp n).hom x = x := (rfl)

/-! ### Cokernels -/

section Coker

variable {ρ σ τ : GLCoefficientSystem.{u, w} R} (f : ρ ⟶ σ)

/- The `ℤ`-module structure of a quotient `ℤ`-module `σ_n ⧸ f(ρ_n)` is not definitionally the
canonical `ℤ`-module structure of its additive group; the representation on the quotient uses the
former. -/
attribute [local instance 1100] Submodule.Quotient.module

/-- The **cokernel** of a morphism `f : ρ ⟶ σ` of coefficient systems: the quotients
`σ_n ⧸ f(ρ_n)`, with the actions and structure maps induced from `σ`. -/
@[expose]
def coker : GLCoefficientSystem.{u, w} R where
  obj n := Rep.of ((σ.obj n).ρ.quotient (LinearMap.range (f.app n).hom.toLinearMap) fun g ↦ by
    rintro _ ⟨x, rfl⟩
    exact ⟨(ρ.obj n).ρ g x, Rep.hom_comm_apply _ _ _⟩)
  map n := Submodule.mapQ _ _ (σ.map n) (by
    rintro _ ⟨x, rfl⟩
    exact ⟨ρ.map n x, (f.comm n x).symm⟩)
  map_ρ_apply n g x := by
    induction x using Submodule.Quotient.induction_on
    simp

/-- The action on the cokernel is induced from that on `σ`. -/
@[simp]
theorem coker_obj_ρ_mk (n : ℕ) (g : GL (Fin n) R) (y : σ.obj n) :
    ((coker f).obj n).ρ g (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk ((σ.obj n).ρ g y) := (rfl)

/-- The structure maps of the cokernel are induced from those of `σ`. -/
@[simp]
theorem coker_map_mk (n : ℕ) (y : σ.obj n) :
    (coker f).map n (Submodule.Quotient.mk y) = Submodule.Quotient.mk (σ.map n y) := (rfl)

/-- The projection `σ ⟶ coker f` onto the cokernel. -/
def toCoker : σ ⟶ coker f where
  app _ := Rep.ofHom ((Submodule.mkQ _).intertwiningMap_of_isIntertwiningMap _ _ fun _ _ ↦ rfl)
  comm _ _ := rfl

/-- The projection onto the cokernel is the quotient map. -/
@[simp]
theorem toCoker_app_hom_apply (n : ℕ) (y : σ.obj n) :
    ((toCoker f).app n).hom y = Submodule.Quotient.mk y := (rfl)

/-- The projection onto the cokernel is surjective in each degree. -/
theorem toCoker_app_surjective (n : ℕ) : Function.Surjective ((toCoker f).app n).hom :=
  Submodule.mkQ_surjective _

/-- An element of `σ_n` vanishes in the cokernel exactly when it lies in the image of `ρ_n`. -/
theorem toCoker_app_hom_eq_zero_iff {n : ℕ} {y : σ.obj n} :
    ((toCoker f).app n).hom y = 0 ↔ ∃ x, (f.app n).hom x = y :=
  Submodule.Quotient.mk_eq_zero _

/-- The composite of a morphism with the projection onto its cokernel vanishes. -/
theorem toCoker_app_hom_app_hom (n : ℕ) (x : ρ.obj n) :
    ((toCoker f).app n).hom ((f.app n).hom x) = 0 :=
  toCoker_app_hom_eq_zero_iff f |>.2 ⟨x, rfl⟩

/-- Morphisms out of the cokernel agree when they agree after the projection. -/
@[ext]
theorem coker_hom_ext {a b : coker f ⟶ τ} (h : toCoker f ≫ a = toCoker f ≫ b) : a = b := by
  ext n y
  obtain ⟨y, rfl⟩ := toCoker_app_surjective f n y
  exact congr(($h).app n |>.hom y)

/-- The **universal property of the cokernel**: a morphism `g : σ ⟶ τ` that vanishes on the image
of `f` factors through the projection onto `coker f`. -/
def cokerDesc (g : σ ⟶ τ) (hg : ∀ n x, (g.app n).hom ((f.app n).hom x) = 0) : coker f ⟶ τ where
  app n := Rep.ofHom ((Submodule.liftQ _ (g.app n).hom.toLinearMap (by
    rintro _ ⟨x, rfl⟩
    exact hg n x)).intertwiningMap_of_isIntertwiningMap _ _ fun h y ↦ by
      induction y using Submodule.Quotient.induction_on
      exact Rep.hom_comm_apply (g.app n) h _)
  comm n y := by
    induction y using Submodule.Quotient.induction_on
    exact g.comm n _

/-- The morphism induced on the cokernel. -/
@[simp]
theorem cokerDesc_app_hom_mk (g : σ ⟶ τ) (hg : ∀ n x, (g.app n).hom ((f.app n).hom x) = 0)
    (n : ℕ) (y : σ.obj n) :
    ((cokerDesc f g hg).app n).hom (Submodule.Quotient.mk y) = (g.app n).hom y := (rfl)

/-- The morphism induced on the cokernel factors the given one through the projection. -/
@[reassoc (attr := simp)]
theorem toCoker_cokerDesc (g : σ ⟶ τ) (hg : ∀ n x, (g.app n).hom ((f.app n).hom x) = 0) :
    toCoker f ≫ cokerDesc f g hg = g := by
  ext n y
  exact cokerDesc_app_hom_mk f g hg n y

/-- The cokernel vanishes in degree `n` exactly when the component `f_n` is surjective. -/
theorem subsingleton_coker_obj_iff {n : ℕ} :
    Subsingleton ((coker f).obj n) ↔ Function.Surjective (f.app n).hom := by
  -- The terms of the cokernel are the quotients `σ_n ⧸ f(ρ_n)`.
  change Subsingleton (_ ⧸ _) ↔ _
  rw [Submodule.Quotient.subsingleton_iff, LinearMap.range_eq_top,
    Representation.IntertwiningMap.coe_toLinearMap]

/-- The cokernel of a morphism into a central system is central. -/
theorem IsCentral.coker (hσ : σ.IsCentral) : (coker f).IsCentral where
  permutationGL_swap_apply_map_map n y := by
    induction y using Submodule.Quotient.induction_on with
    | H y => exact congrArg Submodule.Quotient.mk (hσ.permutationGL_swap_apply_map_map n y)

/-- The cokernel of a morphism into a strongly central system is strongly central. -/
theorem IsStronglyCentral.coker (hσ : σ.IsStronglyCentral) : (coker f).IsStronglyCentral where
  toIsCentral := hσ.toIsCentral.coker f
  transvectionUnit_apply_map_map n y := by
    induction y using Submodule.Quotient.induction_on with
    | H y => exact congrArg Submodule.Quotient.mk (hσ.transvectionUnit_apply_map_map n y)

end Coker

end GLCoefficientSystem

/-! ### The standard system -/

section Standard

variable (R : Type u) [CommRing R]

/-- The **standard representation** of `GL (Fin n) R` on the column vectors `Fin n → R`, by
matrix-vector multiplication: `TauCeti.stdRep`, read as an integral representation. -/
abbrev standardRep (n : ℕ) : Rep.{u} ℤ (GL (Fin n) R) :=
  Rep.of ((stdRep R n).restrictScalars ℤ)

/-- The standard representation acts by matrix-vector multiplication. -/
theorem standardRep_ρ_apply {n : ℕ} (g : GL (Fin n) R) (v : Fin n → R) :
    (standardRep R n).ρ g v = (g : Matrix (Fin n) (Fin n) R) *ᵥ v := by
  simp only [Representation.restrictScalars_apply, stdRep_apply_apply]

/-- The **standard coefficient system**: the standard representations on `Rⁿ`, with the structure
maps `v ↦ (v; 0)` adding a last coordinate `0`, extension by zero along `Fin.castSucc`. -/
abbrev GLCoefficientSystem.standard : GLCoefficientSystem.{u, u} R where
  obj := standardRep R
  map n := Function.ExtendByZero.linearMap ℤ R (Fin.castSucc : Fin n → Fin (n + 1))
  map_ρ_apply n g v := by
    simp only [Representation.restrictScalars_apply, stdRep_apply_apply,
      Function.ExtendByZero.linearMap_castSucc_apply]
    funext i
    induction i using Fin.lastCases <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, coe_stabilizeGL_apply,
        Matrix.one_apply]

namespace GLCoefficientSystem

/-- The structure maps of the standard system append a zero last coordinate. -/
theorem standard_map_apply {n : ℕ} (v : Fin n → R) :
    (standard R).map n v = Function.ExtendByZero.linearMap ℤ R Fin.castSucc v := (rfl)

/-- The standard system is strongly central: the image of `Rⁿ` in `Rⁿ⁺²` consists of vectors whose
last two coordinates vanish, which `s_(n+2)` and `e_(n+1,n+2)` fix. -/
theorem isStronglyCentral_standard : (standard R).IsStronglyCentral where
  permutationGL_swap_apply_map_map n v := by
    rw [Function.ExtendByZero.linearMap_castSucc_apply,
      Function.ExtendByZero.linearMap_castSucc_apply]
    simp only [Representation.restrictScalars_apply, stdRep_apply_apply,
      permutationGL_coe, Equiv.swap_inv, Matrix.permMatrix_mulVec]
    funext i
    induction i using Fin.lastCases with
    | last => simp
    | cast i => induction i using Fin.lastCases with
      | last => simp
      | cast i => simp [Equiv.swap_apply_of_ne_of_ne]
  transvectionUnit_apply_map_map n v := by
    rw [Function.ExtendByZero.linearMap_castSucc_apply,
      Function.ExtendByZero.linearMap_castSucc_apply]
    simp only [Representation.restrictScalars_apply, stdRep_apply_apply, coe_transvectionUnit]
    simp [Matrix.transvection, Matrix.add_mulVec, Matrix.single_mulVec]

/-- For the standard system, `τ_n v = (0; v)`. -/
theorem standard_toShiftApp_hom_apply {n : ℕ} (v : Fin n → R) :
    ((standard R).toShiftApp n).hom v = Fin.cons 0 v := by
  rw [toShiftApp_hom_apply, Function.ExtendByZero.linearMap_castSucc_apply]
  simp only [Representation.restrictScalars_apply, stdRep_apply_apply,
    permutationGL_coe, Matrix.permMatrix_mulVec, Fin.snoc_eq_cons_rotate]
  funext i
  simp

end GLCoefficientSystem

end Standard

end TauCeti
