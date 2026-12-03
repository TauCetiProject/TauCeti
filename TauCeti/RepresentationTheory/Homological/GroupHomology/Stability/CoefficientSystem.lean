/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Rep.Res
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Normalizer
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Stable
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
into `ρ_(n+2)` differ by `s_(n+2)`; this morphism is `TauCeti.GLCoefficientSystem.toShift`.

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
* `TauCeti.GLCoefficientSystem.const`, `TauCeti.GLCoefficientSystem.standard`: the constant and
  the standard systems.
* `TauCeti.standardRep`: the standard representation `TauCeti.stdRep` of `GL (Fin n) R` on column
  vectors, as an integral representation.

## Main results

* `TauCeti.GLCoefficientSystem.isCentral_iff_map_toShiftApp`: `ρ` is central if and only if the
  maps `τ_n` commute with the structure maps of `ρ` and `Σρ`.
* `TauCeti.GLCoefficientSystem.isStronglyCentral_const`,
  `TauCeti.GLCoefficientSystem.isStronglyCentral_standard`: the constant and standard systems are
  strongly central.
* `TauCeti.GLCoefficientSystem.standard_toShiftApp_hom_apply`: for the standard system,
  `τ_n v = (0; v)`.
* `TauCeti.permutationGL_finRotate_mul_stabilizeGL`: `c_(n+1) diag(g, 1) = diag(1, g) c_(n+1)`.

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

section Matrices

variable (R : Type u) [Ring R]

/-- The cyclic permutation matrix `c_(n+1)`, sending the basis vector `e_i` to `e_(i+1)` and the
last one to the first, conjugates the stabilization `diag(g, 1)` to the lower inclusion
`diag(1, g)`. -/
theorem permutationGL_finRotate_mul_stabilizeGL (n : ℕ) (g : GL (Fin n) R) :
    permutationGL (finRotate (n + 1)) * stabilizeGL R (Nat.le_succ n) g =
      (Fin.succEmb n).extendGL R g * permutationGL (finRotate (n + 1)) := by
  rw [← mul_inv_eq_iff_eq_mul, permutationGL_mul_mul_inv, ← Function.Embedding.extendGL_castLEEmb]
  rw [← MulEquiv.coe_toMonoidHom, ← Function.Embedding.extendGL_toEmbedding,
    Function.Embedding.extendGL_extendGL]
  congr 2
  ext i
  simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
  rw [coe_finRotate_of_ne_last (by simp [Fin.ext_iff]; omega)]
  simp

/-- The stabilization `g ↦ diag(g, 1)` commutes with the lower inclusion `g ↦ diag(1, g)`: both
composites send `g` to `diag(1, g, 1)`. -/
theorem stabilizeGL_extendGL_succEmb (n : ℕ) (g : GL (Fin n) R) :
    stabilizeGL R (Nat.le_succ (n + 1)) ((Fin.succEmb n).extendGL R g) =
      (Fin.succEmb (n + 1)).extendGL R (stabilizeGL R (Nat.le_succ n) g) := by
  rw [← Function.Embedding.extendGL_castLEEmb, ← Function.Embedding.extendGL_castLEEmb,
    Function.Embedding.extendGL_extendGL, Function.Embedding.extendGL_extendGL]
  congr 1

/-- The stabilization of the cyclic permutation matrix `c_(n+1)` is `c_(n+2) s_(n+2)`, where
`s_(n+2)` exchanges the last two coordinates. -/
theorem stabilizeGL_permutationGL_finRotate (n : ℕ) :
    stabilizeGL R (Nat.le_succ (n + 1)) (permutationGL (finRotate (n + 1))) =
      permutationGL (finRotate (n + 2)) *
        permutationGL (Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1))) := by
  rw [← map_mul]
  ext i j
  simp only [coe_stabilizeGL_apply, permutationGL_coe, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
    Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq, Equiv.Perm.inv_eq_iff_eq,
    Equiv.Perm.mul_apply, Matrix.one_apply, Fin.ext_iff, coe_finRotate, Equiv.swap_apply_def,
    Fin.val_last, Fin.val_castSucc]
  split_ifs <;> simp_all <;> omega

end Matrices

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

/-- For a constant system, `τ_n` is the identity. -/
@[simp]
theorem const_toShiftApp_hom_apply (A : Type w) [AddCommGroup A] (n : ℕ) (x : A) :
    ((const R A).toShiftApp n).hom x = x := (rfl)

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
    simp only [Representation.restrictScalars_apply, stdRep_apply_apply]
    funext i
    induction i using Fin.lastCases <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, coe_stabilizeGL_apply,
        Matrix.one_apply, (Fin.castSucc_injective _).extend_apply, Function.extend_apply']

namespace GLCoefficientSystem

/-- The standard system is strongly central: the image of `Rⁿ` in `Rⁿ⁺²` consists of vectors whose
last two coordinates vanish, which `s_(n+2)` and `e_(n+1,n+2)` fix. -/
theorem isStronglyCentral_standard : (standard R).IsStronglyCentral where
  permutationGL_swap_apply_map_map n v := by
    simp only [Representation.restrictScalars_apply, stdRep_apply_apply, permutationGL_coe,
      Equiv.swap_inv, Matrix.permMatrix_mulVec]
    funext i
    induction i using Fin.lastCases with
    | last => simp [(Fin.castSucc_injective _).extend_apply, Function.extend_apply']
    | cast i => induction i using Fin.lastCases with
      | last => simp [(Fin.castSucc_injective _).extend_apply, Function.extend_apply']
      | cast i => simp [Equiv.swap_apply_of_ne_of_ne, (Fin.castSucc_injective _).extend_apply]
  transvectionUnit_apply_map_map n v := by
    simp only [Representation.restrictScalars_apply, stdRep_apply_apply, coe_transvectionUnit]
    simp [Matrix.transvection, Matrix.add_mulVec, Matrix.single_mulVec, Function.extend_apply']

/-- For the standard system, `τ_n v = (0; v)`. -/
theorem standard_toShiftApp_hom_apply {n : ℕ} (v : Fin n → R) :
    ((standard R).toShiftApp n).hom v = Fin.cons 0 v := by
  rw [toShiftApp_hom_apply]
  simp only [Representation.restrictScalars_apply, stdRep_apply_apply, permutationGL_coe,
    Matrix.permMatrix_mulVec]
  funext i
  induction i using Fin.cases with
  | zero =>
    have : (finRotate (n + 1))⁻¹ 0 = Fin.last n := by
      rw [Equiv.Perm.inv_eq_iff_eq, finRotate_last]
    rw [Function.comp_apply, this]
    simp [Function.extend_apply']
  | succ i =>
    have : (finRotate (n + 1))⁻¹ i.succ = i.castSucc := by
      rw [Equiv.Perm.inv_eq_iff_eq, Fin.ext_iff, coe_finRotate_of_ne_last (Fin.castSucc_ne_last i)]
      simp
    rw [Function.comp_apply, this]
    simp [(Fin.castSucc_injective _).extend_apply]

end GLCoefficientSystem

end Standard

end TauCeti
