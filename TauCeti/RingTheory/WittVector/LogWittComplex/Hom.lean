/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Category.Basic
public import TauCeti.RingTheory.WittVector.LogWittComplex.Basic

/-!
# Morphisms of logarithmic Witt complexes

A morphism of logarithmic Witt complexes over a prelog ring `α : M →* R` is a family of morphisms
of differential graded rings which commutes with the restriction maps, the Frobenius, the
Verschiebung and the structure maps from `W_n(R)` and `M`. Logarithmic Witt complexes over `α` form
a category.

A morphism of prelog rings `(R, M) → (R', M')` turns a logarithmic Witt complex over `(R', M')`
into one over `(R, M)`, with the same underlying tower. This is functorial in the complex.

## Main definitions

* `TauCeti.LogWittComplex.Hom`: morphisms, with `Hom.id` and `Hom.comp`, and the category
  `TauCeti.LogWittComplex.instCategory`.
* `TauCeti.LogWittComplex.comap` and `TauCeti.LogWittComplex.Hom.comap`: change of the prelog ring,
  for complexes and for their morphisms.

## References

* L. Hesselholt and I. Madsen, *On the K-theory of local fields*, Ann. of Math. **158** (2003),
  1–113, §3.2.
-/

public section

open TruncatedWittVector

namespace TauCeti

namespace LogWittComplex

universe w₄ w₃ w₂ w₁ w v u

variable {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] {M : Type v} [Monoid M]
  {α : M →* R}

/-- A morphism of logarithmic Witt complexes: morphisms of differential graded rings at every level
which commute with all the structure maps. -/
structure Hom (E : LogWittComplex.{w₁} p α) (E' : LogWittComplex.{w₂} p α) where
  /-- The morphism of differential graded rings at level `n`. -/
  toDGAlgHom (n : ℕ) : DGAlgHom (E.isDGAlgebra n) (E'.isDGAlgebra n)
  /-- A morphism commutes with restriction. -/
  map_res (n : ℕ) (x : E.carrier (n + 1)) :
    toDGAlgHom n (E.res n x) = E'.res n (toDGAlgHom (n + 1) x)
  /-- A morphism commutes with the Frobenius. -/
  map_frob (n : ℕ) (x : E.carrier (n + 1)) :
    toDGAlgHom n (E.frob n x) = E'.frob n (toDGAlgHom (n + 1) x)
  /-- A morphism commutes with the Verschiebung. -/
  map_ver (n : ℕ) (x : E.carrier n) :
    toDGAlgHom (n + 1) (E.ver n x) = E'.ver n (toDGAlgHom n x)
  /-- A morphism commutes with the structure maps from Witt vectors. -/
  map_witt (n : ℕ) (a : TruncatedWittVector p n R) : toDGAlgHom n (E.witt n a) = E'.witt n a
  /-- A morphism commutes with logarithmic differentials. -/
  map_dlog (n : ℕ) (m : Additive M) : toDGAlgHom n (E.dlog n m) = E'.dlog n m

namespace Hom

variable {E : LogWittComplex.{w₁} p α} {E' : LogWittComplex.{w₂} p α}
  {E'' : LogWittComplex.{w₃} p α}

attribute [simp] map_res map_frob map_ver map_witt map_dlog

/-- A morphism `E → E'` sends the form `dλ(a)` of `E` to the form `dλ(a)` of `E'`. -/
@[simp]
theorem map_d_witt (φ : Hom E E') (n : ℕ) (a : TruncatedWittVector p n R) :
    φ.toDGAlgHom n (E.d n (E.witt n a)) = E'.d n (E'.witt n a) := by
  rw [← DGAlgHom.map_d, map_witt]

/-- Two morphisms are equal if they agree at every level. -/
@[ext]
theorem ext {φ ψ : Hom E E'} (h : ∀ n x, φ.toDGAlgHom n x = ψ.toDGAlgHom n x) : φ = ψ := by
  cases φ
  cases ψ
  congr 1
  exact funext fun n ↦ DGAlgHom.ext (h n)

variable (E) in
/-- The identity morphism. -/
protected def id : Hom E E where
  toDGAlgHom n := DGAlgHom.id (E.isDGAlgebra n)
  map_res _ _ := by simp
  map_frob _ _ := by simp
  map_ver _ _ := by simp
  map_witt _ _ := by simp
  map_dlog _ _ := by simp

@[simp]
theorem id_toDGAlgHom (n : ℕ) : (Hom.id E).toDGAlgHom n = DGAlgHom.id (E.isDGAlgebra n) := (rfl)

/-- The composite of two morphisms. -/
def comp (ψ : Hom E' E'') (φ : Hom E E') : Hom E E'' where
  toDGAlgHom n := (ψ.toDGAlgHom n).comp (φ.toDGAlgHom n)
  map_res _ _ := by simp
  map_frob _ _ := by simp
  map_ver _ _ := by simp
  map_witt _ _ := by simp
  map_dlog _ _ := by simp

@[simp]
theorem comp_toDGAlgHom (ψ : Hom E' E'') (φ : Hom E E') (n : ℕ) :
    (ψ.comp φ).toDGAlgHom n = (ψ.toDGAlgHom n).comp (φ.toDGAlgHom n) := (rfl)

/-- The identity is a left unit for composition. -/
@[simp]
theorem id_comp (φ : Hom E E') : (Hom.id E').comp φ = φ := ext fun _ _ ↦ by simp

/-- The identity is a right unit for composition. -/
@[simp]
theorem comp_id (φ : Hom E E') : φ.comp (Hom.id E) = φ := ext fun _ _ ↦ by simp

/-- Composition of morphisms is associative. -/
@[simp]
theorem comp_assoc {E''' : LogWittComplex.{w₄} p α} (χ : Hom E'' E''') (ψ : Hom E' E'')
    (φ : Hom E E') : (χ.comp ψ).comp φ = χ.comp (ψ.comp φ) := ext fun _ _ ↦ by simp

end Hom

open CategoryTheory

/-- The category of logarithmic Witt complexes over a prelog ring. -/
instance instCategory : Category (LogWittComplex.{w} p α) where
  Hom := Hom
  id := Hom.id
  comp φ ψ := ψ.comp φ
  id_comp := Hom.comp_id
  comp_id := Hom.id_comp
  assoc φ ψ χ := (Hom.comp_assoc χ ψ φ).symm

@[simp]
theorem id_toDGAlgHom (E : LogWittComplex.{w} p α) (n : ℕ) :
    Hom.toDGAlgHom (𝟙 E) n = DGAlgHom.id (E.isDGAlgebra n) := (rfl)

@[simp]
theorem comp_toDGAlgHom {E E' E'' : LogWittComplex.{w} p α} (φ : E ⟶ E') (ψ : E' ⟶ E'') (n : ℕ) :
    Hom.toDGAlgHom (φ ≫ ψ) n = (Hom.toDGAlgHom ψ n).comp (Hom.toDGAlgHom φ n) := (rfl)

/-- Two morphisms in the category of logarithmic Witt complexes are equal if they agree at every
level. -/
@[ext]
theorem hom_ext {E E' : LogWittComplex.{w} p α} {φ ψ : E ⟶ E'}
    (h : ∀ n x, Hom.toDGAlgHom φ n x = Hom.toDGAlgHom ψ n x) : φ = ψ :=
  Hom.ext h

/-! ### Change of the prelog ring -/

section Comap

variable {S : Type*} [CommRing S] {N : Type*} [Monoid N] {β : N →* S}

/-- A morphism `(f, g)` of prelog rings from `α : M →* R` to `β : N →* S` turns a logarithmic Witt
complex over `β` into one over `α` with the same underlying tower. The body is exposed, and
reducible in implicit arguments, because elements of the two towers are identified. -/
@[expose, implicit_reducible]
noncomputable def comap (f : R →+* S) (g : M →* N) (h : ∀ m, f (α m) = β (g m))
    (E : LogWittComplex.{w} p β) : LogWittComplex.{w} p α where
  carrier := E.carrier
  grading := E.grading
  grading_of_neg := E.grading_of_neg
  mul_comm_of_mem := E.mul_comm_of_mem
  d := E.d
  isDGAlgebra := E.isDGAlgebra
  res := E.res
  frob := E.frob
  ver := E.ver
  ver_mem := E.ver_mem
  witt n := (E.witt n).comp (map n f)
  witt_mem _ _ := by simp
  dlog n := (E.dlog n).comp (MonoidHom.toAdditive g)
  dlog_mem _ _ := by simp
  d_dlog _ _ := by simp
  d_witt_teichmuller n m := by simp [h, E.d_witt_teichmuller]
  res_witt _ _ := by simp
  res_dlog _ _ := by simp
  res_frob := E.res_frob
  res_ver := E.res_ver
  frob_witt _ _ := by simp
  frob_dlog _ _ := by simp
  frob_d_witt_teichmuller _ _ := by simp
  ver_witt _ _ := by simp
  ver_mul_frob := E.ver_mul_frob
  frob_ver := E.frob_ver
  frob_d_ver := E.frob_d_ver

variable (f : R →+* S) (g : M →* N) (h : ∀ m, f (α m) = β (g m))

/-- The structure map of `comap` is that of `E` composed with `W_n(f)`. -/
@[simp]
theorem comap_witt (E : LogWittComplex.{w} p β) (n : ℕ) (a : TruncatedWittVector p n R) :
    (E.comap f g h).witt n a = E.witt n (map n f a) := (rfl)

/-- The logarithmic differential of `comap` is that of `E` composed with `g`. -/
@[simp]
theorem comap_dlog (E : LogWittComplex.{w} p β) (n : ℕ) (m : Additive M) :
    (E.comap f g h).dlog n m = E.dlog n (.ofMul (g m.toMul)) := (rfl)

/-- The homogeneous pieces of `comap` are those of `E`. -/
@[simp]
theorem comap_grading (E : LogWittComplex.{w} p β) (n : ℕ) :
    (E.comap f g h).grading n = E.grading n := (rfl)

/-- The differential of `comap` is that of `E`. -/
@[simp]
theorem comap_d (E : LogWittComplex.{w} p β) (n : ℕ) (x : E.carrier n) :
    (E.comap f g h).d n x = E.d n x := (rfl)

/-- The restriction of `comap` is that of `E`. -/
@[simp]
theorem comap_res (E : LogWittComplex.{w} p β) (n : ℕ) (x : E.carrier (n + 1)) :
    (E.comap f g h).res n x = E.res n x := (rfl)

/-- The Frobenius of `comap` is that of `E`. -/
@[simp]
theorem comap_frob (E : LogWittComplex.{w} p β) (n : ℕ) (x : E.carrier (n + 1)) :
    (E.comap f g h).frob n x = E.frob n x := (rfl)

/-- The Verschiebung of `comap` is that of `E`. -/
@[simp]
theorem comap_ver (E : LogWittComplex.{w} p β) (n : ℕ) (x : E.carrier n) :
    (E.comap f g h).ver n x = E.ver n x := (rfl)

namespace Hom

variable {E : LogWittComplex.{w₁} p β} {E' : LogWittComplex.{w₂} p β}
  {E'' : LogWittComplex.{w₃} p β}

/-- A morphism of logarithmic Witt complexes over `β`, viewed as a morphism of complexes over `α`
by change of the prelog ring. The underlying maps are the same. -/
def comap (φ : Hom E E') : Hom (E.comap f g h) (E'.comap f g h) where
  toDGAlgHom := φ.toDGAlgHom
  map_res := φ.map_res
  map_frob := φ.map_frob
  map_ver := φ.map_ver
  map_witt _ _ := by simp
  map_dlog _ _ := by simp

/-- The maps underlying `φ.comap f g h` are those of `φ`. -/
@[simp]
theorem comap_toDGAlgHom (φ : Hom E E') (n : ℕ) :
    (φ.comap f g h).toDGAlgHom n = φ.toDGAlgHom n := (rfl)

/-- Change of the prelog ring preserves identities. -/
@[simp]
theorem comap_id : (Hom.id E).comap f g h = Hom.id (E.comap f g h) := (rfl)

/-- Change of the prelog ring preserves composition. -/
@[simp]
theorem comap_comp (ψ : Hom E' E'') (φ : Hom E E') :
    (ψ.comp φ).comap f g h = (ψ.comap f g h).comp (φ.comap f g h) := (rfl)

end Hom

end Comap

end LogWittComplex

end TauCeti
