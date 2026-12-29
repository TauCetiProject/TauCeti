/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.Representation.HomDifferential
public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
public import Mathlib.CategoryTheory.PathCategory.MorphismProperty

/-!
# Representation spaces of a quiver

For a quiver `Q` and a family `V` of `k`-modules indexed by its vertices, the *representation
space* `E_V = Π_(e : a ⟶ b) Hom(V a, V b)` (a direct sum when there are finitely many arrows) is
the space of all ways of making `V` into a
representation of `Q`: a point `x ∈ E_V` assigns a linear map `x e : V a → V b` to each arrow
`e : a ⟶ b`. The group `G_V = Πᵢ GL(V i)` acts linearly on `E_V` by changing the bases of the
vertex spaces, `(g • x) e = g b ∘ x e ∘ (g a)⁻¹`.

This is the setting of Lusztig's geometric construction of canonical bases and of the geometric
realization of KLR algebras: the `G_V`-orbits on `E_V` are the isomorphism classes of
representations of `Q` with underlying spaces `V`, and the nilpotent representations form a
`G_V`-stable locus cut out by polynomial equations.

## Main definitions

* `TauCeti.RepresentationSpace k V`: the representation space `E_V`, a `k`-module.
* The linear action of `G_V = ∀ i, GeneralLinearGroup k (V i)` on `E_V`
  (`TauCeti.RepresentationSpace.smul_apply`).
* `TauCeti.RepresentationSpace.congr`: an isomorphism `V ≃ W` of vertex families induces
  `E_V ≃ E_W`, equivariantly for the induced isomorphism `G_V ≃* G_W`.
* `TauCeti.RepresentationSpace.toQuiverRep`: the representation `TauCeti.QuiverRep k Q` of a point,
  and conversely `TauCeti.QuiverRep.toRepresentationSpace`: the point of a representation on its
  own vertex spaces, with `TauCeti.QuiverRep.toRepresentationSpaceIso` recovering the
  representation.
* `TauCeti.RepresentationSpace.pathMap`: the action of a path, and
  `TauCeti.RepresentationSpace.nilpotentLocus`: the points on which all long enough paths act by
  zero.

## Main results

* `TauCeti.RepresentationSpace.finrank_eq`: for a finite quiver and finite free vertex modules,
  `E_V` is finite and free, of rank `Σ_(a, b) #(a ⟶ b) · dim V a · dim V b`.
* `TauCeti.RepresentationSpace.eulerForm_eq_finrank_end_sub_finrank`: for a finite quiver and
  finite-dimensional `V` of dimension vector `ν`, `dim G_V − dim E_V = ⟨ν, ν⟩`, the Euler form.
* `TauCeti.RepresentationSpace.mem_orbit_iff_nonempty_iso`: two points lie in the same
  `G_V`-orbit exactly when the representations they define are isomorphic; by
  `TauCeti.RepresentationSpace.exists_nonempty_toQuiverRep_iso`, every representation on vertex
  spaces isomorphic to the `V i` arises from a point.
* `TauCeti.RepresentationSpace.smul_mem_nilpotentLocus_iff`: the nilpotent locus is `G_V`-stable;
  `TauCeti.RepresentationSpace.smul_mem_nilpotentLocus`: it is a cone, since the path action is
  homogeneous (`TauCeti.RepresentationSpace.pathMap_smul'`).
* `TauCeti.RepresentationSpace.mem_nilpotentLocus_iff_forall_length_eq`: over a field, with
  finitely many vertices and `n = Σᵢ dim V i`, a point is nilpotent exactly when every path of
  length `n` acts by zero. Each map `x ↦ x.pathMap p` composes `n` coordinates of `x`, so these
  are homogeneous polynomial equations of degree `n` for the nilpotent locus;
  `TauCeti.RepresentationSpace.mem_nilpotentLocus_iff_forall_le_length` bounds the nilpotency
  index by `n`.

## References

* O. Schiffmann, *Lectures on canonical and crystal bases of Hall algebras*, arXiv:0910.4460,
  §1.1 (Lemma 1.2 for the dimension count).
* G. Lusztig, *Quivers, perverse sheaves, and quantized enveloping algebras*, J. Amer. Math. Soc. 4
  (1991), §1.
-/

public section

namespace TauCeti

open CategoryTheory LinearMap Module

universe u v w t t' t''

/-- The **representation space** `E_V = Π_(e : a ⟶ b) Hom(V a, V b)` of a quiver `Q` on a family
`V` of `k`-modules indexed by its vertices: a point assigns a linear map `V a → V b` to every arrow
`a ⟶ b`, that is, it makes `V` into a representation of `Q`. -/
-- The body is exposed so that points can be applied to arrows in other modules.
@[expose]
def RepresentationSpace (k : Type u) {Q : Type v} [CommRing k] [Quiver.{w} Q] (V : Q → Type t)
    [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] :=
  ∀ a b : Q, (a ⟶ b) → (V a →ₗ[k] V b)

namespace RepresentationSpace

variable {k : Type u} {Q : Type v} [CommRing k] [Quiver.{w} Q]
variable {V : Q → Type t} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]

instance : AddCommGroup (RepresentationSpace k V) :=
  inferInstanceAs (AddCommGroup (∀ a b : Q, (a ⟶ b) → (V a →ₗ[k] V b)))

instance : Module k (RepresentationSpace k V) :=
  inferInstanceAs (Module k (∀ a b : Q, (a ⟶ b) → (V a →ₗ[k] V b)))

/-- Two points of the representation space agree when they agree on every arrow. -/
@[ext]
theorem ext {x y : RepresentationSpace k V} (h : ∀ (a b : Q) (e : a ⟶ b), x a b e = y a b e) :
    x = y :=
  funext fun a ↦ funext fun b ↦ funext (h a b)

@[simp]
theorem zero_apply {a b : Q} (e : a ⟶ b) : (0 : RepresentationSpace k V) a b e = 0 := (rfl)

@[simp]
theorem add_apply (x y : RepresentationSpace k V) {a b : Q} (e : a ⟶ b) :
    (x + y) a b e = x a b e + y a b e := (rfl)

@[simp]
theorem neg_apply (x : RepresentationSpace k V) {a b : Q} (e : a ⟶ b) :
    (-x) a b e = -x a b e := (rfl)

@[simp]
theorem sub_apply (x y : RepresentationSpace k V) {a b : Q} (e : a ⟶ b) :
    (x - y) a b e = x a b e - y a b e := (rfl)

/-- Scalar multiplication by `c : k` acts on each arrow. -/
@[simp]
theorem smul_apply' (c : k) (x : RepresentationSpace k V) {a b : Q} (e : a ⟶ b) :
    (c • x) a b e = c • x a b e := (rfl)

/-! ### The action of `G_V` -/

section Action

open LinearMap.GeneralLinearGroup

/-- The group `G_V = Πᵢ GL(V i)` acts on the representation space by base change at the vertices:
`(g • x) e = g b ∘ x e ∘ (g a)⁻¹` for an arrow `e : a ⟶ b`. -/
instance : SMul (∀ i, GeneralLinearGroup k (V i)) (RepresentationSpace k V) where
  smul g x a b e := (g b : V b →ₗ[k] V b) ∘ₗ x a b e ∘ₗ (↑(g a)⁻¹ : V a →ₗ[k] V a)

/-- The action of `G_V` on an arrow: conjugation by the vertex automorphisms at its two ends. -/
@[simp]
theorem smul_apply (g : ∀ i, GeneralLinearGroup k (V i)) (x : RepresentationSpace k V)
    {a b : Q} (e : a ⟶ b) :
    (g • x) a b e = (g b : V b →ₗ[k] V b) ∘ₗ x a b e ∘ₗ (↑(g a)⁻¹ : V a →ₗ[k] V a) := (rfl)

instance : DistribMulAction (∀ i, GeneralLinearGroup k (V i)) (RepresentationSpace k V) where
  one_smul x := by
    ext a b e v
    simp
  mul_smul g h x := by
    ext a b e v
    simp [mul_inv_rev]
  smul_zero g := by
    ext a b e v
    simp
  smul_add g x y := by
    ext a b e v
    simp

/-- The action of `G_V` intertwines the two representations: `(g • x) e ∘ g a = g b ∘ x e`. -/
theorem smul_apply_comp (g : ∀ i, GeneralLinearGroup k (V i)) (x : RepresentationSpace k V)
    {a b : Q} (e : a ⟶ b) :
    (g • x) a b e ∘ₗ (g a : V a →ₗ[k] V a) = (g b : V b →ₗ[k] V b) ∘ₗ x a b e := by
  ext v
  simp [← mul_apply_eq_comp]

/-- `g` carries `x` to `y` exactly when it intertwines them: `y e ∘ g a = g b ∘ x e` on every
arrow `e : a ⟶ b`. -/
theorem smul_eq_iff {g : ∀ i, GeneralLinearGroup k (V i)} {x y : RepresentationSpace k V} :
    g • x = y ↔ ∀ (a b : Q) (e : a ⟶ b),
      y a b e ∘ₗ (g a : V a →ₗ[k] V a) = (g b : V b →ₗ[k] V b) ∘ₗ x a b e := by
  refine ⟨fun h a b e ↦ h ▸ smul_apply_comp g x e, fun h ↦ ?_⟩
  ext a b e v
  have hv := LinearMap.congr_fun (h a b e) ((↑(g a)⁻¹ : V a →ₗ[k] V a) v)
  simp only [LinearMap.comp_apply] at hv
  simp [← hv, ← mul_apply_eq_comp]

/-- The action of `G_V` on the representation space is `k`-linear. -/
instance : SMulCommClass k (∀ i, GeneralLinearGroup k (V i)) (RepresentationSpace k V) where
  smul_comm c g x := by
    ext a b e v
    simp

end Action

/-! ### Transport along isomorphisms of vertex families -/

section Congr

variable {W : Q → Type t'} [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]

/-- An isomorphism `φ : V ≃ W` of vertex families induces an isomorphism of representation
spaces, `x ↦ (e ↦ φ b ∘ x e ∘ (φ a)⁻¹)` for an arrow `e : a ⟶ b`. -/
def congr (φ : ∀ i, V i ≃ₗ[k] W i) : RepresentationSpace k V ≃ₗ[k] RepresentationSpace k W :=
  LinearEquiv.piCongrRight fun a ↦ LinearEquiv.piCongrRight fun b ↦
    LinearEquiv.piCongrRight fun _ ↦ (φ a).arrowCongr (φ b)

@[simp]
theorem congr_apply (φ : ∀ i, V i ≃ₗ[k] W i) (x : RepresentationSpace k V) {a b : Q}
    (e : a ⟶ b) :
    congr φ x a b e = (φ b).toLinearMap ∘ₗ x a b e ∘ₗ (φ a).symm.toLinearMap := (rfl)

@[simp]
theorem congr_symm (φ : ∀ i, V i ≃ₗ[k] W i) : (congr φ).symm = congr fun i ↦ (φ i).symm := (rfl)

/-- Transport along the identity of `V` is the identity of `E_V`. -/
@[simp]
theorem congr_refl : congr (fun i ↦ LinearEquiv.refl k (V i)) = LinearEquiv.refl k _ := by
  ext x a b e v
  rfl

/-- The composite of two transports is the transport along the composite of the isomorphisms of
vertex families. -/
@[simp]
theorem congr_trans {X : Q → Type t''} [∀ i, AddCommGroup (X i)] [∀ i, Module k (X i)]
    (φ : ∀ i, V i ≃ₗ[k] W i) (ψ : ∀ i, W i ≃ₗ[k] X i) :
    (congr φ).trans (congr ψ) = congr fun i ↦ (φ i).trans (ψ i) := by
  ext x a b e v
  rfl

/-- The isomorphism of representation spaces induced by `V ≃ W` is equivariant for the induced
isomorphism of groups `G_V ≃* G_W`. -/
theorem congr_smul (φ : ∀ i, V i ≃ₗ[k] W i) (g : ∀ i, GeneralLinearGroup k (V i))
    (x : RepresentationSpace k V) :
    congr φ (g • x) =
      (MulEquiv.piCongrRight fun i ↦ GeneralLinearGroup.congrLinearEquiv (φ i)) g • congr φ x := by
  refine (smul_eq_iff.2 fun a b e ↦ ?_).symm
  ext v
  simp [← mul_apply_eq_comp]

open LinearMap.GeneralLinearGroup in
/-- The action of `g ∈ G_V` is the transport along the vertex automorphisms `g i`. -/
theorem smul_eq_congr (g : ∀ i, GeneralLinearGroup k (V i)) (x : RepresentationSpace k V) :
    g • x = congr (fun i ↦ toLinearEquiv (g i)) x := (rfl)

end Congr

/-! ### The action of paths -/

section Path

/-- The linear map `V a → V b` by which a point of the representation space acts along a path
`a ⟶ ⋯ ⟶ b`: the composite of its values on the arrows of the path. -/
def pathMap (x : RepresentationSpace k V) {a : Q} : ∀ {b : Q}, Quiver.Path a b → (V a →ₗ[k] V b)
  | _, .nil => LinearMap.id
  | _, .cons p e => x _ _ e ∘ₗ pathMap x p

@[simp]
theorem pathMap_nil (x : RepresentationSpace k V) (a : Q) :
    x.pathMap (Quiver.Path.nil : Quiver.Path a a) = LinearMap.id := (rfl)

@[simp]
theorem pathMap_cons (x : RepresentationSpace k V) {a b c : Q} (p : Quiver.Path a b)
    (e : b ⟶ c) : x.pathMap (p.cons e) = x b c e ∘ₗ x.pathMap p := (rfl)

@[simp]
theorem pathMap_toPath (x : RepresentationSpace k V) {a b : Q} (e : a ⟶ b) :
    x.pathMap e.toPath = x a b e := (rfl)

@[simp]
theorem pathMap_comp (x : RepresentationSpace k V) {a b c : Q} (p : Quiver.Path a b)
    (q : Quiver.Path b c) : x.pathMap (p.comp q) = x.pathMap q ∘ₗ x.pathMap p := by
  induction q with
  | nil => rfl
  | cons q e ih => simp [Quiver.Path.comp_cons, ih, LinearMap.comp_assoc]

/-- Along a path, the action of the scalar multiple `c • x` is `c ^ p.length` times that of `x`:
the path action is homogeneous of degree the length of the path. -/
@[simp]
theorem pathMap_smul' (c : k) (x : RepresentationSpace k V) {a b : Q} (p : Quiver.Path a b) :
    (c • x).pathMap p = c ^ p.length • x.pathMap p := by
  induction p with
  | nil => simp
  | cons p e ih =>
    rw [pathMap_cons, pathMap_cons, ih, smul_apply', LinearMap.smul_comp, LinearMap.comp_smul,
      smul_smul, Quiver.Path.length_cons, pow_succ']

variable {W : Q → Type t'} [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]

/-- Linear maps intertwining two points on every arrow intertwine them on every path. -/
theorem pathMap_comp_eq_comp_pathMap {x : RepresentationSpace k V} {y : RepresentationSpace k W}
    (f : ∀ i, V i →ₗ[k] W i) (h : ∀ (a b : Q) (e : a ⟶ b), y a b e ∘ₗ f a = f b ∘ₗ x a b e)
    {a b : Q} (p : Quiver.Path a b) : y.pathMap p ∘ₗ f a = f b ∘ₗ x.pathMap p := by
  induction p with
  | nil => rfl
  | cons p e ih =>
    rw [pathMap_cons, pathMap_cons, LinearMap.comp_assoc, ih, ← LinearMap.comp_assoc, h,
      LinearMap.comp_assoc]

/-- Along a path, the action of the transport `congr φ x` is that of `x` conjugated by `φ` at the
two ends. -/
@[simp]
theorem pathMap_congr (φ : ∀ i, V i ≃ₗ[k] W i) (x : RepresentationSpace k V) {a b : Q}
    (p : Quiver.Path a b) :
    (congr φ x).pathMap p = (φ b).toLinearMap ∘ₗ x.pathMap p ∘ₗ (φ a).symm.toLinearMap := by
  rw [← LinearMap.comp_assoc, ← pathMap_comp_eq_comp_pathMap (y := congr φ x)
    (fun i ↦ (φ i).toLinearMap) (fun a b e ↦ by ext v; simp) p]
  ext v
  simp

/-- Along a path, the action of `g • x` is that of `x` conjugated by `g` at the two ends. -/
@[simp]
theorem pathMap_smul (g : ∀ i, GeneralLinearGroup k (V i)) (x : RepresentationSpace k V)
    {a b : Q} (p : Quiver.Path a b) :
    (g • x).pathMap p = (g b : V b →ₗ[k] V b) ∘ₗ x.pathMap p ∘ₗ (↑(g a)⁻¹ : V a →ₗ[k] V a) := by
  rw [smul_eq_congr, pathMap_congr]
  -- `toLinearEquiv (g i)` and its inverse have underlying linear maps `g i` and `(g i)⁻¹`.
  rfl

end Path

/-! ### The representation defined by a point -/

section QuiverRep

/-- The representation of `Q` defined by a point `x` of the representation space: the module `V i`
at each vertex `i` and the linear map `x e` along each arrow `e`. -/
-- The body is exposed: statements about the representation read its vertex spaces as the `V i`.
@[expose]
noncomputable def toQuiverRep (x : RepresentationSpace k V) : QuiverRep k Q :=
  Paths.lift
    { obj := fun i ↦ ModuleCat.of k (V i)
      map := fun {a b} e ↦ ModuleCat.ofHom (x a b e) }

@[simp]
theorem toQuiverRep_obj (x : RepresentationSpace k V) (i : Q) :
    x.toQuiverRep.obj i = ModuleCat.of k (V i) := (rfl)

/-- Along a path, the representation of a point acts by the path action of the point. -/
@[simp]
theorem toQuiverRep_map (x : RepresentationSpace k V) {a b : Q} (p : Quiver.Path a b) :
    x.toQuiverRep.map p = ModuleCat.ofHom (x.pathMap p) := by
  induction p with
  | nil => rfl
  | cons p e ih =>
    -- `Paths.lift_cons` and `ModuleCat.ofHom_comp` both hold by `rfl`.
    exact congrArg (· ≫ ModuleCat.ofHom (x _ _ e)) ih

/-- The path action of a point is the action of paths in the representation it defines. -/
@[simp]
theorem mapₗ_toQuiverRep (x : RepresentationSpace k V) {a b : Q} (p : Quiver.Path a b) :
    QuiverRep.mapₗ k Q x.toQuiverRep p = x.pathMap p :=
  congrArg ModuleCat.Hom.hom (toQuiverRep_map x p)

variable {W : Q → Type t} [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]

/-- A family of linear maps `f i : V i → W i` intertwining two points `x ∈ E_V` and `y ∈ E_W` is a
morphism between the representations they define. -/
noncomputable def toQuiverRepHom {x : RepresentationSpace k V} {y : RepresentationSpace k W}
    (f : ∀ i, V i →ₗ[k] W i) (h : ∀ (a b : Q) (e : a ⟶ b), y a b e ∘ₗ f a = f b ∘ₗ x a b e) :
    x.toQuiverRep ⟶ y.toQuiverRep :=
  Paths.liftNatTrans (fun i ↦ ModuleCat.ofHom (f i)) fun e ↦ by
    rw [toQuiverRep_map, toQuiverRep_map]
    exact ModuleCat.hom_ext (h _ _ e).symm

@[simp]
theorem toQuiverRepHom_app {x : RepresentationSpace k V} {y : RepresentationSpace k W}
    (f : ∀ i, V i →ₗ[k] W i) (h : ∀ (a b : Q) (e : a ⟶ b), y a b e ∘ₗ f a = f b ∘ₗ x a b e)
    (i : Q) : (toQuiverRepHom f h).app i = ModuleCat.ofHom (f i) := (rfl)

/-- The vertex components of a morphism between the representations defined by two points
intertwine the two points. -/
theorem toQuiverRep_naturality {x : RepresentationSpace k V} {y : RepresentationSpace k W}
    (f : x.toQuiverRep ⟶ y.toQuiverRep) {a b : Q} (e : a ⟶ b) :
    y a b e ∘ₗ (f.app a).hom = (f.app b).hom ∘ₗ x a b e := by
  have hf := congrArg ModuleCat.Hom.hom (f.naturality e.toPath)
  rw [toQuiverRep_map, toQuiverRep_map] at hf
  exact hf.symm

/-- A family of linear equivalences `φ i : V i ≃ W i` intertwining two points `x ∈ E_V` and
`y ∈ E_W` is an isomorphism between the representations they define. -/
noncomputable def toQuiverRepIso {x : RepresentationSpace k V} {y : RepresentationSpace k W}
    (φ : ∀ i, V i ≃ₗ[k] W i)
    (h : ∀ (a b : Q) (e : a ⟶ b), y a b e ∘ₗ (φ a).toLinearMap = (φ b).toLinearMap ∘ₗ x a b e) :
    x.toQuiverRep ≅ y.toQuiverRep :=
  Paths.liftNatIso (fun i ↦ (φ i).toModuleIso) fun e ↦ by
    rw [toQuiverRep_map, toQuiverRep_map]
    exact ModuleCat.hom_ext (h _ _ e).symm

@[simp]
theorem toQuiverRepIso_hom_app {x : RepresentationSpace k V} {y : RepresentationSpace k W}
    (φ : ∀ i, V i ≃ₗ[k] W i)
    (h : ∀ (a b : Q) (e : a ⟶ b), y a b e ∘ₗ (φ a).toLinearMap = (φ b).toLinearMap ∘ₗ x a b e)
    (i : Q) :
    (toQuiverRepIso φ h).hom.app i = ModuleCat.ofHom (φ i).toLinearMap := (rfl)

@[simp]
theorem toQuiverRepIso_inv_app {x : RepresentationSpace k V} {y : RepresentationSpace k W}
    (φ : ∀ i, V i ≃ₗ[k] W i)
    (h : ∀ (a b : Q) (e : a ⟶ b), y a b e ∘ₗ (φ a).toLinearMap = (φ b).toLinearMap ∘ₗ x a b e)
    (i : Q) :
    (toQuiverRepIso φ h).inv.app i = ModuleCat.ofHom (φ i).symm.toLinearMap := (rfl)

/-- A point and its transport along an isomorphism of vertex families define isomorphic
representations. -/
noncomputable def toQuiverRepCongrIso (φ : ∀ i, V i ≃ₗ[k] W i) (x : RepresentationSpace k V) :
    x.toQuiverRep ≅ (congr φ x).toQuiverRep :=
  toQuiverRepIso φ fun a b e ↦ by
    ext v
    simp

@[simp]
theorem toQuiverRepCongrIso_hom_app (φ : ∀ i, V i ≃ₗ[k] W i) (x : RepresentationSpace k V)
    (i : Q) : (toQuiverRepCongrIso φ x).hom.app i = ModuleCat.ofHom (φ i).toLinearMap := (rfl)

@[simp]
theorem toQuiverRepCongrIso_inv_app (φ : ∀ i, V i ≃ₗ[k] W i) (x : RepresentationSpace k V)
    (i : Q) : (toQuiverRepCongrIso φ x).inv.app i = ModuleCat.ofHom (φ i).symm.toLinearMap :=
  (rfl)

open LinearMap.GeneralLinearGroup in
/-- **The `G_V`-orbits are the isomorphism classes**: two points of the representation space lie
in the same `G_V`-orbit exactly when the representations of `Q` they define are isomorphic. -/
theorem mem_orbit_iff_nonempty_iso {x y : RepresentationSpace k V} :
    y ∈ MulAction.orbit (∀ i, GeneralLinearGroup k (V i)) x ↔
      Nonempty (x.toQuiverRep ≅ y.toQuiverRep) := by
  constructor
  · rintro ⟨g, rfl⟩
    simp only [smul_eq_congr]
    exact ⟨toQuiverRepCongrIso _ x⟩
  · rintro ⟨ψ⟩
    -- The vertex spaces of `x.toQuiverRep` are the `V i`, so `ψ.app i` is an automorphism of `V i`.
    let g (i : Q) : GeneralLinearGroup k (V i) := ofLinearEquiv (ψ.app i).toLinearEquiv
    have hg (i : Q) : (g i : V i →ₗ[k] V i) = (ψ.hom.app i).hom :=
      LinearMap.ext fun v ↦ (congrFun (coe_ofLinearEquiv (ψ.app i).toLinearEquiv) v).trans
        (LinearMap.congr_fun (Iso.toLinearMap_toLinearEquiv (ψ.app i)) v)
    exact ⟨g, smul_eq_iff.2 fun a b e ↦ by
      rw [hg, hg]
      exact toQuiverRep_naturality ψ.hom e⟩

/-- The point of the representation space on the vertex spaces of a representation `M` that
records its structure maps: the map `M e : M a → M b` along each arrow `e : a ⟶ b`. -/
noncomputable def _root_.TauCeti.QuiverRep.toRepresentationSpace (M : QuiverRep k Q) :
    RepresentationSpace k (QuiverRep.vertexSpace k Q M) :=
  fun _ _ e ↦ QuiverRep.mapₗ k Q M e.toPath

@[simp]
theorem _root_.TauCeti.QuiverRep.toRepresentationSpace_apply (M : QuiverRep k Q) {a b : Q}
    (e : a ⟶ b) : M.toRepresentationSpace a b e = QuiverRep.mapₗ k Q M e.toPath := (rfl)

/-- Along a path, the point of a representation acts by the structure map of the representation. -/
@[simp]
theorem _root_.TauCeti.QuiverRep.pathMap_toRepresentationSpace (M : QuiverRep k Q) {a b : Q}
    (p : Quiver.Path a b) : M.toRepresentationSpace.pathMap p = QuiverRep.mapₗ k Q M p := by
  induction p with
  | nil => exact (QuiverRep.mapₗ_nil k Q M _).symm
  | cons p e ih =>
    rw [pathMap_cons, ih, QuiverRep.toRepresentationSpace_apply, ← QuiverRep.mapₗ_comp,
      Quiver.Path.comp_toPath_eq_cons]

/-- A representation is isomorphic to the representation of the point it defines, by the identity
of each vertex space. -/
noncomputable def _root_.TauCeti.QuiverRep.toRepresentationSpaceIso (M : QuiverRep k Q) :
    M ≅ M.toRepresentationSpace.toQuiverRep :=
  Paths.liftNatIso (fun i ↦ Iso.refl (M.obj i)) fun e ↦ by
    rw [toQuiverRep_map, QuiverRep.pathMap_toRepresentationSpace, Iso.refl_hom, Iso.refl_hom,
      QuiverRep.mapₗ]
    -- The objects of `M.toRepresentationSpace.toQuiverRep` are the `M.obj i` only by definition,
    -- so `rw` cannot cancel the identities or `ModuleCat.ofHom_hom`; `exact` unifies the types.
    exact (Category.comp_id _).trans ((ModuleCat.ofHom_hom _).symm.trans (Category.id_comp _).symm)

@[simp]
theorem _root_.TauCeti.QuiverRep.toRepresentationSpaceIso_hom_app (M : QuiverRep k Q) (i : Q) :
    M.toRepresentationSpaceIso.hom.app i = 𝟙 (M.obj i) := (rfl)

@[simp]
theorem _root_.TauCeti.QuiverRep.toRepresentationSpaceIso_inv_app (M : QuiverRep k Q) (i : Q) :
    M.toRepresentationSpaceIso.inv.app i = 𝟙 (M.obj i) := (rfl)

/-- **Every representation on vertex spaces isomorphic to `V` comes from a point of `E_V`.**
Together with `TauCeti.RepresentationSpace.mem_orbit_iff_nonempty_iso`, this identifies the
`G_V`-orbits on `E_V` with the isomorphism classes of representations whose vertex spaces are
isomorphic to the `V i`. -/
theorem exists_nonempty_toQuiverRep_iso (M : QuiverRep k Q) (φ : ∀ i : Q, M.obj i ≃ₗ[k] V i) :
    ∃ x : RepresentationSpace k V, Nonempty (x.toQuiverRep ≅ M) :=
  ⟨congr φ M.toRepresentationSpace,
    ⟨(toQuiverRepCongrIso φ M.toRepresentationSpace).symm ≪≫ M.toRepresentationSpaceIso.symm⟩⟩

end QuiverRep

/-! ### The dimension of the representation space -/

section Finite

variable [Finite Q] [∀ a b : Q, Finite (a ⟶ b)] [∀ i, Module.Free k (V i)]
  [∀ i, Module.Finite k (V i)]

/-- For a quiver with finitely many vertices and arrows and finite free vertex modules, the
representation space is a free module. -/
instance : Module.Free k (RepresentationSpace k V) :=
  inferInstanceAs (Module.Free k (∀ a b : Q, (a ⟶ b) → (V a →ₗ[k] V b)))

/-- For a quiver with finitely many vertices and arrows and finite free vertex modules, the
representation space is a finite module; over a field, it is finite-dimensional. -/
instance : Module.Finite k (RepresentationSpace k V) :=
  inferInstanceAs (Module.Finite k (∀ a b : Q, (a ⟶ b) → (V a →ₗ[k] V b)))

end Finite

/-- **The rank of the representation space**: for a quiver with finitely many vertices and arrows
and finite free vertex modules, `dim E_V = Σ_(a, b) #(a ⟶ b) · dim V a · dim V b`. -/
theorem finrank_eq [StrongRankCondition k] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)]
    [∀ i, Module.Free k (V i)] [∀ i, Module.Finite k (V i)] :
    finrank k (RepresentationSpace k V) =
      ∑ a, ∑ b, Fintype.card (a ⟶ b) * (finrank k (V a) * finrank k (V b)) := by
  -- `E_V` is the iterated product `Π a b, (a ⟶ b) → (V a →ₗ[k] V b)` by definition.
  change finrank k (∀ a b : Q, (a ⟶ b) → (V a →ₗ[k] V b)) = _
  simp [Module.finrank_pi_fintype, Module.finrank_linearMap]

section Dimension

variable {k : Type u} [Field k] {V : Q → Type t} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]

-- Not `@[simp]`: `TauCeti.dimVector_apply` already rewrites the left-hand side into a
-- `Module.finrank` of a vertex space, so tagging this would be a simp-normal-form violation
-- (`simpNF`).
/-- The dimension vector of the representation of a point is `i ↦ dim V i`: the vertex spaces of
`x.toQuiverRep` are the `V i` by definition. -/
theorem dimVector_toQuiverRep (x : RepresentationSpace k V) (i : Q) :
    dimVector x.toQuiverRep i = finrank k (V i) :=
  dimVector_apply x.toQuiverRep i

/-- The vertex-map space of the Hom differential of the representation of a point is
`Πᵢ End(V i)`: the vertex spaces of `x.toQuiverRep` are the `V i` by definition. -/
private noncomputable def homVertexEquiv (x : RepresentationSpace k V) :
    QuiverRep.HomVertex x.toQuiverRep x.toQuiverRep ≃ₗ[k] ∀ i, Module.End k (V i) :=
  LinearEquiv.refl k _

/-- The arrow-map space of the Hom differential of the representation of a point is `E_V`: the
vertex spaces of `x.toQuiverRep` are the `V i` by definition. -/
private noncomputable def homArrowEquiv (x : RepresentationSpace k V) :
    QuiverRep.HomArrow x.toQuiverRep x.toQuiverRep ≃ₗ[k] RepresentationSpace k V :=
  LinearEquiv.refl k _

variable [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] [∀ i, FiniteDimensional k (V i)]

/-- **The dimension of the representation space**: for a finite quiver and finite-dimensional
vertex spaces of dimension vector `ν`, the Euler form `⟨ν, ν⟩` is
`dim G_V − dim E_V = Σᵢ (dim V i)² − dim E_V`, where `dim G_V` is the dimension of the Lie algebra
`Πᵢ End(V i)` of `G_V`. -/
theorem eulerForm_eq_finrank_end_sub_finrank :
    eulerForm Q (fun i ↦ (finrank k (V i) : ℤ)) (fun i ↦ (finrank k (V i) : ℤ)) =
      (finrank k (∀ i, Module.End k (V i)) : ℤ) - finrank k (RepresentationSpace k V) := by
  -- Apply the Hom-differential count to the representation of any point, say `0`.
  have hV (i : Q) : FiniteDimensional k ((0 : RepresentationSpace k V).toQuiverRep.obj i) := by
    rw [toQuiverRep_obj]
    infer_instance
  have h := QuiverRep.eulerForm_eq_finrank_homVertex_sub_finrank_homArrow
    (0 : RepresentationSpace k V).toQuiverRep (0 : RepresentationSpace k V).toQuiverRep hV hV
  simp only [dimVector_toQuiverRep] at h
  rw [h, (homVertexEquiv 0).finrank_eq, (homArrowEquiv 0).finrank_eq]

end Dimension

/-! ### The nilpotent locus -/

section Nilpotent

/-- The **nilpotent locus**: the points of the representation space on which every path of
sufficiently large length acts by zero. -/
def nilpotentLocus (k : Type u) {Q : Type v} [CommRing k] [Quiver.{w} Q] (V : Q → Type t)
    [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] : Set (RepresentationSpace k V) :=
  {x | ∃ N : ℕ, ∀ (a b : Q) (p : Quiver.Path a b), N ≤ p.length → x.pathMap p = 0}

theorem mem_nilpotentLocus_iff {x : RepresentationSpace k V} :
    x ∈ nilpotentLocus k V ↔
      ∃ N : ℕ, ∀ (a b : Q) (p : Quiver.Path a b), N ≤ p.length → x.pathMap p = 0 :=
  Iff.rfl

/-- The zero representation is nilpotent: every path of positive length acts by zero. -/
@[simp]
theorem zero_mem_nilpotentLocus : (0 : RepresentationSpace k V) ∈ nilpotentLocus k V := by
  refine ⟨1, fun a b p hp ↦ ?_⟩
  rw [← zero_smul k (0 : RepresentationSpace k V), pathMap_smul',
    zero_pow (Nat.one_le_iff_ne_zero.1 hp), zero_smul]

/-- **The nilpotent locus is a cone**: it is stable under scalar multiplication. -/
theorem smul_mem_nilpotentLocus (c : k) {x : RepresentationSpace k V}
    (hx : x ∈ nilpotentLocus k V) : c • x ∈ nilpotentLocus k V := by
  obtain ⟨N, hN⟩ := hx
  exact ⟨N, fun a b p hp ↦ by rw [pathMap_smul', hN a b p hp, smul_zero]⟩

section Congr

variable {W : Q → Type t'} [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]

private theorem congr_mem_nilpotentLocus (φ : ∀ i, V i ≃ₗ[k] W i) {x : RepresentationSpace k V}
    (hx : x ∈ nilpotentLocus k V) : congr φ x ∈ nilpotentLocus k W := by
  obtain ⟨N, hN⟩ := hx
  exact ⟨N, fun a b p hp ↦ by rw [pathMap_congr, hN a b p hp, LinearMap.zero_comp,
    LinearMap.comp_zero]⟩

/-- **The nilpotent locus is preserved by transport** along an isomorphism of vertex families. -/
@[simp]
theorem congr_mem_nilpotentLocus_iff (φ : ∀ i, V i ≃ₗ[k] W i) {x : RepresentationSpace k V} :
    congr φ x ∈ nilpotentLocus k W ↔ x ∈ nilpotentLocus k V := by
  refine ⟨fun h ↦ ?_, congr_mem_nilpotentLocus φ⟩
  have h' := congr_mem_nilpotentLocus (fun i ↦ (φ i).symm) h
  rwa [← congr_symm φ, LinearEquiv.symm_apply_apply] at h'

end Congr

/-- **The nilpotent locus is `G_V`-stable.** -/
@[simp]
theorem smul_mem_nilpotentLocus_iff (g : ∀ i, GeneralLinearGroup k (V i))
    {x : RepresentationSpace k V} : g • x ∈ nilpotentLocus k V ↔ x ∈ nilpotentLocus k V := by
  rw [smul_eq_congr]
  exact congr_mem_nilpotentLocus_iff _

/-! #### The length bound

Over a field, the images of the paths of length `m` ending at each vertex span a decreasing chain
of graded subspaces of `V`, each obtained from the previous one by applying the arrows. Once the
chain stops decreasing it is constant, so for a nilpotent point it must already be `0`; before
that, its total dimension drops at every step. Hence it vanishes after `n = Σᵢ dim V i` steps. -/

section LengthBound

variable {k : Type u} [Field k] {V : Q → Type t} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]

/-- The span at `b` of the images of the paths of length `m` ending at `b`. -/
private def pathRange (x : RepresentationSpace k V) (m : ℕ) (b : Q) : Submodule k (V b) :=
  ⨆ (a : Q) (p : Quiver.Path a b) (_ : p.length = m), LinearMap.range (x.pathMap p)

private theorem range_pathMap_le_pathRange (x : RepresentationSpace k V) {a b : Q}
    (p : Quiver.Path a b) : LinearMap.range (x.pathMap p) ≤ pathRange x p.length b :=
  le_iSup_of_le a <| le_iSup_of_le p <| le_iSup_of_le rfl le_rfl

private theorem pathRange_eq_bot_iff (x : RepresentationSpace k V) (m : ℕ) (b : Q) :
    pathRange x m b = ⊥ ↔ ∀ (a : Q) (p : Quiver.Path a b), p.length = m → x.pathMap p = 0 := by
  simp [pathRange, iSup_eq_bot, LinearMap.range_eq_bot]

private theorem pathRange_zero (x : RepresentationSpace k V) (b : Q) : pathRange x 0 b = ⊤ :=
  eq_top_iff.2 <| (LinearMap.range_id (R := k) (M := V b)).ge.trans
    (range_pathMap_le_pathRange x (Quiver.Path.nil : Quiver.Path b b))

/-- The paths of length `m + 1` ending at `c` are those of length `m` followed by an arrow. -/
private theorem pathRange_succ (x : RepresentationSpace k V) (m : ℕ) (c : Q) :
    pathRange x (m + 1) c = ⨆ (b : Q) (e : b ⟶ c), (pathRange x m b).map (x b c e) := by
  refine le_antisymm (iSup₂_le fun a p ↦ iSup_le fun hp ↦ ?_) (iSup₂_le fun b e ↦ ?_)
  · cases p with
    | nil => simp at hp
    | cons p e =>
      rw [pathMap_cons, LinearMap.range_comp]
      refine le_iSup_of_le _ <| le_iSup_of_le e <| Submodule.map_mono ?_
      rw [Quiver.Path.length_cons, Nat.add_right_cancel_iff] at hp
      exact hp ▸ range_pathMap_le_pathRange x p
  · simp only [pathRange, Submodule.map_iSup, iSup_le_iff]
    intro a p hp
    rw [← LinearMap.range_comp, ← pathMap_cons]
    exact le_iSup_of_le a <| le_iSup_of_le (p.cons e) <| le_iSup_of_le (by simp [hp]) le_rfl

private theorem pathRange_succ_le (x : RepresentationSpace k V) (m : ℕ) :
    pathRange x (m + 1) ≤ pathRange x m := by
  induction m with
  | zero => exact fun b ↦ (pathRange_zero x b).ge.trans' le_top
  | succ m ih =>
    intro c
    rw [pathRange_succ x (m + 1), pathRange_succ x m]
    exact iSup₂_mono fun b e ↦ Submodule.map_mono (ih b)

/-- Once the chain stops decreasing, it is constant. -/
private theorem pathRange_add_of_succ_eq (x : RepresentationSpace k V) {m : ℕ}
    (h : pathRange x (m + 1) = pathRange x m) (j : ℕ) : pathRange x (m + j) = pathRange x m := by
  induction j with
  | zero => rfl
  | succ j ih =>
    funext c
    rw [← Nat.add_assoc, pathRange_succ, ih, ← pathRange_succ, h]

/-- The total dimension of the graded subspace `pathRange x m`. -/
private noncomputable def pathRangeDim [Fintype Q] (x : RepresentationSpace k V) (m : ℕ) : ℕ :=
  ∑ b, finrank k (pathRange x m b)

/-- For a nilpotent point, the chain vanishes or has dropped in total dimension at every step. -/
private theorem pathRange_eq_bot_or_pathRangeDim_add_le [Fintype Q]
    [∀ i, FiniteDimensional k (V i)] {x : RepresentationSpace k V} (hx : x ∈ nilpotentLocus k V)
    (m : ℕ) : pathRange x m = ⊥ ∨ pathRangeDim x m + m ≤ pathRangeDim x 0 := by
  obtain ⟨N, hN⟩ := hx
  have hNbot : pathRange x N = ⊥ := funext fun b ↦
    (pathRange_eq_bot_iff x N b).2 fun a p hp ↦ hN a b p hp.ge
  have anti : Antitone (pathRange x) := antitone_nat_of_succ_le (pathRange_succ_le x)
  induction m with
  | zero => exact Or.inr le_rfl
  | succ m ih =>
    rcases ih with hm | hm
    · exact Or.inl (le_bot_iff.1 (hm ▸ pathRange_succ_le x m))
    by_cases hs : pathRange x (m + 1) = pathRange x m
    · -- The chain is constant from `m` on, so it is `0` there.
      refine Or.inl (hs.trans (le_bot_iff.1 ?_))
      rw [← pathRange_add_of_succ_eq x hs N, ← hNbot]
      exact anti (Nat.le_add_left N m)
    · obtain ⟨c, hc⟩ := Pi.lt_def.1 (lt_of_le_of_ne (pathRange_succ_le x m) hs) |>.2
      have hlt : pathRangeDim x (m + 1) < pathRangeDim x m :=
        Finset.sum_lt_sum (fun b _ ↦ Submodule.finrank_mono (pathRange_succ_le x m b))
          ⟨c, Finset.mem_univ c, Submodule.finrank_lt_finrank_of_lt hc⟩
      exact Or.inr (by omega)

/-- A path at least as long as a vanishing stage of the chain acts by zero. -/
private theorem pathMap_eq_zero_of_pathRange_eq_bot {x : RepresentationSpace k V} {m : ℕ}
    {a b : Q} (hm : pathRange x m b = ⊥) {p : Quiver.Path a b} (hp : m ≤ p.length) :
    x.pathMap p = 0 :=
  LinearMap.range_eq_bot.1 <| le_bot_iff.1 <| (range_pathMap_le_pathRange x p).trans <|
    (antitone_nat_of_succ_le (pathRange_succ_le x) hp b).trans hm.le

variable [Fintype Q] [∀ i, FiniteDimensional k (V i)]

/-- For a nilpotent point, the chain vanishes at `n = Σᵢ dim V i`. -/
private theorem pathRange_eq_bot_of_mem_nilpotentLocus {x : RepresentationSpace k V}
    (hx : x ∈ nilpotentLocus k V) : pathRange x (∑ i, finrank k (V i)) = ⊥ := by
  rcases pathRange_eq_bot_or_pathRangeDim_add_le hx (∑ i, finrank k (V i)) with h | h
  · exact h
  have h0 : pathRangeDim x 0 ≤ ∑ i, finrank k (V i) :=
    Finset.sum_le_sum fun b _ ↦ Submodule.finrank_le (pathRange x 0 b)
  have hzero : pathRangeDim x (∑ i, finrank k (V i)) = 0 := by omega
  exact funext fun b ↦ Submodule.finrank_eq_zero.1
    (Finset.sum_eq_zero_iff.1 hzero b (Finset.mem_univ b))

/-- **The nilpotency index is at most `Σᵢ dim V i`.** Over a field, with finitely many vertices
and finite-dimensional vertex spaces, a point lies in the nilpotent locus exactly when every path
of length at least `Σᵢ dim V i` acts by zero. -/
theorem mem_nilpotentLocus_iff_forall_le_length {x : RepresentationSpace k V} :
    x ∈ nilpotentLocus k V ↔ ∀ (a b : Q) (p : Quiver.Path a b),
      ∑ i, finrank k (V i) ≤ p.length → x.pathMap p = 0 :=
  ⟨fun hx _ b _ hp ↦ pathMap_eq_zero_of_pathRange_eq_bot
    (congrFun (pathRange_eq_bot_of_mem_nilpotentLocus hx) b) hp, fun h ↦ ⟨_, h⟩⟩

/-- **The equations of the nilpotent locus.** Over a field, with finitely many vertices and
finite-dimensional vertex spaces, a point lies in the nilpotent locus exactly when every path of
length `n = Σᵢ dim V i` acts by zero. For each such path `p`, the map `x ↦ x.pathMap p` composes
`n` coordinates of `x`, so these are homogeneous polynomial equations of degree `n` for the
nilpotent locus. -/
theorem mem_nilpotentLocus_iff_forall_length_eq {x : RepresentationSpace k V} :
    x ∈ nilpotentLocus k V ↔ ∀ (a b : Q) (p : Quiver.Path a b),
      p.length = ∑ i, finrank k (V i) → x.pathMap p = 0 := by
  refine ⟨fun hx a b p hp ↦ mem_nilpotentLocus_iff_forall_le_length.1 hx a b p hp.ge,
    fun h ↦ ⟨∑ i, finrank k (V i), fun _ b _ hp ↦ pathMap_eq_zero_of_pathRange_eq_bot
      ((pathRange_eq_bot_iff x _ b).2 fun a p hp ↦ h a b p hp) hp⟩⟩

end LengthBound

end Nilpotent

end RepresentationSpace

end TauCeti
