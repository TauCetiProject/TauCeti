/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.HomConjugation
public import TauCeti.GroupTheory.CrossedCocycle.Continuous
public import TauCeti.GroupTheory.CrossedCocycle.Twist
public import TauCeti.RepresentationTheory.Langlands.LGroup.Basic
public import TauCeti.Topology.Algebra.PointTopology.Separation
import TauCeti.GroupTheory.SemidirectProduct

/-!
# L-homomorphisms

Let a topological group `W` act on two affine groups `G₁` and `G₂` over a topological ring `E`, for
example the Weil group or the absolute Galois group of a field acting on the dual groups of two
reductive groups. An *L-homomorphism* from `G₁(E) ⋊ W` to `G₂(E) ⋊ W` is a pair `(f, a)` of a
homomorphism `f : G₁ → G₂` of affine groups over `E` and a continuous crossed cocycle
`a : W → G₂(E)` with

`Int(a(w)) ∘ w ∘ f = f ∘ w`

for all `w ∈ W`, as homomorphisms of affine groups. Its *point homomorphism* is the continuous
homomorphism `(g, w) ↦ (f(g) a(w), w)` of L-groups over `W`. The homomorphism `f` is part of the
data, because over a finite field it need not be determined by the point homomorphism.

The equivariant homomorphisms of affine groups are the L-homomorphisms with trivial cocycle, and
their point homomorphisms are the homomorphisms `TauCeti.Langlands.LGroup.map`. The cocycle is not
redundant: the L-homomorphisms `(1, a)` with trivial homomorphism of affine groups are given by the
continuous crossed cocycles `a`.

Only the actions of `W` on the two affine groups are used. The groups need not be reductive or of
finite type. The points of `G₂` act on L-homomorphisms by conjugation. For this the function
`w ↦ w(g)` has to be continuous for every point `g` of `G₂`. It is enough that the L-group of `G₂`
has a separately continuous multiplication, which holds if an open subgroup of `W` acts trivially
(`TauCeti.Langlands.LGroup.isTopologicalGroup`).

## Main definitions

* `TauCeti.Langlands.LHom`: L-homomorphisms.
* `TauCeti.Langlands.LHom.pointHom`: the point homomorphism, a continuous homomorphism of L-groups.
* `TauCeti.Langlands.LHom.ofEquivariant`: the L-homomorphism of an equivariant homomorphism.
* `TauCeti.Langlands.LHom.ofCocycle`: the L-homomorphism `(1, a)` of a continuous crossed cocycle.
* `TauCeti.Langlands.LHom.equivCocycle`: the L-homomorphisms from the L-group of the trivial group
  are the continuous crossed cocycles.
* `TauCeti.Langlands.LHom.id`, `TauCeti.Langlands.LHom.comp`: identity and composition.
* `TauCeti.Langlands.LHom.comap`: the pull-back along a continuous homomorphism `W' → W`, for
  example the inflation from the Galois form to the Weil form of the L-group.
* An instance of `MulAction` for conjugation by the points of the target. Two L-homomorphisms are
  equivalent if they are in the same orbit.

## Main results

* `TauCeti.Langlands.LHom.mapDomain_pointsAction`: the compatibility on points.
* `TauCeti.Langlands.LHom.cocycle_smul_hom_eq_self_iff`: the homomorphism `f` of `(f, a)` is
  equivariant exactly when the values of `a` centralize it.
* `TauCeti.Langlands.LHom.pointHom_pow_eq` and
  `TauCeti.Langlands.LHom.commute_pointHom_inl_pointHom_inr_pow`: powers of the image of `(h, w)`.
* `TauCeti.Langlands.LHom.pointHom_comp`: the point homomorphism of a composite is the composite.
* `TauCeti.Langlands.LHom.pointHom_smul_apply`: conjugation acts by conjugation on values.
* `TauCeti.Langlands.LHom.comap_injective`: an L-homomorphism is determined by its pull-back along a
  homomorphism with dense range, if `E` is Hausdorff.
* `TauCeti.Langlands.LHom.exists_comap_eq_iff`: an L-homomorphism extends along a homomorphism with
  dense range if and only if its cocycle does, if `E` is Hausdorff, the coordinate ring of the
  source is projective over `E` and an open subgroup of `W` acts trivially. A version without the
  first two conditions is `TauCeti.Langlands.LHom.exists_comap_eq_iff_of_isClosed`.

## References

* A. Borel, *Automorphic L-functions*, §15.1.
* J. Arthur, *The principle of functoriality*, §4.
-/

public section

noncomputable section

open CategoryTheory WithConv SemidirectProduct TauCeti.CommHopfAlgCat

namespace TauCeti.Langlands

universe u

variable {E : Type u} [CommRing E] [TopologicalSpace E] {A B C D : _root_.CommHopfAlgCat.{u} E}
  {W : Type*} [Group W] [TopologicalSpace W]

/-- **L-homomorphisms.** Let `W` act on the affine groups `G₁ = Spec A` and `G₂ = Spec B` over `E`
through `σ` and `τ`. An L-homomorphism from `G₁(E) ⋊ W` to `G₂(E) ⋊ W` is a pair `(f, a)` of a
homomorphism `f : G₁ → G₂` of affine groups, given by its map on coordinate rings, and a continuous
crossed cocycle `a : W → G₂(E)`, such that `Int(a(w)) ∘ w ∘ f = f ∘ w` for all `w`. -/
@[ext]
structure LHom (σ : W →* Aut A) (τ : W →* Aut B) where
  /-- The homomorphism `f` of affine groups, in Hopf coordinates. -/
  hom : B ⟶ A
  /-- The crossed cocycle `a` of `W` with values in the points of the target. -/
  cocycle : CrossedCocycle (pointsAction τ E)
  /-- The crossed cocycle is continuous. -/
  continuous_cocycle : Continuous cocycle
  /-- The compatibility `Int(a(w)) ∘ w ∘ f = f ∘ w`. The inverses occur because `w` acts on points
  by precomposition with the action of `w⁻¹` on the coordinate ring. -/
  cocycle_smul (w : W) :
    cocycle w • (((τ w)⁻¹).asIso.hom ≫ hom) = hom ≫ ((σ w)⁻¹).asIso.hom

namespace LHom

variable {σ : W →* Aut A} {τ : W →* Aut B} {υ : W →* Aut C} {ω : W →* Aut D}

/-- The compatibility of an L-homomorphism `(f, a)` on points: `f (w h) = a(w) w(f h) a(w)⁻¹`. In
other words, `f` is equivariant for the action on the target twisted by `a`. -/
theorem mapDomain_pointsAction (φ : LHom σ τ) (w : W) (h : WithConv (A →ₐ[E] E)) :
    BialgHom.mapDomain φ.hom.hom (pointsAction σ E w h) =
      φ.cocycle.twistAction w (BialgHom.mapDomain φ.hom.hom h) := by
  have key := CommHopfAlgCat.Hom.mapDomain_smul_apply (((τ w)⁻¹).asIso.hom ≫ φ.hom)
    (φ.cocycle w) (CommAlgCat.of E E) h
  rw [φ.cocycle_smul, HopfAlgebra.extendPoint_self] at key
  simpa [pointsAction_apply, BialgHom.mapDomain_comp] using key

/-! ### The point homomorphism -/

section PointHom

variable [IsTopologicalSemiring E]

/-- **The point homomorphism** `(g, w) ↦ (f(g) a(w), w)` of an L-homomorphism `(f, a)`. -/
def pointHom (φ : LHom σ τ) : LGroup σ E →ₜ* LGroup τ E where
  toMonoidHom :=
    (φ.cocycle.semidirectProductTwistEquiv (ψ := φ.cocycle.twistAction) fun _ ↦ rfl).symm
      |>.toMonoidHom.comp <| SemidirectProduct.map (BialgHom.mapDomain φ.hom.hom) (.id W) fun w ↦
        MonoidHom.ext (φ.mapDomain_pointsAction w)
  continuous_toFun := by
    refine (((BialgHom.continuous_mapDomain φ.hom.hom).comp continuous_left).mul
      (φ.continuous_cocycle.comp continuous_right)).semidirectProduct_mk continuous_right
      |>.congr fun x ↦ ?_
    exact SemidirectProduct.ext (by simp) (by simp)

/-- The value of the point homomorphism at `(g, w)` is `(f(g) a(w), w)`. -/
theorem pointHom_apply (φ : LHom σ τ) (x : LGroup σ E) :
    φ.pointHom x = ⟨BialgHom.mapDomain φ.hom.hom x.left * φ.cocycle x.right, x.right⟩ :=
  SemidirectProduct.ext (CrossedCocycle.semidirectProductTwistEquiv_symm_left ..)
    (CrossedCocycle.semidirectProductTwistEquiv_symm_right ..)

@[simp]
theorem pointHom_left (φ : LHom σ τ) (x : LGroup σ E) :
    (φ.pointHom x).left = BialgHom.mapDomain φ.hom.hom x.left * φ.cocycle x.right := by
  rw [pointHom_apply]

/-- The point homomorphism is a homomorphism over `W`. -/
@[simp]
theorem pointHom_right (φ : LHom σ τ) (x : LGroup σ E) : (φ.pointHom x).right = x.right := by
  rw [pointHom_apply]

/-- The point homomorphism is a homomorphism over `W`, as an equation of homomorphisms. -/
@[simp]
theorem rightHom_comp_pointHom (φ : LHom σ τ) :
    rightHom.comp (φ.pointHom : LGroup σ E →* LGroup τ E) = rightHom :=
  MonoidHom.ext φ.pointHom_right

/-- On the points of the affine group, the point homomorphism of `(f, a)` is `f`. -/
@[simp]
theorem pointHom_inl (φ : LHom σ τ) (h : WithConv (A →ₐ[E] E)) :
    φ.pointHom (inl h) = inl (BialgHom.mapDomain φ.hom.hom h) :=
  SemidirectProduct.ext (by simp) (by simp)

/-- On `W`, the point homomorphism of `(f, a)` is `w ↦ (a(w), w)`. -/
@[simp]
theorem pointHom_inr (φ : LHom σ τ) (w : W) : φ.pointHom (inr w) = ⟨φ.cocycle w, w⟩ := by
  rw [pointHom_apply, left_inr, right_inr, map_one, one_mul]

/-- The crossed cocycle of the point homomorphism of `(f, a)` is `a`. -/
@[simp]
theorem crossedCocycle_pointHom (φ : LHom σ τ) :
    LGroup.crossedCocycle (φ.pointHom : LGroup σ E →* LGroup τ E) φ.rightHom_comp_pointHom =
      φ.cocycle :=
  CrossedCocycle.ext fun w ↦ by simp

/-- A power of the image of `x = (h, w)` is the product of the image of the first coordinate of
`x ^ n` and the `n`-th power of the image `(a(w), w)` of `(1, w)`. If `w ^ n` acts trivially on the
source, then the two factors commute, by `commute_pointHom_inl_pointHom_inr_pow`. -/
theorem pointHom_pow_eq (φ : LHom σ τ) (x : LGroup σ E) (n : ℕ) :
    φ.pointHom x ^ n = φ.pointHom (inl (x ^ n).left) * φ.pointHom (inr x.right) ^ n := by
  rw [← map_pow, ← map_pow, ← map_mul, ← map_pow, ← pow_right, ← mk_eq_inl_mul_inr]

/-- If `w ^ n` acts trivially on the source of an L-homomorphism `(f, a)`, then the `n`-th power of
the image `(a(w), w)` of `(1, w)` commutes with the images of the points of the source. -/
theorem commute_pointHom_inl_pointHom_inr_pow (φ : LHom σ τ) {w : W} {n : ℕ} (hw : σ w ^ n = 1)
    (h : WithConv (A →ₐ[E] E)) :
    Commute (φ.pointHom (inl h)) (φ.pointHom (inr w) ^ n) := by
  rw [← map_pow, ← map_pow]
  exact (LGroup.commute_inl_inr_of_mem_ker (by rwa [MonoidHom.mem_ker, map_pow]) h).map φ.pointHom

/-- An L-homomorphism is determined by its homomorphism of affine groups and its point
homomorphism. -/
theorem ext_of_pointHom {φ ψ : LHom σ τ} (h : φ.hom = ψ.hom) (hp : φ.pointHom = ψ.pointHom) :
    φ = ψ :=
  LHom.ext h <| CrossedCocycle.ext fun w ↦ by
    simpa using congrArg SemidirectProduct.left (DFunLike.congr_fun hp (inr w))

end PointHom

/-! ### L-homomorphisms with trivial cocycle or trivial homomorphism -/

/-- An equivariant homomorphism `f` of affine groups gives the L-homomorphism `(f, 1)`. -/
def ofEquivariant (f : B ⟶ A) (hf : ∀ w, (τ w).asIso.hom ≫ f = f ≫ (σ w).asIso.hom) :
    LHom σ τ where
  hom := f
  cocycle := 1
  continuous_cocycle := continuous_const
  cocycle_smul w := by simpa using hf w⁻¹

@[simp]
theorem ofEquivariant_hom (f : B ⟶ A) (hf : ∀ w, (τ w).asIso.hom ≫ f = f ≫ (σ w).asIso.hom) :
    (ofEquivariant f hf).hom = f :=
  (rfl)

@[simp]
theorem ofEquivariant_cocycle (f : B ⟶ A)
    (hf : ∀ w, (τ w).asIso.hom ≫ f = f ≫ (σ w).asIso.hom) : (ofEquivariant f hf).cocycle = 1 :=
  (rfl)

/-- The point homomorphism of an equivariant homomorphism is the induced map of L-groups. -/
@[simp]
theorem pointHom_ofEquivariant_apply [IsTopologicalSemiring E] (f : B ⟶ A)
    (hf : ∀ w, (τ w).asIso.hom ≫ f = f ≫ (σ w).asIso.hom) (x : LGroup σ E) :
    (ofEquivariant f hf).pointHom x = LGroup.map f (.id W) hf E x :=
  SemidirectProduct.ext (by simp) (by simp)

/-- An L-homomorphism with trivial cocycle is the L-homomorphism of an equivariant homomorphism. -/
theorem exists_ofEquivariant_eq {φ : LHom σ τ} (h : φ.cocycle = 1) :
    ∃ hf, ofEquivariant φ.hom hf = φ :=
  ⟨fun w ↦ by simpa [h] using φ.cocycle_smul w⁻¹, LHom.ext (ofEquivariant_hom ..) <| by
    rw [ofEquivariant_cocycle, h]⟩

/-- The homomorphism of affine groups of an L-homomorphism `(f, a)` commutes with the actions of `w`
exactly when `a(w)` centralizes `f`. -/
theorem cocycle_smul_hom_eq_self_iff (φ : LHom σ τ) (w : W) :
    φ.cocycle w • φ.hom = φ.hom ↔
      (τ w).asIso.hom ≫ φ.hom = φ.hom ≫ (σ w).asIso.hom := by
  rw [← cancel_mono ((σ w)⁻¹).asIso.hom, ← φ.cocycle_smul, CommHopfAlgCat.Hom.smul_comp,
    smul_left_cancel_iff]
  simp only [Aut.inv_asIso, Iso.symm_hom]
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]

/-- A continuous crossed cocycle `a` gives the L-homomorphism `(1, a)`, whose homomorphism of affine
groups is trivial. -/
def ofCocycle (σ : W →* Aut A) (a : CrossedCocycle (pointsAction τ E)) (ha : Continuous a) :
    LHom σ τ where
  hom := CommHopfAlgCat.ofHom ((Bialgebra.unitBialgHom E A).comp (Bialgebra.counitBialgHom E B))
  cocycle := a
  continuous_cocycle := ha
  cocycle_smul w := by
    rw [CommHopfAlgCat.smul_hom_def, ← Category.assoc]
    apply _root_.CommHopfAlgCat.hom_ext
    rw [_root_.CommHopfAlgCat.hom_comp, _root_.CommHopfAlgCat.hom_comp,
      _root_.CommHopfAlgCat.hom_ofHom, BialgHom.unitBialgHom_comp_counitBialgHom_comp,
      _root_.CommHopfAlgCat.hom_comp, _root_.CommHopfAlgCat.hom_ofHom,
      BialgHom.comp_unitBialgHom_comp_counitBialgHom]

@[simp]
theorem ofCocycle_hom (a : CrossedCocycle (pointsAction τ E)) (ha : Continuous a) :
    (ofCocycle σ a ha).hom = CommHopfAlgCat.ofHom
      ((Bialgebra.unitBialgHom E A).comp (Bialgebra.counitBialgHom E B)) :=
  (rfl)

@[simp]
theorem ofCocycle_cocycle (a : CrossedCocycle (pointsAction τ E)) (ha : Continuous a) :
    (ofCocycle σ a ha).cocycle = a :=
  (rfl)

/-- The point homomorphism of `(1, a)` is `(g, w) ↦ (a(w), w)`. -/
@[simp]
theorem pointHom_ofCocycle_apply [IsTopologicalSemiring E] (a : CrossedCocycle (pointsAction τ E))
    (ha : Continuous a) (x : LGroup σ E) :
    (ofCocycle σ a ha).pointHom x = ⟨a x.right, x.right⟩ := by
  rw [pointHom_apply, ofCocycle_hom, ofCocycle_cocycle, _root_.CommHopfAlgCat.hom_ofHom,
    BialgHom.mapDomain_unitBialgHom_comp_counitBialgHom, one_mul]

/-- An L-homomorphism with trivial homomorphism of affine groups is the L-homomorphism of its
crossed cocycle. -/
theorem ofCocycle_cocycle_eq {φ : LHom σ τ} (h : φ.hom = CommHopfAlgCat.ofHom
    ((Bialgebra.unitBialgHom E A).comp (Bialgebra.counitBialgHom E B))) :
    ofCocycle σ φ.cocycle φ.continuous_cocycle = φ :=
  LHom.ext (by rw [ofCocycle_hom, h]) (ofCocycle_cocycle ..)

/-- **L-homomorphisms from the L-group of the trivial group** are the continuous crossed cocycles.
The assumption says that `A` is the coordinate ring of the trivial group, for example `E` itself
(`CommHopfAlgCat.isTerminalSelf`). -/
def equivCocycle (hA : Limits.IsTerminal A) :
    LHom σ τ ≃ {a : CrossedCocycle (pointsAction τ E) // Continuous a} where
  toFun φ := ⟨φ.cocycle, φ.continuous_cocycle⟩
  invFun a := ofCocycle σ a.val a.property
  left_inv _ := ofCocycle_cocycle_eq (hA.hom_ext _ _)
  right_inv a := Subtype.ext (ofCocycle_cocycle (σ := σ) a.val a.property)

@[simp]
theorem coe_equivCocycle_apply (hA : Limits.IsTerminal A) (φ : LHom σ τ) :
    (equivCocycle hA φ : CrossedCocycle (pointsAction τ E)) = φ.cocycle :=
  (rfl)

@[simp]
theorem equivCocycle_symm_apply (hA : Limits.IsTerminal A)
    (a : {a : CrossedCocycle (pointsAction τ E) // Continuous a}) :
    (equivCocycle (σ := σ) hA).symm a = ofCocycle σ a.val a.property :=
  (rfl)

/-! ### Identity and composition -/

/-- The identity L-homomorphism `(id, 1)`. -/
protected def id (σ : W →* Aut A) : LHom σ σ :=
  ofEquivariant (𝟙 A) fun _ ↦ by simp

@[simp]
theorem id_hom : (LHom.id σ).hom = 𝟙 A :=
  (rfl)

@[simp]
theorem id_cocycle : (LHom.id σ).cocycle = 1 :=
  (rfl)

@[simp]
theorem pointHom_id [IsTopologicalSemiring E] :
    (LHom.id σ).pointHom = ContinuousMonoidHom.id (LGroup σ E) :=
  ContinuousMonoidHom.ext fun _ ↦ SemidirectProduct.ext (by simp) (by simp)

section Comp

variable [IsTopologicalSemiring E]

/-- **Composition of L-homomorphisms**: `(f', a') ∘ (f, a) = (f' ∘ f, w ↦ f'(a(w)) a'(w))`. -/
def comp (ψ : LHom τ υ) (φ : LHom σ τ) : LHom σ υ where
  hom := ψ.hom ≫ φ.hom
  cocycle := ψ.cocycle.twistEquiv
    (φ.cocycle.map (BialgHom.mapDomain ψ.hom.hom :
      WithConv (B →ₐ[E] E) →* WithConv (C →ₐ[E] E)) ψ.mapDomain_pointsAction)
  continuous_cocycle := CrossedCocycle.continuous_twistEquiv ψ.continuous_cocycle
    (CrossedCocycle.continuous_map _ φ.continuous_cocycle (BialgHom.continuous_mapDomain _))
  cocycle_smul w := by
    rw [CrossedCocycle.twistEquiv_apply, CrossedCocycle.map_apply, mul_smul, ← Category.assoc,
      ← CommHopfAlgCat.Hom.smul_comp, ψ.cocycle_smul, Category.assoc,
      ← CommHopfAlgCat.Hom.comp_smul, φ.cocycle_smul, Category.assoc]

@[simp]
theorem comp_hom (ψ : LHom τ υ) (φ : LHom σ τ) : (ψ.comp φ).hom = ψ.hom ≫ φ.hom :=
  (rfl)

@[simp]
theorem comp_cocycle_apply (ψ : LHom τ υ) (φ : LHom σ τ) (w : W) :
    (ψ.comp φ).cocycle w =
      BialgHom.mapDomain ψ.hom.hom (φ.cocycle w) * ψ.cocycle w := by
  simp [comp, -BialgHom.mapDomain_apply]

/-- The point homomorphism of a composite is the composite of the point homomorphisms. -/
@[simp]
theorem pointHom_comp (ψ : LHom τ υ) (φ : LHom σ τ) :
    (ψ.comp φ).pointHom = ψ.pointHom.comp φ.pointHom :=
  ContinuousMonoidHom.ext fun _ ↦
    SemidirectProduct.ext
      (by simp [BialgHom.mapDomain_comp, mul_assoc, -BialgHom.mapDomain_apply]) (by simp)

@[simp]
theorem comp_id (φ : LHom σ τ) : φ.comp (LHom.id σ) = φ :=
  ext_of_pointHom (by simp) (by ext x : 1; simp)

@[simp]
theorem id_comp (φ : LHom σ τ) : (LHom.id τ).comp φ = φ :=
  ext_of_pointHom (by simp) (by ext x : 1; simp)

theorem comp_assoc (χ : LHom υ ω) (ψ : LHom τ υ) (φ : LHom σ τ) :
    (χ.comp ψ).comp φ = χ.comp (ψ.comp φ) :=
  ext_of_pointHom (by simp) (by ext x : 1; simp)

/-- The composite of equivariant homomorphisms, as L-homomorphisms. -/
@[simp]
theorem ofEquivariant_comp_ofEquivariant (g : C ⟶ B)
    (hg : ∀ w, (υ w).asIso.hom ≫ g = g ≫ (τ w).asIso.hom) (f : B ⟶ A)
    (hf : ∀ w, (τ w).asIso.hom ≫ f = f ≫ (σ w).asIso.hom) :
    (ofEquivariant g hg).comp (ofEquivariant f hf) =
      ofEquivariant (g ≫ f) (fun w ↦ by rw [reassoc_of% hg w, hf w, Category.assoc]) :=
  LHom.ext (by simp) (CrossedCocycle.ext fun _ ↦ by simp [-BialgHom.mapDomain_apply])

/-- An L-homomorphism `φ`, followed by the L-homomorphism `(1, b)`, is `(1, b)`. -/
@[simp]
theorem ofCocycle_comp (b : CrossedCocycle (pointsAction υ E)) (hb : Continuous b)
    (φ : LHom σ τ) : (ofCocycle τ b hb).comp φ = ofCocycle σ b hb :=
  LHom.ext (_root_.CommHopfAlgCat.hom_ext (by
      rw [comp_hom, ofCocycle_hom, ofCocycle_hom, _root_.CommHopfAlgCat.hom_comp,
        _root_.CommHopfAlgCat.hom_ofHom, _root_.CommHopfAlgCat.hom_ofHom,
        BialgHom.comp_unitBialgHom_comp_counitBialgHom])) <|
    CrossedCocycle.ext fun w ↦ by
      rw [comp_cocycle_apply, ofCocycle_hom, _root_.CommHopfAlgCat.hom_ofHom,
        BialgHom.mapDomain_unitBialgHom_comp_counitBialgHom, one_mul, ofCocycle_cocycle,
        ofCocycle_cocycle]

/-- The L-homomorphism `(1, a)`, followed by `(f', a')`, is `(1, w ↦ f'(a(w)) a'(w))`. -/
-- Not a simp lemma: for `ψ = (1, b)` it competes with `ofCocycle_comp`.
theorem comp_ofCocycle (ψ : LHom τ υ) (a : CrossedCocycle (pointsAction τ E))
    (ha : Continuous a) :
    ψ.comp (ofCocycle σ a ha) = ofCocycle σ
      (ψ.cocycle.twistEquiv (a.map (BialgHom.mapDomain ψ.hom.hom :
        WithConv (B →ₐ[E] E) →* WithConv (C →ₐ[E] E)) ψ.mapDomain_pointsAction))
      (CrossedCocycle.continuous_twistEquiv ψ.continuous_cocycle
        (CrossedCocycle.continuous_map _ ha (BialgHom.continuous_mapDomain _))) :=
  LHom.ext (_root_.CommHopfAlgCat.hom_ext (by
      rw [comp_hom, ofCocycle_hom, ofCocycle_hom, _root_.CommHopfAlgCat.hom_comp,
        _root_.CommHopfAlgCat.hom_ofHom, _root_.CommHopfAlgCat.hom_ofHom,
        BialgHom.unitBialgHom_comp_counitBialgHom_comp])) <|
    CrossedCocycle.ext fun w ↦ by
      rw [comp_cocycle_apply, ofCocycle_cocycle, ofCocycle_cocycle,
        CrossedCocycle.twistEquiv_apply, CrossedCocycle.map_apply]

/-! ### Conjugation -/

section Conj

variable [SeparatelyContinuousMul (LGroup τ E)]

/-- Points of the target conjugate L-homomorphisms: `g` replaces `(f, a)` by
`(Int(g) ∘ f, w ↦ g a(w) w(g)⁻¹)`. -/
instance instSMul : SMul (WithConv (B →ₐ[E] E)) (LHom σ τ) where
  smul g φ :=
    { hom := g • φ.hom
      cocycle := g • φ.cocycle
      continuous_cocycle :=
        CrossedCocycle.continuous_smul φ.continuous_cocycle (continuous_action_const _)
      cocycle_smul := fun w ↦ by
        have h : ((τ w)⁻¹).asIso.hom ≫ (g • φ.hom) =
            pointsAction τ E w g • (((τ w)⁻¹).asIso.hom ≫ φ.hom) := by
          rw [CommHopfAlgCat.Hom.comp_smul, pointsAction_apply]
        rw [h, CrossedCocycle.smul_apply, mul_smul, mul_smul, inv_smul_smul,
          φ.cocycle_smul, CommHopfAlgCat.Hom.smul_comp] }

@[simp]
theorem smul_hom (g : WithConv (B →ₐ[E] E)) (φ : LHom σ τ) : (g • φ).hom = g • φ.hom :=
  (rfl)

@[simp]
theorem smul_cocycle (g : WithConv (B →ₐ[E] E)) (φ : LHom σ τ) :
    (g • φ).cocycle = g • φ.cocycle :=
  (rfl)

/-- The points of the target act on L-homomorphisms by conjugation. -/
instance instMulAction : MulAction (WithConv (B →ₐ[E] E)) (LHom σ τ) where
  one_smul φ := LHom.ext (by rw [smul_hom, one_smul]) (by rw [smul_cocycle, one_smul])
  mul_smul g g' φ := LHom.ext (by rw [smul_hom, smul_hom, smul_hom, mul_smul])
    (by rw [smul_cocycle, smul_cocycle, smul_cocycle, mul_smul])

/-- The conjugation action if the coordinate ring of the target is given as an unbundled Hopf
algebra, for example as a base change. Instance search does not find `instMulAction` in this case,
because it replaces the carrier of `CommHopfAlgCat.of E B'` by `B'`. -/
instance instMulActionOf {B' : Type u} [CommRing B'] [HopfAlgebra E B']
    {τ' : W →* Aut (_root_.CommHopfAlgCat.of E B')} [SeparatelyContinuousMul (LGroup τ' E)] :
    MulAction (WithConv (B' →ₐ[E] E)) (LHom σ τ') :=
  instMulAction (τ := τ')

/-- The point homomorphism of a conjugate is the conjugate of the point homomorphism. -/
@[simp]
theorem pointHom_smul_apply (g : WithConv (B →ₐ[E] E)) (φ : LHom σ τ) (x : LGroup σ E) :
    (g • φ).pointHom x = inl g * φ.pointHom x * (inl g)⁻¹ := by
  have h := CommHopfAlgCat.Hom.mapDomain_smul_apply φ.hom g (CommAlgCat.of E E) x.left
  rw [HopfAlgebra.extendPoint_self] at h
  refine SemidirectProduct.ext ?_ (by simp)
  rw [pointHom_left, smul_hom, h]
  simp [mul_assoc]

/-- The conjugate of `(1, a)` by `g` is `(1, g • a)`. -/
@[simp]
theorem smul_ofCocycle (g : WithConv (B →ₐ[E] E)) (a : CrossedCocycle (pointsAction τ E))
    (ha : Continuous a) :
    g • ofCocycle σ a ha = ofCocycle σ (g • a)
      (CrossedCocycle.continuous_smul ha (continuous_action_const _)) :=
  LHom.ext (by rw [smul_hom, ofCocycle_hom, ofCocycle_hom,
      CommHopfAlgCat.smul_hom_unit_comp_counit])
    (by rw [smul_cocycle, ofCocycle_cocycle, ofCocycle_cocycle])

omit [SeparatelyContinuousMul (LGroup τ E)] in
/-- Conjugation of the outer factor of a composite conjugates the composite. -/
@[simp]
theorem smul_comp [SeparatelyContinuousMul (LGroup υ E)] (g : WithConv (C →ₐ[E] E))
    (ψ : LHom τ υ) (φ : LHom σ τ) : (g • ψ).comp φ = g • ψ.comp φ :=
  ext_of_pointHom (by rw [comp_hom, smul_hom, smul_hom, comp_hom, CommHopfAlgCat.Hom.smul_comp])
    (by ext x : 1; simp [pointHom_smul_apply, -BialgHom.mapDomain_apply])

/-- Conjugation of the inner factor of a composite by `g` conjugates the composite by the image of
`g`. So composition is defined on equivalence classes. -/
@[simp]
theorem comp_smul [SeparatelyContinuousMul (LGroup υ E)] (ψ : LHom τ υ)
    (g : WithConv (B →ₐ[E] E)) (φ : LHom σ τ) :
    ψ.comp (g • φ) = BialgHom.mapDomain ψ.hom.hom g • ψ.comp φ :=
  ext_of_pointHom (by rw [comp_hom, smul_hom, smul_hom, comp_hom, CommHopfAlgCat.Hom.comp_smul])
    (by ext x : 1; simp [pointHom_smul_apply, -BialgHom.mapDomain_apply])

end Conj

end Comp

/-! ### Pull-back -/

section Comap

variable {W' W'' : Type*} [Group W'] [TopologicalSpace W'] [Group W''] [TopologicalSpace W'']

/-- **The pull-back** `(f, a ∘ ι)` of an L-homomorphism `(f, a)` along a continuous homomorphism
`ι : W' → W`. For the homomorphism from the Weil group to the Galois group this is the inflation of
an L-homomorphism of Galois forms, and for a local Weil map it is the restriction to a place. -/
def comap (φ : LHom σ τ) (ι : W' →ₜ* W) :
    LHom (σ.comp (ι : W' →* W)) (τ.comp (ι : W' →* W)) where
  hom := φ.hom
  cocycle := φ.cocycle.comapOfEq ι (pointsAction_comp τ _ E).symm
  continuous_cocycle :=
    (φ.continuous_cocycle.comp ι.continuous_toFun).congr fun w ↦
      (φ.cocycle.comapOfEq_apply _ _ w).symm
  cocycle_smul w := by simpa using φ.cocycle_smul (ι w)

@[simp]
theorem comap_hom (φ : LHom σ τ) (ι : W' →ₜ* W) : (φ.comap ι).hom = φ.hom :=
  (rfl)

@[simp]
theorem comap_cocycle_apply (φ : LHom σ τ) (ι : W' →ₜ* W) (w : W') :
    (φ.comap ι).cocycle w = φ.cocycle (ι w) :=
  φ.cocycle.comapOfEq_apply _ _ w

/-- The kernel of the cocycle of a pull-back is the preimage of the kernel of the cocycle. -/
@[simp]
theorem ker_comap_cocycle (φ : LHom σ τ) (ι : W' →ₜ* W) :
    (φ.comap ι).cocycle.ker = φ.cocycle.ker.comap (ι : W' →* W) :=
  φ.cocycle.ker_comapOfEq _ _

/-- The point homomorphism of the pull-back of `(f, a)` is the restriction of the point
homomorphism of `(f, a)`. -/
@[simp]
theorem map_pointHom_comap_apply [IsTopologicalSemiring E] (φ : LHom σ τ) (ι : W' →ₜ* W)
    (x : LGroup (σ.comp (ι : W' →* W)) E) :
    LGroup.map (σ' := τ) (𝟙 B) (ι : W' →* W) (fun _ ↦ by simp) E ((φ.comap ι).pointHom x) =
      φ.pointHom (LGroup.map (σ' := σ) (𝟙 A) (ι : W' →* W) (fun _ ↦ by simp) E x) :=
  SemidirectProduct.ext (by simp) (by simp)

@[simp]
theorem comap_id (φ : LHom σ τ) : φ.comap (ContinuousMonoidHom.id W) = φ :=
  -- The actions `σ.comp id` and `σ` agree only by definition, so the lemmas are given as terms.
  LHom.ext (comap_hom ..) <| CrossedCocycle.ext fun _ ↦ comap_cocycle_apply ..

@[simp]
theorem comap_comap (φ : LHom σ τ) (ι : W' →ₜ* W) (κ : W'' →ₜ* W') :
    (φ.comap ι).comap κ = φ.comap (ι.comp κ) :=
  -- The actions `(σ.comp ι).comp κ` and `σ.comp (ι.comp κ)` agree only by definition, so the lemmas
  -- are given as terms.
  LHom.ext (((comap_hom _ κ).trans (comap_hom φ ι)).trans (comap_hom φ (ι.comp κ)).symm) <|
    CrossedCocycle.ext fun w ↦ (comap_cocycle_apply _ κ w).trans <|
      (comap_cocycle_apply φ ι (κ w)).trans (comap_cocycle_apply φ (ι.comp κ) w).symm

/-- The pull-back of an equivariant homomorphism is the same homomorphism. -/
@[simp]
theorem ofEquivariant_comap (f : B ⟶ A) (hf : ∀ w, (τ w).asIso.hom ≫ f = f ≫ (σ w).asIso.hom)
    (ι : W' →ₜ* W) :
    (ofEquivariant f hf).comap ι = ofEquivariant f (fun w ↦ by simpa using hf (ι w)) :=
  LHom.ext (by rw [comap_hom, ofEquivariant_hom, ofEquivariant_hom]) <|
    CrossedCocycle.ext fun _ ↦ by simp

/-- The pull-back of the L-homomorphism of a crossed cocycle is given by its restriction. -/
@[simp]
theorem ofCocycle_comap (a : CrossedCocycle (pointsAction τ E)) (ha : Continuous a)
    (ι : W' →ₜ* W) :
    (ofCocycle σ a ha).comap ι = ofCocycle (σ.comp (ι : W' →* W))
      (a.comapOfEq ι (pointsAction_comp τ _ E).symm)
      ((ha.comp ι.continuous_toFun).congr fun w ↦ (a.comapOfEq_apply _ _ w).symm) :=
  LHom.ext (by rw [comap_hom, ofCocycle_hom, ofCocycle_hom]) <| CrossedCocycle.ext fun _ ↦ by simp

/-- The pull-back of the identity is the identity. -/
@[simp]
theorem id_comap (σ : W →* Aut A) (ι : W' →ₜ* W) :
    (LHom.id σ).comap ι = LHom.id (σ.comp (ι : W' →* W)) :=
  LHom.ext (by rw [comap_hom, id_hom, id_hom]) <| CrossedCocycle.ext fun _ ↦ by simp

/-- Pull-back is compatible with composition. -/
@[simp]
theorem comp_comap [IsTopologicalSemiring E] (ψ : LHom τ υ) (φ : LHom σ τ) (ι : W' →ₜ* W) :
    (ψ.comp φ).comap ι = (ψ.comap ι).comp (φ.comap ι) :=
  LHom.ext (by rw [comap_hom, comp_hom, comp_hom, comap_hom, comap_hom]) <|
    CrossedCocycle.ext fun _ ↦ by simp

/-- Pull-back is compatible with conjugation. -/
@[simp]
theorem comap_smul [IsTopologicalSemiring E] [SeparatelyContinuousMul (LGroup τ E)]
    (g : WithConv (B →ₐ[E] E)) (φ : LHom σ τ) (ι : W' →ₜ* W)
    [SeparatelyContinuousMul (LGroup (τ.comp (ι : W' →* W)) E)] : (g • φ).comap ι = g • φ.comap ι :=
  LHom.ext (by rw [comap_hom, smul_hom, smul_hom, comap_hom]) <|
    CrossedCocycle.ext fun _ ↦ by simp [pointsAction_comp]

/-- **Inflation is injective.** If `ι : W' → W` has dense range and `E` is Hausdorff, then an
L-homomorphism is determined by its pull-back along `ι`. The Weil group of a local or global field
has dense image in the absolute Galois group. -/
theorem comap_injective [T2Space E] {ι : W' →ₜ* W} (hι : DenseRange ι) :
    Function.Injective fun φ : LHom σ τ ↦ φ.comap ι := fun φ ψ (h : φ.comap ι = ψ.comap ι) ↦
  LHom.ext (by simpa using congrArg LHom.hom h) <| DFunLike.coe_injective <|
    hι.equalizer φ.continuous_cocycle ψ.continuous_cocycle <| funext fun w ↦ by
      simpa using DFunLike.congr_fun (congrArg LHom.cocycle h) w

/-- **Extension along a dense homomorphism.** Let `ι : W' → W` have dense range, and let an open
subgroup of `W` act trivially on the source and on the target. Suppose that for every continuous
crossed cocycle `a` on `W` the elements `w` for which `a w` conjugates one given homomorphism of
affine groups into another form a closed set. Then an L-homomorphism over `W'` is the pull-back of
an L-homomorphism over `W` if and only if its crossed cocycle is the restriction of a continuous
crossed cocycle on `W`. The closedness holds if continuous crossed cocycles are locally constant,
and in the situation of `TauCeti.Langlands.LHom.exists_comap_eq_iff`. -/
theorem exists_comap_eq_iff_of_isClosed [SeparatelyContinuousMul W] {ι : W' →ₜ* W}
    (hσ : IsOpen (σ.ker : Set W)) (hτ : IsOpen (τ.ker : Set W)) (hι : DenseRange ι)
    (hcl : ∀ a : CrossedCocycle (pointsAction τ E), Continuous a → ∀ f f' : B ⟶ A,
      IsClosed {w | a w • f = f'})
    {φ : LHom (σ.comp (ι : W' →* W)) (τ.comp (ι : W' →* W))} :
    (∃ ψ : LHom σ τ, ψ.comap ι = φ) ↔
      ∃ a : CrossedCocycle (pointsAction τ E), Continuous a ∧ ∀ w, a (ι w) = φ.cocycle w := by
  refine ⟨fun ⟨ψ, h⟩ ↦ ⟨ψ.cocycle, ψ.continuous_cocycle, fun w ↦ by rw [← h, comap_cocycle_apply]⟩,
    fun ⟨a, ha, h'⟩ ↦ ?_⟩
  refine ⟨⟨φ.hom, a, ha, fun g ↦ ?_⟩, LHom.ext (comap_hom ..) (CrossedCocycle.ext fun w ↦ by
    simp [h'])⟩
  -- On an open coset of `g` both actions are constant, so the compatibility is a closed condition
  -- there. It holds on the image of `ι`, which is dense in the coset.
  let X (g : W) := ((τ g)⁻¹).asIso.hom ≫ φ.hom
  let Y (g : W) := φ.hom ≫ ((σ g)⁻¹).asIso.hom
  have hD (w : W') : a (ι w) • X (ι w) = Y (ι w) := by simpa [X, Y, h'] using φ.cocycle_smul w
  let N : Subgroup W := σ.ker ⊓ τ.ker
  have hN : IsOpen {x : W | g⁻¹ * x ∈ N} := (hσ.inter hτ).preimage (continuous_const_mul g⁻¹)
  have hg : g ∈ closure ({x : W | g⁻¹ * x ∈ N} ∩ Set.range ι) :=
    hι.open_subset_closure_inter hN (by simp [N.one_mem])
  refine closure_minimal (t := {x | a x • X g = Y g}) ?_ (hcl a ha _ _) hg
  rintro _ ⟨hx, w, rfl⟩
  have h₁ : σ (ι w) = σ g := (inv_mul_eq_one.1 (by simpa using hx.1)).symm
  have h₂ : τ (ι w) = τ g := (inv_mul_eq_one.1 (by simpa using hx.2)).symm
  simpa [X, Y, h₁, h₂] using hD w

/-- **Extension along a dense homomorphism, for projective coordinate rings.** Let `E` be Hausdorff
and let the coordinate ring of the source be projective over `E`, for instance `E` a field. Let
`ι : W' → W` have dense range, and let an open subgroup of `W` act trivially on the source and on
the target. An L-homomorphism over `W'` is the pull-back of an L-homomorphism over `W` if and only
if its crossed cocycle is the restriction of a continuous crossed cocycle on `W`. The compatibility
of the extended cocycle with the homomorphism of affine groups is automatic. -/
theorem exists_comap_eq_iff [T2Space E] [Module.Projective E A] [SeparatelyContinuousMul W]
    {ι : W' →ₜ* W} (hσ : IsOpen (σ.ker : Set W)) (hτ : IsOpen (τ.ker : Set W)) (hι : DenseRange ι)
    {φ : LHom (σ.comp (ι : W' →* W)) (τ.comp (ι : W' →* W))} :
    (∃ ψ : LHom σ τ, ψ.comap ι = φ) ↔
      ∃ a : CrossedCocycle (pointsAction τ E), Continuous a ∧ ∀ w, a (ι w) = φ.cocycle w :=
  exists_comap_eq_iff_of_isClosed hσ hτ hι fun _ ha f f' ↦
    (CommHopfAlgCat.Hom.isClosed_setOf_smul_eq f f').preimage ha

end Comap

end LHom

end TauCeti.Langlands
