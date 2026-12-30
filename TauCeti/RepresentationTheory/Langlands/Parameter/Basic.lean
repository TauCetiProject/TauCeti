/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.HomConjugation
public import TauCeti.Algebra.GroupAction.OrbitRelQuotient.Map
public import TauCeti.GroupTheory.CrossedCocycle.Splitting
public import TauCeti.RepresentationTheory.Langlands.LGroup.Semisimple
public import TauCeti.Topology.Algebra.Group.ContinuousAut.Basic
import Mathlib.GroupTheory.NoncommCoprod
import TauCeti.Algebra.AlgebraicGroup.Hopf.PointSeparation
import TauCeti.GroupTheory.OrderOfElement.Cauchy

/-!
# Langlands parameters with values in an L-group

Let `K` be a topological field, in practice `ℂ`, and let `G = Spec H` be an affine group over `K`,
in practice the dual group of a reductive group over a local field `F`. Let `W` be a topological
group, in practice the Weil group of `F`, that acts on `G` through a homomorphism `σ : W → Aut H`
with finite image. In practice `σ` factors through the Galois group of a finite extension that
splits the reductive group.

Let `S` be another affine group over `K`. A **Langlands parameter** is a continuous homomorphism

`φ : W × S(K) → G(K) ⋊ W`

over `W`, whose values on `W` are semisimple elements of the L-group and whose restriction to `S(K)`
is given by a homomorphism `S → G` of affine groups. The auxiliary group `S` depends on `F`:

* if `F` is nonarchimedean, then `S = SL₂` and `W × S(K)` is the Langlands group `W_F × SL₂(ℂ)`;
* if `F` is archimedean, then `S` is trivial and the Langlands group is `W_F`;
* for the parameters of Arthur, as in `TauCeti.Langlands.ArthurParameter`, `S` has one more factor
  `SL₂`.

The first two cases are written out in
`TauCeti/RepresentationTheory/Langlands/Parameter/LanglandsGroup.lean`.

The group `G(K)` acts on parameters by conjugation if the multiplication of the L-group is
separately continuous, for example if `σ` factors through a continuous homomorphism to a discrete
group (`TauCeti.Langlands.LGroup.isTopologicalGroup_comp`). The set `Φ` of equivalence classes is
the set of orbits, `TauCeti.Langlands.ParameterClass`. No condition of relevance to an inner form is
imposed.

These parameters differ from `TauCeti.LParameter`, the L-parameters of Fargues and Scholze. Those
are defined on the Weil group alone, for coefficients that carry no topology, and without a
condition of semisimplicity. The parameters `TauCeti.Langlands.AdmissibleParameter` are the case
`S = SL₂` with a condition of finiteness on a subgroup of `W`. If `G` is of finite type, then for
the inertia group of a nonarchimedean local field and `K = ℂ` or `K = ℝ` this condition is
automatic, and the two notions agree, by
`TauCeti.Langlands.Parameter.inertiaAdmissibleParameterEquiv`.

## Main definitions

* `TauCeti.Langlands.Parameter`: Langlands parameters.
* `TauCeti.Langlands.Parameter.algebraicHom`: the homomorphism `S → G` that gives the restriction of
  a parameter to `S(K)`.
* `TauCeti.Langlands.Parameter.ofCommute`: the parameter given by its restrictions to `W` and to
  `S`.
* `TauCeti.Langlands.ParameterClass`: the classes of parameters up to conjugation by `G(K)`.
* `TauCeti.Langlands.Parameter.cocycleEquiv`: parameters as crossed cocycles.
* `TauCeti.Langlands.Parameter.map`, `TauCeti.Langlands.ParameterClass.map`: composition of
  parameters, and of their classes, with a homomorphism of L-groups.

## Main results

* `TauCeti.Langlands.Parameter.commute`: the restrictions to `W` and to `S(K)` commute.
* `TauCeti.Langlands.Parameter.eq_algebraicHom`: if `K` is algebraically closed and `S` is reduced
  and of finite type, then the homomorphism `S → G` is unique.
* `TauCeti.Langlands.Parameter.smul_eq_self`: the central points of `G` that are fixed by `W` act
  trivially on parameters by conjugation.
* `TauCeti.Langlands.Parameter.cocycle_smul`: conjugation is gauge of crossed cocycles.

## References

* A. Borel, *Automorphic L-functions*, §8.
* B. Gross, M. Reeder, *Arithmetic invariants of discrete Langlands parameters*, §3.2.
* T. Haines, *The stable Bernstein center and test functions for Shimura varieties*, §4.
-/

public section

noncomputable section

open CategoryTheory WithConv SemidirectProduct TauCeti.CommHopfAlgCat

namespace TauCeti.Langlands

universe u

variable {K : Type u} [Field K] [TopologicalSpace K] {H : _root_.CommHopfAlgCat.{u} K}
  {W : Type*} [Group W] [TopologicalSpace W]

/-- A **Langlands parameter** with values in the L-group `G(K) ⋊ W` and with auxiliary group `S`: a
continuous homomorphism `W × S(K) → G(K) ⋊ W` over `W` with semisimple values on `W`, whose
restriction to `S(K)` is given by a homomorphism `S → G` of affine groups. For `K = ℂ` and `W` the
Weil group of a local field, these are the L-parameters, with `S = SL₂` over a nonarchimedean field
and `S` trivial over an archimedean one. -/
structure Parameter (σ : W →* Aut H) [Finite σ.range] (S : _root_.CommHopfAlgCat.{u} K) extends
    W × WithConv (S →ₐ[K] K) →ₜ* LGroup σ K where
  /-- The homomorphism lies over `W`. -/
  right_apply' : ∀ x, (toFun x).right = x.1
  /-- The values on `W` are semisimple. -/
  isSemisimple' : ∀ w, LGroup.IsSemisimple (toFun (w, 1))
  /-- The restriction to `S(K)` is algebraic. -/
  exists_algebraic' : ∃ s : H ⟶ S, ∀ g, toFun (1, g) = inl (BialgHom.mapDomain s.hom g)

namespace Parameter

variable {σ : W →* Aut H} [Finite σ.range] {S : _root_.CommHopfAlgCat.{u} K}

instance : FunLike (Parameter σ S) (W × WithConv (S →ₐ[K] K)) (LGroup σ K) where
  coe φ := φ.toContinuousMonoidHom
  coe_injective φ ψ h := by
    cases φ
    cases ψ
    congr
    exact DFunLike.coe_injective h

instance : ContinuousMapClass (Parameter σ S) (W × WithConv (S →ₐ[K] K)) (LGroup σ K) where
  map_continuous φ := φ.toContinuousMonoidHom.continuous

instance : MonoidHomClass (Parameter σ S) (W × WithConv (S →ₐ[K] K)) (LGroup σ K) where
  map_mul φ := map_mul φ.toContinuousMonoidHom
  map_one φ := map_one φ.toContinuousMonoidHom

/-- A parameter is determined by its values. -/
@[ext]
theorem ext {φ ψ : Parameter σ S} (h : ∀ x, φ x = ψ x) : φ = ψ := DFunLike.ext _ _ h

@[simp]
theorem coe_toContinuousMonoidHom (φ : Parameter σ S) : ⇑φ.toContinuousMonoidHom = φ := (rfl)

@[simp]
theorem mk_apply (f : W × WithConv (S →ₐ[K] K) →ₜ* LGroup σ K) (h₁ h₂ h₃)
    (x : W × WithConv (S →ₐ[K] K)) : (⟨f, h₁, h₂, h₃⟩ : Parameter σ S) x = f x := (rfl)

variable (φ : Parameter σ S)

/-- A parameter lies over `W`. -/
@[simp]
theorem right_apply (x : W × WithConv (S →ₐ[K] K)) : (φ x).right = x.1 := φ.right_apply' x

/-- The values of a parameter on `W` are semisimple. -/
@[simp]
theorem isSemisimple (w : W) : LGroup.IsSemisimple (φ (w, 1)) := φ.isSemisimple' w

/-! ### The restrictions to the two factors -/

/-- A homomorphism `S → G` of affine groups, given by a map of coordinate rings, that induces the
restriction of the parameter to `S(K)`. It is unique in the usual cases, by
`TauCeti.Langlands.Parameter.eq_algebraicHom`. -/
def algebraicHom : H ⟶ S := φ.exists_algebraic'.choose

/-- The restriction of a parameter to `S(K)` is induced by `φ.algebraicHom`. -/
theorem apply_one_left (g : WithConv (S →ₐ[K] K)) :
    φ (1, g) = inl (BialgHom.mapDomain φ.algebraicHom.hom g) :=
  φ.exists_algebraic'.choose_spec g

/-- **The restrictions of a parameter to `W` and to `S(K)` commute.** -/
theorem commute (w : W) (g : WithConv (S →ₐ[K] K)) : Commute (φ (w, 1)) (φ (1, g)) :=
  (MonoidHom.commute_inl_inr w g).map φ

/-- A parameter is the product of its restrictions to `W` and to `S(K)`. -/
theorem apply_eq_mul (x : W × WithConv (S →ₐ[K] K)) :
    φ x = φ (x.1, 1) * inl (BialgHom.mapDomain φ.algebraicHom.hom x.2) := by
  rw [← apply_one_left, ← map_mul, Prod.mk_mul_mk, mul_one, one_mul]

/-- Two parameters with the same restriction to `W` and the same homomorphism `S → G` are equal. -/
theorem ext_of_algebraicHom {φ ψ : Parameter σ S} (h : ∀ w, φ (w, 1) = ψ (w, 1))
    (h' : φ.algebraicHom = ψ.algebraicHom) : φ = ψ :=
  ext fun x ↦ by rw [apply_eq_mul, h, h', ← apply_eq_mul]

/-- **Uniqueness of the homomorphism `S → G`.** If `K` is algebraically closed and `S` is reduced
and of finite type, as `SL₂` is, then the restriction of a parameter to `S(K)` determines the
homomorphism of affine groups that induces it. -/
theorem eq_algebraicHom [IsAlgClosed K] [Algebra.FiniteType K S] [IsReduced S] {s : H ⟶ S}
    (h : ∀ g, φ (1, g) = inl (BialgHom.mapDomain s.hom g)) : s = φ.algebraicHom :=
  _root_.CommHopfAlgCat.hom_ext <| BialgHom.ext_of_forall_mapDomain_eq K fun g ↦
    inl_injective ((h g).symm.trans (φ.apply_one_left g))

section OfCommute

variable [ContinuousMul (WithConv (H →ₐ[K] K))]

/-- The parameter `(w, g) ↦ r w * s g` given by a continuous homomorphism `r : W → G(K) ⋊ W` over
`W` with semisimple values and a homomorphism `s : S → G` of affine groups whose values on
`K`-points commute with those of `r`. The action of `W` on `G(K)` does not have to be continuous. -/
def ofCommute (r : W →ₜ* LGroup σ K) (hr : ∀ w, (r w).right = w)
    (hs : ∀ w, LGroup.IsSemisimple (r w)) (s : H ⟶ S)
    (hc : ∀ w g, Commute (r w) (inl (BialgHom.mapDomain s.hom g))) : Parameter σ S where
  toMonoidHom := (r : W →* LGroup σ K).noncommCoprod
    ((inl : _ →* LGroup σ K).comp (BialgHom.mapDomain s.hom)) fun w g ↦ hc w g
  continuous_toFun := by
    -- In the order `s g * r w` the action of `W` does not occur in the `G(K)`-coordinate.
    refine (((BialgHom.continuous_mapDomain s.hom).comp continuous_snd).mul
      (continuous_left.comp (r.continuous.comp continuous_fst))).semidirectProduct_mk
      continuous_fst |>.congr fun x ↦ ((hc x.1 x.2).eq.trans ?_).symm
    exact SemidirectProduct.ext (by simp) (by simp [hr])
  right_apply' x := by simp [hr]
  isSemisimple' w := by simpa [-BialgHom.mapDomain_apply] using hs w
  exists_algebraic' := ⟨s, fun g ↦ by simp⟩

variable {r : W →ₜ* LGroup σ K} (hr : ∀ w, (r w).right = w)
  (hs : ∀ w, LGroup.IsSemisimple (r w)) {s : H ⟶ S}
  (hc : ∀ w g, Commute (r w) (inl (BialgHom.mapDomain s.hom g)))

theorem ofCommute_apply (x : W × WithConv (S →ₐ[K] K)) :
    ofCommute r hr hs s hc x = r x.1 * inl (BialgHom.mapDomain s.hom x.2) := (rfl)

@[simp]
theorem ofCommute_apply_one_right (w : W) : ofCommute r hr hs s hc (w, 1) = r w := by
  rw [ofCommute_apply, map_one, map_one, mul_one]

@[simp]
theorem ofCommute_apply_one_left (g : WithConv (S →ₐ[K] K)) :
    ofCommute r hr hs s hc (1, g) = inl (BialgHom.mapDomain s.hom g) := by
  rw [ofCommute_apply, map_one, one_mul]

/-- In the usual cases `ofCommute` recovers the homomorphism `S → G` from which it is built. -/
@[simp]
theorem algebraicHom_ofCommute [IsAlgClosed K] [Algebra.FiniteType K S] [IsReduced S] :
    (ofCommute r hr hs s hc).algebraicHom = s :=
  ((ofCommute r hr hs s hc).eq_algebraicHom (ofCommute_apply_one_left hr hs hc)).symm

end OfCommute

/-! ### Conjugation -/

section Conj

variable [SeparatelyContinuousMul (LGroup σ K)]

/-- Conjugation of a parameter by a point of `G`. -/
instance : SMul (WithConv (H →ₐ[K] K)) (Parameter σ S) where
  smul h φ :=
    { (ContinuousAut.conj (inl h : LGroup σ K)).toContinuousMonoidHom.comp
        φ.toContinuousMonoidHom with
      right_apply' x := by simp
      isSemisimple' w :=
        (congrArg LGroup.IsSemisimple (ContinuousAut.conj_apply (inl h) (φ (w, 1)))).mpr <|
          (LGroup.isSemisimple_conj_iff _ _).mpr (φ.isSemisimple w)
      exists_algebraic' :=
        -- The action on homomorphisms `S → G` is stated for `HopfAlgebra.points`, which is `G(K)`
        -- by definition.
        let h' : HopfAlgebra.points (R := K) (H := H) (CommAlgCat.of K K) := h
        ⟨h' • φ.algebraicHom, fun g ↦ (ContinuousAut.conj_apply (inl h) (φ (1, g))).trans <| by
          rw [apply_one_left, ← map_inv, ← map_mul, ← map_mul,
            _root_.CommHopfAlgCat.Hom.mapDomain_smul_apply_self]⟩ }

/-- Conjugation of a parameter by `h` conjugates its values by `(h, 1)`. -/
@[simp]
theorem smul_apply (h : WithConv (H →ₐ[K] K)) (φ : Parameter σ S)
    (x : W × WithConv (S →ₐ[K] K)) : (h • φ) x = inl h * φ x * (inl h)⁻¹ :=
  ContinuousAut.conj_apply (inl h) (φ x)

/-- The action of `G(K)` on parameters by conjugation. -/
instance : MulAction (WithConv (H →ₐ[K] K)) (Parameter σ S) where
  one_smul φ := ext fun x ↦ by simp
  mul_smul g h φ := ext fun x ↦ by simp [mul_assoc]

/-- **The central points of `G` that are fixed by `W` stabilize every parameter.** If `G` is
commutative and `W` acts trivially on it, then this holds for all points. -/
theorem smul_eq_self {h : WithConv (H →ₐ[K] K)}
    (hc : h ∈ Subgroup.center (WithConv (H →ₐ[K] K))) (hW : ∀ w, pointsAction σ K w h = h)
    (φ : Parameter σ S) : h • φ = φ :=
  ext fun x ↦ SemidirectProduct.ext
    (by simp [hW, ← Subgroup.mem_center_iff.mp hc (φ x).left]) (by simp)

/-- The homomorphism `S → G` of a conjugate of a parameter is the conjugate homomorphism. -/
@[simp]
theorem algebraicHom_smul [IsAlgClosed K] [Algebra.FiniteType K S] [IsReduced S]
    (h : HopfAlgebra.points (R := K) (H := H) (CommAlgCat.of K K)) (φ : Parameter σ S) :
    Parameter.algebraicHom ((h : WithConv (H →ₐ[K] K)) • φ) = h • φ.algebraicHom :=
  (eq_algebraicHom _ fun g ↦ by
    rw [smul_apply, apply_one_left, ← map_inv, ← map_mul, ← map_mul,
      _root_.CommHopfAlgCat.Hom.mapDomain_smul_apply_self]).symm

end Conj

/-! ### Crossed cocycles -/

/-- The `G(K)`-coordinate of a parameter, as a crossed cocycle of `W × S(K)`, which acts on `G(K)`
through `W`. -/
def cocycle :
    CrossedCocycle ((pointsAction σ K).comp (MonoidHom.fst W (WithConv (S →ₐ[K] K)))) :=
  .ofSemidirectHom (φ : _ →* _) <| MonoidHom.ext fun x ↦ by simp

@[simp]
theorem cocycle_apply (x : W × WithConv (S →ₐ[K] K)) : φ.cocycle x = (φ x).left :=
  CrossedCocycle.ofSemidirectHom_apply _ _ _

/-- The crossed cocycle of a parameter is continuous. -/
theorem continuous_cocycle : Continuous φ.cocycle :=
  (continuous_left.comp (map_continuous φ)).congr fun x ↦ (φ.cocycle_apply x).symm

/-- **Parameters as crossed cocycles.** The `G(K)`-coordinate identifies Langlands parameters with
the continuous crossed cocycles `c : W × S(K) → G(K)` such that `(c w, w)` is semisimple for all `w`
in `W` and the restriction of `c` to `S(K)` is given by a homomorphism `S → G`. -/
def cocycleEquiv : Parameter σ S ≃
    {c : CrossedCocycle ((pointsAction σ K).comp (MonoidHom.fst W (WithConv (S →ₐ[K] K)))) //
      Continuous c ∧ (∀ w, LGroup.IsSemisimple
        (⟨c (w, 1), w⟩ : LGroup σ K)) ∧
      ∃ s : H ⟶ S, ∀ g, c (1, g) = BialgHom.mapDomain s.hom g} where
  toFun φ := ⟨φ.cocycle, φ.continuous_cocycle, fun w ↦ by
      convert φ.isSemisimple w
      exacts [φ.cocycle_apply _, (φ.right_apply (w, 1)).symm],
    φ.algebraicHom, fun g ↦ by rw [cocycle_apply, apply_one_left, left_inl]⟩
  invFun c :=
    { toMonoidHom := c.val.toSemidirectHom
      continuous_toFun := (c.property.1.semidirectProduct_mk continuous_fst).congr fun x ↦
        (c.val.toSemidirectHom_apply x).symm
      right_apply' := c.val.right_toSemidirectHom
      isSemisimple' w := (congrArg LGroup.IsSemisimple (c.val.toSemidirectHom_apply (w, 1))).mpr
        (c.property.2.1 w)
      exists_algebraic' := c.property.2.2.imp fun s hs g ↦
        (c.val.toSemidirectHom_apply (1, g)).trans <|
          SemidirectProduct.ext ((hs g).trans (left_inl _).symm) (right_inl _).symm }
  left_inv φ := ext fun x ↦ (φ.cocycle.toSemidirectHom_apply x).trans <|
    SemidirectProduct.ext (φ.cocycle_apply x) (φ.right_apply x).symm
  right_inv c := Subtype.ext <| CrossedCocycle.ext fun x ↦
    (cocycle_apply _ x).trans (c.val.left_toSemidirectHom x)

@[simp]
theorem coe_cocycleEquiv_apply : (cocycleEquiv φ).val = φ.cocycle := (rfl)

/-- The parameter attached to a crossed cocycle `c` is `(w, g) ↦ (c (w, g), w)`. -/
@[simp]
theorem cocycleEquiv_symm_apply (c) (x : W × WithConv (S →ₐ[K] K)) :
    (cocycleEquiv (σ := σ) (S := S)).symm c x = ⟨c.val x, x.1⟩ :=
  c.val.toSemidirectHom_apply x

/-- Conjugation of parameters is gauge of crossed cocycles. -/
@[simp]
theorem cocycle_smul [SeparatelyContinuousMul (LGroup σ K)] (h : WithConv (H →ₐ[K] K)) :
    (h • φ).cocycle = h • φ.cocycle :=
  CrossedCocycle.ext fun x ↦ by simp [mul_assoc]

/-! ### Homomorphisms of L-groups -/

section Map

variable [PerfectField K] {H' : _root_.CommHopfAlgCat.{u} K} {σ' : W →* Aut H'} [Finite σ'.range]
  [NeZero (Nat.card σ'.range : K)] (f : H' ⟶ H)
  (hf : ∀ w, (σ' w).asIso.hom ≫ f = f ≫ (σ w).asIso.hom)

/-- **Functoriality in the L-group.** Let `G → G'` be a `W`-equivariant homomorphism of affine
groups over a perfect field `K`, such that the order of the finite group of automorphisms by which
`W` acts on `G'` is nonzero in `K`. The composite of a parameter with the induced homomorphism
`G(K) ⋊ W → G'(K) ⋊ W` is a parameter. The assumptions on `K` hold in characteristic zero. -/
def map : Parameter σ' S where
  toContinuousMonoidHom :=
    (⟨LGroup.map f (.id W) hf K, LGroup.continuous_map f (.id W) hf K continuous_id⟩ :
      LGroup σ K →ₜ* LGroup σ' K).comp φ.toContinuousMonoidHom
  right_apply' x := (LGroup.map_right ..).trans (φ.right_apply x)
  isSemisimple' w := (φ.isSemisimple w).map (f := .id W) hf
    (σ'.range.natCast_orderOf_ne_zero ⟨_, rfl⟩ (NeZero.ne _))
  exists_algebraic' := ⟨f ≫ φ.algebraicHom, fun g ↦
    (congrArg (LGroup.map f (.id W) hf K) (φ.apply_one_left g)).trans <| by
      rw [LGroup.map_inl, _root_.CommHopfAlgCat.hom_comp, BialgHom.mapDomain_comp,
        MonoidHom.comp_apply]⟩

@[simp]
theorem map_apply (x : W × WithConv (S →ₐ[K] K)) :
    φ.map f hf x = LGroup.map f (.id W) hf K (φ x) := (rfl)

/-- The homomorphism `S → G'` of the image of a parameter under a homomorphism `G → G'` is the
composite `S → G → G'`. -/
@[simp]
theorem algebraicHom_map [IsAlgClosed K] [Algebra.FiniteType K S] [IsReduced S] :
    (φ.map f hf).algebraicHom = f ≫ φ.algebraicHom :=
  (eq_algebraicHom _ fun g ↦ by
    rw [map_apply, apply_one_left, LGroup.map_inl, _root_.CommHopfAlgCat.hom_comp,
      BialgHom.mapDomain_comp, MonoidHom.comp_apply]).symm

/-- The identity of `G` induces the identity on parameters. -/
@[simp]
theorem map_id [NeZero (Nat.card σ.range : K)] : φ.map (𝟙 H) (fun _ ↦ by simp) = φ :=
  ext fun x ↦ by rw [map_apply, LGroup.map_id, MonoidHom.id_apply]

/-- The composite of `G → G'` and `G' → G''` induces the composite map on parameters. -/
@[simp]
theorem map_map {H'' : _root_.CommHopfAlgCat.{u} K} {σ'' : W →* Aut H''} [Finite σ''.range]
    [NeZero (Nat.card σ''.range : K)] (f' : H'' ⟶ H')
    (hf' : ∀ w, (σ'' w).asIso.hom ≫ f' = f' ≫ (σ' w).asIso.hom) :
    (φ.map f hf).map f' hf' =
      φ.map (f' ≫ f) (fun w ↦ by rw [reassoc_of% (hf' w), hf w, Category.assoc]) :=
  ext fun x ↦ DFunLike.congr_fun (LGroup.map_comp_map f (.id W) hf K f' (.id W) hf') (φ x)

/-- Composition with a homomorphism of L-groups is compatible with conjugation. -/
@[simp]
theorem map_smul [SeparatelyContinuousMul (LGroup σ K)] [SeparatelyContinuousMul (LGroup σ' K)]
    (h : WithConv (H →ₐ[K] K)) :
    (h • φ).map f hf = BialgHom.mapDomain f.hom h • φ.map f hf :=
  ext fun x ↦ by simp [-BialgHom.mapDomain_apply]

end Map

end Parameter

/-- The set `Φ` of **classes of Langlands parameters** up to conjugation by `G(K)`. -/
abbrev ParameterClass (σ : W →* Aut H) [Finite σ.range] [SeparatelyContinuousMul (LGroup σ K)]
    (S : _root_.CommHopfAlgCat.{u} K) : Type _ :=
  MulAction.orbitRel.Quotient (WithConv (H →ₐ[K] K)) (Parameter σ S)

namespace ParameterClass

variable {S : _root_.CommHopfAlgCat.{u} K} [PerfectField K]
  {σ : W →* Aut H} [Finite σ.range]
  [SeparatelyContinuousMul (LGroup σ K)]
  {H' : _root_.CommHopfAlgCat.{u} K} {σ' : W →* Aut H'} [Finite σ'.range]
  [SeparatelyContinuousMul (LGroup σ' K)] [NeZero (Nat.card σ'.range : K)] (f : H' ⟶ H)
  (hf : ∀ w, (σ' w).asIso.hom ≫ f = f ≫ (σ w).asIso.hom)

/-- **Functoriality of the classes of parameters in the L-group**: the map induced by
`TauCeti.Langlands.Parameter.map`. -/
def map : ParameterClass σ S → ParameterClass σ' S :=
  MulActionHom.orbitRelQuotientMap (σ := BialgHom.mapDomain f.hom)
    ⟨fun φ ↦ φ.map f hf, fun h φ ↦ φ.map_smul f hf h⟩

@[simp]
theorem map_mk (φ : Parameter σ S) :
    map f hf (Quotient.mk _ φ) = Quotient.mk _ (φ.map f hf) :=
  MulActionHom.orbitRelQuotientMap_mk _ φ

/-- The identity of `G` induces the identity on classes of parameters. -/
@[simp]
theorem map_id [NeZero (Nat.card σ.range : K)] (c : ParameterClass σ S) :
    map (𝟙 H) (fun _ ↦ by simp) c = c := by
  induction c using Quotient.inductionOn with
  | h φ => rw [map_mk, Parameter.map_id]

/-- The composite of `G → G'` and `G' → G''` induces the composite map on classes of parameters. -/
@[simp]
theorem map_map {H'' : _root_.CommHopfAlgCat.{u} K} {σ'' : W →* Aut H''} [Finite σ''.range]
    [SeparatelyContinuousMul (LGroup σ'' K)] [NeZero (Nat.card σ''.range : K)] (f' : H'' ⟶ H')
    (hf' : ∀ w, (σ'' w).asIso.hom ≫ f' = f' ≫ (σ' w).asIso.hom) (c : ParameterClass σ S) :
    map f' hf' (map f hf c) =
      map (f' ≫ f) (fun w ↦ by rw [reassoc_of% (hf' w), hf w, Category.assoc]) c := by
  induction c using Quotient.inductionOn with
  | h φ => rw [map_mk, map_mk, map_mk, Parameter.map_map]

end ParameterClass

end TauCeti.Langlands
