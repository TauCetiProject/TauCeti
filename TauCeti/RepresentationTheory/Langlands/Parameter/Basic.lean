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
import Mathlib.GroupTheory.NoncommCoprod
import TauCeti.GroupTheory.OrderOfElement.Cauchy
import TauCeti.RingTheory.FiniteType.PointSeparation

/-!
# Langlands parameters with values in an L-group

Let `K` be a topological field, in practice `ℂ`, and let `G = Spec H` be an affine group over `K`,
in practice the dual group of a reductive group over a local field `F`. Let `W` be a topological
group, in practice the Weil group of `F`, that acts on `G` through a continuous homomorphism
`η : W → Q` to a discrete group and an action `ρ` of `Q` with finite image. Then `Q` can be the
Galois group of a finite extension that splits the reductive group.

Let `S` be another affine group over `K`. A **Langlands parameter** is a continuous homomorphism

`φ : W × S(K) → G(K) ⋊ W`

over `W`, whose values on `W` are semisimple elements of the L-group and whose restriction to `S(K)`
is given by a homomorphism `S → G` of affine groups. The auxiliary group `S` depends on `F`:

* if `F` is nonarchimedean, then `S = SL₂` and `W × S(K)` is the Langlands group `W_F × SL₂(ℂ)`;
* if `F` is archimedean, then `S` is trivial and the Langlands group is `W_F`;
* for the parameters of Arthur, `S` has one more factor `SL₂`.

The first two cases are written out in
`TauCeti/RepresentationTheory/Langlands/Parameter/LanglandsGroup.lean`.

The group `G(K)` acts on parameters by conjugation, and the set `Φ` of equivalence classes is the
set of orbits, `TauCeti.Langlands.ParameterClass`. No condition of relevance to an inner form is
imposed.

These parameters differ from `TauCeti.LParameter`, the L-parameters of Fargues and Scholze. Those
are defined on the Weil group alone, for coefficients that carry no topology, and without a
condition of semisimplicity. The parameters `TauCeti.Langlands.AdmissibleParameter` are the case
`S = SL₂` with a condition of finiteness on a subgroup of `W`. For the inertia group of a
nonarchimedean local field and `K = ℂ` this condition is automatic, and the two notions agree, by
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
  {W Q : Type*} [Group W] [TopologicalSpace W] [Group Q] [TopologicalSpace Q]

/-- A **Langlands parameter** with values in the L-group `G(K) ⋊ W` and with auxiliary group `S`: a
continuous homomorphism `W × S(K) → G(K) ⋊ W` over `W` with semisimple values on `W`, whose
restriction to `S(K)` is given by a homomorphism `S → G` of affine groups. For `K = ℂ` and `W` the
Weil group of a local field, these are the L-parameters, with `S = SL₂` over a nonarchimedean field
and `S` trivial over an archimedean one. -/
structure Parameter (ρ : Q →* Aut H) [Finite ρ.range] (η : W →ₜ* Q)
    (S : _root_.CommHopfAlgCat.{u} K) extends
    W × WithConv (S →ₐ[K] K) →ₜ* LGroup (ρ.comp (η : W →* Q)) K where
  /-- The homomorphism lies over `W`. -/
  right_apply' : ∀ x, (toFun x).right = x.1
  /-- The values on `W` are semisimple. -/
  isSemisimple' : ∀ w, LGroup.IsSemisimple (toFun (w, 1))
  /-- The restriction to `S(K)` is algebraic. -/
  exists_algebraic' : ∃ s : H ⟶ S, ∀ g, toFun (1, g) = inl (BialgHom.mapDomain s.hom g)

namespace Parameter

variable {ρ : Q →* Aut H} [Finite ρ.range] {η : W →ₜ* Q} {S : _root_.CommHopfAlgCat.{u} K}

instance : FunLike (Parameter ρ η S) (W × WithConv (S →ₐ[K] K))
    (LGroup (ρ.comp (η : W →* Q)) K) where
  coe φ := φ.toContinuousMonoidHom
  coe_injective φ ψ h := by
    cases φ
    cases ψ
    congr
    exact DFunLike.coe_injective h

instance : ContinuousMapClass (Parameter ρ η S) (W × WithConv (S →ₐ[K] K))
    (LGroup (ρ.comp (η : W →* Q)) K) where
  map_continuous φ := φ.toContinuousMonoidHom.continuous

instance : MonoidHomClass (Parameter ρ η S) (W × WithConv (S →ₐ[K] K))
    (LGroup (ρ.comp (η : W →* Q)) K) where
  map_mul φ := map_mul φ.toContinuousMonoidHom
  map_one φ := map_one φ.toContinuousMonoidHom

/-- A parameter is determined by its values. -/
@[ext]
theorem ext {φ ψ : Parameter ρ η S} (h : ∀ x, φ x = ψ x) : φ = ψ := DFunLike.ext _ _ h

@[simp]
theorem coe_toContinuousMonoidHom (φ : Parameter ρ η S) : ⇑φ.toContinuousMonoidHom = φ := (rfl)

@[simp]
theorem mk_apply (f : W × WithConv (S →ₐ[K] K) →ₜ* LGroup (ρ.comp (η : W →* Q)) K) (h₁ h₂ h₃)
    (x : W × WithConv (S →ₐ[K] K)) : (⟨f, h₁, h₂, h₃⟩ : Parameter ρ η S) x = f x := (rfl)

variable (φ : Parameter ρ η S)

/-- A parameter lies over `W`. -/
@[simp]
theorem right_apply (x : W × WithConv (S →ₐ[K] K)) : (φ x).right = x.1 := φ.right_apply' x

/-- The values of a parameter on `W` are semisimple. -/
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
theorem ext_of_algebraicHom {φ ψ : Parameter ρ η S} (h : ∀ w, φ (w, 1) = ψ (w, 1))
    (h' : φ.algebraicHom = ψ.algebraicHom) : φ = ψ :=
  ext fun x ↦ by rw [apply_eq_mul, h, h', ← apply_eq_mul]

/-- **Uniqueness of the homomorphism `S → G`.** If `K` is algebraically closed and `S` is reduced
and of finite type, as `SL₂` is, then the restriction of a parameter to `S(K)` determines the
homomorphism of affine groups that induces it. -/
theorem eq_algebraicHom [IsAlgClosed K] [Algebra.FiniteType K S] [IsReduced S] {s : H ⟶ S}
    (h : ∀ g, φ (1, g) = inl (BialgHom.mapDomain s.hom g)) : s = φ.algebraicHom := by
  refine ConcreteCategory.hom_ext _ _ fun x ↦
    eq_of_forall_algHom_apply_eq (k := K) (K := K) fun f ↦ ?_
  have hf := inl_injective ((h (toConv f)).symm.trans (φ.apply_one_left (toConv f)))
  simpa only [BialgHom.mapDomain_apply_apply, ofConv_toConv] using congr(($hf).ofConv x)

section Topological

variable [DiscreteTopology Q] [IsTopologicalGroup W] [IsTopologicalSemiring K]

/-- The parameter `(w, g) ↦ r w * s g` given by a continuous homomorphism `r : W → G(K) ⋊ W` over
`W` with semisimple values and a homomorphism `s : S → G` of affine groups whose values on
`K`-points commute with those of `r`. -/
def ofCommute (r : W →ₜ* LGroup (ρ.comp (η : W →* Q)) K) (hr : ∀ w, (r w).right = w)
    (hs : ∀ w, LGroup.IsSemisimple (r w)) (s : H ⟶ S)
    (hc : ∀ w g, Commute (r w) (inl (BialgHom.mapDomain s.hom g))) : Parameter ρ η S where
  toMonoidHom := (r : W →* LGroup (ρ.comp (η : W →* Q)) K).noncommCoprod
    ((inl : _ →* LGroup (ρ.comp (η : W →* Q)) K).comp (BialgHom.mapDomain s.hom)) fun w g ↦ hc w g
  continuous_toFun := (r.continuous.comp continuous_fst).mul
    (continuous_inl.comp ((BialgHom.continuous_mapDomain _).comp continuous_snd))
  right_apply' x := by simp [hr]
  isSemisimple' w := by simpa [-BialgHom.mapDomain_apply] using hs w
  exists_algebraic' := ⟨s, fun g ↦ by simp⟩

variable {r : W →ₜ* LGroup (ρ.comp (η : W →* Q)) K} (hr : ∀ w, (r w).right = w)
  (hs : ∀ w, LGroup.IsSemisimple (r w)) {s : H ⟶ S}
  (hc : ∀ w g, Commute (r w) (inl (BialgHom.mapDomain s.hom g)))

theorem ofCommute_apply (x : W × WithConv (S →ₐ[K] K)) :
    ofCommute r hr hs s hc x = r x.1 * inl (BialgHom.mapDomain s.hom x.2) := (rfl)

@[simp]
theorem ofCommute_apply_one_right (w : W) : ofCommute r hr hs s hc (w, 1) = r w := by
  rw [ofCommute_apply, map_one, map_one, mul_one]

/-- In the usual cases `ofCommute` recovers the homomorphism `S → G` from which it is built. -/
@[simp]
theorem algebraicHom_ofCommute [IsAlgClosed K] [Algebra.FiniteType K S] [IsReduced S] :
    (ofCommute r hr hs s hc).algebraicHom = s :=
  ((ofCommute r hr hs s hc).eq_algebraicHom fun g ↦ by
    rw [ofCommute_apply, map_one, one_mul]).symm

/-! ### Conjugation -/

omit [TopologicalSpace K] in
/-- The conjugate of a homomorphism `S → G` by a point `h` of `G` conjugates the values on
`K`-points by `h`. -/
-- `HopfAlgebra.points` at `CommAlgCat.of K K` is the group `G(K)` by definition. The action on
-- homomorphisms `S → G` and its evaluation are stated for that spelling.
private theorem mapDomain_smul_hom (s : H ⟶ S)
    (h : HopfAlgebra.points (R := K) (H := H) (CommAlgCat.of K K)) (g : WithConv (S →ₐ[K] K)) :
    BialgHom.mapDomain (h • s).hom g = (h : WithConv (H →ₐ[K] K)) * BialgHom.mapDomain s.hom g *
      (h : WithConv (H →ₐ[K] K))⁻¹ := by
  have hg := _root_.CommHopfAlgCat.Hom.mapDomain_smul_apply s h (CommAlgCat.of K K) g
  rwa [HopfAlgebra.extendPoint_self] at hg

/-- Conjugation of a parameter by a point of `G`. -/
instance : SMul (WithConv (H →ₐ[K] K)) (Parameter ρ η S) where
  smul h φ :=
    { toFun x := inl h * φ x * (inl h)⁻¹
      map_one' := by simp
      map_mul' x y := by simp [mul_assoc]
      continuous_toFun := (continuous_const.mul (map_continuous φ)).mul continuous_const
      right_apply' x := by simp
      isSemisimple' w := (LGroup.isSemisimple_conj_iff _ _).mpr (φ.isSemisimple w)
      exists_algebraic' :=
        -- The action on homomorphisms `S → G` is stated for `HopfAlgebra.points`, which is `G(K)`
        -- by definition.
        let h' : HopfAlgebra.points (R := K) (H := H) (CommAlgCat.of K K) := h
        ⟨h' • φ.algebraicHom, fun g ↦ by
          rw [apply_one_left, ← map_inv, ← map_mul, ← map_mul, mapDomain_smul_hom]⟩ }

/-- Conjugation of a parameter by `h` conjugates its values by `(h, 1)`. -/
@[simp]
theorem smul_apply (h : WithConv (H →ₐ[K] K)) (φ : Parameter ρ η S)
    (x : W × WithConv (S →ₐ[K] K)) : (h • φ) x = inl h * φ x * (inl h)⁻¹ := (rfl)

/-- The action of `G(K)` on parameters by conjugation. -/
instance : MulAction (WithConv (H →ₐ[K] K)) (Parameter ρ η S) where
  one_smul φ := ext fun x ↦ by simp
  mul_smul g h φ := ext fun x ↦ by simp [mul_assoc]

/-- The homomorphism `S → G` of a conjugate of a parameter is the conjugate homomorphism. -/
@[simp]
theorem algebraicHom_smul [IsAlgClosed K] [Algebra.FiniteType K S] [IsReduced S]
    (h : HopfAlgebra.points (R := K) (H := H) (CommAlgCat.of K K)) (φ : Parameter ρ η S) :
    Parameter.algebraicHom ((h : WithConv (H →ₐ[K] K)) • φ) = h • φ.algebraicHom :=
  (eq_algebraicHom _ fun g ↦ by
    rw [smul_apply, apply_one_left, ← map_inv, ← map_mul, ← map_mul, mapDomain_smul_hom]).symm

end Topological

/-! ### Crossed cocycles -/

/-- The `G(K)`-coordinate of a parameter, as a crossed cocycle of `W × S(K)`, which acts on `G(K)`
through `W`. -/
def cocycle : CrossedCocycle ((pointsAction (ρ.comp (η : W →* Q)) K).comp
    (MonoidHom.fst W (WithConv (S →ₐ[K] K)))) :=
  .ofSemidirectHom (φ : _ →* _) <| MonoidHom.ext fun x ↦ by simp

@[simp]
theorem cocycle_apply (x : W × WithConv (S →ₐ[K] K)) : φ.cocycle x = (φ x).left :=
  CrossedCocycle.ofSemidirectHom_apply _ _ _

/-- **Parameters as crossed cocycles.** The `G(K)`-coordinate identifies Langlands parameters with
the continuous crossed cocycles `c : W × S(K) → G(K)` such that `(c w, w)` is semisimple for all `w`
in `W` and the restriction of `c` to `S(K)` is given by a homomorphism `S → G`. -/
def cocycleEquiv : Parameter ρ η S ≃
    {c : CrossedCocycle ((pointsAction (ρ.comp (η : W →* Q)) K).comp
        (MonoidHom.fst W (WithConv (S →ₐ[K] K)))) //
      Continuous c ∧ (∀ w, LGroup.IsSemisimple
        (⟨c (w, 1), w⟩ : LGroup (ρ.comp (η : W →* Q)) K)) ∧
      ∃ s : H ⟶ S, ∀ g, c (1, g) = BialgHom.mapDomain s.hom g} where
  toFun φ := ⟨φ.cocycle,
    (continuous_left.comp (map_continuous φ)).congr fun x ↦ (φ.cocycle_apply x).symm,
    fun w ↦ by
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
    (cocycleEquiv (ρ := ρ) (η := η) (S := S)).symm c x = ⟨c.val x, x.1⟩ :=
  c.val.toSemidirectHom_apply x

/-- Conjugation of parameters is gauge of crossed cocycles. -/
@[simp]
theorem cocycle_smul [DiscreteTopology Q] [IsTopologicalGroup W] [IsTopologicalSemiring K]
    (h : WithConv (H →ₐ[K] K)) : (h • φ).cocycle = h • φ.cocycle :=
  CrossedCocycle.ext fun x ↦ by simp [mul_assoc]

/-! ### Homomorphisms of L-groups -/

section Map

variable [PerfectField K] [NeZero (Nat.card (ρ.comp (η : W →* Q)).range : K)]
  {H' : _root_.CommHopfAlgCat.{u} K} {Q' : Type*} [Group Q'] [TopologicalSpace Q']
  {ρ' : Q' →* Aut H'} [Finite ρ'.range] {η' : W →ₜ* Q'}
  [NeZero (Nat.card (ρ'.comp (η' : W →* Q')).range : K)] (f : H' ⟶ H)
  (hf : ∀ w, (ρ' (η' w)).asIso.hom ≫ f = f ≫ (ρ (η w)).asIso.hom)

/-- **Functoriality in the L-group.** Let `G → G'` be a `W`-equivariant homomorphism of affine
groups over a perfect field `K`, such that `W` acts on `G` and on `G'` through finite groups of
automorphisms of order nonzero in `K`. The composite of a parameter with the induced homomorphism
`G(K) ⋊ W → G'(K) ⋊ W` is a parameter. The assumptions on `K` hold in characteristic zero. -/
def map : Parameter ρ' η' S where
  toFun x := LGroup.map (σ := ρ.comp (η : W →* Q)) (σ' := ρ'.comp (η' : W →* Q')) f (.id W) hf K
    (φ x)
  map_one' := by rw [map_one, map_one]
  map_mul' x y := by rw [map_mul, map_mul]
  continuous_toFun := (LGroup.continuous_map f (.id W) hf K continuous_id).comp (map_continuous φ)
  right_apply' x := by simp
  isSemisimple' w := (φ.isSemisimple w).map (f := .id W) hf
    ((ρ.comp (η : W →* Q)).range.natCast_orderOf_ne_zero ⟨_, rfl⟩ (NeZero.ne _))
    ((ρ'.comp (η' : W →* Q')).range.natCast_orderOf_ne_zero ⟨_, rfl⟩ (NeZero.ne _))
  exists_algebraic' := ⟨f ≫ φ.algebraicHom, fun g ↦ by
    rw [apply_one_left, LGroup.map_inl, _root_.CommHopfAlgCat.hom_comp, BialgHom.mapDomain_comp,
      MonoidHom.comp_apply]⟩

@[simp]
theorem map_apply (x : W × WithConv (S →ₐ[K] K)) :
    φ.map f hf x = LGroup.map (σ := ρ.comp (η : W →* Q)) (σ' := ρ'.comp (η' : W →* Q')) f (.id W)
      hf K (φ x) := (rfl)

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
theorem map_id : φ.map (𝟙 H) (fun _ ↦ by simp) = φ :=
  ext fun x ↦ by rw [map_apply, LGroup.map_id, MonoidHom.id_apply]

/-- The composite of `G → G'` and `G' → G''` induces the composite map on parameters. -/
@[simp]
theorem map_map {H'' : _root_.CommHopfAlgCat.{u} K} {Q'' : Type*} [Group Q''] [TopologicalSpace Q'']
    {ρ'' : Q'' →* Aut H''} [Finite ρ''.range] {η'' : W →ₜ* Q''}
    [NeZero (Nat.card (ρ''.comp (η'' : W →* Q'')).range : K)] (f' : H'' ⟶ H')
    (hf' : ∀ w, (ρ'' (η'' w)).asIso.hom ≫ f' = f' ≫ (ρ' (η' w)).asIso.hom) :
    (φ.map f hf).map f' hf' =
      φ.map (f' ≫ f) (fun w ↦ by rw [reassoc_of% (hf' w), hf w, Category.assoc]) :=
  ext fun x ↦ SemidirectProduct.ext (by simp [BialgHom.mapDomain_comp]) (by simp)

/-- Composition with a homomorphism of L-groups is compatible with conjugation. -/
@[simp]
theorem map_smul [DiscreteTopology Q] [DiscreteTopology Q'] [IsTopologicalGroup W]
    [IsTopologicalSemiring K] (h : WithConv (H →ₐ[K] K)) :
    (h • φ).map f hf = BialgHom.mapDomain f.hom h • φ.map f hf :=
  ext fun x ↦ by simp [-BialgHom.mapDomain_apply]

end Map

end Parameter

section ParameterClass

variable [DiscreteTopology Q] [IsTopologicalGroup W] [IsTopologicalSemiring K]

/-- The set `Φ` of **classes of Langlands parameters** up to conjugation by `G(K)`. -/
abbrev ParameterClass (ρ : Q →* Aut H) [Finite ρ.range] (η : W →ₜ* Q)
    (S : _root_.CommHopfAlgCat.{u} K) : Type _ :=
  MulAction.orbitRel.Quotient (WithConv (H →ₐ[K] K)) (Parameter ρ η S)

namespace ParameterClass

variable {S : _root_.CommHopfAlgCat.{u} K} [PerfectField K]
  {ρ : Q →* Aut H} [Finite ρ.range] {η : W →ₜ* Q}
  [NeZero (Nat.card (ρ.comp (η : W →* Q)).range : K)]
  {H' : _root_.CommHopfAlgCat.{u} K} {Q' : Type*} [Group Q'] [TopologicalSpace Q']
  [DiscreteTopology Q'] {ρ' : Q' →* Aut H'} [Finite ρ'.range] {η' : W →ₜ* Q'}
  [NeZero (Nat.card (ρ'.comp (η' : W →* Q')).range : K)] (f : H' ⟶ H)
  (hf : ∀ w, (ρ' (η' w)).asIso.hom ≫ f = f ≫ (ρ (η w)).asIso.hom)

/-- **Functoriality of the classes of parameters in the L-group**: the map induced by
`TauCeti.Langlands.Parameter.map`. -/
def map : ParameterClass ρ η S → ParameterClass ρ' η' S :=
  MulActionHom.orbitRelQuotientMap (σ := BialgHom.mapDomain f.hom)
    ⟨fun φ ↦ φ.map f hf, fun h φ ↦ φ.map_smul f hf h⟩

@[simp]
theorem map_mk (φ : Parameter ρ η S) :
    map f hf (Quotient.mk _ φ) = Quotient.mk _ (φ.map f hf) :=
  MulActionHom.orbitRelQuotientMap_mk _ φ

/-- The identity of `G` induces the identity on classes of parameters. -/
@[simp]
theorem map_id (c : ParameterClass ρ η S) : map (𝟙 H) (fun _ ↦ by simp) c = c := by
  induction c using Quotient.inductionOn with
  | h φ => rw [map_mk, Parameter.map_id]

/-- The composite of `G → G'` and `G' → G''` induces the composite map on classes of parameters. -/
@[simp]
theorem map_map {H'' : _root_.CommHopfAlgCat.{u} K} {Q'' : Type*} [Group Q''] [TopologicalSpace Q'']
    [DiscreteTopology Q''] {ρ'' : Q'' →* Aut H''} [Finite ρ''.range] {η'' : W →ₜ* Q''}
    [NeZero (Nat.card (ρ''.comp (η'' : W →* Q'')).range : K)] (f' : H'' ⟶ H')
    (hf' : ∀ w, (ρ'' (η'' w)).asIso.hom ≫ f' = f' ≫ (ρ' (η' w)).asIso.hom)
    (c : ParameterClass ρ η S) :
    map f' hf' (map f hf c) =
      map (f' ≫ f) (fun w ↦ by rw [reassoc_of% (hf' w), hf w, Category.assoc]) c := by
  induction c using Quotient.inductionOn with
  | h φ => rw [map_mk, map_mk, map_mk, Parameter.map_map]

end ParameterClass

end ParameterClass

end TauCeti.Langlands
