/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.TopologicalSimplex
public import TauCeti.Topology.Category.TopCat.MappingSpace
public import TauCeti.Topology.Category.TopCat.Pullback
public import TauCeti.Topology.Homotopy.HomotopyGroup.WeakHomotopyEquivalence
public import TauCeti.Topology.Homotopy.SerreFibration.Basic
public import TauCeti.Topology.MappingSpace.Evaluation
import TauCeti.Geometry.Convex.ConvexSpace.Cube
import TauCeti.Topology.Homotopy.SerreFibration.WeakHomotopyEquivalence
import TauCeti.Topology.MappingSpace.Contractible

/-!
# Mapping spaces of a Serre fibration out of a simplex

Let `p : E ⟶ B` be a continuous map and `K` a space. Postcomposition with `p` is a map
`C(K, E) ⟶ C(K, B)` of mapping spaces with the compact-open topology, whose fibre over `g` is the
space of lifts of `g` along `p`, that is, of sections of the base change of `p` along `g`.

When `K` is locally compact, currying shows that postcomposition with `p` has the homotopy lifting
property with respect to `A` as soon as `p` has it with respect to `A × K`
(`TauCeti.HasHomotopyLiftingProperty.postcomp`). A product of a cube with a simplex is a retract
of a cube, so if `p` is a Serre fibration, postcomposition with `p` is a Serre fibration on the
mapping spaces out of every topological simplex
(`TauCeti.TopCat.mem_serreFibrations_mappingSpace_map`).

Evaluation at a point `v` of `K` maps the space of lifts of `g` to the fibre of `p` over `g v`
(`TopCat.Hom.liftEval`). It is the map on fibres of a map of fibrations, evaluation
`C(K, E) ⟶ E` over evaluation `C(K, B) ⟶ B` (`TopCat.Hom.commSq_mappingSpaceEval`). When `K` is
contractible and locally compact, both evaluations are homotopy equivalences
(`TauCeti.isWeakHomotopyEquivalence_mappingSpaceEval`). So for a singular simplex `g` of the base of
a Serre fibration, the space of lifts of `g` is weakly equivalent, by evaluation at any point of the
simplex, to the fibre over the image of that point
(`TauCeti.TopCat.isWeakHomotopyEquivalence_liftEval`). The evaluations at two different points are
compared in the base change `{(k, e) | g k = p e}` of `p` along `g`, where they are homotopic
through the evaluations at the points of a path in `K` (`TopCat.Hom.liftEvalHomotopy`). Lifts can
also be restricted along a map into `K` (`TopCat.Hom.liftPrecomp`).

## References

* A. Hatcher, *Algebraic Topology*, Section 4.2 (the homotopy lifting property) and the Appendix,
  Proposition A.14 (the exponential law).
* A. Dress, *Zur Spectralsequenz von Faserungen*, Invent. Math. 3 (1967), 172–178, which uses the
  lifts of singular simplices of the base to construct the Serre spectral sequence.
-/

public section

noncomputable section

open CategoryTheory Convexity

universe u

/-! ### Homotopy lifting for mapping spaces -/

namespace TauCeti

variable {E B K A : Type*} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace K]
  [TopologicalSpace A]

/-- **The homotopy lifting property for mapping spaces.** If `p` has the homotopy lifting property
with respect to `A × K` and `K` is locally compact, then postcomposition with `p`, from `C(K, E)` to
`C(K, B)`, has the homotopy lifting property with respect to `A`. -/
theorem HasHomotopyLiftingProperty.postcomp [LocallyCompactSpace K] {p : C(E, B)}
    (h : HasHomotopyLiftingProperty p (A × K)) :
    HasHomotopyLiftingProperty (p.comp : C(K, E) → C(K, B)) A := by
  intro f H hH
  obtain ⟨G, hG, hG₀⟩ := h f.uncurry
    (H.uncurry.comp ⟨fun x : unitInterval × A × K ↦ ((x.1, x.2.1), x.2.2), by fun_prop⟩)
    fun a ↦ DFunLike.congr_fun (hH a.1) a.2
  refine ⟨(G.comp ⟨fun x : (unitInterval × A) × K ↦ (x.1.1, x.1.2, x.2), by fun_prop⟩).curry,
    funext fun x ↦ ContinuousMap.ext fun k ↦ congrFun hG (x.1, x.2, k),
    fun a ↦ ContinuousMap.ext fun k ↦ hG₀ (a, k)⟩

namespace TopCat

variable {E B : _root_.TopCat.{u}} {p : E ⟶ B}

/-- A Serre fibration has the homotopy lifting property with respect to the product of a cube and a
finite simplex, which is a retract of a cube. -/
theorem hasHomotopyLiftingProperty_cube_prod_stdSimplex (hp : serreFibrations p) (n : ℕ)
    (ι : Type*) [Finite ι] :
    HasHomotopyLiftingProperty p ((Fin n → unitInterval) × StdSimplex ℝ ι) := by
  cases isEmpty_or_nonempty ι with
  | inl h =>
    intro f H _
    exact ⟨f.comp ContinuousMap.snd, funext fun z ↦ (not_nonempty_iff.mpr h z.2.2.nonempty).elim,
      fun _ ↦ rfl⟩
  | inr h =>
    obtain ⟨a⟩ := h
    let := Fintype.ofFinite ι
    have hc := (mem_serreFibrations_iff_cube.1 hp (Fintype.card (Fin n ⊕ ι))).of_homeomorph
      ((Homeomorph.sumArrowHomeomorphProdArrow (ι := Fin n) (ι' := ι)
        (X := unitInterval)).symm.trans
        (Homeomorph.piCongrLeft (Y := fun _ ↦ unitInterval) (Fintype.equivFin (Fin n ⊕ ι))))
    exact hc.of_retract ((ContinuousMap.id _).prodMap StdSimplex.cubeCoordinates)
      ((ContinuousMap.id _).prodMap (StdSimplex.cubeRetraction a))
      fun x ↦ Prod.ext rfl (StdSimplex.cubeRetraction_cubeCoordinates a x.2)

/-- **Mapping spaces out of a simplex preserve Serre fibrations.** For a Serre fibration `p : E ⟶ B`
and a topological simplex `Δⁿ`, postcomposition with `p` is a Serre fibration
`C(Δⁿ, E) ⟶ C(Δⁿ, B)`. -/
theorem mem_serreFibrations_mappingSpace_map (hp : serreFibrations p) (n : SimplexCategory) :
    serreFibrations ((_root_.TopCat.mappingSpace (SimplexCategory.toTop.{u}.obj n)).map p) :=
  mem_serreFibrations_iff_cube.2 fun m ↦
    ((hasHomotopyLiftingProperty_cube_prod_stdSimplex hp m (Fin (n.len + 1))).of_homeomorph
      ((Homeomorph.refl _).prodCongr Homeomorph.ulift)).postcomp

end TopCat

end TauCeti

/-! ### Evaluation of lifts -/

namespace TopCat.Hom

open TauCeti

variable {E B K : TopCat.{u}} (p : E ⟶ B)

/-- Evaluation at a point `v` of `K` is a map from postcomposition with `p`, on mapping spaces out
of `K`, to `p`. -/
lemma commSq_mappingSpaceEval (v : K) :
    CommSq (TopCat.ofHom (mappingSpaceEval (X := E) v)) ((mappingSpace K).map p) p
      (TopCat.ofHom (mappingSpaceEval (X := B) v)) :=
  ⟨TopCat.ext fun w ↦ (congrArg p (mappingSpaceEval_apply v (w : C(K, E)))).trans
    (mappingSpaceEval_apply v (p.hom.comp w)).symm⟩

/-- **Evaluation of lifts.** The map sending a lift `w : K → E` of `g : K → B` along `p` to its
value at `v`, a point of the fibre of `p` over `g v`. The space of lifts of `g` is the fibre over
`g` of postcomposition with `p`. The equation `g v = b` lets the fibre be named by its point of
`B`. -/
def liftEval (g : C(K, B)) {v : K} {b : B} (h : g v = b) :
    ((mappingSpace K).map p).fiber g ⟶ p.fiber b :=
  TopCat.ofHom ⟨fun w ↦ ⟨DFunLike.coe (F := C(K, E)) w.val v,
    (DFunLike.congr_fun (show p.hom.comp w.val = g from w.property) v).trans h⟩,
    ((continuous_eval_const (F := C(K, E)) v).comp continuous_subtypeVal).subtype_mk _⟩

@[simp]
lemma coe_liftEval_apply (g : C(K, B)) {v : K} {b : B} (h : g v = b)
    (w : ((mappingSpace K).map p).fiber g) :
    (p.liftEval g h w : E) = DFunLike.coe (F := C(K, E)) w.val v :=
  (rfl)

/-- Evaluation of lifts is the map on fibres of the evaluation of mapping spaces. -/
lemma fiberMap_mappingSpaceEval (g : C(K, B)) (v : K) :
    (p.commSq_mappingSpaceEval v).fiberMap g = p.liftEval g (mappingSpaceEval_apply v g).symm := by
  ext w
  exact ((p.commSq_mappingSpaceEval v).fiberMap_apply_coe g w).trans
    (mappingSpaceEval_apply v (w.val : C(K, E)))

/-- **Restriction of lifts.** The map sending a lift `w : K → E` of `g : K → B` along `p` to the
lift `w ∘ φ` of `g ∘ φ`, for a map `φ : K' ⟶ K`. The equation `g ∘ φ = g'` lets the space of lifts
be named by its map to `B`. -/
def liftPrecomp {K' : TopCat.{u}} (φ : K' ⟶ K) (g : C(K, B)) {g' : C(K', B)}
    (h : g.comp φ.hom = g') :
    ((mappingSpace K).map p).fiber g ⟶ ((mappingSpace K').map p).fiber g' :=
  TopCat.ofHom ⟨fun w ↦ ⟨ContinuousMap.comp (w.val : C(K, E)) φ.hom,
    (congrArg (fun f : C(K, B) ↦ f.comp φ.hom)
      (show p.hom.comp w.val = g from w.property)).trans h⟩,
    ((ContinuousMap.continuous_precomp (Z := E) φ.hom).comp continuous_subtypeVal).subtype_mk _⟩

@[simp]
lemma coe_liftPrecomp_apply {K' : TopCat.{u}} (φ : K' ⟶ K) (g : C(K, B)) {g' : C(K', B)}
    (h : g.comp φ.hom = g') (w : ((mappingSpace K).map p).fiber g) :
    (p.liftPrecomp φ g h w).val = ContinuousMap.comp (w.val : C(K, E)) φ.hom :=
  (rfl)

/-- Evaluating the restriction of a lift along `φ` at a point is evaluating the lift at the image
of the point under `φ`. -/
@[reassoc]
lemma liftPrecomp_comp_liftEval {K' : TopCat.{u}} (φ : K' ⟶ K) (g : C(K, B)) {g' : C(K', B)}
    (h : g.comp φ.hom = g') {v : K'} {b : B} (h' : g' v = b) :
    p.liftPrecomp φ g h ≫ p.liftEval g' h' =
      p.liftEval g ((DFunLike.congr_fun h v).trans h' : g (φ v) = b) :=
  (rfl)

/-- **Evaluations at joined points are homotopic.** For a path `γ` in a locally compact space `K`
from `v₀` to `v₁`, the evaluations of the lifts of `g` at `v₀` and at `v₁`, seen in the base change
`{(k, e) | g k = p e}` of `p` along `g`, are homotopic through the evaluations at the points
of `γ`. -/
def liftEvalHomotopy [LocallyCompactSpace K] (g : C(K, B)) {v₀ v₁ : K} (γ : Path v₀ v₁)
    {b₀ b₁ : B} (h₀ : g v₀ = b₀) (h₁ : g v₁ = b₁) :
    TopCat.Homotopy (p.liftEval g h₀ ≫ p.pullbackFiberι (TopCat.ofHom g) h₀)
      (p.liftEval g h₁ ≫ p.pullbackFiberι (TopCat.ofHom g) h₁) where
  toFun x := ⟨(γ x.1, DFunLike.coe (F := C(K, E)) x.2.val (γ x.1)),
    (DFunLike.congr_fun (show p.hom.comp x.2.val = g from x.2.property) (γ x.1)).symm⟩
  continuous_toFun := by
    have hval : Continuous fun w : ((mappingSpace K).map p).fiber g ↦ w.val :=
      continuous_subtypeVal
    exact ((γ.continuous.comp continuous_fst).prodMk ((continuous_eval (F := C(K, E))).comp
      ((hval.comp continuous_snd).prodMk (γ.continuous.comp continuous_fst)))).subtype_mk _
  map_zero_left x := Subtype.ext <|
    (congrArg (fun k ↦ (k, DFunLike.coe (F := C(K, E)) x.val k)) γ.source).trans
      (p.coe_pullbackFiberι_apply (TopCat.ofHom g) h₀ (p.liftEval g h₀ x)).symm
  map_one_left x := Subtype.ext <|
    (congrArg (fun k ↦ (k, DFunLike.coe (F := C(K, E)) x.val k)) γ.target).trans
      (p.coe_pullbackFiberι_apply (TopCat.ofHom g) h₁ (p.liftEval g h₁ x)).symm

end TopCat.Hom

namespace TauCeti.TopCat

variable {E B : _root_.TopCat.{u}} {p : E ⟶ B}

/-- **The lifts of a simplex along a Serre fibration.** For a Serre fibration `p` and a map
`g : Δⁿ → B`, evaluation at a point `v` of `Δⁿ` is a weak homotopy equivalence from the space of
lifts of `g` along `p` to the fibre of `p` over `g v`. -/
theorem isWeakHomotopyEquivalence_liftEval (hp : serreFibrations p) {n : SimplexCategory}
    (g : C(SimplexCategory.toTop.{u}.obj n, B)) {v : SimplexCategory.toTop.{u}.obj n} {b : B}
    (h : g v = b) : (p.liftEval g h).hom.IsWeakHomotopyEquivalence := by
  obtain rfl : mappingSpaceEval v g = b := (mappingSpaceEval_apply v g).trans h
  have := isWeakHomotopyEquivalence_fiberMap (mem_serreFibrations_mappingSpace_map hp n) hp
    (p.commSq_mappingSpaceEval v)
    (isWeakHomotopyEquivalence_mappingSpaceEval v) (isWeakHomotopyEquivalence_mappingSpaceEval v) g
  exact p.fiberMap_mappingSpaceEval g v ▸ this

end TauCeti.TopCat
