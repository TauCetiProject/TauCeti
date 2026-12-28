/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.GradedPair.Basic
public import TauCeti.Combinatorics.Quiver.Line
public import TauCeti.RepresentationTheory.Quiver.Representation.ExtendByZero
public import Mathlib.CategoryTheory.Whiskering
public import Mathlib.CategoryTheory.Category.Quiv
public import Mathlib.Order.Interval.Basic
import TauCeti.Algebra.DirectSum.HomogeneousExtend
import TauCeti.Algebra.DirectSum.Internal

/-!
# Graded pairs in a finite window

A window with initial degree `a`, length `n`, and direction `d` lists the degrees
`a + i * d.step` for `0 ≤ i < n`. A homogeneous operator on a coordinate space supported in
these degrees restricts to a representation of the linearly oriented type-A quiver. The
operator at the last vertex is zero because its target grade lies outside the window.

This relates the raising and lowering pairs of multisegment theory to representations of a
finite path, in the direction in which the operator acts.

## Main definitions

* `LineQuiver.windowInterval`: the integer interval of degrees between two vertices of a window.

## Main results

* `WindowPair.representationEquivalence`: restriction and extension by zero are inverse
  equivalences between window pairs and pointwise finite-dimensional path representations.
* `WindowPair.isomorphic_iff_nonempty_representation_iso`: the equivalence detects isomorphism
  of graded operators, including both raising and lowering pairs.
* `GradedCoordSpace.exists_common_window`: any two finite coordinate spaces admit a common
  supporting window.
* `WindowPair.representationEnlargeExtendByZeroIso`: enlarging a supporting window extends
  the path representation by zero. Restricting back recovers its maps along the original path.

## References

* H. Atobe, S. Kondo, S. Yasuda, *Local newforms for the general linear groups over a
  non-archimedean local field*, Forum of Mathematics, Pi 10 (2022), e24, §3.1.
-/

public section

open CategoryTheory Module

namespace TauCeti

namespace LineQuiver

open DoubledQuiver

variable {n : ℕ}

/-- The integer degree of a vertex in a window starting at `a`, enumerated in direction `d`. -/
def windowDegree (a : ℤ) (d : StepDirection) (v : LineQuiver n) : ℤ :=
  a + ((OrientedQuiver.vertexEquiv _ _).symm v : Fin n).val * d.step

/-- The window degree is computed from the index of the vertex. -/
theorem windowDegree_def (a : ℤ) (d : StepDirection) (v : LineQuiver n) :
    windowDegree a d v = a + ((OrientedQuiver.vertexEquiv _ _).symm v : Fin n).val * d.step := by
  unfold windowDegree
  rfl

@[simp]
theorem windowDegree_vertex (a : ℤ) (d : StepDirection) (i : Fin n) :
    windowDegree a d (OrientedQuiver.vertex (SimpleGraph.pathGraph n)
      (Orientation.ofLinearOrder _) i) = a + i.val * d.step := by
  rw [windowDegree_def, OrientedQuiver.vertexEquiv_symm_vertex]

/-- Different vertices in a window represent different degrees. -/
theorem windowDegree_injective (a : ℤ) (d : StepDirection) :
    Function.Injective (windowDegree (n := n) a d) := by
  intro i j h
  apply (OrientedQuiver.vertexEquiv _ _).symm.injective
  apply Fin.ext
  cases d <;> simp [windowDegree] at h <;> omega

/-- An arrow exists exactly when the target degree is one step after the source degree. -/
theorem nonempty_hom_iff_windowDegree (a : ℤ) (d : StepDirection) (i j : LineQuiver n) :
    Nonempty (i ⟶ j) ↔ windowDegree a d j = windowDegree a d i + d.step := by
  rw [nonempty_hom_iff]
  cases d <;> simp [windowDegree] <;> omega

/-- A quiver arrow advances the integer degree by the operator's degree step. -/
theorem windowDegree_target (a : ℤ) (d : StepDirection) {i j : LineQuiver n} (e : i ⟶ j) :
    windowDegree a d j = windowDegree a d i + d.step :=
  (nonempty_hom_iff_windowDegree a d i j).mp ⟨e⟩

/-- A degree belongs to a window exactly when its directed offset is a valid vertex index. -/
theorem mem_range_windowDegree_iff (a : ℤ) (d : StepDirection) (b : ℤ) :
    b ∈ Set.range (windowDegree (n := n) a d) ↔ (b - a) * d.step ∈ Set.Ico (0 : ℤ) n := by
  constructor
  · rintro ⟨v, rfl⟩
    have hv := ((OrientedQuiver.vertexEquiv _ _).symm v : Fin n).isLt
    cases d <;> simp only [Set.mem_Ico, windowDegree, StepDirection.step_up,
      StepDirection.step_down, mul_one, mul_neg_one] <;> omega
  · intro hb
    let i : Fin n := ⟨((b - a) * d.step).toNat, by
      obtain ⟨h₁, h₂⟩ := Set.mem_Ico.mp hb
      omega⟩
    refine ⟨OrientedQuiver.vertexEquiv _ _ i, ?_⟩
    obtain ⟨h₁, h₂⟩ := Set.mem_Ico.mp hb
    cases d <;> simp only [windowDegree, Equiv.symm_apply_apply, StepDirection.step_up,
      StepDirection.step_down, mul_one, mul_neg_one, i] at * <;> omega

/-- An increasing window lists exactly the integer degrees from `a` to `a + n - 1`. -/
theorem range_windowDegree_up (a : ℤ) (n : ℕ) :
    Set.range (windowDegree (n := n) a .up) = Set.Ico a (a + n) := by
  ext b
  rw [mem_range_windowDegree_iff]
  simp only [StepDirection.step_up, mul_one, Set.mem_Ico]
  omega

/-- A decreasing window lists exactly the integer degrees from `a - n + 1` to `a`. -/
theorem range_windowDegree_down (a : ℤ) (n : ℕ) :
    Set.range (windowDegree (n := n) a .down) = Set.Ioc (a - n) a := by
  ext b
  rw [mem_range_windowDegree_iff]
  simp only [StepDirection.step_down, mul_neg_one, Set.mem_Ico, Set.mem_Ioc]
  omega

/-- The integer interval of degrees between the degrees of two vertices of a window: the join of
the two point intervals. -/
def windowInterval (a : ℤ) (d : StepDirection) (v w : LineQuiver n) : NonemptyInterval ℤ :=
  NonemptyInterval.pure (v.windowDegree a d) ⊔ NonemptyInterval.pure (w.windowDegree a d)

/-- Membership in the degree interval of two window vertices compares with the smaller and the
larger of their degrees. -/
@[simp]
theorem mem_windowInterval_iff (a : ℤ) (d : StepDirection) (v w : LineQuiver n) (b : ℤ) :
    b ∈ windowInterval a d v w ↔
      min (v.windowDegree a d) (w.windowDegree a d) ≤ b ∧
        b ≤ max (v.windowDegree a d) (w.windowDegree a d) := by
  rw [windowInterval, NonemptyInterval.mem_def, NonemptyInterval.fst_sup, NonemptyInterval.snd_sup,
    NonemptyInterval.pure_fst, NonemptyInterval.pure_fst, NonemptyInterval.pure_snd,
    NonemptyInterval.pure_snd]

/-- For vertices `v ≤ w` of a window, the degree of a vertex lies in their degree interval
exactly when the vertex lies between them, in either direction of the window. -/
theorem windowDegree_mem_windowInterval_iff (a : ℤ) (d : StepDirection) {v w : LineQuiver n}
    (hvw : v ≤ w) (u : LineQuiver n) :
    u.windowDegree a d ∈ windowInterval a d v w ↔ v ≤ u ∧ u ≤ w := by
  rw [mem_windowInterval_iff, le_iff, le_iff]
  rw [le_iff] at hvw
  simp only [windowDegree_def, Fin.le_def] at hvw ⊢
  cases d <;> simp only [StepDirection.step_up, StepDirection.step_down] <;> omega

/-- Every degree in the degree interval of two window vertices is the degree of a vertex of the
window. -/
theorem exists_windowDegree_eq_of_mem_windowInterval {a : ℤ} {d : StepDirection}
    {v w : LineQuiver n} {b : ℤ} (hb : b ∈ windowInterval a d v w) :
    ∃ u : LineQuiver n, u.windowDegree a d = b := by
  obtain ⟨u, hu⟩ := (mem_range_windowDegree_iff (n := n) a d b).2 (by
    rw [mem_windowInterval_iff] at hb
    have hv := ((OrientedQuiver.vertexEquiv _ _).symm v : Fin n).isLt
    have hw := ((OrientedQuiver.vertexEquiv _ _).symm w : Fin n).isLt
    simp only [windowDegree_def] at hb
    rw [Set.mem_Ico]
    cases d <;> simp only [StepDirection.step_up, StepDirection.step_down] at hb ⊢ <;> omega)
  exact ⟨u, hu⟩

/-- An inclusion of degree windows in the same direction induces an embedding of the
corresponding paths. Vertices are matched by their integer degree. -/
noncomputable def windowEmbedding {a b : ℤ} {n m : ℕ} {d : StepDirection}
    (h : Set.range (windowDegree (n := n) a d) ⊆ Set.range (windowDegree (n := m) b d)) :
    QuiverEmbedding (LineQuiver n) (LineQuiver m) where
  obj v := (h ⟨v, rfl⟩).choose
  map {v w} e := ((nonempty_hom_iff_windowDegree b d _ _).mpr (by
    rw [(h ⟨w, rfl⟩).choose_spec, (h ⟨v, rfl⟩).choose_spec]
    exact windowDegree_target a d e)).some
  obj_injective := by
    intro v w he
    apply windowDegree_injective a d
    exact (h ⟨v, rfl⟩).choose_spec.symm.trans
      ((congrArg (windowDegree b d) he).trans (h ⟨w, rfl⟩).choose_spec)
  map_injective := fun _ ↦ Subsingleton.elim _ _

@[simp]
theorem windowDegree_windowEmbedding {a b : ℤ} {n m : ℕ} {d : StepDirection}
    (h : Set.range (windowDegree (n := n) a d) ⊆ Set.range (windowDegree (n := m) b d))
    (v : LineQuiver n) : windowDegree b d ((windowEmbedding h).obj v) = v.windowDegree a d :=
  (h ⟨v, rfl⟩).choose_spec

end LineQuiver

namespace GradedCoordSpace

variable {n : ℕ} {a : ℤ} {d : StepDirection}

/-- A coordinate space is supported in a window if each coordinate degree labels a vertex
of the window. An empty window admits only the zero coordinate space. -/
def SupportedIn (S : GradedCoordSpace) (a : ℤ) (n : ℕ) (d : StepDirection) : Prop :=
  ∀ i, ∃ v : LineQuiver n, S.degree i = v.windowDegree a d

/-- The supporting-window condition is expressed by the degree of every coordinate. -/
theorem supportedIn_iff {S : GradedCoordSpace} : S.SupportedIn a n d ↔
    ∀ i, ∃ v : LineQuiver n, S.degree i = v.windowDegree a d := Iff.rfl

/-- Support in a smaller window implies support in a larger one. -/
theorem SupportedIn.mono {S : GradedCoordSpace} {b : ℤ} {m : ℕ}
    (hS : S.SupportedIn a n d)
    (h : Set.range (LineQuiver.windowDegree (n := n) a d) ⊆
      Set.range (LineQuiver.windowDegree (n := m) b d)) : S.SupportedIn b m d := by
  intro i
  obtain ⟨v, hv⟩ := hS i
  obtain ⟨w, hw⟩ := h ⟨v, rfl⟩
  exact ⟨w, hv.trans hw.symm⟩

/-- A degree outside the window has zero grade. -/
theorem SupportedIn.grade_eq_bot {S : GradedCoordSpace} (h : S.SupportedIn a n d) {b : ℤ}
    (hb : b ∉ Set.range (LineQuiver.windowDegree (n := n) a d)) : S.grade b = ⊥ := by
  apply (S.grade_eq_bot_iff b).2
  intro i hi
  obtain ⟨v, hv⟩ := h i
  exact hb ⟨v, hv.symm.trans hi⟩

private theorem SupportedIn.forall_map_mem_grade {S T : GradedCoordSpace}
    (h : S.SupportedIn a n d) (f : S.Carrier →ₗ[ℂ] T.Carrier) (c : ℤ)
    (hf : ∀ (v : LineQuiver n) (x : S.grade (v.windowDegree a d)),
      f x ∈ T.grade (v.windowDegree a d + c)) :
    ∀ b x, x ∈ S.grade b → f x ∈ T.grade (b + c) := by
  intro b x hx
  by_cases hb : b ∈ Set.range (LineQuiver.windowDegree (n := n) a d)
  · obtain ⟨v, rfl⟩ := hb
    exact hf v ⟨x, hx⟩
  · rw [h.grade_eq_bot hb, Submodule.mem_bot] at hx
    subst x
    simp

/-- The grades at the vertices of a supporting window form an internal direct sum. -/
theorem SupportedIn.isInternal {S : GradedCoordSpace} (h : S.SupportedIn a n d) :
    DirectSum.IsInternal (fun v : LineQuiver n ↦ S.grade (v.windowDegree a d)) := by
  classical
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (S.isInternal_grade.submodule_iSupIndep.comp (LineQuiver.windowDegree_injective a d))
  rw [← S.isInternal_grade.submodule_iSup_eq_top]
  apply le_antisymm
  · exact iSup_le fun v ↦ le_iSup S.grade (v.windowDegree a d)
  · apply iSup_le
    intro b
    by_cases hb : b ∈ Set.range (LineQuiver.windowDegree (n := n) a d)
    · obtain ⟨v, rfl⟩ := hb
      exact le_iSup (fun v : LineQuiver n ↦ S.grade (v.windowDegree a d)) v
    · rw [h.grade_eq_bot hb]
      exact bot_le

/-- Any two finite coordinate spaces have a common supporting window, in either direction. -/
theorem exists_common_window (S T : GradedCoordSpace) (d : StepDirection) :
    ∃ (a : ℤ) (n : ℕ), S.SupportedIn a n d ∧ T.SupportedIn a n d := by
  let r := max (Finset.univ.sup fun i ↦ (S.degree i).natAbs)
    (Finset.univ.sup fun i ↦ (T.degree i).natAbs)
  have hs (i : Fin S.n) : (S.degree i).natAbs ≤ r :=
    (Finset.le_sup (f := fun i ↦ (S.degree i).natAbs) (Finset.mem_univ i)).trans (le_max_left _ _)
  have ht (i : Fin T.n) : (T.degree i).natAbs ≤ r :=
    (Finset.le_sup (f := fun i ↦ (T.degree i).natAbs) (Finset.mem_univ i)).trans
      (le_max_right _ _)
  have h (b : ℤ) (hb : b.natAbs ≤ r) :
      b ∈ Set.range (LineQuiver.windowDegree (n := 2 * r + 1) (-(r : ℤ) * d.step) d) := by
    cases d
    · rw [StepDirection.step_up, mul_one, LineQuiver.range_windowDegree_up]
      simp only [Set.mem_Ico, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      omega
    · rw [StepDirection.step_down, mul_neg_one, LineQuiver.range_windowDegree_down]
      simp only [Set.mem_Ioc, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      omega
  refine ⟨-(r : ℤ) * d.step, 2 * r + 1, fun i ↦ ?_, fun i ↦ ?_⟩
  · obtain ⟨v, hv⟩ := h (S.degree i) (hs i)
    exact ⟨v, hv.symm⟩
  · obtain ⟨v, hv⟩ := h (T.degree i) (ht i)
    exact ⟨v, hv.symm⟩

end GradedCoordSpace

/-- A graded pair on a coordinate space supported in the window of `n` degrees beginning at
`a` in direction `d`. -/
structure WindowPair (a : ℤ) (n : ℕ) (d : StepDirection) where
  /-- The finite graded coordinate space. -/
  space : GradedCoordSpace
  /-- The degree-one operator in the specified direction. -/
  pair : GradedPair space d
  /-- Every coordinate is supported in the window. -/
  supported : space.SupportedIn a n d

namespace WindowPair

variable {a : ℤ} {n : ℕ} {d : StepDirection}

/-- A morphism of window pairs is a grade-preserving linear map intertwining the operators. -/
@[ext]
structure Hom (P Q : WindowPair a n d) where
  /-- The underlying linear map. -/
  toLinearMap : P.space.Carrier →ₗ[ℂ] Q.space.Carrier
  /-- The map preserves each grade. -/
  map_mem_grade : ∀ b v, v ∈ P.space.grade b → toLinearMap v ∈ Q.space.grade b
  /-- The map intertwines the operators. -/
  map_operator : ∀ v, toLinearMap (P.pair.operator v) = Q.pair.operator (toLinearMap v)

instance : Category (WindowPair a n d) where
  Hom := Hom
  id P := ⟨LinearMap.id, fun _ _ h ↦ h, fun _ ↦ rfl⟩
  comp f g := ⟨g.toLinearMap.comp f.toLinearMap,
    fun b v hv ↦ g.map_mem_grade b _ (f.map_mem_grade b v hv),
    fun v ↦ by simp only [LinearMap.comp_apply, f.map_operator, g.map_operator]⟩
  id_comp f := Hom.ext (LinearMap.id_comp _)
  comp_id f := Hom.ext (LinearMap.comp_id _)
  assoc f g h := Hom.ext (LinearMap.comp_assoc _ _ _).symm

/-- Morphisms of window pairs are determined by their underlying linear maps. -/
@[ext]
theorem hom_ext {P Q : WindowPair a n d} {f g : P ⟶ Q}
    (h : f.toLinearMap = g.toLinearMap) : f = g := Hom.ext h

@[simp]
theorem toLinearMap_id (P : WindowPair a n d) : (𝟙 P : Hom P P).toLinearMap = LinearMap.id :=
  (rfl)

@[simp]
theorem toLinearMap_comp {P Q R : WindowPair a n d} (f : P ⟶ Q) (g : Q ⟶ R) :
    (f ≫ g : Hom P R).toLinearMap = g.toLinearMap.comp f.toLinearMap := (rfl)

/-- A graded equivalence of the underlying pairs gives an isomorphism in the window category. -/
def isoOfPairEquiv {P Q : WindowPair a n d} (e : GradedPairEquiv P.pair Q.pair) : P ≅ Q where
  hom := ⟨e.toLinearEquiv.toLinearMap, fun b v hv ↦ (e.mem_grade_iff' b v).mp hv,
    e.map_operator⟩
  inv := ⟨e.symm.toLinearEquiv.toLinearMap, fun b v hv ↦ (e.symm.mem_grade_iff' b v).mp hv,
    e.symm.map_operator⟩
  hom_inv_id := by
    apply Hom.ext
    ext v
    simp
  inv_hom_id := by
    apply Hom.ext
    ext v
    simp

@[simp]
theorem isoOfPairEquiv_hom_toLinearMap {P Q : WindowPair a n d}
    (e : GradedPairEquiv P.pair Q.pair) :
    (isoOfPairEquiv e).hom.toLinearMap = e.toLinearEquiv.toLinearMap := (rfl)

@[simp]
theorem isoOfPairEquiv_inv_toLinearMap {P Q : WindowPair a n d}
    (e : GradedPairEquiv P.pair Q.pair) :
    (isoOfPairEquiv e).inv.toLinearMap = e.symm.toLinearEquiv.toLinearMap := (rfl)

/-- A categorical isomorphism of window pairs induces a graded equivalence of the underlying
pairs. -/
def pairEquivOfIso {P Q : WindowPair a n d} (e : P ≅ Q) : GradedPairEquiv P.pair Q.pair where
  toLinearEquiv := LinearEquiv.ofLinearMap e.hom.toLinearMap e.inv.toLinearMap
    (congrArg Hom.toLinearMap e.inv_hom_id) (congrArg Hom.toLinearMap e.hom_inv_id)
  mem_grade_iff' b v := by
    refine ⟨e.hom.map_mem_grade b v, fun hv ↦ ?_⟩
    have h := e.inv.map_mem_grade b _ hv
    have he := LinearMap.congr_fun (congrArg Hom.toLinearMap e.hom_inv_id) v
    simp only [toLinearMap_comp, toLinearMap_id, LinearMap.comp_apply, LinearMap.id_apply] at he
    exact he ▸ h
  map_operator' := e.hom.map_operator

@[simp]
theorem pairEquivOfIso_apply {P Q : WindowPair a n d} (e : P ≅ Q) (v : P.space.Carrier) :
    pairEquivOfIso e v = e.hom.toLinearMap v := (rfl)

@[simp]
theorem pairEquivOfIso_symm_apply {P Q : WindowPair a n d} (e : P ≅ Q) (w : Q.space.Carrier) :
    (pairEquivOfIso e).symm w = e.inv.toLinearMap w := by
  rw [← GradedPairEquiv.coe_toLinearEquiv_symm]
  rfl

/-- Two window pairs are isomorphic precisely when their underlying graded pairs are
isomorphic. -/
theorem nonempty_iso_iff_isomorphic {P Q : WindowPair a n d} :
    Nonempty (P ≅ Q) ↔ P.pair.Isomorphic Q.pair := by
  rw [GradedPair.isomorphic_iff]
  exact ⟨fun ⟨e⟩ ↦ ⟨pairEquivOfIso e⟩, fun ⟨e⟩ ↦ ⟨isoOfPairEquiv e⟩⟩

/-- The grade space at a vertex of the window. -/
abbrev vertexGrade (P : WindowPair a n d) (v : LineQuiver n) : Submodule ℂ P.space.Carrier :=
  P.space.grade (v.windowDegree a d)

/-- Restrict the operator to the grades joined by an arrow of the window. -/
def arrowMap (P : WindowPair a n d) {v w : LineQuiver n} (e : v ⟶ w) :
    P.vertexGrade v →ₗ[ℂ] P.vertexGrade w :=
  P.pair.operator.restrict fun _ hx ↦ by
    rw [vertexGrade, LineQuiver.windowDegree_target a d e]
    exact P.pair.isHomogeneous.map_mem hx

@[simp]
theorem coe_arrowMap_apply (P : WindowPair a n d) {v w : LineQuiver n} (e : v ⟶ w)
    (x : P.vertexGrade v) : (P.arrowMap e x : P.space.Carrier) = P.pair.operator x := (rfl)

-- The vertex objects are used in the types of their vectors and of the map components, so
-- the restriction representation must reduce to those grade spaces.
/-- Restriction of a window pair to the type-A path: vertices are its grade spaces and arrows
are restrictions of its operator. -/
abbrev representation (P : WindowPair a n d) : QuiverRep ℂ (LineQuiver n) :=
  Paths.lift { obj := fun v ↦ ModuleCat.of ℂ (P.vertexGrade v)
               map := fun e ↦ ModuleCat.ofHom (P.arrowMap e) }

@[simp]
theorem representation_obj (P : WindowPair a n d) (v : LineQuiver n) :
    P.representation.obj v = ModuleCat.of ℂ (P.vertexGrade v) := (rfl)

/-- An arrow of the window acts on the restricted representation by the restricted operator. -/
theorem coe_representation_map_apply (P : WindowPair a n d) {v w : LineQuiver n} (e : v ⟶ w)
    (x : P.representation.obj v) :
    Subtype.val (α := P.space.Carrier) (p := (· ∈ P.vertexGrade w))
        ((P.representation.map e.toPath).hom x) =
      P.pair.operator (Subtype.val (α := P.space.Carrier) (p := (· ∈ P.vertexGrade v)) x) := by
  rw [Paths.lift_toPath]
  -- The prefunctor field `map` reduces to `ModuleCat.ofHom (P.arrowMap e)`.
  exact P.coe_arrowMap_apply e x


/-- All vertex spaces of the restricted representation are finite-dimensional. -/
theorem isFinDim_representation (P : WindowPair a n d) :
    IsFinDim ℂ (LineQuiver n) P.representation := by
  rw [isFinDim_iff]
  intro v
  rw [representation_obj]
  infer_instance

/-- Restrict a grade-preserving map to a vertex space. -/
def vertexMap {P Q : WindowPair a n d} (f : Hom P Q) (v : LineQuiver n) :
    P.vertexGrade v →ₗ[ℂ] Q.vertexGrade v :=
  f.toLinearMap.restrict (f.map_mem_grade (v.windowDegree a d))

@[simp]
theorem coe_vertexMap_apply {P Q : WindowPair a n d} (f : Hom P Q) (v : LineQuiver n)
    (x : P.vertexGrade v) : (vertexMap f v x : Q.space.Carrier) = f.toLinearMap x := (rfl)

/-- Restriction of morphisms to grade spaces is natural along paths. -/
def representationMap {P Q : WindowPair a n d} (f : Hom P Q) :
    P.representation ⟶ Q.representation :=
  Paths.liftNatTrans (fun v ↦ ModuleCat.ofHom (vertexMap f v)) fun {v w} e ↦ by
    rw [Paths.lift_toPath, Paths.lift_toPath]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact f.map_operator <| Subtype.val (α := P.space.Carrier) (p := (· ∈ P.vertexGrade v)) x

@[simp]
theorem representationMap_app {P Q : WindowPair a n d} (f : Hom P Q) (v : LineQuiver n) :
    (representationMap f).app v = ModuleCat.ofHom (vertexMap f v) := (rfl)

-- The functor object is used in the types of its mapped morphisms.
/-- Restriction to a finite type-A path is a functor into its pointwise finite-dimensional
representations. -/
@[expose]
noncomputable def representationFunctor (a : ℤ) (n : ℕ) (d : StepDirection) :
    WindowPair a n d ⥤ (ObjectProperty.FullSubcategory (IsFinDim ℂ (LineQuiver n))) where
  obj P := ⟨P.representation, P.isFinDim_representation⟩
  map f := ObjectProperty.homMk (representationMap f)
  map_id P := by
    apply ObjectProperty.hom_ext
    ext v x
    rfl
  map_comp f g := by
    apply ObjectProperty.hom_ext
    ext v x
    rfl

@[simp]
theorem representationFunctor_obj_obj (P : WindowPair a n d) :
    ((representationFunctor a n d).obj P).obj = P.representation := (rfl)

@[simp]
theorem representationFunctor_map_hom {P Q : WindowPair a n d} (f : P ⟶ Q) :
    ((representationFunctor a n d).map f).hom = representationMap f := (rfl)

/-- On a grade whose successor is outside the window the operator is zero. -/
theorem operator_eq_zero_of_not_exists_arrow (P : WindowPair a n d) (v : LineQuiver n)
    (hv : ¬ ∃ w : LineQuiver n, Nonempty (v ⟶ w)) (x : P.vertexGrade v) :
    P.pair.operator x = 0 := by
  apply P.pair.isHomogeneous.apply_eq_zero_of_eq_bot _ x.property
  apply P.supported.grade_eq_bot
  rintro ⟨w, hw⟩
  exact hv ⟨w, (LineQuiver.nonempty_hom_iff_windowDegree a d v w).2 hw⟩

private noncomputable def liftRepresentationMapLinear {P Q : WindowPair a n d}
    (f : P.representation ⟶ Q.representation) : P.space.Carrier →ₗ[ℂ] Q.space.Carrier :=
  let := P.supported.isInternal.chooseDecomposition
  DirectSum.homogeneousExtend (fun v ↦ P.vertexGrade v) fun v ↦
    (Q.vertexGrade v).subtype ∘ₗ (f.app v).hom

private theorem liftRepresentationMapLinear_apply {P Q : WindowPair a n d}
    (f : P.representation ⟶ Q.representation) (v : LineQuiver n) (x : P.vertexGrade v) :
    liftRepresentationMapLinear f x =
      Subtype.val (α := Q.space.Carrier) (p := (· ∈ Q.vertexGrade v)) (f.app v x) := by
  rw [liftRepresentationMapLinear, DirectSum.homogeneousExtend_coe]
  rfl

/-- A natural transformation on a supporting window extends uniquely to a graded intertwiner
of the underlying pairs. -/
noncomputable def liftRepresentationMap {P Q : WindowPair a n d}
    (f : P.representation ⟶ Q.representation) : Hom P Q where
  toLinearMap := liftRepresentationMapLinear f
  map_mem_grade := by
    simpa only [add_zero] using P.supported.forall_map_mem_grade (liftRepresentationMapLinear f) 0
      (fun v x ↦ by
        rw [liftRepresentationMapLinear_apply f v x, add_zero]
        exact (f.app v x : Q.vertexGrade v).property)
  map_operator x := by
    classical
    induction x using P.supported.isInternal.induction with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | mem v x hx =>
      by_cases hv : ∃ w : LineQuiver n, Nonempty (v ⟶ w)
      · obtain ⟨w, ⟨e⟩⟩ := hv
        let y : P.vertexGrade v := ⟨x, hx⟩
        have hnat := congrArg (fun g : P.representation.obj v ⟶ Q.representation.obj w ↦
          Subtype.val (α := Q.space.Carrier) (p := (· ∈ Q.vertexGrade w)) (g y))
          (f.naturality e.toPath)
        rw [Paths.lift_toPath, Paths.lift_toPath] at hnat
        rw [← coe_arrowMap_apply P e y, liftRepresentationMapLinear_apply f w (P.arrowMap e y),
          liftRepresentationMapLinear_apply f v y]
        exact hnat
      · rw [P.operator_eq_zero_of_not_exists_arrow v hv ⟨x, hx⟩, map_zero,
          liftRepresentationMapLinear_apply f v ⟨x, hx⟩,
          Q.operator_eq_zero_of_not_exists_arrow v hv (f.app v ⟨x, hx⟩)]

/-- The lifted intertwiner restricts to the given natural transformation at each vertex. -/
@[simp]
theorem vertexMap_liftRepresentationMap {P Q : WindowPair a n d}
    (f : P.representation ⟶ Q.representation) (v : LineQuiver n) :
    vertexMap (liftRepresentationMap f) v = (f.app v).hom := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  exact liftRepresentationMapLinear_apply f v x

@[simp]
theorem representationMap_liftRepresentationMap {P Q : WindowPair a n d}
    (f : P.representation ⟶ Q.representation) :
    representationMap (liftRepresentationMap f) = f := by
  apply NatTrans.ext
  funext v
  rw [representationMap_app]
  exact ModuleCat.hom_ext (vertexMap_liftRepresentationMap f v)

@[simp]
theorem liftRepresentationMap_representationMap {P Q : WindowPair a n d} (f : Hom P Q) :
    liftRepresentationMap (representationMap f) = f := by
  apply Hom.ext
  classical
  let := P.supported.isInternal.chooseDecomposition
  apply DirectSum.decompose_lhom_ext (fun v : LineQuiver n ↦ P.vertexGrade v)
  intro v
  apply LinearMap.ext
  intro x
  exact liftRepresentationMapLinear_apply (representationMap f) v x

/-- The restriction functor is fully faithful: intertwiners are precisely the natural
transformations between the restricted representations. -/
noncomputable def fullyFaithfulRepresentationFunctor (a : ℤ) (n : ℕ) (d : StepDirection) :
    (representationFunctor a n d).FullyFaithful where
  preimage f := liftRepresentationMap f.hom
  map_preimage f := ObjectProperty.hom_ext _ (representationMap_liftRepresentationMap f.hom)
  preimage_map f := liftRepresentationMap_representationMap f

private theorem fullyFaithfulRepresentationFunctor_preimage {P Q : WindowPair a n d}
    (f : (representationFunctor a n d).obj P ⟶ (representationFunctor a n d).obj Q) :
    (fullyFaithfulRepresentationFunctor a n d).preimage f = liftRepresentationMap f.hom := rfl

instance : (representationFunctor a n d).Full :=
  (fullyFaithfulRepresentationFunctor a n d).full

instance : (representationFunctor a n d).Faithful :=
  (fullyFaithfulRepresentationFunctor a n d).faithful

/-! ### Extension from a finite path -/

private noncomputable def spaceOfDimensions (a : ℤ) (d : StepDirection)
    (r : LineQuiver n → ℕ) : GradedCoordSpace where
  n := Fintype.card (Σ v, Fin (r v))
  degree i := (Fintype.equivFin (Σ v, Fin (r v))).symm i |>.1.windowDegree a d

private theorem supported_spaceOfDimensions (r : LineQuiver n → ℕ) :
    (spaceOfDimensions a d r).SupportedIn a n d :=
  fun i ↦ ⟨((Fintype.equivFin (Σ v, Fin (r v))).symm i).1, rfl⟩

private theorem finrank_grade_spaceOfDimensions (r : LineQuiver n → ℕ) (v : LineQuiver n) :
    finrank ℂ ((spaceOfDimensions a d r).grade (v.windowDegree a d)) = r v := by
  classical
  let e := Fintype.equivFin (Σ w, Fin (r w))
  rw [GradedCoordSpace.finrank_grade, ← Fintype.card_subtype, ← Fintype.card_fin (r v)]
  apply Fintype.card_congr
  exact (Equiv.subtypeEquiv e.symm (fun i ↦
    (LineQuiver.windowDegree_injective a d).eq_iff)).trans (Equiv.sigmaSubtype v)

variable (a d) in
private noncomputable abbrev representationSpace (M : QuiverRep ℂ (LineQuiver n)) :
    GradedCoordSpace := spaceOfDimensions a d fun v ↦ finrank ℂ (M.obj v)

private noncomputable def representationGradeEquiv (M : QuiverRep ℂ (LineQuiver n))
    (hM : IsFinDim ℂ (LineQuiver n) M) (v : LineQuiver n) :
    M.obj v ≃ₗ[ℂ] (representationSpace a d M).grade (v.windowDegree a d) := by
  have := isFinDim_iff.mp hM v
  exact LinearEquiv.ofFinrankEq _ _
    (finrank_grade_spaceOfDimensions (a := a) (d := d) (fun w ↦ finrank ℂ (M.obj w)) v).symm

private noncomputable def representationGradeMap (M : QuiverRep ℂ (LineQuiver n))
    (hM : IsFinDim ℂ (LineQuiver n) M) (v : LineQuiver n) :
    (representationSpace a d M).grade (v.windowDegree a d) →ₗ[ℂ]
      (representationSpace a d M).Carrier := by
  classical
  exact if h : ∃ w : LineQuiver n, Nonempty (v ⟶ w) then
    ((representationSpace a d M).grade (h.choose.windowDegree a d)).subtype ∘ₗ
      (representationGradeEquiv M hM h.choose).toLinearMap ∘ₗ
      (M.map h.choose_spec.some.toPath).hom ∘ₗ
      (representationGradeEquiv M hM v).symm.toLinearMap
    else 0

private theorem representationGradeMap_of_arrow (M : QuiverRep ℂ (LineQuiver n))
    (hM : IsFinDim ℂ (LineQuiver n) M) {v w : LineQuiver n} (e : v ⟶ w)
    (x : M.obj v) :
    representationGradeMap (a := a) (d := d) M hM v (representationGradeEquiv M hM v x) =
      (representationGradeEquiv M hM w (M.map e.toPath x)).val := by
  classical
  unfold representationGradeMap
  have h : ∃ w : LineQuiver n, Nonempty (v ⟶ w) := ⟨w, ⟨e⟩⟩
  rw [dite_eq_left h]
  have he : h.choose = w := LineQuiver.windowDegree_injective a d
    ((LineQuiver.windowDegree_target a d h.choose_spec.some).trans
      (LineQuiver.windowDegree_target a d e).symm)
  -- The chosen successor is determined by the arrow, and that arrow is unique.
  subst w
  have : h.choose_spec.some = e := Subsingleton.elim _ _
  simp [this]

private theorem representationGradeMap_mem (M : QuiverRep ℂ (LineQuiver n))
    (hM : IsFinDim ℂ (LineQuiver n) M) (v : LineQuiver n)
    (x : (representationSpace a d M).grade (v.windowDegree a d)) :
    representationGradeMap M hM v x ∈
      (representationSpace a d M).grade (v.windowDegree a d + d.step) := by
  classical
  by_cases h : ∃ w : LineQuiver n, Nonempty (v ⟶ w)
  · obtain ⟨w, ⟨e⟩⟩ := h
    obtain ⟨y, rfl⟩ := (representationGradeEquiv M hM v).surjective x
    rw [representationGradeMap_of_arrow M hM e, ← LineQuiver.windowDegree_target a d e]
    exact (representationGradeEquiv M hM w _).property
  · rw [representationGradeMap, dite_eq_right h]
    simp

/-- Extend a pointwise finite-dimensional representation by zero outside the window, using a
coordinate model of the direct sum of its vertex spaces. Its homogeneous operator is assembled
from the maps along the arrows in the window. -/
noncomputable def ofRepresentation (a : ℤ) (d : StepDirection)
    (M : QuiverRep ℂ (LineQuiver n)) (hM : IsFinDim ℂ (LineQuiver n) M) : WindowPair a n d where
  space := representationSpace a d M
  supported := supported_spaceOfDimensions _
  pair := {
    operator := by
      let := (supported_spaceOfDimensions (a := a) (d := d) (fun v ↦
        finrank ℂ (M.obj v))).isInternal.chooseDecomposition
      exact DirectSum.homogeneousExtend _ (representationGradeMap M hM)
    isHomogeneous := by
      rw [LinearMap.isHomogeneous_def]
      apply (supported_spaceOfDimensions _).forall_map_mem_grade _ d.step
      intro v x
      let := (supported_spaceOfDimensions (a := a) (d := d) (fun v ↦
        finrank ℂ (M.obj v))).isInternal.chooseDecomposition
      rw [DirectSum.homogeneousExtend_coe (fun w : LineQuiver n ↦
        (representationSpace a d M).grade (w.windowDegree a d)) _ (i := v) x]
      exact representationGradeMap_mem M hM v x }

/-- The extension of a finite-dimensional representation identifies its vertex space with the
corresponding grade of the resulting pair. -/
noncomputable def ofRepresentationGradeEquiv (a : ℤ) (d : StepDirection)
    (M : QuiverRep ℂ (LineQuiver n)) (hM : IsFinDim ℂ (LineQuiver n) M) (v : LineQuiver n) :
    M.obj v ≃ₗ[ℂ] (ofRepresentation a d M hM).vertexGrade v :=
  representationGradeEquiv M hM v

/-- On each arrow of the window, extension by zero recovers the original representation map. -/
theorem ofRepresentation_operator (a : ℤ) (d : StepDirection) (M : QuiverRep ℂ (LineQuiver n))
    (hM : IsFinDim ℂ (LineQuiver n) M) {v w : LineQuiver n} (e : v ⟶ w) (x : M.obj v) :
    (ofRepresentation a d M hM).pair.operator (ofRepresentationGradeEquiv a d M hM v x).val =
      (ofRepresentationGradeEquiv a d M hM w (M.map e.toPath x)).val := by
  unfold ofRepresentationGradeEquiv ofRepresentation
  rw [DirectSum.homogeneousExtend_coe, representationGradeMap_of_arrow]

/-- Restricting the extension of a representation along its window recovers that representation
up to a natural isomorphism, with the chosen vertex grade equivalences as components. -/
noncomputable def ofRepresentationIso (a : ℤ) (d : StepDirection)
    (M : QuiverRep ℂ (LineQuiver n)) (hM : IsFinDim ℂ (LineQuiver n) M) :
    M ≅ (ofRepresentation a d M hM).representation :=
  Paths.liftNatIso (fun v ↦ (ofRepresentationGradeEquiv a d M hM v).toModuleIso) fun e ↦ by
    rw [Paths.lift_toPath]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact (ofRepresentation_operator a d M hM e x).symm

@[simp]
theorem ofRepresentationIso_hom_app (a : ℤ) (d : StepDirection)
    (M : QuiverRep ℂ (LineQuiver n)) (hM : IsFinDim ℂ (LineQuiver n) M) (v : LineQuiver n) :
    (ofRepresentationIso a d M hM).hom.app v =
      (ofRepresentationGradeEquiv a d M hM v).toModuleIso.hom := (rfl)

@[simp]
theorem ofRepresentationIso_inv_app (a : ℤ) (d : StepDirection)
    (M : QuiverRep ℂ (LineQuiver n)) (hM : IsFinDim ℂ (LineQuiver n) M) (v : LineQuiver n) :
    (ofRepresentationIso a d M hM).inv.app v =
      (ofRepresentationGradeEquiv a d M hM v).toModuleIso.inv := (rfl)

/-- The restriction of an extended object is isomorphic to the original object in the
full subcategory of pointwise finite-dimensional representations. -/
noncomputable def extensionObjIso (a : ℤ) (d : StepDirection)
    (M : ObjectProperty.FullSubcategory (IsFinDim ℂ (LineQuiver n))) :
    (representationFunctor a n d).obj (ofRepresentation a d M.obj M.property) ≅ M :=
  ObjectProperty.isoMk _ (ofRepresentationIso a d M.obj M.property).symm

@[simp]
theorem extensionObjIso_hom_hom
    (M : ObjectProperty.FullSubcategory (IsFinDim ℂ (LineQuiver n))) :
    (extensionObjIso a d M).hom.hom = (ofRepresentationIso a d M.obj M.property).inv := (rfl)

@[simp]
theorem extensionObjIso_inv_hom
    (M : ObjectProperty.FullSubcategory (IsFinDim ℂ (LineQuiver n))) :
    (extensionObjIso a d M).inv.hom = (ofRepresentationIso a d M.obj M.property).hom := (rfl)

-- The extension object occurs in the types of its mapped morphisms and grade vectors.
/-- Extension by zero from the finite path to integer-graded pairs. The underlying map of a
morphism is assembled from its components, transported along the chosen grade equivalences. -/
@[expose]
noncomputable def extensionFunctor (a : ℤ) (n : ℕ) (d : StepDirection) :
    ObjectProperty.FullSubcategory (IsFinDim ℂ (LineQuiver n)) ⥤ WindowPair a n d where
  obj M := ofRepresentation a d M.obj M.property
  map {M N} f := (fullyFaithfulRepresentationFunctor a n d).preimage
    ((extensionObjIso a d M).hom ≫ f ≫ (extensionObjIso a d N).inv)
  map_id M := by
    apply (representationFunctor a n d).map_injective
    simp
  map_comp f g := by
    apply (representationFunctor a n d).map_injective
    simp

@[simp]
theorem extensionFunctor_obj (M : ObjectProperty.FullSubcategory (IsFinDim ℂ (LineQuiver n))) :
    (extensionFunctor a n d).obj M = ofRepresentation a d M.obj M.property := (rfl)

private theorem extensionFunctor_map_eq {M N :
    ObjectProperty.FullSubcategory (IsFinDim ℂ (LineQuiver n))} (f : M ⟶ N) :
    (extensionFunctor a n d).map f =
      liftRepresentationMap ((ofRepresentationIso a d M.obj M.property).inv ≫ f.hom ≫
        (ofRepresentationIso a d N.obj N.property).hom) := by
  -- Unfold the functor's map once to expose the preimage of the conjugated morphism.
  change (fullyFaithfulRepresentationFunctor a n d).preimage
    ((extensionObjIso a d M).hom ≫ f ≫ (extensionObjIso a d N).inv) = _
  rw [fullyFaithfulRepresentationFunctor_preimage]
  simp only [ObjectProperty.FullSubcategory.comp_hom, extensionObjIso_hom_hom,
    extensionObjIso_inv_hom]
  rfl

/-- The extension of a morphism acts on each chosen vertex grade by its original component. -/
@[simp]
theorem extensionFunctor_map_vertexMap
    {M N : ObjectProperty.FullSubcategory (IsFinDim ℂ (LineQuiver n))}
    (f : M ⟶ N) (v : LineQuiver n) (x : M.obj.obj v) :
    vertexMap ((extensionFunctor a n d).map f) v
        (ofRepresentationGradeEquiv a d M.obj M.property v x) =
      ofRepresentationGradeEquiv a d N.obj N.property v (f.hom.app v x) := by
  let g := (ofRepresentationIso a d M.obj M.property).inv ≫ f.hom ≫
    (ofRepresentationIso a d N.obj N.property).hom
  refine (congrArg (fun k ↦ vertexMap k v (ofRepresentationGradeEquiv a d M.obj M.property v x))
    (extensionFunctor_map_eq f)).trans ?_
  refine (LinearMap.congr_fun (vertexMap_liftRepresentationMap g v)
    (ofRepresentationGradeEquiv a d M.obj M.property v x)).trans ?_
  -- Evaluate the component in ModuleCat, where composition is application of the maps.
  change g.app v _ = _
  simp only [g, NatTrans.comp_app, ofRepresentationIso_inv_app, ofRepresentationIso_hom_app,
    LinearEquiv.toModuleIso_inv, LinearEquiv.toModuleIso_hom]
  -- The bundled ModuleCat objects are definitionally the chosen grade spaces.
  change ofRepresentationGradeEquiv a d N.obj N.property v
    (f.hom.app v ((ofRepresentationGradeEquiv a d M.obj M.property v).symm
      (ofRepresentationGradeEquiv a d M.obj M.property v x))) = _
  rw [LinearEquiv.symm_apply_apply]

/-- Extension followed by restriction recovers the finite path representation, naturally in
the representation. -/
noncomputable def extensionCounit (a : ℤ) (n : ℕ) (d : StepDirection) :
    extensionFunctor a n d ⋙ representationFunctor a n d ≅ 𝟭 _ :=
  NatIso.ofComponents (extensionObjIso a d) fun f ↦ by
    simp [extensionFunctor]

@[simp]
theorem extensionCounit_hom_app_hom
    (M : ObjectProperty.FullSubcategory (IsFinDim ℂ (LineQuiver n))) :
    ((extensionCounit a n d).hom.app M).hom =
      (ofRepresentationIso a d M.obj M.property).inv := (rfl)

@[simp]
theorem extensionCounit_inv_app_hom
    (M : ObjectProperty.FullSubcategory (IsFinDim ℂ (LineQuiver n))) :
    ((extensionCounit a n d).inv.app M).hom =
      (ofRepresentationIso a d M.obj M.property).hom := (rfl)

/-- The category of graded pairs supported on a finite window, in either direction, is equivalent
to the category of pointwise finite-dimensional representations of the corresponding type-A
path. Restriction and extension are the functors of the equivalence. -/
noncomputable def representationEquivalence (a : ℤ) (n : ℕ) (d : StepDirection) :
    WindowPair a n d ≌ ObjectProperty.FullSubcategory (IsFinDim ℂ (LineQuiver n)) :=
  CategoryTheory.Equivalence.mk (representationFunctor a n d) (extensionFunctor a n d)
    (Functor.fullyFaithfulCancelRight (representationFunctor a n d)
      (Functor.isoWhiskerLeft (representationFunctor a n d) (extensionCounit a n d).symm))
    (extensionCounit a n d)

@[simp]
theorem representationEquivalence_functor :
    (representationEquivalence a n d).functor = representationFunctor a n d := (rfl)

@[simp]
theorem representationEquivalence_inverse :
    (representationEquivalence a n d).inverse = extensionFunctor a n d := (rfl)

/-- The equivalence's counit is the natural comparison of the extended representation with
the original one, transported along the functor equations. -/
theorem representationEquivalence_counitIso :
    (representationEquivalence a n d).counitIso =
      eqToIso (congrArg₂ (· ⋙ ·) representationEquivalence_inverse
        representationEquivalence_functor) ≪≫ extensionCounit a n d := by
  -- The equivalence constructor keeps the counit, and both functor transports are reflexive.
  change extensionCounit a n d = Iso.refl _ ≪≫ extensionCounit a n d
  simp

/-- The object obtained by restriction followed by extension is the chosen coordinate model. -/
theorem representationEquivalence_inverse_obj_functor_obj (P : WindowPair a n d) :
    (representationEquivalence a n d).inverse.obj
        ((representationEquivalence a n d).functor.obj P) =
      ofRepresentation a d P.representation P.isFinDim_representation := (rfl)

-- Functor.id_obj and Functor.comp_obj simplify the dependent source of vertexMap, so use
-- this equation with simp only or rw rather than registering it as a simp lemma.
/-- At each vertex, the unit of the equivalence acts by the chosen grade equivalence. -/
theorem representationEquivalence_unit_vertexMap (P : WindowPair a n d) (v : LineQuiver n)
    (x : P.vertexGrade v) :
    vertexMap ((representationEquivalence a n d).unit.app P ≫
      eqToHom (representationEquivalence_inverse_obj_functor_obj P)) v x =
      ofRepresentationGradeEquiv a d P.representation P.isFinDim_representation v x := by
  let u : Hom P (ofRepresentation a d P.representation P.isFinDim_representation) :=
    (representationEquivalence a n d).unit.app P ≫
      eqToHom (representationEquivalence_inverse_obj_functor_obj P)
  have hu : u = (representationEquivalence a n d).unit.app P := Category.comp_id _
  have he : (extensionCounit a n d).inv.app ((representationFunctor a n d).obj P) =
      (representationFunctor a n d).map u :=
    ((representationEquivalence a n d).counitInv_app_functor P).trans
      (congrArg (fun f ↦ (representationFunctor a n d).map f) hu.symm)
  have hh : (ofRepresentationIso a d P.representation P.isFinDim_representation).hom =
      representationMap u :=
    (extensionCounit_inv_app_hom ((representationFunctor a n d).obj P)).symm.trans
      ((congrArg (fun f ↦ f.hom) he).trans (representationFunctor_map_hom u))
  have hv := congrArg (fun f ↦ f.app v x) hh
  exact hv.symm.trans (congrArg
    (fun g : P.representation.obj v ⟶ (ofRepresentation a d P.representation
      P.isFinDim_representation).representation.obj v ↦ g x)
    (ofRepresentationIso_hom_app a d P.representation P.isFinDim_representation v))

/-- The interval classification can be transported along the restriction: two supported
pairs are graded-isomorphic if and only if their path representations are isomorphic. -/
theorem isomorphic_iff_nonempty_representation_iso (P Q : WindowPair a n d) :
    P.pair.Isomorphic Q.pair ↔ Nonempty (P.representation ≅ Q.representation) := by
  rw [← nonempty_iso_iff_isomorphic]
  exact ((fullyFaithfulRepresentationFunctor a n d).comp
    (ObjectProperty.fullyFaithfulι _)).isoEquiv.nonempty_congr

/-! ### Enlarging a supporting window -/

section Enlarge

variable {b : ℤ} {m : ℕ}
variable (h : Set.range (LineQuiver.windowDegree (n := n) a d) ⊆
  Set.range (LineQuiver.windowDegree (n := m) b d))

/-- Regard a pair in a larger window by keeping its operator and graded space. -/
abbrev enlarge (P : WindowPair a n d) : WindowPair b m d :=
  ⟨P.space, P.pair, P.supported.mono h⟩

/-- A grade added by enlargement is zero. -/
theorem grade_enlarge_eq_bot (P : WindowPair a n d) (v : LineQuiver m)
    (hv : v ∉ Set.range (LineQuiver.windowEmbedding h).obj) :
    (enlarge h P).vertexGrade v = ⊥ := by
  apply P.supported.grade_eq_bot
  rintro ⟨w, hw⟩
  apply hv
  refine ⟨w, LineQuiver.windowDegree_injective b d ?_⟩
  rwa [LineQuiver.windowDegree_windowEmbedding]

/-- The arrow map of an enlarged representation is zero if either vertex is outside the
original window. -/
theorem arrowMap_enlarge_eq_zero (P : WindowPair a n d) {v w : LineQuiver m} (e : v ⟶ w)
    (he : v ∉ Set.range (LineQuiver.windowEmbedding h).obj ∨
      w ∉ Set.range (LineQuiver.windowEmbedding h).obj) : (enlarge h P).arrowMap e = 0 := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  rcases he with hv | hw
  · have hx : x.val = 0 := (Submodule.mem_bot ℂ).mp (grade_enlarge_eq_bot h P v hv ▸ x.property)
    simp [hx]
  · exact (Submodule.mem_bot ℂ).mp (grade_enlarge_eq_bot h P w hw ▸
      ((enlarge h P).arrowMap e x).property)

-- The carrier of an enlarged functor object is used in the types of its mapped morphisms.
/-- Enlarging a supporting window preserves intertwiners, with the same underlying linear map. -/
@[expose]
def enlargeFunctor : WindowPair a n d ⥤ WindowPair b m d where
  obj := enlarge h
  map f := ⟨f.toLinearMap, f.map_mem_grade, f.map_operator⟩
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp]
theorem enlargeFunctor_obj (P : WindowPair a n d) : (enlargeFunctor h).obj P = enlarge h P :=
  (rfl)

@[simp]
theorem enlargeFunctor_map_toLinearMap {P Q : WindowPair a n d} (f : P ⟶ Q) :
    ((enlargeFunctor h).map f).toLinearMap = f.toLinearMap := (rfl)

private theorem vertexGrade_enlarge (P : WindowPair a n d) (v : LineQuiver n) :
    P.vertexGrade v = (enlarge h P).vertexGrade ((LineQuiver.windowEmbedding h).obj v) := by
  simp only [vertexGrade, enlarge, LineQuiver.windowDegree_windowEmbedding]

/-- Restricting the enlarged path to the original path recovers the original representation.
The components identify the equal grade submodules, and the original arrows act as before. -/
noncomputable def representationEnlargeIso (P : WindowPair a n d) : P.representation ≅
    Cat.freeMap (LineQuiver.windowEmbedding h).toPrefunctor ⋙
      (enlarge h P).representation :=
  Paths.liftNatIso (fun v ↦ (LinearEquiv.ofEq _ _ (vertexGrade_enlarge h P v)).toModuleIso)
    fun {v w} e ↦ by
      simp only [Functor.comp_map, Cat.freeMap_map, Prefunctor.mapPath_toPath,
        Paths.lift_toPath]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      let y : P.vertexGrade v := x
      -- Both grade transports preserve the underlying vector.
      have hleft := (LinearEquiv.coe_ofEq_apply (vertexGrade_enlarge h P w)
        (P.arrowMap e y)).trans (coe_arrowMap_apply P e y)
      have hright := (coe_arrowMap_apply (enlarge h P) ((LineQuiver.windowEmbedding h).map e)
        (LinearEquiv.ofEq _ _ (vertexGrade_enlarge h P v) y)).trans
        (congrArg P.pair.operator (LinearEquiv.coe_ofEq_apply (vertexGrade_enlarge h P v) y))
      exact hleft.trans hright.symm

-- Functor.comp_obj simplifies the dependent component type, so use this equation with
-- simp only or rw rather than registering it as a simp lemma.
/-- The restriction comparison preserves the underlying vector at each vertex. -/
theorem representationEnlargeIso_hom_app_apply (P : WindowPair a n d) (v : LineQuiver n)
    (x : P.vertexGrade v) :
    Subtype.val (α := P.space.Carrier)
      (p := (· ∈ (enlarge h P).vertexGrade ((LineQuiver.windowEmbedding h).obj v)))
      ((representationEnlargeIso h P).hom.app v x) = x.val := by
  -- The component is the LinearEquiv.ofEq between the equal grade submodules.
  exact LinearEquiv.coe_ofEq_apply (vertexGrade_enlarge h P v) x

/-- The window-restriction comparison commutes with the maps induced by graded intertwiners. -/
theorem representationEnlargeIso_naturality {P Q : WindowPair a n d} (f : P ⟶ Q) :
    representationMap f ≫ (representationEnlargeIso h Q).hom =
      (representationEnlargeIso h P).hom ≫ Functor.whiskerLeft
        (Cat.freeMap (LineQuiver.windowEmbedding h).toPrefunctor)
        (representationMap ((enlargeFunctor h).map f)) := by
  apply NatTrans.ext
  funext v
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  let y : P.vertexGrade v := x
  -- Evaluating the two composites uses the component equations on the grade vectors.
  have hleft := (representationEnlargeIso_hom_app_apply h Q v (vertexMap f v y)).trans
    (coe_vertexMap_apply f v y)
  have hright := (coe_vertexMap_apply ((enlargeFunctor h).map f)
    ((LineQuiver.windowEmbedding h).obj v) ((representationEnlargeIso h P).hom.app v y)).trans
    (congrArg f.toLinearMap (representationEnlargeIso_hom_app_apply h P v y))
  exact hleft.trans hright.symm

private noncomputable def enlargeFiberMap (P : WindowPair a n d) (v : LineQuiver m) :
    (enlarge h P).vertexGrade v →ₗ[ℂ]
      (∀ u : (LineQuiver.windowEmbedding h).Fiber v,
        QuiverRep.vertexSpace ℂ _ P.representation u.val) :=
  LinearMap.pi fun u ↦ (LinearEquiv.ofEq ((enlarge h P).vertexGrade v) (P.vertexGrade u.val) (by
    have he := congrArg (LineQuiver.windowDegree b d) u.property
    rw [LineQuiver.windowDegree_windowEmbedding] at he
    exact congrArg P.space.grade he.symm)).toLinearMap

private theorem enlargeFiberMap_apply (P : WindowPair a n d) (v : LineQuiver m)
    (x : (enlarge h P).vertexGrade v) (u : (LineQuiver.windowEmbedding h).Fiber v) :
    (enlargeFiberMap h P v x u : P.vertexGrade u.val).val = x.val := (rfl)

private theorem enlargeFiberMap_bijective (P : WindowPair a n d) (v : LineQuiver m) :
    Function.Bijective (enlargeFiberMap h P v) := by
  classical
  by_cases hv : v ∈ Set.range (LineQuiver.windowEmbedding h).obj
  · obtain ⟨u, rfl⟩ := hv
    let : Unique ((LineQuiver.windowEmbedding h).Fiber ((LineQuiver.windowEmbedding h).obj u)) :=
      { default := ⟨u, rfl⟩, uniq := fun _ ↦ Subsingleton.elim _ _ }
    let e := LinearEquiv.piUnique ℂ (fun w : (LineQuiver.windowEmbedding h).Fiber
      ((LineQuiver.windowEmbedding h).obj u) ↦ QuiverRep.vertexSpace ℂ _ P.representation w.val)
    apply (Function.Bijective.of_comp_iff' e.bijective _).mp
    have he : (enlarge h P).vertexGrade ((LineQuiver.windowEmbedding h).obj u) =
        P.vertexGrade u := (vertexGrade_enlarge h P u).symm
    -- piUnique evaluates the fiber product at its default element, here ⟨u, rfl⟩.
    change Function.Bijective (fun x ↦ enlargeFiberMap h P _ x ⟨u, rfl⟩)
    exact (LinearEquiv.ofEq _ _ he).bijective
  · let : Subsingleton ((enlarge h P).vertexGrade v) :=
      Submodule.subsingleton_iff_eq_bot.mpr (grade_enlarge_eq_bot h P v hv)
    let : IsEmpty ((LineQuiver.windowEmbedding h).Fiber v) :=
      ⟨fun u ↦ hv ⟨u.val, u.property⟩⟩
    exact Function.bijective_of_subsingleton' _

private theorem enlargeFiberMap_arrowMap (P : WindowPair a n d) {v w : LineQuiver m}
    (e : v ⟶ w) (x : (enlarge h P).vertexGrade v) :
    enlargeFiberMap h P w ((enlarge h P).arrowMap e x) =
      (LineQuiver.windowEmbedding h).extendByZeroMap P.representation e
        (enlargeFiberMap h P v x) := by
  classical
  funext u
  obtain ⟨u, rfl⟩ := u
  by_cases hv : v ∈ Set.range (LineQuiver.windowEmbedding h).obj
  · obtain ⟨v, rfl⟩ := hv
    have he := LineQuiver.windowDegree_target b d e
    rw [LineQuiver.windowDegree_windowEmbedding, LineQuiver.windowDegree_windowEmbedding] at he
    obtain ⟨e'⟩ := (LineQuiver.nonempty_hom_iff_windowDegree a d v u).mpr he
    have he' : (LineQuiver.windowEmbedding h).map e' = e := Subsingleton.elim _ _
    rw [← he']
    rw [QuiverEmbedding.extendByZeroMap_map_apply]
    apply Subtype.ext
    rw [enlargeFiberMap_apply, coe_arrowMap_apply]
    calc
      _ = P.pair.operator (enlargeFiberMap h P _ x ⟨v, rfl⟩ : P.vertexGrade v).val :=
        congrArg P.pair.operator (enlargeFiberMap_apply h P _ x ⟨v, rfl⟩).symm
      _ = _ := (coe_arrowMap_apply P e' (enlargeFiberMap h P _ x ⟨v, rfl⟩)).symm
  · have hx : x = 0 := Subtype.ext ((Submodule.mem_bot ℂ).mp
      (grade_enlarge_eq_bot h P v hv ▸ x.property))
    subst x
    simp only [map_zero, Pi.zero_apply]

/-- The representation of an enlarged window is the extension by zero of the representation
on the original window, using the degree-preserving embedding of paths. -/
noncomputable def representationEnlargeExtendByZeroIso (P : WindowPair a n d) :
    (enlarge h P).representation ≅
      (LineQuiver.windowEmbedding h).extendByZeroRep P.representation :=
  Paths.liftNatIso (fun v ↦ ((LinearEquiv.ofBijective (enlargeFiberMap h P v)
    (enlargeFiberMap_bijective h P v)).trans
    ((LineQuiver.windowEmbedding h).extendByZeroRepFiberEquiv P.representation v).symm).toModuleIso)
    fun {v w} e ↦ by
      rw [Paths.lift_toPath]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      apply ((LineQuiver.windowEmbedding h).extendByZeroRepFiberEquiv P.representation w).injective
      -- The composition acts by the fiber map followed by the inverse fiber equivalence.
      let φ := LineQuiver.windowEmbedding h
      let z := (φ.extendByZeroRepFiberEquiv P.representation v).symm (enlargeFiberMap h P v x)
      calc
        _ = enlargeFiberMap h P w ((enlarge h P).arrowMap e x) :=
          LinearEquiv.apply_symm_apply _ _
        _ = φ.extendByZeroMap P.representation e (enlargeFiberMap h P v x) :=
          enlargeFiberMap_arrowMap h P e x
        _ = φ.extendByZeroMap P.representation e
            (φ.extendByZeroRepFiberEquiv P.representation v z) :=
          congrArg (φ.extendByZeroMap P.representation e) (LinearEquiv.apply_symm_apply _ _).symm
        _ = _ := (φ.extendByZeroRepFiberEquiv_map_apply P.representation e z).symm

private theorem representationEnlargeExtendByZeroIso_hom_app (P : WindowPair a n d)
    (v : LineQuiver m) :
    (representationEnlargeExtendByZeroIso h P).hom.app v =
      ((LinearEquiv.ofBijective (enlargeFiberMap h P v) (enlargeFiberMap_bijective h P v)).trans
        ((LineQuiver.windowEmbedding h).extendByZeroRepFiberEquiv P.representation v).symm
      ).toModuleIso.hom := rfl

/-- Over an original vertex, the extension-by-zero comparison identifies the same vector. -/
@[simp]
theorem representationEnlargeExtendByZeroIso_hom_app_apply (P : WindowPair a n d)
    (v : LineQuiver n) (x : (enlarge h P).vertexGrade ((LineQuiver.windowEmbedding h).obj v)) :
    Subtype.val (α := P.space.Carrier) (p := (· ∈ P.vertexGrade v))
      ((LineQuiver.windowEmbedding h).extendByZeroRepVertexSpaceEquiv P.representation v
        ((representationEnlargeExtendByZeroIso h P).hom.app
          ((LineQuiver.windowEmbedding h).obj v) x)) = x.val := by
  let φ := LineQuiver.windowEmbedding h
  let i := φ.obj v
  have he : (representationEnlargeExtendByZeroIso h P).hom.app i x =
      (φ.extendByZeroRepFiberEquiv P.representation i).symm (enlargeFiberMap h P i x) :=
    congrArg (fun g ↦ g x) (representationEnlargeExtendByZeroIso_hom_app h P i)
  calc
    _ = (φ.extendByZeroRepFiberEquiv P.representation i
        ((representationEnlargeExtendByZeroIso h P).hom.app i x) ⟨v, rfl⟩ : P.vertexGrade v).val :=
      congrArg (fun y : P.vertexGrade v ↦ y.val)
        (φ.extendByZeroRepVertexSpaceEquiv_apply P.representation v _)
    _ = (enlargeFiberMap h P i x ⟨v, rfl⟩ : P.vertexGrade v).val :=
      congrArg (fun y ↦ (y ⟨v, rfl⟩ : P.vertexGrade v).val)
        ((congrArg (φ.extendByZeroRepFiberEquiv P.representation i) he).trans
          (LinearEquiv.apply_symm_apply _ _))
    _ = _ := enlargeFiberMap_apply h P i x ⟨v, rfl⟩

/-- The extension-by-zero comparison is natural in graded intertwiners. -/
theorem representationEnlargeExtendByZeroIso_naturality {P Q : WindowPair a n d} (f : P ⟶ Q) :
    representationMap ((enlargeFunctor h).map f) ≫
        (representationEnlargeExtendByZeroIso h Q).hom =
      (representationEnlargeExtendByZeroIso h P).hom ≫
        eqToHom ((LineQuiver.windowEmbedding h).extendByZeroFunctor_obj
          (M := P.representation)).symm ≫
        ((LineQuiver.windowEmbedding h).extendByZeroFunctor ℂ).map (representationMap f) ≫
        eqToHom ((LineQuiver.windowEmbedding h).extendByZeroFunctor_obj
          (M := Q.representation)) := by
  apply NatTrans.ext
  funext v
  by_cases hv : v ∈ Set.range (LineQuiver.windowEmbedding h).obj
  · obtain ⟨u, rfl⟩ := hv
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply ((LineQuiver.windowEmbedding h).extendByZeroRepVertexSpaceEquiv
      Q.representation u).injective
    apply Subtype.ext
    let φ := LineQuiver.windowEmbedding h
    let i := φ.obj u
    let castP := eqToHom (φ.extendByZeroFunctor_obj (M := P.representation))
    let castPInv := eqToHom (φ.extendByZeroFunctor_obj (M := P.representation)).symm
    have hcancel : castPInv ≫ castP = 𝟙 (φ.extendByZeroRep P.representation) := by
      simp [castP, castPInv]
    have hcancel_app (z : (φ.extendByZeroRep P.representation).obj i) :
        castP.app i (castPInv.app i z) = z :=
      congrArg (fun g ↦ g.app i z) hcancel
    have hmap (z : (φ.extendByZeroRep P.representation).obj i) :
        φ.extendByZeroRepVertexSpaceEquiv Q.representation u
          ((eqToHom (φ.extendByZeroFunctor_obj (M := Q.representation))).app i
            (((φ.extendByZeroFunctor ℂ).map (representationMap f)).app i (castPInv.app i z))) =
          (representationMap f).app u (φ.extendByZeroRepVertexSpaceEquiv P.representation u z) := by
      calc
        _ = (representationMap f).app u
            (φ.extendByZeroRepVertexSpaceEquiv P.representation u
              (castP.app i (castPInv.app i z))) :=
          φ.extendByZeroFunctor_map_app_apply (representationMap f) u (castPInv.app i z)
        _ = _ := congrArg (fun y ↦ (representationMap f).app u
          (φ.extendByZeroRepVertexSpaceEquiv P.representation u y)) (hcancel_app z)
    -- Evaluate both composites on the grade vector using the component computation.
    simp only [NatTrans.comp_app]
    change (φ.extendByZeroRepVertexSpaceEquiv Q.representation u
      ((representationEnlargeExtendByZeroIso h Q).hom.app i
        (vertexMap ((enlargeFunctor h).map f) i x))).val =
      (φ.extendByZeroRepVertexSpaceEquiv Q.representation u
        ((eqToHom (φ.extendByZeroFunctor_obj (M := Q.representation))).app i
          (((φ.extendByZeroFunctor ℂ).map (representationMap f)).app i
            (castPInv.app i ((representationEnlargeExtendByZeroIso h P).hom.app i x))))).val
    rw [hmap]
    calc
      _ = f.toLinearMap (x : (enlarge h P).vertexGrade i).val :=
        (representationEnlargeExtendByZeroIso_hom_app_apply h Q u
          (vertexMap ((enlargeFunctor h).map f) i x)).trans
            (coe_vertexMap_apply ((enlargeFunctor h).map f) i x)
      _ = _ := (congrArg f.toLinearMap
        (representationEnlargeExtendByZeroIso_hom_app_apply h P u x)).symm
  · exact ((LineQuiver.windowEmbedding h).isZero_extendByZeroRep_obj_of_not_mem_range
      Q.representation v hv).eq_of_tgt _ _

end Enlarge

end WindowPair
end TauCeti
