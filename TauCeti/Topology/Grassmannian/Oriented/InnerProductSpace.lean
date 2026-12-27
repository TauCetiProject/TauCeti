/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.LinearAlgebra.Orientation
public import TauCeti.Geometry.Manifold.Instances.Stiefel
import Mathlib.Analysis.InnerProductSpace.Orientation
import TauCeti.Analysis.InnerProductSpace.ExteriorPower.Basic
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import TauCeti.LinearAlgebra.ExteriorPower.Basis

/-!
# The oriented Grassmannian of a real inner product space

An oriented `k`-plane of a real inner product space `E` is a subspace `P` of dimension `k`
together with an orientation of `P`. The oriented `k`-planes form the type
`TauCeti.OrientedGrassmannian E k`, the sigma type of the planes of dimension `k` with an
`Orientation ℝ P (Fin k)`, written as a structure. Reversing the orientation is the negation
`p ↦ -p`, a fixed-point-free involution whose orbits are the fibres of the map
`TauCeti.OrientedGrassmannian.plane` forgetting the orientation
(`TauCeti.OrientedGrassmannian.eq_or_eq_neg_of_plane_eq`).

A linearly independent frame `v : Fin k → E` spans the oriented plane
`TauCeti.OrientedGrassmannian.ofLinearIndependent v`: its span, oriented by the basis `v`. On the
Stiefel manifold `TauCeti.stiefel E k` of orthonormal frames this gives
`TauCeti.OrientedGrassmannian.ofStiefel`, which is onto in positive degree. Two orthonormal frames
span the same oriented plane exactly when they have the same wedge `v₁ ∧ ⋯ ∧ v_k`, that is exactly
when they differ by a special orthogonal change of frame
(`TauCeti.OrientedGrassmannian.ofStiefel_eq_ofStiefel_iff`). The oriented Grassmannian carries the
quotient topology of `ofStiefel`, so in positive degree it is the orbit space of the orthonormal
frames under the right action of `SO(k)`; it is compact when `E` is finite-dimensional, and
reversing orientation is continuous. Degree zero is excluded from the statements that need a frame
of every oriented plane: the zero plane carries two orientations, while the only orthonormal
frame, the empty one, spans it with its canonical orientation.

## Main definitions

* `TauCeti.OrientedGrassmannian E k`: the oriented `k`-planes of `E`.
* `TauCeti.OrientedGrassmannian.ofLinearIndependent`: the oriented span of an independent frame.
* `TauCeti.OrientedGrassmannian.ofStiefel`: the oriented span of an orthonormal frame.

## Main results

* `TauCeti.OrientedGrassmannian.ofLinearIndependent_eq_ofLinearIndependent_iff_det_pos`: a frame
  in the span of an independent frame `v` spans the same oriented plane exactly when its
  determinant with respect to `v` is positive.
* `TauCeti.OrientedGrassmannian.ofStiefel_eq_ofStiefel_iff`: two orthonormal frames span the same
  oriented plane exactly when they differ by a special orthogonal change of frame, and
  `TauCeti.OrientedGrassmannian.ofStiefel_eq_ofStiefel_iff_ιMulti_eq` exactly when they have the
  same wedge.
* `TauCeti.OrientedGrassmannian.ofStiefel_surjective`: in positive degree every oriented plane is
  spanned by an orthonormal frame.
* `TauCeti.OrientedGrassmannian.isOpen_iff`, `TauCeti.OrientedGrassmannian.isClosed_iff` and
  `TauCeti.OrientedGrassmannian.continuous_iff`: in every degree, open and closed sets and
  continuous maps out of the oriented Grassmannian are detected on orthonormal frames.
* `TauCeti.OrientedGrassmannian.isQuotientMap_ofStiefel` gives the Stiefel quotient in
  positive degree. The oriented Grassmannian is compact in finite dimension in every degree.
* `TauCeti.OrientedGrassmannian.boolHomeomorphZero` identifies the two orientations in degree
  zero with a discrete pair, with `true` for the orientation of the empty frame.
* `TauCeti.OrientedGrassmannian.ofStiefel_update_neg` and the `ContinuousNeg` instance: negating
  one vector of a frame reverses the orientation of its span, and orientation reversal is
  continuous.

## References

* A. Hatcher, *Vector Bundles and K-Theory*, version 2.2, 2017, §1.2.
* R. Harvey and H. B. Lawson, *Calibrated geometries*, Acta Math. 148 (1982), §II.3.
-/

public section

noncomputable section

open Module Set Submodule

namespace TauCeti

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (k : ℕ)

/-- The **oriented Grassmannian** of oriented `k`-planes of a real inner product space `E`: the
subspaces `P` of dimension `k`, each with an orientation of `P`. -/
structure OrientedGrassmannian where
  /-- The underlying `k`-plane of an oriented plane. -/
  plane : Submodule ℝ E
  /-- The underlying plane has dimension `k`. -/
  rank_plane : Module.rank ℝ plane = k
  /-- The orientation of an oriented plane. -/
  orientation : Orientation ℝ plane (Fin k)

namespace OrientedGrassmannian

variable {E k}

instance (p : OrientedGrassmannian E k) : FiniteDimensional ℝ p.plane :=
  Module.finite_of_rank_eq_nat p.rank_plane

/-- The underlying plane of an oriented `k`-plane has dimension `k`. -/
@[simp]
theorem finrank_plane (p : OrientedGrassmannian E k) : finrank ℝ p.plane = k :=
  finrank_eq_of_rank_eq p.rank_plane

/-- Two oriented planes are equal when their planes are equal and the identification of the
planes carries one orientation to the other. -/
theorem ext {p q : OrientedGrassmannian E k} (h : p.plane = q.plane)
    (ho : Orientation.map (Fin k) (LinearEquiv.ofEq _ _ h) p.orientation = q.orientation) :
    p = q := by
  obtain ⟨P, hP, o⟩ := p
  obtain ⟨Q, hQ, o'⟩ := q
  dsimp only at h ho
  subst h
  simp only [LinearEquiv.ofEq_rfl, Orientation.map_refl, Equiv.refl_apply] at ho
  subst ho
  rfl

/-- Two oriented planes are equal exactly when their planes are equal and the identification of
the planes carries one orientation to the other. -/
theorem ext_iff {p q : OrientedGrassmannian E k} :
    p = q ↔ ∃ h : p.plane = q.plane,
      Orientation.map (Fin k) (LinearEquiv.ofEq _ _ h) p.orientation = q.orientation := by
  refine ⟨?_, fun ⟨h, ho⟩ ↦ ext h ho⟩
  rintro rfl
  exact ⟨rfl, by simp⟩

/-- Two orientations of the same plane give the same oriented plane exactly when they are
equal. -/
theorem mk_eq_mk_iff {P : Submodule ℝ E} {hP hP' : Module.rank ℝ P = k}
    {o o' : Orientation ℝ P (Fin k)} : (⟨P, hP, o⟩ : OrientedGrassmannian E k) = ⟨P, hP', o'⟩ ↔
      o = o' := by
  simp [ext_iff]

/-- Reversing the orientation of an oriented plane. -/
instance : Neg (OrientedGrassmannian E k) :=
  ⟨fun p ↦ ⟨p.plane, p.rank_plane, -p.orientation⟩⟩

/-- Reversing orientation keeps the underlying plane. -/
@[simp]
theorem plane_neg (p : OrientedGrassmannian E k) : (-p).plane = p.plane :=
  (rfl)

/-- Reversing orientation negates the orientation of the plane. -/
@[simp]
theorem orientation_neg (p : OrientedGrassmannian E k) : (-p).orientation = -p.orientation :=
  (rfl)

/-- Reversing the orientation of `(P, o)` gives `(P, -o)`. -/
@[simp]
theorem neg_mk (P : Submodule ℝ E) (hP : Module.rank ℝ P = k) (o : Orientation ℝ P (Fin k)) :
    -(⟨P, hP, o⟩ : OrientedGrassmannian E k) = ⟨P, hP, -o⟩ :=
  (rfl)

instance : InvolutiveNeg (OrientedGrassmannian E k) where
  neg_neg p := by
    obtain ⟨P, hP, o⟩ := p
    simp only [neg_mk, mk_eq_mk_iff]
    exact neg_neg o

/-- Reversing the orientation of an oriented plane changes it. -/
theorem neg_ne_self (p : OrientedGrassmannian E k) : -p ≠ p := by
  obtain ⟨P, hP, o⟩ := p
  simpa using Module.Ray.ne_neg_self o |>.symm

/-- Two oriented planes with the same underlying plane are equal or opposite. -/
theorem eq_or_eq_neg_of_plane_eq {p q : OrientedGrassmannian E k} (h : p.plane = q.plane) :
    p = q ∨ p = -q := by
  obtain ⟨Q, hQ, o'⟩ := q
  obtain ⟨P, hP, o⟩ := p
  dsimp only at h
  subst h
  have : Module.Finite ℝ P := Module.finite_of_rank_eq_nat hP
  rcases Orientation.eq_or_eq_neg o o' (by simp [finrank_eq_of_rank_eq hP]) with h | h <;>
    simp [h]

/-! ### Oriented spans of frames -/

/-- The oriented plane spanned by a linearly independent frame `v`: the span of `v`, oriented by
the basis `v`. -/
def ofLinearIndependent (v : Fin k → E) (hv : LinearIndependent ℝ v) : OrientedGrassmannian E k
    where
  plane := span ℝ (range v)
  rank_plane := by rw [rank_eq_card_basis (Basis.span hv), Fintype.card_fin]
  orientation := (Basis.span hv).orientation

/-- The plane spanned by an independent frame is its span. -/
@[simp]
theorem plane_ofLinearIndependent (v : Fin k → E) (hv : LinearIndependent ℝ v) :
    (ofLinearIndependent v hv).plane = span ℝ (range v) :=
  (rfl)

/-- The oriented span of an independent frame `v` is its span with the orientation of the basis
`v`. -/
theorem ofLinearIndependent_def (v : Fin k → E) (hv : LinearIndependent ℝ v) :
    ofLinearIndependent v hv = ⟨span ℝ (range v),
      by rw [rank_eq_card_basis (Basis.span hv), Fintype.card_fin], (Basis.span hv).orientation⟩ :=
  (rfl)

/-- The oriented span of the frame of a basis `c` of a `k`-plane `P` is `P` with the orientation
of `c`. -/
theorem ofLinearIndependent_eq_mk {P : Submodule ℝ E} (hP : Module.rank ℝ P = k)
    (c : Basis (Fin k) ℝ P) {v : Fin k → E} (hv : LinearIndependent ℝ v) (hcv : ∀ i, c i = v i) :
    ofLinearIndependent v hv = ⟨P, hP, c.orientation⟩ := by
  have hv' : v = P.subtype ∘ c := funext fun i ↦ (hcv i).symm
  have hspan : span ℝ (range v) = P := by
    rw [hv', range_comp, span_image, c.span_eq, map_subtype_top]
  rw [ofLinearIndependent_def]
  refine ext hspan ?_
  dsimp only
  rw [← Basis.orientation_map]
  congr 1
  refine Basis.eq_of_apply_eq fun i ↦ Subtype.ext ?_
  simp [hcv]

/-- A linearly independent frame `w` in the span of an independent frame `v` is a basis of that
span, so its oriented span is that span with the orientation of this basis. -/
private theorem exists_basis_ofLinearIndependent_eq_mk {v w : Fin k → E}
    (hv : LinearIndependent ℝ v) (hw : LinearIndependent ℝ w)
    (hwv : ∀ j, w j ∈ span ℝ (range v)) :
    ∃ (hP : Module.rank ℝ (span ℝ (range v)) = k) (c : Basis (Fin k) ℝ (span ℝ (range v))),
      ⇑c = (fun j ↦ ⟨w j, hwv j⟩) ∧ ofLinearIndependent w hw = ⟨_, hP, c.orientation⟩ := by
  have : FiniteDimensional ℝ (span ℝ (range v)) := .span_of_finite ℝ (finite_range v)
  have hw' : LinearIndependent ℝ fun j ↦ (⟨w j, hwv j⟩ : span ℝ (range v)) :=
    LinearIndependent.of_comp (span ℝ (range v)).subtype hw
  have hP : Module.rank ℝ (span ℝ (range v)) = k := by
    rw [rank_eq_card_basis (Basis.span hv), Fintype.card_fin]
  let c := basisOfLinearIndependentOfCardEqFinrank' _ hw' (by rw [finrank_span_eq_card hv])
  have hc : ⇑c = fun j ↦ ⟨w j, hwv j⟩ := coe_basisOfLinearIndependentOfCardEqFinrank' ..
  exact ⟨hP, c, hc, ofLinearIndependent_eq_mk hP c hw fun j ↦ by rw [hc]⟩

/-- Let `v` be a linearly independent frame and `w` a linearly independent frame in the span of
`v`. Then `w` spans the same oriented plane as `v` exactly when the determinant of `w` with
respect to the basis `v` of that span is positive. -/
theorem ofLinearIndependent_eq_ofLinearIndependent_iff_det_pos {v w : Fin k → E}
    (hv : LinearIndependent ℝ v) (hw : LinearIndependent ℝ w)
    (hwv : ∀ j, w j ∈ span ℝ (range v)) :
    ofLinearIndependent w hw = ofLinearIndependent v hv ↔
      0 < (Basis.span hv).det fun j ↦ ⟨w j, hwv j⟩ := by
  obtain ⟨hP, c, hc, h⟩ := exists_basis_ofLinearIndependent_eq_mk hv hw hwv
  rw [h, ofLinearIndependent_def, mk_eq_mk_iff, eq_comm, Basis.orientation_eq_iff_det_pos, hc]

/-- Let `v` be a linearly independent frame and `w` a linearly independent frame in the span of
`v`. Then `w` spans the oppositely oriented plane exactly when the determinant of `w` with respect
to the basis `v` of that span is negative. -/
theorem ofLinearIndependent_eq_neg_iff_det_neg {v w : Fin k → E}
    (hv : LinearIndependent ℝ v) (hw : LinearIndependent ℝ w)
    (hwv : ∀ j, w j ∈ span ℝ (range v)) :
    ofLinearIndependent w hw = -ofLinearIndependent v hv ↔
      (Basis.span hv).det (fun j ↦ ⟨w j, hwv j⟩) < 0 := by
  obtain ⟨hP, c, hc, h⟩ := exists_basis_ofLinearIndependent_eq_mk hv hw hwv
  have hd : (Basis.span hv).det c ≠ 0 := ((Basis.span hv).isUnit_det c).ne_zero
  rw [h, ofLinearIndependent_def, neg_mk, mk_eq_mk_iff, ← Basis.orientation_ne_iff_eq_neg, ne_eq,
    eq_comm, Basis.orientation_eq_iff_det_pos, not_lt, ← hc]
  exact ⟨fun h ↦ h.lt_of_ne hd, le_of_lt⟩

/-- The oriented plane spanned by an orthonormal frame. -/
def ofStiefel (v : stiefel E k) : OrientedGrassmannian E k :=
  ofLinearIndependent v (mem_stiefel_iff.1 v.property).linearIndependent

/-- The plane spanned by an orthonormal frame is its span. -/
@[simp]
theorem plane_ofStiefel (v : stiefel E k) :
    (ofStiefel v).plane = span ℝ (range (v : Fin k → E)) :=
  (rfl)

/-- The oriented span of an orthonormal frame is its oriented span as an independent frame. -/
theorem ofStiefel_def (v : stiefel E k) :
    ofStiefel v =
      ofLinearIndependent (v : Fin k → E) (mem_stiefel_iff.1 v.property).linearIndependent :=
  (rfl)

/-- Two orthonormal frames span the same oriented plane exactly when they have the same wedge
`v₁ ∧ ⋯ ∧ v_k`. -/
theorem ofStiefel_eq_ofStiefel_iff_ιMulti_eq {v w : stiefel E k} :
    ofStiefel w = ofStiefel v ↔
      exteriorPower.ιMulti ℝ k (w : Fin k → E) = exteriorPower.ιMulti ℝ k (v : Fin k → E) := by
  have hv := mem_stiefel_iff.1 v.property
  have hw := mem_stiefel_iff.1 w.property
  -- Under either condition every vector of `w` lies in the span of `v`.
  suffices H : (∀ j, (w : Fin k → E) j ∈ span ℝ (range (v : Fin k → E))) →
      (ofStiefel w = ofStiefel v ↔
        exteriorPower.ιMulti ℝ k (w : Fin k → E) = exteriorPower.ιMulti ℝ k (v : Fin k → E)) by
    refine ⟨fun h ↦ (H fun j ↦ ?_).1 h, fun h ↦ (H fun j ↦ ?_).2 h⟩
    · rw [← plane_ofStiefel, ← h]
      exact subset_span (mem_range_self j)
    · obtain ⟨A, -, hA⟩ := (hv.ιMulti_eq_ιMulti_iff hw).1 h
      rw [hA]
      exact sum_mem fun i _ ↦ smul_mem _ _ (subset_span (mem_range_self i))
  intro hwv
  set P := span ℝ (range (v : Fin k → E))
  have : FiniteDimensional ℝ P := .span_of_finite ℝ (finite_range _)
  set b := Basis.span hv.linearIndependent
  set w' : Fin k → P := fun j ↦ ⟨_, hwv j⟩
  -- In `⋀ᵏ P` the wedge of `w'` is `b.det w'` times the wedge of `b`. Both frames are orthonormal,
  -- so both wedges are unit vectors and `|b.det w'| = 1`.
  have hP := b.exteriorPower_ιMulti_eq_det_smul w'
  have hb : Orthonormal ℝ b := by
    rw [← P.subtypeₗᵢ.orthonormal_comp_iff]
    convert hv using 1
    ext
    simp [b]
  have hw' : Orthonormal ℝ w' := by
    rw [← P.subtypeₗᵢ.orthonormal_comp_iff]
    exact hw
  have habs : |b.det w'| = 1 := by
    simpa [hb.norm_ιMulti, hw'.norm_ιMulti, norm_smul] using (congrArg norm hP).symm
  -- Including `P` into `E`, the same relation holds between the wedges of `w` and `v` in `⋀ᵏ E`.
  have hE : exteriorPower.ιMulti ℝ k (w : Fin k → E) =
      b.det w' • exteriorPower.ιMulti ℝ k (v : Fin k → E) := by
    have h := congrArg (exteriorPower.map k P.subtype) hP
    rw [map_smul, exteriorPower.map_apply_ιMulti, exteriorPower.map_apply_ιMulti] at h
    convert h using 3 <;> ext <;> simp [b, w']
  have hne : exteriorPower.ιMulti ℝ k (v : Fin k → E) ≠ 0 :=
    (exteriorPower.ιMulti_ne_zero_iff _).2 hv.linearIndependent
  rw [ofStiefel_def, ofStiefel_def, ofLinearIndependent_eq_ofLinearIndependent_iff_det_pos _ _ hwv,
    hE]
  rcases (abs_eq zero_le_one).1 habs with h | h <;> rw [h]
  · simp
  · refine iff_of_false (by norm_num) fun h' ↦ ?_
    have h1 : (-1 : ℝ) = 1 := smul_left_injective ℝ hne (h'.trans (one_smul ℝ _).symm)
    norm_num at h1

/-- Two orthonormal frames span the same oriented plane exactly when they differ by a special
orthogonal change of frame `wⱼ = ∑ i, A j i • vᵢ`, `A ∈ SO(k)`. -/
theorem ofStiefel_eq_ofStiefel_iff {v w : stiefel E k} :
    ofStiefel w = ofStiefel v ↔ ∃ A ∈ Matrix.specialOrthogonalGroup (Fin k) ℝ,
      (w : Fin k → E) = fun j ↦ ∑ i, A j i • (v : Fin k → E) i := by
  rw [ofStiefel_eq_ofStiefel_iff_ιMulti_eq,
    (mem_stiefel_iff.1 v.property).ιMulti_eq_ιMulti_iff (mem_stiefel_iff.1 w.property)]

/-- Negating one vector of an orthonormal frame reverses the orientation of its span. -/
@[simp]
theorem ofStiefel_update_neg (v : stiefel E k) (i : Fin k) :
    ofStiefel ⟨_, update_neg_mem_stiefel v i⟩ = -ofStiefel v := by
  classical
  have hvo := (mem_stiefel_iff.1 v.property).linearIndependent
  set b := Basis.span hvo
  have hwv (j : Fin k) : Function.update (v : Fin k → E) i (-(v : Fin k → E) i) j ∈
      span ℝ (range (v : Fin k → E)) := by
    rcases eq_or_ne j i with rfl | hj
    · simpa using neg_mem (subset_span (R := ℝ) (mem_range_self (f := (v : Fin k → E)) j))
    · simpa [Function.update_of_ne hj] using
        subset_span (R := ℝ) (mem_range_self (f := (v : Fin k → E)) j)
  -- In the basis `v` of its span, the new frame is `b` with its `i`th vector negated.
  have hw : (fun j ↦ ⟨_, hwv j⟩ : Fin k → span ℝ (range (v : Fin k → E))) =
      Function.update b i ((-1 : ℝ) • b i) := by
    funext j
    rcases eq_or_ne j i with rfl | hj <;> ext <;> simp [b, Function.update_of_ne, *]
  have hd : b.det (fun j ↦ ⟨_, hwv j⟩) = -1 := by
    rw [hw, AlternatingMap.map_update_smul, Function.update_eq_self, Basis.det_self]
    norm_num
  rw [ofStiefel_def, ofStiefel_def, ofLinearIndependent_eq_neg_iff_det_neg hvo _ hwv, hd]
  norm_num

/-- In positive degree every oriented plane is spanned by an orthonormal frame. -/
theorem ofStiefel_surjective [NeZero k] :
    Function.Surjective (ofStiefel : stiefel E k → OrientedGrassmannian E k) := by
  intro p
  let b : OrthonormalBasis (Fin k) ℝ p.plane :=
    ((stdOrthonormalBasis ℝ p.plane).reindex (finCongr p.finrank_plane)).adjustToOrientation
      p.orientation
  refine ⟨⟨fun i ↦ b i, mem_stiefel_iff.2 (b.orthonormal.comp_linearIsometry p.plane.subtypeₗᵢ)⟩,
    ?_⟩
  rw [ofStiefel_def, ofLinearIndependent_eq_mk p.rank_plane b.toBasis _ fun i ↦ by simp]
  simp only [b, OrthonormalBasis.orientation_adjustToOrientation]

/-! ### Topology -/

/-- The oriented Grassmannian carries the quotient topology of the oriented span of orthonormal
frames. -/
instance : TopologicalSpace (OrientedGrassmannian E k) :=
  TopologicalSpace.coinduced ofStiefel inferInstance

/-- The oriented span of orthonormal frames is continuous. -/
@[fun_prop]
theorem continuous_ofStiefel : Continuous (ofStiefel : stiefel E k → OrientedGrassmannian E k) :=
  continuous_coinduced_rng

/-- A set of oriented planes is open exactly when the orthonormal frames spanning its members form
an open set. -/
theorem isOpen_iff {s : Set (OrientedGrassmannian E k)} :
    IsOpen s ↔ IsOpen (ofStiefel ⁻¹' s) :=
  isOpen_coinduced

/-- A set of oriented planes is closed exactly when the orthonormal frames spanning its members
form a closed set. -/
theorem isClosed_iff {s : Set (OrientedGrassmannian E k)} :
    IsClosed s ↔ IsClosed (ofStiefel ⁻¹' s) :=
  isClosed_coinduced

/-- A map out of the oriented Grassmannian is continuous exactly when its composite with the
oriented span of orthonormal frames is. -/
theorem continuous_iff {X : Type*} [TopologicalSpace X] {f : OrientedGrassmannian E k → X} :
    Continuous f ↔ Continuous (f ∘ ofStiefel) :=
  continuous_coinduced_dom

/-- Reversing orientation is continuous, so it is an involutive homeomorphism of the oriented
Grassmannian exchanging the two orientations of each plane. -/
instance : ContinuousNeg (OrientedGrassmannian E k) where
  continuous_neg := by
    refine continuous_iff.2 ?_
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · -- In degree zero there is at most one frame, the empty one.
      exact continuous_of_const fun v w ↦ by rw [Subsingleton.elim v w]
    · -- Otherwise reversing orientation is induced by negating the first vector of a frame.
      have h : (fun p : OrientedGrassmannian E k ↦ -p) ∘ ofStiefel =
          fun v ↦ ofStiefel ⟨_, update_neg_mem_stiefel v ⟨0, hk⟩⟩ :=
        funext fun v ↦ (ofStiefel_update_neg v ⟨0, hk⟩).symm
      rw [h]
      exact continuous_ofStiefel.comp (Continuous.subtype_mk
        (continuous_subtypeVal.update (⟨0, hk⟩ : Fin k)
          ((continuous_apply _).comp continuous_subtypeVal).neg) _)

/-- In positive degree the oriented span of orthonormal frames is a quotient map, so the oriented
Grassmannian is the orbit space of the orthonormal frames under `SO(k)`
(`TauCeti.OrientedGrassmannian.ofStiefel_eq_ofStiefel_iff`). -/
theorem isQuotientMap_ofStiefel [NeZero k] :
    Topology.IsQuotientMap (ofStiefel : stiefel E k → OrientedGrassmannian E k) :=
  ⟨⟨rfl⟩, ofStiefel_surjective⟩

/-! ### The two orientations in degree zero -/

/-- The only underlying plane in degree zero is the zero subspace. -/
@[simp]
theorem plane_eq_bot (p : OrientedGrassmannian E 0) : p.plane = ⊥ :=
  Submodule.finrank_eq_zero.mp p.finrank_plane

/-- The zero plane with the canonical positive orientation of the empty basis. -/
def positiveZero (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    OrientedGrassmannian E 0 :=
  ⟨⊥, by simp, positiveOrientation⟩

/-- The orientation of the distinguished zero plane is the positive ray. -/
@[simp]
theorem orientation_positiveZero : (positiveZero E).orientation = positiveOrientation :=
  (rfl)

/-- Every empty frame selects the canonical orientation. -/
theorem ofStiefel_zero (v : stiefel E 0) : ofStiefel v = positiveZero E := by
  rw [ofStiefel_def, ofLinearIndependent_def, Basis.orientation_isEmpty]
  exact ext (by rw [plane_eq_bot, plane_eq_bot])
    ((Orientation.map_positiveOrientation_of_isEmpty _ _).trans orientation_positiveZero.symm)

/-- In every degree an oriented plane has an orthonormal representative up to sign. -/
theorem exists_eq_ofStiefel_or_eq_neg (p : OrientedGrassmannian E k) :
    ∃ v : stiefel E k, p = ofStiefel v ∨ p = -ofStiefel v := by
  cases k with
  | zero =>
    exact ⟨⟨![], mem_stiefel_iff.2 (by simp [Orthonormal, Pairwise])⟩,
      eq_or_eq_neg_of_plane_eq (by rw [plane_eq_bot, plane_eq_bot])⟩
  | succ k =>
    obtain ⟨v, rfl⟩ := ofStiefel_surjective p
    exact ⟨v, .inl rfl⟩

instance : DiscreteTopology (OrientedGrassmannian E 0) :=
  discreteTopology_iff_forall_isOpen.2 fun _ ↦ isOpen_iff.2 (isOpen_discrete _)

/-- The discrete sign datum of the zero plane, with `true` denoting its positive orientation. -/
def boolHomeomorphZero (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Bool ≃ₜ OrientedGrassmannian E 0 :=
  Homeomorph.ofDiscrete (Equiv.ofBijective
    (fun b : Bool ↦ if b then positiveZero E else -positiveZero E) (by
      constructor
      · intro a b
        cases a <;> cases b <;> simp [neg_ne_self, (neg_ne_self (positiveZero E)).symm]
      · intro p
        rcases eq_or_eq_neg_of_plane_eq (p := p) (q := positiveZero E)
          (by rw [plane_eq_bot, plane_eq_bot]) with h | h
        · exact ⟨true, h.symm⟩
        · exact ⟨false, h.symm⟩))

/-- The positive sign gives the orientation of the empty frame. -/
@[simp]
theorem boolHomeomorphZero_true : boolHomeomorphZero E true = positiveZero E :=
  (rfl)

/-- The negative sign gives the opposite orientation. -/
@[simp]
theorem boolHomeomorphZero_false : boolHomeomorphZero E false = -positiveZero E :=
  (rfl)

/-- The canonical orientation has positive sign. -/
@[simp]
theorem boolHomeomorphZero_symm_positiveZero :
    (boolHomeomorphZero E).symm (positiveZero E) = true :=
  (boolHomeomorphZero E).symm_apply_eq.mpr boolHomeomorphZero_true.symm

/-- Orientation reversal flips the sign of a zero plane. -/
@[simp]
theorem boolHomeomorphZero_symm_neg (p : OrientedGrassmannian E 0) :
    (boolHomeomorphZero E).symm (-p) = !(boolHomeomorphZero E).symm p := by
  apply (boolHomeomorphZero E).injective
  obtain ⟨b, rfl⟩ := (boolHomeomorphZero E).surjective p
  rw [Homeomorph.apply_symm_apply, Homeomorph.symm_apply_apply]
  cases b <;> simp

instance : Finite (OrientedGrassmannian E 0) :=
  Finite.of_surjective _ (boolHomeomorphZero E).surjective

/-- The oriented Grassmannian of a finite-dimensional space is compact in every degree. -/
instance [FiniteDimensional ℝ E] : CompactSpace (OrientedGrassmannian E k) := by
  cases k with
  | zero => infer_instance
  | succ k =>
    exact ⟨by simpa [ofStiefel_surjective.range_eq] using
      isCompact_range (continuous_ofStiefel (E := E) (k := k + 1))⟩

end OrientedGrassmannian

end TauCeti
