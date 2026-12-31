/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Parabolic.Basic
public import TauCeti.RepresentationTheory.Langlands.LGroup.Conjugation
import TauCeti.Algebra.AlgebraicGroup.Borel.Conjugacy.Overgroup
import TauCeti.Algebra.AlgebraicGroup.Borel.Existence
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Normalizer
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Vanishing
import TauCeti.Algebra.AlgebraicGroup.Smooth.PerfectField
import TauCeti.Algebra.Group.Subgroup.Map
import TauCeti.Algebra.Group.Subgroup.Pointwise
import TauCeti.Topology.Algebra.PointTopology.HopfIdeal

/-!
# Parabolic subgroups of the L-group

Let `G = Spec H` be an affine group of finite type over an algebraically closed field `k`, and let
a group `W` act on it through `σ`. For the dual group `G` of a reductive group over a local field,
the Weil group `W` and `k = ℂ`, the semidirect product `G(k) ⋊ W` is the L-group.

A subgroup `P` of the L-group is **parabolic** if it surjects onto `W`, if `P° = P ∩ G(k)` is the
group of rational points of a parabolic subgroup of `G`, and if `P` is the normalizer of `P°` in the
L-group. Such a `P` is closed if an open subgroup of `W` acts trivially on `G`. The condition on the
normalizer follows from the others if a Borel subgroup of `G` is its own normalizer on rational
points.

The **standard** parabolic subgroups are defined relative to a Borel subgroup `B` of `G` that is
stable under `W`, such as the Borel subgroup of a pinning preserved by `W`. They are the subgroups
`Q(k) ⋊ W` for the stable parabolic subgroups `Q` of `G` containing `B`. The main theorem is that
every parabolic subgroup of the L-group is conjugate under `G(k)` to exactly one of them.

For the proof, conjugate `P°` to `Q(k)` with `Q` containing `B`. If `(h, w)` lies in `P`, it
normalizes `Q(k)`, so `h⁻¹ Q h` has the points `w (Q(k))` and contains `w (B) = B`. Hence `h` lies
in `Q(k)`, because `B` is self-normalizing. So `P` is contained in, and then equal to, `Q(k) ⋊ W`,
and `Q` is stable.

The group `G` is not assumed to be connected. The results on standard parabolic subgroups therefore
assume that a Borel subgroup of `G` is its own normalizer on rational points, and the main theorem
is false without this hypothesis. For example, let `W` be trivial, let `B'` be a Borel
subgroup of `SL₂`, and let `G = (SL₂ × SL₂) ⋊ ℤ/2`, where `ℤ/2` exchanges the factors. The parabolic
subgroups `SL₂ × B'` and `B' × SL₂` both contain the Borel subgroup `B' × B'`, and they are
conjugate but not equal. For smooth connected `G` the hypothesis is Chevalley's normalizer theorem.
For `GLₙ₊₁` it is proved, and
`TauCeti.RepresentationTheory.Langlands.LGroup.Parabolic.GeneralLinear` states the results without
it. The same hypothesis appears in `TauCeti.HopfIdeal.IsBorelOverAlgClosed.conjugate_eq_iff`.

## Main definitions

* `TauCeti.Langlands.LGroup.IsParabolic`: parabolic subgroups of the L-group.

## Main results

* `TauCeti.Langlands.LGroup.IsParabolic.isClosed`: parabolic subgroups are closed if an open
  subgroup of `W` acts trivially.
* `TauCeti.Langlands.LGroup.isParabolic_top`: the whole L-group is parabolic.
* `TauCeti.Langlands.LGroup.isParabolic_conj_smul_iff`: a conjugate of a parabolic subgroup is
  parabolic.
* `TauCeti.Langlands.LGroup.isParabolic_iff`: parabolic subgroups in terms of the action of the
  L-group on the closed subgroups of `G`.
* `TauCeti.Langlands.LGroup.isParabolic_normalizer_iff`: for a parabolic subgroup `Q` of `G` that is
  its own normalizer on rational points, the normalizer of `Q(k)` in the L-group is parabolic
  exactly when `W` preserves the conjugacy class of `Q`.

The following results assume that a Borel subgroup of `G` is its own normalizer on rational points.

* `TauCeti.Langlands.LGroup.isParabolic_semidirectSubgroup`: the subgroup `Q(k) ⋊ W` is parabolic
  for a stable parabolic subgroup `Q` of `G`.
* `TauCeti.Langlands.LGroup.isParabolic_normalizer_iff_of_isBorelOverAlgClosed`: the preceding
  equivalence holds for every parabolic subgroup `Q` of `G`.
* `TauCeti.Langlands.LGroup.isParabolic_normalizer_iff_isStable`: if `Q` contains a stable Borel
  subgroup, the normalizer of `Q(k)` in the L-group is parabolic exactly when `Q` is stable.
* `TauCeti.Langlands.LGroup.IsParabolic.existsUnique_conj_inl_smul_eq`: every parabolic subgroup of
  the L-group is conjugate under `G(k)` to exactly one standard parabolic subgroup.
* `TauCeti.Langlands.LGroup.conj_inl_smul_semidirectSubgroup_eq_iff`: an element of `G(k)`
  conjugates one standard parabolic subgroup to another only if they are equal, and then it lies in
  this subgroup.

## References

* A. Borel, *Automorphic L-functions*, §3.
* T. Kaletha, *Rigid inner forms of real and p-adic groups*, proof of Lemma 5.7.
-/

public section

open CategoryTheory Pointwise SemidirectProduct Subgroup TauCeti.CommHopfAlgCat TauCeti.HopfIdeal

open WithConv (toConv)

namespace TauCeti.Langlands.LGroup

universe u v

variable {k : Type u} [Field k] {H : FiniteTypeCommHopfAlgCat.{u, u} k} {W : Type v} [Group W]
  {σ : W →* Aut H.obj} {P : Subgroup (LGroup σ k)} {B Q R : HopfIdeal k H.obj}

/-- **Parabolic subgroups of the L-group.** A subgroup `P` of `G(k) ⋊ W` is parabolic if it surjects
onto `W`, if `P ∩ G(k)` is the group of rational points of a parabolic subgroup of `G`, and if `P`
is the normalizer of `P ∩ G(k)`. That `P` is closed follows if an open subgroup of `W` acts
trivially, see `IsParabolic.isClosed`. -/
structure IsParabolic (H : FiniteTypeCommHopfAlgCat.{u, u} k) {σ : W →* Aut H.obj}
    (P : Subgroup (LGroup σ k)) : Prop where
  /-- A parabolic subgroup surjects onto `W`. -/
  map_rightHom : P.map rightHom = ⊤
  /-- The intersection with `G(k)` consists of the points of a parabolic subgroup of `G`. -/
  exists_comap_inl_eq : ∃ I : HopfIdeal k H.obj, IsParabolicOverAlgClosed k H I ∧
    P.comap inl = quotientPointsSubgroup H.obj I (CommAlgCat.of k k)
  /-- A parabolic subgroup is the normalizer of its intersection with `G(k)`. -/
  normalizer_eq : normalizer (((P.comap inl).map inl : Subgroup (LGroup σ k)) : Set _) = P

namespace IsParabolic

/-- The base field is algebraically closed if the L-group has a parabolic subgroup, as this is part
of the notion of a parabolic subgroup of `G`. -/
theorem isAlgClosed (hP : IsParabolic H P) : IsAlgClosed k :=
  let ⟨_, hI, _⟩ := hP.exists_comap_inl_eq
  hI.isAlgClosed

/-- **A parabolic subgroup of the L-group is closed**, if an open subgroup of `W` acts trivially. -/
theorem isClosed [TopologicalSpace k] [IsTopologicalSemiring k] [T1Space k] [TopologicalSpace W]
    [IsTopologicalGroup W] (hP : IsParabolic H P) (hσ : IsOpen (σ.ker : Set W)) :
    IsClosed (P : Set (LGroup σ k)) := by
  have := isTopologicalGroup hσ k
  obtain ⟨I, -, hI⟩ := hP.exists_comap_inl_eq
  rw [← hP.normalizer_eq, hI]
  exact isClosed_normalizer_map_inl (PointTopology.isClosed_quotientPointsSubgroup k H.obj I)

/-- A conjugate of a parabolic subgroup of the L-group is parabolic. -/
theorem conj_smul (hP : IsParabolic H P) (x : LGroup σ k) : IsParabolic H (MulAut.conj x • P) := by
  -- `P` surjects onto `W`, so the conjugate by `x` is also the conjugate by a point `g` of `G`.
  obtain ⟨g, p, hp, rfl⟩ := exists_inl_mul_eq_of_map_rightHom_eq_top hP.map_rightHom x
  obtain ⟨I, hI, hPI⟩ := hP.exists_comap_inl_eq
  rw [map_mul, mul_smul, conj_smul_eq_self_of_mem hp]
  refine ⟨by rw [map_rightHom_conj_inl_smul, hP.map_rightHom],
    ⟨I.conjugate g, hI.conjugate g, ?_⟩, ?_⟩
  · simp [hPI]
  · have h : (((MulAut.conj (inl g : LGroup σ k) • P).comap inl).map inl : Subgroup (LGroup σ k)) =
        MulAut.conj (inl g : LGroup σ k) • (P.comap inl).map inl := by
      rw [comap_inl_conj_inl_smul]
      simpa only [MulEquiv.toMonoidHom_eq_coe, map_conj_eq_conj_smul] using
        (P.comap inl).map_map_conj inl g
    rw [h, ← map_conj_eq_conj_smul,
      ← map_normalizer_eq_of_bijective _ (MulAut.conj (inl g : LGroup σ k)).bijective,
      hP.normalizer_eq, map_conj_eq_conj_smul]

end IsParabolic

/-- A subgroup of the L-group is parabolic exactly when a given conjugate of it is. -/
@[simp]
theorem isParabolic_conj_smul_iff (x : LGroup σ k) :
    IsParabolic H (MulAut.conj x • P) ↔ IsParabolic H P :=
  ⟨fun h ↦ by simpa using h.conj_smul x⁻¹, fun h ↦ h.conj_smul x⟩

/-- The whole L-group is a parabolic subgroup of itself. If `G` is not smooth, then `G(k)` is the
group of rational points of its reduction, which is a parabolic subgroup of `G`. -/
@[simp]
theorem isParabolic_top [IsAlgClosed k] : IsParabolic H (⊤ : Subgroup (LGroup σ k)) where
  map_rightHom := map_top_of_surjective _ rightHom_surjective
  exists_comap_inl_eq := by
    -- The reduction of `G` is the Zariski closure of the group of all rational points.
    have hI : quotientPointsSubgroup H.obj (vanishingIdeal (⊤ : Subgroup (WithConv (H →ₐ[k] k))))
        (CommAlgCat.of k k) = ⊤ := top_unique (le_quotientPointsSubgroup_vanishingIdeal _)
    obtain ⟨B, hB⟩ := exists_minimal_isBorelCandidate H
    have hB' : IsBorelOverAlgClosed k H B := (isBorelOverAlgClosed_iff k H B).mpr ⟨‹_›, hB⟩
    have := hB'.isParabolicOverAlgClosed.isReduced
    exact ⟨_, (isParabolicOverAlgClosed_iff k H _).mpr
      ⟨‹_›, smoothCommHopfAlgProperty_of_perfectField_of_isReduced k _, B, hB',
        le_of_quotientPointsSubgroup_le (K := k) (by rw [hI]; exact le_top)⟩,
      by rw [comap_top, hI]⟩
  normalizer_eq := by
    rw [comap_top, ← MonoidHom.range_eq_map, range_inl_eq_ker_rightHom, normalizer_eq_top]

/-- **Parabolic subgroups of the L-group in terms of closed subgroups of `G`.** A subgroup `P` of
the L-group is parabolic exactly when there is a parabolic subgroup `P°` of `G`, cut out by `I`,
such that `P` meets `G(k)` in the points of `P°`, the elements of `P` are those whose action on `G`
preserves `P°`, and `w P°` is conjugate to `P°` for every `w` in `W`. -/
theorem isParabolic_iff : IsParabolic H P ↔ ∃ I : HopfIdeal k H.obj,
    IsParabolicOverAlgClosed k H I ∧
      P.comap inl = quotientPointsSubgroup H.obj I (CommAlgCat.of k k) ∧
      (∀ x, x ∈ P ↔ conjAut σ x • I = I) ∧
      ∀ w, ∃ g : WithConv (H →ₐ[k] k), (σ w • I).conjugate g = I := by
  have hsurj (I : HopfIdeal k H.obj) (h : ∀ x, x ∈ P ↔ conjAut σ x • I = I) :
      P.map rightHom = ⊤ ↔ ∀ w, ∃ g : WithConv (H →ₐ[k] k), (σ w • I).conjugate g = I := by
    simp only [Subgroup.eq_top_iff', Subgroup.mem_map, h, conjAut_smul]
    exact forall_congr' fun w ↦ ⟨fun ⟨x, hx, hw⟩ ↦ ⟨x.left, by rwa [← hw]⟩,
      fun ⟨g, hg⟩ ↦ ⟨⟨g, w⟩, hg, rfl⟩⟩
  constructor
  · rintro ⟨hr, ⟨I, hI, hPI⟩, hN⟩
    have := hI.isAlgClosed
    have := hI.isReduced
    have h (x : LGroup σ k) : x ∈ P ↔ conjAut σ x • I = I := by
      rw [← mem_normalizer_map_inl_iff, ← hPI, hN]
    exact ⟨I, hI, hPI, h, (hsurj I h).mp hr⟩
  · rintro ⟨I, hI, hPI, h, hr⟩
    have := hI.isAlgClosed
    have := hI.isReduced
    refine ⟨(hsurj I h).mpr hr, ⟨I, hI, hPI⟩, ?_⟩
    ext x
    rw [h, ← mem_normalizer_map_inl_iff, ← hPI]

/-- **When a self-normalizing parabolic subgroup of `G` extends to the L-group.** Let `Q` be a
parabolic subgroup of `G` that is its own normalizer on rational points. The normalizer of `Q(k)` in
the L-group is parabolic exactly when `w Q` is conjugate to `Q` under `G(k)` for every `w` in
`W`. -/
theorem isParabolic_normalizer_iff (hQ : IsParabolicOverAlgClosed k H Q)
    (hQN : ∀ g : WithConv (H →ₐ[k] k), Q.conjugate g = Q →
      g ∈ quotientPointsSubgroup H.obj Q (CommAlgCat.of k k)) :
    IsParabolic H (normalizer (((quotientPointsSubgroup H.obj Q (CommAlgCat.of k k)).map inl :
        Subgroup (LGroup σ k)) : Set (LGroup σ k))) ↔
      ∀ w, ∃ g : WithConv (H →ₐ[k] k), (σ w • Q).conjugate g = Q := by
  have := hQ.isAlgClosed
  have := hQ.isReduced
  have hcomap : (normalizer (((quotientPointsSubgroup H.obj Q (CommAlgCat.of k k)).map inl :
      Subgroup (LGroup σ k)) : Set (LGroup σ k))).comap inl =
      quotientPointsSubgroup H.obj Q (CommAlgCat.of k k) := by
    ext g
    rw [Subgroup.mem_comap, mem_normalizer_map_inl_iff, conjAut_inl, innerAut_smul]
    exact ⟨hQN g, conjugate_eq_self_of_mem_quotientPointsSubgroup Q⟩
  refine ⟨fun h ↦ ?_, fun h ↦ isParabolic_iff.mpr
    ⟨Q, hQ, hcomap, fun x ↦ mem_normalizer_map_inl_iff Q x, h⟩⟩
  obtain ⟨J, hJ, hJQ, -, hr⟩ := isParabolic_iff.mp h
  have := hJ.isReduced
  obtain rfl : Q = J := eq_of_quotientPointsSubgroup_eq (K := k) (hcomap.symm.trans hJQ)
  exact hr

section SelfNormalizing

variable (hB : IsBorelOverAlgClosed k H B)
  (hN : ∀ g : WithConv (H →ₐ[k] k), B.conjugate g = B →
    g ∈ quotientPointsSubgroup H.obj B (CommAlgCat.of k k))
include hB hN

/-- **The normalizer condition is automatic.** If some Borel subgroup of `G` is its own normalizer
on rational points, then a subgroup of the L-group is parabolic as soon as it surjects onto `W` and
meets `G(k)` in the points of a parabolic subgroup of `G`. -/
theorem isParabolic_iff_of_isBorelOverAlgClosed : IsParabolic H P ↔ P.map rightHom = ⊤ ∧
    ∃ I : HopfIdeal k H.obj, IsParabolicOverAlgClosed k H I ∧
      P.comap inl = quotientPointsSubgroup H.obj I (CommAlgCat.of k k) := by
  refine ⟨fun h ↦ ⟨h.map_rightHom, h.exists_comap_inl_eq⟩, fun ⟨hP, I, hI, hPI⟩ ↦
    ⟨hP, ⟨I, hI, hPI⟩, normalizer_map_inl_comap_inl_eq_self hP ?_⟩⟩
  obtain ⟨C, hC, hIC⟩ := hI.exists_le_isBorelOverAlgClosed
  rw [hPI, hB.normalizer_quotientPointsSubgroup_of_le hN hC hIC]

/-- Suppose that some Borel subgroup of `G` is its own normalizer on rational points. If `Q` is a
stable parabolic subgroup of `G`, then `Q(k) ⋊ W` is a parabolic subgroup of the L-group. -/
theorem isParabolic_semidirectSubgroup (hQ : IsParabolicOverAlgClosed k H Q) (hQσ : Q.IsStable σ) :
    IsParabolic H (hQσ.semidirectSubgroup k) :=
  (isParabolic_iff_of_isBorelOverAlgClosed hB hN).mpr
    ⟨hQσ.map_rightHom_semidirectSubgroup k, Q, hQ, hQσ.comap_inl_semidirectSubgroup k⟩

/-- Suppose that some Borel subgroup of `G` is its own normalizer on rational points. If `Q` is a
stable closed subgroup of `G` containing a Borel subgroup `C`, for example a stable parabolic
subgroup, then `Q(k) ⋊ W` consists of the elements of the L-group whose action on `G` preserves
`Q`. -/
theorem mem_semidirectSubgroup_iff_conjAut_smul_eq_of_isBorelOverAlgClosed {C : HopfIdeal k H.obj}
    (hC : IsBorelOverAlgClosed k H C) (hQC : Q ≤ C) (hQσ : Q.IsStable σ) (x : LGroup σ k) :
    x ∈ hQσ.semidirectSubgroup k ↔ conjAut σ x • Q = Q :=
  mem_semidirectSubgroup_iff_conjAut_smul_eq
    (fun g ↦ (hB.conjugate_eq_self_iff_of_le hN hC hQC g).mp) hQσ x

/-- **When a parabolic subgroup of `G` extends to the L-group.** Suppose that some Borel subgroup of
`G` is its own normalizer on rational points, and let `Q` be a parabolic subgroup of `G`. The
normalizer of `Q(k)` in the L-group is parabolic exactly when `w Q` is conjugate to `Q` under `G(k)`
for every `w` in `W`. -/
theorem isParabolic_normalizer_iff_of_isBorelOverAlgClosed (hQ : IsParabolicOverAlgClosed k H Q) :
    IsParabolic H (normalizer (((quotientPointsSubgroup H.obj Q (CommAlgCat.of k k)).map inl :
        Subgroup (LGroup σ k)) : Set (LGroup σ k))) ↔
      ∀ w, ∃ g : WithConv (H →ₐ[k] k), (σ w • Q).conjugate g = Q :=
  let ⟨_, hC, hQC⟩ := hQ.exists_le_isBorelOverAlgClosed
  isParabolic_normalizer_iff hQ fun g ↦ (hB.conjugate_eq_self_iff_of_le hN hC hQC g).mp

/-- **Conjugate standard parabolic subgroups of the L-group are equal.** Let `Q` and `R` be stable
parabolic subgroups of `G` containing the self-normalizing Borel subgroup `B`. An element `g` of
`G(k)` conjugates `Q(k) ⋊ W` to `R(k) ⋊ W` exactly when `Q = R` and `g ∈ Q(k)`. -/
theorem conj_inl_smul_semidirectSubgroup_eq_iff (hQ : IsParabolicOverAlgClosed k H Q)
    (hR : IsParabolicOverAlgClosed k H R) (hQB : Q ≤ B) (hRB : R ≤ B) (hQσ : Q.IsStable σ)
    (hRσ : R.IsStable σ) (g : WithConv (H →ₐ[k] k)) :
    MulAut.conj (inl g : LGroup σ k) • hQσ.semidirectSubgroup k = hRσ.semidirectSubgroup k ↔
      Q = R ∧ g ∈ quotientPointsSubgroup H.obj Q (CommAlgCat.of k k) := by
  have := hQ.isAlgClosed
  have := hQ.isReduced
  have := hR.isReduced
  constructor
  · intro h
    rw [← hB.conjugate_eq_iff hN hQB hRB, conjugate_eq_iff_conj_smul_quotientPointsSubgroup_eq,
      ← hQσ.comap_inl_semidirectSubgroup, ← comap_inl_conj_inl_smul, h,
      hRσ.comap_inl_semidirectSubgroup]
  · rintro ⟨rfl, hg⟩
    exact conj_smul_eq_self_of_mem (by simpa using hg)

variable (hBσ : B.IsStable σ)
include hBσ

/-- **Which standard parabolic subgroups of `G` extend to the L-group.** Let the self-normalizing
Borel subgroup `B` be stable, and let `Q` be a parabolic subgroup of `G` containing it. The
normalizer of `Q(k)` in the L-group is parabolic exactly when `Q` is stable. -/
theorem isParabolic_normalizer_iff_isStable (hQ : IsParabolicOverAlgClosed k H Q) (hQB : Q ≤ B) :
    IsParabolic H (normalizer (((quotientPointsSubgroup H.obj Q (CommAlgCat.of k k)).map inl :
        Subgroup (LGroup σ k)) : Set (LGroup σ k))) ↔ Q.IsStable σ := by
  rw [isParabolic_normalizer_iff_of_isBorelOverAlgClosed hB hN hQ, isStable_iff_forall_smul_eq]
  exact forall_congr' fun w ↦
    hB.exists_conjugate_aut_smul_eq_iff hN (isStable_iff_forall_smul_eq.mp hBσ w) hQB

/-- Let the self-normalizing Borel subgroup `B` be stable, and let `Q` be a closed subgroup of `G`
containing it. A subgroup `P` of the L-group that surjects onto `W` and meets `G(k)` in `Q(k)`
consists of the elements `(g, w)` with `g ∈ Q(k)`. -/
theorem mem_iff_of_comap_inl_eq (hP : P.map rightHom = ⊤) (hQB : Q ≤ B)
    (hPQ : P.comap inl = quotientPointsSubgroup H.obj Q (CommAlgCat.of k k)) (x : LGroup σ k) :
    x ∈ P ↔ x.left ∈ quotientPointsSubgroup H.obj Q (CommAlgCat.of k k) := by
  have : IsAlgClosed k := hB.isParabolicOverAlgClosed.isAlgClosed
  have : IsReduced (H.obj.quotient B) := hB.isParabolicOverAlgClosed.isReduced
  rw [mem_iff_left_mem_comap_inl hP (fun x hx ↦ ?_), hPQ]
  -- With `x = (h, w)`, show that `h⁻¹ Q h` contains `B`; this is checked on a point `b` of `B`.
  rw [hPQ, ← inv_mem_iff]
  refine hB.mem_quotientPointsSubgroup_of_conjugate_le hN hQB
    (le_of_quotientPointsSubgroup_le (K := k) fun b hb ↦ ?_)
  -- The point `w⁻¹ b` lies in `B`, hence in `P`, and `x` conjugates it to `h b h⁻¹`.
  have hb' : inl ((pointsAction σ k x.right).symm b) ∈ P := by
    rw [← Subgroup.mem_comap, hPQ, ← MulAut.inv_def, ← map_inv]
    exact quotientPointsSubgroup_le_of_le H.obj hQB _ (hBσ.pointsAction_mem k _ b hb)
  have hconj := mul_mem (mul_mem hx hb') (inv_mem hx)
  rw [mul_inl_mul_inv, ← Subgroup.mem_comap, hPQ, MulEquiv.apply_symm_apply] at hconj
  rwa [quotientPointsSubgroup_conjugate, Algebra.ofId_self, AlgHom.mapValue_id, MonoidHom.id_apply,
    mem_conj_smul, inv_inv]

/-- Let the self-normalizing Borel subgroup `B` be stable, and let `P` be a subgroup of the L-group
that surjects onto `W` and meets `G(k)` in the points of a parabolic subgroup `Q` containing `B`.
Then `Q` is stable and `P = Q(k) ⋊ W`. -/
theorem exists_eq_semidirectSubgroup (hP : P.map rightHom = ⊤)
    (hQ : IsParabolicOverAlgClosed k H Q) (hQB : Q ≤ B)
    (hPQ : P.comap inl = quotientPointsSubgroup H.obj Q (CommAlgCat.of k k)) :
    ∃ hQσ : Q.IsStable σ, P = hQσ.semidirectSubgroup k := by
  have := hQ.isAlgClosed
  have := hQ.isReduced
  have hmem := mem_iff_of_comap_inl_eq hB hN hBσ hP hQB hPQ
  exact ⟨(isStable_iff_forall_pointsAction_mem k).mpr fun w _ ↦ map_mem_of_forall_mem_iff hmem w,
    ext fun x ↦ by rw [hmem, IsStable.mem_semidirectSubgroup]⟩

/-- **Standard representatives of parabolic subgroups of the L-group.** Let `B` be a stable Borel
subgroup of `G` that is its own normalizer on rational points. Every parabolic subgroup of the
L-group is conjugate under `G(k)` to `Q(k) ⋊ W` for exactly one stable parabolic subgroup `Q` of `G`
containing `B`. In Hopf ideal order, containing `B` is `Q ≤ B`. -/
theorem IsParabolic.existsUnique_conj_inl_smul_eq (hP : IsParabolic H P) :
    ∃! Q : HopfIdeal k H.obj, IsParabolicOverAlgClosed k H Q ∧ Q ≤ B ∧
      ∃ (hQσ : Q.IsStable σ) (g : WithConv (H →ₐ[k] k)),
        MulAut.conj (inl g : LGroup σ k) • P = hQσ.semidirectSubgroup k := by
  obtain ⟨I, hI, hPI⟩ := hP.exists_comap_inl_eq
  obtain ⟨g, hg⟩ := hI.exists_conjugate_le hB
  obtain ⟨hQσ, hPg⟩ := exists_eq_semidirectSubgroup hB hN hBσ
    (hP.conj_smul (inl g)).map_rightHom (hI.conjugate g) hg
    (by simp [hPI])
  refine ⟨I.conjugate g, ⟨hI.conjugate g, hg, hQσ, g, hPg⟩, ?_⟩
  rintro R ⟨hR, hRB, hRσ, r, hr⟩
  refine ((conj_inl_smul_semidirectSubgroup_eq_iff hB hN hR (hI.conjugate g) hRB hg hRσ hQσ
    (g * r⁻¹)).mp ?_).1
  rw [← hr, ← hPg, smul_smul, ← map_mul, ← map_mul, inv_mul_cancel_right]

/-- Let `B` be a stable Borel subgroup of `G` that is its own normalizer on rational points. The
parabolic subgroups of the L-group are the conjugates under `G(k)` of the subgroups `Q(k) ⋊ W` for
the stable parabolic subgroups `Q` of `G` containing `B`. -/
theorem isParabolic_iff_exists_conj_inl_smul_eq : IsParabolic H P ↔
    ∃ Q : HopfIdeal k H.obj, IsParabolicOverAlgClosed k H Q ∧ Q ≤ B ∧
      ∃ (hQσ : Q.IsStable σ) (g : WithConv (H →ₐ[k] k)),
        MulAut.conj (inl g : LGroup σ k) • P = hQσ.semidirectSubgroup k := by
  refine ⟨fun hP ↦ (hP.existsUnique_conj_inl_smul_eq hB hN hBσ).exists, ?_⟩
  rintro ⟨Q, hQ, -, hQσ, g, hg⟩
  rw [← isParabolic_conj_smul_iff (inl g), hg]
  exact isParabolic_semidirectSubgroup hB hN hQ hQσ

end SelfNormalizing

end TauCeti.Langlands.LGroup
