/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.KrullDimension.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Stable
public import TauCeti.RepresentationTheory.Homological.GroupHomology.Functoriality
public import TauCeti.RingTheory.StableRange
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.FrameComplex.ColumnRowFixing
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Stability
import TauCeti.LinearAlgebra.Matrix.OneSubVecMulVec
import TauCeti.RepresentationTheory.Homological.GroupHomology.DimensionShift
import TauCeti.RepresentationTheory.Homological.GroupHomology.Permutation
import TauCeti.RingTheory.StableRange.Commutative
import TauCeti.RingTheory.StableRange.Semilocal

/-!
# Homology stability for general linear groups

Let `R` be a ring, not necessarily commutative, of Bass stable range at most `r`
(`TauCeti.HasStableRangeLE R r`; this is van der Kallen's condition `SR_(s+2)` for `s = r - 1`), and
let `k` be a commutative ring with trivial action. This file proves van der Kallen's theorem that
the stabilization `GL_n(R) → GL_m(R)`, `g ↦ diag(g, 1)`, for `n ≤ m`, induces a map

`H_b(GL_n(R); k) → H_b(GL_m(R); k)`

which is onto for `2b + max 1 (r - 1) ≤ n + 1` and bijective for `2b + max 1 (r - 1) ≤ n`. A
commutative noetherian ring of Krull dimension at most `d` has stable range at most `d + 1`, which
gives the bounds `2b + max 1 d ≤ n + 1` and `2b + max 1 d ≤ n`; a semilocal ring has stable range at
most `1`, which gives `2b ≤ n` and `2b + 1 ≤ n`.

## Strategy

The proof compares the groups `G^(P,Q)` (`TauCeti.columnRowFixingSubgroup`) of the matrices fixing
the columns `e_j`, `j ∈ P`, and the rows `e_i*`, `i ∈ Q`. The square group `G^(T,T)` is a general
linear group on the coordinates outside `T`. By induction on the degree `b`, simultaneously for all
rings of stable range at most `r`, one shows in the stable range:

* `G^(P∪Q,P∪Q) → G^(P,Q)` is an isomorphism on `H_b`. Injectivity holds always, by a retraction.
* `G^(T∪{c},T∪{c}) → G^(T,T)` is onto, respectively injective, on `H_b`.

Degree `0` is trivial, and degree `1` follows from the stability theorems of Bass and Vaserstein for
the abelianization of `GL_n(R)`. For `b ≥ 2` the group `G^(P,Q)` acts on a complex of unimodular
frames (`TauCeti.columnRowFixingFrameSystem`) which is exact in the stable range, and transitively
on the frames of each length, with stabilisers in the same family of groups. All the faces of a
standard frame induce the same map on homology, so the complexes obtained by applying `H_j`,
`j < b`, have differentials which are alternately zero and stabilization maps; these complexes are
exact by induction. Dimension shifting (`TauCeti.groupHomology.epi_map_d_one_zero`) then shows
that the stabiliser `G^(P∪{a},Q)` of a frame with one column has the same `H_b` as `G^(P,Q)`. Rows
are treated as columns are, by transposition, which exchanges `R` with the opposite ring.

## Main results

* `TauCeti.HasStableRangeLE.epi_groupHomology_map_extendGL`,
  `TauCeti.HasStableRangeLE.mono_groupHomology_map_extendGL`: stability for the extension by the
  identity along an embedding `n ↪ m`.
* `TauCeti.HasStableRangeLE.groupHomology_stabilizeGL`: stability for `g ↦ diag(g, 1)`.
* `TauCeti.groupHomology_stabilizeGL_of_ringKrullDim_le`: commutative noetherian rings of finite
  Krull dimension.
* `TauCeti.groupHomology_stabilizeGL_of_isSemisimpleRing`: semilocal rings.

## References

* W. van der Kallen, *Homology stability for linear groups*, Invent. Math. 60 (1980), 269–295,
  §3 (the groups `G_n^(P,Q)`) and §4, Theorem 4.11.
-/

public section

noncomputable section

open CategoryTheory Limits Rep Matrix MulAction

universe u

namespace TauCeti

open TauCeti.groupHomology _root_.groupHomology

/-! ### Maps on homology with trivial coefficients -/

section Triv

variable {G₁ G₂ H₁ H₂ : Type u} [Group G₁] [Group G₂] [Group H₁] [Group H₂]
variable (k : Type u) [CommRing k]

/-- The map on homology with trivial coefficients `k` induced by a homomorphism of groups. -/
private abbrev mapTriv (f : G₁ →* H₁) (b : ℕ) :
    groupHomology (Rep.trivial k G₁ k) b ⟶ groupHomology (Rep.trivial k H₁ k) b :=
  map f (isIntertwiningMap_trivial k f).toRes b

variable {k}

/-- `mapTriv` takes isomorphisms of groups to isomorphisms. -/
private theorem isIso_mapTriv (e : G₁ ≃* H₁) (b : ℕ) : IsIso (mapTriv k e.toMonoidHom b) := by
  have h : mapTriv k e.toMonoidHom b = (mapIso (A := Rep.trivial k G₁ k) (B := Rep.trivial k H₁ k) e
      (LinearEquiv.refl k k) (fun _ ↦ by ext; simp) b).hom := map_congr rfl (by ext; simp) b
  rw [h]
  infer_instance

/-- Homomorphisms which correspond to each other under isomorphisms of their sources and of their
targets are onto, or injective, on homology at the same time. -/
private theorem mapTriv_iff_of_mulEquiv {f : G₁ →* H₁} {f' : G₂ →* H₂}
    (e₁ : G₁ ≃* G₂) (e₂ : H₁ ≃* H₂) (h : ∀ x, e₂ (f x) = f' (e₁ x)) (b : ℕ) :
    (Epi (mapTriv k f b) ↔ Epi (mapTriv k f' b)) ∧
      (Mono (mapTriv k f b) ↔ Mono (mapTriv k f' b)) := by
  have h₁ : IsIso (mapTriv k e₁.toMonoidHom b) := isIso_mapTriv e₁ b
  have h₂ : IsIso (mapTriv k e₂.toMonoidHom b) := isIso_mapTriv e₂ b
  have hc : mapTriv k f b ≫ mapTriv k e₂.toMonoidHom b =
      mapTriv k e₁.toMonoidHom b ≫ mapTriv k f' b := by
    rw [map_trivial_comp_map, map_trivial_comp_map]
    exact map_congr (MonoidHom.ext h : e₂.toMonoidHom.comp f = f'.comp e₁.toMonoidHom)
      (by ext; simp) b
  constructor
  · rw [← epi_comp_iff_of_isIso (mapTriv k f b) (mapTriv k e₂.toMonoidHom b), hc,
      epi_comp_iff_of_epi]
  · rw [← mono_comp_iff_of_mono (mapTriv k f b) (mapTriv k e₂.toMonoidHom b), hc,
      mono_comp_iff_of_isIso]

/-- The coefficient map of `mapTriv` is the identity of `k`. -/
private theorem bijective_toRes (f : G₁ →* H₁) :
    Function.Bijective (isIntertwiningMap_trivial (R := k) k f).toRes.hom := by
  have h : ⇑(isIntertwiningMap_trivial (R := k) k f).toRes.hom = id := funext fun x ↦
    Representation.IsIntertwiningMap.toRes_hom_apply _ x
  exact h ▸ Function.bijective_id

/-- With trivial coefficients every homomorphism is an isomorphism on `H₀`. -/
private theorem isIso_mapTriv_zero (f : G₁ →* H₁) : IsIso (mapTriv k f 0) :=
  isIso_map_zero_of_bijective f _ (bijective_toRes f)

end Triv

/-! ### Frame indices -/

section FrameIndex

variable {ι : Type} {P Q : Set ι} {p : ℕ} {c : ℕ → ι}

/-- The first `p` values of `c` are distinct coordinates outside `P`, and all but `c 0` lie outside
`Q`: the condition for `TauCeti.basedFrame R c p` to be a frame on which `G^(P,Q)` acts. -/
private structure IsFrameIndex (P Q : Set ι) (c : ℕ → ι) (p : ℕ) : Prop where
  injOn : Set.InjOn c (Set.Iio p)
  notMem_left : ∀ j < p, c j ∉ P
  notMem_right : ∀ j < p, j ≠ 0 → c j ∉ Q

/-- An initial segment of a frame index is a frame index. -/
private theorem IsFrameIndex.mono {p q : ℕ} (hc : IsFrameIndex P Q c q) (h : p ≤ q) :
    IsFrameIndex P Q c p :=
  ⟨hc.injOn.mono (Set.Iio_subset_Iio h), fun j hj ↦ hc.notMem_left j (hj.trans_le h),
    fun j hj ↦ hc.notMem_right j (hj.trans_le h)⟩

/-- One more coordinate is fixed by `frameGroup R P Q c (p + 1)` than by `frameGroup R P Q c p`. -/
private theorem image_Iio_succ (P Q : Set ι) (c : ℕ → ι) (p : ℕ) :
    P ∪ c '' Set.Iio (p + 1) ∪ Q = insert (c p) (P ∪ c '' Set.Iio p ∪ Q) := by
  rw [← Order.succ_eq_add_one, Order.Iio_succ_eq_insert, Set.image_insert_eq, Set.union_insert,
    Set.insert_union]

/-- The coordinate `c p`, `p ≠ 0`, is not fixed by `frameGroup R P Q c p`. -/
private theorem IsFrameIndex.notMem (hc : IsFrameIndex P Q c (p + 1)) (hp : p ≠ 0) :
    c p ∉ P ∪ c '' Set.Iio p ∪ Q := by
  rintro ((h | ⟨j, hj, h⟩) | h)
  · exact hc.notMem_left p p.lt_succ_self h
  · exact (Set.mem_Iio.1 hj).ne (hc.injOn (Nat.lt_succ_of_lt hj) p.lt_succ_self h)
  · exact hc.notMem_right p p.lt_succ_self hp h

variable [Finite ι]

/-- Adding a coordinate to `T` leaves one coordinate less outside. -/
private theorem ncard_compl_insert {T : Set ι} {a : ι} (ha : a ∉ T) :
    (insert a T)ᶜ.ncard + 1 = Tᶜ.ncard := by
  have h₁ := Set.ncard_add_ncard_compl T
  have h₂ := Set.ncard_add_ncard_compl (insert a T)
  rw [Set.ncard_insert_of_notMem ha] at h₂
  omega

/-- There are frame indices of every length allowed by the number of free coordinates. -/
private theorem exists_isFrameIndex {q : ℕ} {a : ι} (ha : a ∉ P)
    (hq : q ≤ (insert a (P ∪ Q))ᶜ.ncard + 1) :
    ∃ c, c 0 = a ∧ IsFrameIndex P Q c q := by
  have := Fintype.ofFinite ↥(insert a (P ∪ Q))ᶜ
  classical
  obtain ⟨f⟩ : Nonempty (Fin (q - 1) ↪ ↥(insert a (P ∪ Q))ᶜ) :=
    Function.Embedding.nonempty_of_card_le (by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Nat.card_fin]
      omega)
  let c : ℕ → ι := fun j ↦ if h : j - 1 < q - 1 ∧ j ≠ 0 then f ⟨j - 1, h.1⟩ else a
  have hc (j : ℕ) (hj : j < q) (hj0 : j ≠ 0) : c j = f ⟨j - 1, by omega⟩ :=
    dite_eq_left (c := j - 1 < q - 1 ∧ j ≠ 0) ⟨by omega, hj0⟩
  have hc0 : c 0 = a := by simp [c]
  have hmem (j : ℕ) (hj : j < q) (hj0 : j ≠ 0) : c j ∉ insert a (P ∪ Q) := by
    rw [hc j hj hj0]
    exact (f _).property
  refine ⟨c, hc0, fun i hi j hj hij ↦ ?_, fun j hj h ↦ ?_, fun j hj hj0 h ↦
    hmem j hj hj0 (.inr (.inr h))⟩
  · simp only [Set.mem_Iio] at hi hj
    rcases eq_or_ne i 0 with rfl | hi0 <;> rcases eq_or_ne j 0 with rfl | hj0
    · rfl
    · exact absurd (.inl (hij.symm.trans hc0)) (hmem j hj hj0)
    · exact absurd (.inl (hij.trans hc0)) (hmem i hi hi0)
    · rw [hc i hi hi0, hc j hj hj0] at hij
      have := congrArg Fin.val (f.injective (Subtype.ext hij))
      simp only at this
      omega
  · rcases eq_or_ne j 0 with rfl | hj0
    · exact ha (hc0 ▸ h)
    · exact hmem j hj hj0 (.inr (.inl h))

/-- The number of coordinates outside `P ∪ Q ∪ {c 0, …, c (p-1)}`. -/
private theorem IsFrameIndex.ncard_compl (hc : IsFrameIndex P Q c p) (hp : 1 ≤ p) :
    (P ∪ c '' Set.Iio p ∪ Q)ᶜ.ncard + p = (insert (c 0) (P ∪ Q))ᶜ.ncard + 1 := by
  induction p, hp using Nat.le_induction with
  | base =>
    change (P ∪ c '' Set.Iio (0 + 1) ∪ Q)ᶜ.ncard + 1 = _
    rw [image_Iio_succ]
    simp
  | succ p hp ih =>
    rw [image_Iio_succ, ← ih (hc.mono p.le_succ), ← ncard_compl_insert (hc.notMem (by omega))]
    omega

end FrameIndex

/-! ### The groups of a standard frame -/

variable (k : Type u) [CommRing k] (R : Type u) [Ring R]

variable {R} in
/-- The square groups `G^(T,T)` decrease in `T`. -/
private theorem squareGroup_le {ι : Type} [Fintype ι] [DecidableEq ι] {T T' : Set ι}
    (h : T ⊆ T') : columnRowFixingSubgroup R T' T' ≤ columnRowFixingSubgroup R T T :=
  columnRowFixingSubgroup_le h h

/-- **The statements of the induction** in degree `b` over the ring `R`, where `N` is the number of
coordinates outside `P ∪ Q`, respectively outside `T`:
* `G^(P∪Q,P∪Q) → G^(P,Q)` is onto on `H_b` when `2b + e ≤ N + 1`;
* for `T' = T ∪ {c}` with `c ∉ T`, the stabilization `G^(T',T') → G^(T,T)` is onto on `H_b` when
  `2b + e ≤ N`, and injective when `2b + e + 1 ≤ N`.

The set `T'` is a variable, rather than `insert c T`, so that no group has to be transported along
an equality of sets of coordinates. -/
private structure IsStableAt (e b : ℕ) : Prop where
  epi_square {ι : Type} [Fintype ι] [DecidableEq ι] (P Q : Set ι) :
    2 * b + e ≤ (P ∪ Q)ᶜ.ncard + 1 →
      Epi (mapTriv k (Subgroup.inclusion
        (columnRowFixingSubgroup_square_le (R := R) (P := P) (Q := Q))) b)
  epi_insert {ι : Type} [Fintype ι] [DecidableEq ι] {T T' : Set ι} {c : ι} (hc : c ∉ T)
    (hT : T' = insert c T) : 2 * b + e ≤ Tᶜ.ncard →
      Epi (mapTriv k (Subgroup.inclusion (squareGroup_le (R := R) (hT ▸ Set.subset_insert c T))) b)
  mono_insert {ι : Type} [Fintype ι] [DecidableEq ι] {T T' : Set ι} {c : ι} (hc : c ∉ T)
    (hT : T' = insert c T) : 2 * b + e + 1 ≤ Tᶜ.ncard →
      Mono (mapTriv k (Subgroup.inclusion (squareGroup_le (R := R) (hT ▸ Set.subset_insert c T))) b)

variable {R} {ι : Type} [Fintype ι] [DecidableEq ι] {P Q : Set ι} {p q b e r : ℕ} {c : ℕ → ι}

/-- The inclusion `G^(P∪Q,P∪Q) → G^(P,Q)` is injective on homology in every degree and without any
hypothesis on the ring, since `TauCeti.columnRowFixingBlock` retracts it up to an isomorphism. -/
private theorem mono_square (P Q : Set ι) (b : ℕ) :
    Mono (mapTriv k (Subgroup.inclusion
        (columnRowFixingSubgroup_square_le (R := R) (P := P) (Q := Q))) b) := by
  classical
  have h : IsIso (mapTriv k (columnRowFixingSubgroupEquiv R (P ∪ Q)).toMonoidHom b) :=
    isIso_mapTriv _ b
  have hf : mapTriv k (Subgroup.inclusion
      (columnRowFixingSubgroup_square_le (R := R) (P := P) (Q := Q))) b ≫
        mapTriv k (columnRowFixingBlock P Q) b =
      mapTriv k (columnRowFixingSubgroupEquiv R (P ∪ Q)).toMonoidHom b :=
    (map_trivial_comp_map k _ _ b).trans
      (map_congr (columnRowFixingBlock_comp_inclusion P Q) (by ext; simp) b)
  rw [← hf] at h
  exact mono_of_mono _ (mapTriv k (columnRowFixingBlock P Q) b)

/-- The square group fixing `P`, `Q` and the first `p` coordinates `c 0, …, c (p-1)`: the matrices
supported on the coordinates which the frame `TauCeti.basedFrame R c p` leaves free. -/
private abbrev frameGroup (R : Type u) [Ring R] (P Q : Set ι) (c : ℕ → ι) (p : ℕ) :
    Subgroup (GL ι R) :=
  columnRowFixingSubgroup R (P ∪ c '' Set.Iio p ∪ Q) (P ∪ c '' Set.Iio p ∪ Q)

/-- `frameGroup R P Q c p` is contained in `G^(P,Q)`. -/
private theorem frameGroup_le (P Q : Set ι) (c : ℕ → ι) (p : ℕ) :
    frameGroup R P Q c p ≤ columnRowFixingSubgroup R P Q :=
  columnRowFixingSubgroup_square_le.trans
    (columnRowFixingSubgroup_le Set.subset_union_left subset_rfl)

/-- The groups `frameGroup R P Q c p` decrease in `p`. -/
private theorem frameGroup_succ_le (P Q : Set ι) (c : ℕ → ι) (p : ℕ) :
    frameGroup R P Q c (p + 1) ≤ frameGroup R P Q c p := by
  have : Set.Iio p ⊆ Set.Iio (p + 1) := Set.Iio_subset_Iio (Nat.le_succ p)
  unfold frameGroup
  gcongr

/-- The standard frame of a frame index, as a point of the frame complex. -/
private def frame (R : Type u) [Ring R] (hc : IsFrameIndex P Q c p) :
    (columnRowFixingFrameSystem R P Q (c 0)).carrier p :=
  ⟨basedFrame R c p, basedFrame_mem_carrier hc.injOn hc.notMem_left hc.notMem_right⟩

/-- The matrix underlying the standard frame. -/
private theorem coe_frame (hc : IsFrameIndex P Q c p) :
    (frame R hc : Matrix ι (Fin p) R) = basedFrame R c p :=
  rfl

/-- The stabiliser of the standard frame is a group of the same family. -/
private def stabilizerFrameEquiv (hc : IsFrameIndex P Q c p) :
    stabilizer (columnRowFixingSubgroup R P Q) (frame R hc) ≃*
      columnRowFixingSubgroup R (P ∪ c '' Set.Iio p) Q where
  toFun g := ⟨g, (mem_stabilizer_columnRowFixingFrameSystem_iff (coe_frame hc)).1 g.property⟩
  invFun g := ⟨⟨g, columnRowFixingSubgroup_le Set.subset_union_left subset_rfl g.property⟩,
    (mem_stabilizer_columnRowFixingFrameSystem_iff (coe_frame hc)).2 g.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- A subgroup fixing the coordinates `c 0, …, c (p-1)` fixes the standard frame. -/
private theorem range_inclusion_le (hc : IsFrameIndex P Q c p) {S : Subgroup (GL ι R)}
    (hS : S ≤ columnRowFixingSubgroup R P Q)
    (hS' : S ≤ columnRowFixingSubgroup R (P ∪ c '' Set.Iio p) Q) :
    (Subgroup.inclusion hS).range ≤
      stabilizer (columnRowFixingSubgroup R P Q) (frame R hc) := by
  rintro _ ⟨g, rfl⟩
  exact (mem_stabilizer_columnRowFixingFrameSystem_iff (coe_frame hc)).2 (hS' g.property)

/-- The map from the homology of `frameGroup R P Q c p` to that of `G^(P,Q)` with coefficients in
the frames with `p` columns, given by the standard frame. -/
private def frameMap (hc : IsFrameIndex P Q c p) (b : ℕ) :
    groupHomology (Rep.trivial k (frameGroup R P Q c p) k) b ⟶
      groupHomology (Rep.ofMulAction k (columnRowFixingSubgroup R P Q)
        ((columnRowFixingFrameSystem R P Q (c 0)).carrier p)) b :=
  fixedPointMap k (Subgroup.inclusion (frameGroup_le P Q c p)) (frame R hc)
    (range_inclusion_le hc _ columnRowFixingSubgroup_square_le) b

variable {k}

/-- The map of the standard frame is onto if `G^(P,Q)` is transitive on the frames, and the square
subgroup of the stabiliser induces a surjection on homology. -/
private theorem epi_frameMap (hc : IsFrameIndex P Q c p)
    [IsPretransitive (columnRowFixingSubgroup R P Q)
      ((columnRowFixingFrameSystem R P Q (c 0)).carrier p)]
    (h : Epi (mapTriv k (Subgroup.inclusion (columnRowFixingSubgroup_square_le (R := R)
      (P := P ∪ c '' Set.Iio p) (Q := Q))) b)) :
    Epi (frameMap (R := R) k hc b) := by
  rw [frameMap, epi_fixedPointMap_iff]
  exact (mapTriv_iff_of_mulEquiv (MulEquiv.refl _) (stabilizerFrameEquiv hc)
    (f' := Subgroup.inclusion columnRowFixingSubgroup_square_le) (fun _ ↦ rfl) b).1.2 h

/-- The map of the standard frame is injective. -/
private theorem mono_frameMap (hc : IsFrameIndex P Q c p) :
    Mono (frameMap (R := R) k hc b) := by
  rw [frameMap, mono_fixedPointMap_iff]
  exact (mapTriv_iff_of_mulEquiv (MulEquiv.refl _) (stabilizerFrameEquiv hc)
    (f' := Subgroup.inclusion columnRowFixingSubgroup_square_le) (fun _ ↦ rfl) b).2.2
    (mono_square k _ _ b)

/-- **The differentials on the standard frames.** All the faces of the standard frame with `p + 1`
columns are translates of the one with `p` columns by elements commuting with the group fixing it,
so they induce the same map, and in their alternating sum all of them cancel for `p` odd, and all
but one for `p` even. -/
private theorem frameMap_comp_map_d (hc : IsFrameIndex P Q c (p + 1))
    (hc' : IsFrameIndex P Q c p) (b : ℕ) :
    frameMap (R := R) k hc b ≫
        (functor k _ b).map ((columnRowFixingFrameSystem R P Q (c 0)).d k p) =
      if Even p then mapTriv k (Subgroup.inclusion (frameGroup_succ_le P Q c p)) b ≫
        frameMap (R := R) k hc' b else 0 := by
  obtain ⟨B, hBA, hB⟩ := exists_mul_basedFrame_eq_one (R := R) hc.injOn
  have hBP (j) (i) (hi : i ∈ P) : B j i = 0 :=
    hB j i fun l hl ↦ ne_of_mem_of_not_mem hi (hc.notMem_left l hl)
  have hlast : (columnRowFixingFrameSystem R P Q (c 0)).face (Fin.last p) (frame R hc) =
      frame R hc' := Subtype.ext <| by
    rw [ColumnSystem.coe_face, Fin.succAbove_last]
    exact basedFrame_submatrix_castSucc c p
  -- each face of the frame is a translate of the last one, by an element commuting with the group
  have hface (i : Fin (p + 1)) : frameMap (R := R) k hc b ≫
        (functor k _ b).map ((columnRowFixingFrameSystem R P Q (c 0)).faceHom k i) =
      mapTriv k (Subgroup.inclusion (frameGroup_succ_le P Q c p)) b ≫
        frameMap (R := R) k hc' b := by
    obtain ⟨h, hh, hcomm⟩ := exists_face_eq_smul_face_last (frame R hc) hBA hBP i
    rw [hlast] at hh
    rw [frameMap, frameMap, map_comp_fixedPointMap]
    refine fixedPointMap_comp_map _ _ _ _ _ h (by simp [hh]) (fun g ↦ ?_) b
    have hg := mem_columnRowFixingSubgroup_iff.1 g.property
    have := hcomm (Subgroup.inclusion (frameGroup_le P Q c (p + 1)) g)
      (mul_basedFrame_eq_self_iff.2 fun j hj i ↦ hg.1 _ (.inl (.inr ⟨j, hj, rfl⟩)) i) ?_
    · rw [mul_assoc, ← this.eq, inv_mul_cancel_left]
      rfl
    · ext j i
      rw [Matrix.mul_apply, ← congrFun₂ (Matrix.mul_one B) j i, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      by_cases hl : ∃ m < p + 1, l = c m
      · obtain ⟨m, hm, rfl⟩ := hl
        exact congrArg _ (hg.2 _ (.inl (.inr ⟨m, hm, rfl⟩)) i)
      · rw [hB j l fun m hm h ↦ hl ⟨m, hm, h⟩, zero_mul, zero_mul]
  rw [ColumnSystem.d_eq_sum, Functor.map_sum, Preadditive.comp_sum]
  simp only [Functor.map_zsmul, Preadditive.comp_zsmul, hface, ← Finset.sum_smul]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ (-1 : ℤ) ^ i), neg_one_geom_sum]
  simp only [Nat.even_add_one, ite_not]
  split_ifs <;> simp

/-- **Exactness of the rows.** By `frameMap_comp_map_d` the differentials of the complex obtained
from the frame complex by applying `H_b(G^(P,Q), -)` are alternately `0` and stabilization maps in
degree `b`. In the range where those are isomorphisms, the complex is exact. -/
private theorem exact_row (hp : p ≠ 0) (hc : IsFrameIndex P Q c (p + 2))
    (h₁ : IsPretransitive (columnRowFixingSubgroup R P Q)
      ((columnRowFixingFrameSystem R P Q (c 0)).carrier (p + 1)))
    (h : IsStableAt k R e b)
    (hb : 2 * b + e ≤ (P ∪ c '' Set.Iio (p + 1) ∪ Q)ᶜ.ncard) :
    ((((columnRowFixingFrameSystem R P Q (c 0)).chainComplex k).sc' (p + 2) (p + 1) p).map
      (functor k _ b)).Exact := by
  have hc₁ : IsFrameIndex P Q c (p + 1) := hc.mono (by omega)
  have hc₀ : IsFrameIndex P Q c p := hc.mono (by omega)
  have hΦ : Epi (frameMap (R := R) k hc₁ b) := epi_frameMap _ (h.epi_square _ _ (by omega))
  rw [ColumnSystem.exact_map_sc'_chainComplex_iff, ShortComplex.moduleCat_exact_iff]
  intro x hx
  by_cases hpe : Even p
  · -- the outgoing differential is injective
    have hd := frameMap_comp_map_d (R := R) (k := k) hc₁ hc₀ b
    rw [ite_eq_left hpe] at hd
    have := mono_frameMap (R := R) (k := k) (b := b) hc₀
    have : Mono (mapTriv k (Subgroup.inclusion (frameGroup_succ_le (R := R) P Q c p)) b) :=
      h.mono_insert (hc₁.notMem hp) (image_Iio_succ P Q c p) (by
        rw [image_Iio_succ] at hb
        have := ncard_compl_insert (hc₁.notMem hp)
        omega)
    obtain ⟨y, rfl⟩ := (ModuleCat.epi_iff_surjective _).1 hΦ x
    have hy : y = 0 := (ModuleCat.mono_iff_injective _).1 (mono_comp (mapTriv k (Subgroup.inclusion
      (frameGroup_succ_le (R := R) P Q c p)) b) (frameMap (R := R) k hc₀ b)) (by
        rw [← hd, map_zero]
        exact hx)
    exact ⟨0, by simp [hy]⟩
  · -- the incoming differential is surjective
    have hd := frameMap_comp_map_d (R := R) (k := k) hc hc₁ b
    rw [ite_eq_left (by simpa [Nat.even_add_one] using hpe)] at hd
    have : Epi (mapTriv k (Subgroup.inclusion (frameGroup_succ_le (R := R) P Q c (p + 1))) b) :=
      h.epi_insert (hc.notMem (by omega)) (image_Iio_succ P Q c _) hb
    have := epi_of_epi_fac hd
    exact (ModuleCat.epi_iff_surjective _).1 this x

/-- There is a single frame without columns, so the map of that point is an isomorphism. -/
private theorem isIso_fixedPointMap_zero (a : ι)
    (x : (columnRowFixingFrameSystem R P Q a).carrier 0)
    (hx : (MonoidHom.id (columnRowFixingSubgroup R P Q)).range ≤ stabilizer _ x) (b : ℕ) :
    IsIso (fixedPointMap k (MonoidHom.id (columnRowFixingSubgroup R P Q)) x hx b) := by
  have : IsPretransitive (columnRowFixingSubgroup R P Q)
      ((columnRowFixingFrameSystem R P Q a).carrier 0) :=
    ⟨fun x y ↦ ⟨1, Subtype.ext (Subsingleton.elim _ _)⟩⟩
  let f := (MonoidHom.id (columnRowFixingSubgroup R P Q)).codRestrict (stabilizer _ x)
    fun h ↦ hx ⟨h, rfl⟩
  have hf : Function.Bijective f :=
    ⟨fun g h hgh ↦ congrArg Subtype.val hgh, fun g ↦ ⟨g, rfl⟩⟩
  have hi : IsIso (mapTriv k f b) := isIso_mapTriv (MulEquiv.ofBijective f hf) b
  have : Epi (fixedPointMap k _ x hx b) := (epi_fixedPointMap_iff _ _ hx b).2 hi.epi_of_iso
  have : Mono (fixedPointMap k _ x hx b) := (mono_fixedPointMap_iff _ _ hx b).2 hi.mono_of_iso
  exact isIso_of_mono_of_epi _

/-- **The augmentation.** For a transitive action on the frames with one column, the differential
`H_b(G^(P,Q), k[F_1]) → H_b(G^(P,Q), k[F_0])` is identified with the map induced by the inclusion
of the stabiliser `G^(P∪{c 0},Q)` of a frame. -/
private theorem map_d_one_zero_iff (hc : IsFrameIndex P Q c 1)
    [IsPretransitive (columnRowFixingSubgroup R P Q)
      ((columnRowFixingFrameSystem R P Q (c 0)).carrier 1)] (b : ℕ) :
    (Epi ((functor k _ b).map
        (((columnRowFixingFrameSystem R P Q (c 0)).chainComplex k).d 1 0)) ↔
      Epi (mapTriv k (Subgroup.inclusion (columnRowFixingSubgroup_le (R := R)
        (Set.subset_insert (c 0) P) (subset_rfl (a := Q)))) b)) ∧
    (Mono ((functor k _ b).map
        (((columnRowFixingFrameSystem R P Q (c 0)).chainComplex k).d 1 0)) ↔
      Mono (mapTriv k (Subgroup.inclusion (columnRowFixingSubgroup_le (R := R)
        (Set.subset_insert (c 0) P) (subset_rfl (a := Q)))) b)) := by
  let G := columnRowFixingSubgroup R P Q
  let F := columnRowFixingFrameSystem R P Q (c 0)
  let x₁ : F.carrier 1 := frame R hc
  let x₀ : F.carrier 0 := F.face 0 x₁
  have hx₀ : (MonoidHom.id G).range ≤ stabilizer G x₀ := fun g _ ↦
    Subtype.ext (Subsingleton.elim _ _)
  have h₀ : IsIso (fixedPointMap k (MonoidHom.id G) x₀ hx₀ b) :=
    isIso_fixedPointMap_zero (c 0) x₀ hx₀ b
  have h₁ : IsIso (fixedPointMap k (stabilizer G x₁).subtype x₁
      (Subgroup.range_subtype _).le b) := by
    rw [fixedPointMap_subtype]
    infer_instance
  have hsq : fixedPointMap k (stabilizer G x₁).subtype x₁ (Subgroup.range_subtype _).le b ≫
      (functor k G b).map (F.d k 0) =
        mapTriv k (stabilizer G x₁).subtype b ≫ fixedPointMap k (MonoidHom.id G) x₀ hx₀ b := by
    rw [map_comp_fixedPointMap]
    refine fixedPointMap_comp_map _ _ _ _ _ 1 ?_ (fun g ↦ by simp) b
    simp [ColumnSystem.d_hom_single, x₀]
  have hd := mapTriv_iff_of_mulEquiv (k := k) (f := (stabilizer G x₁).subtype)
    (f' := Subgroup.inclusion
      (columnRowFixingSubgroup_le (R := R) (Set.subset_insert (c 0) P) (subset_rfl (a := Q))))
    ((stabilizerFrameEquiv (R := R) hc).trans (MulEquiv.subgroupCongr (by simp)))
    (MulEquiv.refl _) (fun _ ↦ rfl) b
  rw [← hd.1, ← hd.2, ColumnSystem.chainComplex_d, Functor.map_comp, Functor.map_comp,
    epi_comp_iff_of_epi, epi_comp_iff_of_isIso, mono_comp_iff_of_isIso, mono_comp_iff_of_mono]
  constructor
  · rw [← epi_comp_iff_of_epi (fixedPointMap k (stabilizer G x₁).subtype x₁
      (Subgroup.range_subtype _).le b), hsq, epi_comp_iff_of_isIso]
  · rw [← mono_comp_iff_of_isIso (fixedPointMap k (stabilizer G x₁).subtype x₁
      (Subgroup.range_subtype _).le b), hsq, mono_comp_iff_of_mono]

/-- The augmentation from the frames with one column is onto on `H_q`, by dimension shifting along
the frame complex, whose rows in lower degree are exact. -/
private theorem epi_map_d_columnRowFixingFrameSystem (hc : IsFrameIndex P Q c (q + 2))
    (h : ∀ j < q, IsStableAt k R e j)
    (htrans : ∀ p ≤ q + 1, IsPretransitive (columnRowFixingSubgroup R P Q)
      ((columnRowFixingFrameSystem R P Q (c 0)).carrier p))
    (hex : ∀ j ≤ q, ((columnRowFixingFrameSystem R P Q (c 0)).chainComplex k).ExactAt j)
    (hM : 2 * q + e ≤ (insert (c 0) (P ∪ Q))ᶜ.ncard + 1) :
    Epi ((functor k _ q).map
        (((columnRowFixingFrameSystem R P Q (c 0)).chainComplex k).d 1 0)) := by
  refine epi_map_d_one_zero hex fun i j hij ↦ ?_
  have := (hc.mono (show i + 1 + 1 ≤ q + 2 by omega)).ncard_compl (by omega)
  exact exact_row (by omega) (hc.mono (by omega)) (htrans _ (by omega))
    (h j (by omega)) (by omega)

/-- The augmentation from the frames with one column is injective on `H_q`, by dimension shifting
along the frame complex: the rows in lower degree are exact, and the differential from the frames
with two columns to those with one vanishes. -/
private theorem mono_map_d_columnRowFixingFrameSystem (hc : IsFrameIndex P Q c (q + 3))
    (h : ∀ j < q, IsStableAt k R e j)
    (htrans : ∀ p ≤ q + 2, IsPretransitive (columnRowFixingSubgroup R P Q)
      ((columnRowFixingFrameSystem R P Q (c 0)).carrier p))
    (hex : ∀ j ≤ q + 1, ((columnRowFixingFrameSystem R P Q (c 0)).chainComplex k).ExactAt j)
    (hM : 2 * q + e ≤ (insert (c 0) (P ∪ Q))ᶜ.ncard)
    (hq' : Epi (frameMap (R := R) k (hc.mono (show 2 ≤ q + 3 by omega)) q)) :
    Mono ((functor k _ q).map
        (((columnRowFixingFrameSystem R P Q (c 0)).chainComplex k).d 1 0)) := by
  refine mono_map_d_one_zero hex (fun i j hij ↦ ?_) ?_
  · have := (hc.mono (show i + 2 + 1 ≤ q + 3 by omega)).ncard_compl (by omega)
    exact exact_row (by omega) (hc.mono (by omega)) (htrans _ (by omega))
      (h j (by omega)) (by omega)
  · have := frameMap_comp_map_d (R := R) (k := k) (hc.mono (show 2 ≤ q + 3 by omega))
      (hc.mono (show 1 ≤ q + 3 by omega)) q
    rw [ite_eq_right (by simp)] at this
    have h0 := (cancel_epi _).1 (this.trans comp_zero.symm)
    rw [ColumnSystem.chainComplex_d, Functor.map_comp, Functor.map_comp, h0, zero_comp, comp_zero]

/-! ### Fixing more columns and rows -/

/-- Functoriality of `mapTriv` for inclusions of subgroups. -/
private theorem mapTriv_inclusion_comp {G : Type u} [Group G] {S T U : Subgroup G}
    (h : S ≤ T) (h' : T ≤ U) (b : ℕ) :
    mapTriv k (Subgroup.inclusion h) b ≫ mapTriv k (Subgroup.inclusion h') b =
      mapTriv k (Subgroup.inclusion (h.trans h')) b :=
  map_trivial_comp_map k _ _ b

/-- Fixing one more column `a ∈ Q \ P`: the inclusion `G^(P∪{a},Q) → G^(P,Q)` is onto on `H_b` when
`2b + e` is at most one more than the number of coordinates outside `P ∪ Q`. -/
private def IsEpiStep (k : Type u) [CommRing k] (R : Type u) [Ring R] (e b : ℕ) : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (P Q : Set ι) (a : ι), a ∈ Q \ P →
    2 * b + e ≤ (P ∪ Q)ᶜ.ncard + 1 →
      Epi (mapTriv k (Subgroup.inclusion (columnRowFixingSubgroup_le (R := R)
        (Set.subset_insert a P) (subset_rfl (a := Q)))) b)

/-- Fixing all the columns in `Q \ P`, one at a time. -/
private theorem IsEpiStep.epi_union (h : IsEpiStep k R e b) (P Q : Set ι) {P' : Set ι}
    (hP : P' = P ∪ Q) (hb : 2 * b + e ≤ (P ∪ Q)ᶜ.ncard + 1) :
    Epi (mapTriv k (Subgroup.inclusion (columnRowFixingSubgroup_le (R := R)
      (Set.subset_union_left.trans_eq hP.symm) (subset_rfl (a := Q)))) b) := by
  induction hn : (Q \ P).ncard generalizing P with
  | zero =>
    have hQP : Q ⊆ P := Set.sdiff_eq_empty.1 ((Set.ncard_eq_zero (Set.toFinite _)).1 hn)
    obtain rfl : P' = P := by rw [hP, Set.union_eq_left.2 hQP]
    exact (isIso_mapTriv (MulEquiv.refl _) b).epi_of_iso
  | succ n ih =>
    obtain ⟨a, ha⟩ := Set.nonempty_of_ncard_ne_zero (by omega : (Q \ P).ncard ≠ 0)
    have hu : insert a P ∪ Q = P ∪ Q := by
      rw [Set.insert_union, Set.insert_eq_of_mem (Set.mem_union_right P ha.1)]
    have h₁ := h P Q a ha hb
    have h₂ := ih (insert a P) (hP.trans hu.symm) (by rwa [hu]) (by
      rw [show Q \ insert a P = (Q \ P) \ {a} by ext; simp; tauto,
        Set.ncard_sdiff_singleton_of_mem ha]
      omega)
    rw [← mapTriv_inclusion_comp (columnRowFixingSubgroup_le (R := R)
      (Set.subset_union_left.trans_eq (hP.trans hu.symm).symm) (subset_rfl (a := Q)))]
    exact epi_comp _ _

/-- Fixing first the columns in `Q \ P`, and then the rows in `P \ Q`. The second step is the first
one for the opposite ring, by transposition. -/
private theorem IsEpiStep.epi_square (h : IsEpiStep k R e b) (h' : IsEpiStep k Rᵐᵒᵖ e b)
    (P Q : Set ι) (hb : 2 * b + e ≤ (P ∪ Q)ᶜ.ncard + 1) :
    Epi (mapTriv k (Subgroup.inclusion
        (columnRowFixingSubgroup_square_le (R := R) (P := P) (Q := Q))) b) := by
  have h₁ := h.epi_union P Q rfl hb
  have hu : P ∪ Q = Q ∪ (P ∪ Q) := (Set.union_eq_right.2 Set.subset_union_right).symm
  have h₂ := h'.epi_union Q (P ∪ Q) hu (by rwa [← hu])
  have h₃ := (mapTriv_iff_of_mulEquiv (k := k)
    (columnRowFixingSubgroupMulOppositeEquiv R (P ∪ Q) (P ∪ Q))
    (columnRowFixingSubgroupMulOppositeEquiv R (P ∪ Q) Q) (f := Subgroup.inclusion
      (columnRowFixingSubgroup_le subset_rfl Set.subset_union_right))
    (fun _ ↦ Subtype.ext (by simp)) b).1.2 h₂
  rw [← mapTriv_inclusion_comp (columnRowFixingSubgroup_le (R := R) (subset_rfl (a := P ∪ Q))
    (Set.subset_union_right (s := P) (t := Q)))]
  exact epi_comp _ _

/-- Extension by the identity along `g : n ↪ m` is the inclusion of a square group in another, as
soon as `m` is embedded in `ι`. -/
private theorem mapTriv_squareGroup_iff {n m : Type} [Fintype n] [DecidableEq n] [Fintype m]
    [DecidableEq m] (f : m ↪ ι) (g : n ↪ m) {T T' : Set ι} (hf : Set.range f = Tᶜ)
    (hg : Set.range (g.trans f) = T'ᶜ) (h : T ⊆ T') (b : ℕ) :
    (Epi (mapTriv k (g.extendGL R) b) ↔
      Epi (mapTriv k (Subgroup.inclusion (squareGroup_le (R := R) h)) b)) ∧
    (Mono (mapTriv k (g.extendGL R) b) ↔
      Mono (mapTriv k (Subgroup.inclusion (squareGroup_le (R := R) h)) b)) :=
  mapTriv_iff_of_mulEquiv (extendGLEquivColumnRowFixingSubgroup _ hg)
    (extendGLEquivColumnRowFixingSubgroup _ hf) (fun u ↦ Subtype.ext (by simp)) b

/-! ### Degree one -/

/-- The matrix `1 + x e_j*`, for a column `x` vanishing on `Q` and `j ∉ P`, as an element of
`G^(P,Q)`. -/
private def addColumn {j : ι} (hj : j ∉ P) (x : ι → R) (hx : ∀ i ∈ Q, x i = 0) (hxj : x j = 0) :
    columnRowFixingSubgroup R P Q :=
  ⟨oneSubVecMulVecGL (-1) x (-Pi.single j 1) (by simp [hxj]), mem_columnRowFixingSubgroup_iff.2
    ⟨fun l hl i ↦ by simp [vecMulVec_apply, ne_of_mem_of_not_mem hl hj],
      fun i hi l ↦ by simp [vecMulVec_apply, hx i hi]⟩⟩

/-- The matrix underlying `addColumn`. -/
private theorem coe_addColumn {j : ι} (hj : j ∉ P) (x : ι → R) (hx : ∀ i ∈ Q, x i = 0)
    (hxj : x j = 0) : ((addColumn hj x hx hxj : GL ι R) : Matrix ι ι R) =
      1 + vecMulVec x (Pi.single j 1) := by
  simp [addColumn, sub_eq_add_neg]

/-- The matrices `1 + x e_j*` multiply by adding the columns `x`. -/
private theorem addColumn_mul_addColumn {j : ι} (hj : j ∉ P) {x y z : ι → R}
    (hx : ∀ i ∈ Q, x i = 0) (hy : ∀ i ∈ Q, y i = 0) (hz : ∀ i ∈ Q, z i = 0) (hxj : x j = 0)
    (hyj : y j = 0) (hzj : z j = 0) (h : x + y = z) :
    addColumn hj x hx hxj * addColumn hj y hy hyj = addColumn hj z hz hzj := by
  refine Subtype.ext (Units.ext ?_)
  simp only [Subgroup.coe_mul, Units.val_mul, coe_addColumn, ← h, add_vecMulVec]
  simp [mul_add, add_mul, vecMulVec_mul_vecMulVec, hyj, add_assoc, add_comm]

/-- If the column `x` also vanishes at a free coordinate `l`, then `1 + x e_a*` is the commutator of
`1 + x e_l*` and `1 + e_l e_a*`. -/
private theorem abelianization_of_addColumn_eq_one {a l : ι} (ha : a ∈ Q \ P)
    (hl : l ∈ Pᶜ ∩ Qᶜ) (x : ι → R) (hx : ∀ i ∈ Q, x i = 0) (hxl : x l = 0) :
    Group.Abelianization.of (addColumn ha.2 x hx (hx a ha.1)) = 1 := by
  have hla : a ≠ l := ne_of_mem_of_not_mem ha.1 hl.2
  have hlQ : ∀ i ∈ Q, (Pi.single l 1 : ι → R) i = 0 := fun i hi ↦
    Pi.single_eq_of_ne (ne_of_mem_of_not_mem hi hl.2) _
  have h : addColumn ha.2 x hx (hx a ha.1) *
      (addColumn ha.2 _ hlQ (hlQ a ha.1) * addColumn hl.1 x hx hxl) =
        addColumn hl.1 x hx hxl * addColumn ha.2 _ hlQ (hlQ a ha.1) := by
    refine Subtype.ext (Units.ext ?_)
    simp only [Subgroup.coe_mul, Units.val_mul, coe_addColumn]
    simp [mul_add, add_mul, vecMulVec_mul_vecMulVec, hla, hx a ha.1]
    abel
  have := congrArg Group.Abelianization.of h
  rwa [map_mul, map_mul, map_mul, mul_comm (Group.Abelianization.of (addColumn hl.1 x hx hxl)),
    mul_eq_right] at this

/-- With two free coordinates, fixing one more column `a ∈ Q \ P` induces a surjection on
abelianizations. For `g ∈ G^(P,Q)` and `x = e_a - g e_a`, the product `(1 + x e_a*) g` fixes `e_a`,
and `1 + x e_a*` is a product of two commutators, as `x` is the sum of two columns each vanishing at
a free coordinate. -/
private theorem abelianizationMap_insert_surjective {a : ι} (ha : a ∈ Q \ P)
    (h : 2 ≤ (P ∪ Q)ᶜ.ncard) :
    Function.Surjective (Group.Abelianization.map (Subgroup.inclusion
      (columnRowFixingSubgroup_le (R := R) (Set.subset_insert a P) (subset_rfl (a := Q))))) := by
  intro y
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective _ y
  obtain ⟨f, hf, f', hf', hff'⟩ := Set.one_lt_ncard_iff_nontrivial.1 h
  rw [Set.compl_union] at hf hf'
  have hg := mem_columnRowFixingSubgroup_iff.1 g.property
  let x : ι → R := fun i ↦ (1 : Matrix ι ι R) i a - ((g : GL ι R) : Matrix ι ι R) i a
  have hx (i) (hi : i ∈ Q) : x i = 0 := by simp [x, hg.2 i hi]
  have hfQ : ∀ i ∈ Q, (Pi.single f (x f) : ι → R) i = 0 := fun i hi ↦
    Pi.single_eq_of_ne (ne_of_mem_of_not_mem hi hf.2) _
  have hxQ : ∀ i ∈ Q, (x - Pi.single f (x f) : ι → R) i = 0 := fun i hi ↦ by
    simp [hx i hi, hfQ i hi]
  have ht : addColumn ha.2 _ hfQ (hfQ a ha.1) * addColumn ha.2 _ hxQ (hxQ a ha.1) =
      addColumn ha.2 x hx (hx a ha.1) :=
    addColumn_mul_addColumn _ _ _ _ _ _ _ (add_sub_cancel _ _)
  have h1 : Group.Abelianization.of (addColumn ha.2 x hx (hx a ha.1)) = 1 := by
    rw [← ht, map_mul, abelianization_of_addColumn_eq_one ha hf' _ hfQ
      (Pi.single_eq_of_ne hff'.symm _), abelianization_of_addColumn_eq_one ha hf _ hxQ (by simp),
      mul_one]
  -- the product `(1 + x e_a*) g` fixes `e_a`
  have hgt : ((addColumn ha.2 x hx (hx a ha.1) * g : columnRowFixingSubgroup R P Q) : GL ι R) ∈
      columnRowFixingSubgroup R (insert a P) Q := by
    have h2 := mem_columnRowFixingSubgroup_iff.1 (addColumn ha.2 x hx (hx a ha.1) * g).property
    refine mem_columnRowFixingSubgroup_iff.2 ⟨?_, h2.2⟩
    rintro l (rfl | hl) i
    · have hga : ((g : GL ι R) : Matrix ι ι R) l l = 1 := by simp [hg.2 l ha.1 l]
      rw [Subgroup.coe_mul, Units.val_mul, coe_addColumn]
      simp [add_mul, vecMulVec_mul, vecMulVec_apply, hga, x]
    · exact h2.1 l hl i
  refine ⟨Group.Abelianization.of ⟨_, hgt⟩, ?_⟩
  rw [Group.Abelianization.map_of]
  exact (map_mul Group.Abelianization.of _ g).trans (by rw [h1, one_mul]; rfl)

/-! ### The induction -/

/-- Fixing one more column in degree `b`, from the stability statements in lower degree. -/
private theorem isEpiStep_of_forall (hR : HasStableRangeLE R r) (hr : r ≤ e + 1) (he : 1 ≤ e)
    (h : ∀ j < b, IsStableAt k R e j) : IsEpiStep k R e b := by
  intro ι _ _ P Q a ha hb
  match b with
  | 0 => exact (isIso_mapTriv_zero _).epi_of_iso
  | 1 =>
    exact epi_map_one_of_surjective _ _ (abelianizationMap_insert_surjective ha (by omega))
      (bijective_toRes _).surjective
  | q + 2 =>
    have hins : insert a (P ∪ Q) = P ∪ Q := Set.insert_eq_of_mem (.inr ha.1)
    obtain ⟨c, rfl, hc⟩ := exists_isFrameIndex (q := q + 2 + 2) (Q := Q) ha.2 (by
      rw [hins]; omega)
    have htrans (p : ℕ) (hp : p ≤ q + 2 + 1) : IsPretransitive (columnRowFixingSubgroup R P Q)
        ((columnRowFixingFrameSystem R P Q (c 0)).carrier p) := by
      cases p with
      | zero => exact ⟨fun x y ↦ ⟨1, Subtype.ext (Subsingleton.elim _ _)⟩⟩
      | succ p => exact hR.isPretransitive_columnRowFixingFrameSystem_succ ha (by omega)
    have := htrans 1 (by omega)
    exact (map_d_one_zero_iff (hc.mono (by omega)) _).1.1
      (epi_map_d_columnRowFixingFrameSystem hc h htrans
        (fun j hj ↦ hR.columnRowFixingFrameSystem_chainComplex_exactAt k (by omega))
        (by rw [hins]; omega))

/-- The stability statements in degree one, from stability of the abelianization of `GL n R`. -/
private theorem mapTriv_one_insert (hR : HasStableRangeLE R r) {T T' : Set ι} {c : ι} (hc : c ∉ T)
    (hT : T' = insert c T) (hr : r + 1 ≤ Tᶜ.ncard) (hn : 3 ≤ Tᶜ.ncard) :
    Epi (mapTriv k (Subgroup.inclusion (squareGroup_le (R := R)
      ((Set.subset_insert c T).trans_eq hT.symm))) 1) ∧
    (r + 2 ≤ Tᶜ.ncard → 4 ≤ Tᶜ.ncard → Mono (mapTriv k (Subgroup.inclusion (squareGroup_le (R := R)
      ((Set.subset_insert c T).trans_eq hT.symm))) 1)) := by
  subst hT
  classical
  have hcard : Fintype.card ↥(insert c T)ᶜ + 1 = Tᶜ.ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, ncard_compl_insert hc]
  let f : ↥(insert c T)ᶜ ⊕ Unit ↪ ι := ⟨Sum.elim Subtype.val fun _ ↦ c,
    Subtype.val_injective.sumElim (Function.injective_of_subsingleton _)
      fun x _ h ↦ x.property (.inl h)⟩
  have hf : Set.range f = Tᶜ := by
    ext x
    by_cases hx : x = c <;> simp [f, hx, hc]
  have hg : Set.range (Function.Embedding.inl.trans f) = (insert c T)ᶜ := by
    ext x
    simp [f]
  have hsurj := abelianizationMap_extendGL_inl_surjective (n := ↥(insert c T)ᶜ) (k := Unit)
    hR (by omega) (by rw [Fintype.card_sum, Fintype.card_unit]; omega)
  have h := mapTriv_squareGroup_iff (k := k) (R := R) f Function.Embedding.inl hf hg
    (Set.subset_insert c T) 1
  exact ⟨h.1.1 (epi_map_one_of_surjective _ _ hsurj (bijective_toRes _).surjective),
    fun h₁ h₂ ↦ h.2.1 (mono_map_one_of_bijective _ _
      ⟨abelianizationMap_extendGL_inl_injective hR (by omega), hsurj⟩ (bijective_toRes _))⟩

/-- In degree `b ≥ 2`, the inclusion `G^(T∪{a},T) → G^(T,T)` of the stabiliser of `e_a`, `a ∉ T`, is
onto on homology in the stable range, from the stability statements in lower degree. -/
private theorem epi_insert_left (hR : HasStableRangeLE R r) (hr : r ≤ e + 1) (hb : 2 ≤ b)
    (h : ∀ j < b, IsStableAt k R e j) {T : Set ι} {a : ι} (ha : a ∉ T)
    (hT : 2 * b + e ≤ Tᶜ.ncard) :
    Epi (mapTriv k (Subgroup.inclusion (columnRowFixingSubgroup_le (R := R)
      (Set.subset_insert a T) (subset_rfl (a := T)))) b) := by
  have hcard := ncard_compl_insert ha
  obtain ⟨c, rfl, hc⟩ := exists_isFrameIndex (P := T) (Q := T) (q := b + 2) ha
    (by rw [Set.union_self]; omega)
  have htrans (p : ℕ) (hp : p + r ≤ Tᶜ.ncard) :=
    hR.isPretransitive_columnRowFixingFrameSystem (a := c 0) hp
  have := htrans 1 (by omega)
  exact (map_d_one_zero_iff (hc.mono (by omega)) b).1.1
    (epi_map_d_columnRowFixingFrameSystem hc h (fun p hp ↦ htrans p (by omega))
      (fun j hj ↦ hR.columnRowFixingFrameSystem_chainComplex_exactAt k
        (by rw [Set.union_self]; omega)) (by rw [Set.union_self]; omega))

/-- In degree `b ≥ 2`, the inclusion `G^(T∪{a},T) → G^(T,T)` of the stabiliser of `e_a`, `a ∉ T`, is
injective on homology in the stable range, from the stability statements in lower degree and the
comparison with the square groups in degree `b`. -/
private theorem mono_insert_left (hR : HasStableRangeLE R r) (hr : r ≤ e + 1) (hb : 2 ≤ b)
    (h : ∀ j < b, IsStableAt k R e j) {T : Set ι} {a : ι} (ha : a ∉ T)
    (hsq : ∀ P Q : Set ι, 2 * b + e ≤ (P ∪ Q)ᶜ.ncard + 1 → Epi (mapTriv k (Subgroup.inclusion
      (columnRowFixingSubgroup_square_le (R := R) (P := P) (Q := Q))) b))
    (hT : 2 * b + e + 1 ≤ Tᶜ.ncard) :
    Mono (mapTriv k (Subgroup.inclusion (columnRowFixingSubgroup_le (R := R)
      (Set.subset_insert a T) (subset_rfl (a := T)))) b) := by
  have hcard := ncard_compl_insert ha
  obtain ⟨c, rfl, hc⟩ := exists_isFrameIndex (P := T) (Q := T) (q := b + 3) ha
    (by rw [Set.union_self]; omega)
  have htrans (p : ℕ) (hp : p + r ≤ Tᶜ.ncard) :=
    hR.isPretransitive_columnRowFixingFrameSystem (a := c 0) hp
  have := htrans 1 (by omega)
  have := htrans 2 (by omega)
  have hc₂ : IsFrameIndex T T c 2 := hc.mono (by omega)
  refine (map_d_one_zero_iff (hc.mono (by omega)) b).2.1
    (mono_map_d_columnRowFixingFrameSystem hc h (fun p hp ↦ htrans p (by omega))
      (fun j hj ↦ hR.columnRowFixingFrameSystem_chainComplex_exactAt k
        (by rw [Set.union_self]; omega)) (by rw [Set.union_self]; omega)
      (epi_frameMap hc₂ (hsq _ _ ?_)))
  have := hc₂.ncard_compl (by omega)
  rw [Set.union_self] at this
  omega

/-- **The induction step.** The statements in degree `b` over `R` follow from those in lower degree
over `R` and over the opposite ring. -/
private theorem isStableAt_of_forall (hR : HasStableRangeLE R r) (hr : r ≤ e + 1) (he : 1 ≤ e)
    (h : ∀ j < b, IsStableAt k R e j) (h' : ∀ j < b, IsStableAt k Rᵐᵒᵖ e j) :
    IsStableAt k R e b := by
  have hs : IsEpiStep k R e b := isEpiStep_of_forall hR hr he h
  have hs' : IsEpiStep k Rᵐᵒᵖ e b := isEpiStep_of_forall (hasStableRangeLE_mop_iff.2 hR) hr he h'
  have hsq {ι : Type} [Fintype ι] [DecidableEq ι] (P Q : Set ι) := hs.epi_square hs' P Q
  match b with
  | 0 => exact ⟨hsq, fun _ _ _ ↦ (isIso_mapTriv_zero _).epi_of_iso,
      fun _ _ _ ↦ (isIso_mapTriv_zero _).mono_of_iso⟩
  | 1 => exact ⟨hsq, fun ha hT hb ↦ (mapTriv_one_insert hR ha hT (by omega) (by omega)).1,
      fun ha hT hb ↦
        (mapTriv_one_insert hR ha hT (by omega) (by omega)).2 (by omega) (by omega)⟩
  | q + 2 =>
    -- `G^(T',T') → G^(T,T)` factors through `G^(T',T)`, the stabiliser of `e_a`
    have hu {ι : Type} {T T' : Set ι} {a : ι} (hT : T' = insert a T) : T' = insert a T ∪ T := by
      rw [hT, Set.insert_union, Set.union_self]
    have hle {ι : Type} [Fintype ι] [DecidableEq ι] {T T' : Set ι} {a : ι} (hT : T' = insert a T) :
        columnRowFixingSubgroup R T' T' ≤ columnRowFixingSubgroup R (insert a T) T :=
      columnRowFixingSubgroup_le hT.ge ((Set.subset_insert a T).trans_eq hT.symm)
    refine ⟨hsq, fun {ι _ _ T T' a} ha hT hb ↦ ?_, fun {ι _ _ T T' a} ha hT hb ↦ ?_⟩
    all_goals
      have hcard := ncard_compl_insert ha
      rw [← mapTriv_inclusion_comp (hle hT)
        (columnRowFixingSubgroup_le (R := R) (Set.subset_insert a T) (subset_rfl (a := T)))]
    · have h₁ : Epi (mapTriv k (Subgroup.inclusion (hle hT)) (q + 2)) := by
        obtain rfl := hu hT
        exact hsq _ _ (by rw [Set.insert_union, Set.union_self]; omega)
      have h₂ := epi_insert_left hR hr (by omega) h ha hb
      exact epi_comp _ _
    · have h₁ : Mono (mapTriv k (Subgroup.inclusion (hle hT)) (q + 2)) := by
        obtain rfl := hu hT
        exact mono_square k _ _ _
      have h₂ := mono_insert_left hR hr (by omega) h ha hsq hb
      exact mono_comp _ _

/-- The stability statements hold in every degree over every ring of stable range at most `r`. -/
private theorem isStableAt (hr : r ≤ e + 1) (he : 1 ≤ e) (b : ℕ) :
    ∀ (R : Type u) [Ring R], HasStableRangeLE R r → IsStableAt k R e b := by
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    exact fun R _ hR ↦ isStableAt_of_forall hR hr he (fun j hj ↦ ih j hj R hR)
      (fun j hj ↦ ih j hj Rᵐᵒᵖ (hasStableRangeLE_mop_iff.2 hR))

/-! ### The stability theorems -/

variable {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- Stabilization along `g : n ↪ m` with `|m| = |n| + 1` is one of the inclusions of square groups
whose behaviour on homology is known. -/
private theorem mapTriv_extendGL_succ (h : IsStableAt k R e b) (g : n ↪ m)
    (hnm : Fintype.card m = Fintype.card n + 1) :
    (2 * b + e ≤ Fintype.card n + 1 → Epi (mapTriv k (g.extendGL R) b)) ∧
      (2 * b + e ≤ Fintype.card n → Mono (mapTriv k (g.extendGL R) b)) := by
  have hcard := Set.ncard_add_ncard_compl (Set.range g)
  rw [Set.ncard_range_of_injective g.injective, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card] at hcard
  obtain ⟨c, hc⟩ := Set.ncard_eq_one.1 (by omega : (Set.range g)ᶜ.ncard = 1)
  have hg : Set.range (g.trans (.refl m)) = (insert c ∅)ᶜ := by
    rw [insert_empty_eq, ← hc, compl_compl]
    rfl
  have hu : (∅ : Set m)ᶜ.ncard = Fintype.card n + 1 := by
    rw [Set.compl_empty, Set.ncard_univ, Nat.card_eq_fintype_card, hnm]
  have hi := mapTriv_squareGroup_iff (k := k) (R := R) (.refl m) g
    (by rw [Function.Embedding.coe_refl, Set.range_id, Set.compl_empty]) hg
    (Set.subset_insert c ∅) b
  exact ⟨fun hb ↦ hi.1.2 (h.epi_insert (Set.notMem_empty c) rfl (by omega)),
    fun hb ↦ hi.2.2 (h.mono_insert (Set.notMem_empty c) rfl (by omega))⟩

/-- Stabilization along an arbitrary embedding `g : n ↪ m` is a composite of stabilizations by one
coordinate, each in the range in which its behaviour on homology is known. -/
private theorem mapTriv_extendGL_of_isStableAt (h : IsStableAt k R e b) (g : n ↪ m) :
    (2 * b + e ≤ Fintype.card n + 1 → Epi (mapTriv k (g.extendGL R) b)) ∧
      (2 * b + e ≤ Fintype.card n → Mono (mapTriv k (g.extendGL R) b)) := by
  induction hd : Fintype.card m - Fintype.card n generalizing m with
  | zero =>
    have hg : Function.Bijective g := (Fintype.bijective_iff_injective_and_card g).2
      ⟨g.injective, (Fintype.card_le_of_embedding g).antisymm (by omega)⟩
    have he : g.extendGL R = ((Equiv.ofBijective g hg).reindexGL R).toMonoidHom :=
      Function.Embedding.extendGL_toEmbedding (Equiv.ofBijective g hg)
    have : IsIso (mapTriv k (g.extendGL R) b) := by
      rw [he]
      exact isIso_mapTriv _ b
    exact ⟨fun _ ↦ inferInstance, fun _ ↦ inferInstance⟩
  | succ d ih =>
    obtain ⟨c, hc⟩ : ∃ c, ∀ x, g x ≠ c := by
      by_contra! hg
      have := Fintype.card_le_of_surjective g hg
      omega
    let g' : n ↪ {x // x ≠ c} :=
      ⟨fun x ↦ ⟨g x, hc x⟩, fun _ _ hxy ↦ g.injective (congrArg Subtype.val hxy)⟩
    have hm : Fintype.card m = Fintype.card {x // x ≠ c} + 1 := by
      have := Fintype.card_pos_iff.2 ⟨c⟩
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
      omega
    have hn := Fintype.card_le_of_embedding g'
    have h₁ := ih g' (by omega)
    have h₂ := mapTriv_extendGL_succ h (Function.Embedding.subtype (· ≠ c)) hm
    have hg : mapTriv k (g.extendGL R) b = mapTriv k (g'.extendGL R) b ≫
        mapTriv k ((Function.Embedding.subtype (· ≠ c)).extendGL R) b := by
      rw [map_trivial_comp_map, ← g'.extendGL_trans]
      rfl
    rw [hg]
    refine ⟨fun hb ↦ ?_, fun hb ↦ ?_⟩
    · have := h₁.1 hb
      have := h₂.1 (by omega)
      exact epi_comp _ _
    · have := h₁.2 hb
      have := h₂.2 (by omega)
      exact mono_comp _ _

variable (k) in
/-- **Van der Kallen's homology stability, surjectivity.** Let `R` be a ring of Bass stable range at
most `r`. Extension by the identity along an embedding `g : n ↪ m` induces a surjection
`H_b(GL n R; k) → H_b(GL m R; k)` for `2b + max 1 (r - 1) ≤ |n| + 1`. -/
theorem HasStableRangeLE.epi_groupHomology_map_extendGL (hR : HasStableRangeLE R r) (g : n ↪ m)
    (hb : 2 * b + max 1 (r - 1) ≤ Fintype.card n + 1) :
    Epi (map (g.extendGL R) (isIntertwiningMap_trivial (R := k) k (g.extendGL R)).toRes b) :=
  (mapTriv_extendGL_of_isStableAt (isStableAt (by omega) (by omega) b R hR) g).1 hb

variable (k) in
/-- **Van der Kallen's homology stability, injectivity.** Let `R` be a ring of Bass stable range at
most `r`. Extension by the identity along an embedding `g : n ↪ m` induces an injection
`H_b(GL n R; k) → H_b(GL m R; k)` for `2b + max 1 (r - 1) ≤ |n|`. -/
theorem HasStableRangeLE.mono_groupHomology_map_extendGL (hR : HasStableRangeLE R r) (g : n ↪ m)
    (hb : 2 * b + max 1 (r - 1) ≤ Fintype.card n) :
    Mono (map (g.extendGL R) (isIntertwiningMap_trivial (R := k) k (g.extendGL R)).toRes b) :=
  (mapTriv_extendGL_of_isStableAt (isStableAt (by omega) (by omega) b R hR) g).2 hb

/-- **Van der Kallen's homology stability.** Let `R` be a ring, not necessarily commutative, of Bass
stable range at most `r`. For `n ≤ m` the stabilization `g ↦ diag(g, 1)` induces a map
`H_b(GL_n(R); k) → H_b(GL_m(R); k)` which is onto for `2b + max 1 (r - 1) ≤ n + 1` and bijective
for `2b + max 1 (r - 1) ≤ n`. The coefficient map `φ` is the identity of `k`. -/
theorem HasStableRangeLE.groupHomology_stabilizeGL (hR : HasStableRangeLE R r) (b : ℕ) {n m : ℕ}
    (h : n ≤ m) (φ : Rep.trivial k (GL (Fin n) R) k ⟶ Rep.res (stabilizeGL R h)
      (Rep.trivial k (GL (Fin m) R) k)) (hφ : ∀ z : k, φ.hom.toLinearMap z = z) :
    (2 * b + max 1 (r - 1) ≤ n + 1 → Function.Surjective (map (stabilizeGL R h) φ b)) ∧
    (2 * b + max 1 (r - 1) ≤ n → Function.Bijective (map (stabilizeGL R h) φ b)) := by
  have hmap : map (stabilizeGL R h) φ b = mapTriv k ((Fin.castLEEmb h).extendGL R) b :=
    map_congr (Function.Embedding.extendGL_castLEEmb _).symm
      (LinearMap.ext fun z ↦ (hφ z).trans (by simp)) b
  have he (hb : 2 * b + max 1 (r - 1) ≤ n + 1) :
      Function.Surjective (map (stabilizeGL R h) φ b) := by
    rw [← ModuleCat.epi_iff_surjective, hmap]
    exact hR.epi_groupHomology_map_extendGL k _ (by simpa using hb)
  refine ⟨he, fun hb ↦ ⟨?_, he (by omega)⟩⟩
  rw [← ModuleCat.mono_iff_injective, hmap]
  exact hR.mono_groupHomology_map_extendGL k _ (by simpa using hb)

/-- **Van der Kallen's homology stability, commutative form.** For a commutative noetherian ring `R`
of Krull dimension at most `d` and `n ≤ m`, the stabilization `g ↦ diag(g, 1)` induces a map
`H_b(GL_n(R); k) → H_b(GL_m(R); k)` which is onto for `2b + max 1 d ≤ n + 1` and bijective for
`2b + max 1 d ≤ n`. The coefficient map `φ` is the identity of `k`. -/
theorem groupHomology_stabilizeGL_of_ringKrullDim_le (R : Type u) [CommRing R]
    [IsNoetherianRing R] (d b : ℕ) {n m : ℕ} (h : n ≤ m) (hd : ringKrullDim R ≤ d)
    (φ : Rep.trivial k (GL (Fin n) R) k ⟶ Rep.res (stabilizeGL R h)
      (Rep.trivial k (GL (Fin m) R) k)) (hφ : ∀ z : k, φ.hom.toLinearMap z = z) :
    (2 * b + max 1 d ≤ n + 1 → Function.Surjective (map (stabilizeGL R h) φ b)) ∧
    (2 * b + max 1 d ≤ n → Function.Bijective (map (stabilizeGL R h) φ b)) := by
  simpa using (hasStableRangeLE_of_ringKrullDim_le R d hd).groupHomology_stabilizeGL b h φ hφ

/-- **Van der Kallen's homology stability, semilocal form.** For a ring `R`, not necessarily
commutative, whose quotient by its Jacobson radical is semisimple, and `n ≤ m`, the stabilization
`g ↦ diag(g, 1)` induces a map `H_b(GL_n(R); k) → H_b(GL_m(R); k)` which is onto for `2b ≤ n` and
bijective for `2b + 1 ≤ n`. The coefficient map `φ` is the identity of `k`. -/
theorem groupHomology_stabilizeGL_of_isSemisimpleRing (R : Type u) [Ring R]
    [IsSemisimpleRing (R ⧸ Ring.jacobson R)] (b : ℕ) {n m : ℕ} (h : n ≤ m)
    (φ : Rep.trivial k (GL (Fin n) R) k ⟶ Rep.res (stabilizeGL R h)
      (Rep.trivial k (GL (Fin m) R) k)) (hφ : ∀ z : k, φ.hom.toLinearMap z = z) :
    (2 * b ≤ n → Function.Surjective (map (stabilizeGL R h) φ b)) ∧
    (2 * b + 1 ≤ n → Function.Bijective (map (stabilizeGL R h) φ b)) := by
  have : IsSemilocalRing R := ⟨inferInstance⟩
  simpa using (hasStableRangeLE_one_of_isSemilocalRing R).groupHomology_stabilizeGL b h φ hφ

end TauCeti
