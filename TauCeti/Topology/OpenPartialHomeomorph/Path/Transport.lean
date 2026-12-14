/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.PresentedGroup
public import TauCeti.Algebra.Group.Action.TransportSquare
public import TauCeti.GroupTheory.FreeGroup.Abelianization.Finsupp
public import TauCeti.Topology.OpenPartialHomeomorph.Path.Basic
import TauCeti.GroupTheory.FreeGroup.Abelianization.Basic

/-!
# Transport along partial homeomorphism paths

Signed words in a family of open partial homeomorphisms carry group-valued transport.
On an irreducible space, local relations yield word independence on a nonempty open
common domain, including for finite families of paths with equal displacement.
-/

public section

namespace TauCeti

variable {ι X H : Type*} [Group H] [TopologicalSpace X]

/-- Transport along a list of signed generators using open partial homeomorphisms. -/
def partialWordTransport (T : ι → OpenPartialHomeomorph X X) (B : ι → X → H) :
    List (ι × Bool) → X → H
  | [] => fun _ ↦ 1
  | s :: L => fun x ↦
      cond s.2 (B s.1 (pathOpenPartialHomeomorph T L x))
        (B s.1 ((T s.1).symm (pathOpenPartialHomeomorph T L x)))⁻¹ *
        partialWordTransport T B L x

/-- Transport along the empty path is trivial. -/
@[simp]
theorem partialWordTransport_nil (T : ι → OpenPartialHomeomorph X X) (B : ι → X → H) (x : X) :
    partialWordTransport T B [] x = 1 := by rfl

/-- Transport along a prepended signed generator multiplies on the left by the generator step. -/
@[simp]
theorem partialWordTransport_cons (T : ι → OpenPartialHomeomorph X X) (B : ι → X → H)
    (s : ι × Bool) (L : List (ι × Bool)) (x : X) :
    partialWordTransport T B (s :: L) x =
      cond s.2 (B s.1 (pathOpenPartialHomeomorph T L x))
        (B s.1 ((T s.1).symm (pathOpenPartialHomeomorph T L x)))⁻¹ *
        partialWordTransport T B L x := by rfl

/-- Concatenation rule for partial-homeomorphism word transport. -/
theorem partialWordTransport_append (T : ι → OpenPartialHomeomorph X X) (B : ι → X → H)
    (w₁ w₂ : List (ι × Bool)) (x : X) :
    partialWordTransport T B (w₁ ++ w₂) x =
      partialWordTransport T B w₁ (pathOpenPartialHomeomorph T w₂ x) *
        partialWordTransport T B w₂ x := by
  induction w₁ with
  | nil => simp
  | cons s L ih =>
    simp only [List.cons_append, partialWordTransport_cons, pathOpenPartialHomeomorph_append_apply,
      ih, mul_assoc]

/-- Transport along `FreeGroup.invRev w` at the image of `x ∈ source` inverts `w`-transport. -/
theorem partialWordTransport_invRev_comp (T : ι → OpenPartialHomeomorph X X) (B : ι → X → H)
    (w : List (ι × Bool)) {x : X} (hx : x ∈ (pathOpenPartialHomeomorph T w).source) :
    partialWordTransport T B (FreeGroup.invRev w) (pathOpenPartialHomeomorph T w x) =
      (partialWordTransport T B w x)⁻¹ := by
  induction w with
  | nil => simp
  | cons s L ih =>
    rw [pathOpenPartialHomeomorph_cons, OpenPartialHomeomorph.trans_source] at hx
    rcases s with ⟨i, b⟩
    dsimp only at hx
    rw [FreeGroup.invRev_cons, partialWordTransport_append,
      pathOpenPartialHomeomorph_invRev_singleton, pathOpenPartialHomeomorph_cons,
      OpenPartialHomeomorph.trans_apply, (cond b (T i) (T i).symm).left_inv hx.2, ih hx.1]
    cases b
    · simp [FreeGroup.invRev, mul_inv_rev]
    · simp only [FreeGroup.invRev, List.map_cons, List.map_nil, Bool.not_true, List.reverse_cons,
        List.reverse_nil, List.nil_append, partialWordTransport_cons, partialWordTransport_nil,
        pathOpenPartialHomeomorph_nil, OpenPartialHomeomorph.refl_apply, Bool.cond_false, mul_one,
        Bool.cond_true, mul_inv_rev, id_eq]
      rw [(T i).left_inv hx.2]

/-- Inversion rule for partial-homeomorphism word transport on the path target. -/
theorem partialWordTransport_invRev_apply (T : ι → OpenPartialHomeomorph X X) (B : ι → X → H)
    (w : List (ι × Bool)) {y : X} (hy : y ∈ (pathOpenPartialHomeomorph T w).target) :
    partialWordTransport T B (FreeGroup.invRev w) y =
      (partialWordTransport T B w ((pathOpenPartialHomeomorph T w).symm y))⁻¹ := by
  have hx := (pathOpenPartialHomeomorph T w).map_target hy
  have hcomp := partialWordTransport_invRev_comp T B w hx
  rwa [(pathOpenPartialHomeomorph T w).right_inv hy] at hcomp

section GermGroup

variable [IrreducibleSpace X]

private def PartialWordRel (T : ι → OpenPartialHomeomorph X X) (B : ι → X → H)
    (w₁ w₂ : List (ι × Bool)) : Prop :=
  ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧
    U ⊆ (pathOpenPartialHomeomorph T w₁).source ∩ (pathOpenPartialHomeomorph T w₂).source ∧
    ∀ x ∈ U, pathOpenPartialHomeomorph T w₁ x = pathOpenPartialHomeomorph T w₂ x ∧
      partialWordTransport T B w₁ x = partialWordTransport T B w₂ x

private theorem partialWordRel_refl (T : ι → OpenPartialHomeomorph X X)
    (hT : ∀ i, (T i).source.Nonempty) (B : ι → X → H) (w : List (ι × Bool)) :
    PartialWordRel T B w w :=
  ⟨(pathOpenPartialHomeomorph T w).source, (pathOpenPartialHomeomorph T w).open_source,
    nonempty_pathOpenPartialHomeomorph_source T hT w,
    Set.subset_inter_iff.mpr ⟨Set.Subset.rfl, Set.Subset.rfl⟩, fun _ _ ↦ ⟨rfl, rfl⟩⟩

omit [IrreducibleSpace X] in
private theorem partialWordRel_symm {T : ι → OpenPartialHomeomorph X X} {B : ι → X → H}
    {w₁ w₂ : List (ι × Bool)} (h : PartialWordRel T B w₁ w₂) : PartialWordRel T B w₂ w₁ := by
  obtain ⟨U, hUo, hUne, hUsub, hUeq⟩ := h
  exact ⟨U, hUo, hUne, Set.inter_comm _ _ ▸ hUsub,
    fun x hx ↦ ⟨(hUeq x hx).1.symm, (hUeq x hx).2.symm⟩⟩

private theorem partialWordRel_trans {T : ι → OpenPartialHomeomorph X X} {B : ι → X → H}
    {w₁ w₂ w₃ : List (ι × Bool)} (h₁ : PartialWordRel T B w₁ w₂) (h₂ : PartialWordRel T B w₂ w₃) :
    PartialWordRel T B w₁ w₃ := by
  obtain ⟨U₁, hU₁o, hU₁ne, hU₁sub, hU₁eq⟩ := h₁
  obtain ⟨U₂, hU₂o, hU₂ne, hU₂sub, hU₂eq⟩ := h₂
  refine ⟨U₁ ∩ U₂, hU₁o.inter hU₂o, nonempty_preirreducible_inter hU₁o hU₂o hU₁ne hU₂ne,
    fun x hx ↦ ⟨(hU₁sub hx.1).1, (hU₂sub hx.2).2⟩, fun x hx ↦ ?_⟩
  exact ⟨(hU₁eq x hx.1).1.trans (hU₂eq x hx.2).1, (hU₁eq x hx.1).2.trans (hU₂eq x hx.2).2⟩

private def partialWordSetoid (T : ι → OpenPartialHomeomorph X X)
    (hT : ∀ i, (T i).source.Nonempty) (B : ι → X → H) : Setoid (List (ι × Bool)) where
  r := PartialWordRel T B
  iseqv := ⟨partialWordRel_refl T hT B, partialWordRel_symm, partialWordRel_trans⟩

private abbrev PartialWordGerm (T : ι → OpenPartialHomeomorph X X)
    (hT : ∀ i, (T i).source.Nonempty) (B : ι → X → H) :=
  Quotient (partialWordSetoid T hT B)

private theorem partialWordRel_append_left {T : ι → OpenPartialHomeomorph X X}
    (hT : ∀ i, (T i).source.Nonempty) {B : ι → X → H} {w₁ w₂ : List (ι × Bool)}
    (h : PartialWordRel T B w₁ w₂) (u : List (ι × Bool)) :
    PartialWordRel T B (u ++ w₁) (u ++ w₂) := by
  obtain ⟨U, hUo, hUne, hUsub, hUeq⟩ := h
  let e := pathOpenPartialHomeomorph T w₁
  have himg_o : IsOpen (e '' U) :=
    e.isOpen_image_of_subset_source hUo fun x hx ↦ (hUsub hx).1
  obtain ⟨_, ⟨x₀, hx₀, rfl⟩, hy₀⟩ := nonempty_preirreducible_inter himg_o
    (pathOpenPartialHomeomorph T u).open_source (hUne.image e)
    (nonempty_pathOpenPartialHomeomorph_source T hT u)
  refine ⟨U ∩ (e.source ∩ e ⁻¹' (pathOpenPartialHomeomorph T u).source),
    hUo.inter (e.isOpen_inter_preimage (pathOpenPartialHomeomorph T u).open_source),
    ⟨x₀, hx₀, (hUsub hx₀).1, hy₀⟩, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have h1 := (mem_pathOpenPartialHomeomorph_append_source T u w₁ x).mpr ⟨hx.2.1, hx.2.2⟩
    have h2 := (mem_pathOpenPartialHomeomorph_append_source T u w₂ x).mpr
      ⟨(hUsub hx.1).2, (hUeq x hx.1).1 ▸ hx.2.2⟩
    exact ⟨h1, h2⟩
  · simp only [pathOpenPartialHomeomorph_append_apply, partialWordTransport_append,
      (hUeq x hx.1).1, (hUeq x hx.1).2, and_self]

private theorem partialWordRel_append_right {T : ι → OpenPartialHomeomorph X X}
    (hT : ∀ i, (T i).source.Nonempty) {B : ι → X → H} {w₁ w₂ : List (ι × Bool)}
    (h : PartialWordRel T B w₁ w₂) (v : List (ι × Bool)) :
    PartialWordRel T B (w₁ ++ v) (w₂ ++ v) := by
  obtain ⟨U, hUo, hUne, hUsub, hUeq⟩ := h
  let e := pathOpenPartialHomeomorph T v
  have hve : e.source.Nonempty := nonempty_pathOpenPartialHomeomorph_source T hT v
  obtain ⟨y₀, hy₀t, hy₀U⟩ := nonempty_preirreducible_inter e.open_target hUo
    ⟨_, e.map_source hve.some_mem⟩ hUne
  refine ⟨e.source ∩ e ⁻¹' U, e.isOpen_inter_preimage hUo,
    ⟨e.symm y₀, e.map_target hy₀t, by simpa [e.right_inv hy₀t] using hy₀U⟩,
    fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · exact ⟨(mem_pathOpenPartialHomeomorph_append_source T w₁ v x).mpr ⟨hx.1, (hUsub hx.2).1⟩,
      (mem_pathOpenPartialHomeomorph_append_source T w₂ v x).mpr ⟨hx.1, (hUsub hx.2).2⟩⟩
  · simp only [pathOpenPartialHomeomorph_append_apply, partialWordTransport_append]
    exact ⟨(hUeq _ hx.2).1, congrArg (· * partialWordTransport T B v x) (hUeq _ hx.2).2⟩

private theorem partialWordRel_invRev_append (T : ι → OpenPartialHomeomorph X X)
    (hT : ∀ i, (T i).source.Nonempty) (B : ι → X → H) (w : List (ι × Bool)) :
    PartialWordRel T B (FreeGroup.invRev w ++ w) [] := by
  refine ⟨(pathOpenPartialHomeomorph T w).source, (pathOpenPartialHomeomorph T w).open_source,
    nonempty_pathOpenPartialHomeomorph_source T hT w, fun x hx ↦ ⟨?_, by simp⟩, fun x hx ↦ ?_⟩
  · rw [mem_pathOpenPartialHomeomorph_append_source, pathOpenPartialHomeomorph_invRev_source]
    exact ⟨hx, (pathOpenPartialHomeomorph T w).map_source hx⟩
  · simp [pathOpenPartialHomeomorph_append_apply, pathOpenPartialHomeomorph_invRev_apply,
      (pathOpenPartialHomeomorph T w).left_inv hx, partialWordTransport_append,
      partialWordTransport_invRev_comp T B w hx]

@[instance_reducible]
private def partialWordGermMonoid (T : ι → OpenPartialHomeomorph X X)
    (hT : ∀ i, (T i).source.Nonempty) (B : ι → X → H) : Monoid (PartialWordGerm T hT B) where
  mul := Quotient.lift₂ (fun w₁ w₂ ↦ Quotient.mk (partialWordSetoid T hT B) (w₁ ++ w₂))
    fun _ _ _ _ h₁ h₂ ↦ Quotient.sound <|
      partialWordRel_trans (partialWordRel_append_right hT h₁ _)
        (partialWordRel_append_left hT h₂ _)
  one := Quotient.mk (partialWordSetoid T hT B) []
  mul_assoc a b c := Quotient.inductionOn₃ a b c fun w₁ w₂ w₃ ↦ Quotient.sound <| by
    rw [List.append_assoc]
  one_mul a := Quotient.inductionOn a fun w ↦ Quotient.sound (partialWordRel_refl T hT B w)
  mul_one a := Quotient.inductionOn a fun w ↦ Quotient.sound <| by
    rw [List.append_nil]

attribute [local instance] partialWordGermMonoid

@[instance_reducible]
private def partialWordGermGroup (T : ι → OpenPartialHomeomorph X X)
    (hT : ∀ i, (T i).source.Nonempty) (B : ι → X → H) : Group (PartialWordGerm T hT B) :=
  have hmul_inv : ∀ w, Quotient.mk (partialWordSetoid T hT B) (FreeGroup.invRev w) *
      Quotient.mk (partialWordSetoid T hT B) w = 1 := fun w ↦
    Quotient.sound (partialWordRel_invRev_append T hT B w)
  have hinv_mul : ∀ w, Quotient.mk (partialWordSetoid T hT B) w *
      Quotient.mk (partialWordSetoid T hT B) (FreeGroup.invRev w) = 1 := fun w ↦ by
    have h := hmul_inv (FreeGroup.invRev w)
    rwa [FreeGroup.invRev_invRev] at h
  { toMonoid := partialWordGermMonoid T hT B
    inv := Quotient.lift (fun w ↦ Quotient.mk (partialWordSetoid T hT B) (FreeGroup.invRev w))
      fun w₁ w₂ h ↦ by
        have h1 : Quotient.mk (partialWordSetoid T hT B) (FreeGroup.invRev w₁) =
            Quotient.mk (partialWordSetoid T hT B) (FreeGroup.invRev w₁) *
              (Quotient.mk (partialWordSetoid T hT B) w₂ *
                Quotient.mk (partialWordSetoid T hT B) (FreeGroup.invRev w₂)) := by
          rw [hinv_mul, mul_one]
        have h2 : Quotient.mk (partialWordSetoid T hT B) w₁ =
            Quotient.mk (partialWordSetoid T hT B) w₂ := Quotient.sound h
        rw [h1, ← mul_assoc, ← h2, hmul_inv, one_mul]
    inv_mul_cancel a := Quotient.inductionOn a hmul_inv }

attribute [local instance] partialWordGermGroup

private theorem partialWordGerm_mk_mul (T : ι → OpenPartialHomeomorph X X)
    (hT : ∀ i, (T i).source.Nonempty) (B : ι → X → H) (w₁ w₂ : List (ι × Bool)) :
    Quotient.mk (partialWordSetoid T hT B) w₁ * Quotient.mk (partialWordSetoid T hT B) w₂ =
      Quotient.mk (partialWordSetoid T hT B) (w₁ ++ w₂) := by rfl

private theorem partialWordGerm_mk_inv (T : ι → OpenPartialHomeomorph X X)
    (hT : ∀ i, (T i).source.Nonempty) (B : ι → X → H) (w : List (ι × Bool)) :
    (Quotient.mk (partialWordSetoid T hT B) w)⁻¹ =
      Quotient.mk (partialWordSetoid T hT B) (FreeGroup.invRev w) := by rfl

private def partialWordGermHom (T : ι → OpenPartialHomeomorph X X)
    (hT : ∀ i, (T i).source.Nonempty) (B : ι → X → H) :
    FreeGroup ι →* PartialWordGerm T hT B :=
  FreeGroup.lift fun i ↦ Quotient.mk (partialWordSetoid T hT B) [(i, true)]

private theorem partialWordGermHom_mk (T : ι → OpenPartialHomeomorph X X)
    (hT : ∀ i, (T i).source.Nonempty) (B : ι → X → H) (w : List (ι × Bool)) :
    partialWordGermHom T hT B (FreeGroup.mk w) =
      Quotient.mk (partialWordSetoid T hT B) w := by
  induction w with
  | nil => exact map_one _
  | cons s L ih =>
    rcases s with ⟨i, b⟩
    nth_rw 1 [← List.singleton_append]
    rw [← FreeGroup.mul_mk, map_mul, ih]
    cases b
    · rw [FreeGroup.mk_eq_inv_of, map_inv, partialWordGermHom, FreeGroup.lift_apply_of,
        partialWordGerm_mk_inv, partialWordGerm_mk_mul]
      exact Quotient.sound (by simp [FreeGroup.invRev])
    · rw [FreeGroup.mk_eq_of, partialWordGermHom, FreeGroup.lift_apply_of,
        partialWordGerm_mk_mul]
      exact Quotient.sound (partialWordRel_refl T hT B ((i, true) :: L))

private theorem exists_commonPathDomain_rel_inter (T : ι → OpenPartialHomeomorph X X)
    (hT : ∀ i, (T i).source.Nonempty) (B : ι → X → H) (S : Finset (List (ι × Bool)))
    (p : List (ι × Bool) → List (ι × Bool) → Prop)
    (hp : ∀ w₁ ∈ S, ∀ w₂ ∈ S, p w₁ w₂ → PartialWordRel T B w₁ w₂) :
    ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧ U ⊆ commonPathDomain T S ∧
      ∀ w₁ ∈ S, ∀ w₂ ∈ S, p w₁ w₂ → ∀ x ∈ U,
        pathOpenPartialHomeomorph T w₁ x = pathOpenPartialHomeomorph T w₂ x ∧
          partialWordTransport T B w₁ x = partialWordTransport T B w₂ x := by
  classical
  let P : Finset (List (ι × Bool) × List (ι × Bool)) :=
    (S ×ˢ S).filter fun q ↦ p q.1 q.2
  have hP : ∀ P' ⊆ P, ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧ U ⊆ commonPathDomain T S ∧
      ∀ q ∈ P', ∀ x ∈ U, pathOpenPartialHomeomorph T q.1 x = pathOpenPartialHomeomorph T q.2 x ∧
        partialWordTransport T B q.1 x = partialWordTransport T B q.2 x := by
    intro P' hP'
    induction P' using Finset.induction_on with
    | empty =>
      exact ⟨commonPathDomain T S, isOpen_commonPathDomain T S,
        nonempty_commonPathDomain T hT S, Set.Subset.rfl,
        fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
    | insert q P'' _ ih =>
      obtain ⟨U₁, hU₁o, hU₁ne, hU₁sub, hU₁eq⟩ :=
        ih (Finset.Subset.trans (Finset.subset_insert _ _) hP')
      have hqP := Finset.mem_filter.mp (hP' (Finset.mem_insert_self q P''))
      have hqS := Finset.mem_product.mp hqP.1
      obtain ⟨U₂, hU₂o, hU₂ne, _, hU₂eq⟩ := hp q.1 hqS.1 q.2 hqS.2 hqP.2
      refine ⟨U₁ ∩ U₂, hU₁o.inter hU₂o, nonempty_preirreducible_inter hU₁o hU₂o hU₁ne hU₂ne,
        Set.Subset.trans Set.inter_subset_left hU₁sub, fun r hr x hx ↦ ?_⟩
      rcases Finset.mem_insert.mp hr with rfl | hr''
      · exact hU₂eq x hx.2
      · exact hU₁eq r hr'' x hx.1
  obtain ⟨U, hUo, hUne, hUsub, hUeq⟩ := hP P Set.Subset.rfl
  exact ⟨U, hUo, hUne, hUsub, fun w₁ hw₁ w₂ hw₂ hpw x hx ↦
    hUeq (w₁, w₂) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hw₁, hw₂⟩, hpw⟩) x hx⟩

private theorem partialWordRel_of_ker_le (T : ι → OpenPartialHomeomorph X X)
    (hT : ∀ i, (T i).source.Nonempty) (B : ι → X → H) {K : Subgroup (FreeGroup ι)}
    (hker : K ≤ (partialWordGermHom T hT B).ker) {w₁ w₂ : List (ι × Bool)}
    (hmem : FreeGroup.mk w₁ * (FreeGroup.mk w₂)⁻¹ ∈ K) : PartialWordRel T B w₁ w₂ := by
  have hφ : partialWordGermHom T hT B (FreeGroup.mk w₁) =
      partialWordGermHom T hT B (FreeGroup.mk w₂) := by
    apply eq_of_mul_inv_eq_one
    have hk := MonoidHom.mem_ker.mp (hker hmem)
    rwa [map_mul, map_inv] at hk
  rw [partialWordGermHom_mk, partialWordGermHom_mk] at hφ
  exact Quotient.exact hφ

/-- Two path words representing the same element of `PresentedGroup` agree on a nonempty open
common domain when each relator is locally trivial for `(T, B)`. -/
theorem exists_partialWordTransport_eq_of_presentedGroup (T : ι → OpenPartialHomeomorph X X)
    (hT : ∀ i, (T i).source.Nonempty) (B : ι → X → H) {rels : Set (List (ι × Bool))}
    (hrels : ∀ r ∈ rels, ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧
      U ⊆ (pathOpenPartialHomeomorph T r).source ∧
      ∀ x ∈ U, pathOpenPartialHomeomorph T r x = x ∧ partialWordTransport T B r x = 1)
    {w₁ w₂ : List (ι × Bool)}
    (hw : PresentedGroup.mk (FreeGroup.mk '' rels) (FreeGroup.mk w₁) =
      PresentedGroup.mk (FreeGroup.mk '' rels) (FreeGroup.mk w₂)) :
    ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧
      U ⊆ (pathOpenPartialHomeomorph T w₁).source ∩ (pathOpenPartialHomeomorph T w₂).source ∧
      ∀ x ∈ U, pathOpenPartialHomeomorph T w₁ x = pathOpenPartialHomeomorph T w₂ x ∧
        partialWordTransport T B w₁ x = partialWordTransport T B w₂ x := by
  refine partialWordRel_of_ker_le T hT B
    (K := Subgroup.normalClosure (FreeGroup.mk '' rels))
    (Subgroup.normalClosure_le_normal ?_) ?_
  · rintro _ ⟨r, hr, hreq⟩; subst hreq
    obtain ⟨U, hUo, hUne, hUsub, hUeq⟩ := hrels r hr
    rw [SetLike.mem_coe, MonoidHom.mem_ker, partialWordGermHom_mk]
    exact Quotient.sound ⟨U, hUo, hUne, Set.subset_inter hUsub (by simp), fun x hx ↦ by
      simpa using hUeq x hx⟩
  · rw [← PresentedGroup.mk_eq_one_iff, map_mul, map_inv, hw, mul_inv_cancel]

private theorem partialWordGermHom_commute (T : ι → OpenPartialHomeomorph X X)
    (hT : ∀ i, (T i).source.Nonempty) (B : ι → X → H)
    (hcomm : ∀ i j, ∀ x ∈ ((T i).trans (T j)).source ∩ ((T j).trans (T i)).source,
      T j (T i x) = T i (T j x))
    (hsq : ∀ i j, ∀ x ∈ ((T i).trans (T j)).source ∩ ((T j).trans (T i)).source,
      TimeSquare (B i x) (B j x) (B j (T i x)) (B i (T j x))) (i j : ι) :
    Commute (partialWordGermHom T hT B (FreeGroup.of i))
      (partialWordGermHom T hT B (FreeGroup.of j)) := by
  rw [Commute, SemiconjBy, ← FreeGroup.mk_eq_of, ← FreeGroup.mk_eq_of,
    partialWordGermHom_mk, partialWordGermHom_mk, partialWordGerm_mk_mul, partialWordGerm_mk_mul]
  apply Quotient.sound
  let U := ((T i).trans (T j)).source ∩ ((T j).trans (T i)).source
  have hUo1 : IsOpen ((T i).trans (T j)).source := ((T i).trans (T j)).open_source
  have hUo2 : IsOpen ((T j).trans (T i)).source := ((T j).trans (T i)).open_source
  have hUne1 : ((T i).trans (T j)).source.Nonempty := by
    simpa using nonempty_pathOpenPartialHomeomorph_source T hT [(j, true), (i, true)]
  have hUne2 : ((T j).trans (T i)).source.Nonempty := by
    simpa using nonempty_pathOpenPartialHomeomorph_source T hT [(i, true), (j, true)]
  refine ⟨U, hUo1.inter hUo2, nonempty_preirreducible_inter hUo1 hUo2 hUne1 hUne2, fun x hx ↦ ?_,
    fun x hx ↦ ?_⟩
  · simp only [List.cons_append, List.nil_append, pathOpenPartialHomeomorph_cons,
      pathOpenPartialHomeomorph_nil, OpenPartialHomeomorph.refl_trans, Bool.cond_true,
      Set.mem_inter_iff, U] at hx ⊢
    exact ⟨hx.2, hx.1⟩
  · simp only [List.cons_append, List.nil_append, pathOpenPartialHomeomorph_cons,
      pathOpenPartialHomeomorph_nil, OpenPartialHomeomorph.refl_trans,
      OpenPartialHomeomorph.trans_apply, Bool.cond_true, partialWordTransport_cons,
      partialWordTransport_nil, OpenPartialHomeomorph.refl_apply, mul_one]
    exact ⟨(hcomm i j x hx).symm, (timeSquare_iff.mp (hsq i j x hx)).symm⟩

/-- Under local pairwise commutation and the cocycle square on each overlap
`((T i).trans (T j)).source ∩ ((T j).trans (T i)).source`, words with the same displacement agree on
a nonempty open domain. -/
theorem exists_partialWordTransport_eq_of_wordDisp (T : ι → OpenPartialHomeomorph X X)
    (hT : ∀ i, (T i).source.Nonempty) (B : ι → X → H)
    (hcomm : ∀ i j, ∀ x ∈ ((T i).trans (T j)).source ∩ ((T j).trans (T i)).source,
      T j (T i x) = T i (T j x))
    (hsq : ∀ i j, ∀ x ∈ ((T i).trans (T j)).source ∩ ((T j).trans (T i)).source,
      TimeSquare (B i x) (B j x) (B j (T i x)) (B i (T j x)))
    {w₁ w₂ : List (ι × Bool)} (hw : wordDisp (FreeGroup.mk w₁) = wordDisp (FreeGroup.mk w₂)) :
    ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧
      U ⊆ (pathOpenPartialHomeomorph T w₁).source ∩ (pathOpenPartialHomeomorph T w₂).source ∧
      ∀ x ∈ U, pathOpenPartialHomeomorph T w₁ x = pathOpenPartialHomeomorph T w₂ x ∧
        partialWordTransport T B w₁ x = partialWordTransport T B w₂ x :=
  partialWordRel_of_ker_le T hT B
    (wordDisp_ker.symm ▸ FreeGroup.commutator_le_ker_of_commute (partialWordGermHom T hT B)
      (partialWordGermHom_commute T hT B hcomm hsq))
    (by rw [MonoidHom.mem_ker, map_mul, map_inv, hw, mul_inv_cancel])

/-- A finite family of path words admits a nonempty open common domain on which every pair with
equal displacement induces the same partial map and transport. -/
theorem exists_commonPathDomain_wordDisp_eq (T : ι → OpenPartialHomeomorph X X)
    (hT : ∀ i, (T i).source.Nonempty) (B : ι → X → H)
    (hcomm : ∀ i j, ∀ x ∈ ((T i).trans (T j)).source ∩ ((T j).trans (T i)).source,
      T j (T i x) = T i (T j x))
    (hsq : ∀ i j, ∀ x ∈ ((T i).trans (T j)).source ∩ ((T j).trans (T i)).source,
      TimeSquare (B i x) (B j x) (B j (T i x)) (B i (T j x)))
    (S : Finset (List (ι × Bool))) :
    ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧ U ⊆ commonPathDomain T S ∧
      ∀ w₁ ∈ S, ∀ w₂ ∈ S, wordDisp (FreeGroup.mk w₁) = wordDisp (FreeGroup.mk w₂) → ∀ x ∈ U,
        pathOpenPartialHomeomorph T w₁ x = pathOpenPartialHomeomorph T w₂ x ∧
          partialWordTransport T B w₁ x = partialWordTransport T B w₂ x :=
  exists_commonPathDomain_rel_inter T hT B S
    (fun w₁ w₂ ↦ wordDisp (FreeGroup.mk w₁) = wordDisp (FreeGroup.mk w₂))
    fun _ _ _ _ hw ↦ exists_partialWordTransport_eq_of_wordDisp T hT B hcomm hsq hw

end GermGroup

end TauCeti
