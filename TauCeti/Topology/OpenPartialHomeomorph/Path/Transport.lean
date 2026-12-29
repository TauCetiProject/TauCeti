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

/-!
# Transport along partial homeomorphism paths

Signed words in a family of open partial homeomorphisms carry group-valued transport.
On an irreducible space, local relations yield word independence on a nonempty open
common domain, including for finite families of paths with equal displacement.
-/

public section

open FreeGroup (expSumFinsupp ker_expSumFinsupp)

namespace TauCeti

variable {ι X H : Type*} [TopologicalSpace X]

section Monoid

variable [Monoid H] [Inv H]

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

end Monoid

section DivisionMonoid

variable [DivisionMonoid H]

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
    · simp [FreeGroup.invRev, mul_inv_rev, (T i).left_inv hx.2]

/-- Inversion rule for partial-homeomorphism word transport on the path target. -/
theorem partialWordTransport_invRev_apply (T : ι → OpenPartialHomeomorph X X) (B : ι → X → H)
    (w : List (ι × Bool)) {y : X} (hy : y ∈ (pathOpenPartialHomeomorph T w).target) :
    partialWordTransport T B (FreeGroup.invRev w) y =
      (partialWordTransport T B w ((pathOpenPartialHomeomorph T w).symm y))⁻¹ := by
  have hx := (pathOpenPartialHomeomorph T w).map_target hy
  have hcomp := partialWordTransport_invRev_comp T B w hx
  rwa [(pathOpenPartialHomeomorph T w).right_inv hy] at hcomp

end DivisionMonoid

section GermGroup

variable [Group H] [IrreducibleSpace X]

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

/-- Local agreement of signed words, as a congruence on the free monoid of signed letters. -/
private def partialWordCon (T : ι → OpenPartialHomeomorph X X)
    (hT : ∀ i, (T i).source.Nonempty) (B : ι → X → H) : Con (FreeMonoid (ι × Bool)) where
  r w₁ w₂ := PartialWordRel T B w₁.toList w₂.toList
  iseqv := ⟨fun _ ↦ partialWordRel_refl T hT B _, partialWordRel_symm, partialWordRel_trans⟩
  mul' {_ w₂ v₁ _} h₁ h₂ := by
    rw [FreeMonoid.toList_mul, FreeMonoid.toList_mul]
    exact partialWordRel_trans (partialWordRel_append_right hT h₁ v₁.toList)
      (partialWordRel_append_left hT h₂ w₂.toList)

/-- The germ of a signed word: its class modulo local agreement. -/
private def partialWordGerm (T : ι → OpenPartialHomeomorph X X)
    (hT : ∀ i, (T i).source.Nonempty) (B : ι → X → H) (w : List (ι × Bool)) :
    (partialWordCon T hT B).Quotient :=
  (FreeMonoid.ofList w : FreeMonoid (ι × Bool))

private theorem partialWordGerm_nil (T : ι → OpenPartialHomeomorph X X)
    (hT : ∀ i, (T i).source.Nonempty) (B : ι → X → H) : partialWordGerm T hT B [] = 1 := by
  rw [partialWordGerm, FreeMonoid.ofList_nil, Con.coe_one]

private theorem partialWordGerm_append (T : ι → OpenPartialHomeomorph X X)
    (hT : ∀ i, (T i).source.Nonempty) (B : ι → X → H) (w₁ w₂ : List (ι × Bool)) :
    partialWordGerm T hT B (w₁ ++ w₂) = partialWordGerm T hT B w₁ * partialWordGerm T hT B w₂ := by
  rw [partialWordGerm, partialWordGerm, partialWordGerm, FreeMonoid.ofList_append, Con.coe_mul]

private theorem partialWordGerm_eq_iff (T : ι → OpenPartialHomeomorph X X)
    (hT : ∀ i, (T i).source.Nonempty) (B : ι → X → H) {w₁ w₂ : List (ι × Bool)} :
    partialWordGerm T hT B w₁ = partialWordGerm T hT B w₂ ↔ PartialWordRel T B w₁ w₂ :=
  Con.eq _

private theorem partialWordGerm_invRev_mul (T : ι → OpenPartialHomeomorph X X)
    (hT : ∀ i, (T i).source.Nonempty) (B : ι → X → H) (w : List (ι × Bool)) :
    partialWordGerm T hT B (FreeGroup.invRev w) * partialWordGerm T hT B w = 1 := by
  rw [← partialWordGerm_append, ← partialWordGerm_nil T hT B, partialWordGerm_eq_iff]
  exact partialWordRel_invRev_append T hT B w

/-- Signed words act on germs through units: the generator `i` maps to the germ of `[(i, true)]`,
with inverse the germ of its formal inverse. -/
private def partialWordGermHom (T : ι → OpenPartialHomeomorph X X)
    (hT : ∀ i, (T i).source.Nonempty) (B : ι → X → H) :
    FreeGroup ι →* (partialWordCon T hT B).Quotientˣ :=
  FreeGroup.lift fun i ↦
    { val := partialWordGerm T hT B [(i, true)]
      inv := partialWordGerm T hT B (FreeGroup.invRev [(i, true)])
      val_inv := by
        simpa only [FreeGroup.invRev_invRev] using
          partialWordGerm_invRev_mul T hT B (FreeGroup.invRev [(i, true)])
      inv_val := partialWordGerm_invRev_mul T hT B [(i, true)] }

private theorem partialWordGermHom_mk (T : ι → OpenPartialHomeomorph X X)
    (hT : ∀ i, (T i).source.Nonempty) (B : ι → X → H) (w : List (ι × Bool)) :
    (partialWordGermHom T hT B (FreeGroup.mk w) : (partialWordCon T hT B).Quotient) =
      partialWordGerm T hT B w := by
  induction w with
  | nil => rw [← FreeGroup.one_eq_mk, map_one, Units.val_one, partialWordGerm_nil]
  | cons s L ih =>
    rcases s with ⟨i, b⟩
    rw [← List.singleton_append, ← FreeGroup.mul_mk, map_mul, Units.val_mul, ih,
      partialWordGerm_append]
    cases b
    · rw [FreeGroup.mk_eq_inv_of, map_inv, partialWordGermHom, FreeGroup.lift_apply_of,
        Units.inv_mk, Units.val_mk]
      simp only [FreeGroup.invRev, List.map_cons, List.map_nil, Bool.not_true,
        List.reverse_singleton]
    · rw [FreeGroup.mk_eq_of, partialWordGermHom, FreeGroup.lift_apply_of, Units.val_mk]

private theorem exists_commonPathDomain_rel_inter (T : ι → OpenPartialHomeomorph X X)
    (hT : ∀ i, (T i).source.Nonempty) (B : ι → X → H) (S : Finset (List (ι × Bool)))
    (p : List (ι × Bool) → List (ι × Bool) → Prop)
    (hp : ∀ w₁ ∈ S, ∀ w₂ ∈ S, p w₁ w₂ → PartialWordRel T B w₁ w₂) :
    ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧ U ⊆ commonPathDomain T S ∧
      ∀ w₁ ∈ S, ∀ w₂ ∈ S, p w₁ w₂ → ∀ x ∈ U,
        pathOpenPartialHomeomorph T w₁ x = pathOpenPartialHomeomorph T w₂ x ∧
          partialWordTransport T B w₁ x = partialWordTransport T B w₂ x := by
  classical
  -- A witness open set for each related pair of `S`, and `univ` for the other pairs.
  have hW (q : List (ι × Bool) × List (ι × Bool)) : ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧
      (q.1 ∈ S → q.2 ∈ S → p q.1 q.2 → ∀ x ∈ U,
        pathOpenPartialHomeomorph T q.1 x = pathOpenPartialHomeomorph T q.2 x ∧
          partialWordTransport T B q.1 x = partialWordTransport T B q.2 x) := by
    by_cases hq : q.1 ∈ S ∧ q.2 ∈ S ∧ p q.1 q.2
    · obtain ⟨U, hUo, hUne, -, hUeq⟩ := hp q.1 hq.1 q.2 hq.2.1 hq.2.2
      exact ⟨U, hUo, hUne, fun _ _ _ ↦ hUeq⟩
    · exact ⟨Set.univ, isOpen_univ, Set.univ_nonempty, fun h₁ h₂ h₃ ↦ absurd ⟨h₁, h₂, h₃⟩ hq⟩
  choose W hWo hWne hWeq using hW
  have hne := isIrreducible_iff_sInter.mp (IrreducibleSpace.isIrreducible_univ X)
    (insert (commonPathDomain T S) ((S ×ˢ S).image W))
    (by
      simp only [Finset.mem_insert, Finset.mem_image]
      rintro _ (rfl | ⟨q, -, rfl⟩)
      exacts [isOpen_commonPathDomain T S, hWo q])
    (by
      simp only [Finset.mem_insert, Finset.mem_image, Set.univ_inter]
      rintro _ (rfl | ⟨q, -, rfl⟩)
      exacts [nonempty_commonPathDomain T hT S, hWne q])
  simp only [Set.univ_inter, Finset.coe_insert, Set.sInter_insert, Finset.coe_image,
    Set.sInter_image, Finset.mem_coe] at hne
  exact ⟨_, (isOpen_commonPathDomain T S).inter (isOpen_biInter_finset fun q _ ↦ hWo q), hne,
    Set.inter_subset_left, fun w₁ hw₁ w₂ hw₂ hpw x hx ↦ hWeq (w₁, w₂) hw₁ hw₂ hpw x
      (Set.mem_iInter₂.mp hx.2 (w₁, w₂) (Finset.mem_product.mpr ⟨hw₁, hw₂⟩))⟩

private theorem partialWordRel_of_ker_le (T : ι → OpenPartialHomeomorph X X)
    (hT : ∀ i, (T i).source.Nonempty) (B : ι → X → H) {K : Subgroup (FreeGroup ι)}
    (hker : K ≤ (partialWordGermHom T hT B).ker) {w₁ w₂ : List (ι × Bool)}
    (hmem : (FreeGroup.mk w₂)⁻¹ * FreeGroup.mk w₁ ∈ K) : PartialWordRel T B w₁ w₂ := by
  have hφ : partialWordGermHom T hT B (FreeGroup.mk w₁) =
      partialWordGermHom T hT B (FreeGroup.mk w₂) :=
    (MonoidHom.eq_iff _).mpr (hker hmem)
  rw [← partialWordGerm_eq_iff T hT, ← partialWordGermHom_mk, ← partialWordGermHom_mk, hφ]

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
    rw [SetLike.mem_coe, MonoidHom.mem_ker, Units.ext_iff, partialWordGermHom_mk, Units.val_one,
      ← partialWordGerm_nil T hT B, partialWordGerm_eq_iff]
    exact ⟨U, hUo, hUne, Set.subset_inter hUsub (by simp), fun x hx ↦ by
      simpa using hUeq x hx⟩
  · rw [← PresentedGroup.mk_eq_one_iff]
    exact (MonoidHom.eq_iff _).mp hw

private theorem partialWordGermHom_commute (T : ι → OpenPartialHomeomorph X X)
    (hT : ∀ i, (T i).source.Nonempty) (B : ι → X → H)
    (hloc : ∀ i j, ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧
      U ⊆ ((T i).trans (T j)).source ∩ ((T j).trans (T i)).source ∧
      ∀ x ∈ U, T j (T i x) = T i (T j x) ∧
        TransportSquare (B i x) (B j x) (B j (T i x)) (B i (T j x))) (i j : ι) :
    Commute (partialWordGermHom T hT B (FreeGroup.of i))
      (partialWordGermHom T hT B (FreeGroup.of j)) := by
  rw [Commute, SemiconjBy, Units.ext_iff, Units.val_mul, Units.val_mul, ← FreeGroup.mk_eq_of,
    ← FreeGroup.mk_eq_of, partialWordGermHom_mk, partialWordGermHom_mk, ← partialWordGerm_append,
    ← partialWordGerm_append, partialWordGerm_eq_iff]
  obtain ⟨U, hUo, hUne, hUsub, hUeq⟩ := hloc i j
  refine ⟨U, hUo, hUne, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hx' := hUsub hx
    simp only [List.cons_append, List.nil_append, pathOpenPartialHomeomorph_cons,
      pathOpenPartialHomeomorph_nil, OpenPartialHomeomorph.refl_trans, Bool.cond_true,
      Set.mem_inter_iff] at hx' ⊢
    exact ⟨hx'.2, hx'.1⟩
  · simp only [List.cons_append, List.nil_append, pathOpenPartialHomeomorph_cons,
      pathOpenPartialHomeomorph_nil, OpenPartialHomeomorph.refl_trans,
      OpenPartialHomeomorph.trans_apply, Bool.cond_true, partialWordTransport_cons,
      partialWordTransport_nil, OpenPartialHomeomorph.refl_apply, mul_one]
    exact ⟨(hUeq x hx).1.symm, (transportSquare_iff.mp (hUeq x hx).2).symm⟩

/-- On an irreducible space, commutation and the cocycle square on the whole overlap
`((T i).trans (T j)).source ∩ ((T j).trans (T i)).source` hold in particular on a nonempty open
subset of it, which is the local hypothesis of `exists_partialWordTransport_eq_of_expSumFinsupp`. -/
theorem exists_isOpen_subset_overlap_transportSquare (T : ι → OpenPartialHomeomorph X X)
    (hT : ∀ i, (T i).source.Nonempty) (B : ι → X → H)
    (hcomm : ∀ i j, ∀ x ∈ ((T i).trans (T j)).source ∩ ((T j).trans (T i)).source,
      T j (T i x) = T i (T j x))
    (hsq : ∀ i j, ∀ x ∈ ((T i).trans (T j)).source ∩ ((T j).trans (T i)).source,
      TransportSquare (B i x) (B j x) (B j (T i x)) (B i (T j x))) (i j : ι) :
    ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧
      U ⊆ ((T i).trans (T j)).source ∩ ((T j).trans (T i)).source ∧
      ∀ x ∈ U, T j (T i x) = T i (T j x) ∧
        TransportSquare (B i x) (B j x) (B j (T i x)) (B i (T j x)) := by
  have hne1 : ((T i).trans (T j)).source.Nonempty := by
    simpa using nonempty_pathOpenPartialHomeomorph_source T hT [(j, true), (i, true)]
  have hne2 : ((T j).trans (T i)).source.Nonempty := by
    simpa using nonempty_pathOpenPartialHomeomorph_source T hT [(i, true), (j, true)]
  exact ⟨_, ((T i).trans (T j)).open_source.inter ((T j).trans (T i)).open_source,
    nonempty_preirreducible_inter ((T i).trans (T j)).open_source
      ((T j).trans (T i)).open_source hne1 hne2,
    Set.Subset.rfl, fun x hx ↦ ⟨hcomm i j x hx, hsq i j x hx⟩⟩

omit [IrreducibleSpace X] in
private theorem source_nonempty_of_local_square (T : ι → OpenPartialHomeomorph X X)
    (B : ι → X → H)
    (hloc : ∀ i j, ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧
      U ⊆ ((T i).trans (T j)).source ∩ ((T j).trans (T i)).source ∧
      ∀ x ∈ U, T j (T i x) = T i (T j x) ∧
        TransportSquare (B i x) (B j x) (B j (T i x)) (B i (T j x)))
    (i : ι) : (T i).source.Nonempty := by
  obtain ⟨_, _, ⟨x, hx⟩, hsub, _⟩ := hloc i i
  exact ⟨x, (hsub hx).1.1⟩

/-- Under local pairwise commutation and the cocycle square on a nonempty open subset of each
overlap `((T i).trans (T j)).source ∩ ((T j).trans (T i)).source`, words with the same
displacement agree on a nonempty open domain. -/
theorem exists_partialWordTransport_eq_of_expSumFinsupp (T : ι → OpenPartialHomeomorph X X)
    (B : ι → X → H)
    (hloc : ∀ i j, ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧
      U ⊆ ((T i).trans (T j)).source ∩ ((T j).trans (T i)).source ∧
      ∀ x ∈ U, T j (T i x) = T i (T j x) ∧
        TransportSquare (B i x) (B j x) (B j (T i x)) (B i (T j x)))
    {w₁ w₂ : List (ι × Bool)}
    (hw : expSumFinsupp (FreeGroup.mk w₁) = expSumFinsupp (FreeGroup.mk w₂)) :
    ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧
      U ⊆ (pathOpenPartialHomeomorph T w₁).source ∩ (pathOpenPartialHomeomorph T w₂).source ∧
      ∀ x ∈ U, pathOpenPartialHomeomorph T w₁ x = pathOpenPartialHomeomorph T w₂ x ∧
        partialWordTransport T B w₁ x = partialWordTransport T B w₂ x :=
  have hT := source_nonempty_of_local_square T B hloc
  partialWordRel_of_ker_le T hT B
    (ker_expSumFinsupp.symm ▸
      (FreeGroup.commutator_le_ker_iff_commute (partialWordGermHom T hT B)).mpr
      (partialWordGermHom_commute T hT B hloc))
    ((MonoidHom.eq_iff _).mp hw)

/-- A finite family of path words admits a nonempty open common domain on which every pair with
equal displacement induces the same partial map and transport. -/
theorem exists_commonPathDomain_expSumFinsupp_eq (T : ι → OpenPartialHomeomorph X X)
    (B : ι → X → H)
    (hloc : ∀ i j, ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧
      U ⊆ ((T i).trans (T j)).source ∩ ((T j).trans (T i)).source ∧
      ∀ x ∈ U, T j (T i x) = T i (T j x) ∧
        TransportSquare (B i x) (B j x) (B j (T i x)) (B i (T j x)))
    (S : Finset (List (ι × Bool))) :
    ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧ U ⊆ commonPathDomain T S ∧
      ∀ w₁ ∈ S, ∀ w₂ ∈ S, expSumFinsupp (FreeGroup.mk w₁) = expSumFinsupp (FreeGroup.mk w₂) →
        ∀ x ∈ U,
        pathOpenPartialHomeomorph T w₁ x = pathOpenPartialHomeomorph T w₂ x ∧
          partialWordTransport T B w₁ x = partialWordTransport T B w₂ x :=
  exists_commonPathDomain_rel_inter T (source_nonempty_of_local_square T B hloc) B S
    (fun w₁ w₂ ↦ expSumFinsupp (FreeGroup.mk w₁) = expSumFinsupp (FreeGroup.mk w₂))
    fun _ _ _ _ hw ↦ exists_partialWordTransport_eq_of_expSumFinsupp T B hloc hw

end GermGroup

end TauCeti
