/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.MappingPath.Lift
public import TauCeti.Topology.Homotopy.MappingCylinder
public import TauCeti.Topology.Homotopy.Extension.NDRPair
import TauCeti.Topology.Homotopy.HurewiczFibration.RelativeLifting
import TauCeti.Topology.Homotopy.MappingPath.PathFibration

/-!
# Extending a boundary lift through a mapping-path fibre

Given a classifier `c : X → B`, a map `f : B → K` and a lift over `i : A → X`, glue the
composite `f ∘ c` to the reversed boundary nullhomotopy on the mapping cylinder of `i`.
The free end maps to `k`. Keeping it fixed models the pointed mapping-cone problem without
choosing a basepoint of `A` or `X`.

* `TauCeti.MappingPathFiber.Lift.homotopicRel_obstructionMap_iff` characterizes vanishing
  of this obstruction by extension up to homotopy through lifts.
* With a global reference lift, it suffices to extend the difference family of loops.
  `TauCeti.MappingPathFiber.Lift.homotopicRel_obstructionMap_difference` identifies the
  obstruction with the reversed family on the cylinder and the constant map on the base.
* For an NDR pair the boundary condition can be imposed exactly, without changing the
  global homotopy class of the lift.
-/

public section

open unitInterval ContinuousMap Topology.Homotopy

namespace TauCeti.MappingPathFiber.Lift

variable {X A B K : Type*} [TopologicalSpace X] [TopologicalSpace A]
  [TopologicalSpace B] [TopologicalSpace K] {f : C(B, K)} {k : K} {c : C(X, B)}

section Cylinder

open MappingCylinder

variable {i : C(A, X)}

/-- The relative obstruction on the mapping cylinder, with the boundary nullhomotopy
traversed from the free end towards the attaching locus. -/
noncomputable def obstructionMap (l : Lift f k (c.comp i)) : C(MappingCylinder i, K) :=
  MappingCylinder.lift (liftEquivHomotopy f k _ l).symm.toContinuousMap (f.comp c)
    fun a ↦ (liftEquivHomotopy f k _ l).symm.apply_one a

/-- The obstruction map as the gluing of the reversed nullhomotopy and the classifier
composite. -/
theorem obstructionMap_def (l : Lift f k (c.comp i)) :
    l.obstructionMap =
      MappingCylinder.lift (liftEquivHomotopy f k _ l).symm.toContinuousMap (f.comp c)
        (fun a ↦ (liftEquivHomotopy f k _ l).symm.apply_one a) := (rfl)

@[simp]
theorem obstructionMap_mkBase (l : Lift f k (c.comp i)) (x : X) :
    l.obstructionMap (mkBase i x) = f (c x) := by
  simp [obstructionMap_def]

@[simp]
theorem obstructionMap_mkCyl (l : Lift f k (c.comp i)) (t : I) (a : A) :
    l.obstructionMap (mkCyl i (t, a)) = l.path a (σ t) := by
  simp [obstructionMap_def, Homotopy.symm_apply]

-- Glue a family of boundary nullhomotopies to the moving map on X. The free end
-- stays at k even when the attaching values move.
private theorem homotopicRel_of_boundary (l : Lift f k (c.comp i))
    {g : C(MappingCylinder i, K)} (b : C(I × X, K))
    (T : Homotopy (b.comp ⟨fun p : I × A ↦ (p.1, i p.2), by fun_prop⟩) (const _ k))
    (hb₀ : ∀ x, b (0, x) = f (c x)) (hb₁ : ∀ x, b (1, x) = g (mkBase i x))
    (h₀ : ∀ t a, T (t, 0, a) = l.path a t)
    (h₁ : ∀ t a, T (t, 1, a) = g (mkCyl i (σ t, a))) :
    l.obstructionMap.HomotopicRel g (Set.range (incl i)) := by
  let F (s : I) : C(MappingCylinder i, K) :=
    MappingCylinder.lift ⟨fun p ↦ T (σ p.1, s, p.2), by fun_prop⟩
      ⟨fun x ↦ b (s, x), by fun_prop⟩ (fun a ↦ by simp)
  have hc (s t : I) (a : A) : F s (mkCyl i (t, a)) = T (σ t, s, a) := by simp [F]
  have hb (s : I) (x : X) : F s (mkBase i x) = b (s, x) := by simp [F]
  refine ⟨{ toFun p := F p.1 p.2
            continuous_toFun := ?_
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · rw [continuous_prod_iff]
    constructor
    · simp only [hc]
      fun_prop
    · simp only [hb]
      exact b.continuous
  · intro m
    induction m using MappingCylinder.ind with
    | cyl p => rcases p with ⟨t, a⟩; simp [hc, h₀]
    | base x => simp [hb, hb₀]
  · intro m
    induction m using MappingCylinder.ind with
    | cyl p => rcases p with ⟨t, a⟩; simp [hc, h₁]
    | base x => simp [hb, hb₁]
  · rintro s _ ⟨a, rfl⟩
    simp [incl_apply, hc]

/-- A homotopy of boundary lifts induces a homotopy of obstruction maps fixing the free end. -/
theorem Homotopic.obstructionMap {l l' : Lift f k (c.comp i)} (h : l.Homotopic l') :
    l.obstructionMap.HomotopicRel l'.obstructionMap (Set.range (incl i)) := by
  obtain ⟨H, h₀, h₁⟩ := Homotopy.homotopic_iff_exists.mp (homotopic_iff.mp h)
  -- The source of H and the restriction of (f.comp c).comp .snd both send (t, a) to f (c (i a)).
  exact l.homotopicRel_of_boundary ((f.comp c).comp .snd) H (by simp) (by simp)
    (fun t a ↦ (h₀ t a).trans (liftEquivHomotopy_apply l t a))
    (fun t a ↦ (h₁ t a).trans (by simp))

-- Shrink the remaining part of a global nullhomotopy as its starting value moves.
private def tailHomotopy (L : Lift f k c) (i : C(A, X)) :
    Homotopy ((liftEquivHomotopy f k c L).toContinuousMap.comp
      ⟨fun p : I × A ↦ (p.1, i p.2), by fun_prop⟩) (const _ k) where
  toFun p := liftEquivHomotopy f k c L (max p.2.1 p.1, i p.2.2)
  continuous_toFun := (liftEquivHomotopy f k c L).continuous.comp (by fun_prop)
  map_zero_left := fun p ↦ by simp
  map_one_left := fun p ↦ by simp [max_eq_right unitInterval.le_one']

private theorem tailHomotopy_apply (L : Lift f k c) (i : C(A, X)) (t s : I) (a : A) :
    L.tailHomotopy i (t, s, a) = L.path (i a) (max s t) :=
  liftEquivHomotopy_apply L _ _

/-- A global lift contracts its obstruction relative to the free end. -/
theorem homotopicRel_obstructionMap_comp (L : Lift f k c) (i : C(A, X)) :
    (L.comp i).obstructionMap.HomotopicRel (const _ k) (Set.range (incl i)) := by
  refine (L.comp i).homotopicRel_of_boundary _ (L.tailHomotopy i) (by simp) (by simp) ?_ ?_
  · intro t a
    simp [tailHomotopy_apply]
  · intro t a
    simp [tailHomotopy_apply, max_eq_left unitInterval.le_one']

/-- A relative contraction of the obstruction supplies a global lift whose restriction
is homotopic to the prescribed lift through lifts. -/
private theorem exists_homotopic_comp_of_homotopicRel_obstructionMap (l : Lift f k (c.comp i))
    (h : l.obstructionMap.HomotopicRel (const _ k) (Set.range (incl i))) :
    ∃ L : Lift f k c, (L.comp i).Homotopic l := by
  obtain ⟨H⟩ := h
  let G : Homotopy (f.comp c) (const X k) :=
    { toFun p := H (p.1, mkBase i p.2)
      map_zero_left := fun x ↦ by simp
      map_one_left := fun x ↦ by simp }
  refine ⟨(liftEquivHomotopy f k c).symm G, homotopic_iff.mpr ?_⟩
  rw [liftEquivHomotopy_comp, Equiv.apply_symm_apply]
  let D : Homotopy ((mkBase i).comp i) (incl i) :=
    { toFun p := mkCyl i (σ p.1, p.2)
      map_zero_left := fun a ↦ by simp
      map_one_left := fun a ↦ by simp [incl_apply] }
  have hD (t : I) (a : A) : D (t, a) = mkCyl i (σ t, a) := rfl
  have hb : l.obstructionMap.comp ((mkBase i).comp i) = (f.comp c).comp i :=
    ContinuousMap.ext fun a ↦ l.obstructionMap_mkBase (i a)
  have he : l.obstructionMap.comp (incl i) = const A k :=
    ContinuousMap.ext fun a ↦ by simp [incl_apply]
  have hc : ((Homotopy.refl l.obstructionMap).comp D).cast hb he =
      liftEquivHomotopy f k _ l := by
    apply Homotopy.ext
    rintro ⟨t, a⟩
    simp [hD]
  have hf : (H.toHomotopy.compContinuousMap (incl i)).cast he (const_comp k (incl i)) =
      Homotopy.refl (const A k) := by
    apply Homotopy.ext
    intro p
    rw [Homotopy.cast_apply, Homotopy.compContinuousMap_apply, Homotopy.refl_apply]
    exact H.eq_snd p.1 ⟨p.2, rfl⟩
  -- Casts preserve the tracks. The other two edges restrict G and the constant map.
  have hs : (((Homotopy.refl l.obstructionMap).comp D).cast hb he |>.trans
      ((H.toHomotopy.compContinuousMap (incl i)).cast he (const_comp k (incl i)))).Homotopic
      ((G.compContinuousMap i).trans (Homotopy.refl (const A k))) :=
    (Homotopy.Homotopic.comp_trans_compContinuousMap H.toHomotopy D).cast hb rfl
  rw [hc, hf] at hs
  exact (Homotopy.Homotopic.trans_refl _).symm.trans
    (hs.symm.trans (Homotopy.Homotopic.trans_refl _))

/-- The obstruction vanishes precisely when the boundary lift extends up to homotopy
over the boundary classifier. No cofibration hypothesis is needed. -/
theorem homotopicRel_obstructionMap_iff (l : Lift f k (c.comp i)) :
    l.obstructionMap.HomotopicRel (const _ k) (Set.range (incl i)) ↔
      ∃ L : Lift f k c, (L.comp i).Homotopic l := by
  refine ⟨l.exists_homotopic_comp_of_homotopicRel_obstructionMap, ?_⟩
  rintro ⟨L, h⟩
  exact h.obstructionMap.symm.trans (L.homotopicRel_obstructionMap_comp i)

-- Contract the reference while retaining the appended loop. At the end the
-- reference has become the constant path, which still occupies half the interval.
private theorem homotopicRel_appendLoops (L : Lift f k c) (i : C(A, X)) (α : C(A, Ω K k)) :
    ((L.comp i).appendLoops α).obstructionMap.HomotopicRel
      (obstructionMap (c := ContinuousMap.id X) (i := i)
        ((liftEquivHomotopy (const X k) k _).symm
          ((Homotopy.refl (const A k)).trans (Homotopy.evalAtEquiv.symm α))))
      (Set.range (incl i)) := by
  let T := (L.tailHomotopy i).trans (Homotopy.evalAtEquiv.symm (α.comp (.snd : C(I × A, A))))
  refine homotopicRel_of_boundary _ _ T (by simp) (by simp) ?_ ?_
  · intro t a
    simp only [T, Homotopy.trans_apply, tailHomotopy_apply, Homotopy.evalAtEquiv_symm_apply,
      comp_apply, snd_apply, path_appendLoops, path_comp, Path.trans_apply]
    split <;> simp
  · intro t a
    -- The constant map on X composed with id and i reduces to the constant map on A.
    erw [obstructionMap_mkCyl, symm_symm, path_liftEquivHomotopy_symm, Homotopy.evalAt_apply]
    refine Eq.trans ?_ (Homotopy.trans_apply (Homotopy.refl (const A k))
      (Homotopy.evalAtEquiv.symm α) (t, a)).symm
    simp only [T, Homotopy.trans_apply, tailHomotopy_apply, Homotopy.evalAtEquiv_symm_apply,
      comp_apply, snd_apply]
    split <;> simp [max_eq_left unitInterval.le_one']

/-- **Sign of the relative obstruction.** Given a reference lift on the whole space,
the obstruction is homotopic relative to the free end to a map constant on the base
whose cylinder tracks are the *reverses* of the differences from the reference.
Thus it represents the negative loop direction before passing to cohomology. -/
theorem homotopicRel_obstructionMap_difference (L : Lift f k c) (l : Lift f k (c.comp i)) :
    l.obstructionMap.HomotopicRel
      (MappingCylinder.lift
        (Homotopy.evalAtEquiv.symm ((L.comp i).difference l)).symm.toContinuousMap
        (const X k) (fun a ↦ by simp)) (Set.range (incl i)) := by
  let α := (L.comp i).difference l
  let E := liftEquivHomotopy (const X k) k ((ContinuousMap.id X).comp i)
  let F := Homotopy.evalAtEquiv.symm α
  have h : (E.symm ((Homotopy.refl (const A k)).trans F)).Homotopic (E.symm F) := by
    -- E uses the composite constant map, whereas F has endpoints given by const A k.
    unfold E
    erw [homotopic_iff, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact Homotopy.Homotopic.refl_trans F
  refine (homotopic_appendLoops_difference (L.comp i) l).obstructionMap.symm.trans
    ((L.homotopicRel_appendLoops i α).trans (h.obstructionMap.trans ?_))
  have he : (obstructionMap (i := i) (c := ContinuousMap.id X) (E.symm F)) =
      MappingCylinder.lift F.symm.toContinuousMap (const X k) (fun a ↦ by simp) := by
    rw [obstructionMap_def]
    -- Composing const X k with id X or with (id X).comp i reduces to const X k or const A k.
    exact congrArg (fun P : Homotopy (const A k) (const A k) ↦
      MappingCylinder.lift (f := i) P.symm.toContinuousMap (const X k) (fun a ↦ by simp))
      (E.apply_symm_apply F)
  rw [he]
  exact HomotopicRel.refl _

end Cylinder

section Pair

variable {S : Set X}

/-- For an NDR pair, a global lift matching the boundary up to homotopy through lifts
can be deformed through lifts to match it exactly. -/
theorem exists_comp_eq_of_homotopic (L : Lift f k c) (N : NDRPair S)
    {l : Lift f k (c.comp (subtypeVal S))} (h : (L.comp (subtypeVal S)).Homotopic l) :
    ∃ L' : Lift f k c, L.Homotopic L' ∧ L'.comp (subtypeVal S) = l := by
  obtain ⟨H⟩ := homotopic_def.mp h
  obtain ⟨G, hG, h₀, hS⟩ := (isHurewiczFibration_proj f k).exists_lift_of_ndrPair N L.val
    (c.comp .snd) (fun x ↦ by simp) H.toContinuousMap
    (fun t a ↦ DFunLike.congr_fun (H.prop t) a) (fun a ↦ by simp)
  have hp (t : I) (x : X) : proj f k (G (t, x)) = c x := congrFun hG (t, x)
  let L' : Lift f k c :=
    ⟨⟨fun x ↦ G (1, x), by fun_prop⟩, ContinuousMap.ext (hp 1)⟩
  refine ⟨L', homotopic_def.mpr ⟨{
    toContinuousMap := G
    map_zero_left := h₀
    map_one_left := fun x ↦ rfl
    prop' := fun t ↦ ContinuousMap.ext (hp t) }⟩, ?_⟩
  apply Subtype.ext
  rw [val_comp]
  exact ContinuousMap.ext fun a ↦ (hS 1 a).trans (H.apply_one a)

/-- On an NDR pair, relative nullhomotopy of the obstruction is equivalent to strict
extension of the prescribed boundary lift. -/
theorem homotopicRel_obstructionMap_iff_exists_comp_eq (N : NDRPair S)
    (l : Lift f k (c.comp (subtypeVal S))) :
    l.obstructionMap.HomotopicRel (const _ k) (Set.range (MappingCylinder.incl (subtypeVal S))) ↔
      ∃ L : Lift f k c, L.comp (subtypeVal S) = l := by
  rw [homotopicRel_obstructionMap_iff]
  constructor
  · rintro ⟨L, h⟩
    obtain ⟨L', -, h'⟩ := L.exists_comp_eq_of_homotopic N h
    exact ⟨L', h'⟩
  · rintro ⟨L, rfl⟩
    exact ⟨L, Homotopic.refl _⟩

/-- For an NDR pair and a fixed global reference, extension of the boundary lift and
extension of its difference loop family are equivalent even with exact restrictions. -/
theorem exists_comp_eq_iff_difference (L : Lift f k c) (N : NDRPair S)
    (l : Lift f k (c.comp (subtypeVal S))) :
    (∃ L' : Lift f k c, L'.comp (subtypeVal S) = l) ↔
      ∃ α : C(X, Ω K k), α.restrict S = (L.comp (subtypeVal S)).difference l := by
  constructor
  · rintro ⟨L', rfl⟩
    refine ⟨L.difference L', ?_⟩
    rw [difference_comp]
    ext a : 1
    simp
  · rintro ⟨α, h⟩
    rw [← homotopicRel_obstructionMap_iff_exists_comp_eq N, homotopicRel_obstructionMap_iff,
      L.exists_homotopic_comp_iff_difference]
    -- Restriction is composition with the subtype inclusion.
    exact ⟨α, by rw [← h]; exact ContinuousMap.Homotopic.refl _⟩

end Pair

end TauCeti.MappingPathFiber.Lift
