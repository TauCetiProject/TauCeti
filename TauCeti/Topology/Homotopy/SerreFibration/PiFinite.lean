/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.PiFinite.Basic
public import TauCeti.Topology.Homotopy.SerreFibration.TotalSpace
import TauCeti.Topology.PathComponent
import Mathlib.GroupTheory.Index

/-!
# π-finiteness in a Serre fibration

Over a π-finite base, the total space is π-finite exactly when each fibre is.
The bound for a fibre of a map from an `m`-finite space to an `n`-finite space
is `max m (n - 1)`, accounting for the boundary map in the exact homotopy sequence.

We use the exact sequence from `TauCeti.Topology.Homotopy.SerreFibration.Exact`
(Hatcher, *Algebraic Topology*, Theorem 4.41). At the pointed-set end, the components
of a fibre lying in any one component of the total space form a single monodromy orbit.
No connectedness or surjectivity assumption on the fibration is required.
-/

public section

open CategoryTheory Set
open scoped Topology Topology.Homotopy

universe u

namespace TauCeti.TopCat

variable {E B : TopCat.{u}} {p : E ⟶ B} {b : B} {N : Type*}

/-- The total space of a Serre fibration has finitely many path components if the base
and every fibre do. -/
theorem finite_zerothHomotopy_of_mem_serreFibrations (hp : serreFibrations p)
    (hB : Finite (ZerothHomotopy B)) (hF : ∀ b, Finite (ZerothHomotopy (p.fiber b))) :
    Finite (ZerothHomotopy E) := by
  let q : ZerothHomotopy E → ZerothHomotopy B :=
    ZerothHomotopy.lift (fun x ↦ .mk (p x))
      fun _ _ γ ↦ ZerothHomotopy.sound (γ.map p.hom.continuous)
  refine finite_univ_iff.mp (Finite.of_finite_fibers q (toFinite _) ?_)
  rintro _ ⟨c, -, rfl⟩
  obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective c
  let i : ZerothHomotopy (p.fiber (p x)) → ZerothHomotopy E :=
    ZerothHomotopy.lift (fun e ↦ .mk e.val)
      fun _ _ γ ↦ ZerothHomotopy.sound (γ.map continuous_subtypeVal)
  have := hF (p x)
  refine (finite_range i).subset ?_
  rintro c ⟨-, hc⟩
  obtain ⟨y, rfl⟩ := ZerothHomotopy.mk_surjective c
  have heq := mem_singleton_iff.mp hc
  simp only [q, ZerothHomotopy.lift_mk] at heq
  have hpI := hasHomotopyLiftingProperty_unitInterval_of_mem_serreFibrations hp
  obtain ⟨z, hz⟩ := hpI.exists_joined_of_joined (ZerothHomotopy.mk_eq_mk_iff.mp heq)
  exact ⟨.mk z, ZerothHomotopy.sound hz.somePath⟩

/-- The fibre has finitely many components if the total space does and the fundamental
group of the base at the given point is finite. -/
theorem finite_zerothHomotopy_fiber_of_mem_serreFibrations (hp : serreFibrations p)
    (hE : Finite (ZerothHomotopy E)) (hB : Finite (π_ 1 B b)) :
    Finite (ZerothHomotopy (p.fiber b)) := by
  let i : ZerothHomotopy (p.fiber b) → ZerothHomotopy E :=
    ZerothHomotopy.lift (fun e ↦ .mk e.val)
      fun _ _ γ ↦ ZerothHomotopy.sound (γ.map continuous_subtypeVal)
  refine finite_univ_iff.mp (Finite.of_finite_fibers i (toFinite _) ?_)
  rintro _ ⟨c, -, rfl⟩
  obtain ⟨e, rfl⟩ := ZerothHomotopy.mk_surjective c
  have : Finite (HomotopyGroup (Option (Fin 0)) B b) :=
    (HomotopyGroup.congrEquiv (finSuccEquiv 0)).finite_iff.mp hB
  refine (finite_range (HomotopyGroup.pi0EquivZerothHomotopy ∘
    fibrationBoundary hp e (N := Fin 0))).subset ?_
  rintro c ⟨-, hc⟩
  obtain ⟨y, rfl⟩ := ZerothHomotopy.mk_surjective c
  have heq := mem_singleton_iff.mp hc
  simp only [i, ZerothHomotopy.lift_mk] at heq
  have hj := ZerothHomotopy.mk_eq_mk_iff.mp heq.symm
  obtain ⟨a, ha⟩ := (joined_iff_mem_range_fibrationBoundary hp y).mp hj
  exact ⟨a, by rw [Function.comp_apply, ha, HomotopyGroup.pi0EquivZerothHomotopy_mk,
    genLoopHomeoOfIsEmpty_symm_apply]⟩

private theorem finite_homotopyGroup_of_exact {X Y A : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {x : X} {y : Y} [Nonempty N] [Finite A]
    [Finite (HomotopyGroup N Y y)] (g : A → HomotopyGroup N X x) (f : C(X, Y)) (hf : f x = y)
    (hex : ∀ a, HomotopyGroup.map f hf a = (⟦GenLoop.const⟧ : HomotopyGroup N Y y) →
      a ∈ range g) : Finite (HomotopyGroup N X x) := by
  classical
  let φ := HomotopyGroup.mapHom (N := N) f hf
  refine φ.finite_iff_finite_ker_range.mpr ⟨finite_coe_iff.mpr ((finite_range g).subset ?_),
    inferInstance⟩
  intro a ha
  apply hex
  simpa only [φ, HomotopyGroup.mapHom_apply, HomotopyGroup.one_def] using
    (MonoidHom.mem_ker.mp ha : φ a = 1)

/-- In positive degrees finiteness of the homotopy groups of the base and fibre
implies finiteness in the total space. -/
theorem finite_homotopyGroup_of_mem_serreFibrations (hp : serreFibrations p)
    (e : p.fiber b) [Nonempty N] (hB : Finite (HomotopyGroup N B b))
    (hF : Finite (HomotopyGroup N (p.fiber b) e)) : Finite (HomotopyGroup N E e.val) := by
  classical
  rcases finite_or_infinite N with hN | hN
  case inr => infer_instance
  exact finite_homotopyGroup_of_exact
    (HomotopyGroup.map (N := N) (p.fiberι b).hom (TopCat.Hom.fiberι_apply p b e))
    p.hom (mem_singleton_iff.mp e.property) fun _ ↦ (mem_range_homotopyGroupMap_fiberι_iff hp).mpr

/-- Finiteness on both sides of the fibre term of the exact homotopy sequence implies
finiteness of that term, including in degree zero. -/
theorem finite_homotopyGroup_fiber_of_mem_serreFibrations (hp : serreFibrations p)
    (e : p.fiber b) (hE : Finite (HomotopyGroup N E e.val))
    (hB : Finite (HomotopyGroup (Option N) B b)) :
    Finite (HomotopyGroup N (p.fiber b) e) := by
  classical
  rcases finite_or_infinite N with hN | hN
  case inr => infer_instance
  rcases isEmpty_or_nonempty N with h | h
  · have h₀ := (homotopyGroupEquivZerothHomotopyOfIsEmpty N e.val).finite_iff.mp hE
    have h₁ := (homotopyGroupEquivFundamentalGroupOfUnique (Option N)).finite_iff.mp hB
    exact (homotopyGroupEquivZerothHomotopyOfIsEmpty N e).finite_iff.mpr
      (finite_zerothHomotopy_fiber_of_mem_serreFibrations hp h₀
        (HomotopyGroup.pi1EquivFundamentalGroup.finite_iff.mpr h₁))
  exact finite_homotopyGroup_of_exact (fibrationBoundary hp e (N := N)) (p.fiberι b).hom
    (TopCat.Hom.fiberι_apply p b e) fun _ ↦ (mem_range_fibrationBoundary_iff hp).mpr

variable {m n : ℤ}

/-- A fibre of a Serre fibration from an `m`-finite space to an `n`-finite space
is `max m (n - 1)`-finite. -/
theorem isPiFiniteOfLevel_fiber_of_mem_serreFibrations (hp : serreFibrations p)
    (hE : IsPiFiniteOfLevel m E) (hB : IsPiFiniteOfLevel n B) (b : B) :
    IsPiFiniteOfLevel (max m (n - 1)) (p.fiber b) where
  nonempty h := by
    obtain ⟨x⟩ := hE.nonempty (by omega)
    have := (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero b).mpr
      (hB.subsingleton b 0 (by omega))
    exact nonempty_fiber_of_mem_serreFibrations hp (PathConnectedSpace.joined (p x) b)
  finite e k :=
    finite_homotopyGroup_fiber_of_mem_serreFibrations hp e (hE.finite e.val k)
      ((HomotopyGroup.congrEquiv (finSuccEquiv k)).finite_iff.mp (hB.finite b (k + 1)))
  subsingleton e k hk := by
    have := hE.subsingleton e.val k (by omega)
    have := (HomotopyGroup.congrEquiv (finSuccEquiv k)).subsingleton_congr.mp
      (hB.subsingleton b (k + 1) (by omega))
    exact (surjective_fibrationBoundary_of_subsingleton hp (e := e)).subsingleton

/-- Over a π-finite base the total space is π-finite exactly when all fibres are.
The fibre bounds may vary from point to point. -/
theorem isPiFinite_iff_of_mem_serreFibrations (hp : serreFibrations p) (hB : IsPiFinite B) :
    IsPiFinite E ↔ ∀ b, IsPiFinite (p.fiber b) := by
  constructor
  · intro hE b
    obtain ⟨m, hm⟩ := isPiFinite_iff_exists_level.mp hE
    obtain ⟨n, hn⟩ := isPiFinite_iff_exists_level.mp hB
    exact (isPiFiniteOfLevel_fiber_of_mem_serreFibrations hp hm hn b).isPiFinite
  intro hF
  refine isPiFinite_iff.mpr ⟨finite_zerothHomotopy_of_mem_serreFibrations hp
    hB.finite_zerothHomotopy (fun b ↦ (hF b).finite_zerothHomotopy),
    ?_, fun x ↦ ?_⟩
  · intro x k
    exact finite_homotopyGroup_of_mem_serreFibrations hp (⟨x, rfl⟩ : p.fiber (p x))
      (hB.finite (p x) (k + 1)) ((hF (p x)).finite _ _)
  obtain ⟨m, hm⟩ := isPiFinite_iff_exists_level.mp (hF (p x))
  obtain ⟨n, hn⟩ := isPiFinite_iff_exists_level.mp hB
  refine ⟨(max m n).toNat, fun k hk ↦ ?_⟩
  exact subsingleton_homotopyGroup_of_mem_serreFibrations hp (⟨x, rfl⟩ : p.fiber (p x))
    (hn.subsingleton _ k (by omega)) (hm.subsingleton _ k (by omega))

/-- Over an `m`-finite base the total space is `m`-finite exactly when all fibres are. -/
theorem isPiFiniteOfLevel_iff_of_mem_serreFibrations (hp : serreFibrations p)
    (hB : IsPiFiniteOfLevel m B) :
    IsPiFiniteOfLevel m E ↔ ∀ b, IsPiFiniteOfLevel m (p.fiber b) := by
  refine ⟨fun hE b ↦ (isPiFiniteOfLevel_fiber_of_mem_serreFibrations hp hE hB b).mono
    (by omega), fun hF ↦ ?_⟩
  have hE := (isPiFinite_iff_of_mem_serreFibrations hp hB.isPiFinite).mpr
    fun b ↦ (hF b).isPiFinite
  refine ⟨?_, hE.finite,
    fun x k hk ↦ ?_⟩
  · intro hm
    obtain ⟨b⟩ := hB.nonempty hm
    exact ((hF b).nonempty hm).map Subtype.val
  · exact subsingleton_homotopyGroup_of_mem_serreFibrations hp (⟨x, rfl⟩ : p.fiber (p x))
      (hB.subsingleton _ k hk) ((hF (p x)).subsingleton _ k hk)

end TauCeti.TopCat
