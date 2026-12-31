/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Species.LabeledGraph

/-!
# Sink sequences and branch bounds

Closure up to sign under pulling back across sinks gives an upper bound on the
branch system. A sink-admissible list also gives a lower bound by pulling back the
simple vector at each step through the preceding reflections. To recognize a word
acting by negation over every commutative ring, it suffices to check its action on
the integral coordinate vectors.

The signed argument generalizes the two-vertex reconstruction in
`TauCeti.RepresentationTheory.Species.RankTwo.Graph` to arbitrary labeled graphs.

## Reference

P. Dowbor, C. M. Ringel and D. Simson, *Hereditary artinian rings of finite representation
type*, LNM 832 (1980), §3, pp. 236–237.
-/

public section

namespace TauCeti.DimensionSequence.LabeledGraph

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- Test admissibility by reading the current labels at successive vertices. -/
instance decidableIsSinkAdmissible (G : LabeledGraph V) :
    (l : List V) → Decidable (Quiver.IsSinkAdmissible G.toQuiver l)
  | [] => isTrue (Quiver.isSinkAdmissible_nil _)
  | i :: l =>
    letI := (G.reflectAt i).decidableIsSinkAdmissible l
    decidable_of_iff ((∀ j, G.label i j = [0, 0]) ∧
        Quiver.IsSinkAdmissible (G.reflectAt i).toQuiver l)
      (by rw [Quiver.isSinkAdmissible_cons, G.isSink_iff, toQuiver_reflectAt])

section Scalars

variable (G : LabeledGraph V) {R S : Type*} [CommRing R] [CommRing S]

/-- A ring homomorphism applied to the coordinates commutes with a labeled reflection. -/
theorem reflection_comp (f : R →+* S) (i : V) (x : V → R) :
    G.reflection i (f ∘ x) = f ∘ G.reflection i x := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [reflection_apply_self]
  · simp [hj]

/-- Changing the coefficient ring commutes with a sequence of labeled reflections. -/
theorem reflectionList_comp (f : R →+* S) (l : List V) (x : V → R) :
    G.reflectionList l (f ∘ x) = f ∘ G.reflectionList l x := by
  induction l generalizing G x with
  | nil => simp
  | cons i l ih => simp only [reflectionList_cons, LinearEquiv.trans_apply, reflection_comp, ih]

/-- Negating the integral simple vectors suffices to negate every vector over
every commutative ring. -/
theorem reflectionList_eq_neg_of_single {l : List V}
    (h : ∀ i, G.reflectionList l (Pi.single i (1 : ℤ)) = -(Pi.single i 1)) (x : V → R) :
    G.reflectionList l x = -x := by
  have he : (G.reflectionList (R := R) l).toLinearMap = -LinearMap.id := by
    refine (Pi.basisFun R V).ext fun i => ?_
    have hs : (Int.castRingHom R) ∘ (Pi.single i (1 : ℤ)) = Pi.single i 1 := by
      funext j
      by_cases hji : j = i <;> simp [hji]
    have hi := G.reflectionList_comp (Int.castRingHom R) l (Pi.single i 1)
    rw [hs, h] at hi
    simp only [Pi.basisFun_apply, LinearEquiv.coe_toLinearMap, LinearMap.neg_apply,
      LinearMap.id_apply]
    rw [hi, ← hs]
    funext j
    simp
  exact LinearMap.congr_fun he x

end Scalars

section Bounds

variable {S : Type*} (G : S → LabeledGraph V) (B : S → Set (V → ℤ))
  (hsingle : ∀ s i, Pi.single i 1 ∈ B s)
  (hpull : ∀ s i, @Quiver.IsSink V (G s).toQuiver i →
    ∃ t, (G s).reflectAt i = G t ∧
      ∀ x ∈ B t, (G s).reflection i x ∈ B s ∨ -((G s).reflection i x) ∈ B s)

include hsingle hpull

/-- If the candidate sets contain the simples and are closed up to sign under pulling back
across sinks, any vector sent to a simple by an admissible list belongs up to sign to the
initial set. Neither the candidates nor any of the intermediate vectors need be nonnegative. -/
theorem mem_or_neg_mem_of_reflectionList_eq_single (s : S) {l : List V} {j : V} {x : V → ℤ}
    (hl : Quiver.IsSinkAdmissible (G s).toQuiver l)
    (hj : (G s).reflectionList l x = Pi.single j 1) : x ∈ B s ∨ -x ∈ B s := by
  induction l generalizing s x with
  | nil =>
    simp only [reflectionList_nil, LinearEquiv.refl_apply] at hj
    exact Or.inl (hj.symm ▸ hsingle s j)
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := Quiver.isSinkAdmissible_cons.mp hl
    obtain ⟨t, ht, hB⟩ := hpull s i hi
    rw [← toQuiver_reflectAt, ht] at hl
    rw [reflectionList_cons, LinearEquiv.trans_apply, ht] at hj
    have hinv : (G s).reflection i ((G s).reflection i x) = x :=
      Module.involutive_reflection ((G s).coroot_single i) x
    rcases ih t hl hj with hy | hy
    · simpa only [hinv] using hB _ hy
    · simpa only [map_neg, hinv, neg_neg, or_comm] using hB _ hy

/-- The signed bound gives an upper bound on the branch system whenever the candidate set
at the initial graph is nonnegative. -/
theorem branchSystem_subset_of_reflection (s : S)
    (hnonneg : ∀ x ∈ B s, 0 ≤ x) : (G s).branchSystem ⊆ B s := by
  intro x hx
  obtain ⟨hn, l, hl, j, hj⟩ := (G s).mem_branchSystem_iff.mp hx
  rcases mem_or_neg_mem_of_reflectionList_eq_single G B hsingle hpull s hl hj with h | h
  · exact h
  · have hzero : x = 0 := le_antisymm (neg_nonneg.mp (hnonneg (-x) h)) hn
    simpa only [hzero, neg_zero] using h

end Bounds

/-- Pull back the simple vector at each vertex in the list through the reflections before
that vertex, using the labels at each step. -/
@[expose] def pullbacks (G : LabeledGraph V) : List V → List (V → ℤ)
  | [] => []
  | i :: l => Pi.single i 1 :: ((G.reflectAt i).pullbacks l).map (G.reflection i)

variable (G : LabeledGraph V)

@[simp] theorem pullbacks_nil : G.pullbacks [] = [] := (rfl)

@[simp] theorem pullbacks_cons (i : V) (l : List V) :
    G.pullbacks (i :: l) = Pi.single i 1 :: ((G.reflectAt i).pullbacks l).map (G.reflection i) :=
  (rfl)

@[simp] theorem length_pullbacks (l : List V) : (G.pullbacks l).length = l.length := by
  induction l generalizing G with
  | nil => simp
  | cons i l ih => simp [ih]

/-- The pullbacks are exactly the vectors sent by a proper prefix to the simple at the
next vertex of the list. No admissibility or positivity is required. -/
theorem mem_pullbacks_iff {l : List V} {x : V → ℤ} :
    x ∈ G.pullbacks l ↔ ∃ p i t, l = p ++ i :: t ∧ G.reflectionList p x = Pi.single i 1 := by
  induction l generalizing G x with
  | nil => simp
  | cons i l ih =>
    have hinv (y : V → ℤ) : G.reflection i (G.reflection i y) = y :=
      Module.involutive_reflection (G.coroot_single i) y
    rw [pullbacks_cons, List.mem_cons, List.mem_map]
    constructor
    · rintro (rfl | ⟨y, hy, rfl⟩)
      · exact ⟨[], i, l, rfl, by simp⟩
      obtain ⟨p, j, t, rfl, hj⟩ := (ih _).mp hy
      refine ⟨i :: p, j, t, rfl, ?_⟩
      rw [reflectionList_cons, LinearEquiv.trans_apply, hinv, hj]
    · rintro ⟨_ | ⟨k, p⟩, j, t, he, hj⟩
      · obtain ⟨rfl, rfl⟩ := List.cons.inj he
        exact Or.inl (by simpa using hj)
      · obtain ⟨rfl, rfl⟩ := List.cons.inj he
        rw [reflectionList_cons, LinearEquiv.trans_apply] at hj
        exact Or.inr ⟨_, (ih _).mpr ⟨p, j, t, rfl, hj⟩, hinv x⟩

/-- Each nonnegative pullback along a sink-admissible list is a branch, witnessed by the
prefix before the corresponding sink. -/
theorem mem_branchSystem_of_mem_pullbacks {l : List V} {x : V → ℤ}
    (hl : Quiver.IsSinkAdmissible G.toQuiver l) (hx : x ∈ G.pullbacks l) (hn : 0 ≤ x) :
    x ∈ G.branchSystem := by
  obtain ⟨p, i, t, rfl, hi⟩ := G.mem_pullbacks_iff.mp hx
  exact G.mem_branchSystem_iff.mpr ⟨hn, p, (Quiver.isSinkAdmissible_append.mp hl).1, i, hi⟩

end TauCeti.DimensionSequence.LabeledGraph
