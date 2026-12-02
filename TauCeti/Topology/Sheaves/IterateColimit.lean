/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
public import Mathlib.Algebra.Category.Ring.Limits
public import TauCeti.Algebra.Category.Ring.IterateColimit

/-!
# Iterate colimits of sheaves of rings over finite covers

Let `F` be a presheaf of commutative rings on a topological space `X` and `φ : F ⟶ F` an
endomorphism. Taking the iterate colimit `F(U) →φ F(U) →φ ⋯` (`RingHom.IterateColimit`) over
every open `U` gives the presheaf `CategoryTheory.Functor.iterateColimit F φ`, the colimit of the
sequence `F →φ F →φ ⋯` in presheaves.

This presheaf is in general not a sheaf when `F` is: a section over a cover by infinitely many
opens may need unboundedly many applications of `φ` to glue. Over a *finite* cover, however, only
finitely many stages and finitely many identifications are involved, so when `F` is a sheaf the
iterate colimit presheaf satisfies the sheaf condition for finite covers: sections agreeing on the
members of a finite cover agree (`TopCat.Presheaf.iterateColimit_eq_of_locally_eq`), and
compatible sections on the members of a finite cover glue
(`TopCat.Presheaf.exists_iterateColimit_gluing`). On a scheme, whose affine opens are
quasi-compact, this shows that the iterate colimit presheaf is a sheaf on the affine opens.

## Main results

* `TopCat.Presheaf.iterateColimit_eq_of_locally_eq`: sections of the iterate colimit presheaf of a
  sheaf that agree on the members of a finite cover agree.
* `TopCat.Presheaf.exists_iterateColimit_gluing`: compatible sections of the iterate colimit
  presheaf of a sheaf on the members of a finite cover glue.
-/

public noncomputable section

open CategoryTheory Opposite TopologicalSpace

universe u

namespace TopCat.Presheaf

variable {X : TopCat.{u}} {F : X.Presheaf CommRingCat.{u}} {φ : F ⟶ F}

section FiniteCover

variable (hF : F.IsSheaf)
include hF

open RingHom.IterateColimit

omit hF in
/-- Applying `φ` commutes with restriction, also after iterating. -/
private theorem map_iterate {U V : (Opens X)ᵒᵖ} (i : U ⟶ V) (k : ℕ) (x : ToType (F.obj U)) :
    F.map i ((φ.app U).hom^[k] x) = (φ.app V).hom^[k] (F.map i x) :=
  ((Functor.semiconj_map_app F φ i).iterate_right k) x

omit hF in
/-- Restrictions that agree after `k` applications of `φ` agree after any `N ≥ k` applications of
`φ` before restricting. -/
private theorem map_iterate_eq_of_le {U U' V : (Opens X)ᵒᵖ} (i : U ⟶ V) (j : U' ⟶ V)
    {x : ToType (F.obj U)} {y : ToType (F.obj U')} {k N : ℕ} (hkN : k ≤ N)
    (h : (φ.app V).hom^[k] (F.map i x) = (φ.app V).hom^[k] (F.map j y)) :
    F.map i ((φ.app U).hom^[N] x) = F.map j ((φ.app U').hom^[N] y) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkN
  rw [map_iterate, map_iterate, Nat.add_comm, Function.iterate_add_apply,
    Function.iterate_add_apply, h]

/-- **Separation over finite covers.** Two sections of the iterate colimit presheaf of a sheaf
`F` that agree on every member of a finite cover agree. -/
theorem iterateColimit_eq_of_locally_eq {ι : Type*} [Finite ι] {U : ι → Opens X} {V : Opens X}
    (iUV : ∀ i, U i ⟶ V) (hcover : V ≤ iSup U)
    (s t : ToType ((Functor.iterateColimit F φ).obj (op V)))
    (h : ∀ i, (Functor.iterateColimit F φ).map (iUV i).op s =
      (Functor.iterateColimit F φ).map (iUV i).op t) :
    s = t := by
  cases nonempty_fintype ι
  obtain ⟨n, x, y, rfl, rfl⟩ := exists_eq_mk₂ s t
  have hk (i : ι) : ∃ k, (φ.app _).hom^[k] (F.map (iUV i).op x) =
      (φ.app _).hom^[k] (F.map (iUV i).op y) := by
    have := h i
    rw [Functor.iterateColimit_map_mk, Functor.iterateColimit_map_mk] at this
    exact mk_eq_mk_iff.1 this
  choose k hk using hk
  refine mk_eq_mk_iff.2 ⟨Finset.univ.sup k,
    TopCat.Sheaf.eq_of_locally_eq' ⟨F, hF⟩ U V iUV hcover _ _ fun i ↦
      map_iterate_eq_of_le _ _ (Finset.le_sup (f := k) (Finset.mem_univ i)) (hk i)⟩

/-- **Gluing over finite covers.** Sections of the iterate colimit presheaf of a sheaf `F` on the
members of a finite cover of `V` that agree on pairwise intersections glue to a section over
`V`. -/
theorem exists_iterateColimit_gluing {ι : Type*} [Finite ι] {U : ι → Opens X} {V : Opens X}
    (iUV : ∀ i, U i ⟶ V) (hcover : V ≤ iSup U)
    (z : ∀ i, ToType ((Functor.iterateColimit F φ).obj (op (U i))))
    (hz : ∀ i j, (Functor.iterateColimit F φ).map (Opens.infLELeft (U i) (U j)).op
      (z i) = (Functor.iterateColimit F φ).map (Opens.infLERight (U i) (U j)).op
        (z j)) :
    ∃ s : ToType ((Functor.iterateColimit F φ).obj (op V)),
      ∀ i, (Functor.iterateColimit F φ).map (iUV i).op s = z i := by
  cases nonempty_fintype ι
  -- Write every `z i` at the common stage `N`.
  choose n x hx using fun i ↦ exists_eq_mk (z i)
  have hy (i : ι) : ∃ y, z i = RingHom.IterateColimit.mk _ (Finset.univ.sup n) y := by
    obtain ⟨m, hm⟩ : ∃ m, Finset.univ.sup n = n i + m :=
      Nat.exists_eq_add_of_le (Finset.le_sup (f := n) (Finset.mem_univ i))
    exact ⟨(φ.app _).hom^[m] (x i), by rw [hm, mk_add_iterate, hx]⟩
  choose y hy using hy
  -- The pairwise agreements hold after a common number `K` of applications of `φ`.
  have hk (ij : ι × ι) : ∃ k, (φ.app _).hom^[k] (F.map (Opens.infLELeft _ _).op (y ij.1)) =
      (φ.app _).hom^[k] (F.map (Opens.infLERight (U ij.1) (U ij.2)).op (y ij.2)) := by
    have := hz ij.1 ij.2
    rw [hy ij.1, hy ij.2, Functor.iterateColimit_map_mk,
      Functor.iterateColimit_map_mk] at this
    exact mk_eq_mk_iff.1 this
  choose k hk using hk
  -- After `K` applications of `φ` the representatives agree on overlaps, so they glue in `F`.
  obtain ⟨g, hg, -⟩ := TopCat.Sheaf.existsUnique_gluing' ⟨F, hF⟩ U V iUV hcover
    (fun i ↦ (φ.app _).hom^[Finset.univ.sup k] (y i)) fun i j ↦
      map_iterate_eq_of_le _ _ (Finset.le_sup (f := k) (Finset.mem_univ (i, j))) (hk (i, j))
  refine ⟨RingHom.IterateColimit.mk _ (Finset.univ.sup n + Finset.univ.sup k) g, fun i ↦ ?_⟩
  rw [Functor.iterateColimit_map_mk, hg i, mk_add_iterate, hy i]

end FiniteCover

end TopCat.Presheaf
