/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Stable
public import TauCeti.RepresentationTheory.Homological.GroupHomology.DirectedUnion
public import TauCeti.RepresentationTheory.Homological.GroupHomology.Stability.GeneralLinear
import Mathlib.CategoryTheory.Limits.Constructions.EventuallyConstant
import TauCeti.RingTheory.StableRange.Commutative
import TauCeti.RingTheory.StableRange.Semilocal

/-!
# The homology of the stable general linear group

Let `R` be a ring, not necessarily commutative, and `k` a commutative ring. The stable general
linear group `GL_∞(R)` is the union of the groups `GL_n(R)` along the stabilizations
`g ↦ diag(g, 1)`, so its homology with trivial coefficients is the colimit

`H_b(GL_∞(R); k) = colim_n H_b(GL_n(R); k)`.

Van der Kallen's homology stability therefore compares each `GL_n(R)` with `GL_∞(R)`: if `R` has
Bass stable range at most `r`, the canonical map `H_b(GL_n(R); k) → H_b(GL_∞(R); k)` is onto for
`2b + max 1 (r - 1) ≤ n + 1` and bijective for `2b + max 1 (r - 1) ≤ n`. These are the ranges of the
stabilization maps `H_b(GL_n(R); k) → H_b(GL_m(R); k)`
(`TauCeti.HasStableRangeLE.groupHomology_stabilizeGL`), and the comparisons commute with them,
because the canonical maps form a cocone. So in a fixed degree the homology of `GL_∞(R)` is that of
a general linear group of finite rank, with a bound on the rank which depends only on the stable
range of `R`.

## Main definitions

* `TauCeti.StableGeneralLinearGroup.homologyCocone`: the cocone of the maps
  `H_b(GL_n(R); V) ⟶ H_b(GL_∞(R); V)`.
* `TauCeti.StableGeneralLinearGroup.isColimitHomologyCocone`: this cocone is colimiting,
  so `H_b(GL_∞(R); V)` is the colimit of the `H_b(GL_n(R); V)`, for trivial coefficients in any
  `k`-module `V` and any ring `R`.

## Main results

* `TauCeti.StableGeneralLinearGroup.homologyCocone_ι_app`: the legs of this cocone are the
  maps induced by the canonical homomorphisms `GL_n(R) → GL_∞(R)`.
* `TauCeti.HasStableRangeLE.groupHomology_stableGeneralLinearGroup`: comparison of `GL_n(R)` with
  `GL_∞(R)` for a ring of finite stable range.
* `TauCeti.groupHomology_stableGeneralLinearGroup_of_ringKrullDim_le`: commutative noetherian rings
  of finite Krull dimension.
* `TauCeti.groupHomology_stableGeneralLinearGroup_of_isSemilocalRing`: semilocal rings.

## References

* W. van der Kallen, *Homology stability for linear groups*, Invent. Math. 60 (1980), 269–295,
  Theorem 4.8 with `P = Q = ∅` (the comparison of `GL_n(R)` with `GL_∞(R)`), Theorem 4.11 (the
  stabilization maps `GL_n(R) → GL_{n+1}(R)`, from which the comparison is deduced here), and §4.6,
  where the homology of `GL_∞(R)` is identified with the limit of that of the `GL_n(R)`.
-/

public section

noncomputable section

open CategoryTheory Limits Matrix

universe u

namespace TauCeti

open _root_.groupHomology groupHomology

namespace StableGeneralLinearGroup

variable (R : Type u) [Ring R] (k : Type u) [CommRing k] (V : Type u) [AddCommGroup V] [Module k V]
  (b : ℕ)

/-- The maps `H_b(GL_n(R); V) ⟶ H_b(GL_∞(R); V)` induced by the canonical homomorphisms, as a cocone
on the homology groups `H_b(GL_n(R); V)` and the maps induced by the stabilizations
`g ↦ diag(g, 1)`. -/
@[expose]
def homologyCocone : Cocone (GrpCat.directLimitDiagram.{u, 0} (fun n : ℕ ↦ GL (Fin n) R)
    (fun _ _ h ↦ stabilizeGL R h) ⋙ trivialFunctor k V b) :=
  (trivialFunctor k V b).mapCocone (GrpCat.directLimitCocone _ _)

@[simp]
theorem homologyCocone_pt : (homologyCocone R k V b).pt =
    groupHomology (Rep.trivial k (StableGeneralLinearGroup R) V) b :=
  rfl

/-- The legs of `StableGeneralLinearGroup.homologyCocone` are the maps on homology induced by the
canonical homomorphisms `GL_n(R) → GL_∞(R)`. -/
@[simp]
theorem homologyCocone_ι_app (n : ℕ) : (homologyCocone R k V b).ι.app n =
    _root_.groupHomology.map (of R n) (A := Rep.trivial k _ V) (B := Rep.trivial k _ V)
      (𝟙 _) b := by
  rw [of_def]
  -- the leg is, by definition, the value of `trivialFunctor` on the canonical map
  exact trivialFunctor_map k V b _

/-- **The homology of the stable general linear group is a colimit.** For trivial coefficients in a
`k`-module `V`, the canonical maps `H_b(GL_n(R); V) ⟶ H_b(GL_∞(R); V)` identify `H_b(GL_∞(R); V)`
with the colimit of the `H_b(GL_n(R); V)` along the stabilizations `g ↦ diag(g, 1)`. -/
def isColimitHomologyCocone : IsColimit (homologyCocone R k V b) :=
  isColimitMapCoconeDirectLimitCocone.{u, 0} k V (fun _ _ h ↦ stabilizeGL_injective h) b

end StableGeneralLinearGroup

variable {k : Type u} [CommRing k] {R : Type u} [Ring R] {r : ℕ}

/-- **Homology stability, comparison with the stable group.** Let `R` be a ring, not necessarily
commutative, of Bass stable range at most `r`. The canonical homomorphism `GL_n(R) → GL_∞(R)`
induces a map `H_b(GL_n(R); k) → H_b(GL_∞(R); k)` which is onto for `2b + max 1 (r - 1) ≤ n + 1` and
bijective for `2b + max 1 (r - 1) ≤ n`. The coefficient map `φ` is the identity of `k`. -/
theorem HasStableRangeLE.groupHomology_stableGeneralLinearGroup (hR : HasStableRangeLE R r)
    (b n : ℕ) (φ : Rep.trivial k (GL (Fin n) R) k ⟶ Rep.res (StableGeneralLinearGroup.of R n)
      (Rep.trivial k (StableGeneralLinearGroup R) k)) (hφ : ∀ z : k, φ.hom.toLinearMap z = z) :
    (2 * b + max 1 (r - 1) ≤ n + 1 →
      Function.Surjective (map (StableGeneralLinearGroup.of R n) φ b)) ∧
    (2 * b + max 1 (r - 1) ≤ n →
      Function.Bijective (map (StableGeneralLinearGroup.of R n) φ b)) := by
  let c := StableGeneralLinearGroup.homologyCocone R k k b
  have hmap : map (StableGeneralLinearGroup.of R n) φ b = c.ι.app n :=
    (map_congr rfl (LinearMap.ext hφ) b).trans
      (StableGeneralLinearGroup.homologyCocone_ι_app R k k b n).symm
  let F := GrpCat.directLimitDiagram.{u, 0} (fun n : ℕ ↦ GL (Fin n) R)
    (fun _ _ h ↦ stabilizeGL R h) ⋙ trivialFunctor k k b
  -- the maps of `F` are, by definition of `trivialFunctor`, those induced by the stabilizations,
  -- with the identity of `k` on the coefficients
  have hstab {m l : ℕ} (h : m ≤ l) :
      (2 * b + max 1 (r - 1) ≤ m + 1 → Function.Surjective (F.map (homOfLE h))) ∧
        (2 * b + max 1 (r - 1) ≤ m → Function.Bijective (F.map (homOfLE h))) :=
    hR.groupHomology_stabilizeGL b h (𝟙 _) fun _ ↦ rfl
  have hbij {m : ℕ} (hm : 2 * b + max 1 (r - 1) ≤ m) : Function.Bijective (c.ι.app m) := by
    have hF : F.IsEventuallyConstantFrom m := fun l g ↦
      (ConcreteCategory.isIso_iff_bijective _).2 ((hstab (leOfHom g)).2 hm)
    exact (ConcreteCategory.isIso_iff_bijective _).1
      (hF.isIso_ι_of_isColimit (StableGeneralLinearGroup.isColimitHomologyCocone R k k b))
  have hsurj (hb : 2 * b + max 1 (r - 1) ≤ n + 1) : Function.Surjective (c.ι.app n) := by
    -- the leg at `n` is the stabilization to `GL_{n+1}(R)` followed by the bijective leg at `n + 1`
    rw [← c.w (homOfLE n.le_succ), ConcreteCategory.coe_comp]
    exact (hbij hb).2.comp ((hstab n.le_succ).1 hb)
  rw [hmap]
  exact ⟨hsurj, hbij⟩

/-- **Homology stability, comparison with the stable group, commutative form.** For a commutative
noetherian ring `R` of Krull dimension at most `d`, the canonical homomorphism `GL_n(R) → GL_∞(R)`
induces a map `H_b(GL_n(R); k) → H_b(GL_∞(R); k)` which is onto for `2b + max 1 d ≤ n + 1` and
bijective for `2b + max 1 d ≤ n`. The coefficient map `φ` is the identity of `k`. -/
theorem groupHomology_stableGeneralLinearGroup_of_ringKrullDim_le (R : Type u) [CommRing R]
    [IsNoetherianRing R] (d b n : ℕ) (hd : ringKrullDim R ≤ d)
    (φ : Rep.trivial k (GL (Fin n) R) k ⟶ Rep.res (StableGeneralLinearGroup.of R n)
      (Rep.trivial k (StableGeneralLinearGroup R) k)) (hφ : ∀ z : k, φ.hom.toLinearMap z = z) :
    (2 * b + max 1 d ≤ n + 1 →
      Function.Surjective (map (StableGeneralLinearGroup.of R n) φ b)) ∧
    (2 * b + max 1 d ≤ n →
      Function.Bijective (map (StableGeneralLinearGroup.of R n) φ b)) := by
  simpa using
    (hasStableRangeLE_of_ringKrullDim_le R d hd).groupHomology_stableGeneralLinearGroup b n φ hφ

/-- **Homology stability, comparison with the stable group, semilocal form.** For a semilocal ring
`R`, not necessarily commutative, the canonical homomorphism `GL_n(R) → GL_∞(R)` induces a map
`H_b(GL_n(R); k) → H_b(GL_∞(R); k)` which is onto for `2b ≤ n` and bijective for `2b + 1 ≤ n`. The
coefficient map `φ` is the identity of `k`. -/
theorem groupHomology_stableGeneralLinearGroup_of_isSemilocalRing (R : Type u) [Ring R]
    [IsSemilocalRing R] (b n : ℕ)
    (φ : Rep.trivial k (GL (Fin n) R) k ⟶ Rep.res (StableGeneralLinearGroup.of R n)
      (Rep.trivial k (StableGeneralLinearGroup R) k)) (hφ : ∀ z : k, φ.hom.toLinearMap z = z) :
    (2 * b ≤ n → Function.Surjective (map (StableGeneralLinearGroup.of R n) φ b)) ∧
    (2 * b + 1 ≤ n → Function.Bijective (map (StableGeneralLinearGroup.of R n) φ b)) := by
  simpa using
    (hasStableRangeLE_one_of_isSemilocalRing R).groupHomology_stableGeneralLinearGroup b n φ hφ

end TauCeti
