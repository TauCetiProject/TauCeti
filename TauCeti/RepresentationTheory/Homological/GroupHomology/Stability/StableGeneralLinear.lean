/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.Grp.DirectLimit
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Stable
public import TauCeti.RepresentationTheory.Homological.GroupHomology.DirectedUnion
public import TauCeti.RepresentationTheory.Homological.GroupHomology.Stability.GeneralLinear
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

* `TauCeti.StableGeneralLinearGroup.isColimitHomologyCocone`: `H_b(GL_∞(R); V)` is the colimit of
  the `H_b(GL_n(R); V)`, for trivial coefficients in any `k`-module `V` and any ring `R`.

## Main results

* `TauCeti.StableGeneralLinearGroup.homologyCocone_ι_app`: the legs of this colimit cocone are the
  maps induced by the canonical homomorphisms `GL_n(R) → GL_∞(R)`.
* `TauCeti.HasStableRangeLE.groupHomology_stableGeneralLinearGroup`: comparison of `GL_n(R)` with
  `GL_∞(R)` for a ring of finite stable range.
* `TauCeti.groupHomology_stableGeneralLinearGroup_of_ringKrullDim_le`: commutative noetherian rings
  of finite Krull dimension.
* `TauCeti.groupHomology_stableGeneralLinearGroup_of_isSemilocalRing`: semilocal rings.

## References

* W. van der Kallen, *Homology stability for linear groups*, Invent. Math. 60 (1980), 269–295,
  Theorem 4.8 for `P = Q = ∅`, and 4.6 for the passage to the limit.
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

/-- The homology of `GL_n(R)` is that of its image in `GL_∞(R)`, naturally in `n`. -/
private def homologyIso :
    GrpCat.directLimitDiagram.{u, 0} (fun n : ℕ ↦ GL (Fin n) R) (fun _ _ h ↦ stabilizeGL R h) ⋙
      trivialFunctor k V b ≅
    (monotone_range_of (A := R)).functor ⋙
      Rep.subgroupHomologyFunctor (Rep.trivial k (StableGeneralLinearGroup R) V) b :=
  NatIso.ofComponents (fun n ↦ mapIso (A := Rep.trivial k (GL (Fin n) R) V)
      (B := Rep.res (of R n).range.subtype (Rep.trivial k (StableGeneralLinearGroup R) V))
      (MonoidHom.ofInjective (of_injective n)) (LinearEquiv.refl k V)
      (fun _ ↦ by ext; simp) b) fun f ↦ by
    refine (_root_.groupHomology.map_comp ..).symm.trans
      (.trans ?_ (_root_.groupHomology.map_comp ..))
    refine map_congr (MonoidHom.ext fun u ↦ Subtype.ext (of_stabilizeGL (leOfHom f) u)) ?_ b
    ext x
    -- all the coefficient maps are the identity of `V`
    exact (Rep.resInclusionHom_hom_apply (Rep.trivial k (StableGeneralLinearGroup R) V)
      (monotone_range_of (leOfHom f)) x).symm

/-- The legs of the cocone in `StableGeneralLinearGroup.isColimitHomologyCocone` are the maps
`H_b(GL_n(R); V) ⟶ H_b(GL_∞(R); V)` induced by the canonical homomorphisms. -/
theorem homologyCocone_ι_app (n : ℕ) :
    ((trivialFunctor k V b).mapCocone (GrpCat.directLimitCocone.{u, 0}
      (fun n : ℕ ↦ GL (Fin n) R) fun _ _ h ↦ stabilizeGL R h)).ι.app n =
      _root_.groupHomology.map (of R n) (A := Rep.trivial k _ V) (B := Rep.trivial k _ V)
        (𝟙 _) b := by
  rw [of_def]
  -- `mapCocone`, `trivialFunctor` and `directLimitCocone` evaluate by definition
  rfl

/-- **The homology of the stable general linear group is a colimit.** For trivial coefficients in a
`k`-module `V`, the canonical maps `H_b(GL_n(R); V) ⟶ H_b(GL_∞(R); V)` identify `H_b(GL_∞(R); V)`
with the colimit of the `H_b(GL_n(R); V)` along the stabilizations `g ↦ diag(g, 1)`. -/
def isColimitHomologyCocone :
    IsColimit ((trivialFunctor k V b).mapCocone (GrpCat.directLimitCocone.{u, 0}
      (fun n : ℕ ↦ GL (Fin n) R) fun _ _ h ↦ stabilizeGL R h)) :=
  .ofIsoColimit ((IsColimit.precomposeHomEquiv (homologyIso R k V b) _).symm
    (Rep.isColimitSubgroupHomologyCocone (Rep.trivial k (StableGeneralLinearGroup R) V) b
      monotone_range_of iSup_range_of)) <| Cocone.ext (Iso.refl _) fun n ↦ by
    refine (Category.comp_id _).trans ((_root_.groupHomology.map_comp ..).symm.trans
      (.trans ?_ (homologyCocone_ι_app R k V b n).symm))
    -- a matrix goes to its class in `GL_∞(R)`, and the coefficient maps are the identity of `V`
    exact map_congr rfl (LinearMap.ext fun _ ↦ rfl) b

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
  let F := GrpCat.directLimitDiagram.{u, 0} (fun n : ℕ ↦ GL (Fin n) R)
    (fun _ _ h ↦ stabilizeGL R h) ⋙ trivialFunctor k k b
  let c : Cocone F := (trivialFunctor k k b).mapCocone (GrpCat.directLimitCocone _ _)
  have hc : IsColimit c := StableGeneralLinearGroup.isColimitHomologyCocone R k k b
  -- the legs of `c` are the maps induced by the canonical maps, with the identity of `k` on the
  -- coefficients, and by definition of `trivialFunctor` the maps of `F` are likewise those induced
  -- by the stabilizations
  have hmap : map (StableGeneralLinearGroup.of R n) φ b = c.ι.app n :=
    (map_congr rfl (LinearMap.ext hφ) b).trans
      (StableGeneralLinearGroup.homologyCocone_ι_app R k k b n).symm
  have hstab {m : ℕ} (h : n ≤ m) :
      (2 * b + max 1 (r - 1) ≤ n + 1 → Function.Surjective (F.map (homOfLE h))) ∧
        (2 * b + max 1 (r - 1) ≤ n → Function.Bijective (F.map (homOfLE h))) :=
    hR.groupHomology_stabilizeGL b h (𝟙 _) fun _ ↦ rfl
  rw [hmap]
  have hsurj (hb : 2 * b + max 1 (r - 1) ≤ n + 1) : Function.Surjective (c.ι.app n) := fun x ↦ by
    -- `x` comes from some `GL_m(R)`; move it to `GL_l(R)` with `n ≤ l`, and from there to `GL_n(R)`
    obtain ⟨m, y, rfl⟩ := hc.exists_ι_apply_eq_of_cocone_objs IsFilteredOrEmpty.cocone_objs x
    obtain ⟨l, hnl, hml⟩ := exists_ge_ge n m
    obtain ⟨z, hz⟩ := (hstab hnl).1 hb (F.map (homOfLE hml) y)
    refine ⟨z, ?_⟩
    rw [← c.w (homOfLE hnl), ← c.w (homOfLE hml), ConcreteCategory.comp_apply, hz,
      ConcreteCategory.comp_apply]
  refine ⟨hsurj, fun hb ↦ ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ ?_, hsurj (by lia)⟩⟩
  obtain ⟨m, hnm, h⟩ := (hc.ι_apply_eq_zero_iff_of_isDirectedOrder x).1 hx
  exact ((hstab hnm).2 hb).1 (h.trans (map_zero _).symm)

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
