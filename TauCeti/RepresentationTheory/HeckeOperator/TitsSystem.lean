/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.TitsSystem.Bruhat.Basic
public import TauCeti.RepresentationTheory.HeckeOperator.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.UnitProOrder
import TauCeti.GroupTheory.GroupAction.ConjAct
import TauCeti.GroupTheory.TitsSystem.Coxeter
import TauCeti.RepresentationTheory.HeckeAlgebra.DoubleCoset
import TauCeti.RepresentationTheory.HeckeOperator.Pullback
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Basic

/-!
# Hecke operators of a Tits system are invertible

Let `(B, N)` be a Tits system in a group `H`, and let `ρ` be a representation of `H` over a
commutative ring `A`. Every double coset `B h B` gives an operator `[B h B]` on the invariants
`W^B`. For a simple reflection `s` such that the number `q` of left cosets of `B` in `B s B` is
finite, the indicator function of `B s B` lies in the Hecke algebra, and the operator `T = [B s B]`
satisfies the quadratic relation `T² = (q - 1) T + q`. So `T` is invertible if `q` is a unit of `A`.
If this holds for all simple reflections, then every `[B h B]` is invertible on `W^B`: the product
of the operators of the simple reflections in a reduced word is a scalar multiple of `[B h B]`, and
this product is invertible.

For the Iwahori subgroup of a reductive `p`-adic group `G`, the affine Tits system may live in a
proper subgroup `H` of `G`, as for `GL_n`. So the result is also stated for a subgroup `K` of a
group `G` with a homomorphism `H → G` whose image contains `K` and under which `K` pulls back to
`B`. If `K` is compact and open, of pro-order invertible in `A`, then the numbers of cosets are
units of `A`.

## Main results

* `TauCeti.TitsSystem.isUnit_invariantsDoubleCosetOperator`: the operators `[B h B]` are invertible.
* `TauCeti.TitsSystem.isUnit_invariantsDoubleCosetOperator_of_comap_eq`: the same for the operators
  `[K ψ(h) K]` of a representation of `G`, for `ψ : H → G`.
* `TauCeti.HasUnitProOrder.isUnit_invariantsDoubleCosetOperator_of_titsSystem`: the same for a
  compact open subgroup `K` of pro-order invertible in `A`.

## References

* N. Iwahori and H. Matsumoto, *On some Bruhat decomposition and the structure of the Hecke rings of
  `p`-adic Chevalley groups*, Publ. Math. IHÉS **25** (1965), §3.
* A. Borel, *Admissible representations of a semi-simple group over a local field with vectors fixed
  under an Iwahori subgroup*, Invent. Math. **35** (1976), 233–259, §3–4.
-/

public section

open scoped Pointwise

namespace TauCeti

variable {A G H W : Type*} [CommRing A] [Group G] [Group H] [AddCommGroup W] [Module A W]

namespace TitsSystem

variable (T : TitsSystem H)

/-- **The Hecke operators of a Tits system are invertible.** Suppose that for every simple
reflection `s` the number of left cosets of `B` in `B s B` is a unit of `A`. Then for every `h` the
double coset operator `[B h B]` is invertible on the `B`-invariants of every representation over
`A`. -/
theorem isUnit_invariantsDoubleCosetOperator (ρ : Representation A H W)
    (hq : ∀ s ∈ T.simple, ∀ g ∈ T.bruhatCell s,
      IsUnit ((ConjAct.toConjAct g • T.subgroupB).relIndex T.subgroupB : A)) (h : H) :
    IsUnit (ρ.invariantsDoubleCosetOperator T.subgroupB h) := by
  obtain ⟨w, hw, -⟩ := T.existsUnique_mem_bruhatCell h
  -- Induction on `w`, along left multiplications by simple reflections that increase the length.
  induction w using T.coxeterSystem.induction_on_simple_mul generalizing h with
  | one =>
    rw [bruhatCell_one, SetLike.mem_coe] at hw
    rw [ρ.invariantsDoubleCosetOperator_of_mem hw]
    exact isUnit_one
  | simple_mul s w hlen ih =>
    simp only [coxeterSystem_length, coxeterSystem_simple] at hlen hw
    have hmul := T.bruhatCell_mul_eq_of_wordLength_le s.property (w := w) (by omega)
    obtain ⟨x, hx, y, hy, rfl⟩ := hmul ▸ hw
    -- `(B x B)(B y B) = B x y B`, so `B` splits along `x` and `y`.
    refine Representation.isUnit_invariantsDoubleCosetOperator_mul
      (DoubleCoset.doubleCoset_mul_doubleCoset_subset_iff.1 ?_)
      (ρ.isUnit_invariantsDoubleCosetOperator_of_sq_subset ?_ (hq s s.property x hx)) (ih y hy)
    · rw [← T.bruhatCell_eq_doubleCoset hx, ← T.bruhatCell_eq_doubleCoset hy,
        ← T.bruhatCell_eq_doubleCoset hw, hmul]
    · rw [← T.bruhatCell_eq_doubleCoset hx, sq,
        T.bruhatCell_mul_self_eq_union_of_mem_simple s.property, T.bruhatCell_one]

/-- **The Hecke operators of a Tits system are invertible**, for representations of a group `G` with
a homomorphism `ψ : H → G`: let `K` be a subgroup of `G` contained in the image of `ψ` and with
preimage `B`, and suppose that for every `g` in a cell `B s B` with `s` a simple reflection the
number of left cosets of `K` in `K ψ(g) K` is a unit of `A`. Then for every `h` in `H` the double
coset operator `[K ψ(h) K]` is invertible on the `K`-invariants of every representation of `G` over
`A`. -/
theorem isUnit_invariantsDoubleCosetOperator_of_comap_eq (ρ : Representation A G W)
    {K : Subgroup G} {ψ : H →* G} (hψ : K ≤ ψ.range) (hB : K.comap ψ = T.subgroupB)
    (hq : ∀ s ∈ T.simple, ∀ g ∈ T.bruhatCell s,
      IsUnit ((ConjAct.toConjAct (ψ g) • K).relIndex K : A)) (h : H) :
    IsUnit (ρ.invariantsDoubleCosetOperator K (ψ h)) := by
  rw [← Representation.isUnit_invariantsDoubleCosetOperator_comp_iff ψ hψ, hB]
  refine T.isUnit_invariantsDoubleCosetOperator _ (fun s hs g hg ↦ ?_) h
  have hconj : ConjAct.toConjAct g • K.comap ψ = (ConjAct.toConjAct (ψ g) • K).comap ψ := by
    ext x
    simp [Subgroup.mem_conjAct_smul_iff]
  rw [← hB, hconj, Subgroup.relIndex_comap, Subgroup.map_comap_eq_self hψ]
  exact hq s hs g hg

end TitsSystem

/-- **The Iwahori–Hecke operators are invertible.** Let `K` be a compact open subgroup of `G`, of
pro-order invertible in `A`, and let `ψ : H → G` be a homomorphism whose image contains `K` and
under which the preimage of `K` is the subgroup `B` of a Tits system in `H`. Then for every `h` in
`H` the double coset operator `[K ψ(h) K]` is invertible on the `K`-invariants of every
representation of `G` over `A`. -/
theorem HasUnitProOrder.isUnit_invariantsDoubleCosetOperator_of_titsSystem
    [TopologicalSpace G] [SeparatelyContinuousMul G] {ρ : Representation A G W} {K : Subgroup G}
    [CompactSpace K] (hK : HasUnitProOrder A K) (hKo : IsOpen (K : Set G)) (T : TitsSystem H)
    {ψ : H →* G} (hψ : K ≤ ψ.range) (hB : K.comap ψ = T.subgroupB) (h : H) :
    IsUnit (ρ.invariantsDoubleCosetOperator K (ψ h)) :=
  have := K.toSubmonoid.separatelyContinuousMul
  T.isUnit_invariantsDoubleCosetOperator_of_comap_eq ρ hψ hB
    (fun _ _ g _ ↦ hK.isUnit_index (K.isOpen_conjAct_smul_subgroupOf hKo (ψ g))) h

end TauCeti
