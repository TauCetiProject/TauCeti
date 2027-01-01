/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.TitsSystem.Bruhat.Basic
public import TauCeti.RepresentationTheory.HeckeOperator.Basic
import TauCeti.GroupTheory.GroupAction.ConjAct
import TauCeti.GroupTheory.TitsSystem.Bruhat.Length
import TauCeti.RepresentationTheory.HeckeAlgebra.DoubleCoset
import TauCeti.RepresentationTheory.HeckeOperator.Pullback

/-!
# Hecke operators of a Tits system are invertible

Let `(B, N)` be a Tits system in a group `H`, and let `ρ` be a representation of `H` over a
commutative ring `A`. The Hecke algebra of `H` with respect to `B` acts on the invariants `W^B` by
the double coset operators `[B h B]`. For a simple reflection `s`, the operator `T = [B s B]`
satisfies the quadratic relation `T² = (q - 1) T + q`, where `q` is the number of left cosets of `B`
in `B s B`, so `T` is invertible if `q` is a unit of `A`. If this holds for all simple reflections,
then every `[B h B]` is invertible on `W^B`, because it is a multiple of the product of the
operators of the simple reflections in a reduced word.

For the Iwahori subgroup of a reductive `p`-adic group, the affine Tits system lives in a subgroup
`H` of `G`, and not in `G` itself. So the result is also stated for a subgroup `K` of a group `G`
with a homomorphism `H → G` whose image contains `K` and under which `K` pulls back to `B`.

## Main results

* `TauCeti.TitsSystem.isUnit_invariantsDoubleCosetOperator`: the operators `[B h B]` are invertible.
* `TauCeti.TitsSystem.isUnit_invariantsDoubleCosetOperator_of_comap_eq`: the same for the operators
  `[K ψ(h) K]` of a representation of `G`, for `ψ : H → G`.

## References

* N. Iwahori and H. Matsumoto, *On some Bruhat decomposition and the structure of the Hecke rings of
  `p`-adic Chevalley groups*, Publ. Math. IHÉS **25** (1965), §3.
* A. Borel, *Admissible representations of a semi-simple group over a local field with vectors fixed
  under an Iwahori subgroup*, Invent. Math. **35** (1976), 233–259, §3–4.
-/

public section

open scoped Pointwise

namespace TauCeti.TitsSystem

variable {A G H W : Type*} [CommRing A] [Group G] [Group H] [AddCommGroup W] [Module A W]
  (T : TitsSystem H)

/-- **The Hecke operators of a Tits system are invertible.** Suppose that for every simple
reflection `s` the number of left cosets of `B` in `B s B` is a unit of `A`. Then for every `h` the
double coset operator `[B h B]` is invertible on the `B`-invariants of every representation over
`A`. -/
theorem isUnit_invariantsDoubleCosetOperator (ρ : Representation A H W)
    (hq : ∀ s ∈ T.simple, ∀ g ∈ T.bruhatCell s,
      IsUnit ((ConjAct.toConjAct g • T.subgroupB).relIndex T.subgroupB : A)) (h : H) :
    IsUnit (ρ.invariantsDoubleCosetOperator T.subgroupB h) := by
  -- Induction on a reduced word.
  suffices key : ∀ l : List T.WeylGroup, (∀ s ∈ l, s ∈ T.simple) →
      l.length = T.simpleGenerators.wordLength l.prod → ∀ g ∈ T.bruhatCell l.prod,
        IsUnit (ρ.invariantsDoubleCosetOperator T.subgroupB g) by
    obtain ⟨n, hn⟩ := T.exists_mem_doubleCoset h
    obtain ⟨l, hl, hlen, hprod⟩ := T.exists_prod_eq_of_wordLength (QuotientGroup.mk n)
    exact key l hl (by rw [hprod, hlen]) h (by rwa [hprod, bruhatCell_mk])
  intro l
  induction l with
  | nil =>
    intro _ _ g hg
    rw [List.prod_nil, bruhatCell_one, SetLike.mem_coe] at hg
    rw [ρ.invariantsDoubleCosetOperator_of_mem hg]
    exact isUnit_one
  | cons s l ih =>
    intro hl hlen g hg
    obtain ⟨hs, hl⟩ := List.forall_mem_cons.mp hl
    rw [List.prod_cons] at hlen hg
    rw [List.length_cons] at hlen
    have h₁ := T.wordLength_prod_le hl
    have h₂ := T.wordLength_simple_mul_le hs l.prod
    have hmul := T.bruhatCell_mul_eq_of_wordLength_le hs (w := l.prod) (by omega)
    obtain ⟨x, hx, y, hy, rfl⟩ := hmul ▸ hg
    -- `(B x B)(B y B) = B x y B`, so `B` splits along `x` and `y`.
    refine Representation.isUnit_invariantsDoubleCosetOperator_mul
      (DoubleCoset.doubleCoset_mul_doubleCoset_subset_iff.1 ?_)
      (ρ.isUnit_invariantsDoubleCosetOperator_of_sq_subset ?_ (hq s hs x hx))
      (ih hl (by omega) y hy)
    · rw [← T.bruhatCell_eq_doubleCoset hx, ← T.bruhatCell_eq_doubleCoset hy,
        ← T.bruhatCell_eq_doubleCoset hg, hmul]
    · rw [← T.bruhatCell_eq_doubleCoset hx, sq, T.bruhatCell_mul_self_eq_union_of_mem_simple hs,
        T.bruhatCell_one]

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

end TauCeti.TitsSystem
