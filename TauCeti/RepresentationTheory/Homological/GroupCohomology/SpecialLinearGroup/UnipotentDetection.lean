/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.RepresentationTheory.Homological.ContCohomology.GroupCohomologyIso.Basic
public import TauCeti.RepresentationTheory.OfGL
import TauCeti.GroupTheory.PGroup.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Card
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Detection
import TauCeti.RepresentationTheory.OfGL.SpecialLinear

/-!
# Unipotent subgroups detect the trace-zero adjoint `H¹` of an image `SL(2, 𝔽_p)`

Let `ρ : G →* GL_n(k)` with `p = 0` in `k`, and let `A` be a representation of `G` over `k` with
no nonzero invariants on which `ker ρ` acts trivially. Suppose that `p ^ 2` does not divide the
order of the image of `ρ`, and let `I` be a subgroup of `G` on which `ρ` is nontrivial and takes
unipotent values. Then `ρ(I)` is a nontrivial `p`-group, so its index in the image of `ρ` is
prime to `p`. For every abelian character `χ` of `G`, a class of `H¹(G, A)` is therefore zero
once it restricts to zero on `ker ρ ∩ ker χ` and on `I`
(`TauCeti.groupCohomology.eq_zero_of_resNatTrans_app_ker_inf_ker_eq_zero_of_coprime`).

The case of interest is a rank-two `ρ` whose image is conjugate to `SL(2, 𝔽_p)` for an odd prime
`p`, possibly only after an injective change of coefficients `f : k →+* K` to an `𝔽_p`-algebra,
such as an algebraic closure of `k`, and `A = ad⁰ ρ`. The image has order `p (p ^ 2 - 1)`,
and `ad⁰ ρ` has no nonzero invariants because the conjugated image contains
`[[1, 1], [0, 1]]` and its transpose (`TauCeti.natCard_range_eq_of_range_eq_mapGL`,
`TauCeti.invariants_adZeroRepresentation_eq_bot_of_range_eq_mapGL`).

The intended application is to a residual Galois representation `ρ : G_F →* GL₂(k)` with image
conjugate to `SL(2, 𝔽₅)`, the mod `5 ^ N` cyclotomic character `χ`, and the inertia group
`I = I_v` at a place `v ∤ 5` where `ρ(I_v)` is nontrivial and unipotent. There `ker ρ ∩ ker χ`
is the absolute Galois group of `L(μ_{5^N})`, for `L` the field cut out by `ρ`, and the
continuous form
`TauCeti.ContCohomology.eq_zero_of_explicitRes1_ker_inf_ker_eq_zero_of_range_eq_mapGL` says that
a class of `H¹(G_F, ad⁰ ρ)` vanishing on that group and unramified at `v` is zero.

## Main results

* `TauCeti.groupCohomology.eq_zero_of_resNatTrans_app_ker_inf_ker_eq_zero_of_isNilpotent`: the
  detection statement for any representation with no invariants, when `p ^ 2` does not divide
  the order of the image of `ρ`.
* `TauCeti.groupCohomology.eq_zero_of_resNatTrans_app_ker_inf_ker_eq_zero_of_range_eq_mapGL`:
  the detection statement for `ad⁰ ρ` when the image of `ρ` is conjugate to `SL(2, 𝔽_p)`.
* `TauCeti.ContCohomology.eq_zero_of_explicitRes1_ker_inf_ker_eq_zero_of_range_eq_mapGL`: the
  same for continuous cohomology of a topological group, with coefficients identified with
  `ad⁰ ρ`.

## References

* CaptainSude (pseudonymous), *Every elliptic curve over a CM number field is modular*,
  GitHub release v1.0.0 (2026), Lemma 3.3.
-/

public section

universe u v

open Matrix Representation CategoryTheory _root_.groupCohomology
open scoped MatrixGroups nonZeroDivisors

namespace TauCeti

namespace groupCohomology

variable {k G : Type u} [CommRing k] [Group G] {p : ℕ} [Fact p.Prime]

/-- Let `ρ : G →* GL_n(k)` with `p = 0` in `k`, and let `A` have no nonzero invariants, with
`ker ρ` acting trivially. Suppose `p ^ 2` does not divide the order of the image of `ρ`, and that
`ρ` is nontrivial on a subgroup `I` and takes unipotent values there. Then a class of `H¹(G, A)`
restricting to zero on `ker ρ ∩ ker χ`, for an abelian character `χ`, and on `I` is zero. -/
theorem eq_zero_of_resNatTrans_app_ker_inf_ker_eq_zero_of_isNilpotent {A : Rep k G}
    {n : Type*} [Fintype n] [DecidableEq n] (ρ : G →* GL n k) (hp : (p : k) = 0)
    (hρA : ρ.ker ≤ A.ρ.ker) (hA : A.ρ.invariants = ⊥) (hcard : ¬ p ^ 2 ∣ Nat.card ρ.range)
    {C : Type*} [Group C] [IsMulCommutative C] (χ : G →* C) {I : Subgroup G}
    (hI : I.map ρ ≠ ⊥) (hIu : ∀ g ∈ I, IsNilpotent ((ρ g : Matrix n n k) - 1)) {x : H1 A}
    (hj : (resNatTrans k (ρ.ker ⊓ χ.ker).subtype 1).app A x = 0)
    (hIx : (resNatTrans k I.subtype 1).app A x = 0) : x = 0 := by
  have hpI : IsPGroup p (I.map ρ) := by
    refine IsPGroup.of_isNilpotent_sub_one (A := Matrix n n k) ?_ ?_
    · rw [← map_natCast (algebraMap k (Matrix n n k)), hp, map_zero]
    · rintro _ ⟨g, hg, rfl⟩
      exact hIu g hg
  refine eq_zero_of_resNatTrans_app_ker_inf_ker_eq_zero_of_coprime ρ χ I hρA hA
    (hpI.coprime_relIndex_of_not_sq_dvd hI (I.map_le_range ρ) hcard) ?_ hj hIx
  rw [← Nat.cast_smul_eq_nsmul k, hp, zero_smul]

/-- `p ^ 2` does not divide `|SL(2, 𝔽_p)| = p (p ^ 2 - 1)`. -/
private theorem not_sq_dvd_natCard_SL : ¬ p ^ 2 ∣ Nat.card SL(2, ZMod p) := by
  have hp : p.Prime := Fact.out
  rw [natCard_SL_fin_two_zmod]
  intro h
  have h1 : p ∣ p ^ 2 - 1 := Nat.dvd_of_mul_dvd_mul_left hp.pos (by rwa [← pow_two])
  have h2 : p ∣ p ^ 2 := dvd_pow_self p two_ne_zero
  have : p ∣ 1 := by
    have := Nat.dvd_sub h2 h1
    rwa [Nat.sub_sub_self (Nat.one_le_pow _ _ hp.pos)] at this
  exact hp.one_lt.ne' (Nat.dvd_one.1 this)

/-- **The trace-zero adjoint `H¹` of an image `SL(2, 𝔽_p)` is detected by a unipotent subgroup.**
Let `p` be an odd prime and `ρ : G →* GL₂(k)`. Suppose that, after an injective change of
coefficients `f : k →+* K` to an `𝔽_p`-algebra and conjugation by `Q ∈ GL₂(K)`, the image of `ρ`
is `SL(2, 𝔽_p)`. Let `χ` be an abelian character of `G` and `I` a subgroup on which `ρ` is
nontrivial and unipotent. Then a class of `H¹(G, ad⁰ ρ)` restricting to zero on
`ker ρ ∩ ker χ` and on `I` is zero. -/
theorem eq_zero_of_resNatTrans_app_ker_inf_ker_eq_zero_of_range_eq_mapGL {K : Type*} [CommRing K]
    [Algebra (ZMod p) K] (hp2 : p ≠ 2) (ρ : G →* GL (Fin 2) k) {f : k →+* K}
    (hf : Function.Injective f) (Q : GL (Fin 2) K)
    (hρ : ((MulAut.conj Q).toMonoidHom.comp ((GeneralLinearGroup.map f).comp ρ)).range =
      (SpecialLinearGroup.mapGL K : SL(2, ZMod p) →* GL (Fin 2) K).range)
    {C : Type*} [Group C] [IsMulCommutative C] (χ : G →* C) {I : Subgroup G}
    (hI : I.map ρ ≠ ⊥) (hIu : ∀ g ∈ I, IsNilpotent ((ρ g : Matrix (Fin 2) (Fin 2) k) - 1))
    {x : H1 (Rep.of (adZeroRepresentation ρ))}
    (hj : (resNatTrans k (ρ.ker ⊓ χ.ker).subtype 1).app _ x = 0)
    (hIx : (resNatTrans k I.subtype 1).app _ x = 0) : x = 0 := by
  rcases subsingleton_or_nontrivial K with hK | hK
  · -- Over the zero ring every module, and so `H¹`, is zero.
    have : Subsingleton k := hf.subsingleton
    have := Module.subsingleton k (H1 (Rep.of (adZeroRepresentation ρ)))
    exact Subsingleton.elim x 0
  have hpK : (p : K) = 0 := by
    rw [← map_natCast (algebraMap (ZMod p) K), ZMod.natCast_self, map_zero]
  refine eq_zero_of_resNatTrans_app_ker_inf_ker_eq_zero_of_isNilpotent ρ
    (hf (by rw [map_natCast, hpK, map_zero]))
    (fun g hg ↦ MonoidHom.mem_ker.2 (adZeroRepresentation_eq_one_of_mem_center ρ
      (by rw [MonoidHom.mem_ker.1 hg]; exact one_mem _)))
    (invariants_adZeroRepresentation_eq_bot_of_range_eq_mapGL hp2 hf hρ)
    (by rw [natCard_range_eq_of_range_eq_mapGL hf hρ]; exact not_sq_dvd_natCard_SL) χ hI hIu hj hIx

end groupCohomology

namespace ContCohomology

/-- **The continuous form of the detection theorem.** Let `p` be an odd prime, `G` a topological
group and `ρ : G →* GL₂(k)` whose image is conjugate to `SL(2, 𝔽_p)` after an injective change of
coefficients `f : k →+* K` to an `𝔽_p`-algebra. Let `M` be a topological `G`-module identified
with `ad⁰ ρ` by an equivariant additive isomorphism `ψ`, `χ` an abelian character of `G` and `I`
a subgroup on which `ρ` is nontrivial and unipotent. A continuous class of `H¹(G, M)` restricting
to zero on `ker ρ ∩ ker χ` and on `I` is zero. -/
theorem eq_zero_of_explicitRes1_ker_inf_ker_eq_zero_of_range_eq_mapGL {G : Type u} [Group G]
    [TopologicalSpace G] {M : Type v} [AddCommGroup M] [DistribMulAction G M] [TopologicalSpace M]
    [IsTopologicalAddGroup M] [ContinuousSMul G M] {k : Type u} [CommRing k] {p : ℕ}
    [Fact p.Prime] {K : Type*} [CommRing K] [Algebra (ZMod p) K] (hp2 : p ≠ 2)
    (ρ : G →* GL (Fin 2) k) {f : k →+* K} (hf : Function.Injective f) (Q : GL (Fin 2) K)
    (hρ : ((MulAut.conj Q).toMonoidHom.comp ((GeneralLinearGroup.map f).comp ρ)).range =
      (SpecialLinearGroup.mapGL K : SL(2, ZMod p) →* GL (Fin 2) K).range)
    (ψ : M ≃+ LinearMap.ker (traceLinearMap (Fin 2) k k))
    (hψ : ∀ (g : G) (m : M), ψ (g • m) = adZeroRepresentation ρ g (ψ m))
    {C : Type*} [Group C] [IsMulCommutative C] (χ : G →* C) {I : Subgroup G}
    (hI : I.map ρ ≠ ⊥) (hIu : ∀ g ∈ I, IsNilpotent ((ρ g : Matrix (Fin 2) (Fin 2) k) - 1))
    {x : H1 G M} (hj : explicitRes1 G M (ρ.ker ⊓ χ.ker) x = 0)
    (hIx : explicitRes1 G M I x = 0) : x = 0 := by
  let B := Rep.of (adZeroRepresentation ρ)
  have hres (S : Subgroup G) (hS : explicitRes1 G M S x = 0) :
      (resNatTrans k S.subtype 1).app B
        (explicitH1ToGroupCohomology (B := B) (.refl G) ψ hψ x) = 0 := by
    rw [resNatTrans_app]
    exact (explicitRes1_eq_zero_iff_map_explicitH1ToGroupCohomology_eq_zero (B := B) (.refl G) ψ
      hψ S S (.refl S) (fun _ ↦ rfl) x).1 hS
  refine explicitH1ToGroupCohomology_injective (B := B) (.refl G) ψ hψ ?_
  rw [map_zero]
  exact groupCohomology.eq_zero_of_resNatTrans_app_ker_inf_ker_eq_zero_of_range_eq_mapGL hp2 ρ hf
    Q hρ χ hI hIu (hres _ hj) (hres I hIx)

end ContCohomology

end TauCeti
