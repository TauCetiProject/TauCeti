/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Defs
public import TauCeti.RepresentationTheory.Homological.ContCohomology.ExplicitFunctoriality
public import TauCeti.RepresentationTheory.Homological.ContCohomology.H1.Evaluation
public import TauCeti.RepresentationTheory.OfGL
import TauCeti.RepresentationTheory.Homological.ContCohomology.GroupCohomologyIso.Basic
import TauCeti.RepresentationTheory.Homological.GroupCohomology.SpecialLinearGroup.UnipotentDetection
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Field.ZMod
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.MapGL
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Perfect
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.OfGL.SpecialLinear

/-!
# Unipotent subgroups detect continuous adjoint classes of an image `SL(2, 𝔽_p)`

Let `p` be an odd prime and `ρ : G →* GL₂(k)` a representation of a topological group whose image
is conjugate to `SL(2, 𝔽_p)`, possibly only after an injective change of coefficients. Let `χ` be
an abelian character of `G` and `I` a subgroup on which `ρ` is nontrivial and unipotent. A
continuous class of `H¹(G, ad⁰ ρ)` is zero once it restricts to zero on `ker ρ ∩ ker χ` and on `I`
(`TauCeti.ContCohomology.eq_zero_of_explicitRes1_ker_inf_ker_eq_zero_of_range_eq_range_mapGL`).
This follows from the statement for abstract group cohomology, because the comparison map from
continuous to abstract `H¹` is injective and commutes with restriction.

The intended application is to a residual Galois representation `ρ : G_F →* GL₂(k)` with image
conjugate to `SL(2, 𝔽₅)`, the mod `5 ^ N` cyclotomic character `χ`, and the inertia group
`I = I_v` at a place `v ∤ 5` where `ρ(I_v)` is nontrivial and unipotent. There `ker ρ ∩ ker χ`
is the absolute Galois group of `L(μ_{5^N})`, for `L` the field cut out by `ρ`, and the theorem
says that a class of `H¹(G_F, ad⁰ ρ)` vanishing on that group and unramified at `v` is zero.

For `p ≥ 5` and coefficients in a field, a nonzero class unramified at `v` is moreover detected by
a single element: for every `g ∈ G` there is `σ` with `χ σ = 1` and `ρ σ = ρ g` at which the class
does not lie in `(σ - 1) ad⁰ ρ`
(`TauCeti.ContCohomology.H1.exists_evalCoinvariants_ne_zero_of_range_eq_range_mapGL`). Such `σ`
exist because `SL(2, 𝔽_p)` is perfect, so the kernel of `χ` meets every fibre of `ρ`; the class is
detected because `ad⁰ ρ` is irreducible and `Ad(ρ σ) - 1` is never surjective on it. By
Chebotarev's density theorem, Frobenius elements near `σ` then give the auxiliary primes of the
Taylor–Wiles method.

## References

* CaptainSude (pseudonymous), *Every elliptic curve over a CM number field is modular*,
  GitHub release v1.0.0 (2026), Lemma 3.3, and the proof of Lemma 3.4 for the detection over every
  fibre.
-/

public section

universe u v

open Matrix _root_.groupCohomology
open scoped MatrixGroups

namespace TauCeti

namespace ContCohomology

/-- **The continuous form of the detection theorem.** Let `p` be an odd prime, `G` a topological
group and `ρ : G →* GL₂(k)` whose image is conjugate to `SL(2, 𝔽_p)` after an injective change of
coefficients `f : k →+* K` to an `𝔽_p`-algebra. Let `M` be a topological `G`-module identified
with `ad⁰ ρ` by an equivariant additive isomorphism `ψ`, `χ` an abelian character of `G` and `I`
a subgroup on which `ρ` is nontrivial and unipotent. A continuous class of `H¹(G, M)` restricting
to zero on `ker ρ ∩ ker χ` and on `I` is zero. -/
theorem eq_zero_of_explicitRes1_ker_inf_ker_eq_zero_of_range_eq_range_mapGL {G : Type u} [Group G]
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
  exact groupCohomology.eq_zero_of_resNatTrans_app_ker_inf_ker_eq_zero_of_range_eq_range_mapGL hp2 ρ
    hf Q hρ χ hI hIu (hres _ hj) (hres I hIx)

/-- **A class unramified on a unipotent subgroup is detected over every fibre of `ρ`.** Let
`p ≥ 5` be prime, `k` a field and `ρ : G →* GL₂(k)` whose image is conjugate to `SL(2, 𝔽_p)` after
a change of coefficients `f : k →+* K` to a field `K` of characteristic `p`. Let `M` be a
topological `G`-module identified with `ad⁰ ρ` by an equivariant `k`-linear isomorphism `ψ`, `χ`
an abelian character of `G` and `I` a subgroup on which `ρ` is nontrivial and unipotent. If
`x ≠ 0` restricts to zero on `I`, then for every `g ∈ G` there is `σ` with `χ σ = 1` and
`ρ σ = ρ g` such that `H1.evalCoinvariants σ x ≠ 0`, that is, no cocycle representing `x` takes a
value in `(σ - 1) M` at `σ`. -/
theorem H1.exists_evalCoinvariants_ne_zero_of_range_eq_range_mapGL {G : Type u} [Group G]
    [TopologicalSpace G] {M : Type v} [AddCommGroup M] [DistribMulAction G M] [TopologicalSpace M]
    [IsTopologicalAddGroup M] [ContinuousSMul G M] {k : Type u} [Field k] [Module k M] {p : ℕ}
    [Fact p.Prime] {K : Type*} [Field K] [Algebra (ZMod p) K] (hp : 5 ≤ p)
    (ρ : G →* GL (Fin 2) k) (f : k →+* K) (Q : GL (Fin 2) K)
    (hρ : ((MulAut.conj Q).toMonoidHom.comp ((GeneralLinearGroup.map f).comp ρ)).range =
      (SpecialLinearGroup.mapGL K : SL(2, ZMod p) →* GL (Fin 2) K).range)
    (ψ : M ≃ₗ[k] LinearMap.ker (traceLinearMap (Fin 2) k k))
    (hψ : ∀ (g : G) (m : M), ψ (g • m) = adZeroRepresentation ρ g (ψ m))
    {C : Type*} [CommGroup C] (χ : G →* C) {I : Subgroup G}
    (hI : I.map ρ ≠ ⊥) (hIu : ∀ g ∈ I, IsNilpotent ((ρ g : Matrix (Fin 2) (Fin 2) k) - 1))
    {x : H1 G M} (hx : x ≠ 0) (hIx : explicitRes1 G M I x = 0) (g : G) :
    ∃ σ, χ σ = 1 ∧ ρ σ = ρ g ∧ H1.evalCoinvariants σ x ≠ 0 := by
  have : SMulCommClass G k M := ⟨fun g a m ↦ ψ.injective (by simp [hψ])⟩
  have h2 : (2 : K) ≠ 0 := by
    have : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
    exact ((CharP.isUnit_ofNat_iff (R := K) (Fact.out : p.Prime)).2 fun h ↦
      absurd (Nat.le_of_dvd two_pos h) (by omega)).ne_zero
  have : (Representation.ofDistribMulAction k G M).IsIrreducible :=
    Representation.isIrreducible_of_linearEquiv ψ.symm (fun g X ↦ ψ.injective (by simp [hψ]))
      (isIrreducible_adZeroRepresentation_of_range_mapGL_le h2 hρ.ge)
  -- The class survives on `ker ρ ∩ ker χ`, a normal subgroup acting trivially on `M`.
  have hN : explicitRes1 G M (ρ.ker ⊓ χ.ker) x ≠ 0 := fun hj ↦ hx <|
    eq_zero_of_explicitRes1_ker_inf_ker_eq_zero_of_range_eq_range_mapGL (by omega) ρ f.injective
      Q hρ ψ.toAddEquiv hψ χ hI hIu hj hIx
  -- Since `SL(2, 𝔽_p)` is perfect, some `σ ∈ ker χ` has `ρ σ = ρ g`.
  have : Group.IsPerfect SL(2, ZMod p) := ⟨SpecialLinearGroup.commutator_eq_top_of_four_le_natCard
    (by rw [Nat.card_zmod]; omega)⟩
  obtain ⟨σ, hσ, hσg⟩ := exists_mem_ker_apply_eq_of_range_eq_range_mapGL f.injective hρ χ g
  obtain ⟨n, hn, hne⟩ := H1.exists_evalCoinvariants_mul_ne_zero (k := k) (g := σ)
    (fun n m ↦ ψ.injective <| by
      rw [hψ, adZeroRepresentation_eq_one_of_mem_center ρ
        (by rw [MonoidHom.mem_ker.1 n.property.1]; exact one_mem _), one_apply_eq_self]) hN
    fun htop ↦ range_adZeroRepresentation_sub_one_ne_top ρ σ <| LinearMap.range_eq_top.2 fun X ↦ by
      obtain ⟨m, hm⟩ := LinearMap.range_eq_top.1 htop (ψ.symm X)
      exact ⟨ψ m, by simpa [hψ] using congrArg ψ hm⟩
  exact ⟨n * σ, by simp [MonoidHom.mem_ker.1 hn.2, MonoidHom.mem_ker.1 hσ],
    by simp [MonoidHom.mem_ker.1 hn.1, hσg], hne⟩

end ContCohomology

end TauCeti
