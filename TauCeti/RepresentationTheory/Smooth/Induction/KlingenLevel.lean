/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Similitude.Borel.KlingenLevel
public import TauCeti.RepresentationTheory.LinearCharacter.Basic
public import TauCeti.RepresentationTheory.Smooth.Induction.Invariants
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.SymplecticSimilitude
-- Non-public, used only in the proofs: the maximal ideal of `ℤ_p` is open, and reduction modulo `p`
-- is a local homomorphism.
import Mathlib.Topology.Algebra.Ring.Compact
import TauCeti.NumberTheory.Padics.RingHoms

/-!
# Klingen invariants of representations induced from the Borel subgroup of `GSp`

Let `𝒪` be a valuation ring with field of fractions `K`, and `f : 𝒪 →+* F` a local homomorphism to
a field, for instance `ℤ_p → 𝔽_p`. Let `B` be the Borel subgroup of `GSp(l ⊕ l)`
(`TauCeti.GSp.borel`) and `Π(f)` the Klingen level (`TauCeti.GSp.klingenLevel`), the similitudes
over `𝒪` whose reduction along `f` stabilises the line of a basis vector `e_i`.

Let `σ` be a representation of `B(K)` on a free module `W`, trivial on the matrices in `B(K)` that
come from `GSp(l ⊕ l, 𝒪)`. The double coset space `B(K) \ GSp(l ⊕ l, K) / Π(f)` has `2g` elements,
where `g` is the number of elements of `l`, and they are represented by matrices over `𝒪`
(`TauCeti.GSp.bijective_mk_borel_map_klingenLevel`). So evaluation at the representatives identifies
the `Π(f)`-invariants of the representation coinduced from `σ` with `2g` copies of `W`. If `Π(f)` is
open in `GSp(l ⊕ l, K)`, these invariants are smooth vectors, and the smooth induction of `σ` has
the same `Π(f)`-invariants.

For `K = ℚ_p`, `f` the reduction modulo `p` and `σ` an unramified character of the diagonal torus,
the Klingen invariants have dimension `2g`. For `GSp₄(ℚ_p)` the dimension is `4`.

## Main results

* `TauCeti.GSp.finrank_invariants_coind_borel_klingenLevel`: the Klingen invariants of the
  representation coinduced from `σ` have dimension `2g · dim W`.
* `TauCeti.GSp.finrank_invariants_smoothVectors_coind_borel_klingenLevel`: the same for the smooth
  induction of `σ`.
* `TauCeti.GSp.isOpen_map_klingenLevel_toZMod`: the Klingen parahoric subgroup is open in
  `GSp(l ⊕ l, ℚ_p)`.
* `TauCeti.GSp.finrank_invariants_smoothVectors_coind_borelDiag_klingenLevel_toZMod`: for an
  unramified character of the diagonal torus over `ℚ_p`, the dimension is `2g`.

## References

* V. Pilloni, *Higher coherent cohomology and `p`-adic modular forms of singular weights*, Duke
  Math. J. 169 (2020), no. 9, 1647–1807, Proposition 5.1.5.1, for `GSp₄(ℚ_p)`.
-/

public section

open Matrix Module Representation Topology

namespace TauCeti

namespace GSp

variable {l : Type*} [Fintype l] [LinearOrder l] {A : Type*} [CommRing A]

section Coinduced

variable {𝒪 K W : Type*} [CommRing 𝒪] [Field K] [Algebra 𝒪 K] [AddCommGroup W] [Module A W]
  {σ : Representation A (borel l K) W}

/-- If `σ` is trivial on the elements of `B(K)` that come from `GSp(l ⊕ l, 𝒪)`, then it is trivial
on the elements of `B(K)` whose conjugate by the image of a similitude over `𝒪` comes from a
subgroup `Γ` of `GSp(l ⊕ l, 𝒪)`. -/
theorem apply_eq_one_of_conj_mem_map
    (hσ : ∀ b : borel l K, (b : GSp l K) ∈ (map l (algebraMap 𝒪 K)).range → σ b = 1)
    {Γ : Subgroup (GSp l 𝒪)} (γ : GSp l 𝒪) {b : borel l K}
    (hb : (map l (algebraMap 𝒪 K) γ)⁻¹ * b * map l (algebraMap 𝒪 K) γ ∈
      Γ.map (map l (algebraMap 𝒪 K))) :
    σ b = 1 := by
  have hγ : map l (algebraMap 𝒪 K) γ ∈ (map l (algebraMap 𝒪 K)).range := ⟨γ, rfl⟩
  exact hσ b <| (Subgroup.mul_mem_cancel_left _ (inv_mem hγ)).1
    ((Subgroup.mul_mem_cancel_right _ hγ).1 (Subgroup.map_le_range _ _ hb))

end Coinduced

section ValuationRing

variable [Nontrivial A] {𝒪 K F W : Type*} [CommRing 𝒪] [IsDomain 𝒪] [ValuationRing 𝒪] [Field K]
  [Algebra 𝒪 K] [IsFractionRing 𝒪 K] [Field F] [AddCommGroup W] [Module A W] [Module.Free A W]

/-- **Klingen invariants of a representation coinduced from the Borel subgroup.** Let `𝒪` be a
valuation ring with field of fractions `K`, `f` a local homomorphism from `𝒪` to a field, and `σ` a
representation of the Borel subgroup over `K` on a free module `W` over a nontrivial ring, trivial
on the matrices that come from `GSp(l ⊕ l, 𝒪)`. The vectors of the representation coinduced from
`σ` that are invariant under the Klingen level `Π(f)` have dimension `2g · dim W`, where `g` is the
number of elements of `l`. -/
theorem finrank_invariants_coind_borel_klingenLevel (f : 𝒪 →+* F) [IsLocalHom f] (i : l)
    (σ : Representation A (borel l K) W)
    (hσ : ∀ b : borel l K, (b : GSp l K) ∈ (map l (algebraMap 𝒪 K)).range → σ b = 1) :
    finrank A (invariants ((σ.coind (borel l K).subtype).comp
      ((klingenLevel l f i).map (map l (algebraMap 𝒪 K))).subtype)) =
        2 * Fintype.card l * finrank A W := by
  obtain ⟨w, -, hw⟩ := exists_bijective_mk_borel_map_klingenLevel (K := K) f i
  rw [σ.finrank_invariants_coind hw fun _ _ hb ↦ apply_eq_one_of_conj_mem_map hσ _ hb]
  simp [two_mul]

/-- **Klingen invariants of a smooth induction from the Borel subgroup.** Let `𝒪` be a valuation
ring whose field of fractions `K` is a topological ring, and let `f` be a local homomorphism from
`𝒪` to a field such that the image of the Klingen level `Π(f)` is open in `GSp(l ⊕ l, K)`. Let `σ`
be a representation of the Borel subgroup over `K` on a free module `W` over a nontrivial ring,
trivial on the matrices that come from `GSp(l ⊕ l, 𝒪)`. The vectors of the smooth induction of `σ`
that are invariant under `Π(f)` have dimension `2g · dim W`, where `g` is the number of elements of
`l`. -/
theorem finrank_invariants_smoothVectors_coind_borel_klingenLevel [TopologicalSpace K]
    [IsTopologicalRing K] {f : 𝒪 →+* F} [IsLocalHom f] {i : l}
    (hopen : IsOpen ((klingenLevel l f i).map (map l (algebraMap 𝒪 K)) : Set (GSp l K)))
    (σ : Representation A (borel l K) W)
    (hσ : ∀ b : borel l K, (b : GSp l K) ∈ (map l (algebraMap 𝒪 K)).range → σ b = 1) :
    finrank A (invariants (V := (σ.coind (borel l K).subtype).smoothVectors.toSubmodule)
      ((σ.coind (borel l K).subtype).smoothVectors.toRepresentation.comp
        ((klingenLevel l f i).map (map l (algebraMap 𝒪 K))).subtype)) =
          2 * Fintype.card l * finrank A W := by
  rw [((σ.coind (borel l K).subtype).invariantsSmoothVectorsEquiv hopen).finrank_eq,
    finrank_invariants_coind_borel_klingenLevel f i σ hσ]

end ValuationRing

section Padic

variable {p : ℕ} [Fact p.Prime]

/-- The Klingen parahoric subgroup is open in `GSp(l ⊕ l, ℚ_p)`. -/
theorem isOpen_map_klingenLevel_toZMod (i : l) :
    IsOpen ((klingenLevel l (PadicInt.toZMod (p := p)) i).map
      (map l (algebraMap ℤ_[p] ℚ_[p])) : Set (GSp l ℚ_[p])) := by
  have hcoe : IsOpenEmbedding (algebraMap ℤ_[p] ℚ_[p]) := PadicInt.isOpenEmbedding_coe
  have hker : IsOpen (RingHom.ker (PadicInt.toZMod (p := p)) : Set ℤ_[p]) := by
    rw [PadicInt.ker_toZMod]
    exact IsLocalRing.isOpen_maximalIdeal ℤ_[p]
  rw [Subgroup.coe_map]
  exact (isOpenEmbedding_map hcoe).isOpenMap _ (isOpen_klingenLevel hker i)

/-- **Klingen invariants of an unramified principal series.** Let `χ` be a character of
`l ⊕ l → ℚ_pˣ` with values in the units of a nontrivial commutative ring, trivial on
`l ⊕ l → ℤ_pˣ`, seen as a character of the Borel subgroup of `GSp(l ⊕ l, ℚ_p)` through the
diagonal. The vectors of its smooth induction that are invariant under the Klingen parahoric
subgroup have dimension `2g`, where `g` is the number of elements of `l`. -/
theorem finrank_invariants_smoothVectors_coind_borelDiag_klingenLevel_toZMod [Nontrivial A]
    {χ : (l ⊕ l → ℚ_[p]ˣ) →* Aˣ}
    (hχ : ∀ u : l ⊕ l → ℤ_[p]ˣ, χ (fun j ↦ Units.map (algebraMap ℤ_[p] ℚ_[p]) (u j)) = 1)
    (i : l) :
    letI σ := ofLinearCharacter (χ.comp (borelDiag l ℚ_[p]))
    finrank A (invariants (V := (σ.coind (borel l ℚ_[p]).subtype).smoothVectors.toSubmodule)
      ((σ.coind (borel l ℚ_[p]).subtype).smoothVectors.toRepresentation.comp
        ((klingenLevel l (PadicInt.toZMod (p := p)) i).map
          (map l (algebraMap ℤ_[p] ℚ_[p]))).subtype)) = 2 * Fintype.card l := by
  rw [finrank_invariants_smoothVectors_coind_borel_klingenLevel (isOpen_map_klingenLevel_toZMod i) _
    fun b hb ↦ (ofLinearCharacter_apply_eq_one_iff (χ.comp (borelDiag l ℚ_[p]))).2
      (map_borelDiag_eq_one_of_mem_range (IsFractionRing.injective ℤ_[p] ℚ_[p]) hχ hb),
    finrank_self, mul_one]

end Padic

end GSp

end TauCeti
