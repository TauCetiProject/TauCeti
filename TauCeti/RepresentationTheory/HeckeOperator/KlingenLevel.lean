/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Eigenspace.RootProjection
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Similitude.Borel.Cocharacter.Basic
public import TauCeti.NumberTheory.LocalField.Padic
public import TauCeti.RepresentationTheory.HeckeOperator.Basic
public import TauCeti.RepresentationTheory.Smooth.Induction.KlingenLevel
-- Non-public, used only in the proofs: the double cosets and the indices for the Klingen level, the
-- Iwasawa decomposition, the symplectic matrices permuting the basis vectors, and the general
-- results on double coset operators and `H`-maps.
import TauCeti.Algebra.Group.Subgroup.Pointwise
import TauCeti.GroupTheory.Index.NatCard
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Levi
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Similitude.Borel.Cocharacter.Index
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Similitude.Borel.Iwasawa
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.RepresentationTheory.Coinduced.Spherical
import TauCeti.RepresentationTheory.HeckeOperator.Charpoly
import TauCeti.RepresentationTheory.HeckeOperator.EquivariantMap
import TauCeti.RepresentationTheory.Intertwining.Subgroup
import TauCeti.RepresentationTheory.Stabilizer

/-!
# The Hecke operator at Klingen level on representations induced from the Borel subgroup of `GSp`

Let `𝒪` be a valuation ring with field of fractions `K`, let `ϖ : 𝒪` have nonzero image `π` in `K`,
and suppose that `𝒪 ⧸ (ϖ)` is finite, with `N` elements; for instance `𝒪 = ℤ_p` and `ϖ = p`. Let `B`
be the Borel subgroup of `GSp(l ⊕ l, K)`, let `Π` be the Klingen level at an index `i : l` for a
local homomorphism from `𝒪` to a field (`TauCeti.GSp.klingenLevel`), and let `t = μ_{inl i}(π)` for
the Klingen cocharacter `μ_{inl i}` (`TauCeti.GSp.klingenCocharacter`). For `GSp₄(ℚ_p)` this is
`t = diag(p², p, p, 1)`.

Let `χ` be a character of `B`, with values in the units of a commutative ring, that is trivial on
the intersection of `B` with the image of `GSp(l ⊕ l, 𝒪)`. The `Π`-invariants of the representation
induced from `χ` have a basis indexed by the basis vectors `e_j`, which represent the double cosets
in `B \ GSp(l ⊕ l, K) / Π`. In flag order the matrix of the double coset operator `[Π t Π]` is
triangular, and its characteristic polynomial is
```
∏ j, (X - N ^ s_j * χ(μ_j(π))),
```
where `s_j` is the sum of the weights of `μ_j` at the indices before `j.swap` in flag order:
`2g - a` for the `a`-th `e_j` among the first half of the basis and `a` for the `a`-th one among the
second half, counting from `0` (`TauCeti.GSp.sum_klingenWeight_inl`,
`TauCeti.GSp.sum_klingenWeight_inr`). The roots may coincide, and `[Π t Π]` need not be
diagonalizable. For the unramified principal series of `GSp₄(ℚ_p)` with Hecke parameters `α`, `β`,
`γ`, `δ`, where `α δ = β γ`, the roots are `p⁻¹ α β`, `p⁻¹ α γ`, `p⁻¹ β δ` and `p⁻¹ γ δ`
(`TauCeti.GSp.charpoly_doubleCosetOperator_klingenLevel_heckeParameterCharacter`).

If `i` is the least index, evaluation at `1` is an eigenmap of `[Π t Π]`, whose eigenvalue is the
root for `j = inl i`. If `χ` has values in a field and this root is different from the others, then
the projection of this isolated root (`Module.End.isolatedRootProjection`) maps the line of the
vectors that are invariant under `GSp(l ⊕ l, 𝒪)` isomorphically onto the eigenspace. The other roots
may coincide.

The theorems are stated for a representation `ρ` with a map `Φ` to the full coinduced
representation, such as the smooth induction with its inclusion.

## Main results

* `TauCeti.GSp.charpoly_doubleCosetOperator_klingenLevel`: the characteristic polynomial of
  `[Π t Π]` on the `Π`-invariants, and
  `TauCeti.GSp.charpoly_doubleCosetOperator_klingenLevel_toZMod`: the same for the smooth induction
  of an unramified character over `ℚ_p`.
* `TauCeti.GSp.bijOn_isolatedRootProjection_klingenLevel`: the projection of the spherical line to
  the eigenspace of the root for `j = inl i`, and
  `TauCeti.GSp.bijOn_isolatedRootProjection_klingenLevel_toZMod`: the same over `ℚ_p`.

## References

* V. Pilloni, *Higher coherent cohomology and `p`-adic modular forms of singular weights*, Duke
  Math. J. 169 (2020), no. 9, 1647–1807, Proposition 5.1.5.1 and Lemma 5.1.5.2, for `GSp₄(ℚ_p)` and
  distinct roots.
-/

public section

open Matrix Module Representation
open scoped Pointwise

namespace TauCeti

namespace GSp

variable {l : Type*} [Fintype l] [LinearOrder l]

section ValuationRing

variable {𝒪 K F : Type*} [CommRing 𝒪] [IsDomain 𝒪] [ValuationRing 𝒪] [Field K] [Algebra 𝒪 K]
  [IsFractionRing 𝒪 K] [Field F] {f : 𝒪 →+* F} [IsLocalHom f] {i : l} {ϖ : 𝒪} {π : Kˣ}

open Polynomial in
/-- **The characteristic polynomial of the Klingen Hecke operator.** Let `𝒪` be a valuation ring
with field of fractions `K`, let `ϖ : 𝒪` have nonzero image `π` in `K` with `𝒪 ⧸ (ϖ)` finite, and
let `Π` be the Klingen level at `i` for a local homomorphism from `𝒪` to a field. Let `χ` be a
character of the Borel subgroup of `GSp(l ⊕ l, K)`, trivial on the matrices that come from
`GSp(l ⊕ l, 𝒪)`, and let `ρ` be a representation with a map to the representation coinduced from `χ`
that is bijective on the `Π`-invariants. The characteristic polynomial of the double coset operator
of `μ_{inl i}(π)` on the `Π`-invariants of `ρ` is the product over `j` of
`X - |𝒪 ⧸ (ϖ)| ^ s_j χ(μ_j(π))`, where `s_j` is the sum of the weights of `μ_j` at the indices
before `j.swap` in flag order. -/
theorem charpoly_doubleCosetOperator_klingenLevel {A V : Type*} [CommRing A] [AddCommGroup V]
    [Module A V] {ρ : Representation A (GSp l K) V} {χ : borel l K →* Aˣ}
    (hχ : ∀ b : borel l K, (b : GSp l K) ∈ (map l (algebraMap 𝒪 K)).range → χ b = 1)
    {Φ : IntertwiningMap ρ ((ofLinearCharacter χ).coind (borel l K).subtype)}
    (hΦ : Set.BijOn Φ
      (invariants (ρ.comp ((klingenLevel l f i).map (map l (algebraMap 𝒪 K))).subtype))
      (invariants (((ofLinearCharacter χ).coind (borel l K).subtype).comp
        ((klingenLevel l f i).map (map l (algebraMap 𝒪 K))).subtype)))
    (hπ : algebraMap 𝒪 K ϖ = π) [Finite (𝒪 ⧸ Ideal.span {ϖ})]
    [Module.Free A (invariants (ρ.comp
      ((klingenLevel l f i).map (map l (algebraMap 𝒪 K))).subtype))]
    [Module.Finite A (invariants (ρ.comp
      ((klingenLevel l f i).map (map l (algebraMap 𝒪 K))).subtype))]
    {U : Module.End A (invariants (ρ.comp
      ((klingenLevel l f i).map (map l (algebraMap 𝒪 K))).subtype))}
    (hU : ∀ v, (U v : V) = ρ.doubleCosetOperator
      ((klingenLevel l f i).map (map l (algebraMap 𝒪 K)))
        (klingenCocharacter l K (Sum.inl i) π) v) :
    U.charpoly = ∏ j : l ⊕ l, (X - C ((Nat.card (𝒪 ⧸ Ideal.span {ϖ}) : A) ^
      (∑ d with flagRank l d < flagRank l j.swap, klingenWeight j d) *
        (χ ⟨klingenCocharacter l K j π, klingenCocharacter_mem_borel j π⟩ : A))) := by
  have hinj := IsFractionRing.injective 𝒪 K
  choose w₀ hw₀ u hu₀ using
    GLSymplectic.exists_mulVec_single_eq_single_and_swap (R := 𝒪) (Sum.inl i)
  let w (j : l ⊕ l) : GSp l 𝒪 := Subgroup.inclusion (GLSymplectic_le_GSp l 𝒪) (w₀ j)
  have hw (j) : (w j : GL (l ⊕ l) 𝒪).val *ᵥ Pi.single (Sum.inl i) 1 = Pi.single j 1 := hw₀ j
  have hu (j) : (w j : GL (l ⊕ l) 𝒪).val *ᵥ Pi.single (Sum.inr i) 1 = Pi.single j.swap (u j : 𝒪) :=
    hu₀ j
  have hbij := bijective_mk_borel_map_klingenLevel (K := K) f hw
  have := isFiniteRelIndex_conjAct_klingenCocharacter (K := K) (f := f) i hinj hπ
  -- Evaluation at the representatives of the double cosets identifies the invariants with the
  -- functions on the basis vectors.
  have hl : Function.Bijective fun (v : invariants (ρ.comp
      ((klingenLevel l f i).map (map l (algebraMap 𝒪 K))).subtype)) j ↦
        ((ofLinearCharacter χ).coindEvalOne _).comp (Φ.res (borel l K).subtype)
          (ρ (map l (algebraMap 𝒪 K) (w j)) v) := by
    convert ((ofLinearCharacter χ).invariantsCoindEquivFun hbij fun _ _ hh ↦
      apply_eq_one_of_conj_mem_map (fun b hb ↦ (ofLinearCharacter_apply_eq_one_iff χ).2 (hχ b hb)) _
        hh).bijective.comp (Set.BijOn.bijective hΦ) with _ v j
    simp [Φ.isIntertwining]
  rw [IntertwiningMap.charpoly_doubleCosetOperator _ hl hbij.2
    (s := fun j ↦ ⟨klingenCocharacter l K j π, klingenCocharacter_mem_borel j π⟩)
    (fun j ↦ congrArg _ (map_mul_klingenCocharacter_eq (algebraMap 𝒪 K) (a := Sum.inl i) (hw j)
      (hu j) π).symm) (flagRank_injective l)
    (fun j m k ↦ flagRank_le_of_mk_eq_mk_mul_klingenCocharacter hinj hπ (hw j) (hw m))
    (fun j k ↦ exists_mem_map_klingenLevel_of_mk_eq_mk_mul_klingenCocharacter hinj hπ (hw j)
      (hu j)) hU]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [relIndex_conjAct_klingenCocharacter hinj hπ (hw j) (hu j), Nat.cast_pow]

open Polynomial in
/-- **The isolated spherical refinement at Klingen level.** Let `𝒪`, `K`, `ϖ`, `π`, `Π` and `χ` be
as in `TauCeti.GSp.charpoly_doubleCosetOperator_klingenLevel`, with `χ` valued in a field, and let
`i` be the least index. Let `ρ` be a representation with an injective map to the representation
coinduced from `χ` whose image contains the `Π`-invariants. Let `U` be the double coset operator of
`μ_{inl i}(π)` on the `Π`-invariants of `ρ`, and let `a_j` be the roots of its characteristic
polynomial. If `a_{inl i}` differs from the other roots, then the projection `q(a_{inl i})⁻¹ q(U)`,
where `q` is the product of the `X - a_j` for `j ≠ inl i`, maps the `GSp(l ⊕ l, 𝒪)`-invariants
bijectively onto the `a_{inl i}`-eigenspace of `U`. The other roots may coincide. -/
theorem bijOn_isolatedRootProjection_klingenLevel {k V : Type*} [Field k] [AddCommGroup V]
    [Module k V] {ρ : Representation k (GSp l K) V} {χ : borel l K →* kˣ}
    (hχ : ∀ b : borel l K, (b : GSp l K) ∈ (map l (algebraMap 𝒪 K)).range → χ b = 1)
    {Φ : IntertwiningMap ρ ((ofLinearCharacter χ).coind (borel l K).subtype)}
    (hΦ : Function.Injective Φ)
    (hΦ' : ∀ w ∈ invariants (((ofLinearCharacter χ).coind (borel l K).subtype).comp
      ((klingenLevel l f i).map (map l (algebraMap 𝒪 K))).subtype), ∃ v, Φ v = w)
    (hi : IsBot i) (hπ : algebraMap 𝒪 K ϖ = π) [Finite (𝒪 ⧸ Ideal.span {ϖ})]
    {U : Module.End k (invariants (ρ.comp
      ((klingenLevel l f i).map (map l (algebraMap 𝒪 K))).subtype))}
    (hU : ∀ v, (U v : V) = ρ.doubleCosetOperator
      ((klingenLevel l f i).map (map l (algebraMap 𝒪 K)))
        (klingenCocharacter l K (Sum.inl i) π) v) {a : l ⊕ l → k}
    (ha : ∀ j, a j = (Nat.card (𝒪 ⧸ Ideal.span {ϖ}) : k) ^
      (∑ d with flagRank l d < flagRank l j.swap, klingenWeight j d) *
        (χ ⟨klingenCocharacter l K j π, klingenCocharacter_mem_borel j π⟩ : k))
    (hne : ∀ j ≠ Sum.inl i, a j ≠ a (Sum.inl i)) :
    Set.BijOn (U.isolatedRootProjection (a (Sum.inl i))
        (∏ j ∈ Finset.univ.erase (Sum.inl i), (X - C (a j))))
      ((invariants (ρ.comp (map l (algebraMap 𝒪 K)).range.subtype)).submoduleOf
        (invariants (ρ.comp ((klingenLevel l f i).map (map l (algebraMap 𝒪 K))).subtype)))
      (U.eigenspace (a (Sum.inl i))) := by
  have hinj := IsFractionRing.injective 𝒪 K
  have hle : (klingenLevel l f i).map (map l (algebraMap 𝒪 K)) ≤ (map l (algebraMap 𝒪 K)).range :=
    Subgroup.map_le_range _ _
  have hbij := IntertwiningMap.bijOn_invariants hΦ hΦ'
  -- The invariants are finite-dimensional, because those of the coinduced representation are.
  have : FiniteDimensional k (invariants (((ofLinearCharacter χ).coind (borel l K).subtype).comp
      ((klingenLevel l f i).map (map l (algebraMap 𝒪 K))).subtype)) := .of_finrank_pos <| by
    rw [finrank_invariants_coind_borel_klingenLevel f i _ fun b hb ↦
      (ofLinearCharacter_apply_eq_one_iff χ).2 (hχ b hb), finrank_self, mul_one]
    exact Nat.mul_pos two_pos (Fintype.card_pos_iff.2 ⟨i⟩)
  have : FiniteDimensional k (invariants (ρ.comp
      ((klingenLevel l f i).map (map l (algebraMap 𝒪 K))).subtype)) :=
    .equiv (LinearEquiv.ofBijective (Φ.toLinearMap.restrict hbij.mapsTo) hbij.bijective).symm
  have hUa : U.charpoly = (X - C (a (Sum.inl i))) *
      ∏ j ∈ Finset.univ.erase (Sum.inl i), (X - C (a j)) := by
    rw [charpoly_doubleCosetOperator_klingenLevel hχ hbij hπ hU,
      Finset.mul_prod_erase _ (fun j ↦ X - C (a j)) (Finset.mem_univ _)]
    exact Finset.prod_congr rfl fun j _ ↦ by rw [ha]
  refine IntertwiningMap.bijOn_isolatedRootProjection
    (((ofLinearCharacter χ).coindEvalOne (borel l K).subtype).comp (Φ.res (borel l K).subtype))
    (t := ⟨klingenCocharacter l K (Sum.inl i) π, klingenCocharacter_mem_borel _ π⟩)
    (fun P hP ↦ eq_bot_of_forall_mem_coindEvalOne_eq_zero hΦ hP) (fun g ↦ ?_) hle (fun h ↦ ?_)
    (coe_map_klingenLevel_subset_mul hi hinj hπ)
    (fun v _ ↦ by rw [ofLinearCharacter_apply, smul_eq_mul]) hU ?_ hUa ?_
  · obtain ⟨b, x, rfl⟩ := Subgroup.exists_mul_eq_of_mul_eq_univ
      (borel_mul_range_map_algebraMap_eq_univ l 𝒪 K) g
    exact ⟨b, b.property, x, x.property, rfl⟩
  · -- The spherical function with value `1` at `1` lies in the image of `Φ`.
    obtain ⟨φ, hφ, hφ₁⟩ := (ofLinearCharacter χ).exists_coindV_le_stabilizer_val_one_eq (w := 1)
      (K := (map l (algebraMap 𝒪 K)).range) fun b hb ↦ by simp [ofLinearCharacter_apply, hχ b hb]
    obtain ⟨v, rfl⟩ := hΦ' φ (mem_invariants_comp_subtype_iff.2 (hle.trans hφ))
    have hv : v ∈ invariants (ρ.comp (map l (algebraMap 𝒪 K)).range.subtype) :=
      mem_invariants_comp_subtype_iff.2 (by rwa [Φ.stabilizer_apply_of_injective hΦ] at hφ)
    rw [h, Submodule.mem_bot] at hv
    simp [hv] at hφ₁
  · have h1 (b : l ⊕ l) : ((1 : GSp l 𝒪) : GL (l ⊕ l) 𝒪).val *ᵥ Pi.single b 1 = Pi.single b 1 := by
      rw [OneMemClass.coe_one, Units.val_one, one_mulVec]
    have h := relIndex_conjAct_klingenCocharacter (f := f) (i := i) (j := Sum.inl i) hinj hπ (h1 _)
      (h1 _)
    rw [map_one, one_mul, ConjAct.toConjAct_one, one_smul] at h
    rw [ha, Subgroup.relIndex_eq_relIndex_of_subset_mul inf_le_right
      (coe_map_klingenLevel_subset_mul hi hinj hπ), h, Nat.cast_pow]
  · rw [eval_prod, Finset.prod_ne_zero_iff]
    exact fun j hj ↦ by simpa [sub_eq_zero] using (hne j (Finset.ne_of_mem_erase hj)).symm

end ValuationRing

section Padic

variable {p : ℕ} [Fact p.Prime]

open Polynomial in
/-- **The characteristic polynomial of the Klingen Hecke operator over `ℚ_p`.** Let `χ` be a
character of `l ⊕ l → ℚ_pˣ` with values in the units of a commutative ring, trivial on
`l ⊕ l → ℤ_pˣ`, seen as a character of the Borel subgroup of `GSp(l ⊕ l, ℚ_p)` through the diagonal,
and let `ρ` be isomorphic to its smooth induction. The characteristic polynomial of the double coset
operator of `μ_{inl i}(p)` on the invariants of `ρ` under the Klingen parahoric subgroup is the
product over `j` of `X - p ^ s_j χ(p ^ w_j)`, where `w_j` are the weights of `μ_j` and `s_j` is
their sum over the indices before `j.swap` in flag order. -/
theorem charpoly_doubleCosetOperator_klingenLevel_toZMod {A V : Type*} [CommRing A]
    [AddCommGroup V] [Module A V] {ρ : Representation A (GSp l ℚ_[p]) V}
    {χ : (l ⊕ l → ℚ_[p]ˣ) →* Aˣ}
    (hχ : ∀ u : l ⊕ l → ℤ_[p]ˣ, χ (fun j ↦ Units.map (algebraMap ℤ_[p] ℚ_[p]) (u j)) = 1)
    (e : ρ.Equiv ((ofLinearCharacter (χ.comp (borelDiag l ℚ_[p]))).coind
      (borel l ℚ_[p]).subtype).smoothVectors.toRepresentation) {i : l}
    [Module.Free A (invariants (ρ.comp ((klingenLevel l (PadicInt.toZMod (p := p)) i).map
      (map l (algebraMap ℤ_[p] ℚ_[p]))).subtype))]
    [Module.Finite A (invariants (ρ.comp ((klingenLevel l (PadicInt.toZMod (p := p)) i).map
      (map l (algebraMap ℤ_[p] ℚ_[p]))).subtype))]
    {U : Module.End A (invariants (ρ.comp ((klingenLevel l (PadicInt.toZMod (p := p)) i).map
      (map l (algebraMap ℤ_[p] ℚ_[p]))).subtype))}
    (hU : ∀ v, (U v : V) = ρ.doubleCosetOperator
      ((klingenLevel l (PadicInt.toZMod (p := p)) i).map (map l (algebraMap ℤ_[p] ℚ_[p])))
        (klingenCocharacter l ℚ_[p] (Sum.inl i) (padicPrimeUnit p)) v) :
    U.charpoly = ∏ j : l ⊕ l, (X - C ((p : A) ^
      (∑ d with flagRank l d < flagRank l j.swap, klingenWeight j d) *
        (χ fun b ↦ padicPrimeUnit p ^ klingenWeight j b : A))) := by
  have := PadicInt.finite_quotient_span (p := p) (x := p) (NeZero.ne _)
  have hΦ : Function.Injective (((ofLinearCharacter (χ.comp (borelDiag l ℚ_[p]))).coind
      (borel l ℚ_[p]).subtype).smoothVectors.subtype.comp e.toIntertwiningMap) :=
    fun v w h ↦ EquivLike.injective e (Subtype.ext (by simpa using h))
  rw [charpoly_doubleCosetOperator_klingenLevel (χ := χ.comp (borelDiag l ℚ_[p]))
    (fun b hb ↦ map_borelDiag_eq_one_of_mem_range (IsFractionRing.injective _ _) hχ hb)
    (IntertwiningMap.bijOn_invariants hΦ fun w hw ↦ ⟨e.symm ⟨w,
      invariants_le_toSubmodule_smoothVectors (isOpen_map_klingenLevel_toZMod i) hw⟩, by simp⟩)
    (ϖ := (p : ℤ_[p])) (by simp) hU]
  simp [PadicInt.natCard_quotient_span (p := p) (x := p) (NeZero.ne _), PadicInt.valuation_p]

open Polynomial in
/-- **The isolated spherical refinement at Klingen level over `ℚ_p`.** Let `χ` be a character of
`l ⊕ l → ℚ_pˣ` with values in the units of a field, trivial on `l ⊕ l → ℤ_pˣ`, seen as a character
of the Borel subgroup of `GSp(l ⊕ l, ℚ_p)` through the diagonal, and let `ρ` be isomorphic to its
smooth induction. Let `i` be the least index, and let `U` be the double coset operator of
`μ_{inl i}(p)` on the invariants of `ρ` under the Klingen parahoric subgroup, with the roots `a_j`
of `TauCeti.GSp.charpoly_doubleCosetOperator_klingenLevel_toZMod`. If `a_{inl i}` differs from the
other roots, then the projection of the isolated root `a_{inl i}` maps the
`GSp(l ⊕ l, ℤ_p)`-invariants bijectively onto the `a_{inl i}`-eigenspace of `U`. -/
theorem bijOn_isolatedRootProjection_klingenLevel_toZMod {k V : Type*} [Field k] [AddCommGroup V]
    [Module k V] {ρ : Representation k (GSp l ℚ_[p]) V} {χ : (l ⊕ l → ℚ_[p]ˣ) →* kˣ}
    (hχ : ∀ u : l ⊕ l → ℤ_[p]ˣ, χ (fun j ↦ Units.map (algebraMap ℤ_[p] ℚ_[p]) (u j)) = 1)
    (e : ρ.Equiv ((ofLinearCharacter (χ.comp (borelDiag l ℚ_[p]))).coind
      (borel l ℚ_[p]).subtype).smoothVectors.toRepresentation) {i : l} (hi : IsBot i)
    {U : Module.End k (invariants (ρ.comp ((klingenLevel l (PadicInt.toZMod (p := p)) i).map
      (map l (algebraMap ℤ_[p] ℚ_[p]))).subtype))}
    (hU : ∀ v, (U v : V) = ρ.doubleCosetOperator
      ((klingenLevel l (PadicInt.toZMod (p := p)) i).map (map l (algebraMap ℤ_[p] ℚ_[p])))
        (klingenCocharacter l ℚ_[p] (Sum.inl i) (padicPrimeUnit p)) v) {a : l ⊕ l → k}
    (ha : ∀ j, a j = (p : k) ^ (∑ d with flagRank l d < flagRank l j.swap, klingenWeight j d) *
      (χ fun b ↦ padicPrimeUnit p ^ klingenWeight j b : k))
    (hne : ∀ j ≠ Sum.inl i, a j ≠ a (Sum.inl i)) :
    Set.BijOn (U.isolatedRootProjection (a (Sum.inl i))
        (∏ j ∈ Finset.univ.erase (Sum.inl i), (X - C (a j))))
      ((invariants (ρ.comp (map l (algebraMap ℤ_[p] ℚ_[p])).range.subtype)).submoduleOf
        (invariants (ρ.comp ((klingenLevel l (PadicInt.toZMod (p := p)) i).map
          (map l (algebraMap ℤ_[p] ℚ_[p]))).subtype)))
      (U.eigenspace (a (Sum.inl i))) := by
  have := PadicInt.finite_quotient_span (p := p) (x := p) (NeZero.ne _)
  refine bijOn_isolatedRootProjection_klingenLevel (χ := χ.comp (borelDiag l ℚ_[p]))
    (Φ := ((ofLinearCharacter (χ.comp (borelDiag l ℚ_[p]))).coind
      (borel l ℚ_[p]).subtype).smoothVectors.subtype.comp e.toIntertwiningMap)
    (fun b hb ↦ map_borelDiag_eq_one_of_mem_range (IsFractionRing.injective _ _) hχ hb)
    (fun v w h ↦ EquivLike.injective e (Subtype.ext (by simpa using h)))
    (fun w hw ↦ ⟨e.symm ⟨w,
      invariants_le_toSubmodule_smoothVectors (isOpen_map_klingenLevel_toZMod i) hw⟩, by simp⟩)
    hi (ϖ := (p : ℤ_[p])) (by simp) hU (fun j ↦ ?_) hne
  simp [ha, PadicInt.natCard_quotient_span (p := p) (x := p) (NeZero.ne _), PadicInt.valuation_p]

end Padic

end GSp

end TauCeti
