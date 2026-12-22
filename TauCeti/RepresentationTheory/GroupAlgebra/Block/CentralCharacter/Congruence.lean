/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.FDRep
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.RepresentationTheory.CharacterTable.ClassSum.CenterMap
public import TauCeti.RepresentationTheory.GroupAlgebra.Block.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import TauCeti.RepresentationTheory.AsModule
import TauCeti.RepresentationTheory.CharacterTable.ClassSum.Representation
import TauCeti.RepresentationTheory.GroupAlgebra.Block.CentralCharacter
import TauCeti.RepresentationTheory.GroupAlgebra.Block.Lift
import TauCeti.RepresentationTheory.GroupAlgebra.Block.Principal
import TauCeti.RepresentationTheory.GroupAlgebra.Split
import TauCeti.RepresentationTheory.Induction.Cyclotomic.SplittingField
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RingTheory.LocalRing.Basic
import TauCeti.RingTheory.Semisimple.CentralCharacter

/-!
# Blocks and congruences of central characters

Let `O` be an integrally closed Henselian local domain with maximal ideal `m`, for instance a
complete discrete valuation ring, let `K` be its field of fractions, of characteristic zero, and let
`G` be a finite group. An irreducible representation `V` of `G` over `K` lies in the block of `O[G]`
with idempotent `e_B` when the image of `e_B` in `K[G]` acts on `V` as the identity. If `K` splits
`G`, two irreducible representations `V` and `W` lie in one block exactly when, for every `g ∈ G`
with conjugacy class `C`, the element `|C| (χ_V(g)/χ_V(1) - χ_W(g)/χ_W(1))` of `K` lies in `m`.

Since `K` splits `G`, the centre `Z(K[G])` acts on `V` through a `K`-algebra homomorphism
`Z(K[G]) → K`, with value `|C| χ_V(g)/χ_V(1)` at the class sum of `C`. The centre `Z(O[G])` is a
finite `O`-algebra and `O` is integrally closed, so this restricts to an `O`-algebra homomorphism
`ω_V : Z(O[G]) → O`, and `V` lies in the block `B` exactly when `ω_V(e_B) = 1`. The class sums span
`Z(O[G])`, so the criterion is the statement that `ω_V` and `ω_W` take the value `1` at a common
block idempotent exactly when they agree modulo `m`. This is
`TauCeti.exists_isBlockIdempotent_apply_eq_one_iff`, for any two `O`-algebra homomorphisms
`Z(O[G]) → O` over any Henselian local ring `O`. Modulo `m` they induce two characters of `Z(k[G])`,
for `k` the residue field. Each character of `Z(k[G])` takes the value `1` at exactly one block
idempotent of `k[G]`, and is determined by it, and the block idempotents of `k[G]` lift to `O[G]`.

The hypothesis that `K` splits `G` is needed: over `ℤ₂`, the only block of `ℤ₂[C₄]` is `1`, but the
irreducible representation of `C₄` over `ℚ₂` of dimension `2` has trace `0` at a generator, and the
difference from the trivial representation is `1 - 0`, which is not in `2ℤ₂`.

## Main results

* `TauCeti.exists_isBlockIdempotent_apply_eq_one_iff`: two `O`-algebra homomorphisms `Z(O[G]) → O`
  take the value `1` at a common block idempotent exactly when they agree on the class sums modulo
  the maximal ideal.
* `TauCeti.exists_algHom_algebraMap_apply_eq`: a character of `Z(K[G])` restricts to a character of
  `Z(O[G])` with values in `O`.
* `TauCeti.exists_blockIdempotent_iff_centralCharacter_congr_of_scalarSchur`: the criterion for two
  irreducible representations over a field `K` that splits `G`.
* `TauCeti.exists_blockIdempotent_iff_centralCharacter_congr`: the criterion when `K` contains a
  primitive root of unity of order the exponent of `G`.

## References

* B. Sambale, *Blocks of Finite Groups and Their Invariants*, Lecture Notes in Mathematics 2127,
  Definition 1.6, p. 15.
* P. Webb, *A Course in Finite Group Representation Theory*, §12.2, pp. 231–232.
* A. Martínez, *Modular representation theory of finite groups*, Definition 2.1, p. 9, and
  Theorem 2.12, pp. 15–16.
-/

public section

open CategoryTheory MonoidAlgebra IsLocalRing
open scoped MonoidAlgebra

namespace TauCeti

universe u v

/-! ### Characters of the centre of `O[G]` -/

section Local

variable {O G : Type*} [CommRing O] [IsLocalRing O] [HenselianRing O (maximalIdeal O)] [Group G]
  [Fintype G] [DecidableEq G]

/-- **Characters of `Z(O[G])` and blocks.** Let `O` be a Henselian local ring with maximal ideal
`m`. Two `O`-algebra homomorphisms `Z(O[G]) → O` take the value `1` at a common block idempotent of
`O[G]` exactly when they agree modulo `m` on every class sum. -/
theorem exists_isBlockIdempotent_apply_eq_one_iff (ω ω' : Subalgebra.center O O[G] →ₐ[O] O) :
    (∃ b : Subalgebra.center O O[G], IsBlockIdempotent b ∧ ω b = 1 ∧ ω' b = 1) ↔
      ∀ C : ConjClasses G, ω (classSumCenter C) - ω' (classSumCenter C) ∈ maximalIdeal O := by
  -- The induced characters `l` and `l'` of `Z(k[G])`, for `k` the residue field.
  obtain ⟨l, hl, -⟩ := existsUnique_algHom_centerMapRingHom (residue O) ω
  obtain ⟨l', hl', -⟩ := existsUnique_algHom_centerMapRingHom (residue O) ω'
  have hbij := bijOn_centerMapRingHom_isBlockIdempotent (G := G) (maximalIdeal O)
    residue_surjective ker_residue
  constructor
  · rintro ⟨b, hb, h, h'⟩ C
    have hll' : l = l' := (hbij.mapsTo hb).algHom_ext (by rw [hl, h, map_one])
      (by rw [hl', h', map_one])
    rw [← ker_residue, RingHom.mem_ker, map_sub, ← hl, ← hl', hll', sub_self]
  · intro h
    have hll' : l = l' := by
      refine AlgHom.toLinearMap_injective (classSumBasis.ext fun C ↦ ?_)
      have := h C
      rw [← ker_residue, RingHom.mem_ker, map_sub, sub_eq_zero, ← hl, ← hl',
        centerMapRingHom_classSumCenter] at this
      simpa using this
    -- The block of `k[G]` of `l = l'`, and its lift to `O[G]`.
    obtain ⟨c, ⟨hc, hlc⟩, -⟩ := existsUnique_isBlockIdempotent_apply_eq_one l
    obtain ⟨b, hb, rfl⟩ := hbij.surjOn hc
    -- An idempotent of `O` that is `1` modulo `m` is `1`.
    have key (φ : Subalgebra.center O O[G] →ₐ[O] O) (hφ : residue O (φ b) = 1) : φ b = 1 := by
      have hi : IsIdempotentElem (φ b) := hb.isIdempotentElem.map φ
      refine (hi.eq_zero_or_eq_one_of_isLocalRing).resolve_left fun h0 ↦ ?_
      simp [h0] at hφ
    exact ⟨b, hb, key ω (by rw [← hl, hlc]), key ω' (by rw [← hl', ← hll', hlc])⟩

end Local

section Integral

variable {O K G : Type*} [CommRing O] [IsIntegrallyClosed O] [Field K] [Algebra O K]
  [IsFractionRing O K] [Group G] [Finite G]

/-- **Characters of `Z(K[G])` are integral.** Let `O` be an integrally closed domain with field of
fractions `K`. Every `K`-algebra homomorphism `Z(K[G]) → K` restricts to an `O`-algebra homomorphism
`Z(O[G]) → O`, since `Z(O[G])` is a finite `O`-algebra. -/
theorem exists_algHom_algebraMap_apply_eq (ψ : Subalgebra.center K K[G] →ₐ[K] K) :
    ∃ ω : Subalgebra.center O O[G] →ₐ[O] O, ∀ z, algebraMap O K (ω z) =
      ψ (centerMapRingHom G (algebraMap O K) z) := by
  let f : Subalgebra.center O O[G] →ₐ[O] K :=
    { (ψ : Subalgebra.center K K[G] →+* K).comp (centerMapRingHom G (algebraMap O K)) with
      commutes' r := by simp [centerMapRingHom_algebraMap] }
  have hf (z : Subalgebra.center O O[G]) : f z ∈ (Algebra.ofId O K).range := by
    have hz : IsIntegral O (f z) := (Algebra.IsIntegral.isIntegral (R := O) z).map f
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hz
    exact ⟨y, hy⟩
  let e := AlgEquiv.ofInjective (Algebra.ofId O K) (FaithfulSMul.algebraMap_injective O K)
  refine ⟨e.symm.toAlgHom.comp (f.codRestrict _ hf), fun z ↦ ?_⟩
  have := congrArg Subtype.val (e.apply_symm_apply (f.codRestrict _ hf z))
  exact this

end Integral

/-! ### Irreducible representations over a splitting field -/

section Representation

variable {K : Type u} {G : Type v} [Field K] [Group G] {V : Type*} [AddCommGroup V] [Module K V]

/-- **The central character over a splitting field.** If `K` splits `G`, a central element of `K[G]`
acts on an irreducible representation by a scalar, given by a `K`-algebra homomorphism
`Z(K[G]) → K`. -/
theorem _root_.Representation.IsIrreducible.exists_algHom_asAlgebraHom_eq_algebraMap [Finite G]
    (hK : ∀ V : FDRep K G, Simple V → Module.finrank K (V ⟶ V) = 1) {ρ : Representation K G V}
    (hρ : ρ.IsIrreducible) :
    ∃ ψ : Subalgebra.center K K[G] →ₐ[K] K,
      ∀ z : Subalgebra.center K K[G],
        ρ.asAlgebraHom (z : K[G]) = algebraMap K (Module.End K V) (ψ z) := by
  have hc := bijective_algebraMap_center_of_bijective
    (Algebra.finrank_eq_one_iff_bijective_algebraMap.1
      (finrank_end_eq_one_of_scalarSchur hK ρ.asModule))
  refine ⟨centralCharacterOfBijectiveAlgebraMap K K[G] ρ.asModule hc,
    fun z ↦ LinearMap.ext fun v ↦ ?_⟩
  obtain ⟨m, rfl⟩ := ρ.asModuleEquiv.surjective v
  rw [← Representation.asModuleEquiv_map_smul,
    smul_eq_centralCharacterOfBijectiveAlgebraMap_smul K K[G] ρ.asModule hc, map_smul,
    Module.algebraMap_end_apply]

/-- If a central element acts on `V` by the scalar `ψ(z)`, then the value of `ψ` at the class sum of
the class `C` of `g` is `|C| χ(g) / χ(1)`. -/
private theorem apply_classSumCenter_eq [Fintype G] [DecidableEq G] [CharZero K]
    [FiniteDimensional K V] [Nontrivial V] (ρ : Representation K G V)
    {ψ : Subalgebra.center K K[G] →ₐ[K] K}
    (hψ : ∀ z : Subalgebra.center K K[G],
      ρ.asAlgebraHom (z : K[G]) = algebraMap K (Module.End K V) (ψ z)) (g : G) :
    ψ (classSumCenter (ConjClasses.mk g)) =
      Nat.card (ConjClasses.mk g).carrier * (ρ.character g / ρ.character 1) := by
  have h1 : ρ.character 1 ≠ 0 := by
    rw [Representation.char_one]
    exact Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  rw [← mul_div_assoc, eq_div_iff h1, ← Representation.trace_asAlgebraHom_classSum ρ rfl,
    ← classSumCenter_coe, hψ, Representation.char_one, Algebra.algebraMap_eq_smul_one, map_smul,
    LinearMap.trace_one, smul_eq_mul]

end Representation

/-! ### The criterion -/

section Criterion

variable {O : Type*} {G : Type v} {K : Type u} [CommRing O] [IsIntegrallyClosed O] [IsLocalRing O]
  [HenselianRing O (maximalIdeal O)] [Field K] [Algebra O K] [IsFractionRing O K] [CharZero K]
  [Group G] [Finite G] {V W : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]

/-- **Blocks of `O[G]` and central characters over a splitting field.** Let `O` be an integrally
closed Henselian local domain with maximal ideal `m`, whose field of fractions `K` has
characteristic zero and splits `G`: every simple finite-dimensional representation of `G` over `K`
has a one-dimensional endomorphism space. Two irreducible representations `V` and `W` of `G` over
`K` lie in one block of `O[G]`, that is, one block idempotent acts as the identity on both, exactly
when `|C| (χ_V(g)/χ_V(1) - χ_W(g)/χ_W(1))` lies in `m` for every `g ∈ G`, with `C` the conjugacy
class of `g`. -/
theorem exists_blockIdempotent_iff_centralCharacter_congr_of_scalarSchur
    (hK : ∀ V : FDRep K G, Simple V → Module.finrank K (V ⟶ V) = 1)
    (ρ : Representation K G V) (σ : Representation K G W)
    (hρ : ρ.IsIrreducible) (hσ : σ.IsIrreducible) :
    (∃ b : Subalgebra.center O O[G], IsBlockIdempotent b ∧
        ρ.asAlgebraHom (mapRingHom G (algebraMap O K) b) = 1 ∧
        σ.asAlgebraHom (mapRingHom G (algebraMap O K) b) = 1) ↔
      ∀ g : G, ∃ m ∈ maximalIdeal O, algebraMap O K m =
        (Nat.card (ConjClasses.mk g).carrier : K) *
          (ρ.character g / ρ.character 1 - σ.character g / σ.character 1) := by
  classical
  have := Fintype.ofFinite G
  have := hρ.nontrivial
  have := hσ.nontrivial
  have hinj := FaithfulSMul.algebraMap_injective O K
  obtain ⟨ψ, hψ⟩ := hρ.exists_algHom_asAlgebraHom_eq_algebraMap hK
  obtain ⟨ψ', hψ'⟩ := hσ.exists_algHom_asAlgebraHom_eq_algebraMap hK
  obtain ⟨ω, hω⟩ := exists_algHom_algebraMap_apply_eq (O := O) ψ
  obtain ⟨ω', hω'⟩ := exists_algHom_algebraMap_apply_eq (O := O) ψ'
  have h1 (b : Subalgebra.center O O[G]) :
      ρ.asAlgebraHom (mapRingHom G (algebraMap O K) b) = 1 ↔ ω b = 1 := by
    rw [← coe_centerMapRingHom, hψ, ← hω, map_eq_one_iff _ (algebraMap K _).injective,
      map_eq_one_iff _ hinj]
  have h1' (b : Subalgebra.center O O[G]) :
      σ.asAlgebraHom (mapRingHom G (algebraMap O K) b) = 1 ↔ ω' b = 1 := by
    rw [← coe_centerMapRingHom, hψ', ← hω', map_eq_one_iff _ (algebraMap K _).injective,
      map_eq_one_iff _ hinj]
  simp only [h1, h1', exists_isBlockIdempotent_apply_eq_one_iff]
  -- Compare the values on the class sum of the class of `g`.
  have hval (g : G) : algebraMap O K (ω (classSumCenter (ConjClasses.mk g)) -
      ω' (classSumCenter (ConjClasses.mk g))) = (Nat.card (ConjClasses.mk g).carrier : K) *
        (ρ.character g / ρ.character 1 - σ.character g / σ.character 1) := by
    rw [map_sub, hω, hω', centerMapRingHom_classSumCenter, apply_classSumCenter_eq ρ hψ,
      apply_classSumCenter_eq σ hψ', mul_sub]
  refine ⟨fun h g ↦ ⟨_, h (ConjClasses.mk g), hval g⟩, fun h C ↦ ?_⟩
  obtain ⟨g, rfl⟩ := ConjClasses.exists_rep C
  obtain ⟨m, hm, hmg⟩ := h g
  rwa [← hinj (hmg.trans (hval g).symm)]

/-- **Blocks of `O[G]` and central characters.** Let `O` be an integrally closed Henselian local
domain with maximal ideal `m`, for instance a complete discrete valuation ring, whose field of
fractions `K` has characteristic zero and contains a primitive root of unity of order the exponent
of `G`. Two irreducible representations `V` and `W` of `G` over `K` lie in one block of `O[G]`, that
is, one block idempotent acts as the identity on both, exactly when their central characters agree
modulo `m` on every class sum: for every `g` with conjugacy class `C`, the element
`|C| (χ_V(g)/χ_V(1) - χ_W(g)/χ_W(1))` of `K` lies in `m`. -/
theorem exists_blockIdempotent_iff_centralCharacter_congr {ζ : K}
    (hζ : IsPrimitiveRoot ζ (Monoid.exponent G))
    (ρ : Representation K G V) (σ : Representation K G W)
    (hρ : ρ.IsIrreducible) (hσ : σ.IsIrreducible) :
    (∃ b : Subalgebra.center O O[G], IsBlockIdempotent b ∧
        ρ.asAlgebraHom (mapRingHom G (algebraMap O K) b) = 1 ∧
        σ.asAlgebraHom (mapRingHom G (algebraMap O K) b) = 1) ↔
      ∀ g : G, ∃ m ∈ maximalIdeal O, algebraMap O K m =
        (Nat.card (ConjClasses.mk g).carrier : K) *
          (ρ.character g / ρ.character 1 - σ.character g / σ.character 1) :=
  have : NeZero (Monoid.exponent G) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  exists_blockIdempotent_iff_centralCharacter_congr_of_scalarSchur
    (fun V _ ↦ finrank_end_eq_one_of_isPrimitiveRoot hζ dvd_rfl V) ρ σ hρ hσ

end Criterion

end TauCeti
