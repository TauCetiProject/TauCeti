/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Exponent
public import TauCeti.RepresentationTheory.Induction.Cyclotomic.Basic
public import TauCeti.RepresentationTheory.CharacterTable.Realization
public import TauCeti.RepresentationTheory.Induction.Ideal
import Mathlib.Algebra.Group.Shrink
import Mathlib.Data.Fintype.Shrink
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.RepresentationTheory.AsModule
import TauCeti.RepresentationTheory.BaseChange.Intertwiner
import TauCeti.RepresentationTheory.CharacterTable.CoefficientAction
import TauCeti.RepresentationTheory.Induction.Brauer.Induction
import TauCeti.RepresentationTheory.Induction.Monomial
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.FDRep.Basic

/-!
# Cyclotomic splitting fields for finite groups

Let `G` be a finite group and `L / K` an extension of characteristic-zero fields with `L`
algebraically closed. If `K` contains a primitive root of unity of order divisible by the
exponent of `G`, every virtual character over `L` is the image of a virtual character over `K`.
Consequently every irreducible representation over `L` is the scalar extension of an absolutely
irreducible representation over `K`. The same descent holds for the virtual characters induced
from any family of subgroups:
`TauCeti.ClassFunction.indVirtualCharacters_eq_map_of_isPrimitiveRoot`.

In particular, every irreducible complex representation is realized over `ℚ(ζ_e)`, where
`e = Monoid.exponent G` and `ζ_e` is any primitive `e`-th root in `ℂ`.

Conversely, every irreducible representation of `G` over `K` is absolutely irreducible: its scalar
extension to `L` contains an irreducible representation, which comes from an irreducible
representation over `K`, and the two representations over `K` have a nonzero intertwiner. So `K`
splits `G`, in the form that every simple object of `FDRep K G` has a one-dimensional endomorphism
space (`TauCeti.finrank_end_eq_one_of_isPrimitiveRoot`).

The character statement uses Brauer induction, the monomiality of irreducible representations
of finite elementary groups, and transitivity of induction. The induced linear characters
descend by `TauCeti.exists_virtualCharacter_indFDRep_of_isPrimitiveRoot`. Passing from that
integral character identity to an actual representation uses
`FDRep.exists_simple_nonempty_iso_baseChange_of_character_eq`; having values in `K` alone would
not suffice.

The character statement allows `K`, `L` and `G` in independent universes. The monomiality
theorem for nilpotent groups puts the group in the universe of `L`, so the Brauer argument runs on
the copy `Shrink G` of `G` in that universe, and its conclusion returns to `G` by pulling virtual
characters back along the group isomorphism `Shrink.mulEquiv`
(`TauCeti.comp_mem_virtualCharacters`). The reverse inclusion is the change of coefficients
`RingHom.comp_mem_virtualCharacters`. The realization statements keep `K` and `L` in one universe,
since they compare the scalar extension with a representation over `L`. No cyclotomic hypothesis
on the whole ambient field `L` is needed.

## References

* J.-P. Serre, *Linear Representations of Finite Groups* (1977), Section 12.3.
-/

public section

open CategoryTheory

universe u v w

namespace TauCeti

section

variable {K : Type u} {L : Type w} [Field K] [Field L] [Algebra K L] [CharZero K] [IsAlgClosed L]

/-- The descent of virtual characters when the group lives in the universe of `L`, where
Brauer's induction theorem and the monomiality of nilpotent groups apply directly. -/
private theorem virtualCharacters_le_map_of_isPrimitiveRoot_aux {G : Type w} [Group G] [Finite G]
    {n : ℕ} [NeZero n] {ζ : K} (hζ : IsPrimitiveRoot ζ n) (hG : Monoid.exponent G ∣ n) :
    virtualCharacters L G ≤
      (virtualCharacters K G).map ((algebraMap K L).toAddMonoidHom.compLeft G) := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  -- Brauer reduces the inclusion to elementary-group irreducibles.
  rw [← ClassFunction.indVirtualCharacters_eq_virtualCharacters_isElementary,
    ClassFunction.indVirtualCharacters_eq_indCharacterSpanInt
      (fun E _ => isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr Nat.card_pos.ne'))]
  refine ClassFunction.indCharacterSpanInt_le_iff.mpr fun E hE d ρ hρ => ?_
  have : Group.IsNilpotent E := hE.isNilpotent
  have : Simple (FDRep.of ρ) := FDRep.simple_of_of_isIrreducible ρ
  obtain ⟨D, χ, hχ⟩ := (FDRep.of ρ).exists_character_eq_indClassFun_of_isNilpotent
  -- Read the subgroup of `E` as a subgroup of `G`, then induce in stages.
  obtain ⟨H, hHE, rfl⟩ : ∃ H ≤ E, H.subgroupOf E = D :=
    ⟨D.map E.subtype, Subgroup.map_subtype_le D,
      Subgroup.comap_map_eq_self_of_injective E.subtype_injective D⟩
  let ψ : H →* Lˣ := χ.comp (Subgroup.subgroupOfEquivOfLe hHE).symm.toMonoidHom
  have hind : ((Subgroup.indClassFunction E (ClassFunction.ofCharacter ρ) : ClassFunction L G) :
      G → L) = (indFDRep (FDRep.ofLinearCharacter ψ)).character := by
    rw [← Subgroup.indClassFun_ofFDRep_character]
    have hψχ : (FDRep.ofLinearCharacter ψ).character = fun h => (ψ h : L) :=
      funext (FDRep.char_ofLinearCharacter ψ)
    rw [hψχ]
    have hρχ : ((ClassFunction.ofCharacter ρ : ClassFunction L E) : E → L) =
        (FDRep.of ρ).character := funext fun g => by simp
    have hInd : ((Subgroup.indClassFunction E (ClassFunction.ofCharacter ρ) : ClassFunction L G) :
        G → L) = Subgroup.indClassFun E (ClassFunction.ofCharacter ρ) :=
      funext (Subgroup.indClassFunction_apply E (ClassFunction.ofCharacter ρ))
    rw [hInd, hρχ, hχ]
    convert Subgroup.indClassFun_indClassFun_subgroupOf H hHE
      (ClassFunction.mem_iff.mp (MonoidHom.comp_mem_classFunction ψ Units.val)) using 1
    simp [ψ]
  have hH : Monoid.exponent H ∣ n :=
    (Monoid.exponent_dvd_of_monoidHom H.subtype H.subtype_injective).trans hG
  have hψ (h : H) : ψ h ^ n = 1 := by
    rw [← map_pow, Monoid.exponent_dvd_iff_forall_pow_eq_one.mp hH h, map_one]
  obtain ⟨f, hf, hdescent⟩ := exists_virtualCharacter_indFDRep_of_isPrimitiveRoot hζ ψ hψ
  rw [hind, hdescent]
  exact AddSubgroup.mem_map.mpr ⟨f, hf, rfl⟩

variable {G : Type v} [Group G] [Finite G]

/-- **Brauer induction in its field-of-definition form.** If `K` contains a primitive root
whose order is divisible by the exponent of `G`, coefficient extension identifies its
virtual-character lattice with the entire virtual-character lattice over the algebraically
closed extension `L`. The coefficients in both lattices are integers, and `K`, `L` and `G` may
live in any universes. -/
theorem virtualCharacters_eq_map_of_isPrimitiveRoot {n : ℕ} [NeZero n] {ζ : K}
    (hζ : IsPrimitiveRoot ζ n) (hG : Monoid.exponent G ∣ n) :
    virtualCharacters L G =
      (virtualCharacters K G).map ((algebraMap K L).toAddMonoidHom.compLeft G) := by
  apply le_antisymm
  · -- Descend on the copy of `G` in the universe of `L`, then pull back to `G`.
    intro f hf
    let e : Shrink.{w} G ≃* G := Shrink.mulEquiv
    have hG' : Monoid.exponent (Shrink.{w} G) ∣ n := Monoid.exponent_eq_of_mulEquiv e ▸ hG
    obtain ⟨g, hg, hgf⟩ := AddSubgroup.mem_map.mp
      (virtualCharacters_le_map_of_isPrimitiveRoot_aux hζ hG'
        (comp_mem_virtualCharacters e.toMonoidHom hf))
    refine AddSubgroup.mem_map.mpr ⟨g ∘ e.symm, comp_mem_virtualCharacters e.symm.toMonoidHom hg,
      funext fun x => ?_⟩
    simpa using congrFun hgf (e.symm x)
  · -- Changing coefficients along `K → L` preserves virtual characters.
    exact AddSubgroup.map_le_iff_le_comap.mpr fun _ hf =>
      (algebraMap K L).comp_mem_virtualCharacters hf

/-- **Induced virtual characters descend to a field of definition.** Let `K` be a field of
characteristic zero containing a primitive `n`-th root of unity, where the exponent of the finite
group `G` divides `n`, and let `L` be an algebraically closed extension of `K`. Then for every
family `P` of subgroups, the virtual characters over `L` induced from `P` are exactly the scalar
extensions of the virtual characters over `K` induced from `P`. -/
theorem ClassFunction.indVirtualCharacters_eq_map_of_isPrimitiveRoot
    (P : Subgroup G → Prop) {n : ℕ} [NeZero n] {ζ : K}
    (hζ : IsPrimitiveRoot ζ n) (hG : Monoid.exponent G ∣ n) :
    indVirtualCharacters L G P =
      (indVirtualCharacters K G P).map ((algebraMap K L).toAddMonoidHom.compLeft G) := by
  apply le_antisymm
  · rw [ClassFunction.indVirtualCharacters_le_iff]
    intro S hS ψ hψ
    -- The exponent of a subgroup divides that of `G`, so `ψ` descends to `K`.
    have hSexp : Monoid.exponent S ∣ n :=
      (Monoid.exponent_dvd_of_monoidHom S.subtype S.subtype_injective).trans hG
    rw [virtualCharacters_eq_map_of_isPrimitiveRoot hζ hSexp] at hψ
    obtain ⟨ψ₀, hψ₀, rfl⟩ := AddSubgroup.mem_map.mp hψ
    refine AddSubgroup.mem_map.mpr
      ⟨Subgroup.indClassFun S ψ₀, ClassFunction.indClassFun_mem_indVirtualCharacters hS hψ₀, ?_⟩
    exact (Subgroup.indClassFun_comp S (algebraMap K L).toAddMonoidHom ψ₀).symm
  · rw [AddSubgroup.map_le_iff_le_comap, ClassFunction.indVirtualCharacters_le_iff]
    intro S hS ψ hψ
    -- `compLeft` acts pointwise, so induction commutes with it by `Subgroup.indClassFun_comp`.
    have hcomp : (algebraMap K L).toAddMonoidHom.compLeft G (Subgroup.indClassFun S ψ) =
        Subgroup.indClassFun S ((algebraMap K L).toAddMonoidHom ∘ ψ) := by
      rw [Subgroup.indClassFun_comp]
      ext g
      simp
    rw [AddSubgroup.mem_comap, hcomp]
    exact ClassFunction.indClassFun_mem_indVirtualCharacters hS
      ((algebraMap K L).comp_mem_virtualCharacters hψ)

end

section

variable {K L : Type u} [Field K] [Field L] [Algebra K L] [CharZero K] [IsAlgClosed L]
variable {G : Type v} [Group G] [Finite G]

/-- **A field containing the requisite roots of unity realizes every irreducible
representation.** The realizing representation over `K` is simple and its endomorphisms are
exactly the scalars, so it is absolutely irreducible. -/
theorem _root_.FDRep.exists_simple_nonempty_iso_baseChange_of_isPrimitiveRoot
    (W : FDRep L G) [Simple W] {n : ℕ} [NeZero n] {ζ : K}
    (hζ : IsPrimitiveRoot ζ n) (hG : Monoid.exponent G ∣ n) :
    ∃ V : FDRep K G, Simple V ∧ Module.finrank K (V ⟶ V) = 1 ∧
      Nonempty (FDRep.of (Representation.baseChange L V.ρ) ≅ W) := by
  have hχ := character_mem_virtualCharacters W
  rw [virtualCharacters_eq_map_of_isPrimitiveRoot hζ hG] at hχ
  obtain ⟨f, hf, hχ⟩ := AddSubgroup.mem_map.mp hχ
  exact W.exists_simple_nonempty_iso_baseChange_of_character_eq
    (finrank_endomorphism_simple_eq_one L W) hf hχ.symm

omit [CharZero K] in
/-- **The exponent cyclotomic field is a splitting field for `G`.** Every irreducible
representation over an algebraically closed extension is the scalar extension of an absolutely
irreducible representation over the cyclotomic field. -/
theorem _root_.FDRep.exists_simple_nonempty_iso_baseChange_of_isCyclotomicExtension
    [Algebra ℚ K] [IsCyclotomicExtension {Monoid.exponent G} ℚ K]
    (W : FDRep L G) [Simple W] :
    ∃ V : FDRep K G, Simple V ∧ Module.finrank K (V ⟶ V) = 1 ∧
      Nonempty (FDRep.of (Representation.baseChange L V.ρ) ≅ W) :=
  have : CharZero K := algebraRat.charZero K
  W.exists_simple_nonempty_iso_baseChange_of_isPrimitiveRoot
    (IsCyclotomicExtension.zeta_spec (Monoid.exponent G) ℚ K) (dvd_refl _)

end

section

variable {K : Type u} [Field K] [CharZero K] {G : Type v} [Group G] [Finite G]

/-- Over an algebraically closed extension `L` of `K`, every nonzero finite-dimensional
representation receives a nonzero intertwiner from the scalar extension of a simple representation
over `K` with scalar endomorphisms. -/
private theorem exists_simple_nontrivial_intertwiningMap {L : Type u} [Field L] [Algebra K L]
    [IsAlgClosed L] {n : ℕ} [NeZero n] {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (hG : Monoid.exponent G ∣ n) {T : Type u} [AddCommGroup T] [Module L T]
    [FiniteDimensional L T] [Nontrivial T] (τ : Representation L G T) :
    ∃ V : FDRep K G, Simple V ∧ Module.finrank K (V ⟶ V) = 1 ∧
      Nontrivial (Representation.IntertwiningMap (Representation.baseChange L V.ρ) τ) := by
  -- An irreducible subrepresentation `σ` of `τ` is the scalar extension of some `V`.
  obtain ⟨σ, -, hσ⟩ := τ.exists_isIrreducible_subrepresentation
  have : Nontrivial σ.toSubmodule := hσ.nontrivial
  have : Simple (FDRep.of σ.toRepresentation) :=
    (FDRep.simple_iff_isIrreducible _).mpr ((FDRep.of_ρ' σ.toRepresentation).symm ▸ hσ)
  obtain ⟨V, hV, h1, ⟨i⟩⟩ :=
    (FDRep.of σ.toRepresentation).exists_simple_nonempty_iso_baseChange_of_isPrimitiveRoot hζ hG
  have e : Representation.Equiv (Representation.baseChange L V.ρ) σ.toRepresentation := by
    simpa only [FDRep.of_ρ'] using FDRep.isoToEquiv i
  refine ⟨V, hV, h1, nontrivial_of_ne (σ.subtype.comp e.toIntertwiningMap) 0 fun h ↦ ?_⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : σ.toSubmodule)
  refine hv (Subtype.ext ?_)
  simpa using congrArg (fun f ↦ f (e.symm.toIntertwiningMap v)) h

/-- **A field of characteristic zero containing the requisite roots of unity splits `G`.** If `K`
contains a primitive `n`-th root of unity and the exponent of the finite group `G` divides `n`,
every simple finite-dimensional representation of `G` over `K` has a one-dimensional endomorphism
space. -/
theorem finrank_end_eq_one_of_isPrimitiveRoot {n : ℕ} [NeZero n] {ζ : K}
    (hζ : IsPrimitiveRoot ζ n) (hG : Monoid.exponent G ∣ n) (V : FDRep K G) [Simple V] :
    Module.finrank K (V ⟶ V) = 1 := by
  have : Nontrivial V := (FDRep.isIrreducible_of_simple V).nontrivial
  have : Nontrivial (TensorProduct K (AlgebraicClosure K) V) :=
    Module.nontrivial_of_finrank_pos (R := AlgebraicClosure K) (by
      rw [Module.finrank_baseChange]; exact Module.finrank_pos)
  -- The scalar extension of `V` receives a nonzero intertwiner from that of some `V'`, so `V`
  -- receives one from `V'`. Both are simple, so it is an isomorphism.
  obtain ⟨V', hV', h1, h⟩ := exists_simple_nontrivial_intertwiningMap hζ hG
    (Representation.baseChange (AlgebraicClosure K) V.ρ)
  have hpos := Module.finrank_pos (R := AlgebraicClosure K) (M := Representation.IntertwiningMap
    (Representation.baseChange (AlgebraicClosure K) V'.ρ)
    (Representation.baseChange (AlgebraicClosure K) V.ρ))
  rw [Representation.finrank_intertwiningMap_baseChange] at hpos
  have := Module.nontrivial_of_finrank_pos hpos
  obtain ⟨f, hf⟩ := exists_ne (0 : Representation.IntertwiningMap V'.ρ V.ρ)
  let g := Representation.IntertwiningMap.equivLinearMapAsModule V'.ρ V.ρ f
  have hg : g ≠ 0 := by simpa [g] using hf
  let e := LinearEquiv.ofBijective g (LinearMap.bijective_of_ne_zero hg)
  rw [FDRep.finrank_end_eq_finrank_moduleEnd, ← (e.conjAlgEquiv K).toLinearEquiv.finrank_eq,
    ← FDRep.finrank_end_eq_finrank_moduleEnd, h1]

end

end TauCeti

namespace TauCeti

variable {G : Type v} [Group G] [Finite G]

/-- **Every irreducible complex representation is defined over `ℚ(ζ_e)`.** Here `e` is the
exponent of `G` and the cyclotomic field is the actual intermediate field of `ℂ` generated by
any primitive `e`-th root `ζ`. -/
theorem _root_.FDRep.exists_simple_nonempty_iso_baseChange_adjoin_of_isPrimitiveRoot
    (W : FDRep ℂ G) [Simple W] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (Monoid.exponent G)) :
    ∃ V : FDRep (IntermediateField.adjoin ℚ {ζ}) G,
      Simple V ∧ Module.finrank (IntermediateField.adjoin ℚ {ζ}) (V ⟶ V) = 1 ∧
        Nonempty (FDRep.of (Representation.baseChange ℂ V.ρ) ≅ W) := by
  have := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  exact W.exists_simple_nonempty_iso_baseChange_of_isCyclotomicExtension

end TauCeti
