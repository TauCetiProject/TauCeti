/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import TauCeti.RepresentationTheory.CharacterTable.ClassFunction.Idempotent
public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.DecompositionMatrix.Osima
public import TauCeti.RepresentationTheory.GroupAlgebra.Block.Characters
import TauCeti.Algebra.MonoidAlgebra.Basic
import TauCeti.RepresentationTheory.AsModule.Projective
import TauCeti.RepresentationTheory.AsModule.Projective.Character
import TauCeti.RepresentationTheory.CharacterTable.CentralIdempotent.Split
import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.DecompositionMatrix.Block
import TauCeti.RepresentationTheory.Irreducible.Absolute.BaseChange
import TauCeti.RingTheory.Idempotents.Combination
import TauCeti.RingTheory.RootsOfUnity.LocalRing

/-!
# Blocks and integral idempotents of the Brauer graph

In a splitting modular system, the ordinary characters of a block form exactly one connected
component of the Brauer graph. Work over a discrete valuation ring `O` containing the prime-to-`p`
roots of unity of orders dividing the exponent of `G`. The field `K` of characteristic zero and the
residue field of characteristic `p` split `G`, with projective covers lifted to `O[G]`.

Osima's formula gives integral coefficients for the sum of ordinary character idempotents over
a union of components. The idempotent of a component absorbs any block idempotent with which
it shares a character, by primitivity.

## Main results

* `TauCeti.coeff_sum_classFunctionIdempotent_mem_range`: the coefficients of the sum lie in `O`.
* `TauCeti.existsUnique_isIdempotentElem_mapRingHom_eq_sum_classFunctionIdempotent`: the sum
  descends to a unique central idempotent.
* `TauCeti.brauerLinkageGraph_reachable_iff_mem_blockCharacters`: reachability from a character
  of a block is equivalent to membership in that block.

## References

* J. M. Martínez, *Modular representation theory of finite groups*, course notes, Firenze 2024,
  Proposition 2.5 and Corollary 2.7.
-/

public section

open scoped MonoidAlgebra
open IsLocalRing MonoidAlgebra Module

namespace TauCeti

universe u v

section Reachable

variable {O : Type*} [CommRing O] [IsLocalRing O] [IsDomain O] {K : Type*} [Field K] [CharZero K]
  [Algebra O K] [FaithfulSMul O K] {G : Type*} [Group G] [Finite G] {κ ι : Type*} {L : κ → Type*}
  [∀ c, AddCommGroup (L c)] [∀ c, Module O (L c)] [∀ c, Module.Finite O (L c)]
  [∀ c, Module.Free O (L c)] {ρ : ∀ c, Representation O G (L c)}
  [∀ c, (Representation.baseChange K (ρ c)).IsIrreducible]
  {S : ι → Type*} [∀ i, AddCommGroup (S i)] [∀ i, Module (ResidueField O)[G] (S i)]

/-- If `c` and `d` are joined by a path in the Brauer graph of `ρ` and a family `S` of
indecomposable residue-field modules, then the ordinary characters of `ρ c` and `ρ d`
after base change to `K` belong to the same blocks of `O[G]`. -/
theorem character_mem_blockCharacters_iff_of_brauerLinkageGraph_reachable
    (hS : ∀ i, IsIndecomposableModule (ResidueField O)[G] (S i))
    {b : Subalgebra.center O O[G]} (hb : IsBlockIdempotent b) {c d : κ}
    (h : (brauerLinkageGraph ρ S).Reachable c d) :
    (Representation.baseChange K (ρ c)).character ∈ blockCharacters K (b : O[G]) ↔
      (Representation.baseChange K (ρ d)).character ∈ blockCharacters K (b : O[G]) := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => rfl
  | @tail j k _ hjk hj =>
    -- The edge has a common indecomposable residue-field module at its two endpoints.
    obtain ⟨_, i, hi, hi'⟩ := brauerLinkageGraph_adj.mp hjk
    exact hj.trans ((character_mem_blockCharacters_iff_block_eq_of_decompositionMatrix_ne_zero
      hi (hS i) hb).trans
        (character_mem_blockCharacters_iff_block_eq_of_decompositionMatrix_ne_zero
          hi' (hS i) hb).symm)

end Reachable

variable {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  (K : Type u) [Field K] [Algebra O K]
  {G : Type u} [Group G] [Fintype G]
  {κ : Type v} [Fintype κ] {L : κ → Type u} [∀ c, AddCommGroup (L c)] [∀ c, Module O (L c)]
  [∀ c, Module.Finite O (L c)] [∀ c, Module.Free O (L c)] (ρ : ∀ c, Representation O G (L c))
  [∀ c, (Representation.baseChange K (ρ c)).IsIrreducible]
  (hρ : Pairwise fun c d ↦ IsEmpty
    ((Representation.baseChange K (ρ c)).Equiv (Representation.baseChange K (ρ d))))
  (hcompK : ∀ (V : Type u) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (π : Representation K G V), π.IsIrreducible →
      ∃ c, Nonempty (π.Equiv (Representation.baseChange K (ρ c))))
  (hendK : ∀ c, Module.finrank K
    (Module.End K[G] (Representation.baseChange K (ρ c)).asModule) = 1)

variable [FaithfulSMul O K] {ι : Type*} [Finite ι] {V : ι → Type*} [∀ i, AddCommGroup (V i)]
  [∀ i, Module (IsLocalRing.ResidueField O) (V i)]
  [∀ i, FiniteDimensional (IsLocalRing.ResidueField O) (V i)]
  (σ : ∀ i, Representation (IsLocalRing.ResidueField O) G (V i)) [∀ i, (σ i).IsIrreducible]
  (hσ : Pairwise fun i j ↦ IsEmpty ((σ i).Equiv (σ j)))
  (hcomp : ∀ (W : Type u) [AddCommGroup W] [Module (IsLocalRing.ResidueField O) W]
    [FiniteDimensional (IsLocalRing.ResidueField O) W]
    (π : Representation (IsLocalRing.ResidueField O) G W),
    π.IsIrreducible → ∃ i, Nonempty (π.Equiv (σ i)))
  (hend : ∀ i, Module.finrank (IsLocalRing.ResidueField O)
    (Module.End (IsLocalRing.ResidueField O)[G] (σ i).asModule) = 1)
  {X : ι → Type u} [∀ i, AddCommGroup (X i)] [∀ i, Module O (X i)] [∀ i, Module.Finite O (X i)]
  (ξ : ∀ i, Representation O G (X i)) [∀ i, Module.Projective O[G] (ξ i).asModule]
  {q : ∀ i, (Representation.baseChange (IsLocalRing.ResidueField O) (ξ i)).asModule
    →ₗ[(IsLocalRing.ResidueField O)[G]] (σ i).asModule}
  (hq : ∀ i, IsProjectiveCover (q i))
  {A : Set κ} [DecidablePred (· ∈ A)]
  (hA : ∀ ⦃c d : κ⦄, (brauerLinkageGraph ρ fun i ↦ (σ i).asModule).Adj c d → c ∈ A → d ∈ A)

include hρ hcompK hendK hσ hcomp hend hq hA

/-- For a union of connected components of the Brauer graph, the sum of the ordinary character
idempotents has coefficients in the valuation ring (Martínez, Proposition 2.5). -/
theorem coeff_sum_classFunctionIdempotent_mem_range [NeZero (Nat.card G : K)]
    (p : ℕ) [Fact p.Prime] [CharP (ResidueField O) p]
    [HasEnoughRootsOfUnity O (ordCompl[p] (Monoid.exponent G))] (g : G) :
    (∑ c with c ∈ A, Representation.classFunctionIdempotent
      (ClassFunction.ofCharacter (Representation.baseChange K (ρ c)))).coeff g ∈
        Set.range (algebraMap O K) := by
  classical
  let _ := Fintype.ofFinite ι
  let m := ordCompl[p] (Monoid.exponent G)
  have hp : ¬ IsUnit (p : O) := by
    rw [← residue_ne_zero_iff_isUnit, map_natCast, CharP.cast_eq_zero (ResidueField O) p]
    simp
  have hm : IsUnit (m : O) :=
    (Fact.out : p.Prime).coprime_iff_not_dvd.mpr
      (Nat.not_dvd_ordCompl Fact.out Monoid.exponent_ne_zero_of_finite) |>.symm.isUnit_natCast hp
  have : NeZero m := ⟨fun h ↦ hm.ne_zero (by simp [h])⟩
  have hcoeff :
      (∑ c with c ∈ A, Representation.classFunctionIdempotent
        (ClassFunction.ofCharacter (Representation.baseChange K (ρ c)))).coeff g =
        (Nat.card G : K)⁻¹ * algebraMap O K
          (∑ c with c ∈ A, (finrank O (L c) : O) * LinearMap.trace O (L c) (ρ c g⁻¹)) := by
    simp only [MonoidAlgebra.coeff_sum, sum_apply, Representation.classFunctionIdempotent_coeff,
      ClassFunction.ofCharacter_apply, Representation.character_baseChange_eq_algebraMap_trace,
      map_one, LinearMap.trace_one, map_sum, map_mul, ← Finset.mul_sum, mul_assoc]
  rw [hcoeff]
  by_cases hg : p.Coprime (orderOf g⁻¹)
  · let e := MulEquiv.ofBijective (rootsOfUnityResidue m)
        (rootsOfUnityResidue_bijective_of_hasEnoughRootsOfUnity hm)
    let τ := e.symm
    have hτ (y : O) (hy : y ^ m = 1) :
        rootsOfUnityLift τ (residue O y) = RingHom.id O y :=
      rootsOfUnityLift_map_of_pow_eq_one τ (residue O).toMonoidHom (coe_rootsOfUnityResidue m) hy
    have hgm : orderOf g⁻¹ ∣ m :=
      Nat.dvd_ordCompl_of_dvd_not_dvd (Monoid.order_dvd_exponent _)
        ((Fact.out : p.Prime).coprime_iff_not_dvd.mp hg)
    have (i : ι) := Representation.free_of_projective_asModule (ξ i)
    have hosima := sum_trace_mul_trace_eq_sum_brauerCharacter_mul_trace K ρ hρ hcompK hendK
      σ hσ hcomp hend ξ hq hA p τ (RingHom.id O) hτ hg hgm 1
    simp only [RingHom.id_apply, map_one, LinearMap.trace_one] at hosima
    simp_rw [mul_comm ((LinearMap.trace O _ _) : O)] at hosima
    rw [hosima, map_sum, Finset.mul_sum]
    refine Submodule.sum_mem (LinearMap.range (Algebra.linearMap O K)) fun i _ ↦ ?_
    obtain ⟨a, ha⟩ := (ξ i).natCast_card_dvd_natCast_finrank hp
    have ha' : algebraMap O K a = (finrank O (X i) : K) / (Nat.card G : K) := by
      apply (eq_div_iff (NeZero.ne _)).2
      simpa only [map_mul, map_natCast, mul_comm] using congrArg (algebraMap O K) ha.symm
    refine ⟨a * (σ i).brauerCharacter p τ g⁻¹, ?_⟩
    rw [Algebra.linearMap_apply, map_mul, ha', map_mul, map_natCast, div_eq_mul_inv]
    ring
  · rw [sum_finrank_mul_trace_eq_sum_finrank_mul_trace K ρ hρ hcompK hendK
      σ hσ hcomp hend ξ hq hA]
    have hd : p ∣ orderOf g⁻¹ := by simpa [(Fact.out : p.Prime).coprime_iff_not_dvd] using hg
    simp [fun i ↦ Representation.trace_eq_zero_of_dvd_orderOf (ξ i) hp hd]

variable [CharZero K]

/-- The sum of the ordinary character idempotents over any union of connected components of the
Brauer graph is the image of a unique central idempotent over the valuation ring. Its
ordinary characters are precisely the characters indexed by that union. -/
theorem existsUnique_isIdempotentElem_mapRingHom_eq_sum_classFunctionIdempotent
    (p : ℕ) [Fact p.Prime] [CharP (ResidueField O) p]
    [HasEnoughRootsOfUnity O (ordCompl[p] (Monoid.exponent G))] :
    ∃! b : Subalgebra.center O O[G], IsIdempotentElem b ∧
      (mapRingHom G (algebraMap O K) (b : O[G]) =
        ∑ c with c ∈ A, Representation.classFunctionIdempotent
          (ClassFunction.ofCharacter (Representation.baseChange K (ρ c)))) ∧
      ∀ c, (Representation.baseChange K (ρ c)).character ∈ blockCharacters K (b : O[G]) ↔
        c ∈ A := by
  classical
  have : NeZero (Nat.card G : K) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  let f (c : κ) := ClassFunction.ofCharacter (Representation.baseChange K (ρ c))
  let e := ∑ c with c ∈ A, Representation.classFunctionIdempotent (f c)
  let _ := invertibleOfNonzero (NeZero.ne (Nat.card G : K))
  have habs (c : κ) := (inferInstance :
    (Representation.baseChange K (ρ c)).IsIrreducible).isAbsolutelyIrreducible_of_finrank_end_eq_one
      (hendK c)
  let K' := AlgebraicClosure K
  have hirr (c : κ) : ((Representation.baseChange K (ρ c)).baseChange K').IsIrreducible :=
    ((Representation.isAbsolutelyIrreducible_baseChange_iff (K := K')).mpr (habs c)).isIrreducible
  have horth : OrthogonalIdempotents fun c ↦ Representation.classFunctionIdempotent (f c) := by
    simpa only [f, Representation.classFunctionIdempotent_ofCharacter] using
      Representation.orthogonalIdempotents_primitiveCentralIdempotent_of_isAbsolutelyIrreducible
        (fun c ↦ Representation.baseChange K (ρ c)) habs hρ
  have he : e ∈ (mapRingHom G (algebraMap O K)).rangeS := by
    rw [MonoidAlgebra.mem_rangeS_mapRingHom_iff]
    intro g
    exact RingHom.mem_rangeS'.mpr (coeff_sum_classFunctionIdempotent_mem_range K ρ hρ hcompK
      hendK σ hσ hcomp hend ξ hq hA p g)
  obtain ⟨z, hz⟩ := RingHom.mem_rangeS.mp he
  have hmap := mapRingHom_injective (M := G) (FaithfulSMul.algebraMap_injective O K)
  have hecenter : e ∈ Subalgebra.center K K[G] :=
    Subalgebra.sum_mem _ fun c _ ↦ Representation.classFunctionIdempotent_mem_center (f c)
  have hcenter : z ∈ Subalgebra.center O O[G] := by
    refine Subalgebra.mem_center_iff.mpr fun w ↦ hmap ?_
    rw [map_mul, map_mul, hz]
    exact Subalgebra.mem_center_iff.mp hecenter _
  have hb : IsIdempotentElem (⟨z, hcenter⟩ : Subalgebra.center O O[G]) :=
    Subtype.ext (((IsIdempotentElem.map_iff hmap).mp
      (hz.symm ▸ horth.isIdempotentElem_sum)).eq)
  refine ⟨⟨z, hcenter⟩, ⟨hb, hz, ?_⟩, ?_⟩
  · intro c
    have hf : (f c : G → K) = (Representation.baseChange K (ρ c)).character :=
      funext (ClassFunction.ofCharacter_apply _)
    have hc : (f c : G → K) ∈ irreducibleCharacters K G :=
      hf.symm ▸ character_mem_irreducibleCharacters (Representation.baseChange K (ρ c))
    rw [← hf, mem_blockCharacters_iff_mul_eq hb hc, hz]
    by_cases h : c ∈ A
    · simp only [h, iff_true]
      exact horth.sum_mul_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    · have hzero : e * Representation.classFunctionIdempotent (f c) = 0 := by
        rw [← Subalgebra.mem_center_iff.mp hecenter]
        exact horth.mul_sum_of_notMem (by simpa using h)
      rw [hzero, iff_false_intro h, iff_false, eq_comm]
      simp only [f, Representation.classFunctionIdempotent_ofCharacter]
      exact Representation.primitiveCentralIdempotent_ne_zero_of_baseChange _ K'
  · intro w hw
    exact Subtype.ext (hmap (hw.2.1.trans hz.symm))

omit hA [Fintype κ] [Fintype G] in
/-- **Blocks are connected components of the Brauer graph** (Martínez, Corollary 2.7).
Starting at an ordinary character in a block, another ordinary character is reachable
exactly when it belongs to the same block. -/
theorem brauerLinkageGraph_reachable_iff_mem_blockCharacters [Finite G] [Finite κ]
    (p : ℕ) [Fact p.Prime] [CharP (ResidueField O) p]
    [HasEnoughRootsOfUnity O (ordCompl[p] (Monoid.exponent G))]
    {b : Subalgebra.center O O[G]} (hb : IsBlockIdempotent b) {c d : κ}
    (hc : (Representation.baseChange K (ρ c)).character ∈ blockCharacters K (b : O[G])) :
    (brauerLinkageGraph ρ (fun i ↦ (σ i).asModule)).Reachable c d ↔
      (Representation.baseChange K (ρ d)).character ∈ blockCharacters K (b : O[G]) := by
  classical
  let _ := Fintype.ofFinite G
  let _ := Fintype.ofFinite κ
  let Γ := brauerLinkageGraph ρ (fun i ↦ (σ i).asModule)
  refine ⟨fun h ↦ ?_, fun hd ↦ ?_⟩
  · exact (character_mem_blockCharacters_iff_of_brauerLinkageGraph_reachable
      (fun _ ↦ IsSimpleModule.isIndecomposableModule) hb h).mp hc
  · let C := Γ.connectedComponentMk c
    have hclosed ⦃j k : κ⦄ (hjk : Γ.Adj j k) (hj : j ∈ C.supp) : k ∈ C.supp :=
      (C.mem_supp_congr_adj hjk).mp hj
    obtain ⟨a, ⟨ha, _, hmem⟩, _⟩ :=
      existsUnique_isIdempotentElem_mapRingHom_eq_sum_classFunctionIdempotent K ρ hρ hcompK hendK
        σ hσ hcomp hend ξ hq (A := C.supp) hclosed p
    have ha_c := (hmem c).mpr (by simp [C])
    have hba := blockCharacters_mul (K := K) hb.isIdempotentElem ha
    have hprod : b * a = b := by
      refine (hb.mul_eq_zero_or_eq_of_commute ha (Commute.all b a)).resolve_left ?_
      intro hzero
      have hz := hba.symm ▸
        (Set.mem_inter hc ha_c : (Representation.baseChange K (ρ c)).character ∈ _)
      rw [← Subalgebra.coe_mul, hzero, Subalgebra.coe_zero, blockCharacters_zero] at hz
      exact hz
    have ha_d : (Representation.baseChange K (ρ d)).character ∈ blockCharacters K (a : O[G]) := by
      rw [← Subalgebra.coe_mul, hprod] at hba
      exact ((Set.mem_inter_iff _ _ _).mp (hba ▸ hd)).2
    exact (SimpleGraph.ConnectedComponent.eq.mp
      ((SimpleGraph.ConnectedComponent.mem_supp_iff C d).mp ((hmem d).mp ha_d))).symm

end TauCeti
