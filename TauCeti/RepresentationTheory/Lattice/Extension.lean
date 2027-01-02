/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
public import TauCeti.RepresentationTheory.Lattice.Stable
public import Mathlib.RepresentationTheory.Semisimple
public import Mathlib.RepresentationTheory.Irreducible
import TauCeti.Algebra.Module.Lattice.Hom
import TauCeti.LinearAlgebra.Prod.Shear
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.Lattice.Hom
import TauCeti.RepresentationTheory.Subrepresentation.Semisimple
import TauCeti.RingTheory.Ideal.Quotient.Index

/-!
# Finiteness of stable lattices and extensions

Let `O` be a domain with fraction field `K` all of whose quotients by nonzero ideals are finite,
for instance the ring of integers of a number field or of a nonarchimedean local field. This file
reduces the finiteness of the number of classes of stable `O`-lattices of a semisimple
representation over `K` (`Representation.stableLatticeSetoid`) to irreducible representations.

The main step concerns a product `ρ × σ` on `V × W`
(`Representation.finite_quotient_stableLatticeSetoid_prod`). A stable lattice `L ⊆ V × W` has the
stable lattices `P = L ∩ V` and `Q`, the image of `L` in `W`, and by hypothesis these may be taken
from finite lists. For fixed `P` and `Q`, the lattice `L` is, up to a bounded denominator, the
graph over `Q` of a linear map `f : W → V` modulo `P`, and `f` is equivariant modulo a multiple of
`P`. Such an `f` is, again up to a bounded denominator, the sum of an equivariant map and an
integral one. The equivariant map is removed by an automorphism `(v, w) ↦ (v - a w, w)` of `ρ × σ`,
after which `L` lies between two lattices from a finite list. In terms of cohomology, the
extensions of `Q` by `P` which split over `K` form a finite group.

The statement on products does not assume semisimplicity. A semisimple representation with a stable
lattice is a finite product of irreducible subrepresentations, which gives the reduction
(`Representation.finite_quotient_stableLatticeSetoid_of_forall_isIrreducible`).

## References

* I. Reiner, *Maximal Orders*, §26, where the corresponding reduction to simple algebras is made
  in the proof of the Jordan–Zassenhaus theorem.
-/

public section

open Module Submodule

namespace Representation

variable {O K G V W : Type*} [CommRing O] [Field K] [Algebra O K] [Monoid G]
  [AddCommGroup V] [Module K V] [Module O V] [IsScalarTower O K V]
  [AddCommGroup W] [Module K W] [Module O W] [IsScalarTower O K W]
  {ρ : Representation K G V} {σ : Representation K G W}

section Extension

/-- **Finitely many extensions of one stable lattice by another.** Let `P` and `Q` be stable
lattices of `ρ` and `σ`. The stable lattices `L` of `ρ × σ` with `L ∩ V = P` and image `Q` in `W`
can be moved by equivariant automorphisms of `V × W` into one finite set. -/
private theorem exists_finite_forall_exists_map_mem [IsFractionRing O K]
    [Ring.HasFiniteQuotients O] {P : Submodule O V} {Q : Submodule O W}
    (hP : ρ.IsStableLattice P) (hQ : σ.IsStableLattice Q) :
    ∃ F : Set (Submodule O (V × W)), F.Finite ∧ ∀ L, (ρ.prod σ).IsStableLattice L →
      (∀ v, (v, 0) ∈ L ↔ v ∈ P) → (∀ w, w ∈ Q ↔ ∃ v, (v, w) ∈ L) →
        ∃ e : (ρ.prod σ).Equiv (ρ.prod σ), L.map (e.toLinearMap.restrictScalars O) ∈ F := by
  have := hP.isFullLattice
  have := hQ.isFullLattice
  obtain ⟨c, hc, hsplit⟩ := exists_linearMap_forall_smul_sub_mem (K := K) P Q
  -- `P' = c⁻¹ P`
  let P' : Submodule O V := P.comap ((LinearMap.lsmul K V (algebraMap O K c)).restrictScalars O)
  have hP' (v : V) : v ∈ P' ↔ c • v ∈ P := by simp [P']
  have : P'.IsFullLattice K := isFullLattice_comap P _
    (smul_right_injective V ((map_ne_zero_iff _ (IsFractionRing.injective O K)).2 hc))
  obtain ⟨T, hT, hfT⟩ := exists_finite_forall_exists_intertwiningMap_sub_sub_mem ρ σ P' Q
  -- up to equivariant automorphisms `L` lies between `c U t` and `U t` for some `t ∈ T`, where
  -- `U t` consists of the pairs `(v, w)` with `w ∈ Q` and `v ∈ t w + P'`
  let U (t : W →ₗ[K] V) : Submodule O (V × W) :=
    (P'.prod Q).comap ((-t).shear.toLinearMap.restrictScalars O)
  have hmemU (t) (v : V) (w : W) : (v, w) ∈ U t ↔ v - t w ∈ P' ∧ w ∈ Q := by
    simp [U, sub_eq_add_neg]
  have : Finite (O ⧸ Ideal.span {c}) :=
    Ring.HasFiniteQuotients.finiteQuotient (Ideal.span_singleton_eq_bot.not.2 hc)
  have hU (t) : (U t).FG :=
    have := isFullLattice_comap (P'.prod Q) (-t).shear.toLinearMap (-t).shear.injective
    IsLattice.fg K (U t)
  refine ⟨⋃ t ∈ T, Set.Icc (Ideal.span {c} • U t) (U t),
    hT.biUnion fun t _ ↦ (U t).finite_Icc_smul (hU t) _, fun L hL hLP hLQ ↦ ?_⟩
  obtain ⟨f, hf⟩ := hsplit L hLP hLQ
  obtain ⟨a, t, ht, hat⟩ := hfT f fun g w hw ↦ by
    obtain ⟨v, hv⟩ := (hLQ w).1 hw
    have h₁ := hP.apply_mem g (hf v w hv)
    have h₂ := hf _ _ (hL.apply_mem g hv)
    rw [hP']
    convert P.sub_mem h₂ h₁ using 1
    simp [LinearMap.map_smul_of_tower, smul_sub]
  refine ⟨.mk (-a.toLinearMap).shear fun g ↦ LinearMap.ext fun x ↦ ?_, Set.mem_biUnion ht ⟨?_, ?_⟩⟩
  · simp [a.isIntertwining]
  · rw [ideal_span_singleton_smul]
    rintro _ ⟨⟨v, w⟩, hvw, rfl⟩
    obtain ⟨hv, hw⟩ := (hmemU t v w).1 hvw
    obtain ⟨x, hx⟩ := (hLQ w).1 hw
    have hz : c • (v + a w - x) ∈ P := by
      rw [← hP']
      convert P'.sub_mem (P'.sub_mem hv ((hP' _).2 (hf x w hx))) (hat w hw) using 1
      abel
    refine ⟨c • (v + a w, w), ?_, by simp⟩
    convert L.add_mem (L.smul_mem c hx) ((hLP _).2 hz) using 1
    simp [← smul_add]
  · rintro _ ⟨⟨v, w⟩, hvw, rfl⟩
    have hw := (hLQ w).2 ⟨v, hvw⟩
    suffices h : (v - a w, w) ∈ U t by simpa [sub_eq_add_neg] using h
    refine (hmemU t _ w).2 ⟨?_, hw⟩
    convert P'.add_mem ((hP' _).2 (hf v w hvw)) (hat w hw) using 1
    abel

/-- **Extensions.** Over a ring with finite quotients, if `ρ` and `σ` have finitely many classes of
stable lattices, then so does `ρ × σ`. -/
theorem finite_quotient_stableLatticeSetoid_prod [IsFractionRing O K] [Ring.HasFiniteQuotients O]
    [hρ : Finite (Quotient (stableLatticeSetoid O ρ))]
    [hσ : Finite (Quotient (stableLatticeSetoid O σ))] :
    Finite (Quotient (stableLatticeSetoid O (ρ.prod σ))) := by
  obtain ⟨S, hS, hSρ⟩ := finite_quotient_stableLatticeSetoid_iff.1 hρ
  obtain ⟨T, hT, hTσ⟩ := finite_quotient_stableLatticeSetoid_iff.1 hσ
  choose F hF hmem using fun p : S × T ↦
    exists_finite_forall_exists_map_mem (hS p.1 p.1.property) (hT p.2 p.2.property)
  refine finite_quotient_stableLatticeSetoid_of_finite (Set.finite_iUnion hF) fun L hL ↦ ?_
  -- move `L ∩ V` and the image of `L` in `W` to the chosen representatives
  obtain ⟨P, hP, a, ha⟩ := hSρ _ (hL.comap (nonZeroDivisors O) (.inl K ρ σ)
    fun x y h ↦ by simpa [IntertwiningMap.inl_apply] using h)
  obtain ⟨Q, hQ, b, hb⟩ := hTσ _ (hL.map (nonZeroDivisors O) (.snd K ρ σ)
    (IntertwiningMap.snd_surjective ρ σ))
  let c := a.symm.prodCongr b.symm
  have hcs (v : V) (w : W) : c.symm (v, w) = (a v, b w) := c.injective (by simp [c])
  have hc (v : V) (w : W) : (v, w) ∈ L.map (c.toLinearMap.restrictScalars O) ↔ (a v, b w) ∈ L := by
    rw [← Equiv.toLinearEquiv_toLinearMap, ← LinearEquiv.restrictScalars_toLinearMap,
      mem_map_equiv, LinearEquiv.restrictScalars_symm_apply, Equiv.coe_symm, hcs]
  have haP (v : V) : a v ∈ P.map (a.toLinearMap.restrictScalars O) ↔ v ∈ P := by
    simp [mem_map, IntertwiningMap.toLinearMap_apply]
  have hbQ (w : W) : b w ∈ Q.map (b.toLinearMap.restrictScalars O) ↔ w ∈ Q := by
    simp [mem_map, IntertwiningMap.toLinearMap_apply]
  obtain ⟨e, he⟩ := hmem (⟨P, hP⟩, ⟨Q, hQ⟩) _ (hL.map_equiv c)
    (fun v ↦ by simp [hc, ← haP, ha]) (fun w ↦ by
      rw [← hbQ, hb]
      simp only [hc]
      refine ⟨?_, fun ⟨v, hv⟩ ↦ ⟨_, hv, by simp⟩⟩
      rintro ⟨x, hx, hxw⟩
      rw [LinearMap.restrictScalars_apply, IntertwiningMap.toLinearMap_apply,
        IntertwiningMap.snd_apply] at hxw
      exact ⟨a.symm x.1, by simpa [← hxw] using hx⟩)
  refine ⟨c.trans e, Set.mem_iUnion.2 ⟨(⟨P, hP⟩, ⟨Q, hQ⟩), ?_⟩⟩
  rwa [Equiv.map_trans_restrictScalars]

end Extension

section Semisimple

/-- **Reduction to irreducible representations.** Over a ring with finite quotients, a semisimple
representation has finitely many classes of stable lattices as soon as each of its irreducible
subrepresentations does. -/
theorem finite_quotient_stableLatticeSetoid_of_forall_isIrreducible [IsFractionRing O K]
    [Ring.HasFiniteQuotients O] [ρ.IsSemisimpleRepresentation]
    (h : ∀ S : Subrepresentation ρ, S.toRepresentation.IsIrreducible →
      Finite (Quotient (stableLatticeSetoid O S.toRepresentation))) :
    Finite (Quotient (stableLatticeSetoid O ρ)) := by
  cases isEmpty_or_nonempty {L : Submodule O V // ρ.IsStableLattice L} with
  | inl _ => infer_instance
  | inr hne =>
  obtain ⟨L, hL⟩ := hne
  have := hL.isFullLattice
  have : FiniteDimensional K V := IsFullLattice.finiteDimensional K L
  clear! L
  induction hn : finrank K V using Nat.strong_induction_on generalizing V with
  | _ n ih =>
    subst hn
    cases subsingleton_or_nontrivial V with
    | inl _ => infer_instance
    | inr _ =>
      -- split off an irreducible subrepresentation `S`, with complement `C`
      obtain ⟨S, hS⟩ := ρ.exists_isAtom
      obtain ⟨C, hC⟩ := exists_isCompl S
      have := h S (isIrreducible_toRepresentation_of_isAtom hS)
      have := C.subtype.isSemisimpleRepresentation_of_injective C.subtype_injective
      have hlt : finrank K C.toSubmodule < finrank K V := by
        refine finrank_lt fun htop ↦ hS.1 ?_
        have := (Subrepresentation.isCompl_toSubmodule.2 hC).disjoint
        rw [htop, disjoint_top] at this
        exact Subrepresentation.toSubmodule_injective this
      have : Finite (Quotient (stableLatticeSetoid O C.toRepresentation)) := by
        refine ih _ hlt (fun S' hS' ↦ ?_) inferInstance rfl
        -- an irreducible subrepresentation of `C` is one of `ρ`
        let f := C.subtype.comp S'.subtype
        let e := f.equivOfRange (C.subtype_injective.comp S'.subtype_injective)
          (P := f.range) rfl
        have := h f.range (e.isIrreducible hS')
        exact e.symm.finite_quotient_stableLatticeSetoid
      have := finite_quotient_stableLatticeSetoid_prod (O := O) (ρ := S.toRepresentation)
        (σ := C.toRepresentation)
      exact (Subrepresentation.equivProdOfIsCompl hC).symm.finite_quotient_stableLatticeSetoid

end Semisimple

end Representation
