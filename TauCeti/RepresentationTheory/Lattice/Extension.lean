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

/-- **Splitting an extension of lattices with a bounded denominator.** Let `P ⊆ V` be arbitrary and
let `Q ⊆ W` be a full lattice. There is one `c ≠ 0` such that every `O`-submodule `L` of `V × W`
with `L ∩ V = P` and image `Q` in `W` is, up to `c`, the graph of a `K`-linear map `f : W → V`
modulo `P`. -/
private theorem exists_linearMap_forall_smul_sub_mem [IsFractionRing O K] (P : Submodule O V)
    (Q : Submodule O W) [Q.IsFullLattice K] :
    ∃ c : O, c ≠ 0 ∧ ∀ L : Submodule O (V × W), (∀ v, (v, 0) ∈ L ↔ v ∈ P) →
      (∀ w, w ∈ Q ↔ ∃ v, (v, w) ∈ L) →
        ∃ f : W →ₗ[K] V, ∀ v w, (v, w) ∈ L → c • (v - f w) ∈ P := by
  have hspan : ⊤ ≤ span K (Q : Set W) := (IsFullLattice.span_eq_top (M := Q)).ge
  let b := Basis.ofSpan hspan
  have hb (i) : b i ∈ Q := Basis.ofSpan_subset hspan ⟨i, rfl⟩
  obtain ⟨c, hc, h⟩ := IsLattice.exists_ne_zero_forall_smul_mem K (span O (Set.range b))
    (by rw [span_span_of_tower, b.span_eq]) (IsLattice.fg K Q)
  refine ⟨c, hc, fun L hP hQ ↦ ?_⟩
  choose v hv using fun i ↦ (hQ (b i)).1 (hb i)
  refine ⟨b.constr K v, fun x w hxw ↦ ?_⟩
  -- on the span of the basis the graph of the chosen map is contained in `L`
  have hgraph : ∀ w ∈ span O (Set.range b), (b.constr K v w, w) ∈ L := by
    intro w hw
    induction hw using span_induction with
    | mem w hw =>
      obtain ⟨i, rfl⟩ := hw
      simpa using hv i
    | zero =>
      rw [map_zero]
      exact L.zero_mem
    | add w w' _ _ h h' => simpa using L.add_mem h h'
    | smul a w _ h => simpa [LinearMap.map_smul_of_tower] using L.smul_mem a h
  have := L.sub_mem (L.smul_mem c hxw) (hgraph _ (h w ((hQ w).2 ⟨x, hxw⟩)))
  rw [← hP]
  simpa [LinearMap.map_smul_of_tower, smul_sub] using this

/-- **Maps equivariant modulo a lattice.** Let `P ⊆ V` and `Q ⊆ W` be full lattices. The `K`-linear
maps `f : W → V` which are equivariant on `Q` modulo `P` are the sums of an equivariant map, a map
taking `Q` into `P`, and one of finitely many maps. -/
private theorem exists_finite_forall_sub_sub_mem [IsFractionRing O K] [Ring.HasFiniteQuotients O]
    (ρ : Representation K G V) (σ : Representation K G W) (P : Submodule O V) (Q : Submodule O W)
    [P.IsFullLattice K] [Q.IsFullLattice K] :
    ∃ T : Set (W →ₗ[K] V), T.Finite ∧ ∀ f : W →ₗ[K] V,
      (∀ g, ∀ w ∈ Q, ρ g (f w) - f (σ g w) ∈ P) →
        ∃ a : σ.IntertwiningMap ρ, ∃ t ∈ T, ∀ w ∈ Q, f w - a w - t w ∈ P := by
  have : FiniteDimensional K V := IsFullLattice.finiteDimensional K P
  have : FiniteDimensional K W := IsFullLattice.finiteDimensional K Q
  -- the lattice `H` of integral maps and the obstructions `φ g` to equivariance
  let H : Submodule O (W →ₗ[K] V) :=
    (Q.compatibleMaps P).comap (LinearMap.restrictScalarsₗ O K W V O)
  have : H.IsFullLattice K := isFullLattice_comap_compatibleMaps Q P
  let φ (g : G) : (W →ₗ[K] V) →ₗ[K] W →ₗ[K] V :=
    LinearMap.compRight K (ρ g) - LinearMap.lcomp K V (σ g)
  have hφ (g : G) (f : W →ₗ[K] V) (w : W) : φ g f w = ρ g (f w) - f (σ g w) := by simp [φ]
  obtain ⟨r, hr, hdenom⟩ := exists_ne_zero_forall_smul_sub_mem φ
    (IsFullLattice.span_eq_top (M := H)) (IsLattice.fg K H)
  have hrK : algebraMap O K r ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective O K)).2 hr
  have hinv (f : W →ₗ[K] V) : (algebraMap O K r)⁻¹ • r • f = f := by
    rw [← algebraMap_smul K r f, inv_smul_smul₀ hrK]
  -- the finitely many maps are representatives of `H / r H`, divided by `r`
  have := IsDomain.of_faithfulSMul O K
  have : Finite (O ⧸ Ideal.span {r}) :=
    Ring.HasFiniteQuotients.finiteQuotient (Ideal.span_singleton_eq_bot.not.2 hr)
  obtain ⟨T, -, hT, hrep⟩ :=
    exists_finite_subset_forall_sub_mem_smul (IsLattice.fg K H) (Ideal.span {r})
  refine ⟨((algebraMap O K r)⁻¹ • ·) '' T, hT.image _, fun f hf ↦ ?_⟩
  obtain ⟨u, hu, hfu⟩ := hdenom f fun g w hw ↦ by simpa [hφ] using hf g w hw
  obtain ⟨t, ht, hrt⟩ := hrep _ hfu
  rw [ideal_span_singleton_smul] at hrt
  obtain ⟨h, hh, hrh⟩ := (mem_smul_pointwise_iff_exists _ _ _).1 hrt
  have hsum : f - (algebraMap O K r)⁻¹ • u - (algebraMap O K r)⁻¹ • t = h := by
    rw [← hinv h, hrh, smul_sub, smul_sub, hinv]
  refine ⟨⟨(algebraMap O K r)⁻¹ • u, fun g ↦ LinearMap.ext fun w ↦ ?_⟩, _, ⟨t, ht, rfl⟩,
    fun w hw ↦ ?_⟩
  · have := LinearMap.congr_fun (hu g) w
    rw [hφ, LinearMap.zero_apply, sub_eq_zero] at this
    simp [this]
  · have := hh hw
    rw [← hsum] at this
    exact this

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
  obtain ⟨T, hT, hfT⟩ := exists_finite_forall_sub_sub_mem ρ σ P' Q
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
  obtain ⟨P, hP, a, ha⟩ := hSρ _ (hL.comap (.inl K ρ σ) (LinearMap.inl_injective (R := K)))
  obtain ⟨Q, hQ, b, hb⟩ := hTσ _ (hL.map (.snd K ρ σ) (IntertwiningMap.snd_surjective ρ σ))
  let c := a.symm.prodCongr b.symm
  have hc (v : V) (w : W) : (v, w) ∈ L.map (c.toLinearMap.restrictScalars O) ↔ (a v, b w) ∈ L := by
    constructor
    · rintro ⟨x, hx, hxc⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hxc
      simpa [c] using hx
    · exact fun h ↦ ⟨_, h, by simp [c]⟩
  have haP (v : V) : a v ∈ P.map (a.toLinearMap.restrictScalars O) ↔ v ∈ P :=
    a.injective.mem_set_image
  have hbQ (w : W) : b w ∈ Q.map (b.toLinearMap.restrictScalars O) ↔ w ∈ Q :=
    b.injective.mem_set_image
  obtain ⟨e, he⟩ := hmem (⟨P, hP⟩, ⟨Q, hQ⟩) _ ((isStableLattice_map_equiv_iff c).2 hL)
    (fun v ↦ by simp [hc, ← haP, ha]) (fun w ↦ by
      rw [← hbQ, hb]
      simp only [hc]
      refine ⟨?_, fun ⟨v, hv⟩ ↦ ⟨_, hv, rfl⟩⟩
      rintro ⟨⟨v, w'⟩, hv, rfl : w' = b w⟩
      exact ⟨a.symm v, by simpa using hv⟩)
  refine ⟨c.trans e, Set.mem_iUnion.2 ⟨(⟨P, hP⟩, ⟨Q, hQ⟩), ?_⟩⟩
  rw [← map_comp] at he
  exact he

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
