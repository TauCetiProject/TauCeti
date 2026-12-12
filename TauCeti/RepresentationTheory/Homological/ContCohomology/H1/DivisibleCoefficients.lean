/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.H1.SaturatedReduction

/-!
# Saturated modules of classes with divisible coefficients, cut out by relations

Let a topological monoid `G` act continuously on a finite free module `X` over a discrete
valuation ring `O`, let `L` be an `O`-submodule of `H¹(G, X)` with torsion-free quotient, and let
`Z_L` be the module of the continuous cocycles of the classes of `L`
(`TauCeti.ContCohomology.H1.cocyclesOf`), assumed finitely generated. A *relation* is a finitely
supported `f : G →₀ End_O X`; it *holds on* `Z_L` when `∑_g f(g) (c g) = 0` for every `c ∈ Z_L`.

The file `SaturatedReduction` treats coefficients `N ≅ X / a X`. Here `N` is a directed union of
images of such reductions: maps `q_i : X → N`, equivariant and compatible with the action of
`End_O X`, with kernel `a_i • X` for some `a_i ≠ 0`, whose ranges are directed and cover `N`.
The model is `N = X ⊗ Frac(O)/O`, with `q_k (x) = ℓ^{-k} x mod X` of range `ℓ^{-k} X / X`. The
image `L(N)` of `L` in `H¹(G, N)` is the supremum of the images of `L` under the coefficient maps
of the `q_i`; for `N = X ⊗ Frac(O)/O` it is the image of `L ⊗ Frac(O)`. A map `G → N` with
finitely many values, for instance a locally constant map on a compact `G`, takes all its values
in the range of one `q_i`, which reduces these coefficients to those of `SaturatedReduction`.

## Main results

* `TauCeti.ContCohomology.H1.exists_mem_cocyclesOf_comp_eq_iff_of_forall_mem_range`: if `q` has
  kernel `a • X` with `a ≠ 0` and `w` takes its values in the range of `q`, then `w` obeys every
  relation that holds on `Z_L` if and only if `w = q ∘ z` for some `z ∈ Z_L`.
* `TauCeti.ContCohomology.H1.exists_mem_cocyclesOf_comp_eq_iff_of_finite_range`: a map `w` with
  finitely many values obeys every relation that holds on `Z_L` if and only if `w = q_i ∘ z` for
  some `i` and some `z ∈ Z_L`.
* `TauCeti.ContCohomology.H1.relationValue_eq_zero_of_mem_iSup_map_explicitCoeff1`: the value
  `λ_f` of a relation that holds on `Z_L`, well defined on `H¹(G, N)` by
  `TauCeti.ContCohomology.H1.linearCombination_d0_eq_zero_of_forall_exists_mem_range`, vanishes
  on `L(N)`.
* `TauCeti.ContCohomology.H1.forall_linearCombination_cocyclesOf_iff_mem_iSup_map_explicitCoeff1`:
  a map `w` with finitely many values obeys every relation that holds on `Z_L` if and only if it
  is a continuous cocycle whose class lies in `L(N)`.
* `TauCeti.ContCohomology.H1.mem_iSup_map_explicitCoeff1_iff_forall_relationValue_eq_zero`: for
  a compact `G` and a discrete `N`, `L(N)` is the common kernel of the values `λ_f` of the
  relations `f` that hold on `Z_L`.

## References

* S. Bloch and K. Kato, *L-functions and Tamagawa numbers of motives*, The Grothendieck
  Festschrift, Vol. I, Progress in Mathematics 86, Birkhäuser, 1990: the source of the finite
  local condition `H¹_f`, a saturated module of classes of this kind.
* The folder `grh` of https://github.com/lsernau/grh-lean at commit
  72fead102f663d5c7a407964a13dc0cf9d977207: the formal proof whose route these results follow.
-/

public section

open Submodule Pointwise

namespace TauCeti.ContCohomology

section Lifting

variable {G : Type*} [Monoid G] [TopologicalSpace G] {O X : Type*} [CommRing O] [AddCommGroup X]
  [Module O X] [TopologicalSpace X] [IsTopologicalAddGroup X] [DistribMulAction G X]
  [ContinuousSMul G X] [SMulCommClass G O X] [ContinuousConstSMul O X]
  {L : Submodule O (H1 G X)} [IsDomain O] [IsDiscreteValuationRing O] [Module.Free O X]
  [Module.Finite O X]
  (hX : ∀ r ∈ nonZeroDivisors O, Topology.IsEmbedding fun x : X ↦ r • x)
  [Module.IsTorsionFree O (H1 G X ⧸ L)] (hfg : (H1.cocyclesOf L).FG)
  {N : Type*} [AddCommGroup N] [Module (Module.End O X) N]

include hX hfg in
/-- **The maps into the range of a reduction that obey the relations.** Under the hypotheses of
`TauCeti.ContCohomology.H1.exists_mem_cocyclesOf_comp_eq_iff`, but with `q : X → N` not
necessarily surjective, a map `w : G → N` with values in the range of `q` obeys every relation
that holds on `Z_L` if and only if `w = q ∘ z` for some `z ∈ Z_L`. -/
theorem H1.exists_mem_cocyclesOf_comp_eq_iff_of_forall_mem_range (q : X →+ N)
    (hqA : ∀ (e : Module.End O X) (x : X), q (e • x) = e • q x) {a : O} (ha : a ≠ 0)
    (hker : ∀ x, q x = 0 ↔ x ∈ a • (⊤ : Submodule O X)) {w : G → N}
    (hw : ∀ g, w g ∈ Set.range q) :
    (∃ z ∈ H1.cocyclesOf L, ⇑q ∘ z = w) ↔ ∀ f : G →₀ Module.End O X,
      (∀ c ∈ H1.cocyclesOf L, Finsupp.linearCombination (Module.End O X) c f = 0) →
        Finsupp.linearCombination (Module.End O X) w f = 0 := by
  -- `q` as an `End_O X`-linear map, corestricted to its range `S`, onto which it is surjective
  let qL : X →ₗ[Module.End O X] N := { toFun := q, map_add' := map_add q, map_smul' := hqA }
  have key := H1.exists_mem_cocyclesOf_comp_eq_iff hX hfg ha qL.rangeRestrict.toAddMonoidHom
    qL.surjective_rangeRestrict (map_smul qL.rangeRestrict)
    (fun x ↦ coe_eq_zero.symm.trans (hker x)) (fun g ↦ (⟨w g, hw g⟩ : LinearMap.range qL))
  -- the linear combinations of the corestriction of `w` to `S` are those of `w`, seen in `S`
  have hlc (f : G →₀ Module.End O X) :
      Finsupp.linearCombination _ (fun g ↦ (⟨w g, hw g⟩ : LinearMap.range qL)) f = 0 ↔
        Finsupp.linearCombination _ w f = 0 := by
    rw [← coe_eq_zero, ← subtype_apply, Finsupp.apply_linearCombination]
    -- the inclusion of `S` composed with the corestriction of `w` is `w` by definition
    exact Iff.rfl
  refine (exists_congr fun z ↦ and_congr_right fun _ ↦ ?_).trans
    (key.trans (forall_congr' fun f ↦ imp_congr_right fun _ ↦ hlc f))
  simp only [funext_iff, Function.comp_apply, Subtype.ext_iff]
  -- the inclusion of `S` composed with the corestriction of `q` is `q` by definition
  exact Iff.rfl

include hX hfg in
/-- **The maps with finitely many values that obey the relations.** Let `O` be a discrete
valuation ring, `X` finite free with every nonzero divisor of `O` acting by an embedding,
`H¹(G, X) / L` torsion-free and `Z_L` finitely generated, and let `q_i : X → N` be additive
maps compatible with the action of `End_O X`, with kernels `a_i • X` for some `a_i ≠ 0`, whose
ranges are directed and cover `N`. A map `w : G → N` with finitely many values
obeys every relation that holds on `Z_L` if and only if `w = q_i ∘ z` for some `i` and some
`z ∈ Z_L`. -/
theorem H1.exists_mem_cocyclesOf_comp_eq_iff_of_finite_range {ι : Type*} (q : ι → X →+ N)
    (hqA : ∀ i (e : Module.End O X) (x : X), q i (e • x) = e • q i x) {a : ι → O}
    (ha : ∀ i, a i ≠ 0) (hker : ∀ i x, q i x = 0 ↔ x ∈ a i • (⊤ : Submodule O X))
    (hdir : Directed (· ⊆ ·) fun i ↦ Set.range (q i)) (hN : ∀ n, ∃ i, n ∈ Set.range (q i))
    {w : G → N} (hw : (Set.range w).Finite) :
    (∃ i, ∃ z ∈ H1.cocyclesOf L, ⇑(q i) ∘ z = w) ↔ ∀ f : G →₀ Module.End O X,
      (∀ c ∈ H1.cocyclesOf L, Finsupp.linearCombination (Module.End O X) c f = 0) →
        Finsupp.linearCombination (Module.End O X) w f = 0 := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨i, z, hz, rfl⟩
    exact (H1.exists_mem_cocyclesOf_comp_eq_iff_of_forall_mem_range hX hfg (q i) (hqA i) (ha i)
      (hker i) fun g ↦ ⟨z g, rfl⟩).1 ⟨z, hz, rfl⟩
  have : Nonempty ι := (hN 0).nonempty
  -- the finitely many values of `w` lie in the range of a single `q i`
  obtain ⟨i, hi⟩ := hdir.exists_mem_subset_of_finset_subset_biUnion (s := hw.toFinset) <| by
    rw [hw.coe_toFinset]
    rintro _ ⟨g, rfl⟩
    exact Set.mem_iUnion.2 (hN (w g))
  rw [hw.coe_toFinset] at hi
  exact ⟨i, (H1.exists_mem_cocyclesOf_comp_eq_iff_of_forall_mem_range hX hfg (q i) (hqA i) (ha i)
    (hker i) fun g ↦ hi ⟨g, rfl⟩).2 h⟩

end Lifting

section Values

variable {G : Type*} [Monoid G] [TopologicalSpace G] {O X : Type*} [Ring O] [AddCommGroup X]
  [Module O X] [TopologicalSpace X] [IsTopologicalAddGroup X] [DistribMulAction G X]
  [ContinuousSMul G X] [SMulCommClass G O X] [ContinuousConstSMul O X]
  {L : Submodule O (H1 G X)} {N : Type*} [AddCommGroup N] [TopologicalSpace N]
  [IsTopologicalAddGroup N] [DistribMulAction G N] [ContinuousSMul G N] {ι : Type*}
  (q : ι → X →+[G] N) (hqc : ∀ i, Continuous (q i)) [Module (Module.End O X) N]
  (hqA : ∀ i (e : Module.End O X) (x : X), q i (e • x) = e • q i x)
  (hN : ∀ n, ∃ i, n ∈ Set.range (q i))

/-- **The values of the relations vanish on the image of `L`.** Under the hypotheses of
`TauCeti.ContCohomology.H1.linearCombination_d0_eq_zero_of_forall_exists_mem_range` for
`A = End_O X`, with each `q_i` continuous, the value `λ_f` of a relation `f` that holds on `Z_L`
vanishes on the image `L(N)` of `L`, the supremum of the images of `L` under the coefficient maps
of the `q_i`. -/
theorem H1.relationValue_eq_zero_of_mem_iSup_map_explicitCoeff1 {f : G →₀ Module.End O X}
    (hf : ∀ c ∈ H1.cocyclesOf L, Finsupp.linearCombination (Module.End O X) c f = 0)
    {x : H1 G N} (hx : x ∈ ⨆ i, L.toAddSubgroup.map (explicitCoeff1 G X (q i) (hqc i))) :
    H1.relationValue (R := ℕ) f
      (H1.linearCombination_d0_eq_zero_of_forall_exists_mem_range q hqA hN hf) x = 0 := by
  -- each image of `L` lies in the kernel of `λ_f`
  refine (iSup_le (fun i ↦ ?_) : _ ≤ (H1.relationValue (R := ℕ) f
    (H1.linearCombination_d0_eq_zero_of_forall_exists_mem_range q hqA hN hf)).toAddMonoidHom.ker)
    hx
  rintro _ ⟨y, hyL, rfl⟩
  rw [AddMonoidHom.mem_ker, LinearMap.toAddMonoidHom_coe]
  induction y using QuotientAddGroup.induction_on with
  | H z =>
    have hc : _ = ⇑(q i) ∘ (z : G → X) := coe_cocyclesMap1_id_eq_comp G X N (q i : X →+ N)
      (hqc i) (fun g m ↦ map_smul (q i) g m) z
    rw [explicitCoeff1_mk, H1.relationValue_mk, hc]
    exact H1.linearCombination_comp_eq_zero_of_mem_cocyclesOf (q i : X →+ N) (hqA i) hf
      ((H1.coe_mem_cocyclesOf_iff z).2 hyL)

end Values

section Classes

variable {G : Type*} [Monoid G] [TopologicalSpace G] {O X : Type*} [CommRing O] [AddCommGroup X]
  [Module O X] [TopologicalSpace X] [IsTopologicalAddGroup X] [DistribMulAction G X]
  [ContinuousSMul G X] [SMulCommClass G O X] [ContinuousConstSMul O X]
  {L : Submodule O (H1 G X)} {N : Type*} [AddCommGroup N] [TopologicalSpace N]
  [IsTopologicalAddGroup N] [DistribMulAction G N] [ContinuousSMul G N] {ι : Type*}
  (q : ι → X →+[G] N) (hqc : ∀ i, Continuous (q i)) [Module (Module.End O X) N]
  (hqA : ∀ i (e : Module.End O X) (x : X), q i (e • x) = e • q i x)
  (hN : ∀ n, ∃ i, n ∈ Set.range (q i)) [IsDomain O] [IsDiscreteValuationRing O]
  [Module.Free O X] [Module.Finite O X]
  (hX : ∀ r ∈ nonZeroDivisors O, Topology.IsEmbedding fun x : X ↦ r • x)
  [Module.IsTorsionFree O (H1 G X ⧸ L)] (hfg : (H1.cocyclesOf L).FG) {a : ι → O}
  (ha : ∀ i, a i ≠ 0) (hker : ∀ i x, q i x = 0 ↔ x ∈ a i • (⊤ : Submodule O X))
  (hdir : Directed (· ⊆ ·) fun i ↦ Set.range (q i))

include hX hfg ha hker hdir hqA hN in
/-- **The maps obeying the relations are the cocycles of the classes of `L(N)`.** Under the
hypotheses of `TauCeti.ContCohomology.H1.exists_mem_cocyclesOf_comp_eq_iff_of_finite_range`, with
each `q_i` equivariant and continuous and `N` carrying a continuous action of `G`, a map
`w : G → N` with finitely many values obeys every relation that holds on `Z_L` if and only if it
is a continuous cocycle whose class lies in the image `L(N)` of `L`, the supremum of the images
of `L` under the coefficient maps of the `q_i`. -/
theorem H1.forall_linearCombination_cocyclesOf_iff_mem_iSup_map_explicitCoeff1 {w : G → N}
    (hw : (Set.range w).Finite) :
    (∀ f : G →₀ Module.End O X,
      (∀ c ∈ H1.cocyclesOf L, Finsupp.linearCombination (Module.End O X) c f = 0) →
        Finsupp.linearCombination (Module.End O X) w f = 0) ↔
      ∃ hw : w ∈ Z1 G N, ((⟨w, hw⟩ : Z1 G N) : H1 G N) ∈
        ⨆ i, L.toAddSubgroup.map (explicitCoeff1 G X (q i) (hqc i)) := by
  refine ⟨fun h ↦ ?_, fun ⟨hw, hx⟩ f hf ↦ ?_⟩
  · obtain ⟨i, z, hz, rfl⟩ := (H1.exists_mem_cocyclesOf_comp_eq_iff_of_finite_range hX hfg
      (fun i ↦ (q i : X →+ N)) hqA ha hker hdir hN hw).2 h
    obtain ⟨hw, hx⟩ := H1.exists_comp_mem_Z1_mem_map_explicitCoeff1 (q i) (hqc i) hz
    exact ⟨hw, AddSubgroup.mem_iSup_of_mem i hx⟩
  · simpa using H1.relationValue_eq_zero_of_mem_iSup_map_explicitCoeff1 q hqc hqA hN hf hx

include hX hfg ha hker hdir in
/-- **The image of `L` is the common kernel of the relation values.** Under the hypotheses of
`TauCeti.ContCohomology.H1.forall_linearCombination_cocyclesOf_iff_mem_iSup_map_explicitCoeff1`,
with `G` compact and `N` discrete, a class `x ∈ H¹(G, N)` lies in the image `L(N)` of `L` if and
only if `λ_f(x) = 0` for every relation `f` that holds on `Z_L`, where `λ_f(x) = ∑_g f(g) • z(g)`
for any cocycle `z` of `x` (`TauCeti.ContCohomology.H1.relationValue`). -/
theorem H1.mem_iSup_map_explicitCoeff1_iff_forall_relationValue_eq_zero [CompactSpace G]
    [DiscreteTopology N] (x : H1 G N) :
    x ∈ ⨆ i, L.toAddSubgroup.map (explicitCoeff1 G X (q i) (hqc i)) ↔
      ∀ f : G →₀ Module.End O X,
        ∀ hf : ∀ c ∈ H1.cocyclesOf L, Finsupp.linearCombination (Module.End O X) c f = 0,
          H1.relationValue (R := ℕ) f
            (H1.linearCombination_d0_eq_zero_of_forall_exists_mem_range q hqA hN hf) x = 0 := by
  refine ⟨fun hx f hf ↦ H1.relationValue_eq_zero_of_mem_iSup_map_explicitCoeff1 q hqc hqA hN hf hx,
    fun h ↦ ?_⟩
  induction x using QuotientAddGroup.induction_on with
  | H w =>
    -- a continuous map from a compact space to a discrete one has finitely many values
    have hfin : (Set.range (w : G → N)).Finite :=
      (isCompact_range (mem_Z1_iff.1 w.property).1).finite_of_discrete
    obtain ⟨_, hx⟩ := (H1.forall_linearCombination_cocyclesOf_iff_mem_iSup_map_explicitCoeff1 q hqc
      hqA hN hX hfg ha hker hdir hfin).1 fun f hf ↦ by simpa using h f hf
    exact hx

end Classes

end TauCeti.ContCohomology
