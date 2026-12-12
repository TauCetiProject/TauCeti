/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.GroupAction.Pi
public import TauCeti.RepresentationTheory.Homological.ContCohomology.H1.SaturatedReduction

/-!
# Saturated modules of classes with product coefficients, cut out by relations

Let a topological monoid `G` act continuously on a finite free module `X` over a discrete
valuation ring `O`, let `L` be an `O`-submodule of `H¹(G, X)` with torsion-free quotient, and let
`Z_L` be the module of the continuous cocycles of the classes of `L`
(`TauCeti.ContCohomology.H1.cocyclesOf`), assumed finitely generated. A *relation* is a finitely
supported `f : G →₀ End_O X`; it *holds on* `Z_L` when `∑_g f(g) (c g) = 0` for every `c ∈ Z_L`.

The file `SaturatedReduction` treats coefficients `N ≅ X / a X`, through a surjective
reduction `q : X → N` with kernel `a • X`, `a ≠ 0`. Here the coefficients are a product
`∏ i, N i` of such modules, with reductions `q_i : X → N i` of kernels `a_i • X`, on which `G` and
`End_O X` act coordinatewise. For an `O`-module `B = ⊕ i, O / a_i` with finitely many `i`,
`X ⊗ B ≅ ∏ i, X / a_i X`, and the image `L(B)` of `L ⊗ B` in `H¹(G, X ⊗ B)` is the sum `L(N)`
of the images of `L` under the coefficient maps of `Pi.single i ∘ q_i`. Over a discrete
valuation ring every finitely generated module killed by a power of the maximal ideal is of this
form, by the structure theorem for finitely generated modules over a principal ideal domain.

The relations act coordinatewise, so a map into the product obeys a relation exactly when each
of its components does, which reduces these coefficients to those of `SaturatedReduction`.

## Main results

* `TauCeti.ContCohomology.H1.linearCombination_d0_eq_zero_pi`: a relation that holds on `Z_L`
  vanishes on the coboundaries with values in `∏ i, N i`, so that its value `λ_f` is defined on
  `H¹(G, ∏ i, N i)` (`TauCeti.ContCohomology.H1.relationValue`).
* `TauCeti.ContCohomology.H1.forall_exists_mem_cocyclesOf_comp_eq_iff`: a map
  `w : G → ∏ i, N i` obeys every relation that holds on `Z_L` if and only if each component
  `g ↦ w g i` is `q_i ∘ z_i` for some `z_i ∈ Z_L`.
* `TauCeti.ContCohomology.H1.forall_linearCombination_cocyclesOf_iff_mem_iSup_map_explicitCoeff1_pi`
  : for finitely many factors, a map `w` obeys every relation that holds on `Z_L` if and only if it
  is a continuous cocycle whose class lies in `L(N)`.
* `TauCeti.ContCohomology.H1.mem_iSup_map_explicitCoeff1_iff_forall_relationValue_eq_zero_pi`:
  for finitely many factors, `L(N)` is the common kernel of the values `λ_f` of the relations `f`
  that hold on `Z_L`.

## References

* The folder `grh` of https://github.com/lsernau/grh-lean at commit
  72fead102f663d5c7a407964a13dc0cf9d977207: related formal work.
-/

public section

open Submodule Pointwise

namespace TauCeti.ContCohomology

section Cocycles

variable {G : Type*} [Monoid G] [TopologicalSpace G] {O X : Type*} [Semiring O] [AddCommGroup X]
  [Module O X] [TopologicalSpace X] [IsTopologicalAddGroup X] [DistribMulAction G X]
  [ContinuousSMul G X] [SMulCommClass G O X] [ContinuousConstSMul O X]
  {L : Submodule O (H1 G X)}

/-- **Relations holding on `Z_L` vanish on the coboundaries of a product.** Let `q_i : X → N i` be
surjective equivariant additive maps, compatible with actions of a semiring `A` on `X` and the
`N i`. A relation `f : G →₀ A` that holds on `Z_L` vanishes on every coboundary `g ↦ g • n - n`
of `∏ i, N i`, with `G` and `A` acting coordinatewise. -/
theorem H1.linearCombination_d0_eq_zero_pi {ι A : Type*} {N : ι → Type*}
    [∀ i, AddCommGroup (N i)] [∀ i, DistribMulAction G (N i)] [Semiring A] [Module A X]
    [∀ i, Module A (N i)] (q : ∀ i, X →+[G] N i) (hq : ∀ i, Function.Surjective (q i))
    (hqA : ∀ i (e : A) (x : X), q i (e • x) = e • q i x) {f : G →₀ A}
    (hf : ∀ c ∈ H1.cocyclesOf L, Finsupp.linearCombination A c f = 0) (n : ∀ i, N i) :
    Finsupp.linearCombination A (d0 G (∀ i, N i) n) f = 0 := by
  funext i
  -- the `i`-th component of the coboundary of `n` is the coboundary of `n i`
  have hd : ⇑(LinearMap.proj i : (∀ i, N i) →ₗ[A] N i) ∘ d0 G (∀ i, N i) n = d0 G (N i) (n i) :=
    funext fun g ↦ by simp [d0_apply]
  -- the `i`-th component of a linear combination is the combination of the components
  refine (Finsupp.apply_linearCombination A (LinearMap.proj i) _ f).trans ?_
  rw [hd]
  exact H1.linearCombination_d0_eq_zero (q i) (hq i) (hqA i) hf (n i)

end Cocycles

section Lifting

variable {G : Type*} [Monoid G] [TopologicalSpace G] {O X : Type*} [CommRing O] [AddCommGroup X]
  [Module O X] [TopologicalSpace X] [IsTopologicalAddGroup X] [DistribMulAction G X]
  [ContinuousSMul G X] [SMulCommClass G O X] [ContinuousConstSMul O X]
  {L : Submodule O (H1 G X)} [IsDomain O] [IsDiscreteValuationRing O] [Module.Free O X]
  [Module.Finite O X]
  (hX : ∀ r ∈ nonZeroDivisors O, Topology.IsEmbedding fun x : X ↦ r • x)
  [Module.IsTorsionFree O (H1 G X ⧸ L)] (hfg : (H1.cocyclesOf L).FG)
  {ι : Type*} {N : ι → Type*} [∀ i, AddCommGroup (N i)] [∀ i, Module (Module.End O X) (N i)]

include hX hfg in
/-- **The maps into a product that obey the relations.** Let `O` be a discrete valuation ring,
`X` finite free with every nonzero divisor of `O` acting by an embedding, `H¹(G, X) / L`
torsion-free and `Z_L` finitely generated, and let `q_i : X → N i` be surjective additive maps
compatible with the action of `End_O X`, with kernels `a_i • X` for some `a_i ≠ 0`. A map
`w : G → ∏ i, N i` obeys every relation that holds on `Z_L` if and only if, for every `i`, its
component `g ↦ w g i` is `q_i ∘ z` for some `z ∈ Z_L`. -/
theorem H1.forall_exists_mem_cocyclesOf_comp_eq_iff (q : ∀ i, X →+ N i)
    (hq : ∀ i, Function.Surjective (q i))
    (hqA : ∀ i (e : Module.End O X) (x : X), q i (e • x) = e • q i x) {a : ι → O}
    (ha : ∀ i, a i ≠ 0) (hker : ∀ i x, q i x = 0 ↔ x ∈ a i • (⊤ : Submodule O X))
    (w : G → ∀ i, N i) :
    (∀ i, ∃ z ∈ H1.cocyclesOf L, ⇑(q i) ∘ z = fun g ↦ w g i) ↔ ∀ f : G →₀ Module.End O X,
      (∀ c ∈ H1.cocyclesOf L, Finsupp.linearCombination (Module.End O X) c f = 0) →
        Finsupp.linearCombination (Module.End O X) w f = 0 := by
  -- a map into the product obeys a relation if and only if each of its components does
  have hpi (f : G →₀ Module.End O X) : Finsupp.linearCombination (Module.End O X) w f = 0 ↔
      ∀ i, Finsupp.linearCombination (Module.End O X) (fun g ↦ w g i) f = 0 := by
    refine funext_iff.trans (forall_congr' fun i ↦ ?_)
    -- the projection composed with `w` is the `i`-th component by definition
    exact iff_of_eq (congrArg (· = 0)
      (Finsupp.apply_linearCombination _ (LinearMap.proj (φ := N) i) w f))
  simp only [hpi, fun i ↦ H1.exists_mem_cocyclesOf_comp_eq_iff hX hfg (ha i) (q i) (hq i) (hqA i)
    (hker i)]
  exact ⟨fun h f hf i ↦ h i f hf, fun h i f hf ↦ h f hf i⟩

end Lifting

section Classes

variable {G : Type*} [Monoid G] [TopologicalSpace G] {O X : Type*} [CommRing O] [AddCommGroup X]
  [Module O X] [TopologicalSpace X] [IsTopologicalAddGroup X] [DistribMulAction G X]
  [ContinuousSMul G X] [SMulCommClass G O X] [ContinuousConstSMul O X]
  {L : Submodule O (H1 G X)} [IsDomain O] [IsDiscreteValuationRing O] [Module.Free O X]
  [Module.Finite O X]
  (hX : ∀ r ∈ nonZeroDivisors O, Topology.IsEmbedding fun x : X ↦ r • x)
  [Module.IsTorsionFree O (H1 G X ⧸ L)] (hfg : (H1.cocyclesOf L).FG)
  {ι : Type*} [Finite ι] [DecidableEq ι] {N : ι → Type*} [∀ i, AddCommGroup (N i)]
  [∀ i, TopologicalSpace (N i)] [∀ i, IsTopologicalAddGroup (N i)]
  [∀ i, DistribMulAction G (N i)] [∀ i, ContinuousSMul G (N i)]
  [∀ i, Module (Module.End O X) (N i)] (q : ∀ i, X →+[G] N i) (hqc : ∀ i, Continuous (q i))
  (hq : ∀ i, Function.Surjective (q i))
  (hqA : ∀ i (e : Module.End O X) (x : X), q i (e • x) = e • q i x) {a : ι → O}
  (ha : ∀ i, a i ≠ 0) (hker : ∀ i x, q i x = 0 ↔ x ∈ a i • (⊤ : Submodule O X))

include hX hfg hq hqA ha hker in
/-- **The maps obeying the relations are the cocycles of the classes of `L(N)`.** Under the
hypotheses of `TauCeti.ContCohomology.H1.forall_exists_mem_cocyclesOf_comp_eq_iff`, with finitely
many factors, each `q_i` equivariant and continuous and each `N i` carrying a continuous action
of `G`, a map `w : G → ∏ i, N i` obeys every relation that holds on `Z_L` if and only if it is a
continuous cocycle whose class lies in the image `L(N)` of `L`, the sum of the images of `L` under
the coefficient maps of `Pi.single i ∘ q_i`. -/
theorem H1.forall_linearCombination_cocyclesOf_iff_mem_iSup_map_explicitCoeff1_pi
    (w : G → ∀ i, N i) :
    (∀ f : G →₀ Module.End O X,
      (∀ c ∈ H1.cocyclesOf L, Finsupp.linearCombination (Module.End O X) c f = 0) →
        Finsupp.linearCombination (Module.End O X) w f = 0) ↔
      ∃ hw : w ∈ Z1 G (∀ i, N i), ((⟨w, hw⟩ : Z1 G (∀ i, N i)) : H1 G (∀ i, N i)) ∈
        ⨆ i, L.toAddSubgroup.map (explicitCoeff1 G X
          ((Pi.singleDistribMulActionHom G N i).comp (q i))
          ((continuous_single i).comp (hqc i))) := by
  refine ⟨fun h ↦ ?_, fun ⟨hw, hx⟩ f hf ↦ ?_⟩
  · have := Fintype.ofFinite ι
    choose z hz hzw using (H1.forall_exists_mem_cocyclesOf_comp_eq_iff hX hfg
      (fun i ↦ (q i : X →+ N i)) hq hqA ha hker w).2 h
    choose hwi hxi using fun i ↦ H1.exists_comp_mem_Z1_mem_map_explicitCoeff1
      ((Pi.singleDistribMulActionHom G N i).comp (q i)) ((continuous_single i).comp (hqc i)) (hz i)
    -- `w` is the sum over `i` of the cocycles `Pi.single i ∘ q_i ∘ z_i`
    let y : Z1 G (∀ i, N i) := ∑ i, ⟨_, hwi i⟩
    have hyw : (y : G → ∀ i, N i) = w := by
      funext g
      rw [← Finset.univ_sum_single (w g)]
      simp [y, Finset.sum_apply, ← congrFun (hzw _) g]
    subst hyw
    refine ⟨y.property, ?_⟩
    rw [Subtype.coe_eta, QuotientAddGroup.mk_sum]
    exact AddSubgroup.sum_mem _ fun i _ ↦ AddSubgroup.mem_iSup_of_mem i (hxi i)
  · simpa using H1.relationValue_eq_zero_of_mem_iSup_map_explicitCoeff1
      (fun i ↦ (Pi.singleDistribMulActionHom G N i).comp (q i))
      (fun i ↦ (continuous_single i).comp (hqc i)) (fun i e x ↦ by
        simp only [DistribMulActionHom.comp_apply, Pi.singleDistribMulActionHom_apply, hqA,
          Pi.single_smul]) hf
      (H1.linearCombination_d0_eq_zero_pi q hq hqA hf) hx

include hX hfg ha hker in
/-- **The image of `L` is the common kernel of the relation values.** Under the hypotheses of
`TauCeti.ContCohomology.H1.forall_linearCombination_cocyclesOf_iff_mem_iSup_map_explicitCoeff1_pi`,
a class `x ∈ H¹(G, ∏ i, N i)` lies in the image `L(N)` of `L` if and only if `λ_f(x) = 0` for
every relation `f` that holds on `Z_L`, where `λ_f(x) = ∑_g f(g) • z(g)` for any cocycle `z` of
`x` (`TauCeti.ContCohomology.H1.relationValue`, made well defined by
`TauCeti.ContCohomology.H1.linearCombination_d0_eq_zero_pi`). -/
theorem H1.mem_iSup_map_explicitCoeff1_iff_forall_relationValue_eq_zero_pi
    (x : H1 G (∀ i, N i)) :
    x ∈ ⨆ i, L.toAddSubgroup.map (explicitCoeff1 G X
        ((Pi.singleDistribMulActionHom G N i).comp (q i)) ((continuous_single i).comp (hqc i))) ↔
      ∀ f : G →₀ Module.End O X,
        ∀ hf : ∀ c ∈ H1.cocyclesOf L, Finsupp.linearCombination (Module.End O X) c f = 0,
          H1.relationValue (R := ℕ) f (H1.linearCombination_d0_eq_zero_pi q hq hqA hf) x = 0 := by
  induction x using QuotientAddGroup.induction_on with
  | H w =>
    simp only [H1.relationValue_mk]
    rw [H1.forall_linearCombination_cocyclesOf_iff_mem_iSup_map_explicitCoeff1_pi hX hfg q hqc hq
      hqA ha hker]
    exact ⟨fun h ↦ ⟨w.property, h⟩, fun ⟨_, h⟩ ↦ h⟩

end Classes

end TauCeti.ContCohomology
