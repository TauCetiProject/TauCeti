/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.PID
public import Mathlib.RingTheory.Finiteness.Cofinite
public import TauCeti.LinearAlgebra.TensorProduct.Basis
public import TauCeti.LinearAlgebra.TensorProduct.Equivariant
public import TauCeti.RepresentationTheory.Homological.ContCohomology.H1.SaturatedReduction
public import TauCeti.RingTheory.TensorProduct.Quotient

/-!
# Saturated modules of classes with torsion coefficients, cut out by relations

Let a topological monoid `G` act continuously on a finite free module `X` over a discrete
valuation ring `O`, let `L` be an `O`-submodule of `H¹(G, X)` with torsion-free quotient, and let
`Z_L` be the module of the continuous cocycles of the classes of `L`
(`TauCeti.ContCohomology.H1.cocyclesOf`), assumed finitely generated. A *relation* is a finitely
supported `f : G →₀ End_O X`; it *holds on* `Z_L` when `∑_g f(g) (c g) = 0` for every `c ∈ Z_L`.

Here the coefficients are `X ⊗[O] B` for a torsion `O`-module `B`, not necessarily finitely
generated: for instance a module killed by a power of the maximal ideal, or `Frac(O)/O`. The
group `G` and the ring `End_O X` act on the left factor. The image of `Z_L ⊗ B` in the maps
`G → X ⊗ B` is the supremum over `b : B` of the images of `Z_L` under `x ↦ x ⊗ b`, and the image
`L(B)` of `L ⊗ B` in `H¹(G, X ⊗ B)` is the supremum of the images of `L` under the coefficient
maps of `x ↦ x ⊗ b`.

A map `w : G → X ⊗ B` that obeys every relation holding on `Z_L` takes its values in `X ⊗ B₀`
for a finitely generated submodule `B₀ ≤ B`: in coordinates `w_a` for a basis of `X`, `w_a(g)`
depends linearly on the functional `c ↦ c(g)_a` on `Z_L`, and these functionals lie in the
finitely generated module `Hom(Z_L, O)`. Over a discrete valuation ring, `B₀` is a finite direct
sum of cyclic modules `O ⧸ (c_i)` with `c_i ≠ 0` (`Module.equiv_directSum_of_isTorsion`), and
`X ⊗ B₀ → X ⊗ B` is injective because `X` is free. Each component of `w` in
`X ⊗ O ⧸ (c_i) ≅ X / c_i X` then falls under the case of one cyclic quotient
(`TauCeti.ContCohomology.H1.exists_mem_cocyclesOf_comp_eq_iff`).

## Main results

* `TauCeti.ContCohomology.H1.linearCombination_d0_eq_zero_tensor`: a relation that holds on `Z_L`
  vanishes on the coboundaries with values in `X ⊗ B`, so that its value `λ_f` is defined on
  `H¹(G, X ⊗ B)` (`TauCeti.ContCohomology.H1.relationValue`). Here `B` is any `O`-module.
* `TauCeti.ContCohomology.H1.mem_iSup_map_compLeft_cocyclesOf_iff`: for a torsion `B`, a map
  `w : G → X ⊗ B` obeys every relation that holds on `Z_L` if and only if it lies in the image of
  `Z_L ⊗ B`.
* `H1.forall_linearCombination_cocyclesOf_iff_mem_iSup_map_explicitCoeff1_tensor`: for a
  torsion `B` and each `x ↦ x ⊗ b` continuous, a map `w : G → X ⊗ B` obeys every relation that
  holds on `Z_L` if and only if it is a continuous cocycle whose class lies in `L(B)`.
* `TauCeti.ContCohomology.H1.mem_iSup_map_explicitCoeff1_iff_forall_relationValue_eq_zero_tensor`:
  for a torsion `B` and each `x ↦ x ⊗ b` continuous, `L(B)` is the common kernel of the values
  `λ_f` of the relations `f` that hold on `Z_L`.

## References

* The folder `grh` of https://github.com/lsernau/grh-lean at commit
  72fead102f663d5c7a407964a13dc0cf9d977207: related formal work.
-/

public section

open Submodule Pointwise TensorProduct

namespace TauCeti.ContCohomology

section Cocycles

variable {G : Type*} [Monoid G] [TopologicalSpace G] {O X : Type*} [CommSemiring O]
  [AddCommGroup X] [Module O X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [DistribMulAction G X] [ContinuousSMul G X] [SMulCommClass G O X] [ContinuousConstSMul O X]
  {L : Submodule O (H1 G X)}

/-- **Relations holding on `Z_L` vanish on the coboundaries of `X ⊗ B`.** For any `O`-module
`B`, with `G` and `End_O X` acting on the left factor of `X ⊗[O] B`, a relation
`f : G →₀ End_O X` that holds on `Z_L` vanishes on every coboundary `g ↦ g • n - n` of
`X ⊗[O] B`. -/
theorem H1.linearCombination_d0_eq_zero_tensor {B : Type*} [AddCommGroup B] [Module O B]
    [SMulCommClass O G X] {f : G →₀ Module.End O X}
    (hf : ∀ c ∈ H1.cocyclesOf L, Finsupp.linearCombination (Module.End O X) c f = 0)
    (n : X ⊗[O] B) : Finsupp.linearCombination (Module.End O X) (d0 G (X ⊗[O] B) n) f = 0 := by
  induction n using TensorProduct.inductionOn with
  | tmul x b =>
    let τ := tmulDistribMulActionHom O G X b
    -- the coboundary of `x ⊗ b` is `τ ∘ d⁰ x`, where `τ y = y ⊗ b`
    have hd : d0 G (X ⊗[O] B) (x ⊗ₜ b) = ⇑τ ∘ d0 G X x := funext fun g ↦ by
      simpa [τ] using (map_d0_apply (τ : X →+ X ⊗[O] B) (map_smul τ) x g).symm
    rw [hd]
    exact H1.linearCombination_comp_eq_zero_of_mem_cocyclesOf (A := Module.End O X)
      (τ : X →+ X ⊗[O] B) (fun e y ↦ by simp [τ, smul_tmul']) hf (H1.d0_mem_cocyclesOf L x)
  | add n n' hn hn' =>
    simpa [hn, hn'] using
      (Finsupp.bilinearCombination (Module.End O X) ℕ).map_add₂ (d0 G _ n) (d0 G _ n') f

end Cocycles

section Lifting

variable {G : Type*} [Monoid G] [TopologicalSpace G] {O X : Type*} [CommRing O] [AddCommGroup X]
  [Module O X] [TopologicalSpace X] [IsTopologicalAddGroup X] [DistribMulAction G X]
  [ContinuousSMul G X] [SMulCommClass G O X] [ContinuousConstSMul O X]
  {L : Submodule O (H1 G X)} [IsDomain O] [IsDiscreteValuationRing O] [Module.Free O X]
  [Module.Finite O X]
  (hX : ∀ r ∈ nonZeroDivisors O, Topology.IsEmbedding fun x : X ↦ r • x)
  [Module.IsTorsionFree O (H1 G X ⧸ L)] (hfg : (H1.cocyclesOf L).FG)
  {B : Type*} [AddCommGroup B] [Module O B]

include hX hfg in
/-- The lifting step for a finite direct sum: if `B₀ ≤ B` is split by maps
`π_i : B₀ → O ⧸ (c_i)` and `σ_i : O ⧸ (c_i) → B` with `∑ σ_i ∘ π_i` the inclusion and `c_i ≠ 0`,
then a map `w : G → X ⊗ B` with values in `X ⊗ B₀` that obeys every relation holding on `Z_L` is
a finite sum of maps `g ↦ z_i g ⊗ σ_i 1` with `z_i ∈ Z_L`. -/
private theorem H1.mem_iSup_map_compLeft_cocyclesOf_of_sum_eq {ι : Type*} [Fintype ι]
    {c : ι → O} (hc : ∀ i, c i ≠ 0) {B₀ : Submodule O B}
    (π : ∀ i, B₀ →ₗ[O] O ⧸ O ∙ c i) (σ : ∀ i, (O ⧸ O ∙ c i) →ₗ[O] B)
    (hσπ : ∑ i, σ i ∘ₗ π i = B₀.subtype) {w : G → X ⊗[O] B}
    (hw : ∀ g, w g ∈ LinearMap.range (B₀.subtype.lTensor X))
    (h : ∀ f : G →₀ Module.End O X,
      (∀ c ∈ H1.cocyclesOf L, Finsupp.linearCombination (Module.End O X) c f = 0) →
        Finsupp.linearCombination (Module.End O X) w f = 0) :
    w ∈ ⨆ b : B,
      (H1.cocyclesOf L).map (LinearMap.compLeft ((TensorProduct.mk O X B).flip b) G) := by
  choose t ht using hw
  -- each component `g ↦ (1 ⊗ π_i) (t g)` is the reduction modulo `c_i` of some `z_i ∈ Z_L`
  have hz (i : ι) : ∃ z ∈ H1.cocyclesOf L,
      ⇑((TensorProduct.mk O X _).flip (1 : O ⧸ O ∙ c i)).toAddMonoidHom ∘ z =
        (π i).lTensor X ∘ t := by
    refine (H1.exists_mem_cocyclesOf_comp_eq_iff hX hfg (hc i) _
      (fun y ↦ Ideal.exists_tmul_one_eq _ y) (fun e x ↦ (smul_tmul' e x _).symm)
      (fun x ↦ ?_) _).2 fun f hf ↦ ?_
    · simp only [LinearMap.toAddMonoidHom_coe, LinearMap.flip_apply, TensorProduct.mk_apply]
      rw [← TensorProduct.tensorQuotEquivQuotSMul_symm_mk, LinearEquiv.map_eq_zero_iff,
        Submodule.Quotient.mk_eq_zero, ideal_span_singleton_smul]
    -- `X` is flat, so `t` obeys `f` because `w = (1 ⊗ inclusion) ∘ t` does; the maps `1 ⊗ φ`
    -- are `End_O X`-linear, so they commute with the relations
    have ht0 : Finsupp.linearCombination (Module.End O X) t f = 0 := by
      apply Module.Flat.lTensor_preserves_injective_linearMap (M := X) _ B₀.injective_subtype
      refine (Finsupp.apply_linearCombination _
        (AlgebraTensorModule.lTensor (Module.End O X) X B₀.subtype) t f).trans ?_
      rw [map_zero, ← h f hf]
      exact congrArg (Finsupp.linearCombination _ · f) (funext ht)
    refine (Finsupp.apply_linearCombination _
      (AlgebraTensorModule.lTensor (Module.End O X) X (π i)) t f).symm.trans ?_
    rw [ht0, map_zero]
  choose z hzL hzt using hz
  -- `w g = (1 ⊗ ∑ σ_i ∘ π_i) (t g) = ∑_i z_i g ⊗ σ_i 1`
  have hwz : w = ∑ i, LinearMap.compLeft ((TensorProduct.mk O X B).flip (σ i 1)) G (z i) := by
    funext g
    rw [← ht g, ← hσπ]
    simp only [LinearMap.lTensor_sum, LinearMap.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [LinearMap.lTensor_comp_apply, ← Function.comp_apply (f := ⇑((π i).lTensor X)), ← hzt i]
    simp
  rw [hwz]
  exact sum_mem fun i _ ↦ mem_iSup_of_mem (σ i 1) (mem_map_of_mem (hzL i))

omit [Module.Finite O X] [Module.IsTorsionFree O (H1 G X ⧸ L)] in
include hfg in
/-- The values of a map `w : G → X ⊗ B` that obeys every relation holding on `Z_L` lie in
`X ⊗ B₀` for a finitely generated `B₀ ≤ B`. In coordinates `w_a` for a basis `(e_a)` of `X`,
the relations `∑ r_{g,a} δ_g (e_{i₀} ⊗ e_a^*)` say that `w_a(g)` depends `O`-linearly on the
functional `c ↦ e_a^*(c g)` on `Z_L`, which ranges in the finitely generated `Hom(Z_L, O)`. -/
private theorem H1.exists_fg_forall_mem_range_lTensor {w : G → X ⊗[O] B}
    (h : ∀ f : G →₀ Module.End O X,
      (∀ c ∈ H1.cocyclesOf L, Finsupp.linearCombination (Module.End O X) c f = 0) →
        Finsupp.linearCombination (Module.End O X) w f = 0) :
    ∃ B₀ : Submodule O B, B₀.FG ∧ ∀ g, w g ∈ LinearMap.range (B₀.subtype.lTensor X) := by
  classical
  let e := Module.Free.chooseBasis O X
  let κ := equivFinsuppOfBasisLeft (N := B) e
  rcases isEmpty_or_nonempty (Module.Free.ChooseBasisIndex O X) with hι | ⟨⟨i₀⟩⟩
  · exact ⟨⊥, fg_bot, fun g ↦ ⟨0, κ.injective (Subsingleton.elim _ _)⟩⟩
  -- the coordinates of `w`, and the functionals `c ↦ e_a^*(c g)` on `Z_L`
  let W : G × _ → B := fun p ↦ κ (w p.1) p.2
  let v : G × _ → Module.Dual O (H1.cocyclesOf L) :=
    fun p ↦ e.coord p.2 ∘ₗ LinearMap.proj p.1 ∘ₗ (H1.cocyclesOf L).subtype
  let E : _ → Module.End O X := fun a ↦ (e.coord a).smulRight (e i₀)
  have hE (a) (t : X ⊗[O] B) : κ (E a • t) i₀ = κ t a := by
    induction t using TensorProduct.inductionOn with
    | tmul x b => simp [κ, E, smul_tmul', equivFinsuppOfBasisLeft_apply_tmul]
    | add t t' ht ht' => simp only [smul_add, map_add, Finsupp.add_apply, ht, ht']
  have key : LinearMap.ker (Finsupp.linearCombination O v) ≤
      LinearMap.ker (Finsupp.linearCombination O W) := fun r hr ↦ by
    -- the relation `∑ r_{g,a} δ_g E_a` holds on `Z_L`, so `w` obeys it
    let f : G →₀ Module.End O X := r.sum fun p c ↦ Finsupp.single p.1 (c • E p.2)
    have hf : ∀ c ∈ H1.cocyclesOf L, Finsupp.linearCombination (Module.End O X) c f = 0 :=
      fun c hc ↦ by
        have hlv := LinearMap.congr_fun (LinearMap.mem_ker.1 hr) ⟨c, hc⟩
        simp [v, Finsupp.linearCombination_apply, Finsupp.sum] at hlv
        simp [f, E, Finsupp.linearCombination_single, Finsupp.sum, ← mul_smul, ← Finset.sum_smul,
          hlv]
    have := congrArg (κ · i₀) (h f hf)
    simpa [f, W, map_finsuppSum, Finsupp.linearCombination_apply, hE] using this
  -- `ker v` has finitely generated cokernel, as `v` maps to the Noetherian `Hom(Z_L, O)`
  have : Module.Finite O (H1.cocyclesOf L) := Module.Finite.iff_fg.2 hfg
  refine ⟨LinearMap.range (Finsupp.linearCombination O W),
    range_fg_iff_ker_cofg.2 (CoFG.of_le key (CoFG.ker _)), fun g ↦ ?_⟩
  exact (e.mem_range_lTensor_subtype_iff _ _).2 fun a ↦ ⟨Finsupp.single (g, a) 1, by simp [W, κ]⟩

include hX hfg in
/-- **The maps that obey the relations, for torsion coefficients.** Let `O` be a discrete
valuation ring, `X` finite free with every nonzero divisor of `O` acting by an embedding,
`H¹(G, X) / L` torsion-free and `Z_L` finitely generated, and let `B` be a torsion `O`-module.
A map `w : G → X ⊗[O] B` obeys every relation that holds on `Z_L` if and only if it lies in the
image of `Z_L ⊗ B`, the supremum over `b : B` of the images of `Z_L` under `x ↦ x ⊗ b`. -/
theorem H1.mem_iSup_map_compLeft_cocyclesOf_iff (hB : Module.IsTorsion O B) {w : G → X ⊗[O] B} :
    w ∈ ⨆ b : B,
        (H1.cocyclesOf L).map (LinearMap.compLeft ((TensorProduct.mk O X B).flip b) G) ↔
      ∀ f : G →₀ Module.End O X,
        (∀ c ∈ H1.cocyclesOf L, Finsupp.linearCombination (Module.End O X) c f = 0) →
          Finsupp.linearCombination (Module.End O X) w f = 0 := by
  refine ⟨fun h f hf ↦ ?_, fun h ↦ ?_⟩
  · refine iSup_induction _ (motive := fun v ↦ Finsupp.linearCombination _ v f = 0) h
      (fun b v hv ↦ ?_) (Finsupp.linearCombination_zero_apply _ f) fun v v' hv hv' ↦ ?_
    · obtain ⟨z, hz, rfl⟩ := mem_map.1 hv
      exact H1.linearCombination_comp_eq_zero_of_mem_cocyclesOf (A := Module.End O X)
        ((TensorProduct.mk O X B).flip b).toAddMonoidHom (fun e y ↦ (smul_tmul' e y b).symm) hf hz
    · simpa [hv, hv'] using (Finsupp.bilinearCombination (Module.End O X) ℕ).map_add₂ v v' f
  classical
  -- the values of `w` lie in `X ⊗ B₀` for a finitely generated, hence finite direct sum of
  -- cyclic modules `O ⧸ (p_i ^ e_i)`, submodule `B₀ ≤ B`
  obtain ⟨B₀, hB₀, hsub⟩ := H1.exists_fg_forall_mem_range_lTensor hfg h
  have := Module.Finite.iff_fg.2 hB₀
  obtain ⟨ι, _, p, hp, e, ⟨φ⟩⟩ :=
    Module.equiv_directSum_of_isTorsion (M := B₀) fun b ↦ (hB (x := b)).imp fun _ ↦ Subtype.ext
  let M i := O ⧸ O ∙ p i ^ e i
  refine H1.mem_iSup_map_compLeft_cocyclesOf_of_sum_eq hX hfg (c := fun i ↦ p i ^ e i)
    (fun i ↦ pow_ne_zero _ (hp i).ne_zero) (fun i ↦ DirectSum.component O ι M i ∘ₗ φ.toLinearMap)
    (fun i ↦ B₀.subtype ∘ₗ φ.symm.toLinearMap ∘ₗ DirectSum.lof O ι M i) ?_
    hsub h
  ext b
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  -- an element of a finite direct sum is the sum of its components
  have hφb : ∑ i, DirectSum.lof O ι M i (DirectSum.component O ι M i (φ b)) = φ b :=
    DirectSum.sum_univ_of _
  rw [← map_sum, ← map_sum, hφb, φ.symm_apply_apply]

end Lifting

section Classes

variable {G : Type*} [Monoid G] [TopologicalSpace G] {O X : Type*} [CommRing O] [AddCommGroup X]
  [Module O X] [TopologicalSpace X] [IsTopologicalAddGroup X] [DistribMulAction G X]
  [ContinuousSMul G X] [SMulCommClass G O X] [ContinuousConstSMul O X]
  {L : Submodule O (H1 G X)} [IsDomain O] [IsDiscreteValuationRing O] [Module.Free O X]
  [Module.Finite O X]
  (hX : ∀ r ∈ nonZeroDivisors O, Topology.IsEmbedding fun x : X ↦ r • x)
  [Module.IsTorsionFree O (H1 G X ⧸ L)] (hfg : (H1.cocyclesOf L).FG)
  {B : Type*} [AddCommGroup B] [Module O B] [SMulCommClass O G X]
  [TopologicalSpace (X ⊗[O] B)] [IsTopologicalAddGroup (X ⊗[O] B)]
  [ContinuousSMul G (X ⊗[O] B)] (hτ : ∀ b : B, Continuous (tmulDistribMulActionHom O G X b))

include hX hfg in
/-- **The maps obeying the relations are the cocycles of the classes of `L(B)`.** Under the
hypotheses of `TauCeti.ContCohomology.H1.mem_iSup_map_compLeft_cocyclesOf_iff`, with
`X ⊗[O] B` a topological group with a continuous action of `G` on the left factor and each
`x ↦ x ⊗ b` continuous, a map `w : G → X ⊗ B` obeys every relation that holds on `Z_L` if and
only if it is a continuous cocycle whose class lies in the image `L(B)` of `L ⊗ B`, the supremum
over `b : B` of the images of `L` under the coefficient maps of `x ↦ x ⊗ b`. -/
theorem H1.forall_linearCombination_cocyclesOf_iff_mem_iSup_map_explicitCoeff1_tensor
    (hB : Module.IsTorsion O B) (w : G → X ⊗[O] B) :
    (∀ f : G →₀ Module.End O X,
      (∀ c ∈ H1.cocyclesOf L, Finsupp.linearCombination (Module.End O X) c f = 0) →
        Finsupp.linearCombination (Module.End O X) w f = 0) ↔
      ∃ hw : w ∈ Z1 G (X ⊗[O] B), ((⟨w, hw⟩ : Z1 G (X ⊗[O] B)) : H1 G (X ⊗[O] B)) ∈
        ⨆ b : B, L.toAddSubgroup.map
          (explicitCoeff1 G X (tmulDistribMulActionHom O G X b) (hτ b)) := by
  refine ⟨fun h ↦ ?_, fun ⟨hw, hx⟩ f hf ↦ ?_⟩
  · -- `w` lies in the image of `Z_L ⊗ B`; induct over the sum of the images of `Z_L`
    refine iSup_induction _ (motive := fun v ↦ ∃ hv : v ∈ Z1 G (X ⊗[O] B),
      ((⟨v, hv⟩ : Z1 G (X ⊗[O] B)) : H1 G (X ⊗[O] B)) ∈ ⨆ b : B, L.toAddSubgroup.map
        (explicitCoeff1 G X (tmulDistribMulActionHom O G X b) (hτ b)))
      ((H1.mem_iSup_map_compLeft_cocyclesOf_iff hX hfg hB).2 h) (fun b v hv ↦ ?_)
      ⟨zero_mem _, zero_mem _⟩ fun v v' ⟨hv, hx⟩ ⟨hv', hx'⟩ ↦ ⟨add_mem hv hv', add_mem hx hx'⟩
    obtain ⟨z, hz, rfl⟩ := mem_map.1 hv
    have hτz : LinearMap.compLeft ((TensorProduct.mk O X B).flip b) G z =
        ⇑(tmulDistribMulActionHom O G X b) ∘ z := funext fun g ↦ by simp
    rw [hτz]
    obtain ⟨hw, hx⟩ := H1.exists_comp_mem_Z1_mem_map_explicitCoeff1
      (tmulDistribMulActionHom O G X b) (hτ b) hz
    exact ⟨hw, AddSubgroup.mem_iSup_of_mem b hx⟩
  · simpa using H1.relationValue_eq_zero_of_mem_iSup_map_explicitCoeff1
      (fun b ↦ tmulDistribMulActionHom O G X b) hτ
      (fun b (e : Module.End O X) x ↦ by simp [smul_tmul']) hf
      (H1.linearCombination_d0_eq_zero_tensor hf) hx

include hX hfg in
/-- **The image of `L ⊗ B` is the common kernel of the relation values.** Under the hypotheses of
`H1.forall_linearCombination_cocyclesOf_iff_mem_iSup_map_explicitCoeff1_tensor`, a class
`x ∈ H¹(G, X ⊗ B)` lies in the image `L(B)` of `L ⊗ B` if and only if `λ_f(x) = 0` for every
relation `f` that holds on `Z_L`, where `λ_f(x) = ∑_g f(g) • z(g)` for any cocycle `z` of `x`
(`TauCeti.ContCohomology.H1.relationValue`, made well defined by
`TauCeti.ContCohomology.H1.linearCombination_d0_eq_zero_tensor`). -/
theorem H1.mem_iSup_map_explicitCoeff1_iff_forall_relationValue_eq_zero_tensor
    (hB : Module.IsTorsion O B) (x : H1 G (X ⊗[O] B)) :
    x ∈ ⨆ b : B, L.toAddSubgroup.map
        (explicitCoeff1 G X (tmulDistribMulActionHom O G X b) (hτ b)) ↔
      ∀ f : G →₀ Module.End O X,
        ∀ hf : ∀ c ∈ H1.cocyclesOf L, Finsupp.linearCombination (Module.End O X) c f = 0,
          H1.relationValue (R := ℕ) f (H1.linearCombination_d0_eq_zero_tensor hf) x = 0 := by
  induction x using QuotientAddGroup.induction_on with
  | H w =>
    simp only [H1.relationValue_mk]
    rw [H1.forall_linearCombination_cocyclesOf_iff_mem_iSup_map_explicitCoeff1_tensor hX hfg hτ hB]
    exact ⟨fun h ↦ ⟨w.property, h⟩, fun ⟨_, h⟩ ↦ h⟩

end Classes

end TauCeti.ContCohomology
