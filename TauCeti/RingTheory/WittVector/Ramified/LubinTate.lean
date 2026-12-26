/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.FormalGroup.LubinTate.FormalModule
public import TauCeti.RingTheory.FormalGroup.Module.UniversalCover.Lift
public import TauCeti.RingTheory.WittVector.Ramified.Complete
public import TauCeti.RingTheory.WittVector.Ramified.Twisted.Teichmuller
import TauCeti.Topology.Algebra.TopologicallyNilpotent.Basic

/-!
# The Lubin–Tate Teichmüller lift

Let `O` be a discrete valuation ring with uniformizer `π` and residue field with `q` elements, and
let `A` be an `O`-algebra with `π = 0` in which every element has exactly one `q`-th root. Give `A`
the `ϖ`-adic and `W_O(A)` the `(π, [ϖ])`-adic topology, and suppose that both are complete and
Hausdorff. For a Lubin–Tate formal `O`-module, the points over `W_O(A)` reduce to the points over
`A` by the zeroth Witt coordinate, and this reduction has exactly one `O`-linear section
`x ↦ [x]_LT`. It is the limit of `[πⁿ]_LT([x ^ (q⁻ⁿ)])`.

## Main definitions

* `TauCeti.IsLubinTateSeries.teichmullerLift`: the map `x ↦ [x]_LT`, under the hypotheses above.

## Main results

* `TauCeti.IsLubinTateSeries.teichmullerLift_injective`: it is injective.
* `TauCeti.IsLubinTateSeries.tendsto_pow_smul_teichmullerLift`: it is the limit of
  `[πⁿ]_LT([yₙ])` when `yₙ ^ qⁿ = x`.
* `TauCeti.IsLubinTateSeries.isTopologicallyNilpotent_coeff_teichmullerLift`: all Witt coordinates
  of `[x]_LT` are topologically nilpotent.
* `TauCeti.IsLubinTateSeries.val_teichmullerLift_eq_twistedTeichmuller`: if the Lubin–Tate series is
  a polynomial `Q`, then `[x]_LT` is the `Q`-Teichmüller representative `[x]_Q`.

## References

* L. Fargues and J.-M. Fontaine, *Courbes et fibrés vectoriels en théorie de Hodge p-adique*,
  Astérisque 406 (2018), §1.2.
-/

public section

noncomputable section

open Filter FormalGroup IsLocalRing Topology
open Ideal (span)

namespace TauCeti

variable {O : Type*} [CommRing O] {π : O}

local notation "q" => Nat.card (ResidueField O)
local notation "W" => RamifiedWittVector π

namespace RamifiedWittVector

variable [IsLocalRing O] [Finite (ResidueField O)]
  [Fact (maximalIdeal O = span {π})] [Fact (π ∈ nonZeroDivisors O)]
  {A : Type*} [CommRing A] [Algebra O A] [TopologicalSpace A]
  [TopologicalSpace (RamifiedWittVector π A)] {ϖ : A}
  (hI : IsAdic (span {algebraMap O (RamifiedWittVector π A) π, teichmuller ϖ}))
  (hϖ : IsAdic (span {ϖ})) (hπA : algebraMap O A π = 0)
  (hA : Function.Surjective fun x : A ↦ x ^ Nat.card (ResidueField O))

/-- The zeroth ghost component as a continuous algebra map. -/
private def reduction : W A →A[O] A :=
  ⟨ghostComponent 0, (continuous_coeff hI hϖ hπA hA 0).congr fun x ↦ (ghostComponent_zero x).symm⟩

private theorem reduction_apply (x : W A) : reduction hI hϖ hπA hA x = x.coeff 0 :=
  ghostComponent_zero x

private theorem reduction_surjective : Function.Surjective (reduction hI hϖ hπA hA) :=
  fun x ↦ ⟨teichmuller x, by rw [reduction_apply, coeff_zero_teichmuller]⟩

private theorem isOpenMap_reduction : IsOpenMap (reduction hI hϖ hπA hA) :=
  isOpenMap_ghostComponent_zero hI hϖ

private theorem exists_ker_reduction_pow_subset (U : Set (W A)) (hU : U ∈ 𝓝 0) :
    ∃ n : ℕ, ((RingHom.ker (reduction hI hϖ hπA hA : W A →+* A) ^ n : Ideal (W A)) :
      Set (W A)) ⊆ U :=
  exists_ker_ghostComponent_zero_pow_subset hI hπA hA hU

private theorem isTopologicallyNilpotent_reduction_algebraMap :
    IsTopologicallyNilpotent
      (reduction hI hϖ hπA hA (algebraMap O (W A) (algebraMap O O π))) := by
  rw [Algebra.algebraMap_self_apply, AlgHomClass.commutes, hπA]
  exact .zero

end RamifiedWittVector

namespace IsLubinTateSeries

open RamifiedWittVector

variable [IsDomain O] [IsDiscreteValuationRing O] [Finite (ResidueField O)]
  [Fact (maximalIdeal O = span {π})] [Fact (π ∈ nonZeroDivisors O)] {g : PowerSeries O}
  (hg : IsLubinTateSeries π (Nat.card (ResidueField O)) g) (hπ : Irreducible π)
  {A : Type*} [CommRing A] [Algebra O A] [UniformSpace A] [IsUniformAddGroup A]
  [CompleteSpace A] [T2Space A] [IsTopologicalRing A] [IsLinearTopology A A]
  [UniformSpace (RamifiedWittVector π A)] [IsUniformAddGroup (RamifiedWittVector π A)]
  [CompleteSpace (RamifiedWittVector π A)] [T2Space (RamifiedWittVector π A)]
  [IsTopologicalRing (RamifiedWittVector π A)]
  [IsLinearTopology (RamifiedWittVector π A) (RamifiedWittVector π A)] {ϖ : A}
  (hI : IsAdic (span {algebraMap O (RamifiedWittVector π A) π, teichmuller ϖ}))
  (hϖ : IsAdic (span {ϖ}))
  (hπA : algebraMap O A π = 0)
  (hA : Function.Bijective fun x : A ↦ x ^ Nat.card (ResidueField O))

/-- The **Lubin–Tate Teichmüller lift** `x ↦ [x]_LT`: the `O`-linear section of the reduction of
points of a Lubin–Tate formal module along `W_O(A) → A`, where `π = 0` in `A`, the `q`-power map of
`A` is bijective, and `W_O(A)` and `A` are complete and Hausdorff for the `(π, [ϖ])`-adic and the
`ϖ`-adic topology. -/
def teichmullerLift :
    letI := (hg.formalModule hπ).isComm
    letI := (hg.formalModule hπ).topNilpotentPointModule A
    letI := (hg.formalModule hπ).topNilpotentPointModule (W A)
    (hg.formalGroup hπ).TopNilpotentPoint A →ₗ[O] (hg.formalGroup hπ).TopNilpotentPoint (W A) :=
  (hg.formalModule hπ).topNilpotentPointLift (a := π)
    (reduction hI hϖ hπA hA.surjective)
    (isTopologicallyNilpotent_reduction_algebraMap hI hϖ hπA hA.surjective)
    (exists_ker_reduction_pow_subset hI hϖ hπA hA.surjective)
    (isOpenMap_reduction hI hϖ hπA hA.surjective)
    (reduction_surjective hI hϖ hπA hA.surjective)
    ((hg.formalModule hπ).bijective_toTopNilpotentPointHom_act_of_map_eq_X_pow Nat.card_pos.ne'
      (hg.map_formalModule_act_uniformizer hπ hπA) hA)

/-- The zeroth Witt coordinate of `[x]_LT` is `x`. -/
@[simp]
theorem coeff_zero_val_teichmullerLift (x : (hg.formalGroup hπ).TopNilpotentPoint A) :
    (hg.teichmullerLift hπ hI hϖ hπA hA x).val.coeff 0 = x.val := by
  rw [← reduction_apply hI hϖ hπA hA.surjective, ← TopNilpotentPoint.val_map, teichmullerLift,
    FormalModule.map_topNilpotentPointLift]

/-- The Lubin–Tate Teichmüller lift is injective. -/
theorem teichmullerLift_injective : Function.Injective (hg.teichmullerLift hπ hI hϖ hπA hA) :=
  fun _ _ h ↦ TopNilpotentPoint.ext <| by simpa using congrArg (fun z ↦ z.val.coeff 0) h

/-- If the zeroth coordinate `yₙ` of `tₙ` satisfies `yₙ ^ qⁿ = x` for every `n`, for instance if
`tₙ = [yₙ]`, then `[πⁿ]_LT(tₙ)` tends to `[x]_LT` in the `(π, [ϖ])`-adic topology. -/
theorem tendsto_pow_smul_teichmullerLift {x : (hg.formalGroup hπ).TopNilpotentPoint A}
    {t : ℕ → (hg.formalGroup hπ).TopNilpotentPoint (W A)}
    (ht : ∀ n, (t n).val.coeff 0 ^ q ^ n = x.val) :
    letI := (hg.formalModule hπ).isComm
    letI := (hg.formalModule hπ).topNilpotentPointModule (W A)
    Tendsto (fun n ↦ π ^ n • t n) atTop (𝓝 (hg.teichmullerLift hπ hI hϖ hπA hA x)) := by
  let _ := (hg.formalModule hπ).isComm
  let _ := (hg.formalModule hπ).topNilpotentPointModule A
  let _ := (hg.formalModule hπ).topNilpotentPointModule (W A)
  refine (hg.formalModule hπ).tendsto_pow_smul_topNilpotentPointLift
    (reduction hI hϖ hπA hA.surjective) _ _ _ _ _ fun n ↦ TopNilpotentPoint.ext ?_
  rw [← (hg.formalModule hπ).mapTopNilpotentPoint_apply, map_smul,
    FormalModule.val_smul_of_map_act_eq_X_pow _ (hg.map_formalModule_act_uniformizer_pow hπ hπA n),
    FormalModule.mapTopNilpotentPoint_apply, TopNilpotentPoint.val_map, reduction_apply, ht]

/-- All Witt coordinates of `[x]_LT` are topologically nilpotent. -/
theorem isTopologicallyNilpotent_coeff_teichmullerLift
    (x : (hg.formalGroup hπ).TopNilpotentPoint A) (n : ℕ) :
    IsTopologicallyNilpotent ((hg.teichmullerLift hπ hI hϖ hπA hA x).val.coeff n) := by
  let _ := (hg.formalModule hπ).isComm
  let _ := (hg.formalModule hπ).topNilpotentPointModule (W A)
  have hroot (k : ℕ) : ∃ y : A, y ^ q ^ k = x.val := by
    simpa only [pow_iterate] using hA.surjective.iterate k x.val
  choose y hy using hroot
  have hyn (k : ℕ) : IsTopologicallyNilpotent (y k) :=
    (isTopologicallyNilpotent_pow_iff (pow_ne_zero k Nat.card_pos.ne')).1 (hy k ▸ x.hasEval)
  let t (k : ℕ) : (hg.formalGroup hπ).TopNilpotentPoint (W A) := ⟨teichmuller (y k),
    (isTopologicallyNilpotent_iff_coeff_zero hI hϖ hπA hA.surjective).2 (by simpa using hyn k)⟩
  let J : Ideal A := topologicalNilradical A
  -- The Witt vectors with coordinates in `J` form an ideal `N`, which contains each `[yₖ]`.
  let N : Ideal (W A) := RingHom.ker
    ((RamifiedWittVector.map (Ideal.Quotient.mkₐ O J) : W A →ₐ[O] W (A ⧸ J)) : W A →+* W (A ⧸ J))
  have hN (z : W A) : z ∈ N ↔ ∀ m, z.coeff m ∈ J := by
    simp [N, RingHom.mem_ker, RamifiedWittVector.ext_iff, funext_iff,
      Ideal.Quotient.eq_zero_iff_mem]
  have htN (k : ℕ) : (π ^ k • t k).val ∈ N :=
    ((hg.formalModule hπ).mem_idealPointSubmodule N _).1 <|
      Submodule.smul_mem _ _ <| ((hg.formalModule hπ).mem_idealPointSubmodule N _).2 <| by
        rw [RingHom.mem_ker, RingHom.coe_coe, RamifiedWittVector.map_teichmuller,
          Ideal.Quotient.mkₐ_eq_mk,
          Ideal.Quotient.eq_zero_iff_mem.2 (show y k ∈ J from hyn k), teichmuller_zero]
  have hJ : IsClosed (J : Set A) := by
    refine J.toAddSubgroup.isClosed_of_isOpen <| J.toAddSubgroup.isOpen_of_mem_nhds (g := 0) <|
      mem_of_superset (hϖ.hasBasis_nhds_zero.mem_of_mem (i := 1) trivial) ?_
    rw [pow_one]
    exact fun z hz ↦ Ideal.isTopologicallyNilpotent_of_mem (K := span {ϖ}) (fun U hU ↦ by
      simpa using hϖ.hasBasis_nhds_zero.mem_iff.1 hU) hz
  have hlim := ((continuous_coeff hI hϖ hπA hA.surjective n).comp
    TopNilpotentPoint.continuous_val).tendsto _ |>.comp
      (hg.tendsto_pow_smul_teichmullerLift hπ hI hϖ hπA hA (x := x) (t := t)
        (by simpa [t] using hy))
  exact hJ.mem_of_tendsto hlim (.of_forall fun k ↦ (hN _).1 (htN k) n)

/-- If the Lubin–Tate series is a polynomial `Q`, then `[x]_LT` is the `Q`-Teichmüller
representative `[x]_Q`. In particular `x ↦ [x]_Q` is additive for the Lubin–Tate formal group law
of `Q`. -/
theorem val_teichmullerLift_eq_twistedTeichmuller {Q : Polynomial O}
    [Fact (Q.map (Ideal.Quotient.mk (span {π})) = Polynomial.X ^ q)]
    (hQ : IsLubinTateSeries π q (Q : PowerSeries O))
    (x : (hQ.formalGroup hπ).TopNilpotentPoint A) :
    (hQ.teichmullerLift hπ hI hϖ hπA hA x).val = twistedTeichmuller Q x.val := by
  let _ : UniformSpace O := ⊥
  let _ := (hQ.formalModule hπ).isComm
  let _ := (hQ.formalModule hπ).topNilpotentPointModule A
  let _ := (hQ.formalModule hπ).topNilpotentPointModule (W A)
  have hX := hQ.map_formalModule_act_uniformizer hπ hπA
  obtain ⟨y, rfl⟩ := ((hQ.formalModule hπ).bijective_universalCoverProj_zero
    ((hQ.formalModule hπ).bijective_toTopNilpotentPointHom_act_of_map_eq_X_pow
      Nat.card_pos.ne' hX hA)).surjective x
  let c (n : ℕ) : (hQ.formalGroup hπ).TopNilpotentPoint (W A) :=
    ⟨twistedTeichmuller Q ((y : ℕ → (hQ.formalGroup hπ).TopNilpotentPoint A) n).val,
      (isTopologicallyNilpotent_iff_coeff_zero hI hϖ hπA hA.surjective).2 (by
        simpa using ((y : ℕ → (hQ.formalGroup hπ).TopNilpotentPoint A) n).hasEval)⟩
  -- The representatives of a compatible system of `q`-power roots form a compatible system.
  have hc : c ∈ (hQ.formalModule hπ).universalCover π (W A) :=
    (hQ.formalModule hπ).mem_universalCover.2 fun n ↦ TopNilpotentPoint.ext <| by
      have h := iterate_aeval_twistedTeichmuller Q (π := π) hπA 1
        ((y : ℕ → (hQ.formalGroup hπ).TopNilpotentPoint A) (n + 1)).val
      rw [Function.iterate_one, pow_one, ← FormalModule.val_smul_of_map_act_eq_X_pow _ hX,
        FormalModule.smul_universalCover_coe_succ] at h
      rw [FormalModule.smul_topNilpotentPoint, FormalGroupHom.val_toTopNilpotentPointHom,
        hQ.formalModule_act_uniformizer, PowerSeries.eval₂_coe, ← Polynomial.aeval_def]
      exact h
  have h := (hQ.formalModule hπ).topNilpotentPointLift_map_coe_zero
    (reduction hI hϖ hπA hA.surjective)
    (isTopologicallyNilpotent_reduction_algebraMap hI hϖ hπA hA.surjective)
    (exists_ker_reduction_pow_subset hI hϖ hπA hA.surjective)
    (isOpenMap_reduction hI hϖ hπA hA.surjective)
    (reduction_surjective hI hϖ hπA hA.surjective)
    ((hQ.formalModule hπ).bijective_toTopNilpotentPointHom_act_of_map_eq_X_pow Nat.card_pos.ne'
      hX hA) ⟨c, hc⟩
  have hred : TopNilpotentPoint.map _ (reduction hI hϖ hπA hA.surjective) (c 0) =
      (y : ℕ → (hQ.formalGroup hπ).TopNilpotentPoint A) 0 :=
    TopNilpotentPoint.ext <| by simp [c, reduction_apply]
  rw [hred] at h
  rw [FormalModule.universalCoverProj_apply]
  exact congrArg TopNilpotentPoint.val h

end IsLubinTateSeries

end TauCeti
