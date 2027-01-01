/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.FormalGroup.LubinTate.UniversalCover
public import TauCeti.RingTheory.FormalGroup.Module.UniversalCover.Lift
public import TauCeti.RingTheory.WittVector.Ramified.Complete
public import TauCeti.RingTheory.WittVector.Ramified.Twisted.Teichmuller
import TauCeti.Topology.Algebra.TopologicallyNilpotent.Basic

/-!
# The Lubin–Tate Teichmüller lift

Let `O` be a discrete valuation ring with uniformizer `π` and residue field with `q` elements, and
let `A` be an `O`-algebra with `π = 0`. Give `A` the `ϖ`-adic and `W_O(A)` the `(π, [ϖ])`-adic
topology, and suppose that both are complete and Hausdorff, and that every topologically nilpotent
element of `A` has exactly one topologically nilpotent `q`-th root, for example that `A` is perfect.
For a Lubin–Tate formal `O`-module, the points over `W_O(A)` reduce to the points over `A` by the
zeroth Witt coordinate, and this reduction has exactly one `O`-linear section `x ↦ [x]_LT`.
It is the limit of `[πⁿ]_LT([x ^ (q⁻ⁿ)])`.

## Main definitions

* `TauCeti.IsLubinTateSeries.teichmullerLift`: the map `x ↦ [x]_LT`, under the hypotheses above.

## Main results

* `TauCeti.IsLubinTateSeries.coeff_zero_val_teichmullerLift`: the lift reduces to its input.
* `TauCeti.IsLubinTateSeries.eq_teichmullerLift`: it is the only linear section.
* `TauCeti.IsLubinTateSeries.teichmullerLift_injective`: it is injective.
* `TauCeti.IsLubinTateSeries.tendsto_pow_smul_teichmullerLift`: it is the limit of
  `[πⁿ]_LT([yₙ])` when `yₙ ^ qⁿ = x`.
* `TauCeti.IsLubinTateSeries.isTopologicallyNilpotent_coeff_val_teichmullerLift`: all Witt
  coordinates of `[x]_LT` are topologically nilpotent.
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

namespace IsLubinTateSeries

open RamifiedWittVector

variable [IsDomain O] [IsDiscreteValuationRing O] [Finite (ResidueField O)]
  [Fact (maximalIdeal O = span {π})] [Fact (π ∈ nonZeroDivisors O)] {g : PowerSeries O}
  (hg : IsLubinTateSeries π (Nat.card (ResidueField O)) g)
  {A : Type*} [CommRing A] [Algebra O A] [UniformSpace A] [IsUniformAddGroup A]
  [CompleteSpace A] [T2Space A] [IsTopologicalRing A] [IsLinearTopology A A]
  [UniformSpace (RamifiedWittVector π A)] [IsUniformAddGroup (RamifiedWittVector π A)]
  [CompleteSpace (RamifiedWittVector π A)] [T2Space (RamifiedWittVector π A)]
  [IsTopologicalRing (RamifiedWittVector π A)]
  [IsLinearTopology (RamifiedWittVector π A) (RamifiedWittVector π A)] {ϖ : A}
  (hI : IsAdic (span {algebraMap O (RamifiedWittVector π A) π, teichmuller ϖ}))
  (hϖ : IsAdic (span {ϖ}))
  (hπA : algebraMap O A π = 0)
  (hinj : Set.InjOn (fun x : A ↦ x ^ Nat.card (ResidueField O)) {x | IsTopologicallyNilpotent x})
  (hroot : ∀ x : A, IsTopologicallyNilpotent x → ∃ y, y ^ Nat.card (ResidueField O) = x)

local notation "hπ" => Iff.mpr (IsDiscreteValuationRing.irreducible_iff_uniformizer π) Fact.out

/-- The **Lubin–Tate Teichmüller lift** `x ↦ [x]_LT`: the `O`-linear section of the reduction of
points of a Lubin–Tate formal module along `W_O(A) → A`, where `π = 0` in `A`, every topologically
nilpotent element of `A` has exactly one topologically nilpotent `q`-th root, and `W_O(A)` and `A`
are complete and Hausdorff for the `(π, [ϖ])`-adic and the `ϖ`-adic topology. -/
def teichmullerLift
    (hI : IsAdic (span {algebraMap O (W A) π, teichmuller ϖ})) (hϖ : IsAdic (span {ϖ}))
    (hπA : algebraMap O A π = 0)
    (hinj : Set.InjOn (fun x : A ↦ x ^ Nat.card (ResidueField O)) {x | IsTopologicallyNilpotent x})
    (hroot : ∀ x : A, IsTopologicallyNilpotent x → ∃ y, y ^ Nat.card (ResidueField O) = x) :
    letI := (hg.formalModule hπ).isComm
    letI := (hg.formalModule hπ).topNilpotentPointModule A
    letI := (hg.formalModule hπ).topNilpotentPointModule (W A)
    (hg.formalGroup hπ).TopNilpotentPoint A →ₗ[O] (hg.formalGroup hπ).TopNilpotentPoint (W A) :=
  have hf : IsOpenQuotientMap (ghostComponentZeroContinuousAlgHom hI hϖ hπA) := by
    rw [← RingHom.coe_coe (ghostComponentZeroContinuousAlgHom hI hϖ hπA),
      coe_ghostComponentZeroContinuousAlgHom, RingHom.coe_coe]
    exact isOpenQuotientMap_ghostComponent_zero hI hϖ hπA
  (hg.formalModule hπ).topNilpotentPointLift (a := π)
    (ghostComponentZeroContinuousAlgHom hI hϖ hπA)
    (by
      rw [Algebra.algebraMap_self_apply, AlgHomClass.commutes, hπA]
      exact .zero)
    (fun _ hU ↦ by
      rw [coe_ghostComponentZeroContinuousAlgHom]
      exact exists_ker_ghostComponent_zero_pow_subset hI hU)
    hf.isOpenMap hf.surjective
    (hg.bijective_act_uniformizer hπ hπA hinj hroot)

/-- The Lubin–Tate lift is the unique linear section of the zeroth coordinate. -/
theorem eq_teichmullerLift
    (s : letI := (hg.formalModule hπ).isComm
      letI := (hg.formalModule hπ).topNilpotentPointModule A
      letI := (hg.formalModule hπ).topNilpotentPointModule (W A)
      (hg.formalGroup hπ).TopNilpotentPoint A →ₗ[O] (hg.formalGroup hπ).TopNilpotentPoint (W A))
    (hs : ∀ x, (s x).val.coeff 0 = x.val) :
    s = hg.teichmullerLift hI hϖ hπA hinj hroot := by
  rw [teichmullerLift]
  refine (hg.formalModule hπ).eq_topNilpotentPointLift _ _ _ _ _ _ s fun x ↦
    TopNilpotentPoint.ext ?_
  rw [TopNilpotentPoint.val_map, ghostComponentZeroContinuousAlgHom_apply, hs]

/-- The zeroth Witt coordinate of `[x]_LT` is `x`. -/
@[simp]
theorem coeff_zero_val_teichmullerLift (x : (hg.formalGroup hπ).TopNilpotentPoint A) :
    (hg.teichmullerLift hI hϖ hπA hinj hroot x).val.coeff 0 = x.val := by
  rw [← ghostComponentZeroContinuousAlgHom_apply hI hϖ hπA,
    ← TopNilpotentPoint.val_map]
  rw [teichmullerLift]
  exact congrArg TopNilpotentPoint.val
    ((hg.formalModule hπ).map_topNilpotentPointLift _ _ _ _ _ _ x)

/-- The Lubin–Tate Teichmüller lift is injective. -/
theorem teichmullerLift_injective :
    Function.Injective (hg.teichmullerLift hI hϖ hπA hinj hroot) := by
  rw [teichmullerLift]
  exact (hg.formalModule hπ).topNilpotentPointLift_injective _ _ _ _ _ _

/-- If the zeroth coordinate `yₙ` of `tₙ` satisfies `yₙ ^ qⁿ = x` for every `n`, for instance if
`tₙ = [yₙ]`, then `[πⁿ]_LT(tₙ)` tends to `[x]_LT` in the `(π, [ϖ])`-adic topology. -/
theorem tendsto_pow_smul_teichmullerLift {x : (hg.formalGroup hπ).TopNilpotentPoint A}
    {t : ℕ → (hg.formalGroup hπ).TopNilpotentPoint (W A)}
    (ht : ∀ n, (t n).val.coeff 0 ^ q ^ n = x.val) :
    letI := (hg.formalModule hπ).isComm
    letI := (hg.formalModule hπ).topNilpotentPointModule (W A)
    Tendsto (fun n ↦ π ^ n • t n) atTop (𝓝 (hg.teichmullerLift hI hϖ hπA hinj hroot x)) := by
  let _ := (hg.formalModule hπ).isComm
  let _ := (hg.formalModule hπ).topNilpotentPointModule A
  let _ := (hg.formalModule hπ).topNilpotentPointModule (W A)
  rw [teichmullerLift]
  refine (hg.formalModule hπ).tendsto_pow_smul_topNilpotentPointLift
    (ghostComponentZeroContinuousAlgHom hI hϖ hπA) _ _ _ _ _ fun n ↦
      TopNilpotentPoint.ext ?_
  rw [← (hg.formalModule hπ).mapTopNilpotentPoint_apply, map_smul,
    FormalModule.val_smul_of_map_act_eq_X_pow _ (hg.map_formalModule_act_uniformizer_pow hπ hπA n),
    FormalModule.mapTopNilpotentPoint_apply]
  rw [TopNilpotentPoint.val_map,
    ghostComponentZeroContinuousAlgHom_apply, ht]

/-- All Witt coordinates of `[x]_LT` are topologically nilpotent. -/
theorem isTopologicallyNilpotent_coeff_val_teichmullerLift
    (x : (hg.formalGroup hπ).TopNilpotentPoint A) (n : ℕ) :
    IsTopologicallyNilpotent ((hg.teichmullerLift hI hϖ hπA hinj hroot x).val.coeff n) := by
  let _ := (hg.formalModule hπ).isComm
  let _ := (hg.formalModule hπ).topNilpotentPointModule (W A)
  have hroots (k : ℕ) : ∃ y : A, IsTopologicallyNilpotent y ∧ y ^ q ^ k = x.val := by
    induction k with
    | zero => exact ⟨x.val, x.hasEval, by simp⟩
    | succ k ih =>
      obtain ⟨y, hy, hyx⟩ := ih
      obtain ⟨z, rfl⟩ := hroot y hy
      exact ⟨z, (isTopologicallyNilpotent_pow_iff Nat.card_pos.ne').1 hy, by
        rw [pow_succ', pow_mul, hyx]⟩
  choose y hyn hy using hroots
  let t (k : ℕ) : (hg.formalGroup hπ).TopNilpotentPoint (W A) := ⟨teichmuller (y k),
    (isTopologicallyNilpotent_iff_coeff_zero hI hϖ hπA).2 (by simpa using hyn k)⟩
  let J : Ideal A := topologicalNilradical A
  -- The Witt vectors with coordinates in `J` form an ideal `N`, which contains each `[yₖ]`.
  let N : Ideal (W A) := RingHom.ker
    ((RamifiedWittVector.map (Ideal.Quotient.mkₐ O J) : W A →ₐ[O] W (A ⧸ J)) : W A →+* W (A ⧸ J))
  have htN (k : ℕ) : (π ^ k • t k).val ∈ N :=
    ((hg.formalModule hπ).mem_idealPointSubmodule N _).1 <|
      Submodule.smul_mem _ _ <| ((hg.formalModule hπ).mem_idealPointSubmodule N _).2 <| by
        rw [RingHom.mem_ker, RingHom.coe_coe, RamifiedWittVector.map_teichmuller,
          Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.2
            (IsTopologicallyNilpotent.mem_topologicalNilradical_iff.2 (hyn k)), teichmuller_zero]
  have hlim := ((continuous_coeff hI hϖ hπA n).comp
    TopNilpotentPoint.continuous_val).tendsto _ |>.comp
      (hg.tendsto_pow_smul_teichmullerLift hI hϖ hπA hinj hroot (x := x) (t := t)
        (by simpa [t] using hy))
  apply IsTopologicallyNilpotent.mem_topologicalNilradical_iff.1
  apply TauCeti.isClosed_topologicalNilradical.mem_of_tendsto hlim
  refine .of_forall fun k ↦ Ideal.Quotient.eq_zero_iff_mem.mp ?_
  have hk := (mem_ker_map_iff _ (Ideal.Quotient.mkₐ O J)).mp (htN k) n
  rw [Ideal.Quotient.mkₐ_eq_mk] at hk
  exact hk

/-- If the Lubin–Tate series is a polynomial `Q`, then `[x]_LT` is the `Q`-Teichmüller
representative `[x]_Q`. In particular `x ↦ [x]_Q` is additive for the Lubin–Tate formal group law
of `Q`. -/
theorem val_teichmullerLift_eq_twistedTeichmuller {Q : Polynomial O}
    [Fact (Q.map (Ideal.Quotient.mk (span {π})) = Polynomial.X ^ q)]
    (hQ : IsLubinTateSeries π q (Q : PowerSeries O))
    (x : (hQ.formalGroup hπ).TopNilpotentPoint A) :
    (hQ.teichmullerLift hI hϖ hπA hinj hroot x).val = twistedTeichmuller Q x.val := by
  -- FormalGroupHom.val_toTopNilpotentPointHom evaluates the series with discrete coefficients.
  let _ : UniformSpace O := ⊥
  let _ := (hQ.formalModule hπ).isComm
  let _ := (hQ.formalModule hπ).topNilpotentPointModule A
  let _ := (hQ.formalModule hπ).topNilpotentPointModule (W A)
  have hX := hQ.map_formalModule_act_uniformizer hπ hπA
  obtain ⟨y, rfl⟩ := ((hQ.formalModule hπ).universalCoverProj_zero_bijective
    (hQ.bijective_act_uniformizer hπ hπA hinj hroot)).surjective x
  let c (n : ℕ) : (hQ.formalGroup hπ).TopNilpotentPoint (W A) :=
    ⟨twistedTeichmuller Q ((y : ℕ → (hQ.formalGroup hπ).TopNilpotentPoint A) n).val,
      (isTopologicallyNilpotent_iff_coeff_zero hI hϖ hπA).2 (by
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
  have h : hQ.teichmullerLift hI hϖ hπA hinj hroot
      (TopNilpotentPoint.map _ (ghostComponentZeroContinuousAlgHom hI hϖ hπA) (c 0)) = c 0 := by
    rw [teichmullerLift]
    exact (hQ.formalModule hπ).topNilpotentPointLift_map_coe_zero _ _ _ _ _ _ ⟨c, hc⟩
  have hred : TopNilpotentPoint.map _
      (ghostComponentZeroContinuousAlgHom hI hϖ hπA) (c 0) =
      (y : ℕ → (hQ.formalGroup hπ).TopNilpotentPoint A) 0 :=
    TopNilpotentPoint.ext <| by simp [c]
  rw [hred] at h
  rw [FormalModule.universalCoverProj_apply]
  exact congrArg TopNilpotentPoint.val h

end IsLubinTateSeries

end TauCeti
