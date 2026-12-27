/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.CompletedGroupAlgebra
public import TauCeti.RepresentationTheory.Smooth.LocallyConstant
public import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.Antipode
public import TauCeti.Algebra.Module.Injective.Envelope.Basic
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import TauCeti.Algebra.Module.Injective.Cogenerator.LocalRing
import TauCeti.RingTheory.MatlisDuality.Endomorphism
import TauCeti.Topology.Algebra.Group.LocallyConstant
import TauCeti.Topology.LocallyConstant.Algebra

/-!
# The completed group algebra as the dual of the locally constant functions

Let `Γ` be a compact topological group, `R` a commutative ring and `M` an `R`-module. An element
`x` of the completed group algebra `R[[Γ]]` integrates a locally constant function `f : Γ → M`:
such an `f` factors through some finite quotient `Γ ⧸ N`, and the integral is
`∑ q, x_N(q) • f(q)`, where `x_N ∈ R[Γ ⧸ N]` is the projection of `x`. This gives a pairing
`R[[Γ]] × C^∞(Γ, M) → M` in which a group element `γ` is evaluation at `γ`.

Let `R` be a complete Noetherian local ring and `M = E` an injective envelope of its residue field,
for instance `R = 𝒪` the integers of a finite extension `L` of `ℚ_p` and `E = L/𝒪`. Then the
pairing identifies `R[[Γ]]` with the Matlis dual `Hom_R(C^∞(Γ, E), E)`. This is the duality from
which finiteness properties of smooth representations are read off as finiteness properties of
modules over Iwasawa algebras.

## Main definitions

* `TauCeti.completedGroupAlgebra.integral R Γ M`: the pairing, as a linear map
  `R[[Γ]] → Hom_R(C^∞(Γ, M), M)`.

## Main results

* `TauCeti.completedGroupAlgebra.integral_of`: a group element integrates by evaluation.
* `TauCeti.completedGroupAlgebra.integral_eq_linearCombination`: the integral of a function that
  factors through `Γ ⧸ N` is computed by the projection to `R[Γ ⧸ N]`.
* `TauCeti.completedGroupAlgebra.integral_bijective`: over a complete Noetherian local ring, with
  values in an injective envelope of the residue field, the pairing identifies `R[[Γ]]` with the
  dual of the locally constant functions.

## References

* P. Schneider, *p-adic Lie groups*, Grundlehren 344, Springer (2011), §§19–20.
-/

public section

open Representation

namespace TauCeti.completedGroupAlgebra

universe u v

variable (R : Type u) [CommRing R] (Γ : Type*) [Group Γ] [TopologicalSpace Γ]
  [IsTopologicalGroup Γ] [CompactSpace Γ] (M : Type v) [AddCommGroup M] [Module R M]

/-- **Integration of locally constant functions against the completed group algebra.** The element
`x` of `R[[Γ]]` sends a locally constant `f : Γ → M` to the value at `1` of the translate of `f` by
the antipode of `x`. A group element `γ` integrates by evaluation at `γ` (`integral_of`), and in
general the integral is a finite sum over a finite quotient of `Γ`
(`integral_eq_linearCombination`). -/
noncomputable def integral :
    completedGroupAlgebra R Γ →ₗ[R] LocallyConstant Γ M →ₗ[R] M :=
  LinearMap.mk₂ R
    (fun x f ↦ (locallyConstantRep R Γ Γ M).completedSMul (antipode R Γ x).unop f 1)
    (fun x y f ↦ by simp [add_completedSMul])
    (fun r x f ↦ by simp [smul_completedSMul])
    (fun x f g ↦ by simp [completedSMul_add])
    (fun r x f ↦ by simp [completedSMul_smul])

variable {R Γ M}

/-- The integral of `f` against `x` is the value at `1` of the translate of `f` by the antipode of
`x`. -/
theorem integral_apply (x : completedGroupAlgebra R Γ) (f : LocallyConstant Γ M) :
    integral R Γ M x f =
      (locallyConstantRep R Γ Γ M).completedSMul (antipode R Γ x).unop f 1 :=
  (rfl)

/-- A group element integrates a locally constant function by evaluation. -/
@[simp]
theorem integral_of (γ : Γ) (f : LocallyConstant Γ M) :
    integral R Γ M (of R Γ γ) f = f γ := by
  simp [integral_apply]

/-- **Integration at a finite level.** If `f` factors through `h : Γ ⧸ N → M`, then its integral
against `x` is the sum of the values of `h` weighted by the coefficients of the projection of `x` to
`R[Γ ⧸ N]`. -/
theorem integral_eq_linearCombination (x : completedGroupAlgebra R Γ) {f : LocallyConstant Γ M}
    {N : OpenNormalSubgroup Γ} {h : Γ ⧸ N.toSubgroup → M} (hf : ∀ γ : Γ, f γ = h γ) :
    integral R Γ M x f = Finsupp.linearCombination R h (proj R Γ N x).coeff := by
  -- Both sides depend only on the projection of `x` to `R[Γ ⧸ N]`, so `x` may be taken in the
  -- span of the group elements.
  have hN : f ∈ invariants ((locallyConstantRep R Γ Γ M).comp N.toSubgroup.subtype) := fun n ↦ by
    ext γ
    simp [hf, (QuotientGroup.eq_one_iff _).2 n.property]
  obtain ⟨y, hy, hyx⟩ := exists_mem_span_range_of_proj_eq R Γ x N
  have hxy : integral R Γ M x f = integral R Γ M y f := by
    rw [← sub_eq_zero, ← LinearMap.sub_apply, ← map_sub, integral_apply,
      completedSMul_eq_zero_of_proj_eq_zero _ _ hN, zero_apply]
    rw [proj_unop_antipode, map_sub, hyx, sub_self, map_zero]
  rw [hxy, ← hyx]
  clear hxy hyx
  induction hy using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨γ, rfl⟩ := hz
    simp [hf, proj_of]
  | zero => simp
  | add a b _ _ ha hb => simp [ha, hb]
  | smul r a _ ha => simp [ha]

section Bijective

variable [IsLocalRing R] [IsNoetherianRing R] [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
  [Small.{v} R] {ι : IsLocalRing.ResidueField R →ₗ[R] M}

omit [IsNoetherianRing R] [IsAdicComplete (IsLocalRing.maximalIdeal R) R] in
/-- Coefficient vectors are separated by their pairings with functions into an injective envelope
of the residue field. -/
private theorem eq_of_forall_linearCombination_eq (hι : IsInjectiveEnvelope ι) {X : Type*}
    {y z : X →₀ R}
    (h : ∀ g : X → M, Finsupp.linearCombination R g y = Finsupp.linearCombination R g z) :
    y = z := by
  classical
  refine Finsupp.ext fun q ↦ ?_
  -- `R` acts faithfully on `M`, since `M` detects the nonzero elements of `R`.
  have := hι.moduleInjective
  by_contra hq
  obtain ⟨φ, hφ⟩ := exists_apply_ne_zero_of_injective hι.injective (sub_ne_zero.2 hq)
  have hsingle (w : X →₀ R) :
      Finsupp.linearCombination R (Pi.single q (φ 1)) w = φ (w q) := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum_eq_single q]
    · rw [Pi.single_eq_same, ← map_smul, smul_eq_mul, mul_one]
    · intro b _ hb
      rw [Pi.single_eq_of_ne hb, smul_zero]
    · intro _
      rw [zero_smul]
  exact hφ (by rw [map_sub, ← hsingle, ← hsingle, h, sub_self])

/-- **The dual of the locally constant functions is the completed group algebra.** Let `R` be a
complete Noetherian local ring and `E` an injective envelope of its residue field. Integration
identifies `R[[Γ]]` with the `R`-linear maps from the locally constant functions `Γ → E` to `E`. -/
theorem integral_bijective (hι : IsInjectiveEnvelope ι) :
    Function.Bijective (integral R Γ M) := by
  classical
  have hπ (N : OpenNormalSubgroup Γ) :
      IsLocallyConstant (QuotientGroup.mk (s := N.toSubgroup) : Γ → Γ ⧸ N.toSubgroup) :=
    isLocallyConstant_iff_exists_comp_quotientMk_eq.2 ⟨N, id, rfl⟩
  -- The functions on `Γ ⧸ N`, as locally constant functions on `Γ`.
  let L (N : OpenNormalSubgroup Γ) := (hπ N).funLeft R M
  have hL (N : OpenNormalSubgroup Γ) (h : Γ ⧸ N.toSubgroup → M) (γ : Γ) : L N h γ = h γ := by
    simp [L]
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ ext fun N ↦ ?_, fun G ↦ ?_⟩
  · refine MonoidAlgebra.coeff_injective (eq_of_forall_linearCombination_eq hι fun h ↦ ?_)
    rw [← integral_eq_linearCombination x (hL N h), hx]
    simp
  -- On the functions supported on one class of `Γ ⧸ N`, the functional `G` is a scalar.
  choose c hc using fun (N : OpenNormalSubgroup Γ) (q : Γ ⧸ N.toSubgroup) ↦
    hι.exists_eq_smul_id (G ∘ₗ L N ∘ₗ LinearMap.single R (fun _ ↦ M) q)
  have hfin (N : OpenNormalSubgroup Γ) : Finite (Γ ⧸ N.toSubgroup) :=
    N.toSubgroup.quotient_finite_of_isOpen N.isOpen
  let y (N : OpenNormalSubgroup Γ) : Γ ⧸ N.toSubgroup →₀ R := Finsupp.equivFunOnFinite.symm (c N)
  have hG (N : OpenNormalSubgroup Γ) (h : Γ ⧸ N.toSubgroup → M) :
      Finsupp.linearCombination R h (y N) = G (L N h) := by
    have := Fintype.ofFinite (Γ ⧸ N.toSubgroup)
    conv_rhs => rw [← Finset.univ_sum_single h, map_sum, map_sum]
    rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)]
    exact Finset.sum_congr rfl fun q _ ↦ (LinearMap.congr_fun (hc N q) (h q)).symm
  -- The coefficient vectors are compatible, so they define an element of `R[[Γ]]`.
  refine ⟨mk R Γ (fun N ↦ .ofCoeff (y N)) fun N N' hNN' ↦ ?_, LinearMap.ext fun f ↦ ?_⟩
  · refine MonoidAlgebra.coeff_injective (eq_of_forall_linearCombination_eq hι fun h ↦ ?_)
    rw [MonoidAlgebra.coeff_mapDomain, Finsupp.linearCombination_mapDomain,
      MonoidAlgebra.coeff_ofCoeff, MonoidAlgebra.coeff_ofCoeff, hG, hG]
    exact congrArg G (LocallyConstant.ext fun γ ↦ by rw [hL, hL, Function.comp_apply,
      QuotientGroup.mapOfLE_mk])
  · obtain ⟨N, h, hNh⟩ := f.isLocallyConstant.exists_comp_quotientMk_eq
    have hf (γ : Γ) : f γ = h γ := (congrFun hNh γ).symm
    rw [integral_eq_linearCombination _ hf, proj_mk, MonoidAlgebra.coeff_ofCoeff, hG]
    exact congrArg G (LocallyConstant.ext fun γ ↦ by rw [hL, hf])

end Bijective

end TauCeti.completedGroupAlgebra
