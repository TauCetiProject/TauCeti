/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Injective.Envelope.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.Basic
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.Topology.LocallyConstant.Algebra
import TauCeti.LinearAlgebra.Finsupp.LinearCombination.Faithful
import TauCeti.RingTheory.MatlisDuality.Endomorphism
import TauCeti.Topology.Algebra.Group.LocallyConstant
import TauCeti.Topology.LocallyConstant.Algebra

/-!
# The completed group algebra as the dual of the locally constant functions

Let `Γ` be a compact group with continuous multiplication, `R` a commutative ring and `M` an
`R`-module. An element
`x` of the completed group algebra `R[[Γ]]` integrates a locally constant function `f : Γ → M`:
such an `f` factors through some finite quotient `Γ ⧸ N`, and the integral is
`∑ q, x_N(q) • f(q)`, where `x_N ∈ R[Γ ⧸ N]` is the projection of `x`. This gives a pairing
`R[[Γ]] × C^∞(Γ, M) → M` in which a group element `γ` is evaluation at `γ`. For the element of
`R[[Γ]]` attached to an abstract measure on `Γ`, it is integration against that measure
(`AbstractMeasure.integral_toCompletedGroupAlgebra`).

Let `R` be a complete Noetherian local ring and `M = E` an injective envelope of its residue field,
for instance `R = 𝒪` the integers of a finite extension `L` of `ℚ_p` and `E = L/𝒪`. Then the
pairing identifies `R[[Γ]]` with the Matlis dual `Hom_R(C^∞(Γ, E), E)`. This is the duality from
which finiteness properties of smooth representations are read off as finiteness properties of
modules over Iwasawa algebras.

## Main definitions

* `TauCeti.completedGroupAlgebra.integral R Γ M`: the pairing, as a linear map
  `R[[Γ]] → Hom_R(C^∞(Γ, M), M)`.

## Main results

* `TauCeti.completedGroupAlgebra.integral_eq_linearCombination`: the integral of a function that
  factors through `Γ ⧸ N` is computed by the projection to `R[Γ ⧸ N]`.
* `TauCeti.completedGroupAlgebra.integral_of`: a group element integrates by evaluation.
* `TauCeti.completedGroupAlgebra.integral_injective`: with values in a faithful `R`-module, an
  element of `R[[Γ]]` is determined by the integrals against it.
* `TauCeti.completedGroupAlgebra.integral_bijective`: over a complete Noetherian local ring, with
  values in an injective envelope of the residue field, the pairing identifies `R[[Γ]]` with the
  dual of the locally constant functions.

## References

* P. Schneider, *p-adic Lie groups*, Grundlehren 344, Springer (2011), §§19–21; the
  classical pairing of distributions with functions is in §21.
-/

public section

namespace TauCeti.completedGroupAlgebra

universe u v

variable (R : Type u) [CommRing R] (Γ : Type*) [Group Γ] [TopologicalSpace Γ]
  [ContinuousMul Γ] [CompactSpace Γ] (M : Type v) [AddCommGroup M] [Module R M]

variable {R Γ M} in
omit [ContinuousMul Γ] [CompactSpace Γ] in
/-- The finite sum computing an integral does not depend on the level through which the integrand
factors. -/
private theorem linearCombination_proj_eq (x : completedGroupAlgebra R Γ)
    {N N' : OpenNormalSubgroup Γ} {h : Γ ⧸ N.toSubgroup → M} {h' : Γ ⧸ N'.toSubgroup → M}
    (hh' : ∀ γ : Γ, h γ = h' γ) :
    Finsupp.linearCombination R h (proj R Γ N x).coeff =
      Finsupp.linearCombination R h' (proj R Γ N' x).coeff := by
  rw [← mapDomain_mapOfLE_proj (inf_le_left : N ⊓ N' ≤ N) x,
    ← mapDomain_mapOfLE_proj (inf_le_right : N ⊓ N' ≤ N') x, MonoidAlgebra.coeff_mapDomain,
    MonoidAlgebra.coeff_mapDomain, Finsupp.linearCombination_mapDomain,
    Finsupp.linearCombination_mapDomain]
  congr 2
  funext q
  obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective q
  rw [Function.comp_apply, Function.comp_apply, QuotientGroup.mapOfLE_mk, QuotientGroup.mapOfLE_mk,
    hh']

omit [AddCommGroup M] in
/-- A level through which a locally constant function factors, with the induced function. -/
private theorem exists_level (f : LocallyConstant Γ M) :
    ∃ (N : OpenNormalSubgroup Γ) (h : Γ ⧸ N.toSubgroup → M), ∀ γ : Γ, f γ = h γ := by
  obtain ⟨N, h, hh⟩ := f.isLocallyConstant.exists_comp_quotientMk_eq
  exact ⟨N, h, fun γ ↦ (congrFun hh γ).symm⟩

/-- The finite sum computing the integral of `f` against `x`, at a chosen level. -/
private noncomputable def integralAux (x : completedGroupAlgebra R Γ) (f : LocallyConstant Γ M) :
    M :=
  Finsupp.linearCombination R (exists_level Γ M f).choose_spec.choose
    (proj R Γ (exists_level Γ M f).choose x).coeff

variable {R Γ M} in
private theorem integralAux_eq (x : completedGroupAlgebra R Γ) {f : LocallyConstant Γ M}
    {N : OpenNormalSubgroup Γ} {h : Γ ⧸ N.toSubgroup → M} (hf : ∀ γ : Γ, f γ = h γ) :
    integralAux R Γ M x f = Finsupp.linearCombination R h (proj R Γ N x).coeff :=
  linearCombination_proj_eq x fun γ ↦
    ((exists_level Γ M f).choose_spec.choose_spec γ).symm.trans (hf γ)

/-- **Integration of locally constant functions against the completed group algebra.** If
`f : Γ → M` factors through `h : Γ ⧸ N → M`, then the element `x` of `R[[Γ]]` sends `f` to the sum
of the values of `h` weighted by the coefficients of the projection of `x` to `R[Γ ⧸ N]`
(`integral_eq_linearCombination`). A group element `γ` integrates by evaluation at `γ`
(`integral_of`). -/
noncomputable def integral :
    completedGroupAlgebra R Γ →ₗ[R] LocallyConstant Γ M →ₗ[R] M :=
  LinearMap.mk₂ R (integralAux R Γ M)
    (fun x y f ↦ by simp [integralAux])
    (fun r x f ↦ by simp [integralAux])
    (fun x f g ↦ by
      obtain ⟨N, h, hf⟩ := exists_level Γ M f
      obtain ⟨N', h', hg⟩ := exists_level Γ M g
      -- Both functions factor through `Γ ⧸ (N ⊓ N')`.
      let k := h ∘ QuotientGroup.mapOfLE (inf_le_left : N ⊓ N' ≤ N)
      let k' := h' ∘ QuotientGroup.mapOfLE (inf_le_right : N ⊓ N' ≤ N')
      have hk (γ : Γ) : f γ = k γ :=
        (hf γ).trans (congrArg h (QuotientGroup.mapOfLE_mk _ γ).symm)
      have hk' (γ : Γ) : g γ = k' γ :=
        (hg γ).trans (congrArg h' (QuotientGroup.mapOfLE_mk _ γ).symm)
      rw [integralAux_eq x hk, integralAux_eq x hk', integralAux_eq x (h := k + k') fun γ ↦ by
        rw [add_apply, hk, hk', Pi.add_apply]]
      simp [Finsupp.linearCombination_apply, Finsupp.sum_add])
    (fun r x f ↦ by
      obtain ⟨N, h, hf⟩ := exists_level Γ M f
      rw [integralAux_eq x hf, integralAux_eq x (h := r • h) fun γ ↦ by
        rw [smul_apply, hf, Pi.smul_apply]]
      simp [Finsupp.linearCombination_apply, Finsupp.smul_sum, smul_comm r])

variable {R Γ M}

/-- **Integration at a finite level.** If `f` factors through `h : Γ ⧸ N → M`, then its integral
against `x` is the sum of the values of `h` weighted by the coefficients of the projection of `x` to
`R[Γ ⧸ N]`. -/
theorem integral_eq_linearCombination (x : completedGroupAlgebra R Γ) {f : LocallyConstant Γ M}
    {N : OpenNormalSubgroup Γ} {h : Γ ⧸ N.toSubgroup → M} (hf : ∀ γ : Γ, f γ = h γ) :
    integral R Γ M x f = Finsupp.linearCombination R h (proj R Γ N x).coeff :=
  integralAux_eq x hf

/-- A group element integrates a locally constant function by evaluation. -/
@[simp]
theorem integral_of (γ : Γ) (f : LocallyConstant Γ M) :
    integral R Γ M (of R Γ γ) f = f γ := by
  obtain ⟨N, h, hf⟩ := exists_level Γ M f
  simp [integral_eq_linearCombination _ hf, proj_of, hf]

/-- The unit of `R[[Γ]]` integrates a locally constant function by evaluation at `1`. -/
@[simp]
theorem integral_one (f : LocallyConstant Γ M) : integral R Γ M 1 f = f 1 := by
  rw [← map_one (of R Γ), integral_of]

/-- **Integrals separate the elements of the completed group algebra.** If `R` acts faithfully on
`M`, then an element of `R[[Γ]]` is determined by the integrals of the locally constant functions
`Γ → M` against it. -/
theorem integral_injective [FaithfulSMul R M] : Function.Injective (integral R Γ M) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ext fun N ↦ MonoidAlgebra.coeff_injective
    (Finsupp.eq_of_forall_linearCombination_eq (M := M) fun h ↦ ?_)
  let f : LocallyConstant Γ M :=
    ⟨h ∘ (↑), isLocallyConstant_iff_exists_comp_quotientMk_eq.2 ⟨N, h, rfl⟩⟩
  rw [← integral_eq_linearCombination x (f := f) fun _ ↦ rfl, hx]
  simp

section Bijective

variable [IsLocalRing R] [IsNoetherianRing R] [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
  [Small.{v} R] {ι : IsLocalRing.ResidueField R →ₗ[R] M}

/-- **The dual of the locally constant functions is the completed group algebra.** Let `R` be a
complete Noetherian local ring and `E` an injective envelope of its residue field. Integration
identifies `R[[Γ]]` with the `R`-linear maps from the locally constant functions `Γ → E` to `E`. -/
theorem integral_bijective (hι : IsInjectiveEnvelope ι) :
    Function.Bijective (integral R Γ M) := by
  classical
  have := hι.moduleInjective
  -- `M` detects the elements of `R`, so `R` acts faithfully on it.
  have : FaithfulSMul R M := ⟨fun {r s} hrs ↦ injective_applyₗ_of_injective hι.injective <|
    LinearMap.ext fun φ ↦ by
      have hφ (t : R) : φ t = t • φ 1 := by simp [← map_smul]
      simpa [hφ r, hφ s] using hrs (φ 1)⟩
  have hπ (N : OpenNormalSubgroup Γ) :
      IsLocallyConstant (QuotientGroup.mk (s := N.toSubgroup) : Γ → Γ ⧸ N.toSubgroup) :=
    isLocallyConstant_iff_exists_comp_quotientMk_eq.2 ⟨N, id, rfl⟩
  -- The functions on `Γ ⧸ N`, as locally constant functions on `Γ`.
  let L (N : OpenNormalSubgroup Γ) := (hπ N).funLeft R M
  have hL (N : OpenNormalSubgroup Γ) (h : Γ ⧸ N.toSubgroup → M) (γ : Γ) : L N h γ = h γ := by
    rw [IsLocallyConstant.coe_funLeft, Function.comp_apply]
  refine ⟨integral_injective, fun G ↦ ?_⟩
  -- On the functions supported on one class of `Γ ⧸ N`, the functional `G` is a scalar.
  choose c hc using fun (N : OpenNormalSubgroup Γ) (q : Γ ⧸ N.toSubgroup) ↦
    hι.exists_eq_smul_id (G ∘ₗ L N ∘ₗ LinearMap.single R (fun _ ↦ M) q)
  have hfin (N : OpenNormalSubgroup Γ) : Finite (Γ ⧸ N.toSubgroup) :=
    N.toSubgroup.quotient_finite_of_isOpen N.isOpen
  let y (N : OpenNormalSubgroup Γ) : Γ ⧸ N.toSubgroup →₀ R := Finsupp.equivFunOnFinite.symm (c N)
  have hG (N : OpenNormalSubgroup Γ) (h : Γ ⧸ N.toSubgroup → M) :
      Finsupp.linearCombination R h (y N) = G (L N h) := by
    have := Fintype.ofFinite (Γ ⧸ N.toSubgroup)
    -- `G ∘ L N` is assembled from its restrictions to the coordinates.
    have hsum := LinearMap.congr_fun ((LinearMap.lsum R (fun _ ↦ M) R).apply_symm_apply
      (G ∘ₗ L N)) h
    rw [LinearMap.comp_apply, LinearMap.lsum_apply, LinearMap.sum_apply] at hsum
    rw [← hsum, Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ fun q ↦ zero_smul R (h q)]
    exact Finset.sum_congr rfl fun q _ ↦ (LinearMap.congr_fun (hc N q) (h q)).symm
  -- The coefficient vectors are compatible, so they define an element of `R[[Γ]]`.
  refine ⟨mk R Γ (fun N ↦ .ofCoeff (y N)) fun N N' hNN' ↦ ?_, LinearMap.ext fun f ↦ ?_⟩
  · refine MonoidAlgebra.coeff_injective
      (Finsupp.eq_of_forall_linearCombination_eq (M := M) fun h ↦ ?_)
    rw [MonoidAlgebra.coeff_mapDomain, Finsupp.linearCombination_mapDomain,
      MonoidAlgebra.coeff_ofCoeff, MonoidAlgebra.coeff_ofCoeff, hG, hG]
    exact congrArg G (LocallyConstant.ext fun γ ↦ by rw [hL, hL, Function.comp_apply,
      QuotientGroup.mapOfLE_mk])
  · obtain ⟨N, h, hf⟩ := exists_level Γ M f
    rw [integral_eq_linearCombination _ hf, proj_mk, MonoidAlgebra.coeff_ofCoeff, hG]
    exact congrArg G (LocallyConstant.ext fun γ ↦ by rw [hL, hf])

end Bijective

end TauCeti.completedGroupAlgebra
